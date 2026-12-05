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
public import Papers.arxiv_2509_12205.ShortTermViability

import PaperLib.Analysis.Viscosity.ObstacleComparison
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Short-Term Regularity, Obstacle HJB Characterization, Uniqueness, and Table 1 Witness

Formalizes the remainder of Section 4.1 (`main.tex` lines 460–592) and the Figure 3 trajectory
verification (`main.tex` line 985) of Bouhmady–Serhani–Raissi:

1. **Proposition 4.5 and local Lipschitz regularity**: spatial Lipschitz estimate
   `abs_shortTermValue_sub_space_le`, temporal Lipschitz estimate
   `abs_shortTermValue_sub_time_le` (and symmetric `abs_shortTermValue_sub_time_abs_le`),
   local Lipschitz continuity on `[0, T] × closedBall 0 R` (`lipschitzOnWith_shortTermValue_prod`),
   joint continuity (`continuousOn_shortTermValue`), linear spatial growth
   (`abs_shortTermValue_le_growth`), and the counterexample `not_lipschitzOn_shortTermValue`
   refuting global Lipschitz continuity on `[0, 1] × ℝ_+^2`.
2. **Theorem `main`**: evolutionary obstacle HJB subsolution, supersolution, solution, and
   uniqueness (`shortTermValue_isEvolutiveObstacleHJSubsolutionOn`,
   `shortTermValue_isEvolutiveObstacleHJSupersolutionOn`,
   `shortTermValue_isEvolutiveObstacleHJSolutionOn`, `shortTermValue_unique`).
3. **Figure 3 / Table 1 non-vacuity**: `table1_shortTerm_nonvacuous`, exhibiting an admissible
   short-term trajectory from `(2.5, 2.5) ∉ C` into `C = [3, 4] × [3, 4]` staying inside
   `K̂ = [1, 4] × [1, 4]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Proposition 4.5 (`lines 460–502`), Theorem `main` (`lines 504–592`), and Section 6.1 Figure 3
(`line 985`).

## Formalization notes

* Proposition 4.5 (`line 461`): claims global Lipschitz continuity of `v` on `[0, T] × Ω`,
  whereas the temporal Lipschitz bound `|(t₂ - t₁)| * (C_f + L ‖y‖) * exp (L * T)` grows linearly
  in `‖y‖`. `lipschitzOnWith_shortTermValue_prod` establishes the sharp bounded-ball Lipschitz
  estimate, and `not_lipschitzOn_shortTermValue` refutes global Lipschitz continuity on
  `[0, 1] × ℝ_+^2` for `table1Params`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12205

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient NNReal Topology

/-! ### 1. Proposition 4.5 Regularity and Global-Lipschitz Counterexample -/

section Proposition45

private lemma abs_max_sub_max_le {a b c d C : ℝ} (h1 : |a - c| ≤ C) (h2 : |b - d| ≤ C) :
    |max a b - max c d| ≤ C := by
  obtain ⟨h1l, h1r⟩ := abs_sub_le_iff.mp h1
  obtain ⟨h2l, h2r⟩ := abs_sub_le_iff.mp h2
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hle : max a b ≤ max c d + C :=
      max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
    linarith
  · have hle : max c d ≤ max a b + C :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith

private lemma abs_csInf_range_sub_le {α : Type*} [Nonempty α] {f g : α → ℝ} {C : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (h : ∀ a, |f a - g a| ≤ C) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ C := by
  have hle : ∀ {u v : α → ℝ}, BddBelow (Set.range u) → (∀ a, u a ≤ v a + C) →
      sInf (Set.range u) - sInf (Set.range v) ≤ C := fun {u v} hu huv ↦ by
    have hinf : sInf (Set.range u) - C ≤ sInf (Set.range v) := by
      refine le_csInf (Set.range_nonempty v) ?_
      rintro _ ⟨a, rfl⟩
      have h1 : sInf (Set.range u) ≤ u a := csInf_le hu ⟨a, rfl⟩
      linarith [huv a]
    linarith
  refine abs_sub_le_iff.mpr ⟨hle hf fun a ↦ ?_, hle hg fun a ↦ ?_⟩
  · linarith [(abs_sub_le_iff.mp (h a)).1]
  · linarith [(abs_sub_le_iff.mp (h a)).2]

/-- Spatial Lipschitz estimate for `shortTermValue P hP S q T t` on `ℝ²` (`main.tex:465–479`). -/
theorem abs_shortTermValue_sub_space_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) {q T t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (y y' : EuclideanSpace ℝ (Fin 2)) :
    |shortTermValue P hP S q T t y - shortTermValue P hP S q T t y'| ≤
      Real.exp (shortTermFieldLip P * (T - t)) * ‖y - y'‖ := by
  rw [shortTermValue_of_mem_Icc ht0 htT, shortTermValue_of_mem_Icc ht0 htT]
  have : Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} :=
    nonempty_admissibleShortTermControl hP hp
  refine abs_csInf_range_sub_le
    (bddBelow_shortTermValue_range hP S q T t ht0 htT y)
    (bddBelow_shortTermValue_range hP S q T t ht0 htT y') fun ω ↦ ?_
  let x := shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y
  let x' := shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y'
  have hv0 : |shortTermTargetPenalty S (x T) - shortTermTargetPenalty S (x' T)| ≤
      Real.exp (shortTermFieldLip P * (T - t)) * ‖y - y'‖ := by
    have h1 := (lipschitzWith_shortTermTargetPenalty hS hp_min hi_min).dist_le_mul (x T) (x' T)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (norm_shortTermTraj_sub_le P hP q t T htT ω.1 (ω.2.on_Icc ht0)
      y y' T ⟨htT, le_rfl⟩)
  have hsup_le : ∀ z z',
      sSup (shortTermConstraintPenalty S ∘
        shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) z '' Icc t T) -
      sSup (shortTermConstraintPenalty S ∘
        shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) z' '' Icc t T) ≤
        Real.exp (shortTermFieldLip P * (T - t)) * ‖z - z'‖ := fun z z' ↦ by
    let xz := shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) z
    let xz' := shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) z'
    have hle : sSup (shortTermConstraintPenalty S ∘ xz '' Icc t T) ≤
        sSup (shortTermConstraintPenalty S ∘ xz' '' Icc t T) +
          Real.exp (shortTermFieldLip P * (T - t)) * ‖z - z'‖ := by
      refine csSup_le ⟨shortTermConstraintPenalty S (xz t), t, ⟨le_rfl, htT⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hg := (lipschitzWith_shortTermConstraintPenalty hp_min hi_min).dist_le_mul
        (xz s) (xz' s)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hg
      have htraj := norm_shortTermTraj_sub_le P hP q t T htT ω.1 (ω.2.on_Icc ht0) z z' s hs
      have hexp : Real.exp (shortTermFieldLip P * (s - t)) ≤
          Real.exp (shortTermFieldLip P * (T - t)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t)
          (shortTermFieldLip_nonneg P))
      have hsup_mem := le_csSup (bddAbove_shortTermConstraint_image hP S q t T htT
        (ω.2.on_Icc ht0) z') ⟨s, hs, rfl⟩
      have hdiff := (abs_sub_le_iff.mp hg).1
      have hmul := mul_le_mul_of_nonneg_right hexp (norm_nonneg (z - z'))
      dsimp only [Function.comp_apply] at hsup_mem ⊢
      linarith
    linarith
  refine abs_max_sub_max_le hv0 (abs_sub_le_iff.mpr ⟨hsup_le y y', ?_⟩)
  simpa only [norm_sub_rev] using hsup_le y' y

/-- Forward temporal Lipschitz estimate for `shortTermValue` (`main.tex:482–499`). -/
theorem abs_shortTermValue_sub_time_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) {q T t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) (y : EuclideanSpace ℝ (Fin 2)) :
    |shortTermValue P hP S q T t₁ y - shortTermValue P hP S q T t₂ y| ≤
      (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
        Real.exp (shortTermFieldLip P * T) * (t₂ - t₁) := by
  let h := t₂ - t₁
  have hh : 0 ≤ h := sub_nonneg.mpr ht₁₂
  have ht₁h_eq : t₁ + h = t₂ := add_sub_cancel t₁ t₂
  rw [shortTermValue_dpp hP hp S q T t₁ h ht₁0 hh (by linarith)]
  have : Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} :=
    nonempty_admissibleShortTermControl hP hp
  let C := (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
    Real.exp (shortTermFieldLip P * T) * (t₂ - t₁)
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg
    (add_nonneg (shortTermFieldBound_nonneg hP q)
      (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg y)))
    (Real.exp_nonneg _)) hh
  have hF_bd : ∀ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω},
      |max (shortTermValue P hP S q T (t₁ + h)
            (shortTermTraj P hP q t₁ (t₁ + h) (le_add_of_nonneg_right hh)
              ω.1 (ω.2.on_Icc ht₁0) y (t₁ + h)))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t₁ (t₁ + h) (le_add_of_nonneg_right hh)
            ω.1 (ω.2.on_Icc ht₁0) y '' Icc t₁ (t₁ + h))) -
        shortTermValue P hP S q T t₂ y| ≤ C := fun ω ↦ by
    let x := shortTermTraj P hP q t₁ (t₁ + h) (le_add_of_nonneg_right hh)
      ω.1 (ω.2.on_Icc ht₁0) y
    have hv_ge_g : shortTermConstraintPenalty S y ≤ shortTermValue P hP S q T t₂ y :=
      shortTermConstraintPenalty_le_shortTermValue hP hp S q T t₂ (ht₁0.trans ht₁₂) ht₂T y
    have hv_max : shortTermValue P hP S q T t₂ y =
        max (shortTermValue P hP S q T t₂ y) (shortTermConstraintPenalty S y) :=
      (max_eq_left hv_ge_g).symm
    have hCf_nn : 0 ≤ shortTermFieldBound P q + shortTermFieldLip P * ‖y‖ :=
      add_nonneg (shortTermFieldBound_nonneg hP q)
        (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg y))
    have hval : |shortTermValue P hP S q T (t₁ + h) (x (t₁ + h)) -
        shortTermValue P hP S q T t₂ y| ≤ C := by
      have hsp := abs_shortTermValue_sub_space_le hP hp hS hp_min hi_min (q := q)
        (add_nonneg ht₁0 hh) (by linarith : t₁ + h ≤ T) (x (t₁ + h)) y
      have hdisp := norm_shortTermTraj_sub_initial_le P hP q t₁ (t₁ + h)
        (le_add_of_nonneg_right hh) ω.1 (ω.2.on_Icc ht₁0) y (t₁ + h)
        ⟨le_add_of_nonneg_right hh, le_rfl⟩
      have hcomb : Real.exp (shortTermFieldLip P * (T - (t₁ + h))) * ‖x (t₁ + h) - y‖ ≤ C := by
        calc Real.exp (shortTermFieldLip P * (T - (t₁ + h))) * ‖x (t₁ + h) - y‖
          _ ≤ Real.exp (shortTermFieldLip P * (T - (t₁ + h))) *
                ((shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
                  Real.exp (shortTermFieldLip P * (t₁ + h - t₁)) * (t₁ + h - t₁)) :=
              mul_le_mul_of_nonneg_left hdisp (Real.exp_nonneg _)
          _ = (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
                (Real.exp (shortTermFieldLip P * (T - (t₁ + h))) *
                  Real.exp (shortTermFieldLip P * (t₁ + h - t₁))) * h := by
              dsimp only [h]; ring
          _ = (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
                Real.exp (shortTermFieldLip P * (T - t₁)) * (t₂ - t₁) := by
              rw [← Real.exp_add]; dsimp only [h]; congr 2; ring_nf
          _ ≤ C := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCf_nn) hh
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (sub_le_self T ht₁0) (shortTermFieldLip_nonneg P))
      simpa only [ht₁h_eq] using hsp.trans hcomb
    have hsup : |sSup (shortTermConstraintPenalty S ∘ x '' Icc t₁ (t₁ + h)) -
        shortTermConstraintPenalty S y| ≤ C := by
      have hg_bd : ∀ s ∈ Icc t₁ (t₁ + h), |shortTermConstraintPenalty S (x s) -
          shortTermConstraintPenalty S y| ≤ C := fun s hs ↦ by
        have hg := (lipschitzWith_shortTermConstraintPenalty hp_min hi_min).dist_le_mul (x s) y
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hg
        have hdisp := norm_shortTermTraj_sub_initial_le P hP q t₁ (t₁ + h)
          (le_add_of_nonneg_right hh) ω.1 (ω.2.on_Icc ht₁0) y s hs
        have hst1 : s - t₁ ≤ t₂ - t₁ := by linarith [hs.2]
        have hstT : s - t₁ ≤ T := by linarith [hs.2, ht₂T, ht₁0]
        have hexp : Real.exp (shortTermFieldLip P * (s - t₁)) ≤
            Real.exp (shortTermFieldLip P * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstT (shortTermFieldLip_nonneg P))
        have hstep : (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
            Real.exp (shortTermFieldLip P * (s - t₁)) * (s - t₁) ≤ C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hCf_nn) hst1 (sub_nonneg.mpr hs.1)
            (mul_nonneg hCf_nn (Real.exp_nonneg _))
        exact hg.trans (hdisp.trans hstep)
      have hlo : shortTermConstraintPenalty S y ≤
          sSup (shortTermConstraintPenalty S ∘ x '' Icc t₁ (t₁ + h)) :=
        le_csSup (bddAbove_shortTermConstraint_image hP S q t₁ (t₁ + h)
          (le_add_of_nonneg_right hh) (ω.2.on_Icc ht₁0) y)
          ⟨t₁, ⟨le_rfl, le_add_of_nonneg_right hh⟩, by simp [x]⟩
      have hhi : sSup (shortTermConstraintPenalty S ∘ x '' Icc t₁ (t₁ + h)) ≤
          shortTermConstraintPenalty S y + C := by
        refine csSup_le ⟨shortTermConstraintPenalty S (x t₁),
          t₁, ⟨le_rfl, le_add_of_nonneg_right hh⟩, rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only [Function.comp_apply]
        linarith [(abs_sub_le_iff.mp (hg_bd s hs)).1]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hv_max]
    exact abs_max_sub_max_le hval hsup
  have hBdd : BddBelow (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermValue P hP S q T (t₁ + h)
            (shortTermTraj P hP q t₁ (t₁ + h) (le_add_of_nonneg_right hh)
              ω.1 (ω.2.on_Icc ht₁0) y (t₁ + h)))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t₁ (t₁ + h) (le_add_of_nonneg_right hh)
            ω.1 (ω.2.on_Icc ht₁0) y '' Icc t₁ (t₁ + h)))) := by
    refine ⟨shortTermValue P hP S q T t₂ y - C, ?_⟩
    rintro _ ⟨ω, rfl⟩
    linarith [(abs_sub_le_iff.mp (hF_bd ω)).2]
  have hconst_inf : sInf (Set.range fun _ : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      shortTermValue P hP S q T t₂ y) = shortTermValue P hP S q T t₂ y := by
    rw [Set.range_const, csInf_singleton]
  have hres := abs_csInf_range_sub_le hBdd ⟨shortTermValue P hP S q T t₂ y, by
    rintro _ ⟨_, rfl⟩; exact le_rfl⟩ hF_bd
  rwa [hconst_inf] at hres

/-- Symmetric temporal Lipschitz estimate for `shortTermValue` on `Icc 0 T`. -/
theorem abs_shortTermValue_sub_time_abs_le {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) {q T t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (y : EuclideanSpace ℝ (Fin 2)) :
    |shortTermValue P hP S q T t₁ y - shortTermValue P hP S q T t₂ y| ≤
      (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
        Real.exp (shortTermFieldLip P * T) * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact abs_shortTermValue_sub_time_le hP hp hS hp_min hi_min ht₁.1 h12 ht₂.2 y
  · rw [abs_sub_comm (shortTermValue P hP S q T t₁ y), abs_of_nonneg (sub_nonneg.mpr h21)]
    exact abs_shortTermValue_sub_time_le hP hp hS hp_min hi_min ht₂.1 h21 ht₁.2 y

/-- Local Lipschitz continuity of `Function.uncurry (shortTermValue ...)` on
`Icc 0 T ×ˢ Metric.closedBall 0 R` (`main.tex:460–502`). -/
theorem lipschitzOnWith_shortTermValue_prod {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) (q T R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Function.uncurry (shortTermValue P hP S q T))
      (Icc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  let L := shortTermFieldLip P
  let Cf := shortTermFieldBound P q
  let M := (1 + (Cf + L * max R 0)) * Real.exp (L * T)
  have hM_nn : 0 ≤ M := by
    have hCf := shortTermFieldBound_nonneg hP q
    have hL := shortTermFieldLip_nonneg P
    have hR : 0 ≤ max R 0 := le_max_right R 0
    positivity
  refine ⟨Real.toNNReal M, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [Real.coe_toNNReal M hM_nn, Real.dist_eq, Function.uncurry_apply_pair,
    Function.uncurry_apply_pair]
  have hy₂_bd : ‖p₂.2‖ ≤ max R 0 := by
    have h := hp₂.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left R 0)
  have hsp : |shortTermValue P hP S q T p₁.1 p₁.2 - shortTermValue P hP S q T p₁.1 p₂.2| ≤
      Real.exp (L * T) * dist p₁ p₂ := by
    have h1 := abs_shortTermValue_sub_space_le hP hp hS hp_min hi_min (q := q)
      hp₁.1.1 hp₁.1.2 p₁.2 p₂.2
    have hexp : Real.exp (L * (T - p₁.1)) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self T hp₁.1.1)
        (shortTermFieldLip_nonneg P))
    have hdist : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact le_max_right _ _
    calc |shortTermValue P hP S q T p₁.1 p₁.2 - shortTermValue P hP S q T p₁.1 p₂.2|
      _ ≤ Real.exp (L * (T - p₁.1)) * ‖p₁.2 - p₂.2‖ := h1
      _ ≤ Real.exp (L * T) * dist p₁ p₂ :=
          mul_le_mul hexp hdist (norm_nonneg _) (Real.exp_nonneg _)
  have htm : |shortTermValue P hP S q T p₁.1 p₂.2 - shortTermValue P hP S q T p₂.1 p₂.2| ≤
      (Cf + L * max R 0) * Real.exp (L * T) * dist p₁ p₂ := by
    have h1 := abs_shortTermValue_sub_time_abs_le hP hp hS hp_min hi_min (q := q)
      hp₁.1 hp₂.1 p₂.2
    have hcf : Cf + L * ‖p₂.2‖ ≤ Cf + L * max R 0 :=
      add_le_add (le_refl Cf) (mul_le_mul_of_nonneg_left hy₂_bd (shortTermFieldLip_nonneg P))
    have hdist : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have hCf_nn : 0 ≤ Cf + L * max R 0 :=
      add_nonneg (shortTermFieldBound_nonneg hP q)
        (mul_nonneg (shortTermFieldLip_nonneg P) (le_max_right R 0))
    calc |shortTermValue P hP S q T p₁.1 p₂.2 - shortTermValue P hP S q T p₂.1 p₂.2|
      _ ≤ (Cf + L * ‖p₂.2‖) * Real.exp (L * T) * |p₁.1 - p₂.1| := h1
      _ ≤ (Cf + L * max R 0) * Real.exp (L * T) * dist p₁ p₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcf (Real.exp_nonneg _)) hdist
            (abs_nonneg _) (mul_nonneg hCf_nn (Real.exp_nonneg _))
  have htri : |shortTermValue P hP S q T p₁.1 p₁.2 - shortTermValue P hP S q T p₂.1 p₂.2| ≤
      |shortTermValue P hP S q T p₁.1 p₁.2 - shortTermValue P hP S q T p₁.1 p₂.2| +
        |shortTermValue P hP S q T p₁.1 p₂.2 - shortTermValue P hP S q T p₂.1 p₂.2| :=
    abs_sub_le _ _ _
  calc |shortTermValue P hP S q T p₁.1 p₁.2 - shortTermValue P hP S q T p₂.1 p₂.2|
    _ ≤ |shortTermValue P hP S q T p₁.1 p₁.2 - shortTermValue P hP S q T p₁.1 p₂.2| +
          |shortTermValue P hP S q T p₁.1 p₂.2 - shortTermValue P hP S q T p₂.1 p₂.2| := htri
    _ ≤ Real.exp (L * T) * dist p₁ p₂ +
          (Cf + L * max R 0) * Real.exp (L * T) * dist p₁ p₂ := add_le_add hsp htm
    _ = M * dist p₁ p₂ := by dsimp only [M]; ring

/-- Joint continuity of `Function.uncurry (shortTermValue P hP S q T)` on `Icc 0 T ×ˢ Set.univ`. -/
theorem continuousOn_shortTermValue {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) (q T : ℝ) :
    ContinuousOn (Function.uncurry (shortTermValue P hP S q T)) (Icc 0 T ×ˢ Set.univ) := by
  intro p hp_mem
  obtain ⟨K, hK⟩ := lipschitzOnWith_shortTermValue_prod hP hp hS hp_min hi_min q T (‖p.2‖ + 1)
  have hcont : ContinuousWithinAt (Function.uncurry (shortTermValue P hP S q T))
      (Icc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (‖p.2‖ + 1)) p :=
    hK.continuousOn.continuousWithinAt ⟨hp_mem.1, by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  have hnhds : Icc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (‖p.2‖ + 1) ∈
      𝓝[Icc 0 T ×ˢ Set.univ] p := by
    rw [mem_nhdsWithin]
    refine ⟨Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (‖p.2‖ + 1),
      isOpen_univ.prod Metric.isOpen_ball, ⟨Set.mem_univ p.1, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; linarith
    · rintro q ⟨⟨_, hq2⟩, ⟨hq1, _⟩⟩
      exact ⟨hq1, Metric.ball_subset_closedBall hq2⟩
  exact hcont.mono_of_mem_nhdsWithin hnhds

/-- Linear spatial growth bound for `shortTermValue` uniformly over `t ∈ Icc 0 T`. -/
theorem abs_shortTermValue_le_growth {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (S : ShortTermConstraints) (q T : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ y : EuclideanSpace ℝ (Fin 2),
      |shortTermValue P hP S q T t y| ≤ M * (1 + ‖y‖) := by
  obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl hP hp
  let Tpos := max T 0
  let C₀ := max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| +
    shortTermFieldBound P q * Real.exp (shortTermFieldLip P * Tpos) * Tpos
  let C₁ := 1 + shortTermFieldLip P * Real.exp (shortTermFieldLip P * Tpos) * Tpos
  refine ⟨max C₀ C₁, fun t ht y ↦ ?_⟩
  have hexp : Real.exp (shortTermFieldLip P * (T - t)) ≤
      Real.exp (shortTermFieldLip P * Tpos) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((sub_le_self T ht.1).trans (le_max_left T 0)) (shortTermFieldLip_nonneg P))
  have hTle : T - t ≤ Tpos := (sub_le_self T ht.1).trans (le_max_left T 0)
  have hC_nn : 0 ≤ shortTermFieldBound P q + shortTermFieldLip P * ‖y‖ :=
    add_nonneg (shortTermFieldBound_nonneg hP q)
      (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg y))
  have hR_le : (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
      Real.exp (shortTermFieldLip P * (T - t)) * (T - t) ≤
      (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
        Real.exp (shortTermFieldLip P * Tpos) * Tpos :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp hC_nn) hTle (sub_nonneg.mpr ht.2)
      (mul_nonneg hC_nn (Real.exp_nonneg _))
  let B := C₀ + C₁ * ‖y‖
  have hcost_bd : ∀ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω},
      |max (shortTermTargetPenalty S
              (shortTermTraj P hP q t T ht.2 ω.1 (ω.2.on_Icc ht.1) y T))
          (sSup (shortTermConstraintPenalty S ∘
            shortTermTraj P hP q t T ht.2 ω.1 (ω.2.on_Icc ht.1) y '' Icc t T))| ≤ B := fun ω ↦ by
    have h := abs_shortTermCost_le hP S q t T ht.1 ht.2 ω y
    have heq : max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| +
        (‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
          Real.exp (shortTermFieldLip P * Tpos) * Tpos) = B := by
      dsimp only [B, C₀, C₁]; ring
    linarith [h, hR_le, heq]
  rw [shortTermValue_of_mem_Icc ht.1 ht.2]
  have hv_le : sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermTargetPenalty S
            (shortTermTraj P hP q t T ht.2 ω.1 (ω.2.on_Icc ht.1) y T))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t T ht.2 ω.1 (ω.2.on_Icc ht.1) y '' Icc t T))) ≤ B :=
    (csInf_le (bddBelow_shortTermValue_range hP S q T t ht.1 ht.2 y) ⟨ω₀, rfl⟩).trans
      (abs_le.mp (hcost_bd ω₀)).2
  have hv_ge : -B ≤ sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermTargetPenalty S
            (shortTermTraj P hP q t T ht.2 ω.1 (ω.2.on_Icc ht.1) y T))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t T ht.2 ω.1 (ω.2.on_Icc ht.1) y '' Icc t T))) := by
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    exact (abs_le.mp (hcost_bd ω)).1
  have hB_le : B ≤ max C₀ C₁ * (1 + ‖y‖) := by
    have h1 : C₀ ≤ max C₀ C₁ := le_max_left C₀ C₁
    have h2 : C₁ ≤ max C₀ C₁ := le_max_right C₀ C₁
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  exact (abs_le.mpr ⟨hv_ge, hv_le⟩).trans hB_le

private lemma table1_fieldLip_le : shortTermFieldLip table1Params ≤ 11 / 10 := by
  rw [shortTermFieldLip_def, table1Params_def]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  norm_num

private lemma table1_fieldBound_le : shortTermFieldBound table1Params 40 ≤ 9 / 2 := by
  rw [shortTermFieldBound_def, table1Params_def]
  have hsq : Real.sqrt ((0.8 : ℝ) ^ 2 + 1) ≤ 13 / 10 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmax : (0.2 : ℝ) * 1 * max |20 - 0.2 * 75 + 0.3 * 40| |20 - 0.2 * 150 + 0.3 * 40| =
      17 / 5 := by
    norm_num
  dsimp only
  rw [hmax]
  linarith

private lemma table1_exp_tenth_le :
    Real.exp (shortTermFieldLip table1Params * (1 / 10)) ≤ 9 / 8 := by
  have hexp_arg : shortTermFieldLip table1Params * (1 / 10) ≤ 11 / 100 := by
    linarith [table1_fieldLip_le]
  have hadd := Real.add_one_le_exp (-(11 / 100 : ℝ))
  have hpos : (0 : ℝ) < Real.exp (11 / 100) := Real.exp_pos _
  rw [Real.exp_neg] at hadd
  have hle : Real.exp (11 / 100) ≤ 100 / 89 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_right hadd hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  exact (Real.exp_le_exp.mpr hexp_arg).trans (hle.trans (by norm_num))

private lemma table1_sum_coords_traj_ge {k : ℕ} (hk : 100 ≤ k)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl table1Params ω}) :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(k : ℝ), k]
    let x := shortTermTraj table1Params table1Params_nonneg 40 (9 / 10) 1 (by norm_num)
      ω.1 (ω.2.on_Icc (by norm_num)) y
    2 * (k : ℝ) + (0.048 * (k : ℝ) - 0.068) ≤ x 1 0 + x 1 1 ∧ (4 / 5 : ℝ) * (k : ℝ) ≤ x 1 0 := by
  intro y x
  have hk_real : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hy_norm : ‖y‖ ≤ (3 / 2 : ℝ) * (k : ℝ) := by
    have hsq : ‖y‖ ^ 2 ≤ ((3 / 2 : ℝ) * (k : ℝ)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hcoord_bd : ∀ s ∈ Icc (9 / 10 : ℝ) 1,
      (4 / 5 : ℝ) * (k : ℝ) ≤ x s 0 ∧ x s 1 ≤ (6 / 5 : ℝ) * (k : ℝ) := fun s hs ↦ by
    have hdisp := norm_shortTermTraj_sub_initial_le table1Params table1Params_nonneg 40 (9 / 10) 1
      (by norm_num) ω.1 (ω.2.on_Icc (by norm_num)) y s hs
    have hCf_le : shortTermFieldBound table1Params 40 + shortTermFieldLip table1Params * ‖y‖ ≤
        9 / 2 + (11 / 10) * ((3 / 2 : ℝ) * (k : ℝ)) := by
      have h1 := table1_fieldBound_le
      have h2 := mul_le_mul table1_fieldLip_le hy_norm (norm_nonneg y) (by norm_num)
      linarith
    have hexp_le : Real.exp (shortTermFieldLip table1Params * (s - 9 / 10)) ≤ 9 / 8 := by
      have harg : shortTermFieldLip table1Params * (s - 9 / 10) ≤
          shortTermFieldLip table1Params * (1 / 10) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (shortTermFieldLip_nonneg table1Params)
      exact (Real.exp_le_exp.mpr harg).trans table1_exp_tenth_le
    have hmul : ‖x s - y‖ ≤ (1 / 5 : ℝ) * (k : ℝ) := by
      calc ‖x s - y‖
        _ ≤ (shortTermFieldBound table1Params 40 + shortTermFieldLip table1Params * ‖y‖) *
              Real.exp (shortTermFieldLip table1Params * (s - 9 / 10)) * (s - 9 / 10) := hdisp
        _ ≤ (9 / 2 + (11 / 10) * ((3 / 2 : ℝ) * (k : ℝ))) * (9 / 8) * (1 / 10) := by
            refine mul_le_mul (mul_le_mul hCf_le hexp_le (Real.exp_nonneg _) (by positivity))
              (by linarith [hs.2]) (sub_nonneg.mpr hs.1) (by positivity)
        _ ≤ (1 / 5 : ℝ) * (k : ℝ) := by linarith
    have h0 : |x s 0 - y 0| ≤ (1 / 5 : ℝ) * (k : ℝ) := by
      have hp0 := PiLp.norm_apply_le (x s - y) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hp0
      exact hp0.trans hmul
    have h1 : |x s 1 - y 1| ≤ (1 / 5 : ℝ) * (k : ℝ) := by
      have hp1 := PiLp.norm_apply_le (x s - y) 1
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hp1
      exact hp1.trans hmul
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, abs_le] at h0 h1
    exact ⟨by linarith, by linarith⟩
  let lsum : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (!₂[(1 : ℝ), 1])
  have hlsum_apply : ∀ v : EuclideanSpace ℝ (Fin 2), lsum v = v 0 + v 1 := fun v ↦ by
    simp only [lsum, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, mul_one]
  have hint_field : IntervalIntegrable
      (fun r ↦ shortTermField table1Params 40 (x r) (ω.1 r)) volume (9 / 10) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      ((isCaratheodoryLipschitzOn_shortTermField table1Params_nonneg 40
        (by norm_num) (ω.2.on_Icc (by norm_num))).integrableOn_comp
        (continuousOn_shortTermTraj table1Params table1Params_nonneg 40 (9 / 10) 1
          (by norm_num) ω.1 (ω.2.on_Icc (by norm_num)) y))
  have hx1 := shortTermTraj_eq_add_intervalIntegral table1Params table1Params_nonneg 40 (9 / 10) 1
    (by norm_num) ω.1 (ω.2.on_Icc (by norm_num)) y 1 ⟨by norm_num, le_rfl⟩
  have hlsum_int : lsum (x 1 - y) =
      ∫ r in (9 / 10 : ℝ)..1, lsum (shortTermField table1Params 40 (x r) (ω.1 r)) := by
    have hsub : x 1 - y = ∫ r in (9 / 10 : ℝ)..1,
        shortTermField table1Params 40 (x r) (ω.1 r) := sub_eq_of_eq_add' hx1
    rw [hsub, ← lsum.intervalIntegral_comp_comm hint_field]
  have hconst_int : (∫ _ in (9 / 10 : ℝ)..1, (0.48 * (k : ℝ) - 0.68)) ≤
      ∫ r in (9 / 10 : ℝ)..1, lsum (shortTermField table1Params 40 (x r) (ω.1 r)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (lsum.integrable_comp ((intervalIntegrable_iff_integrableOn_Icc_of_le
          (by norm_num)).mp hint_field)))
      fun r hr ↦ ?_
    have hω_mem := ω.2.2 r (by linarith [hr.1] : (0 : ℝ) ≤ r)
    have hρ : table1Params.ρ = 0.2 := rfl
    have ha : table1Params.a = 20 := rfl
    have hb : table1Params.b = 0.2 := rfl
    have hc : table1Params.c = 0.3 := rfl
    have hα : table1Params.α = 0.8 := rfl
    have hβ : table1Params.β = 0.1 := rfl
    have hγ : table1Params.γ = 0.1 := rfl
    have hθ : table1Params.θ = 0.1 := rfl
    have hpMin : table1Params.pMin = 75 := rfl
    have hpMax : table1Params.pMax = 150 := rfl
    have huMax : table1Params.uMax = 1 := rfl
    have hdem_le : linearDemand table1Params.ρ table1Params.a table1Params.b table1Params.c
        (ω.1 r).1 (ω.1 r).2 40 ≤ 3.4 := by
      rw [mem_shortTermControlBox_iff, hpMin, hpMax, huMax] at hω_mem
      rw [linearDemand_def, hρ, ha, hb, hc]
      nlinarith [hω_mem.1.1, hω_mem.1.2, hω_mem.2.1, hω_mem.2.2]
    have hxr := hcoord_bd r hr
    rw [hlsum_apply, shortTermField_apply_zero, shortTermField_apply_one, hα, hβ, hγ, hθ]
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_int
  have hlhs : lsum (x 1 - y) = (x 1 0 + x 1 1) - 2 * (k : ℝ) := by
    rw [hlsum_apply]
    simp only [PiLp.sub_apply, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [← hlsum_int, hlhs] at hconst_int
  refine ⟨by linarith, (hcoord_bd 1 ⟨by norm_num, le_rfl⟩).1⟩

/-- Statement-discrepancy witness (`main.tex:461`): `shortTermValue` for `table1Params` is NOT
globally Lipschitz on `Icc 0 1 ×ˢ shortTermStateDomain`. -/
theorem not_lipschitzOn_shortTermValue :
    ¬ ∃ K : ℝ≥0, LipschitzOnWith K
      (Function.uncurry (shortTermValue table1Params table1Params_nonneg
        table1ShortTermConstraints 40 1))
      (Icc 0 1 ×ˢ shortTermStateDomain) := by
  rintro ⟨K, hK⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max (100 : ℝ) ((K : ℝ) * Real.sqrt 2 / 0.48 + 10))
  have hk100 : 100 ≤ k := by
    have h1 : (100 : ℝ) < (k : ℝ) := (le_max_left _ _).trans_lt hk_gt
    exact_mod_cast h1.le
  have hk_real : (100 : ℝ) ≤ k := by exact_mod_cast hk100
  have hk_gap : (K : ℝ) * (1 / 10) < (0.048 * (k : ℝ) - 0.068) / Real.sqrt 2 := by
    have h2 : (K : ℝ) * Real.sqrt 2 / 0.48 + 10 < (k : ℝ) := (le_max_right _ _).trans_lt hk_gt
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hsqrt_pos]
    have hmul : (K : ℝ) * Real.sqrt 2 < 0.48 * ((k : ℝ) - 10) := by
      have hlt : (K : ℝ) * Real.sqrt 2 / 0.48 < (k : ℝ) - 10 := by linarith
      calc (K : ℝ) * Real.sqrt 2 = 0.48 * ((K : ℝ) * Real.sqrt 2 / 0.48) := by ring
        _ < 0.48 * ((k : ℝ) - 10) := mul_lt_mul_of_pos_left hlt (by norm_num)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  let y : EuclideanSpace ℝ (Fin 2) := !₂[(k : ℝ), k]
  have hy_dom : y ∈ shortTermStateDomain := by
    rw [mem_shortTermStateDomain_iff]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Nat.cast_nonneg k, Nat.cast_nonneg k⟩
  have hv_lo : Real.sqrt 2 * ((k : ℝ) - 4) + (0.048 * (k : ℝ) - 0.068) / Real.sqrt 2 ≤
      shortTermValue table1Params table1Params_nonneg table1ShortTermConstraints 40 1 (9 / 10)
        y := by
    rw [shortTermValue_of_mem_Icc (by norm_num) (by norm_num)]
    obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl table1Params_nonneg table1Params_pMin_le_pMax
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    refine le_max_of_le_left ?_
    obtain ⟨hsum, hx0⟩ := table1_sum_coords_traj_ge hk100 ω
    let x1 := shortTermTraj table1Params table1Params_nonneg 40 (9 / 10) 1 (by norm_num)
      ω.1 (ω.2.on_Icc (by norm_num)) y 1
    have hx1_notMem : x1 ∉ shortTermTargetSet table1ShortTermConstraints := by
      intro hm
      have hmem := (mem_shortTermTargetSet_iff.mp hm).1.2
      rw [table1ShortTermConstraints_def] at hmem
      dsimp only at hmem
      linarith
    rw [shortTermTargetPenalty_def, HamiltonJacobi.signedDist_of_notMem hx1_notMem,
      Metric.le_infDist (nonempty_shortTermTargetSet table1ShortTermConstraints_valid)]
    intro z hz
    have hz_mem := mem_shortTermTargetSet_iff.mp hz
    rw [table1ShortTermConstraints_def] at hz_mem
    simp only [mem_Icc] at hz_mem
    have hdiff_sum : 2 * ((k : ℝ) - 4) + (0.048 * (k : ℝ) - 0.068) ≤
        (x1 0 - z 0) + (x1 1 - z 1) := by
      linarith [hz_mem.1.2, hz_mem.2.2]
    have hcs : (x1 0 - z 0) + (x1 1 - z 1) ≤ Real.sqrt 2 * dist x1 z := by
      rw [dist_eq_norm]
      have hsq : ((x1 0 - z 0) + (x1 1 - z 1)) ^ 2 ≤ (Real.sqrt 2 * ‖x1 - z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply]
        nlinarith [sq_nonneg ((x1 0 - z 0) - (x1 1 - z 1))]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrhs : Real.sqrt 2 * ((k : ℝ) - 4) + (0.048 * (k : ℝ) - 0.068) / Real.sqrt 2 =
        (2 * ((k : ℝ) - 4) + (0.048 * (k : ℝ) - 0.068)) / Real.sqrt 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [add_div' _ _ _ hsqrt_pos.ne']
      congr 1
      calc Real.sqrt 2 * ((k : ℝ) - 4) * Real.sqrt 2 + (0.048 * (k : ℝ) - 0.068)
        _ = (Real.sqrt 2 * Real.sqrt 2) * ((k : ℝ) - 4) + (0.048 * (k : ℝ) - 0.068) := by ring
        _ = 2 * ((k : ℝ) - 4) + (0.048 * (k : ℝ) - 0.068) := by rw [h2]
    rw [hrhs, div_le_iff₀ hsqrt_pos]
    linarith [mul_comm (Real.sqrt 2) (dist x1 z)]
  have hv_hi :
      shortTermValue table1Params table1Params_nonneg table1ShortTermConstraints 40 1 1 y ≤
        Real.sqrt 2 * ((k : ℝ) - 4) := by
    rw [shortTermValue_terminal table1Params_nonneg table1Params_pMin_le_pMax
      table1ShortTermConstraints 40 1 zero_le_one y]
    have hg_le_v0 : shortTermConstraintPenalty table1ShortTermConstraints y ≤
        shortTermTargetPenalty table1ShortTermConstraints y := by
      rw [shortTermConstraintPenalty_def, shortTermTargetPenalty_def]
      refine HamiltonJacobi.signedDist_le_signedDist_of_subset
        (shortTermTargetSet_subset_constraintSet table1ShortTermConstraints_valid)
        (nonempty_shortTermTargetSet table1ShortTermConstraints_valid) ?_ y
      refine ⟨0, mem_shortTermStateDomain_iff.mpr ⟨le_rfl, le_rfl⟩, fun hm ↦ ?_⟩
      have h0 := (mem_shortTermConstraintSet_iff.mp hm).1.1
      rw [table1ShortTermConstraints_def] at h0
      simp only [PiLp.zero_apply] at h0
      norm_num at h0
    rw [max_eq_left hg_le_v0]
    have hy_notMem : y ∉ shortTermTargetSet table1ShortTermConstraints := by
      intro hm
      have hmem := (mem_shortTermTargetSet_iff.mp hm).1.2
      rw [table1ShortTermConstraints_def] at hmem
      simp only [y, Matrix.cons_val_zero] at hmem
      linarith
    rw [shortTermTargetPenalty_def, HamiltonJacobi.signedDist_of_notMem hy_notMem]
    have h44_mem : !₂[(4 : ℝ), 4] ∈ shortTermTargetSet table1ShortTermConstraints := by
      rw [mem_shortTermTargetSet_iff, table1ShortTermConstraints_def]
      simp only [mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hinf := Metric.infDist_le_dist_of_mem (x := y) h44_mem
    have hdist44 : dist y !₂[(4 : ℝ), 4] = Real.sqrt 2 * ((k : ℝ) - 4) := by
      rw [dist_eq_norm]
      have hsq : ‖y - !₂[(4 : ℝ), 4]‖ ^ 2 = (Real.sqrt 2 * ((k : ℝ) - 4)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, y, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have heq := (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (by linarith))).mp hsq
      exact heq
    exact hinf.trans_eq hdist44
  have hlip := hK.dist_le_mul ((9 / 10 : ℝ), y) (⟨⟨by norm_num, by norm_num⟩, hy_dom⟩)
    ((1 : ℝ), y) ⟨⟨zero_le_one, le_rfl⟩, hy_dom⟩
  have hdist_pt : dist ((9 / 10 : ℝ), y) ((1 : ℝ), y) = 1 / 10 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    norm_num
  rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair, hdist_pt] at hlip
  have hdiff := (le_abs_self _).trans hlip
  linarith

end Proposition45

/-! ### 2. Theorem `main`: Evolutionary Obstacle HJB Solution and Uniqueness -/

section EvolutiveHJB

private lemma hasFDerivAt_uncurry_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    HasFDerivAt (Function.uncurry φ)
      ((deriv (fun t ↦ φ t x₀) t₀ • ContinuousLinearMap.fst ℝ ℝ E) +
        (innerSL ℝ (gradient (φ t₀) x₀)).comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t₀, x₀) := by
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  set L := fderiv ℝ (Function.uncurry φ) (t₀, x₀)
  have hL : HasFDerivAt (Function.uncurry φ) L (t₀, x₀) := hφ_diff.hasFDerivAt
  have hdt : deriv (fun t ↦ φ t x₀) t₀ = L (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, x₀)) (1, 0) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hL.comp_hasDerivAt t₀ hline).deriv
  have hgx : innerSL ℝ (gradient (φ t₀) x₀) =
      L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
    have hline : HasFDerivAt (fun x : E ↦ (t₀, x))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    have hcomp : HasFDerivAt (φ t₀)
        (L.comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) x₀ :=
      hL.comp x₀ hline
    have hgrad : HasFDerivAt (φ t₀) (innerSL ℝ (gradient (φ t₀) x₀)) x₀ := by
      have hg := hcomp.differentiableAt.hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg
      exact hg
    exact hgrad.unique hcomp
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hsplit : p = p.1 • (1, (0 : E)) + (0, p.2) := by ext <;> simp
  calc L p = L (p.1 • (1, (0 : E)) + (0, p.2)) := by rw [← hsplit]
    _ = p.1 * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, p.2⟫_ℝ := by
        rw [map_add, map_smul, smul_eq_mul, ← hdt]
        have h2 : L (0, p.2) = ⟪gradient (φ t₀) x₀, p.2⟫_ℝ := by
          have := congrArg (fun f : E →L[ℝ] ℝ ↦ f p.2) hgx
          simpa using this.symm
        rw [h2]
    _ = _ := by
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
          innerSL_apply_apply]
        change p.1 * deriv (fun t ↦ φ t x₀) t₀ + ⟪gradient (φ t₀) x₀, p.2⟫_ℝ =
          deriv (fun t ↦ φ t x₀) t₀ * p.1 + ⟪gradient (φ t₀) x₀, p.2⟫_ℝ
        ring

/-- Viscosity subsolution property of `shortTermValue` (`main.tex:558–573`). -/
theorem shortTermValue_isEvolutiveObstacleHJSubsolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (_hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) {q T : ℝ} (_hT : 0 < T) :
    HamiltonJacobi.IsEvolutiveObstacleHJSubsolutionOn (shortTermHamiltonian P q)
      (shortTermConstraintPenalty S) (Ioo 0 T) Set.univ (shortTermValue P hP S q T) := by
  rw [HamiltonJacobi.isEvolutiveObstacleHJSubsolutionOn_iff]
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff,
    nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
  rcases ht with ⟨ht₀, _, hvφ, hle⟩
  by_cases hobst : shortTermValue P hP S q T t₀ x₀ ≤ shortTermConstraintPenalty S x₀
  · exact min_le_of_right_le (sub_nonpos.mpr hobst)
  · push Not at hobst
    refine min_le_of_left_le ?_
    rw [shortTermHamiltonian_def, neg_add_le_iff_le_add, add_zero]
    refine csSup_le ((nonempty_shortTermControlBox hp hP.2.2.2.2.2.2.2.2.2.2).image _) ?_
    rintro _ ⟨ω₀, hω₀, rfl⟩
    dsimp only
    rw [neg_le_iff_add_nonneg', real_inner_comm]
    let ω : ℝ → ℝ × ℝ := fun _ ↦ ω₀
    have hω : IsAdmissibleShortTermControl P ω := isBoxControl_const hω₀
    let x := shortTermTraj P hP q t₀ T ht₀.2.le ω (hω.on_Icc ht₀.1.le) x₀
    let xClamped : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ x (max t₀ (min T r))
    have hxClamped_cont : Continuous xClamped :=
      (continuousOn_shortTermTraj P hP q t₀ T ht₀.2.le ω (hω.on_Icc ht₀.1.le) x₀).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun r ↦ ⟨le_max_left _ _, max_le ht₀.2.le (min_le_left _ _)⟩
    have hxClamped_eq : ∀ r ∈ Icc t₀ T, xClamped r = x r := fun r hr ↦ by
      simp only [xClamped, min_eq_right hr.2, max_eq_right hr.1]
    let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ shortTermField P q (xClamped r) ω₀
    have hF_cont : Continuous F :=
      (continuous_shortTermField P q).comp (hxClamped_cont.prodMk continuous_const)
    let yAux : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x₀ + ∫ r in t₀..s, F r
    have hyAux_t₀ : yAux t₀ = x₀ := by simp only [yAux, intervalIntegral.integral_same, add_zero]
    have hyAux_eq : ∀ s ∈ Icc t₀ T, yAux s = x s := fun s hs ↦ by
      have hsol := shortTermTraj_eq_add_intervalIntegral P hP q t₀ T ht₀.2.le ω
        (hω.on_Icc ht₀.1.le) x₀ s hs
      have hint : (∫ r in t₀..s, F r) =
          ∫ r in t₀..s, shortTermField P q (x r) (ω r) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr
        dsimp only [F]
        rw [hxClamped_eq r ⟨hr.1, hr.2.trans hs.2⟩]
      dsimp only [yAux, x]
      rw [hsol, hint]
    have hyAux_deriv : HasDerivAt yAux (shortTermField P q x₀ ω₀) t₀ := by
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hF_cont.intervalIntegrable t₀ t₀) (hF_cont.stronglyMeasurableAtFilter volume (𝓝 t₀))
        hF_cont.continuousAt
      have hconst := (hasDerivAt_const t₀ x₀).add hint
      have hFt₀ : F t₀ = shortTermField P q x₀ ω₀ := by
        dsimp only [F]
        rw [hxClamped_eq t₀ ⟨le_rfl, ht₀.2.le⟩]
        dsimp only [x]
        rw [shortTermTraj_initial]
      convert hconst using 1
      rw [zero_add, hFt₀]
    have hL := hasFDerivAt_uncurry_split hφ
    have hpair : HasDerivAt (fun t : ℝ ↦ (t, yAux t))
        ((1 : ℝ), shortTermField P q x₀ ω₀) t₀ :=
      (hasDerivAt_id t₀).prodMk hyAux_deriv
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ t (yAux t))
        (deriv (fun t ↦ φ t x₀) t₀ +
          inner ℝ (gradient (φ t₀) x₀) (shortTermField P q x₀ ω₀)) t₀ := by
      have hL0 : HasFDerivAt (Function.uncurry φ)
          ((deriv (fun t ↦ φ t x₀) t₀ • ContinuousLinearMap.fst ℝ ℝ
              (EuclideanSpace ℝ (Fin 2))) +
            (innerSL ℝ (gradient (φ t₀) x₀)).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))
          (t₀, yAux t₀) := hyAux_t₀.symm ▸ hL
      have hc := hL0.comp_hasDerivAt t₀ hpair
      refine hc.congr_deriv ?_
      simp [smul_eq_mul, innerSL_apply_apply]
    let M' := (shortTermConstraintPenalty S x₀ + shortTermValue P hP S q T t₀ x₀) / 2
    have hM'_lt : M' < shortTermValue P hP S q T t₀ x₀ := by dsimp only [M']; linarith
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp
      ((continuous_shortTermConstraintPenalty hp_min hi_min).continuousAt.comp
        hyAux_deriv.continuousAt)
      (M' - shortTermConstraintPenalty S x₀) (by dsimp only [M']; linarith)
    have h_ev_small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (min δ₁ (T - t₀)) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_min hδ₁ (sub_pos.mpr ht₀.2)))
    have h_ev_le : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        shortTermValue P hP S q T (t₀ + h) (yAux (t₀ + h)) ≤ φ (t₀ + h) (yAux (t₀ + h)) := by
      have htend : Tendsto (fun h : ℝ ↦ (t₀ + h, yAux (t₀ + h))) (𝓝[>] 0) (𝓝 (t₀, x₀)) := by
        have hyc : ContinuousAt (fun h : ℝ ↦ yAux (t₀ + h)) 0 := by
          have hyc0 : ContinuousAt yAux (t₀ + 0) := by
            simpa only [add_zero] using hyAux_deriv.continuousAt
          exact hyc0.comp (continuous_const.add continuous_id).continuousAt
        have hc : ContinuousAt (fun h : ℝ ↦ (t₀ + h, yAux (t₀ + h))) 0 :=
          (continuous_const.add continuous_id).continuousAt.prodMk hyc
        simpa only [add_zero, hyAux_t₀] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact htend.eventually hle
    have h_ev_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 ≤ h⁻¹ • (φ (t₀ + h) (yAux (t₀ + h)) - φ t₀ (yAux t₀)) := by
      filter_upwards [h_ev_small, h_ev_le] with h hh hh_le
      have hh0 : 0 ≤ h := hh.1.le
      have hhδ₁ : h < δ₁ := lt_of_lt_of_le hh.2 (min_le_left _ _)
      have hthT : t₀ + h ≤ T := by
        have : h < T - t₀ := lt_of_lt_of_le hh.2 (min_le_right _ _)
        linarith
      have hyAux_h : yAux (t₀ + h) = x (t₀ + h) := hyAux_eq (t₀ + h) ⟨by linarith, hthT⟩
      let xh := shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh0)
        ω (hω.on_Icc ht₀.1.le) x₀
      have hrest : EqOn xh x (Icc t₀ (t₀ + h)) :=
        shortTermTraj_restrict P hP q t₀ (t₀ + h) T (le_add_of_nonneg_right hh0) hthT
          ω (hω.on_Icc ht₀.1.le) x₀
      have hsup_le : sSup (shortTermConstraintPenalty S ∘ xh '' Icc t₀ (t₀ + h)) ≤ M' := by
        refine csSup_le ⟨shortTermConstraintPenalty S (xh t₀), t₀,
          ⟨le_rfl, le_add_of_nonneg_right hh0⟩, rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        have hsT : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans hthT⟩
        have hxs : xh s = yAux s := (hrest hs).trans (hyAux_eq s hsT).symm
        rw [Function.comp_apply, hxs]
        have hdist : dist s t₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        have hlt := hball hdist
        dsimp only [Function.comp_apply] at hlt
        rw [hyAux_t₀, Real.dist_eq] at hlt
        linarith [(abs_lt.mp hlt).2]
      have hdpp := shortTermValue_dpp hP hp S q T t₀ h ht₀.1.le hh0 hthT x₀
      have hBdd : BddBelow (Set.range fun ω' : {ω' : ℝ →
        ℝ × ℝ // IsAdmissibleShortTermControl P ω'} ↦
          max (shortTermValue P hP S q T (t₀ + h)
                (shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh0)
                  ω'.1 (ω'.2.on_Icc ht₀.1.le) x₀ (t₀ + h)))
            (sSup (shortTermConstraintPenalty S ∘
              shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh0)
                ω'.1 (ω'.2.on_Icc ht₀.1.le) x₀ '' Icc t₀ (t₀ + h)))) := by
        refine ⟨shortTermConstraintPenalty S x₀, ?_⟩
        rintro _ ⟨ω', rfl⟩
        refine le_max_of_le_right ?_
        exact le_csSup (bddAbove_shortTermConstraint_image hP S q t₀ (t₀ + h)
          (le_add_of_nonneg_right hh0) (ω'.2.on_Icc ht₀.1.le) x₀)
          ⟨t₀, ⟨le_rfl, le_add_of_nonneg_right hh0⟩,
            by simp only [Function.comp_apply, shortTermTraj_initial]⟩
      have hv_max : shortTermValue P hP S q T t₀ x₀ ≤
          max (shortTermValue P hP S q T (t₀ + h) (xh (t₀ + h)))
            (sSup (shortTermConstraintPenalty S ∘ xh '' Icc t₀ (t₀ + h))) := by
        rw [hdpp]
        exact csInf_le hBdd ⟨⟨ω, hω⟩, rfl⟩
      have hv_le_vh : shortTermValue P hP S q T t₀ x₀ ≤
          shortTermValue P hP S q T (t₀ + h) (xh (t₀ + h)) := by
        rcases le_max_iff.mp hv_max with h1 | h2
        · exact h1
        · exact absurd (h2.trans hsup_le) (not_le_of_gt hM'_lt)
      have hxh_eq : xh (t₀ + h) = yAux (t₀ + h) :=
        (hrest ⟨le_add_of_nonneg_right hh0, le_rfl⟩).trans hyAux_h.symm
      rw [hxh_eq] at hv_le_vh
      have hφ_le : φ t₀ (yAux t₀) ≤ φ (t₀ + h) (yAux (t₀ + h)) := by
        rw [hyAux_t₀, ← hvφ]
        exact hv_le_vh.trans hh_le
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hh0) (sub_nonneg.mpr hφ_le)
    have htend : Tendsto
        (fun h : ℝ ↦ h⁻¹ • (φ (t₀ + h) (yAux (t₀ + h)) - φ t₀ (yAux t₀))) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ φ t x₀) t₀ +
          inner ℝ (gradient (φ t₀) x₀) (shortTermField P q x₀ ω₀))) :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
        (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')
    rw [add_comm]
    exact ge_of_tendsto htend h_ev_slope

/-- Viscosity supersolution property of `shortTermValue` (`main.tex:528–556`). -/
theorem shortTermValue_isEvolutiveObstacleHJSupersolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (_hS : S.Valid)
    (_hp_min : 0 < S.prodMin) (_hi_min : 0 < S.invMin) {q T : ℝ} (_hT : 0 < T) :
    HamiltonJacobi.IsEvolutiveObstacleHJSupersolutionOn (shortTermHamiltonian P q)
      (shortTermConstraintPenalty S) (Ioo 0 T) Set.univ (shortTermValue P hP S q T) := by
  rw [HamiltonJacobi.isEvolutiveObstacleHJSupersolutionOn_iff]
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff,
    nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht.1, ht.2.1⟩)] at ht
  rcases ht with ⟨ht₀, _, hvφ, hle⟩
  refine le_min ?_ (sub_nonneg.mpr
    (shortTermConstraintPenalty_le_shortTermValue hP hp S q T t₀ ht₀.1.le ht₀.2.le x₀))
  rw [neg_add_eq_sub, sub_nonneg]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set dt := deriv (fun t ↦ φ t x₀) t₀
  set ζ := gradient (φ t₀) x₀
  have hL := hasFDerivAt_uncurry_split hφ
  let Cx := (shortTermFieldBound P q + shortTermFieldLip P * ‖x₀‖) *
    Real.exp (shortTermFieldLip P * T)
  have hCx_nn : 0 ≤ Cx := mul_nonneg (add_nonneg (shortTermFieldBound_nonneg hP q)
    (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg x₀))) (Real.exp_nonneg _)
  let Mprod := max (1 : ℝ) Cx
  have hMprod_pos : 0 < Mprod := lt_of_lt_of_le one_pos (le_max_left 1 Cx)
  let δ := ε / (2 * Mprod)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hMprod_pos)
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hL.isLittleO hδ)
  obtain ⟨r₂, hr₂, hr₂_le⟩ := Metric.mem_nhds_iff.mp hle
  let Klip := ‖ζ‖ * shortTermFieldLip P * Cx
  have hKlip_nn : 0 ≤ Klip := mul_nonneg (mul_nonneg (norm_nonneg ζ)
    (shortTermFieldLip_nonneg P)) hCx_nn
  let h := min ((T - t₀) / 2)
    (min (min r₁ r₂ / (2 * Mprod)) (min (ε / (4 * (Klip + 1))) (ε / 4)))
  have hh_pos : 0 < h := lt_min (half_pos (sub_pos.mpr ht₀.2))
    (lt_min (div_pos (lt_min hr₁ hr₂) (mul_pos two_pos hMprod_pos))
      (lt_min (div_pos hε (mul_pos (by norm_num) (by linarith))) (div_pos hε (by norm_num))))
  have hh_T : t₀ + h ≤ T := by
    have : h ≤ (T - t₀) / 2 := min_le_left _ _
    linarith [ht₀.2]
  have hh_r₁ : Mprod * h < r₁ := by
    have h1 : h ≤ min r₁ r₂ / (2 * Mprod) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Mprod * h ≤ min r₁ r₂ / 2 := by
      calc Mprod * h ≤ Mprod * (min r₁ r₂ / (2 * Mprod)) :=
            mul_le_mul_of_nonneg_left h1 hMprod_pos.le
        _ = min r₁ r₂ / 2 := by field_simp
    exact h2.trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left r₁ r₂))
  have hh_r₂ : Mprod * h < r₂ := by
    have h1 : h ≤ min r₁ r₂ / (2 * Mprod) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : Mprod * h ≤ min r₁ r₂ / 2 := by
      calc Mprod * h ≤ Mprod * (min r₁ r₂ / (2 * Mprod)) :=
            mul_le_mul_of_nonneg_left h1 hMprod_pos.le
        _ = min r₁ r₂ / 2 := by field_simp
    exact h2.trans_lt ((half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right r₁ r₂))
  have hh_Klip : Klip * h ≤ ε / 4 := by
    have h1 : h ≤ ε / (4 * (Klip + 1)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc Klip * h ≤ (Klip + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
      _ ≤ (Klip + 1) * (ε / (4 * (Klip + 1))) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε / 4 := by field_simp
  have hh_eps : h ≤ ε / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl hP hp
  have hdpp := shortTermValue_dpp hP hp S q T t₀ h ht₀.1.le hh_pos.le hh_T x₀
  have hBdd_dpp : BddBelow (Set.range fun ω :
      {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermValue P hP S q T (t₀ + h)
            (shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
              ω.1 (ω.2.on_Icc ht₀.1.le) x₀ (t₀ + h)))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
            ω.1 (ω.2.on_Icc ht₀.1.le) x₀ '' Icc t₀ (t₀ + h)))) := by
    refine ⟨shortTermConstraintPenalty S x₀, ?_⟩
    rintro _ ⟨ω, rfl⟩
    exact le_max_of_le_right (le_csSup (bddAbove_shortTermConstraint_image hP S q t₀ (t₀ + h)
      (le_add_of_nonneg_right hh_pos.le) (ω.2.on_Icc ht₀.1.le) x₀)
      ⟨t₀, ⟨le_rfl, le_add_of_nonneg_right hh_pos.le⟩, by simp [shortTermTraj_initial]⟩)
  have hlt_dpp : sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermValue P hP S q T (t₀ + h)
            (shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
              ω.1 (ω.2.on_Icc ht₀.1.le) x₀ (t₀ + h)))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
            ω.1 (ω.2.on_Icc ht₀.1.le) x₀ '' Icc t₀ (t₀ + h)))) <
      shortTermValue P hP S q T t₀ x₀ + h ^ 2 := by
    rw [← hdpp]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hh_pos)
  obtain ⟨_, ⟨ω, rfl⟩, hω_lt⟩ := (csInf_lt_iff hBdd_dpp ⟨_, ω₀, rfl⟩).mp hlt_dpp
  let x := shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
    ω.1 (ω.2.on_Icc ht₀.1.le) x₀
  have hv_lt : shortTermValue P hP S q T (t₀ + h) (x (t₀ + h)) <
      shortTermValue P hP S q T t₀ x₀ + h ^ 2 :=
    lt_of_le_of_lt (le_max_left _ _) hω_lt
  have hx_disp : ∀ r ∈ Icc t₀ (t₀ + h), ‖x r - x₀‖ ≤ Cx * (r - t₀) := fun r hr ↦ by
    have hdisp := norm_shortTermTraj_sub_initial_le P hP q t₀ (t₀ + h)
      (le_add_of_nonneg_right hh_pos.le) ω.1 (ω.2.on_Icc ht₀.1.le) x₀ r hr
    have hexp : Real.exp (shortTermFieldLip P * (r - t₀)) ≤
        Real.exp (shortTermFieldLip P * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.2, hh_T, ht₀.1])
        (shortTermFieldLip_nonneg P))
    have hC_nn : 0 ≤ shortTermFieldBound P q + shortTermFieldLip P * ‖x₀‖ :=
      add_nonneg (shortTermFieldBound_nonneg hP q)
        (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg x₀))
    calc ‖x r - x₀‖
      _ ≤ (shortTermFieldBound P q + shortTermFieldLip P * ‖x₀‖) *
            Real.exp (shortTermFieldLip P * (r - t₀)) * (r - t₀) := hdisp
      _ ≤ Cx * (r - t₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC_nn)
            (sub_nonneg.mpr hr.1)
  have hxh_norm : ‖x (t₀ + h) - x₀‖ ≤ Cx * h := by
    simpa only [add_sub_cancel_left] using hx_disp (t₀ + h) ⟨by linarith [hh_pos], le_rfl⟩
  have hp_dist : dist (t₀ + h, x (t₀ + h)) (t₀, x₀) ≤ Mprod * h := by
    rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos, dist_eq_norm]
    exact max_le (le_mul_of_one_le_left hh_pos.le (le_max_left 1 Cx))
      (hxh_norm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Cx) hh_pos.le))
  have hφ_le_v : φ (t₀ + h) (x (t₀ + h)) ≤ shortTermValue P hP S q T (t₀ + h) (x (t₀ + h)) :=
    hr₂_le (Metric.mem_ball.mpr (hp_dist.trans_lt hh_r₂))
  have hL_err := hr₁_bound (hp_dist.trans_lt hh_r₁)
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.norm_eq_abs] at hL_err
  have hL_eval : ((dt • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) +
      (innerSL ℝ ζ).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))))
      ((t₀ + h, x (t₀ + h)) - (t₀, x₀)) = dt * h + inner ℝ ζ (x (t₀ + h) - x₀) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply]
    change dt * (t₀ + h - t₀) + inner ℝ ζ (x (t₀ + h) - x₀) = dt * h + inner ℝ ζ (x (t₀ + h) - x₀)
    rw [add_sub_cancel_left]
  rw [hL_eval] at hL_err
  have hdt_mul : dt * h ≤ -inner ℝ ζ (x (t₀ + h) - x₀) + (ε / 2) * h + h ^ 2 := by
    have h1 := (abs_le.mp hL_err).1
    rw [← dist_eq_norm] at h1
    have h2 : -δ * dist (t₀ + h, x (t₀ + h)) (t₀, x₀) ≥ -(ε / 2) * h := by
      have hdm : δ * dist (t₀ + h, x (t₀ + h)) (t₀, x₀) ≤ δ * (Mprod * h) :=
        mul_le_mul_of_nonneg_left hp_dist hδ.le
      have hdm2 : δ * (Mprod * h) = (ε / 2) * h := by dsimp only [δ]; field_simp
      linarith
    linarith [hvφ, hφ_le_v, hv_lt]
  have hint_field : IntervalIntegrable
      (fun r ↦ shortTermField P q (x r) (ω.1 r)) volume t₀ (t₀ + h) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hh_pos.le)).mpr
      ((isCaratheodoryLipschitzOn_shortTermField hP q (le_add_of_nonneg_right hh_pos.le)
        (ω.2.on_Icc ht₀.1.le)).integrableOn_comp
        (continuousOn_shortTermTraj P hP q t₀ (t₀ + h) (le_add_of_nonneg_right hh_pos.le)
          ω.1 (ω.2.on_Icc ht₀.1.le) x₀))
  have hsub : x (t₀ + h) - x₀ =
      ∫ r in t₀..(t₀ + h), shortTermField P q (x r) (ω.1 r) :=
    sub_eq_of_eq_add' (shortTermTraj_eq_add_intervalIntegral P hP q t₀ (t₀ + h)
      (le_add_of_nonneg_right hh_pos.le) ω.1 (ω.2.on_Icc ht₀.1.le) x₀ (t₀ + h)
      ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
  have hinner_int : -inner ℝ ζ (x (t₀ + h) - x₀) =
      ∫ r in t₀..(t₀ + h), -inner ℝ (shortTermField P q (x r) (ω.1 r)) ζ := by
    have hcomm := (innerSL ℝ ζ).intervalIntegral_comp_comm hint_field
    rw [← hsub, innerSL_apply_apply] at hcomm
    rw [← hcomm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm]
  have hBdd_H : BddAbove ((fun w ↦ -inner ℝ (shortTermField P q x₀ w) ζ) ''
      shortTermControlBox P) :=
    ((isCompact_shortTermControlBox P).image
      (((continuous_shortTermField P q).comp
        (continuous_const.prodMk continuous_id)).inner continuous_const).neg).bddAbove
  have hint_le : -inner ℝ ζ (x (t₀ + h) - x₀) ≤
      (shortTermHamiltonian P q x₀ ζ + Klip * h) * h := by
    rw [hinner_int]
    have hmono : (∫ r in t₀..(t₀ + h), -inner ℝ (shortTermField P q (x r) (ω.1 r)) ζ) ≤
        ∫ _ in t₀..(t₀ + h), (shortTermHamiltonian P q x₀ ζ + Klip * h) := by
      refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh_pos.le)
        (((intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hh_pos.le)).mpr
          ((innerSL ℝ ζ).integrable_comp
            ((intervalIntegrable_iff_integrableOn_Icc_of_le
              (le_add_of_nonneg_right hh_pos.le)).mp
              hint_field))).neg.congr fun r _ ↦ by
          simp only [real_inner_comm]; rfl)
        intervalIntegrable_const fun r hr ↦ ?_
      have hω_mem : ω.1 r ∈ shortTermControlBox P := ω.2.2 r (ht₀.1.le.trans hr.1)
      have hH_le : -inner ℝ (shortTermField P q x₀ (ω.1 r)) ζ ≤
          shortTermHamiltonian P q x₀ ζ := by
        rw [shortTermHamiltonian_def]
        exact le_csSup hBdd_H ⟨ω.1 r, hω_mem, rfl⟩
      have herr_r : -inner ℝ (shortTermField P q (x r) (ω.1 r)) ζ -
          (-inner ℝ (shortTermField P q x₀ (ω.1 r)) ζ) ≤ Klip * h := by
        rw [sub_neg_eq_add, neg_add_eq_sub, ← inner_sub_left]
        calc inner ℝ (shortTermField P q x₀ (ω.1 r) - shortTermField P q (x r) (ω.1 r)) ζ
          _ ≤ ‖shortTermField P q x₀ (ω.1 r) - shortTermField P q (x r) (ω.1 r)‖ * ‖ζ‖ :=
              real_inner_le_norm _ _
          _ ≤ (shortTermFieldLip P * ‖x₀ - x r‖) * ‖ζ‖ :=
              mul_le_mul_of_nonneg_right (norm_shortTermField_sub_le P q x₀ (x r) (ω.1 r))
                (norm_nonneg ζ)
          _ = ‖ζ‖ * shortTermFieldLip P * ‖x r - x₀‖ := by rw [norm_sub_rev]; ring
          _ ≤ ‖ζ‖ * shortTermFieldLip P * (Cx * (r - t₀)) :=
              mul_le_mul_of_nonneg_left (hx_disp r hr)
                (mul_nonneg (norm_nonneg ζ) (shortTermFieldLip_nonneg P))
          _ ≤ Klip * h := by
              dsimp only [Klip]
              have hCx_h : Cx * (r - t₀) ≤ Cx * h :=
                mul_le_mul_of_nonneg_left (by linarith [hr.2]) hCx_nn
              calc ‖ζ‖ * shortTermFieldLip P * (Cx * (r - t₀))
                _ ≤ ‖ζ‖ * shortTermFieldLip P * (Cx * h) :=
                    mul_le_mul_of_nonneg_left hCx_h
                      (mul_nonneg (norm_nonneg ζ) (shortTermFieldLip_nonneg P))
                _ = ‖ζ‖ * shortTermFieldLip P * Cx * h := by ring
      linarith
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
      mul_comm h] using hmono
  have hmul_le : dt * h ≤ (shortTermHamiltonian P q x₀ ζ + Klip * h + ε / 2 + h) * h := by
    calc dt * h ≤ -inner ℝ ζ (x (t₀ + h) - x₀) + (ε / 2) * h + h ^ 2 := hdt_mul
      _ ≤ (shortTermHamiltonian P q x₀ ζ + Klip * h) * h + (ε / 2) * h + h ^ 2 := by linarith
      _ = (shortTermHamiltonian P q x₀ ζ + Klip * h + ε / 2 + h) * h := by ring
  have hdt_le : dt ≤ shortTermHamiltonian P q x₀ ζ + Klip * h + ε / 2 + h :=
    le_of_mul_le_mul_right hmul_le hh_pos
  linarith

/-- Viscosity solution property of `shortTermValue` (`main.tex:504–573`). -/
theorem shortTermValue_isEvolutiveObstacleHJSolutionOn {P : ProductionParameters}
    (hP : P.Nonneg) (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) {q T : ℝ} (hT : 0 < T) :
    HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn (shortTermHamiltonian P q)
      (shortTermConstraintPenalty S) (Ioo 0 T) Set.univ (shortTermValue P hP S q T) :=
  HamiltonJacobi.isEvolutiveObstacleHJSolutionOn_iff.mpr
    ⟨shortTermValue_isEvolutiveObstacleHJSubsolutionOn hP hp hS hp_min hi_min hT,
      shortTermValue_isEvolutiveObstacleHJSupersolutionOn hP hp hS hp_min hi_min hT⟩

/-- Uniqueness of the continuous viscosity solution to the short-term obstacle HJB equation
(`main.tex:504–592`). -/
theorem shortTermValue_unique {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid)
    (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin) {q T : ℝ} (hT : 0 < T)
    (w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Set.univ))
    (hw_growth : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 2),
      |w t x| ≤ M * (1 + ‖x‖))
    (hw_sol : HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn (shortTermHamiltonian P q)
      (shortTermConstraintPenalty S) (Ioo 0 T) Set.univ w)
    (hw_term : ∀ x : EuclideanSpace ℝ (Fin 2),
      w T x = max (shortTermTargetPenalty S x) (shortTermConstraintPenalty S x)) :
    ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 2), w t x = shortTermValue P hP S q T t x := by
  obtain ⟨M₁, hM₁⟩ := hw_growth
  obtain ⟨M₂, hM₂⟩ := abs_shortTermValue_le_growth hP hp S q T
  let C₁ := max (shortTermFieldBound P q) (shortTermFieldLip P)
  refine HamiltonJacobi.eq_of_isEvolutiveObstacleHJSolutionOn (L := shortTermFieldLip P)
    (C₁ := C₁) (M := M₁ + M₂) hT ?_ ?_ (continuous_shortTermConstraintPenalty hp_min hi_min)
    hw_cont (continuousOn_shortTermValue hP hp hS hp_min hi_min q T) ?_ hw_sol
    (shortTermValue_isEvolutiveObstacleHJSolutionOn hP hp hS hp_min hi_min hT) ?_
  · intro x y p
    have h1 := abs_shortTermHamiltonian_sub_le_left hP hp q x y p
    have hle : shortTermFieldLip P * ‖p‖ ≤ shortTermFieldLip P * (1 + ‖p‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (shortTermFieldLip_nonneg P)
    exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · intro x p₁ p₂
    have h1 := abs_shortTermHamiltonian_sub_le_right hP hp q x p₁ p₂
    have hC1 : shortTermFieldBound P q + shortTermFieldLip P * ‖x‖ ≤ C₁ * (1 + ‖x‖) := by
      have hb : shortTermFieldBound P q ≤ C₁ := le_max_left _ _
      have hl : shortTermFieldLip P ≤ C₁ := le_max_right _ _
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
  · intro t ht x
    calc |w t x| + |shortTermValue P hP S q T t x|
      _ ≤ M₁ * (1 + ‖x‖) + M₂ * (1 + ‖x‖) := add_le_add (hM₁ t ht x) (hM₂ t ht x)
      _ = (M₁ + M₂) * (1 + ‖x‖) := by ring
  · intro x
    exact (hw_term x).trans (shortTermValue_terminal hP hp S q T hT.le x).symm

end EvolutiveHJB

/-! ### 3. Section 6.1 Figure 3 / Table 1 Non-Vacuity Witness -/

section Table1Witness

private noncomputable def table1ExProd (t : ℝ) : ℝ :=
  36 / 11 + Real.exp (-0.1 * t) *
    ((2.5 - 36 / 11) * Real.cos (t / Real.sqrt 10) +
      (-(2.5 - 140 / 11) / Real.sqrt 10) * Real.sin (t / Real.sqrt 10))

private noncomputable def table1ExInv (t : ℝ) : ℝ :=
  140 / 11 + Real.exp (-0.1 * t) * Real.sqrt 10 *
    ((2.5 - 36 / 11) * Real.sin (t / Real.sqrt 10) -
      (-(2.5 - 140 / 11) / Real.sqrt 10) * Real.cos (t / Real.sqrt 10))

private lemma hasDerivAt_table1ExProd (t : ℝ) :
    HasDerivAt table1ExProd
      (table1Params.α * linearDemand table1Params.ρ table1Params.a table1Params.b table1Params.c
        110 1 40 - table1Params.β * table1ExInv t - table1Params.γ * table1ExProd t) t := by
  let s := Real.sqrt 10
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s * s = 10 := Real.mul_self_sqrt (by norm_num)
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-0.1 * r)) (Real.exp (-0.1 * t) * (-0.1)) t := by
    convert (Real.hasDerivAt_exp (-0.1 * t)).comp t ((hasDerivAt_id t).const_mul (-0.1)) using 1
    · funext r; rfl
    · ring
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (r / s)) (-Real.sin (t / s) * (1 / s)) t := by
    convert (Real.hasDerivAt_cos (t / s)).comp t ((hasDerivAt_id t).div_const s) using 1
    funext r; simp [div_eq_mul_inv]
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (r / s)) (Real.cos (t / s) * (1 / s)) t := by
    convert (Real.hasDerivAt_sin (t / s)).comp t ((hasDerivAt_id t).div_const s) using 1
    funext r; simp [div_eq_mul_inv]
  have hu : HasDerivAt (fun r : ℝ ↦ (2.5 - 36 / 11) * Real.cos (r / s) +
        (-(2.5 - 140 / 11) / s) * Real.sin (r / s))
      ((2.5 - 36 / 11) * (-Real.sin (t / s) * (1 / s)) +
        (-(2.5 - 140 / 11) / s) * (Real.cos (t / s) * (1 / s))) t :=
    (hcos.const_mul _).add (hsin.const_mul _)
  have hprod := (hexp.mul hu).const_add (36 / 11 : ℝ)
  refine hprod.congr_deriv ?_
  rw [table1Params_def, linearDemand_def]
  simp only [table1ExProd, table1ExInv]
  change Real.exp (-0.1 * t) * (-0.1) *
      ((2.5 - 36 / 11) * Real.cos (t / s) + (-(2.5 - 140 / 11) / s) * Real.sin (t / s)) +
    Real.exp (-0.1 * t) * ((2.5 - 36 / 11) * (-Real.sin (t / s) * (1 / s)) +
      (-(2.5 - 140 / 11) / s) * (Real.cos (t / s) * (1 / s))) =
    0.8 * (0.2 * 1 * (20 - 0.2 * 110 + 0.3 * 40)) -
      0.1 * (140 / 11 + Real.exp (-0.1 * t) * s *
        ((2.5 - 36 / 11) * Real.sin (t / s) - (-(2.5 - 140 / 11) / s) * Real.cos (t / s))) -
      0.1 * (36 / 11 + Real.exp (-0.1 * t) *
        ((2.5 - 36 / 11) * Real.cos (t / s) + (-(2.5 - 140 / 11) / s) * Real.sin (t / s)))
  field_simp [hs_pos.ne']
  ring_nf
  have hs2 : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 10 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 10 * s := by rw [hs2]
  simp only [hs2, hs3]
  ring

private lemma hasDerivAt_table1ExInv (t : ℝ) :
    HasDerivAt table1ExInv
      (table1ExProd t - linearDemand table1Params.ρ table1Params.a table1Params.b table1Params.c
        110 1 40 - table1Params.θ * table1ExInv t) t := by
  let s := Real.sqrt 10
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s * s = 10 := Real.mul_self_sqrt (by norm_num)
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-0.1 * r) * s)
      (Real.exp (-0.1 * t) * (-0.1) * s) t := by
    convert ((Real.hasDerivAt_exp (-0.1 * t)).comp t
      ((hasDerivAt_id t).const_mul (-0.1))).mul_const s using 1
    · funext r; simp [mul_comm]
    · ring
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (r / s)) (-Real.sin (t / s) * (1 / s)) t := by
    convert (Real.hasDerivAt_cos (t / s)).comp t ((hasDerivAt_id t).div_const s) using 1
    funext r; simp [div_eq_mul_inv]
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (r / s)) (Real.cos (t / s) * (1 / s)) t := by
    convert (Real.hasDerivAt_sin (t / s)).comp t ((hasDerivAt_id t).div_const s) using 1
    funext r; simp [div_eq_mul_inv]
  have hv : HasDerivAt (fun r : ℝ ↦ (2.5 - 36 / 11) * Real.sin (r / s) -
        (-(2.5 - 140 / 11) / s) * Real.cos (r / s))
      ((2.5 - 36 / 11) * (Real.cos (t / s) * (1 / s)) -
        (-(2.5 - 140 / 11) / s) * (-Real.sin (t / s) * (1 / s))) t :=
    (hsin.const_mul _).sub (hcos.const_mul _)
  have hprod := (hexp.mul hv).const_add (140 / 11 : ℝ)
  refine hprod.congr_deriv ?_
  rw [table1Params_def, linearDemand_def]
  simp only [table1ExProd, table1ExInv]
  change Real.exp (-0.1 * t) * (-0.1) * s *
      ((2.5 - 36 / 11) * Real.sin (t / s) - (-(2.5 - 140 / 11) / s) * Real.cos (t / s)) +
    Real.exp (-0.1 * t) * s * ((2.5 - 36 / 11) * (Real.cos (t / s) * (1 / s)) -
      (-(2.5 - 140 / 11) / s) * (-Real.sin (t / s) * (1 / s))) =
    (36 / 11 + Real.exp (-0.1 * t) *
      ((2.5 - 36 / 11) * Real.cos (t / s) + (-(2.5 - 140 / 11) / s) * Real.sin (t / s))) -
      0.2 * 1 * (20 - 0.2 * 110 + 0.3 * 40) -
      0.1 * (140 / 11 + Real.exp (-0.1 * t) * s *
        ((2.5 - 36 / 11) * Real.sin (t / s) - (-(2.5 - 140 / 11) / s) * Real.cos (t / s)))
  field_simp [hs_pos.ne']
  ring_nf

private lemma table1Ex_bounds_on_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    table1ExProd t ∈ Icc (1 : ℝ) 4 ∧ table1ExInv t ∈ Icc (1 : ℝ) 4 := by
  let s := Real.sqrt 10
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ge1 : (1 : ℝ) ≤ s := Real.one_le_sqrt.mpr (by norm_num)
  have hs_sq : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  set x := t / s
  have hx0 : 0 ≤ x := div_nonneg ht.1 hs_pos.le
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (ht.2.trans hs_ge1) hs_pos.le
  have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hcos_bnd := Real.cos_bound hx_abs
  rw [abs_of_nonneg hx0] at hcos_bnd
  have hx2_le : x ^ 2 ≤ 1 / 10 := by
    rw [div_pow, hs_sq]; exact div_le_div_of_nonneg_right (by nlinarith [ht.1, ht.2]) (by norm_num)
  have hx4_le : x ^ 4 ≤ 1 / 100 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg x]
  have hcos_lo : 1823 / 1920 ≤ Real.cos x := by linarith [(abs_le.mp hcos_bnd).1]
  have hcos_hi : Real.cos x ≤ 1 := Real.cos_le_one x
  have hsin_bnd := Real.sin_bound hx_abs
  rw [abs_of_nonneg hx0] at hsin_bnd
  have hsin_lo : 0 ≤ Real.sin x := by
    have h1 := (abs_le.mp hsin_bnd).1
    have h3 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
    have h5 : x ^ 5 ≤ x := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith
  have hsin_hi : Real.sin x ≤ x := by
    have h2 := (abs_le.mp hsin_bnd).2
    have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    have h35 : x ^ 5 ≤ x ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith
  let e : ℝ := Real.exp (-0.1 * t)
  have he_lo : 9 / 10 ≤ e := by
    have hadd : 1 + -0.1 * t ≤ e := by simpa [e, add_comm] using Real.add_one_le_exp (-0.1 * t)
    linarith [ht.2]
  have he_hi : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  set sn := Real.sin x / s
  have hsn_lo : 0 ≤ sn := div_nonneg hsin_lo hs_pos.le
  have hsn_hi : sn ≤ 1 / 10 := by
    calc Real.sin x / s ≤ (t / s) / s := div_le_div_of_nonneg_right hsin_hi hs_pos.le
      _ = t / s ^ 2 := by ring
      _ = t / 10 := by rw [hs_sq]
      _ ≤ 1 / 10 := by linarith [ht.2]
  have hprod_eq : table1ExProd t =
      36 / 11 - (17 / 22) * (e * Real.cos x) + (225 / 22) * (e * sn) := by
    simp only [table1ExProd, e, sn, x, s]; ring
  have hinv_eq : table1ExInv t =
      140 / 11 - (170 / 22) * (e * sn) - (225 / 22) * (e * Real.cos x) := by
    have hs_mul : s * (1 / s) = 1 := mul_one_div_cancel hs_pos.ne'
    have h10 : Real.sqrt 10 * Real.sin (t / Real.sqrt 10) =
        10 * (Real.sin (t / Real.sqrt 10) / Real.sqrt 10) := by
      field_simp [hs_pos.ne']; linear_combination Real.sin (t / Real.sqrt 10) * hs_sq
    simp only [table1ExInv, e, sn, x, s]
    calc 140 / 11 + Real.exp (-0.1 * t) * Real.sqrt 10 *
          ((2.5 - 36 / 11) * Real.sin (t / Real.sqrt 10) -
            (-(2.5 - 140 / 11) / Real.sqrt 10) * Real.cos (t / Real.sqrt 10))
      _ = 140 / 11 - (17 / 22) * Real.exp (-0.1 * t) *
            (Real.sqrt 10 * Real.sin (t / Real.sqrt 10)) -
          (225 / 22) * (Real.sqrt 10 * (1 / Real.sqrt 10)) *
            (Real.exp (-0.1 * t) * Real.cos (t / Real.sqrt 10)) := by ring
      _ = 140 / 11 - (170 / 22) * (Real.exp (-0.1 * t) * (Real.sin (t / Real.sqrt 10) /
            Real.sqrt 10)) - (225 / 22) * (Real.exp (-0.1 * t) * Real.cos (t / Real.sqrt 10)) := by
          rw [h10, hs_mul]; ring
  have hec_lo : (9 / 10) * (1823 / 1920) ≤ e * Real.cos x := by nlinarith
  have hec_hi : e * Real.cos x ≤ 1 := by nlinarith
  have hesn_lo : 0 ≤ e * sn := by nlinarith
  have hesn_hi : e * sn ≤ 1 / 10 := by nlinarith
  rw [hprod_eq, hinv_eq]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma table1Ex_at_one_mem_target :
    table1ExProd 1 ∈ Icc (3 : ℝ) 4 ∧ table1ExInv 1 ∈ Icc (3 : ℝ) 4 := by
  have h1 := table1Ex_bounds_on_Icc ⟨zero_le_one, le_rfl⟩
  let s := Real.sqrt 10
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ge1 : (1 : ℝ) ≤ s := Real.one_le_sqrt.mpr (by norm_num)
  have hs_sq : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  set w := 1 / s
  have hw0 : 0 ≤ w := div_nonneg zero_le_one hs_pos.le
  have hw1 : w ≤ 1 := div_le_one_of_le₀ hs_ge1 hs_pos.le
  have hw_abs : |w| ≤ 1 := by rw [abs_of_nonneg hw0]; exact hw1
  have hw2 : w ^ 2 = 1 / 10 := by rw [div_pow, one_pow, hs_sq]
  have hw4 : w ^ 4 = 1 / 100 := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2]; norm_num
  have hcos_bnd := Real.cos_bound hw_abs
  rw [abs_of_nonneg hw0, hw2, hw4] at hcos_bnd
  have hcos_hi : Real.cos w ≤ 365 / 384 := by linarith [(abs_le.mp hcos_bnd).2]
  have hsin_bnd := Real.sin_bound hw_abs
  rw [abs_of_nonneg hw0] at hsin_bnd
  have hw3 : w ^ 3 = w / 10 := by rw [show w ^ 3 = w ^ 2 * w by ring, hw2]; ring
  have hw5 : w ^ 5 = w / 100 := by rw [show w ^ 5 = w ^ 4 * w by ring, hw4]; ring
  rw [hw3, hw5] at hsin_bnd
  have hsin_lo : (1229 / 1250) * w ≤ Real.sin w := by linarith [(abs_le.mp hsin_bnd).1]
  have hsin_hi : Real.sin w ≤ w := by linarith [(abs_le.mp hsin_bnd).2]
  let e : ℝ := Real.exp (-0.1 * 1)
  have he_lo : 9 / 10 ≤ e := by
    have hadd : 1 + -0.1 * 1 ≤ e := by simpa [e, add_comm] using Real.add_one_le_exp (-0.1 * 1)
    linarith
  have he_pos : 0 < e := Real.exp_pos _
  have he_hi : e ≤ 10 / 11 := by
    have hexp_pos : (11 / 10 : ℝ) ≤ Real.exp 0.1 := by linarith [Real.add_one_le_exp (0.1 : ℝ)]
    rw [show e = (Real.exp 0.1)⁻¹ by simp only [e, mul_one, Real.exp_neg]]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hsn_lo : 1229 / 12500 ≤ Real.sin w / s := by
    have hlhs : (1229 / 12500 : ℝ) = ((1229 / 1250) * w) / s := by
      dsimp only [w]; rw [mul_one_div, div_div, show s * s = s ^ 2 by ring, hs_sq]; norm_num
    exact hlhs.symm ▸ div_le_div_of_nonneg_right hsin_lo hs_pos.le
  have hsn_hi : Real.sin w / s ≤ 1 / 10 := by
    have hrhs : w / s = 1 / 10 := by
      dsimp only [w]; rw [div_div, show s * s = s ^ 2 by ring, hs_sq]
    exact (div_le_div_of_nonneg_right hsin_hi hs_pos.le).trans_eq hrhs
  have hprod_ge : 3 ≤ table1ExProd 1 := by
    have hprod_eq : table1ExProd 1 =
        36 / 11 - (17 / 22) * (e * Real.cos w) + (225 / 22) * (e * (Real.sin w / s)) := by
      simp only [table1ExProd, e, w, s]; ring
    have hec_hi : e * Real.cos w ≤ 1 := by nlinarith [Real.cos_le_one w]
    have hesn_lo : (9 / 10) * (1229 / 12500) ≤ e * (Real.sin w / s) := by nlinarith
    rw [hprod_eq]; linarith
  have hinv_ge : 3 ≤ table1ExInv 1 := by
    have hs_mul : s * (1 / s) = 1 := mul_one_div_cancel hs_pos.ne'
    have h10 : Real.sqrt 10 * Real.sin (1 / Real.sqrt 10) =
        10 * (Real.sin (1 / Real.sqrt 10) / Real.sqrt 10) := by
      field_simp [hs_pos.ne']; linear_combination Real.sin (1 / Real.sqrt 10) * hs_sq
    have hinv_eq : table1ExInv 1 =
        140 / 11 - (170 / 22) * (e * (Real.sin w / s)) - (225 / 22) * (e * Real.cos w) := by
      simp only [table1ExInv, e, w, s]
      calc 140 / 11 + Real.exp (-0.1 * 1) * Real.sqrt 10 *
            ((2.5 - 36 / 11) * Real.sin (1 / Real.sqrt 10) -
              (-(2.5 - 140 / 11) / Real.sqrt 10) * Real.cos (1 / Real.sqrt 10))
        _ = 140 / 11 -
          (17 / 22) * Real.exp (-0.1 * 1) * (Real.sqrt 10 * Real.sin (1 / Real.sqrt 10))
            - (225 / 22) * (Real.sqrt 10 * (1 / Real.sqrt 10)) *
              (Real.exp (-0.1 * 1) * Real.cos (1 / Real.sqrt 10)) := by ring
        _ = 140 / 11 - (170 / 22) * (Real.exp (-0.1 * 1) * (Real.sin (1 / Real.sqrt 10) /
              Real.sqrt 10)) -
                (225 / 22) * (Real.exp (-0.1 * 1) * Real.cos (1 / Real.sqrt 10)) := by
            rw [h10, hs_mul]; ring
    have hesn_hi : e * (Real.sin w / s) ≤ 1 / 10 := by nlinarith
    have hec_hi : e * Real.cos w ≤ (10 / 11) * (365 / 384) := by
      have hcos_nn : 0 ≤ Real.cos w := by linarith [(abs_le.mp hcos_bnd).1]
      nlinarith
    rw [hinv_eq]; linarith
  exact ⟨⟨hprod_ge, h1.1.2⟩, ⟨hinv_ge, h1.2.2⟩⟩

/-- Non-vacuity witness for Table 1 / Figure 3 (`main.tex:985`): starting from
`(2.5, 2.5) ∈ K̂ \ C`, the constant control `(110, 1)` steers the short-term trajectory into
`C = [3, 4] × [3, 4]` at `T = 1` while remaining inside `K̂ = [1, 4] × [1, 4]` on `[0, 1]`, so
`(2.5, 2.5) ∈ Cap_c(0)` and `v(0, (2.5, 2.5)) ≤ 0`. -/
theorem table1_shortTerm_nonvacuous :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(2.5 : ℝ), 2.5]
    y ∈ shortTermConstraintSet table1ShortTermConstraints ∧
      y ∉ shortTermTargetSet table1ShortTermConstraints ∧
      y ∈ shortTermCaptureBasin table1Params table1Params_nonneg table1ShortTermConstraints 40 1 0 ∧
      shortTermValue table1Params table1Params_nonneg table1ShortTermConstraints 40 1 0 y ≤ 0 := by
  intro y
  have hy_K : y ∈ shortTermConstraintSet table1ShortTermConstraints := by
    rw [mem_shortTermConstraintSet_iff, table1ShortTermConstraints_def]
    simp only [mem_Icc, y, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hy_notC : y ∉ shortTermTargetSet table1ShortTermConstraints := fun hm ↦ by
    have h := (mem_shortTermTargetSet_iff.mp hm).1.1
    rw [table1ShortTermConstraints_def] at h; simp only [y,
      Matrix.cons_val_zero] at h; norm_num at h
  have hy_dom : y ∈ shortTermStateDomain :=
    shortTermConstraintSet_subset_domain table1ShortTermConstraints_valid hy_K
  let ω₀ : ℝ × ℝ := (110, 1)
  have hω₀_box : ω₀ ∈ shortTermControlBox table1Params := by
    rw [mem_shortTermControlBox_iff, table1Params_def]; simp only [mem_Icc, ω₀]; norm_num
  let ω : ℝ → ℝ × ℝ := fun _ ↦ ω₀
  have hω_adm : IsAdmissibleShortTermControl table1Params ω := isBoxControl_const hω₀_box
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hvec_eq : ∀ a b : ℝ, !₂[a, b] = a • e₀ + b • e₁ := fun a b ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  let xEx : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ table1ExProd t • e₀ + table1ExInv t • e₁
  have hxEx0 : ∀ t : ℝ, xEx t 0 = table1ExProd t := fun t ↦ by simp [xEx, e₀, e₁]
  have hxEx1 : ∀ t : ℝ, xEx t 1 = table1ExInv t := fun t ↦ by simp [xEx, e₀, e₁]
  have hxEx_deriv : ∀ t : ℝ,
      HasDerivAt xEx (shortTermField table1Params 40 (xEx t) ω₀) t := fun t ↦ by
    refine ((hasDerivAt_table1ExProd t).smul_const e₀ |>.add
      ((hasDerivAt_table1ExInv t).smul_const e₁)).congr_deriv ?_
    have h0 : (table1Params.α * linearDemand table1Params.ρ table1Params.a table1Params.b
          table1Params.c 110 1 40 - table1Params.β * table1ExInv t -
          table1Params.γ * table1ExProd t) * e₀ 0 + (table1ExProd t - linearDemand
          table1Params.ρ table1Params.a table1Params.b table1Params.c 110 1 40 -
          table1Params.θ * table1ExInv t) * e₁ 0 =
        shortTermField table1Params 40 (xEx t) ω₀ 0 := by
      simp [e₀, e₁, shortTermField_apply_zero, hxEx0, hxEx1, ω₀]
    have h1 : (table1Params.α * linearDemand table1Params.ρ table1Params.a table1Params.b
          table1Params.c 110 1 40 - table1Params.β * table1ExInv t -
          table1Params.γ * table1ExProd t) * e₀ 1 + (table1ExProd t - linearDemand
          table1Params.ρ table1Params.a table1Params.b table1Params.c 110 1 40 -
          table1Params.θ * table1ExInv t) * e₁ 1 =
        shortTermField table1Params 40 (xEx t) ω₀ 1 := by
      simp [e₀, e₁, shortTermField_apply_one, hxEx0, hxEx1, ω₀]
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hxEx_cont : Continuous xEx :=
    continuous_iff_continuousAt.mpr fun t ↦ (hxEx_deriv t).continuousAt
  have hxEx_0 : xEx 0 = y := by
    have hp0 : table1ExProd 0 = 2.5 := by simp [table1ExProd]
    have hi0 : table1ExInv 0 = 2.5 := by
      have hs_pos : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
      simp only [table1ExInv, mul_zero, Real.exp_zero, zero_div, Real.sin_zero, Real.cos_zero,
        mul_one, zero_sub]
      field_simp [hs_pos.ne']; ring
    rw [show y = (2.5 : ℝ) • e₀ + (2.5 : ℝ) • e₁ from hvec_eq 2.5 2.5]; simp only [xEx, hp0, hi0]
  have htraj_eq : EqOn xEx (shortTermTraj table1Params table1Params_nonneg 40 0 1 zero_le_one
      ω (hω_adm.on_Icc le_rfl) y) (Icc 0 1) := by
    refine eqOn_shortTermTraj table1Params table1Params_nonneg 40 0 1 zero_le_one
      ω (hω_adm.on_Icc le_rfl) hxEx_cont.continuousOn fun s _ ↦ ?_
    have hint : IntervalIntegrable
        (fun r ↦ shortTermField table1Params 40 (xEx r) (ω r)) volume 0 s :=
      ((continuous_shortTermField table1Params 40).comp
        (hxEx_cont.prodMk continuous_const)).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hxEx_deriv r) hint
    rw [hxEx_0] at hftc; exact sub_eq_iff_eq_add'.mp hftc.symm
  have hy_basin : y ∈ shortTermCaptureBasin table1Params table1Params_nonneg
      table1ShortTermConstraints 40 1 0 := by
    rw [mem_shortTermCaptureBasin_iff]
    refine ⟨hy_dom, le_rfl, zero_le_one, ω, hω_adm, ?_, ?_⟩
    · rw [← htraj_eq ⟨zero_le_one, le_rfl⟩, mem_shortTermTargetSet_iff,
        table1ShortTermConstraints_def]
      change (3 ≤ xEx 1 0 ∧ xEx 1 0 ≤ 4) ∧ 3 ≤ xEx 1 1 ∧ xEx 1 1 ≤ 4
      rw [hxEx0 1, hxEx1 1]; exact table1Ex_at_one_mem_target
    · intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      rw [← htraj_eq hsIcc, mem_shortTermConstraintSet_iff, table1ShortTermConstraints_def]
      change (1 ≤ xEx s 0 ∧ xEx s 0 ≤ 4) ∧ 1 ≤ xEx s 1 ∧ xEx s 1 ≤ 4
      rw [hxEx0 s, hxEx1 s]; exact table1Ex_bounds_on_Icc hsIcc
  have hy_val : shortTermValue table1Params table1Params_nonneg
      table1ShortTermConstraints 40 1 0 y ≤ 0 := by
    have hcap := shortTermCaptureBasin_eq table1Params_nonneg table1Params_pMin_le_pMax
      table1ShortTermConstraints_valid 40 1 0 le_rfl zero_le_one
    exact (hcap ▸ hy_basin).2
  exact ⟨hy_K, hy_notC, hy_basin, hy_val⟩

end Table1Witness

end Papers.arxiv_2509_12205

end
