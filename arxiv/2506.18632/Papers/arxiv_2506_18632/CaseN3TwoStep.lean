module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.CaseN3OneStep0000

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: Two-Step Drift Lower Bounds and Uniform Positive Drift Gap

Defines `n3TwoStepInc`, proves joint product integrability under
`noiseLayerMeasure.prod noiseLayerMeasure`, establishes the exact two-step lower bounds
`driftN3_2step1000_lb ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1} | f_t = (1, 0, 0, 0)]` and
`driftN3_2step0000_min_lb ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1} | f_t = (0, 0, 0, 0)]` (`eq:-21000`,
`eq:lb0000`), and defines the strictly positive uniform drift gap `driftGapN3 ε₀ ε₁` on
`[0, 1/2]^2 \ {(0, 0)}` with `r > 0`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Two-Step Increment, Integrability, and Drift Lower Bounds (`n = 3`) -/

section CaseTwoStepN3

/-- Two-step right-padded boundary increment for `n = 3`. -/
noncomputable def n3TwoStepInc (z : ℕ → Bool) (a : ℤ) (u₀ u₁ : NoiseLayer) : ℝ :=
  let a₁ := nextRightBoundary3 z a u₀
  let z₁ := nextBoundarySeq3 z a u₀ a₁
  n3StepInc z a u₀ + n3StepInc z₁ a₁ u₁

theorem n3TwoStepInc_def (z : ℕ → Bool) (a : ℤ) (u₀ u₁ : NoiseLayer) :
    n3TwoStepInc z a u₀ u₁ =
      let a₁ := nextRightBoundary3 z a u₀
      let z₁ := nextBoundarySeq3 z a u₀ a₁
      n3StepInc z a u₀ + n3StepInc z₁ a₁ u₁ := by
  exact rfl

/-- Measurability of the second-step increment `(u₀, u₁) ↦ n3StepInc z₁ a₁ u₁`. -/
private lemma measurable_secondStep3 (z : ℕ → Bool) (a : ℤ) :
    Measurable (fun p : NoiseLayer × NoiseLayer ↦
      let a₁ := nextRightBoundary3 z a p.1
      let z₁ := nextBoundarySeq3 z a p.1 a₁
      n3StepInc z₁ a₁ p.2) := by
  let state : NoiseLayer → ℤ × Bool × Bool × Bool × Bool × Bool := fun u₀ ↦
    let a₁ := nextRightBoundary3 z a u₀
    let z₁ := nextBoundarySeq3 z a u₀ a₁
    (a₁, z₁ 0, z₁ 1, z₁ 2, z₁ 3, z₁ 4)
  have hstate : Measurable state := by
    let proj0 : NoiseLayer → ℤ × NoiseLayer := fun u₀ ↦ (nextRightBoundary3 z a u₀, u₀)
    have hproj0 : Measurable proj0 := (measurable_nextRightBoundary3 z a).prodMk measurable_id
    have hcomp : Measurable (fun q : ℤ × NoiseLayer ↦
        let z₁ := nextBoundarySeq3 z a q.2 q.1
        (q.1, z₁ 0, z₁ 1, z₁ 2, z₁ 3, z₁ 4)) := by
      intro s hs
      have hm : ∀ k : ℕ, ∀ m : ℤ,
          Measurable (fun u₀ : NoiseLayer ↦ nextBoundarySeq3 z a u₀ m k) := by
        intro k m
        have hfun : (fun u₀ : NoiseLayer ↦ nextBoundarySeq3 z a u₀ m k) =
            (fun b : EnvelopeState ↦ decide (b = .one)) ∘
              (fun x : ℤ → EnvelopeState ↦ x (m - (k : ℤ))) ∘
              (fun u₀ : NoiseLayer ↦ graphicalStep 3 (padRight z a) u₀) := by
          funext u₀; simp [nextBoundarySeq3_apply]
        rw [hfun]
        exact (measurable_of_countable (fun b : EnvelopeState ↦ decide (b = .one))).comp
          ((measurable_pi_apply (m - (k : ℤ))).comp
            ((measurable_graphicalStep 3).comp (measurable_const.prodMk measurable_id)))
      have heq : (fun q : ℤ × NoiseLayer ↦
          let z₁ := nextBoundarySeq3 z a q.2 q.1
          (q.1, z₁ 0, z₁ 1, z₁ 2, z₁ 3, z₁ 4)) ⁻¹' s =
          ⋃ m : ℤ, ({m} : Set ℤ) ×ˢ ((fun u₀ : NoiseLayer ↦
            (m, nextBoundarySeq3 z a u₀ m 0, nextBoundarySeq3 z a u₀ m 1,
              nextBoundarySeq3 z a u₀ m 2, nextBoundarySeq3 z a u₀ m 3,
              nextBoundarySeq3 z a u₀ m 4)) ⁻¹' s) := by
        ext ⟨m, u₀⟩; simp
      rw [heq]
      refine MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod ?_
      exact (measurable_const.prodMk ((hm 0 m).prodMk ((hm 1 m).prodMk
        ((hm 2 m).prodMk ((hm 3 m).prodMk (hm 4 m)))))) hs
    exact hcomp.comp hproj0
  let zOf : Bool × Bool × Bool × Bool × Bool → ℕ → Bool := fun b k ↦
    match k with
    | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2.1 | 3 => b.2.2.2.1 | 4 => b.2.2.2.2 | _ => false
  have hdep : ∀ (u₀ u₁ : NoiseLayer),
      n3StepInc (nextBoundarySeq3 z a u₀ (nextRightBoundary3 z a u₀))
        (nextRightBoundary3 z a u₀) u₁ =
      n3StepInc (zOf (state u₀).2) (state u₀).1 u₁ := by
    intro u₀ u₁
    set a₁ := nextRightBoundary3 z a u₀
    set z₁ := nextBoundarySeq3 z a u₀ a₁
    set z_rep := zOf (state u₀).2
    have hz0 : z₁ 0 = z_rep 0 := rfl
    have hz1 : z₁ 1 = z_rep 1 := rfl
    have hz2 : z₁ 2 = z_rep 2 := rfl
    have hz3 : z₁ 3 = z_rep 3 := rfl
    have hz4 : z₁ 4 = z_rep 4 := rfl
    have ha1_eq : (state u₀).1 = a₁ := rfl
    have ha2 : nextRightBoundary3 z₁ a₁ u₁ = nextRightBoundary3 z_rep a₁ u₁ := by
      simp [nextRightBoundary3_def, hz0, hz1]
    have hpad : ∀ i : ℤ, a₁ - 4 ≤ i → padRight z₁ a₁ i = padRight z_rep a₁ i := by
      intro i hi
      by_cases hle : i ≤ a₁
      · rw [padRight_of_le hle, padRight_of_le hle]
        have hlt : (a₁ - i).toNat ≤ 4 := by omega
        interval_cases (a₁ - i).toNat <;> simp [hz0, hz1, hz2, hz3, hz4]
      · rw [padRight_of_gt (not_le.mp hle), padRight_of_gt (not_le.mp hle)]
    have hseq : ∀ m ≤ 2,
        nextBoundarySeq3 z₁ a₁ u₁ (nextRightBoundary3 z_rep a₁ u₁) m =
          nextBoundarySeq3 z_rep a₁ u₁ (nextRightBoundary3 z_rep a₁ u₁) m := by
      intro m hm
      have hb2 : a₁ - 2 ≤ nextRightBoundary3 z_rep a₁ u₁ :=
        nextRightBoundary3_ge_sub_two z_rep a₁ u₁
      simp only [nextBoundarySeq3_apply, graphicalStep_apply]
      congr 2; congr 1; funext k; simp only [windowAt_apply]
      exact hpad _ (by have := k.2; omega)
    rw [ha1_eq, n3StepInc_def, n3StepInc_def]
    dsimp only
    rw [ha2, modPos3_eq, modPos3_eq, modPos3_eq, modPos3_eq, hseq 0 (by omega), hseq 1 (by omega),
      hseq 2 (by omega), hz0, hz1, hz2]
  have heq : (fun p : NoiseLayer × NoiseLayer ↦
      let a₁ := nextRightBoundary3 z a p.1
      let z₁ := nextBoundarySeq3 z a p.1 a₁
      n3StepInc z₁ a₁ p.2) =
      (fun q : (ℤ × Bool × Bool × Bool × Bool × Bool) × NoiseLayer ↦
        n3StepInc (zOf q.1.2) q.1.1 q.2) ∘
        (fun p : NoiseLayer × NoiseLayer ↦ (state p.1, p.2)) :=
    funext fun p ↦ hdep p.1 p.2
  rw [heq]
  exact (measurable_of_countable_fst fun s ↦ measurable_n3StepInc (zOf s.2) s.1).comp
    ((hstate.comp measurable_fst).prodMk measurable_snd)

/-- Joint integrability of `n3TwoStepInc z a` under `(noiseLayerMeasure ε₀ ε₁ h).prod ...`. -/
theorem integrable_n3TwoStepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    Integrable (fun p : NoiseLayer × NoiseLayer ↦ n3TwoStepInc z a p.1 p.2)
      ((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have h1 : Integrable (fun p : NoiseLayer × NoiseLayer ↦ n3StepInc z a p.1) (P.prod P) :=
    (integrable_n3StepInc h hr z a).comp_fst P
  have h2 : Integrable (fun p : NoiseLayer × NoiseLayer ↦
      let a₁ := nextRightBoundary3 z a p.1
      let z₁ := nextBoundarySeq3 z a p.1 a₁
      n3StepInc z₁ a₁ p.2) (P.prod P) := by
    rw [integrable_prod_iff (measurable_secondStep3 z a).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun u₀ ↦ ?_, ?_⟩
    · dsimp only
      exact integrable_n3StepInc h hr _ _
    have hm_norm : AEStronglyMeasurable
        (fun u₀ ↦ ∫ u₁, ‖let a₁ := nextRightBoundary3 z a u₀
          let z₁ := nextBoundarySeq3 z a u₀ a₁
          n3StepInc z₁ a₁ u₁‖ ∂P) P :=
      (measurable_secondStep3 z a).norm.stronglyMeasurable.integral_prod_right'
        |>.aestronglyMeasurable
    refine Integrable.of_bound hm_norm (1 + secondMomentBoundN3 ε₀ ε₁)
      (Filter.Eventually.of_forall fun u₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    set a₁ := nextRightBoundary3 z a u₀
    set z₁ := nextBoundarySeq3 z a u₀ a₁
    have hdom : ∀ u₁ : NoiseLayer, ‖n3StepInc z₁ a₁ u₁‖ ≤ 1 + n3StepInc z₁ a₁ u₁ ^ 2 := fun u₁ ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|n3StepInc z₁ a₁ u₁| - 1), sq_abs (n3StepInc z₁ a₁ u₁)]
    calc ∫ u₁, ‖n3StepInc z₁ a₁ u₁‖ ∂P
        ≤ ∫ u₁, (1 + n3StepInc z₁ a₁ u₁ ^ 2) ∂P :=
          integral_mono (integrable_n3StepInc h hr z₁ a₁).norm
            ((integrable_const (1 : ℝ)).add (integrable_n3StepInc_sq h hr z₁ a₁)) hdom
      _ = (∫ _u₁ : NoiseLayer, (1 : ℝ) ∂P) + ∫ u₁, n3StepInc z₁ a₁ u₁ ^ 2 ∂P :=
          integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun u₁ ↦ n3StepInc z₁ a₁ u₁ ^ 2)
            (integrable_const (1 : ℝ)) (integrable_n3StepInc_sq h hr z₁ a₁)
      _ ≤ 1 + secondMomentBoundN3 ε₀ ε₁ := by
          rw [integral_const, probReal_univ, one_smul]
          exact add_le_add le_rfl (integral_n3StepInc_sq_le h hr z₁ a₁)
  have hsum : (fun p : NoiseLayer × NoiseLayer ↦ n3TwoStepInc z a p.1 p.2) =
      (fun p : NoiseLayer × NoiseLayer ↦ n3StepInc z a p.1) +
        fun p : NoiseLayer × NoiseLayer ↦
          let a₁ := nextRightBoundary3 z a p.1
          let z₁ := nextBoundarySeq3 z a p.1 a₁
          n3StepInc z₁ a₁ p.2 :=
    funext fun p ↦ n3TwoStepInc_def z a p.1 p.2
  rw [hsum]; exact h1.add h2

private noncomputable def n3TwoStepInner0 (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁)
    (z : ℕ → Bool) (u₀ : NoiseLayer) : ℝ :=
  let a₁ := nextRightBoundary3 z 0 u₀
  let z₁ := nextBoundarySeq3 z 0 u₀ a₁
  n3StepInc z 0 u₀ + ∫ u₁, n3StepInc z₁ a₁ u₁ ∂(noiseLayerMeasure ε₀ ε₁ h)

private lemma n3TwoStep_second_bound {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (u₀ : NoiseLayer) :
    |∫ u₁, n3StepInc (nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀))
        (nextRightBoundary3 z 0 u₀) u₁ ∂(noiseLayerMeasure ε₀ ε₁ h)| ≤
      1 + secondMomentBoundN3 ε₀ ε₁ := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  set a₁ := nextRightBoundary3 z 0 u₀
  set z₁ := nextBoundarySeq3 z 0 u₀ a₁
  have hdom : ∀ u₁ : NoiseLayer, ‖n3StepInc z₁ a₁ u₁‖ ≤ 1 + n3StepInc z₁ a₁ u₁ ^ 2 := fun u₁ ↦ by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|n3StepInc z₁ a₁ u₁| - 1), sq_abs (n3StepInc z₁ a₁ u₁)]
  calc |∫ u₁, n3StepInc z₁ a₁ u₁ ∂P|
      = ‖∫ u₁, n3StepInc z₁ a₁ u₁ ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u₁, ‖n3StepInc z₁ a₁ u₁‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ u₁, (1 + n3StepInc z₁ a₁ u₁ ^ 2) ∂P :=
        integral_mono (integrable_n3StepInc h hr z₁ a₁).norm
          ((integrable_const (1 : ℝ)).add (integrable_n3StepInc_sq h hr z₁ a₁)) hdom
    _ ≤ 1 + secondMomentBoundN3 ε₀ ε₁ := by
        rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun u₁ ↦ n3StepInc z₁ a₁ u₁ ^ 2)
          (integrable_const (1 : ℝ)) (integrable_n3StepInc_sq h hr z₁ a₁),
          integral_const, probReal_univ, one_smul]
        exact add_le_add le_rfl (integral_n3StepInc_sq_le h hr z₁ a₁)

private lemma integral_n3TwoStepInc_eq_inner0 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    ∫ p : NoiseLayer × NoiseLayer, n3TwoStepInc z a p.1 p.2
        ∂((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) =
      ∫ u₀, n3TwoStepInner0 ε₀ ε₁ h z u₀ ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  rw [integral_prod _ (integrable_n3TwoStepInc h hr z a)]
  let inner : NoiseLayer → ℝ := fun u₀ ↦
    let a₁ := nextRightBoundary3 z a u₀
    let z₁ := nextBoundarySeq3 z a u₀ a₁
    n3StepInc z a u₀ + ∫ u₁, n3StepInc z₁ a₁ u₁ ∂P
  have hinner_eq : ∀ u₀ : NoiseLayer,
      ∫ u₁, n3TwoStepInc z a u₀ u₁ ∂P = inner u₀ := fun u₀ ↦ by
    simp only [n3TwoStepInc_def]
    rw [integral_add (f := fun _ ↦ n3StepInc z a u₀)
      (g := fun u₁ ↦ n3StepInc (nextBoundarySeq3 z a u₀ (nextRightBoundary3 z a u₀))
        (nextRightBoundary3 z a u₀) u₁)
      (integrable_const _) (integrable_n3StepInc h hr _ _),
      integral_const, probReal_univ, one_smul]
  rw [show (fun u₀ ↦ ∫ u₁, n3TwoStepInc z a u₀ u₁ ∂P) = inner from funext hinner_eq]
  have hshift_fn : inner =
      n3TwoStepInner0 ε₀ ε₁ h z ∘ (fun u₀ : NoiseLayer ↦ fun i ↦ u₀ (i + a)) := by
    funext u₀
    dsimp only [inner, n3TwoStepInner0, Function.comp_apply]
    have hstep : ∀ i : ℤ,
        graphicalStep 3 (padRight z a) u₀ (i + a) =
          graphicalStep 3 (padRight z 0) (fun j ↦ u₀ (j + a)) i := by
      intro i
      simp only [graphicalStep_apply]
      congr 1; funext k
      simp only [windowAt_apply, padRight_apply]
      by_cases hi : i + (k.1 : ℤ) ≤ 0
      · have hi' : i + a + (k.1 : ℤ) ≤ a := by omega
        rw [ite_eq_left hi', ite_eq_left hi]; congr 2; omega
      · have hi' : ¬ (i + a + (k.1 : ℤ) ≤ a) := by omega
        rw [ite_eq_right hi', ite_eq_right hi]
    have ha₁ : nextRightBoundary3 z a u₀ =
        a + nextRightBoundary3 z 0 (fun j ↦ u₀ (j + a)) := by
      rw [nextRightBoundary3_def, nextRightBoundary3_def]
      have hum1 : u₀ (a - 1) = u₀ (0 - 1 + a) := by congr 1; omega
      have hua : u₀ a = u₀ (0 + a) := by simp
      rw [hum1, hua]
      by_cases h1 : z 1 = false ∧ z 0 = false ∧ u₀ (0 - 1 + a) = .openSite
      · rw [ite_eq_left h1, ite_eq_left h1]; omega
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : z 0 = false ∧ u₀ (0 + a) = .openSite
        · rw [ite_eq_left h2, ite_eq_left h2]; omega
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases hex : ∃ k : ℕ, u₀ (a + 1 + (k : ℤ)) = .openSite
          · have hex0 : ∃ k : ℕ, u₀ (0 + 1 + (k : ℤ) + a) = .openSite := by
              rcases hex with ⟨k, hk⟩; exact ⟨k, by convert hk using 2; omega⟩
            rw [dite_eq_left hex, dite_eq_left hex0]
            have hfind : Nat.find hex = Nat.find hex0 := by
              refine le_antisymm (Nat.find_min' hex ?_) (Nat.find_min' hex0 ?_)
              · convert Nat.find_spec hex0 using 2; omega
              · convert Nat.find_spec hex using 2; omega
            rw [hfind]; omega
          · have hex0 : ¬ ∃ k : ℕ, u₀ (0 + 1 + (k : ℤ) + a) = .openSite := by
              rintro ⟨k, hk⟩; exact hex ⟨k, by convert hk using 2; omega⟩
            rw [dite_eq_right hex, dite_eq_right hex0]; omega
    have hz₁ : nextBoundarySeq3 z a u₀ (nextRightBoundary3 z a u₀) =
        nextBoundarySeq3 z 0 (fun j ↦ u₀ (j + a))
          (nextRightBoundary3 z 0 (fun j ↦ u₀ (j + a))) := by
      funext m
      simp only [nextBoundarySeq3_apply, ha₁]
      have harg : a + nextRightBoundary3 z 0 (fun j ↦ u₀ (j + a)) - (m : ℤ) =
          (nextRightBoundary3 z 0 (fun j ↦ u₀ (j + a)) - (m : ℤ)) + a := by omega
      rw [harg, hstep]
    rw [n3StepInc_shift z a u₀, hz₁,
      integral_n3StepInc_eq_zero h hr _ (nextRightBoundary3 z a u₀),
      integral_n3StepInc_eq_zero h hr _ (nextRightBoundary3 z 0 (fun j ↦ u₀ (j + a)))]
  have hshift_meas : Measurable (fun u₀ : NoiseLayer ↦ fun i ↦ u₀ (i + a)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + a)
  have h2_meas : Measurable (fun u₀ : NoiseLayer ↦
      ∫ u₁, n3StepInc (nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀))
        (nextRightBoundary3 z 0 u₀) u₁ ∂P) :=
    (measurable_secondStep3 z 0).stronglyMeasurable.integral_prod_right'.measurable
  have hinner0_meas : Measurable (n3TwoStepInner0 ε₀ ε₁ h z) := by
    change Measurable (fun u₀ ↦ n3StepInc z 0 u₀ + ∫ u₁, _ ∂P)
    exact (measurable_n3StepInc z 0).add h2_meas
  rw [hshift_fn]
  change ∫ u₀, n3TwoStepInner0 ε₀ ε₁ h z (fun i ↦ u₀ (i + a)) ∂P = _
  rw [← integral_map hshift_meas.aemeasurable hinner0_meas.aestronglyMeasurable,
    noiseLayerMeasure_map_shift ε₀ ε₁ h a]

private lemma integrable_n3TwoStepInner0 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) :
    Integrable (n3TwoStepInner0 ε₀ ε₁ h z) (noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have h2_meas : Measurable (fun u₀ : NoiseLayer ↦
      ∫ u₁, n3StepInc (nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀))
        (nextRightBoundary3 z 0 u₀) u₁ ∂P) :=
    (measurable_secondStep3 z 0).stronglyMeasurable.integral_prod_right'.measurable
  change Integrable (fun u₀ ↦ n3StepInc z 0 u₀ + ∫ u₁, _ ∂P) P
  exact (integrable_n3StepInc h hr z 0).add
    (Integrable.of_bound h2_meas.aestronglyMeasurable (1 + secondMomentBoundN3 ε₀ ε₁)
      (Filter.Eventually.of_forall fun u₀ ↦ by
        rw [Real.norm_eq_abs]; exact n3TwoStep_second_bound h hr z u₀))

private lemma n3TwoStepInner0_bound {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hb : rightBaseN3 z = -2)
    (k : ℕ) {u₀ : NoiseLayer} (hu₀ : u₀ ∈ firstOpenSet (-2) k) :
    |n3TwoStepInner0 ε₀ ε₁ h z u₀| ≤ ((k : ℝ) + 4) ^ 2 + (2 + secondMomentBoundN3 ε₀ ε₁) := by
  have habs1 := n3StepInc_abs_le_of_firstOpen_rightBase (hb ▸ hu₀)
  have habs2 := n3TwoStep_second_bound h hr z u₀
  have h1_sq : |n3StepInc z 0 u₀| ≤ ((k : ℝ) + 4) ^ 2 + 1 := by
    nlinarith [sq_nonneg ((k : ℝ) + 4 - 1 / 2)]
  dsimp only [n3TwoStepInner0]
  calc |n3StepInc z 0 u₀ + ∫ u₁, n3StepInc (nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀))
          (nextRightBoundary3 z 0 u₀) u₁ ∂(noiseLayerMeasure ε₀ ε₁ h)|
      ≤ |n3StepInc z 0 u₀| +
          |∫ u₁, n3StepInc (nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀))
            (nextRightBoundary3 z 0 u₀) u₁ ∂(noiseLayerMeasure ε₀ ε₁ h)| := abs_add_le _ _
    _ ≤ ((k : ℝ) + 4) ^ 2 + 1 + (1 + secondMomentBoundN3 ε₀ ε₁) := add_le_add h1_sq habs2
    _ = ((k : ℝ) + 4) ^ 2 + (2 + secondMomentBoundN3 ε₀ ε₁) := by ring

private lemma secondMomentBoundN3_nonneg {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) :
    0 ≤ secondMomentBoundN3 ε₀ ε₁ := by
  rw [secondMomentBoundN3_def]
  have hr0 : 0 ≤ rParam ε₀ ε₁ := rParam_nonneg h
  exact tsum_nonneg fun k ↦ by
    have : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
    positivity

/-- Two-step drift lower bound `driftN3_2step1000_lb ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1} | f_t = (1,0,0,0)]`
(`eq:-21000`, `Ergodicity.tex:703`). -/
theorem driftN3_2step1000_lb_le_integral_n3TwoStepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool}
    (hz3 : z 3 = true) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false) (a : ℤ) :
    driftN3_2step1000_lb ε₀ ε₁ ≤
      ∫ p : NoiseLayer × NoiseLayer, n3TwoStepInc z a p.1 p.2
        ∂((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  rw [integral_n3TwoStepInc_eq_inner0 h hr z a]
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_1000 hz1 hz0
  have hC : 0 ≤ 2 + secondMomentBoundN3 ε₀ ε₁ := by
    linarith [secondMomentBoundN3_nonneg h]
  have hstep : ∀ u₀ : NoiseLayer,
      let z' := nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀)
      n3StepInc z 0 u₀ + n3EvalCost z' (driftN3_S1 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) (I0_N3 ε₀ ε₁) ≤
        n3TwoStepInner0 ε₀ ε₁ h z u₀ := by
    intro u₀
    dsimp only [n3TwoStepInner0]
    refine add_le_add_right ?_ _
    rw [n3EvalCost_eq]
    split_ifs with hz'1 hz'3
    · rw [integral_n3StepInc_eq_driftN3_S1 h hr hz'1 _]
    · push Not at hz'1
      rw [integral_n3StepInc_eq_driftN3_1000 h hr hz'3 (Bool.eq_false_iff.mpr hz'1.1)
        (Bool.eq_false_iff.mpr hz'1.2.1) (Bool.eq_false_iff.mpr hz'1.2.2) _]
    · push Not at hz'1
      exact I0_N3_le_integral_n3StepInc h hr (Bool.eq_false_iff.mpr hz'3)
        (Bool.eq_false_iff.mpr hz'1.1) (Bool.eq_false_iff.mpr hz'1.2.1)
        (Bool.eq_false_iff.mpr hz'1.2.2) _
  have hlow := integral_n3_1000_general_le h hr hz3 hz2 hz1 hz0
    (integrable_n3TwoStepInner0 h hr z) (driftN3_S1 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) (I0_N3 ε₀ ε₁)
    (2 + secondMomentBoundN3 ε₀ ε₁) hC hstep (fun k _ hu ↦ n3TwoStepInner0_bound h hr hb k hu)
  rw [driftN3_2step1000_lb_def]
  exact hlow

/-- Two-step drift lower bound
`driftN3_2step0000_min_lb ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1} | f_t = (0,0,0,0)]`
(`eq:lb0000`, `Ergodicity.tex:733-736`). -/
theorem driftN3_2step0000_min_lb_le_integral_n3TwoStepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2) (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool}
    (hz3 : z 3 = false) (hz2 : z 2 = false) (hz1 : z 1 = false) (hz0 : z 0 = false) (a : ℤ) :
    driftN3_2step0000_min_lb ε₀ ε₁ ≤
      ∫ p : NoiseLayer × NoiseLayer, n3TwoStepInc z a p.1 p.2
        ∂((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  rw [integral_n3TwoStepInc_eq_inner0 h hr z a]
  obtain ⟨h0a, h1a, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hd0 : I0_N3 ε₀ ε₁ ≤ driftN3_S1 ε₀ ε₁ := driftN3_I0_le_driftN3_S1 h0a h0b h1a h1b hr
  have hd1 : driftN3_1000 ε₀ ε₁ ≤ driftN3_S1 ε₀ ε₁ :=
    driftN3_1000_le_driftN3_S1 h0a h0b h1a h1b hr
  have hb : rightBaseN3 z = -2 := rightBaseN3_of_0000 hz1 hz0
  have hC : 0 ≤ 2 + secondMomentBoundN3 ε₀ ε₁ := by
    linarith [secondMomentBoundN3_nonneg h]
  have hstep : ∀ u₀ : NoiseLayer,
      let z' := nextBoundarySeq3 z 0 u₀ (nextRightBoundary3 z 0 u₀)
      n3StepInc z 0 u₀ + n3EvalCost z' (driftN3_S1 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) (I0_N3 ε₀ ε₁) ≤
        n3TwoStepInner0 ε₀ ε₁ h z u₀ := by
    intro u₀
    dsimp only [n3TwoStepInner0]
    refine add_le_add_right ?_ _
    rw [n3EvalCost_eq]
    split_ifs with hz'1 hz'3
    · rw [integral_n3StepInc_eq_driftN3_S1 h hr hz'1 _]
    · exact driftN3_1000_le_integral_n3StepInc_of_z3 h h0b h1b hr hz'3 _
    · push Not at hz'1
      exact I0_N3_le_integral_n3StepInc h hr (Bool.eq_false_iff.mpr hz'3)
        (Bool.eq_false_iff.mpr hz'1.1) (Bool.eq_false_iff.mpr hz'1.2.1)
        (Bool.eq_false_iff.mpr hz'1.2.2) _
  have hlow := integral_n3_0000_general_le h hr hz3 hz2 hz1 hz0
    (integrable_n3TwoStepInner0 h hr z) (driftN3_S1 ε₀ ε₁) (driftN3_1000 ε₀ ε₁) (I0_N3 ε₀ ε₁)
    (2 + secondMomentBoundN3 ε₀ ε₁) hd0 hd1 hC hstep
    (fun k _ hu ↦ n3TwoStepInner0_bound h hr hb k hu)
  rw [driftN3_2step0000_min_lb_def]
  exact hlow

end CaseTwoStepN3

/-! ### Part 2: Combined Uniform Drift Gap `δ_n3 > 0` on `[0, 1/2]^2 \ {(0, 0)}` -/

section UniformDriftGapN3

/-- Combined 1-step and 2-step drift gap $\delta_{n=3}(\varepsilon_0, \varepsilon_1) > 0$. -/
noncomputable def driftGapN3 (ε₀ ε₁ : ℝ) : ℝ :=
  min (driftN3_S1 ε₀ ε₁ + 1)
    (min ((driftN3_2step1000_lb ε₀ ε₁ + 2) / 2) ((driftN3_2step0000_min_lb ε₀ ε₁ + 2) / 2))

theorem driftGapN3_def (ε₀ ε₁ : ℝ) :
    driftGapN3 ε₀ ε₁ =
      min (driftN3_S1 ε₀ ε₁ + 1)
        (min ((driftN3_2step1000_lb ε₀ ε₁ + 2) / 2)
          ((driftN3_2step0000_min_lb ε₀ ε₁ + 2) / 2)) := by
  exact rfl

/-- Strict positivity of `driftGapN3 ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}` with `r > 0`. -/
theorem driftGapN3_pos {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    0 < driftGapN3 ε₀ ε₁ := by
  rw [driftGapN3_def, lt_min_iff, lt_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · linarith [driftN3_S1_gt_neg_one h0a h0b h1a h1b hne hr]
  · linarith [driftN3_2step1000_lb_gt_neg_two h0a h0b h1a h1b hne hr]
  · linarith [driftN3_2step0000_min_gt_neg_two h0a h0b h1a h1b hne hr]

/-- Uniform 1-step drift lower bound `-1 + driftGapN3 ε₀ ε₁ ≤ E[Δj̃]` for `f_t ∈ S₁`. -/
theorem neg_one_add_driftGapN3_le_integral {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true)
    (a : ℤ) :
    -(1 : ℝ) + driftGapN3 ε₀ ε₁ ≤
      ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  rw [integral_n3StepInc_eq_driftN3_S1 h hr hz a, driftGapN3_def]
  linarith [min_le_left (driftN3_S1 ε₀ ε₁ + 1)
    (min ((driftN3_2step1000_lb ε₀ ε₁ + 2) / 2) ((driftN3_2step0000_min_lb ε₀ ε₁ + 2) / 2))]

/-- Uniform 2-step drift lower bound `-2 + 2 * driftGapN3 ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1}]` for
`f_t ∉ S₁` (both `(1, 0, 0, 0)` and `(0, 0, 0, 0)`). -/
theorem neg_two_add_two_mul_driftGapN3_le_integral {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2) (hr : 0 < rParam ε₀ ε₁)
    {z : ℕ → Bool} (hz : ¬ (z 2 = true ∨ z 1 = true ∨ z 0 = true)) (a : ℤ) :
    -(2 : ℝ) + 2 * driftGapN3 ε₀ ε₁ ≤
      ∫ p : NoiseLayer × NoiseLayer, n3TwoStepInc z a p.1 p.2
        ∂((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  push Not at hz
  have hz2 : z 2 = false := Bool.eq_false_iff.mpr hz.1
  have hz1 : z 1 = false := Bool.eq_false_iff.mpr hz.2.1
  have hz0 : z 0 = false := Bool.eq_false_iff.mpr hz.2.2
  have hm := min_le_right (driftN3_S1 ε₀ ε₁ + 1)
    (min ((driftN3_2step1000_lb ε₀ ε₁ + 2) / 2) ((driftN3_2step0000_min_lb ε₀ ε₁ + 2) / 2))
  cases hz3 : z 3
  · have h1 := driftN3_2step0000_min_lb_le_integral_n3TwoStepInc h h0b h1b hr hz3 hz2 hz1 hz0 a
    have h2 := le_trans hm (min_le_right _ _)
    rw [driftGapN3_def]
    linarith
  · have h1 := driftN3_2step1000_lb_le_integral_n3TwoStepInc h hr hz3 hz2 hz1 hz0 a
    have h2 := le_trans hm (min_le_left _ _)
    rw [driftGapN3_def]
    linarith

end UniformDriftGapN3

end Papers.arxiv_2506_18632
