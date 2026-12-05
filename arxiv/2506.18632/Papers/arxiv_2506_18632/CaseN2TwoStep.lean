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

public import Papers.arxiv_2506_18632.CaseN2OneStep

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 2`: Two-Step Drift Lower Bound and Uniform Positive Drift Gap

Defines `n2TwoStepInc`, proves joint product integrability under
`noiseLayerMeasure.prod noiseLayerMeasure`, establishes the exact two-step lower bound
`driftN2_2step00_lb ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1} | f_t = (0, 0)]` (`eq:2pas`, `eq:2stepn200`), and
defines the strictly positive uniform drift gap `driftGapN2 ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}` with
`r > 0`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Two-Step Increment, Integrability, and Drift Lower Bound -/

section CaseTwoStepN2

/-- Two-step right-padded boundary increment for `n = 2`. -/
noncomputable def n2TwoStepInc (z : ℕ → Bool) (a : ℤ) (u₀ u₁ : NoiseLayer) : ℝ :=
  let a₁ := nextRightBoundary2 z a u₀
  let z₁ := nextBoundarySeq2 z a u₀ a₁
  n2StepInc z a u₀ + n2StepInc z₁ a₁ u₁

theorem n2TwoStepInc_def (z : ℕ → Bool) (a : ℤ) (u₀ u₁ : NoiseLayer) :
    n2TwoStepInc z a u₀ u₁ =
      let a₁ := nextRightBoundary2 z a u₀
      let z₁ := nextBoundarySeq2 z a u₀ a₁
      n2StepInc z a u₀ + n2StepInc z₁ a₁ u₁ := by
  exact rfl

/-- Measurability of the second-step increment `(u₀, u₁) ↦ n2StepInc z₁ a₁ u₁`. -/
private lemma measurable_secondStep (z : ℕ → Bool) (a : ℤ) :
    Measurable (fun p : NoiseLayer × NoiseLayer ↦
      let a₁ := nextRightBoundary2 z a p.1
      let z₁ := nextBoundarySeq2 z a p.1 a₁
      n2StepInc z₁ a₁ p.2) := by
  let state : NoiseLayer → ℤ × Bool × Bool × Bool := fun u₀ ↦
    let a₁ := nextRightBoundary2 z a u₀
    let z₁ := nextBoundarySeq2 z a u₀ a₁
    (a₁, z₁ 0, z₁ 1, z₁ 2)
  have hstate : Measurable state := by
    let proj0 : NoiseLayer → ℤ × NoiseLayer := fun u₀ ↦ (nextRightBoundary2 z a u₀, u₀)
    have hproj0 : Measurable proj0 := (measurable_nextRightBoundary2 z a).prodMk measurable_id
    have hcomp : Measurable (fun q : ℤ × NoiseLayer ↦
        let z₁ := nextBoundarySeq2 z a q.2 q.1
        (q.1, z₁ 0, z₁ 1, z₁ 2)) := by
      intro s hs
      have hm : ∀ k : ℕ, ∀ m : ℤ,
          Measurable (fun u₀ : NoiseLayer ↦ nextBoundarySeq2 z a u₀ m k) := by
        intro k m
        have hfun : (fun u₀ : NoiseLayer ↦ nextBoundarySeq2 z a u₀ m k) =
            (fun b : EnvelopeState ↦ decide (b = .one)) ∘
              (fun x : ℤ → EnvelopeState ↦ x (m - (k : ℤ))) ∘
              (fun u₀ : NoiseLayer ↦ graphicalStep 2 (padRight z a) u₀) := by
          funext u₀; simp [nextBoundarySeq2_apply]
        rw [hfun]
        exact (measurable_of_countable (fun b : EnvelopeState ↦ decide (b = .one))).comp
          ((measurable_pi_apply (m - (k : ℤ))).comp
            ((measurable_graphicalStep 2).comp (measurable_const.prodMk measurable_id)))
      have heq : (fun q : ℤ × NoiseLayer ↦
          let z₁ := nextBoundarySeq2 z a q.2 q.1
          (q.1, z₁ 0, z₁ 1, z₁ 2)) ⁻¹' s =
          ⋃ m : ℤ, ({m} : Set ℤ) ×ˢ ((fun u₀ : NoiseLayer ↦
            (m, nextBoundarySeq2 z a u₀ m 0, nextBoundarySeq2 z a u₀ m 1,
              nextBoundarySeq2 z a u₀ m 2)) ⁻¹' s) := by
        ext ⟨m, u₀⟩; simp
      rw [heq]
      refine MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod ?_
      exact (measurable_const.prodMk ((hm 0 m).prodMk ((hm 1 m).prodMk (hm 2 m)))) hs
    exact hcomp.comp hproj0
  let zOf : Bool × Bool × Bool → ℕ → Bool := fun b k ↦
    match k with | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2 | _ => false
  have hdep : ∀ (u₀ u₁ : NoiseLayer),
      n2StepInc (nextBoundarySeq2 z a u₀ (nextRightBoundary2 z a u₀))
        (nextRightBoundary2 z a u₀) u₁ =
      n2StepInc (zOf (state u₀).2) (state u₀).1 u₁ := by
    intro u₀ u₁
    set a₁ := nextRightBoundary2 z a u₀
    set z₁ := nextBoundarySeq2 z a u₀ a₁
    set z_rep := zOf (state u₀).2
    have hz0 : z₁ 0 = z_rep 0 := rfl
    have hz1 : z₁ 1 = z_rep 1 := rfl
    have hz2 : z₁ 2 = z_rep 2 := rfl
    have ha1_eq : (state u₀).1 = a₁ := rfl
    have ha2 : nextRightBoundary2 z₁ a₁ u₁ = nextRightBoundary2 z_rep a₁ u₁ := by
      simp [nextRightBoundary2_def, hz0]
    have hpad : ∀ i : ℤ, a₁ - 2 ≤ i → padRight z₁ a₁ i = padRight z_rep a₁ i := by
      intro i hi
      by_cases hle : i ≤ a₁
      · rw [padRight_of_le hle, padRight_of_le hle]
        have hlt : (a₁ - i).toNat ≤ 2 := by omega
        interval_cases (a₁ - i).toNat <;> simp [hz0, hz1, hz2]
      · rw [padRight_of_gt (not_le.mp hle), padRight_of_gt (not_le.mp hle)]
    have hseq : ∀ m ≤ 1,
        nextBoundarySeq2 z₁ a₁ u₁ (nextRightBoundary2 z_rep a₁ u₁) m =
          nextBoundarySeq2 z_rep a₁ u₁ (nextRightBoundary2 z_rep a₁ u₁) m := by
      intro m hm
      have hb2 : a₁ - 1 ≤ nextRightBoundary2 z_rep a₁ u₁ :=
        nextRightBoundary2_ge_sub_one z_rep a₁ u₁
      simp only [nextBoundarySeq2_apply, graphicalStep_apply]
      congr 2; congr 1; funext k; simp only [windowAt_apply]
      exact hpad _ (by have := k.2; omega)
    rw [ha1_eq, n2StepInc_def, n2StepInc_def]
    dsimp only
    rw [ha2, modPos2_eq, modPos2_eq, modPos2_eq, modPos2_eq, hseq 0 (by omega), hseq 1 (by omega),
      hz0, hz1]
  have heq : (fun p : NoiseLayer × NoiseLayer ↦
      let a₁ := nextRightBoundary2 z a p.1
      let z₁ := nextBoundarySeq2 z a p.1 a₁
      n2StepInc z₁ a₁ p.2) =
      (fun q : (ℤ × Bool × Bool × Bool) × NoiseLayer ↦ n2StepInc (zOf q.1.2) q.1.1 q.2) ∘
        (fun p : NoiseLayer × NoiseLayer ↦ (state p.1, p.2)) :=
    funext fun p ↦ hdep p.1 p.2
  rw [heq]
  exact (measurable_of_countable_fst fun s ↦ measurable_n2StepInc (zOf s.2) s.1).comp
    ((hstate.comp measurable_fst).prodMk measurable_snd)

/-- Joint integrability of `n2TwoStepInc z a` under `(noiseLayerMeasure ε₀ ε₁ h).prod ...`. -/
theorem integrable_n2TwoStepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    Integrable (fun p : NoiseLayer × NoiseLayer ↦ n2TwoStepInc z a p.1 p.2)
      ((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have h1 : Integrable (fun p : NoiseLayer × NoiseLayer ↦ n2StepInc z a p.1) (P.prod P) :=
    (integrable_n2StepInc h hr z a).comp_fst P
  have h2 : Integrable (fun p : NoiseLayer × NoiseLayer ↦
      let a₁ := nextRightBoundary2 z a p.1
      let z₁ := nextBoundarySeq2 z a p.1 a₁
      n2StepInc z₁ a₁ p.2) (P.prod P) := by
    rw [integrable_prod_iff (measurable_secondStep z a).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun u₀ ↦ ?_, ?_⟩
    · dsimp only
      exact integrable_n2StepInc h hr _ _
    have hm_norm : AEStronglyMeasurable
        (fun u₀ ↦ ∫ u₁, ‖let a₁ := nextRightBoundary2 z a u₀
          let z₁ := nextBoundarySeq2 z a u₀ a₁
          n2StepInc z₁ a₁ u₁‖ ∂P) P :=
      (measurable_secondStep z a).norm.stronglyMeasurable.integral_prod_right'
        |>.aestronglyMeasurable
    refine Integrable.of_bound hm_norm (1 + secondMomentBoundN2 ε₀ ε₁)
      (Filter.Eventually.of_forall fun u₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    set a₁ := nextRightBoundary2 z a u₀
    set z₁ := nextBoundarySeq2 z a u₀ a₁
    have hdom : ∀ u₁ : NoiseLayer, ‖n2StepInc z₁ a₁ u₁‖ ≤ 1 + n2StepInc z₁ a₁ u₁ ^ 2 := fun u₁ ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|n2StepInc z₁ a₁ u₁| - 1), sq_abs (n2StepInc z₁ a₁ u₁)]
    calc ∫ u₁, ‖n2StepInc z₁ a₁ u₁‖ ∂P
        ≤ ∫ u₁, (1 + n2StepInc z₁ a₁ u₁ ^ 2) ∂P :=
          integral_mono (integrable_n2StepInc h hr z₁ a₁).norm
            ((integrable_const (1 : ℝ)).add (integrable_n2StepInc_sq h hr z₁ a₁)) hdom
      _ = (∫ _u₁ : NoiseLayer, (1 : ℝ) ∂P) + ∫ u₁, n2StepInc z₁ a₁ u₁ ^ 2 ∂P :=
          integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun u₁ ↦ n2StepInc z₁ a₁ u₁ ^ 2)
            (integrable_const (1 : ℝ)) (integrable_n2StepInc_sq h hr z₁ a₁)
      _ ≤ 1 + secondMomentBoundN2 ε₀ ε₁ := by
          rw [integral_const, probReal_univ, one_smul]
          exact add_le_add le_rfl (integral_n2StepInc_sq_le h hr z₁ a₁)
  have hsum : (fun p : NoiseLayer × NoiseLayer ↦ n2TwoStepInc z a p.1 p.2) =
      (fun p : NoiseLayer × NoiseLayer ↦ n2StepInc z a p.1) +
        fun p : NoiseLayer × NoiseLayer ↦
          let a₁ := nextRightBoundary2 z a p.1
          let z₁ := nextBoundarySeq2 z a p.1 a₁
          n2StepInc z₁ a₁ p.2 :=
    funext fun p ↦ n2TwoStepInc_def z a p.1 p.2
  rw [hsum]; exact h1.add h2

/-- Two-step drift lower bound `driftN2_2step00_lb ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1} | f_t = (0, 0)]`
(`eq:2pas`, `eq:2stepn200`). -/
theorem driftN2_2step00_lb_le_integral_n2TwoStepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 1 = false ∧ z 0 = false) (a : ℤ) :
    driftN2_2step00_lb ε₀ ε₁ ≤
      ∫ p : NoiseLayer × NoiseLayer, n2TwoStepInc z a p.1 p.2
        ∂((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  rw [integral_prod _ (integrable_n2TwoStepInc h hr z a)]
  let inner : NoiseLayer → ℝ := fun u₀ ↦
    let a₁ := nextRightBoundary2 z a u₀
    let z₁ := nextBoundarySeq2 z a u₀ a₁
    n2StepInc z a u₀ + ∫ u₁, n2StepInc z₁ a₁ u₁ ∂P
  have hinner_eq : ∀ u₀ : NoiseLayer,
      ∫ u₁, n2TwoStepInc z a u₀ u₁ ∂P = inner u₀ := by
    intro u₀
    simp only [n2TwoStepInc_def]
    rw [integral_add (f := fun _ ↦ n2StepInc z a u₀)
      (g := fun u₁ ↦ n2StepInc (nextBoundarySeq2 z a u₀ (nextRightBoundary2 z a u₀))
        (nextRightBoundary2 z a u₀) u₁)
      (integrable_const _) (integrable_n2StepInc h hr _ _),
      integral_const, probReal_univ, one_smul]
  have hinner_fun_eq : (fun u₀ ↦ ∫ u₁, n2TwoStepInc z a u₀ u₁ ∂P) = inner :=
    funext hinner_eq
  rw [hinner_fun_eq]
  let inner0 : NoiseLayer → ℝ := fun u₀ ↦
    let a₁ := nextRightBoundary2 z 0 u₀
    let z₁ := nextBoundarySeq2 z 0 u₀ a₁
    n2StepInc z 0 u₀ + ∫ u₁, n2StepInc z₁ a₁ u₁ ∂P
  have hshift_fn : inner = inner0 ∘ (fun u₀ : NoiseLayer ↦ fun i ↦ u₀ (i + a)) := by
    funext u₀
    dsimp only [inner, inner0, Function.comp_apply]
    have ha₁ : nextRightBoundary2 z a u₀ =
        a + nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) := by
      have ha_cond : (z 0 = false ∧ u₀ a = .openSite) ↔
          (z 0 = false ∧ u₀ (0 + a) = .openSite) := by simp
      by_cases hcond : z 0 = false ∧ u₀ a = .openSite
      · have hcond0 := ha_cond.mp hcond
        rw [nextRightBoundary2_def, nextRightBoundary2_def, ite_eq_left hcond, ite_eq_left hcond0]
        omega
      · have hcond0 : ¬ (z 0 = false ∧ u₀ (0 + a) = .openSite) := fun hh ↦ hcond (ha_cond.mpr hh)
        rw [nextRightBoundary2_def, nextRightBoundary2_def, ite_eq_right hcond, ite_eq_right hcond0]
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
    have hz₁ : nextBoundarySeq2 z a u₀ (nextRightBoundary2 z a u₀) =
        nextBoundarySeq2 z 0 (fun i ↦ u₀ (i + a))
          (nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a))) := by
      funext m
      simp only [nextBoundarySeq2_apply, ha₁, graphicalStep_apply]
      rw [show (a + nextRightBoundary2 z 0 fun i ↦ u₀ (i + a)) - (m : ℤ) =
          nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) - (m : ℤ) + a by omega]
      congr 3; funext k; simp only [windowAt_apply, padRight_apply]
      have hidx : nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) - (m : ℤ) + a + (k.1 : ℤ) =
          nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) - (m : ℤ) + (k.1 : ℤ) + a := by omega
      rw [hidx]
      by_cases hle : nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) - (m : ℤ) + (k.1 : ℤ) ≤ 0
      · have hle' :
            nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) - (m : ℤ) + (k.1 : ℤ) + a ≤ a := by
          omega
        rw [ite_eq_left hle', ite_eq_left hle]; congr 2; omega
      · have hle' :
            ¬ (nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)) - (m : ℤ) + (k.1 : ℤ) + a ≤ a) := by
          omega
        rw [ite_eq_right hle', ite_eq_right hle]
    rw [n2StepInc_shift z a u₀, hz₁,
      integral_n2StepInc_eq_zero h hr _ (nextRightBoundary2 z a u₀),
      integral_n2StepInc_eq_zero h hr _ (nextRightBoundary2 z 0 (fun i ↦ u₀ (i + a)))]
  have hshift_meas : Measurable (fun u₀ : NoiseLayer ↦ fun i ↦ u₀ (i + a)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + a)
  have h2_meas : Measurable (fun u₀ : NoiseLayer ↦
      ∫ u₁, n2StepInc (nextBoundarySeq2 z 0 u₀ (nextRightBoundary2 z 0 u₀))
        (nextRightBoundary2 z 0 u₀) u₁ ∂P) :=
    (measurable_secondStep z 0).stronglyMeasurable.integral_prod_right'.measurable
  have hinner0_meas : Measurable inner0 := (measurable_n2StepInc z 0).add h2_meas
  have h2_bound : ∀ u₀ : NoiseLayer,
      |∫ u₁, n2StepInc (nextBoundarySeq2 z 0 u₀ (nextRightBoundary2 z 0 u₀))
        (nextRightBoundary2 z 0 u₀) u₁ ∂P| ≤ 1 + secondMomentBoundN2 ε₀ ε₁ := by
    intro u₀
    set a₁ := nextRightBoundary2 z 0 u₀
    set z₁ := nextBoundarySeq2 z 0 u₀ a₁
    have hdom : ∀ u₁ : NoiseLayer, ‖n2StepInc z₁ a₁ u₁‖ ≤ 1 + n2StepInc z₁ a₁ u₁ ^ 2 := fun u₁ ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|n2StepInc z₁ a₁ u₁| - 1), sq_abs (n2StepInc z₁ a₁ u₁)]
    calc |∫ u₁, n2StepInc z₁ a₁ u₁ ∂P|
        = ‖∫ u₁, n2StepInc z₁ a₁ u₁ ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u₁, ‖n2StepInc z₁ a₁ u₁‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ u₁, (1 + n2StepInc z₁ a₁ u₁ ^ 2) ∂P :=
          integral_mono (integrable_n2StepInc h hr z₁ a₁).norm
            ((integrable_const (1 : ℝ)).add (integrable_n2StepInc_sq h hr z₁ a₁)) hdom
      _ ≤ 1 + secondMomentBoundN2 ε₀ ε₁ := by
          rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun u₁ ↦ n2StepInc z₁ a₁ u₁ ^ 2)
            (integrable_const (1 : ℝ)) (integrable_n2StepInc_sq h hr z₁ a₁),
            integral_const, probReal_univ, one_smul]
          exact add_le_add le_rfl (integral_n2StepInc_sq_le h hr z₁ a₁)
  have hinner0_int : Integrable inner0 P :=
    (integrable_n2StepInc h hr z 0).add
      (Integrable.of_bound h2_meas.aestronglyMeasurable (1 + secondMomentBoundN2 ε₀ ε₁)
        (Filter.Eventually.of_forall fun u₀ ↦ by rw [Real.norm_eq_abs]; exact h2_bound u₀))
  rw [hshift_fn]
  change driftN2_2step00_lb ε₀ ε₁ ≤ ∫ u₀, inner0 (fun i ↦ u₀ (i + a)) ∂P
  rw [← integral_map hshift_meas.aemeasurable hinner0_meas.aestronglyMeasurable,
    noiseLayerMeasure_map_shift ε₀ ε₁ h a]
  let d00 := driftN2_00_lb ε₀ ε₁
  let dS1 := driftN2_S1 ε₀ ε₁
  have hstep_inner : ∀ u₀ : NoiseLayer,
      let z' := nextBoundarySeq2 z 0 u₀ (nextRightBoundary2 z 0 u₀)
      n2StepInc z 0 u₀ + (if z' 1 = true ∨ z' 0 = true then dS1 else d00) ≤ inner0 u₀ := by
    intro u₀
    dsimp only [inner0]
    refine add_le_add_right ?_ _
    split_ifs with hz'
    · rw [integral_n2StepInc_eq_driftN2_S1 h hr hz' _]
    · exact driftN2_00_lb_le_integral_n2StepInc_all h hr _ _
  let C : ℝ := |d00| + |dS1| + 2 + secondMomentBoundN2 ε₀ ε₁
  have hsm_nn : 0 ≤ secondMomentBoundN2 ε₀ ε₁ := by
    rw [secondMomentBoundN2_def]
    exact tsum_nonneg fun m ↦ by
      have : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
      positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hb : rightBaseN2 z = -1 := by rw [rightBaseN2_def, hz.2]; rfl
  have hbound_inner : ∀ k : ℕ, ∀ u₀ ∈ firstOpenSet (-1) k,
      |inner0 u₀| ≤ ((k : ℝ) + 5 / 2) ^ 2 + C := by
    intro k u₀ hu₀
    have habs1 := n2StepInc_abs_le_of_firstOpen_rightBase (hb ▸ hu₀)
    have habs2 := h2_bound u₀
    have h1_sq : |n2StepInc z 0 u₀| ≤ ((k : ℝ) + 5 / 2) ^ 2 + 1 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) + 5 / 2 := by positivity
      have : |n2StepInc z 0 u₀| ≤ ((k : ℝ) + 5 / 2) ^ 2 + 1 / 4 := by
        nlinarith [sq_nonneg ((k : ℝ) + 5 / 2 - 1 / 2)]
      linarith
    have h2_le :
        |∫ u₁, n2StepInc (nextBoundarySeq2 z 0 u₀ (nextRightBoundary2 z 0 u₀))
            (nextRightBoundary2 z 0 u₀) u₁ ∂P| ≤
          1 + secondMomentBoundN2 ε₀ ε₁ := habs2
    dsimp only [inner0, C]
    calc |n2StepInc z 0 u₀ +
            ∫ u₁, n2StepInc (nextBoundarySeq2 z 0 u₀ (nextRightBoundary2 z 0 u₀))
              (nextRightBoundary2 z 0 u₀) u₁ ∂P|
        ≤ |n2StepInc z 0 u₀| +
            |∫ u₁, n2StepInc (nextBoundarySeq2 z 0 u₀ (nextRightBoundary2 z 0 u₀))
              (nextRightBoundary2 z 0 u₀) u₁ ∂P| := abs_add_le _ _
      _ ≤ ((k : ℝ) + 5 / 2) ^ 2 + 1 + (1 + secondMomentBoundN2 ε₀ ε₁) := add_le_add h1_sq h2_le
      _ ≤ ((k : ℝ) + 5 / 2) ^ 2 + (|d00| + |dS1| + 2 + secondMomentBoundN2 ε₀ ε₁) := by
          have : 2 ≤ |d00| + |dS1| + 2 := by linarith [abs_nonneg d00, abs_nonneg dS1]
          linarith
  have hd : d00 ≤ dS1 := driftN2_S1_ge_driftN2_00_lb h hr
  have hlow := integral_z00_general_le h hr hz.1 hz.2 hinner0_int d00 dS1 C hd hC_nn
    hstep_inner hbound_inner
  rw [driftN2_2step00_lb_def]
  linarith

end CaseTwoStepN2

/-! ### Part 2: Combined Uniform Drift Gap `δ_n2 > 0` on `[0, 1/2]^2 \ {(0, 0)}` -/

section UniformDriftGapN2

/-- Combined 1-step and 2-step drift gap $\delta_{n=2}(\varepsilon_0, \varepsilon_1) > 0$. -/
noncomputable def driftGapN2 (ε₀ ε₁ : ℝ) : ℝ :=
  min (driftN2_S1 ε₀ ε₁ + 1 / 2) ((driftN2_2step00_lb ε₀ ε₁ + 1) / 2)

theorem driftGapN2_def (ε₀ ε₁ : ℝ) :
    driftGapN2 ε₀ ε₁ = min (driftN2_S1 ε₀ ε₁ + 1 / 2) ((driftN2_2step00_lb ε₀ ε₁ + 1) / 2) := by
  exact rfl

/-- Strict positivity of `driftGapN2 ε₀ ε₁` on `[0, 1/2]^2 \ {(0, 0)}` with `r > 0`. -/
theorem driftGapN2_pos {ε₀ ε₁ : ℝ}
    (h0a : 0 ≤ ε₀) (h0b : ε₀ ≤ 1 / 2) (h1a : 0 ≤ ε₁) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    0 < driftGapN2 ε₀ ε₁ := by
  rw [driftGapN2_def, lt_min_iff]
  refine ⟨?_, ?_⟩
  · linarith [driftN2_S1_gt_neg_half h0a h0b h1a h1b hne hr]
  · linarith [driftN2_2step00_lb_gt_neg_one h0a h0b h1a h1b hne hr]

/-- Uniform 1-step drift lower bound `-1/2 + driftGapN2 ε₀ ε₁ ≤ E[Δj̃]` for
`f_t ∈ {(0, 1), (1, 0), (1, 1)}`. -/
theorem neg_half_add_driftGapN2_le_integral {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 1 = true ∨ z 0 = true) (a : ℤ) :
    -(1 / 2 : ℝ) + driftGapN2 ε₀ ε₁ ≤
      ∫ u, n2StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  rw [integral_n2StepInc_eq_driftN2_S1 h hr hz a, driftGapN2_def]
  linarith [min_le_left (driftN2_S1 ε₀ ε₁ + 1 / 2) ((driftN2_2step00_lb ε₀ ε₁ + 1) / 2)]

/-- Uniform 2-step drift lower bound `-1 + 2 * driftGapN2 ε₀ ε₁ ≤ E[Δj̃_t + Δj̃_{t+1}]` for
`f_t = (0, 0)`. -/
theorem neg_one_add_two_mul_driftGapN2_le_integral {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 1 = false ∧ z 0 = false) (a : ℤ) :
    -(1 : ℝ) + 2 * driftGapN2 ε₀ ε₁ ≤
      ∫ p : NoiseLayer × NoiseLayer, n2TwoStepInc z a p.1 p.2
        ∂((noiseLayerMeasure ε₀ ε₁ h).prod (noiseLayerMeasure ε₀ ε₁ h)) := by
  have h1 := driftN2_2step00_lb_le_integral_n2TwoStepInc h hr hz a
  have h2 := min_le_right (driftN2_S1 ε₀ ε₁ + 1 / 2) ((driftN2_2step00_lb ε₀ ε₁ + 1) / 2)
  rw [driftGapN2_def]
  linarith

end UniformDriftGapN2

end Papers.arxiv_2506_18632
