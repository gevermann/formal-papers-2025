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

public import Papers.arxiv_2506_18632.CaseN2
public import Papers.arxiv_2506_18632.NoiseCylinders

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 2`: Second-Moment Integrability and General Cylinder Bounds

Establishes measurability, uniform second-moment integrability (`secondMomentBoundN2`), first-moment
integrability, spatial translation invariance of expected increments, and unified cylinder
integration bounds on `firstOpenSet (if z 0 then 0 else -1) 1` (`S₁`) and
`firstOpenSet (if z 0 then 0 else -1) (m + 2)` for the `n = 2` right-padded boundary process of
Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`, Section 3.2). Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Uniform Second-Moment Bound and Integrability -/

section SecondMomentN2

/-- Uniform upper bound on the second moment of the `n = 2` modified boundary increment. -/
noncomputable def secondMomentBoundN2 (ε₀ ε₁ : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁

theorem secondMomentBoundN2_def (ε₀ ε₁ : ℝ) :
    secondMomentBoundN2 ε₀ ε₁ =
      ∑' k : ℕ, ((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
  exact rfl

/-- Summability of the geometric-polynomial series bounding `secondMomentBoundN2`. -/
theorem summable_secondMomentBoundN2 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) :=
  summable_quad_geom_mul_r h hr (K := 5 / 2) (by norm_num)

/-- Measurability of `nextRightBoundary2 z a` on `NoiseLayer`. -/
theorem measurable_nextRightBoundary2 (z : ℕ → Bool) (a : ℤ) :
    Measurable (fun u : NoiseLayer ↦ nextRightBoundary2 z a u) := by
  have hmeas : ∀ m : ℤ,
      MeasurableSet ((fun u : NoiseLayer ↦ nextRightBoundary2 z a u) ⁻¹' {m}) := by
    intro m
    have heq : (fun u : NoiseLayer ↦ nextRightBoundary2 z a u) ⁻¹' {m} =
        (noOpenSet a ∩ {u : NoiseLayer |
            (if z 0 = false ∧ u a = .openSite then a - 1 else a) = m}) ∪
          ⋃ k : ℕ, firstOpenSet a k ∩
            {u : NoiseLayer |
              (if z 0 = false ∧ u a = .openSite then a - 1 else a + (k : ℤ)) = m} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_singleton_iff, noOpenSet_def, firstOpenSet_def]
      by_cases hno : ∀ k : ℕ, u (a + 1 + (k : ℤ)) ≠ .openSite
      · have hnotex : ¬ ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite := by
          rintro ⟨k, hk⟩; exact hno k hk
        constructor
        · intro hm
          left
          refine ⟨hno, ?_⟩
          simpa [nextRightBoundary2_def, hnotex] using hm
        · rintro (⟨_, hm⟩ | ⟨k, ⟨_, hk⟩, _⟩)
          · simpa [nextRightBoundary2_def, hnotex] using hm
          · exact absurd hk (hno k)
      · have hex : ∃ k : ℕ, u (a + 1 + (k : ℤ)) = .openSite := by
          push Not at hno; exact hno
        let k₀ := Nat.find hex
        have hk₀_prev : ∀ j < k₀, u (a + 1 + (j : ℤ)) ≠ .openSite := fun j hj ↦
          Nat.find_min hex hj
        have hk₀_eq : u (a + 1 + (k₀ : ℤ)) = .openSite := Nat.find_spec hex
        have huniq : ∀ k : ℕ,
            ((∀ j < k, u (a + 1 + (j : ℤ)) ≠ .openSite) ∧ u (a + 1 + (k : ℤ)) = .openSite) ↔
              k = k₀ := by
          intro k
          refine ⟨fun ⟨hp, he⟩ ↦ ?_, fun hkk ↦ hkk ▸ ⟨hk₀_prev, hk₀_eq⟩⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hk₀_prev k hlt he
          · exact hp k₀ hgt hk₀_eq
        simp only [hno, false_and, false_or, huniq, exists_eq_left]
        rw [nextRightBoundary2_of_firstOpen hk₀_prev hk₀_eq]
    rw [heq]
    have hcond_meas : MeasurableSet {u : NoiseLayer | z 0 = false ∧ u a = .openSite} := by
      by_cases hz : z 0 = false
      · have : {u : NoiseLayer | z 0 = false ∧ u a = .openSite} =
            {u : NoiseLayer | u a = .openSite} := by ext u; simp [hz]
        rw [this]; exact measurableSet_coord_eq a .openSite
      · have : {u : NoiseLayer | z 0 = false ∧ u a = .openSite} = ∅ := by ext u; simp [hz]
        rw [this]; exact MeasurableSet.empty
    have hno_fn : Measurable (fun u : NoiseLayer ↦
        if z 0 = false ∧ u a = .openSite then a - 1 else a) :=
      Measurable.ite hcond_meas measurable_const measurable_const
    refine ((measurableSet_noOpenSet a).inter (hno_fn (measurableSet_singleton m))).union
      (MeasurableSet.iUnion fun k ↦ (measurableSet_firstOpenSet a k).inter ?_)
    have hfn : Measurable (fun u : NoiseLayer ↦
        if z 0 = false ∧ u a = .openSite then a - 1 else a + (k : ℤ)) :=
      Measurable.ite hcond_meas measurable_const measurable_const
    exact hfn (measurableSet_singleton m)
  exact measurable_to_countable fun u ↦ hmeas (nextRightBoundary2 z a u)

/-- Measurability of `n2StepInc z a` on `NoiseLayer`. -/
theorem measurable_n2StepInc (z : ℕ → Bool) (a : ℤ) :
    Measurable (fun u : NoiseLayer ↦ n2StepInc z a u) := by
  let proj : NoiseLayer → ℤ × NoiseLayer := fun u ↦ (nextRightBoundary2 z a u, u)
  have hproj : Measurable proj := (measurable_nextRightBoundary2 z a).prodMk measurable_id
  let eval : ℤ × NoiseLayer → ℝ := fun p ↦
    let z' : ℕ → Bool := nextBoundarySeq2 z a p.2 p.1
    modPos2 z' p.1 - modPos2 z a
  have heq : (fun u : NoiseLayer ↦ n2StepInc z a u) = eval ∘ proj :=
    funext fun u ↦ by simp [n2StepInc_def, eval, proj]
  rw [heq]
  refine Measurable.comp ?_ hproj
  refine measurable_of_countable_fst fun m ↦ ?_
  have hm : ∀ k : ℕ, Measurable (fun u : NoiseLayer ↦ nextBoundarySeq2 z a u m k) := by
    intro k
    have hfun : (fun u : NoiseLayer ↦ nextBoundarySeq2 z a u m k) =
        (fun s : EnvelopeState ↦ decide (s = .one)) ∘
          (fun x : ℤ → EnvelopeState ↦ x (m - (k : ℤ))) ∘
          (fun u : NoiseLayer ↦ graphicalStep 2 (padRight z a) u) := by
      funext u; simp [nextBoundarySeq2_apply]
    rw [hfun]
    exact (measurable_of_countable (fun s : EnvelopeState ↦ decide (s = .one))).comp
      ((measurable_pi_apply (m - (k : ℤ))).comp
        ((measurable_graphicalStep 2).comp (measurable_const.prodMk measurable_id)))
  have heval_eq : (fun u : NoiseLayer ↦ eval (m, u)) =
      (fun q : Bool × Bool ↦
        (m : ℝ) + modOffset2 (toEnvelope q.1) (toEnvelope q.2) - modPos2 z a) ∘
        (fun u ↦ (nextBoundarySeq2 z a u m 1, nextBoundarySeq2 z a u m 0)) := by
    funext u; dsimp only [eval, Function.comp_apply]; rw [modPos2_eq]
  rw [heval_eq]
  exact (measurable_of_countable (fun q : Bool × Bool ↦
    (m : ℝ) + modOffset2 (toEnvelope q.1) (toEnvelope q.2) - modPos2 z a)).comp
    ((hm 1).prodMk (hm 0))

/-- Uniform integrability of `n2StepInc z a ^ 2` under `noiseLayerMeasure` when `r > 0`. -/
theorem integrable_n2StepInc_sq {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    Integrable (fun u : NoiseLayer ↦ n2StepInc z a u ^ 2) (noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hmeas : AEStronglyMeasurable (fun u : NoiseLayer ↦ n2StepInc z a u ^ 2) P :=
    ((measurable_n2StepInc z a).pow_const 2).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hcompl : (⋃ k : ℕ, firstOpenSet a k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr a
  calc ∫⁻ u, ‖n2StepInc z a u ^ 2‖ₑ ∂P
      = ∫⁻ u in Set.univ, ‖n2StepInc z a u ^ 2‖ₑ ∂P := by rw [setLIntegral_univ]
    _ = ∫⁻ u in ⋃ k : ℕ, firstOpenSet a k, ‖n2StepInc z a u ^ 2‖ₑ ∂P :=
        setLIntegral_congr hcompl.symm
    _ = ∑' k : ℕ, ∫⁻ u in firstOpenSet a k, ‖n2StepInc z a u ^ 2‖ₑ ∂P :=
        lintegral_iUnion (measurableSet_firstOpenSet a) (pairwise_disjoint_firstOpenSet a) _
    _ ≤ ∑' k : ℕ,
          ENNReal.ofReal (((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
        refine tsum_le_tsum fun k ↦ ?_
        have hbound : ∀ u ∈ firstOpenSet a k,
            ‖n2StepInc z a u ^ 2‖ₑ ≤ ENNReal.ofReal (((k : ℝ) + 5 / 2) ^ 2) := by
          intro u hu
          rw [firstOpenSet_def] at hu
          have habs := n2StepInc_abs_le_of_firstOpen (z := z) hu.1 hu.2
          have hsq : n2StepInc z a u ^ 2 ≤ ((k : ℝ) + 5 / 2) ^ 2 := by
            nlinarith [sq_abs (n2StepInc z a u), abs_nonneg (n2StepInc z a u)]
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hsq
        calc ∫⁻ u in firstOpenSet a k, ‖n2StepInc z a u ^ 2‖ₑ ∂P
            ≤ ∫⁻ _u in firstOpenSet a k, ENNReal.ofReal (((k : ℝ) + 5 / 2) ^ 2) ∂P :=
              setLIntegral_mono' (measurableSet_firstOpenSet a k) hbound
          _ = ENNReal.ofReal (((k : ℝ) + 5 / 2) ^ 2) * P (firstOpenSet a k) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal (((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
              have hP : P (firstOpenSet a k) =
                  ENNReal.ofReal ((1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁) := by
                rw [← noiseLayerMeasure_firstOpenSet_real h a k, Measure.real_def,
                  ENNReal.ofReal_toReal (measure_ne_top P _)]
              rw [hP, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    _ = ENNReal.ofReal (secondMomentBoundN2 ε₀ ε₁) := by
        rw [secondMomentBoundN2_def,
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
            have : 0 ≤ 1 - rParam ε₀ ε₁ := by linarith [rParam_le_one h]
            positivity) (summable_secondMomentBoundN2 h hr)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Uniform second-moment bound `E[(Δj̃)^2] ≤ secondMomentBoundN2 ε₀ ε₁` for all `(z, a)`. -/
theorem integral_n2StepInc_sq_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    ∫ u, n2StepInc z a u ^ 2 ∂(noiseLayerMeasure ε₀ ε₁ h) ≤ secondMomentBoundN2 ε₀ ε₁ := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hint := integrable_n2StepInc_sq h hr z a
  have hcompl : (⋃ k : ℕ, firstOpenSet a k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr a
  have hdecomp : ∫ u, n2StepInc z a u ^ 2 ∂P =
      ∑' k : ℕ, ∫ u in firstOpenSet a k, n2StepInc z a u ^ 2 ∂P := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      integral_iUnion (measurableSet_firstOpenSet a) (pairwise_disjoint_firstOpenSet a)
        hint.integrableOn]
  have hterm_le : ∀ k : ℕ,
      ∫ u in firstOpenSet a k, n2StepInc z a u ^ 2 ∂P ≤
        ((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
    intro k
    have hconst : IntegrableOn (fun _ : NoiseLayer ↦ ((k : ℝ) + 5 / 2) ^ 2)
        (firstOpenSet a k) P :=
      integrableOn_const (hs := measure_ne_top P _)
    calc ∫ u in firstOpenSet a k, n2StepInc z a u ^ 2 ∂P
        ≤ ∫ _u in firstOpenSet a k, ((k : ℝ) + 5 / 2) ^ 2 ∂P :=
          setIntegral_mono_on hint.integrableOn hconst (measurableSet_firstOpenSet a k)
            (fun u hu ↦ by
                rw [firstOpenSet_def] at hu
                have habs := n2StepInc_abs_le_of_firstOpen (z := z) hu.1 hu.2
                nlinarith [sq_abs (n2StepInc z a u), abs_nonneg (n2StepInc z a u)])
      _ = ((k : ℝ) + 5 / 2) ^ 2 * (1 - rParam ε₀ ε₁) ^ k * rParam ε₀ ε₁ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, noiseLayerMeasure_firstOpenSet_real h a k,
            mul_assoc]
  rw [hdecomp, secondMomentBoundN2_def]
  refine Summable.tsum_le_tsum hterm_le ?_ (summable_secondMomentBoundN2 h hr)
  exact Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg (measurableSet_firstOpenSet a k)
    (fun _ _ ↦ sq_nonneg _)) hterm_le (summable_secondMomentBoundN2 h hr)

/-- First-moment integrability of `n2StepInc z a` under `noiseLayerMeasure` when `r > 0`. -/
theorem integrable_n2StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    Integrable (fun u : NoiseLayer ↦ n2StepInc z a u) (noiseLayerMeasure ε₀ ε₁ h) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_n2StepInc_sq h hr z a))
    (measurable_n2StepInc z a).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|n2StepInc z a u| - 1), sq_abs (n2StepInc z a u)]

/-- Spatial translation invariance of the expected 1-step increment `E[n2StepInc z a]`. -/
theorem integral_n2StepInc_eq_zero {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (_hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    ∫ u, n2StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      ∫ u, n2StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  have hshift_meas : Measurable (fun u : NoiseLayer ↦ fun i ↦ u (i + a)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + a)
  have heq : (fun u : NoiseLayer ↦ n2StepInc z a u) =
      (fun u : NoiseLayer ↦ n2StepInc z 0 u) ∘ (fun u : NoiseLayer ↦ fun i ↦ u (i + a)) :=
    funext (n2StepInc_shift z a)
  rw [heq]
  exact (integral_map hshift_meas.aemeasurable
    (measurable_n2StepInc z 0).aestronglyMeasurable).symm.trans
    (by rw [noiseLayerMeasure_map_shift ε₀ ε₁ h a])

end SecondMomentN2

/-! ### Part 2: General Cylinder Evaluations on `firstOpenSet b 1` and `firstOpenSet b (m + 2)` -/

section CylinderEvaluationsN2

/-- Effective first-open base index `b = if z 0 then 0 else -1` for right-padded `n = 2` walks. -/
def rightBaseN2 (z : ℕ → Bool) : ℤ := if z 0 then 0 else -1

theorem rightBaseN2_def (z : ℕ → Bool) :
    rightBaseN2 z = if z 0 then 0 else -1 := by
  exact rfl

/-- Deterministic bound `|n2StepInc z 0 u| ≤ k + 5 / 2` on `firstOpenSet (rightBaseN2 z) k`. -/
theorem n2StepInc_abs_le_of_firstOpen_rightBase {z : ℕ → Bool} {u : NoiseLayer} {k : ℕ}
    (hu : u ∈ firstOpenSet (rightBaseN2 z) k) :
    |n2StepInc z 0 u| ≤ (k : ℝ) + 5 / 2 := by
  rw [firstOpenSet_def] at hu
  rcases hu with ⟨hprev, hopen⟩
  have hlow : -(3 / 2 : ℝ) ≤ n2StepInc z 0 u := n2_step_ge_neg_three_halves z 0 u
  have ha' : nextRightBoundary2 z 0 u ≤ (k : ℤ) := by
    cases hz0 : z 0
    · have hb : rightBaseN2 z = -1 := by simp [rightBaseN2, hz0]
      rw [hb] at hprev hopen
      cases k with
      | zero =>
        have hu0 : u 0 = .openSite := by convert hopen using 2; omega
        rw [nextRightBoundary2_def, ite_eq_left (by simp [hz0, hu0])]; omega
      | succ j =>
        have hu0 : u 0 ≠ .openSite := by
          have := hprev 0 (by omega); convert this using 2; omega
        have hprev' : ∀ m < j, u (0 + 1 + (m : ℤ)) ≠ .openSite := fun m hm ↦ by
          have := hprev (m + 1) (by omega); convert this using 2; omega
        have hopen' : u (0 + 1 + (j : ℤ)) = .openSite := by convert hopen using 2; omega
        rw [nextRightBoundary2_of_firstOpen hprev' hopen', ite_eq_right (by simp [hu0])]; omega
    · have hb : rightBaseN2 z = 0 := by simp [rightBaseN2, hz0]
      rw [hb] at hprev hopen
      rw [nextRightBoundary2_of_firstOpen hprev hopen, ite_eq_right (by simp [hz0])]; omega
  have hup : n2StepInc z 0 u ≤ (k : ℝ) + 1 := by
    simp only [n2StepInc_def, modPos2_eq, Int.cast_zero, zero_add]
    have h1 := modOffset2_le_zero
      (toEnvelope (nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u) 1))
      (toEnvelope (nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u) 0))
    have h2 := modOffset2_ge_neg_one (toEnvelope (z 1)) (toEnvelope (z 0))
    have h3 : (nextRightBoundary2 z 0 u : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha'
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Unfolding `nextBoundarySeq2 z 0 u a' m` to its single local window evaluation. -/
theorem nextBoundarySeq2_zero_eval {z : ℕ → Bool} {u : NoiseLayer} {a' : ℤ} (m : ℕ) :
    nextBoundarySeq2 z 0 u a' m =
      decide (envelopeLocalFn 2 (fun k : Fin 2 ↦ padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)))
        (u (a' - (m : ℤ))) = .one) := by
  simp only [nextBoundarySeq2_apply, graphicalStep_apply]
  rw [show windowAt 2 (padRight z 0) (a' - (m : ℤ)) =
      fun k : Fin 2 ↦ padRight z 0 (a' - (m : ℤ) + (k.1 : ℤ)) from
    funext (windowAt_apply 2 (padRight z 0) (a' - (m : ℤ)))]

/-- Exact evaluation on `firstOpenSet (rightBaseN2 z) (m + 2)` for any `z : ℕ → Bool` and `m : ℕ`.
-/
theorem step_of_firstOpen_add_two {z : ℕ → Bool} {u : NoiseLayer} {m : ℕ}
    (hu : u ∈ firstOpenSet (rightBaseN2 z) (m + 2)) :
    let b := rightBaseN2 z
    let z' := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u)
    nextRightBoundary2 z 0 u = b + 2 + (m : ℤ) ∧
    z' 1 = decide (u (b + 1 + (m : ℤ)) = .forceOne) ∧
    z' 0 = decide (u (b + 2 + (m : ℤ)) = .forceOne) := by
  dsimp only
  set b := rightBaseN2 z
  rw [firstOpenSet_def] at hu
  rcases hu with ⟨hprev, hopen⟩
  have hne1 : u (b + 1 + (m : ℤ)) ≠ .openSite := hprev m (by omega)
  have hne2 : u (b + 2 + (m : ℤ)) ≠ .openSite := by
    have := hprev (m + 1) (by omega); convert this using 2; omega
  have ha' : nextRightBoundary2 z 0 u = b + 2 + (m : ℤ) := by
    cases hz0 : z 0
    · have hb : b = -1 := by simp [b, rightBaseN2, hz0]
      rw [hb] at hprev hopen ⊢
      have hu0 : u 0 ≠ .openSite := by
        have := hprev 0 (by omega); convert this using 2; omega
      have hprev' : ∀ k < m + 1, u (0 + 1 + (k : ℤ)) ≠ .openSite := fun k hk ↦ by
        have := hprev (k + 1) (by omega); convert this using 2; omega
      have hopen' : u (0 + 1 + ((m + 1 : ℕ) : ℤ)) = .openSite := by
        convert hopen using 2; omega
      rw [nextRightBoundary2_of_firstOpen hprev' hopen', ite_eq_right (by simp [hu0])]
      omega
    · have hb : b = 0 := by simp [b, rightBaseN2, hz0]
      rw [hb] at hprev hopen ⊢
      rw [nextRightBoundary2_of_firstOpen hprev hopen, ite_eq_right (by simp [hz0])]
      omega
  refine ⟨ha', ?_, ?_⟩
  · rw [ha', nextBoundarySeq2_zero_eval 1]
    have hidx : b + 2 + (m : ℤ) - (1 : ℕ) = b + 1 + (m : ℤ) := by omega
    rw [hidx]
    cases hu1 : u (b + 1 + (m : ℤ)) with
    | forceZero => simp
    | forceOne => simp
    | openSite => exact absurd hu1 hne1
  · rw [ha', nextBoundarySeq2_zero_eval 0]
    have hidx : b + 2 + (m : ℤ) - (0 : ℕ) = b + 2 + (m : ℤ) := by omega
    rw [hidx]
    cases hu2 : u (b + 2 + (m : ℤ)) with
    | forceZero => simp
    | forceOne => simp
    | openSite => exact absurd hu2 hne2

private def addTwoCylN2 (b : ℤ) (m : ℕ) (x2 x1 : LocalNoise) : List (ℤ × Set LocalNoise) :=
  (b + 2 + (m : ℤ), {x2}) :: (b + 1 + (m : ℤ), {x1}) ::
    (b + 3 + (m : ℤ), {.openSite}) :: avoidOpenPrefixFrom (b + 1) m

private lemma addTwoCylN2_nodup (b : ℤ) (m : ℕ) (x2 x1 : LocalNoise) :
    ((addTwoCylN2 b m x2 x1).map Prod.fst).Nodup := by
  simp only [addTwoCylN2, List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
  refine ⟨⟨by omega, by omega, ?_⟩, ⟨by omega, ?_⟩, ?_,
    nodup_avoidOpenPrefixFrom_fst (b + 1) m⟩
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega
  · rintro ⟨p, hp, h⟩; have := mem_avoidOpenPrefixFrom_bounds (b + 1) m p hp; omega

private def addTwoPiecesN2 (b : ℤ) (m : ℕ) (v10 v00 v01 v11 : ℝ) : List (Set NoiseLayer × ℝ) :=
  [(cylOfList (addTwoCylN2 b m .forceZero .forceOne), v10),
   (cylOfList (addTwoCylN2 b m .forceZero .forceZero), v00),
   (cylOfList (addTwoCylN2 b m .forceOne .forceZero), v01),
   (cylOfList (addTwoCylN2 b m .forceOne .forceOne), v11)]

private lemma addTwoPiecesN2_props (b : ℤ) (m : ℕ) (v10 v00 v01 v11 : ℝ) :
    let pieces := addTwoPiecesN2 b m v10 v00 v01 v11
    (⋃ p ∈ pieces, p.1) = firstOpenSet b (m + 2) ∧
    (pieces.map Prod.fst).Pairwise Disjoint ∧
    (∀ p ∈ pieces, MeasurableSet p.1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext u
    simp only [addTwoPiecesN2, addTwoCylN2, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      mem_cylOfList_avoidOpenPrefixFrom_iff, firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h2, h1, h3, hprev⟩ | ⟨h2, h1, h3, hprev⟩ |
              ⟨h2, h1, h3, hprev⟩ | ⟨h2, h1, h3, hprev⟩) <;>
      · refine ⟨fun j hj ↦ ?_, by convert h3 using 2; omega⟩
        by_cases hj1 : j = m
        · subst hj1; rw [h1]; decide
        · by_cases hj2 : j = m + 1
          · subst hj2
            convert (show u (b + 2 + (m : ℤ)) ≠ .openSite by rw [h2]; decide) using 2
            omega
          · exact hprev j (by omega)
    · rintro ⟨hprev, hopen⟩
      have h1 : u (b + 1 + (m : ℤ)) ≠ .openSite := by simpa using hprev m (by omega)
      have h2 : u (b + 2 + (m : ℤ)) ≠ .openSite := by
        have := hprev (m + 1) (by omega); convert this using 2; omega
      have h3 : u (b + 3 + (m : ℤ)) = .openSite := by convert hopen using 2; omega
      have hp : ∀ j < m, u (b + 1 + (j : ℤ)) ≠ .openSite := fun j hj ↦ hprev j (by omega)
      cases hu1 : u (b + 1 + (m : ℤ)) <;> cases hu2 : u (b + 2 + (m : ℤ)) <;> simp_all
  · simp only [addTwoPiecesN2, addTwoCylN2, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, trivial, .nil⟩ <;>
      · rw [Set.disjoint_left]; intro u h1 h2
        simp only [cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at h1 h2
        simp_all
  · intro p hp
    simp only [addTwoPiecesN2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact measurableSet_cylOfList _

private lemma addTwoPiecesN2_sum {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (b : ℤ) (m : ℕ)
    (v10 v00 v01 v11 : ℝ) :
    ((addTwoPiecesN2 b m v10 v00 v01 v11).map
      (fun p ↦ p.2 * (noiseLayerMeasure ε₀ ε₁ h).real p.1)).sum =
      (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
        ((v10 * (ε₁ * ε₀) + v00 * ε₀ ^ 2) + (v01 * (ε₀ * ε₁) + v11 * ε₁ ^ 2)) := by
  have hp1 := noiseLayerMeasure_cylOfList_real h (addTwoCylN2 b m .forceZero .forceOne)
    (addTwoCylN2_nodup b m _ _)
  have hp2 := noiseLayerMeasure_cylOfList_real h (addTwoCylN2 b m .forceZero .forceZero)
    (addTwoCylN2_nodup b m _ _)
  have hp3 := noiseLayerMeasure_cylOfList_real h (addTwoCylN2 b m .forceOne .forceZero)
    (addTwoCylN2_nodup b m _ _)
  have hp4 := noiseLayerMeasure_cylOfList_real h (addTwoCylN2 b m .forceOne .forceOne)
    (addTwoCylN2_nodup b m _ _)
  simp only [addTwoPiecesN2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hp1, hp2, hp3, hp4]
  simp only [addTwoCylN2, List.map_cons, List.prod_cons, pmf_toMeasure_real_singleton,
    prod_avoidOpenPrefixFrom_real h (b + 1) m]
  ring

/-- Unified lower bound on `firstOpenSet (rightBaseN2 z) (m + 2)` for any `z : ℕ → Bool`. -/
theorem setIntegral_firstOpen_add_two_general {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (z : ℕ → Bool) (m : ℕ) {g : NoiseLayer → ℝ}
    (hg : IntegrableOn g (firstOpenSet (rightBaseN2 z) (m + 2)) (noiseLayerMeasure ε₀ ε₁ h))
    (d10 d00 d01 d11 : ℝ)
    (hstep : ∀ u ∈ firstOpenSet (rightBaseN2 z) (m + 2),
      let z' := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u)
      n2StepInc z 0 u +
        (match (z' 1, z' 0) with
          | (true, false) => d10 | (false, false) => d00
          | (false, true) => d01 | (true, true) => d11) ≤ g u) :
    let b := rightBaseN2 z
    let old := modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))
    (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
      ((((b : ℝ) + (m : ℝ) + 1 - old + d10) * (ε₁ * ε₀) +
        ((b : ℝ) + (m : ℝ) + 3 / 2 - old + d00) * ε₀ ^ 2) +
       (((b : ℝ) + (m : ℝ) + 2 - old + d01) * (ε₀ * ε₁) +
        ((b : ℝ) + (m : ℝ) + 2 - old + d11) * ε₁ ^ 2)) ≤
      ∫ u in firstOpenSet (rightBaseN2 z) (m + 2), g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let b := rightBaseN2 z
  let old := modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))
  let v10 := (b : ℝ) + (m : ℝ) + 1 - old + d10
  let v00 := (b : ℝ) + (m : ℝ) + 3 / 2 - old + d00
  let v01 := (b : ℝ) + (m : ℝ) + 2 - old + d01
  let v11 := (b : ℝ) + (m : ℝ) + 2 - old + d11
  let pieces := addTwoPiecesN2 b m v10 v00 v01 v11
  obtain ⟨hcov, hdisj, hmeas⟩ := addTwoPiecesN2_props b m v10 v00 v01 v11
  have hlb : ∀ p ∈ pieces, ∀ u ∈ p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b (m + 2) := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    obtain ⟨ha', hz'1, hz'0⟩ := step_of_firstOpen_add_two hfo
    have hbase := hstep u hfo
    dsimp only at hbase
    refine le_trans ?_ hbase
    rw [n2StepInc_def]; dsimp only
    rw [modPos2_eq, modPos2_eq, hz'1, hz'0, ha']
    simp only [pieces, addTwoPiecesN2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      · simp only [addTwoCylN2, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at hu
        rcases hu with ⟨h2, h1, _⟩; rw [h1, h2]
        dsimp only [v10, v00, v01, v11, old]; push_cast; norm_num; linarith
  have hsum := sum_le_setIntegral_of_partition hg pieces hmeas hdisj hcov hlb
  dsimp only [pieces] at hsum
  rw [addTwoPiecesN2_sum h b m v10 v00 v01 v11] at hsum
  dsimp only [v10, v00, v01, v11, b, old] at hsum ⊢
  exact hsum

/-- Exact integral of `n2StepInc z 0` on `firstOpenSet (rightBaseN2 z) (m + 2)`. -/
theorem integral_firstOpen_add_two_n2StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (z : ℕ → Bool) (m : ℕ)
    (hint : IntegrableOn (n2StepInc z 0)
      (firstOpenSet (rightBaseN2 z) (m + 2)) (noiseLayerMeasure ε₀ ε₁ h)) :
    let old := modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))
    ∫ u in firstOpenSet (rightBaseN2 z) (m + 2), n2StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
        ((((rightBaseN2 z : ℝ) + (m : ℝ) + 1 - old) * (ε₁ * ε₀) +
          ((rightBaseN2 z : ℝ) + (m : ℝ) + 3 / 2 - old) * ε₀ ^ 2) +
         (((rightBaseN2 z : ℝ) + (m : ℝ) + 2 - old) * (ε₀ * ε₁) +
          ((rightBaseN2 z : ℝ) + (m : ℝ) + 2 - old) * ε₁ ^ 2)) := by
  let b := rightBaseN2 z
  let old := modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))
  let v10 := (b : ℝ) + (m : ℝ) + 1 - old
  let v00 := (b : ℝ) + (m : ℝ) + 3 / 2 - old
  let v01 := (b : ℝ) + (m : ℝ) + 2 - old
  let v11 := (b : ℝ) + (m : ℝ) + 2 - old
  let pieces := addTwoPiecesN2 b m v10 v00 v01 v11
  obtain ⟨hcov, hdisj, hmeas⟩ := addTwoPiecesN2_props b m v10 v00 v01 v11
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n2StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b (m + 2) := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    obtain ⟨ha', hz'1, hz'0⟩ := step_of_firstOpen_add_two hfo
    rw [n2StepInc_def]; dsimp only
    rw [modPos2_eq, modPos2_eq, hz'1, hz'0, ha']
    simp only [pieces, addTwoPiecesN2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      · simp only [addTwoCylN2, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at hu
        rcases hu with ⟨h2, h1, _⟩; rw [h1, h2]
        dsimp only [v10, v00, v01, v11, old]; push_cast; norm_num; ring
  rw [eq_setIntegral_of_partition hint pieces hmeas hdisj hcov heq]
  dsimp only [pieces]
  rw [addTwoPiecesN2_sum h b m v10 v00 v01 v11]

/-- Exact integral of `n2StepInc z 0` on `firstOpenSet (rightBaseN2 z) 1` for `z ∈ S₁`. -/
theorem integral_firstOpen_one_S1_n2StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz : z 1 = true ∨ z 0 = true)
    (hint : IntegrableOn (n2StepInc z 0)
      (firstOpenSet (rightBaseN2 z) 1) (noiseLayerMeasure ε₀ ε₁ h)) :
    let old := modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))
    ∫ u in firstOpenSet (rightBaseN2 z) 1, n2StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      rParam ε₀ ε₁ *
        (((rightBaseN2 z : ℝ) - old) * (ε₁ * ε₀) +
         ((rightBaseN2 z : ℝ) + 1 / 2 - old) * ((1 - ε₁) * ε₀) +
         ((rightBaseN2 z : ℝ) + 1 - old) * (ε₁ * ε₁) +
         ((rightBaseN2 z : ℝ) + 1 - old) * ((1 - ε₁) * ε₁)) := by
  let b := rightBaseN2 z
  let old := modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0))
  let c1 : List (ℤ × Set LocalNoise) :=
    [(b, {.forceOne}), (b + 1, {.forceZero}), (b + 2, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(b, {y | y ≠ .forceOne}), (b + 1, {.forceZero}), (b + 2, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(b, {.forceOne}), (b + 1, {.forceOne}), (b + 2, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(b, {y | y ≠ .forceOne}), (b + 1, {.forceOne}), (b + 2, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, (b : ℝ) - old), (cylOfList c2, (b : ℝ) + 1 / 2 - old),
     (cylOfList c3, (b : ℝ) + 1 - old), (cylOfList c4, (b : ℝ) + 1 - old)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet b 1 := by
    ext u
    simp only [pieces, c1, c2, c3, c4, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ,
      and_true, firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h2 using 2; omega⟩
        have : m = 0 := by omega
        subst this; simp [h1]
    · rintro ⟨hprev, h2⟩
      have h1 : u (b + 1) ≠ .openSite := by simpa using hprev 0 (by omega)
      have h2' : u (b + 2) = .openSite := by convert h2 using 2; omega
      cases hu0 : u b <;> cases hu1 : u (b + 1) <;> simp_all
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint := by
    simp only [pieces, c1, c2, c3, c4, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, trivial, .nil⟩ <;>
      · rw [Set.disjoint_left]; intro u h1 h2
        simp only [cylOfList_cons, cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_univ, and_true] at h1 h2
        simp_all
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n2StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b 1 := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    rw [firstOpenSet_def] at hfo
    rcases hfo with ⟨hprev, hopen⟩
    have hne1 : u (b + 1) ≠ .openSite := by simpa using hprev 0 (by omega)
    have ha' : nextRightBoundary2 z 0 u = b + 1 := by
      cases hz0 : z 0
      · have hb : b = -1 := by simp [b, rightBaseN2, hz0]
        rw [hb] at hne1 hopen ⊢
        have hu0 : u 0 ≠ .openSite := by simpa using hne1
        have hopen' : u (0 + 1 + ((0 : ℕ) : ℤ)) = .openSite := by
          convert hopen using 2; omega
        rw [nextRightBoundary2_of_firstOpen (k := 0) (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
          hopen', ite_eq_right (by simp [hu0])]
        norm_num
      · have hb : b = 0 := by simp [b, rightBaseN2, hz0]
        rw [hb] at hprev hopen ⊢
        rw [nextRightBoundary2_of_firstOpen hprev hopen, ite_eq_right (by simp [hz0])]
        norm_num
    rw [n2StepInc_def]; dsimp only
    rw [ha', modPos2_eq, modPos2_eq, nextBoundarySeq2_zero_eval 0,
      nextBoundarySeq2_zero_eval 1]
    have h0idx : b + 1 - (0 : ℕ) = b + 1 := by omega
    have h1idx : b + 1 - (1 : ℕ) = b := by omega
    rw [h0idx, h1idx]
    have hwin1 : ∀ x : LocalNoise, x ≠ .forceOne →
        decide (envelopeLocalFn 2
          (fun k : Fin 2 ↦ padRight z 0 (b + (k.1 : ℤ))) x = .one) = false := by
      intro x hx
      cases x
      · simp
      · exact absurd rfl hx
      · simp only [envelopeLocalFn_openSite, decide_eq_false_iff_not]
        cases hz0 : z 0
        · have hz1 : z 1 = true := hz.resolve_right (by simp [hz0])
          have hb : b = -1 := by simp [b, rightBaseN2, hz0]
          rw [hb]
          split_ifs with ha h1
          · have ha0 := ha 0; simp [hz1] at ha0
          · simp
          · simp
        · have hb : b = 0 := by simp [b, rightBaseN2, hz0]
          rw [hb]
          split_ifs with ha h1
          · have ha1 := ha 1; simp at ha1
          · simp
          · simp
    have hwin1_true :
        decide (envelopeLocalFn 2
          (fun k : Fin 2 ↦ padRight z 0 (b + (k.1 : ℤ))) .forceOne = .one) = true := by
      simp
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c1, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hu0, hu1, _⟩; rw [hu0, hu1, hwin1_true]
      simp only [envelopeLocalFn_forceZero, reduceCtorEq, decide_false, toEnvelope_true,
        toEnvelope_false, modOffset2_one_zero]
      dsimp only [old]; push_cast; ring
    · simp only [c2, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hu0, hu1, _⟩; rw [hu1, hwin1 _ hu0]
      simp only [envelopeLocalFn_forceZero, reduceCtorEq, decide_false, toEnvelope_false,
        modOffset2_zero_zero]
      dsimp only [old]; push_cast; ring
    · simp only [c3, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hu0, hu1, _⟩; rw [hu0, hu1, hwin1_true]
      simp only [envelopeLocalFn_forceOne, decide_true, toEnvelope_true, modOffset2_one_right]
      dsimp only [old]; push_cast; ring
    · simp only [c4, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hu0, hu1, _⟩; rw [hu1, hwin1 _ hu0]
      simp only [envelopeLocalFn_forceOne, decide_true, toEnvelope_false, toEnvelope_true,
        modOffset2_one_right]
      dsimp only [old]; push_cast; ring
  rw [eq_setIntegral_of_partition hint pieces
    (fun p hp ↦ by
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact measurableSet_cylOfList _)
    hdisj hcov heq]
  have hnodup : ∀ s : Set LocalNoise, ∀ y : LocalNoise,
      ([(b, s), (b + 1, {y}), (b + 2, {.openSite})].map Prod.fst).Nodup := fun _ _ ↦ by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hp1 := noiseLayerMeasure_cylOfList_real h c1 (hnodup _ _)
  have hp2 := noiseLayerMeasure_cylOfList_real h c2 (hnodup _ _)
  have hp3 := noiseLayerMeasure_cylOfList_real h c3 (hnodup _ _)
  have hp4 := noiseLayerMeasure_cylOfList_real h c4 (hnodup _ _)
  simp only [pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hp1, hp2, hp3, hp4]
  simp only [c1, c2, c3, c4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton]
  dsimp only [b, old]; ring

end CylinderEvaluationsN2

end Papers.arxiv_2506_18632
