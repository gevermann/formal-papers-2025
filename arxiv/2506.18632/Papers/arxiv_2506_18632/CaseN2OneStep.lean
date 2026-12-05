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

public import Papers.arxiv_2506_18632.CaseN2Markov

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case `n = 2`: Exact One-Step Drift on `S₁` and One-Step `(0, 0)` Lower Bound

Computes the exact one-step drift `driftN2_S1` (`eq:1stepn21`) for `z 1 = true ∨ z 0 = true` via the
unified `firstOpenSet (rightBaseN2 z)` partition, establishes the exact `k = 0, 1` partition lower
bounds for `z = (0, 0)` (`eq:trans00`), and proves the one-step lower bound `driftN2_00_lb ε₀ ε₁ ≤
E[n2StepInc z a]` (`eq:inf00`) for Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`, Section 3.2).
Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Exact One-Step Drift for `f_t ∈ {(0, 1), (1, 0), (1, 1)}` -/

section OneStepS1N2

private lemma rightBaseN2_sub_old_S1 {z : ℕ → Bool} (hz : z 1 = true ∨ z 0 = true) :
    (rightBaseN2 z : ℝ) - modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) = 0 := by
  cases hz0 : z 0
  · have hz1 : z 1 = true := hz.resolve_right (by simp [hz0])
    rw [rightBaseN2_def, hz0, hz1]; simp
  · rw [rightBaseN2_def, hz0]; simp

/-- Exact integral of `n2StepInc z 0` on `firstOpenSet (rightBaseN2 z) 0` when
`z 1 = true ∨ z 0 = true`. -/
private lemma setIntegral_firstOpen_zero_S1 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 1 = true ∨ z 0 = true) :
    ∫ u in firstOpenSet (rightBaseN2 z) 0, n2StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      rParam ε₀ ε₁ * (-ε₁ * (1 - ε₁) - (1 / 2) * (1 - ε₁) ^ 2) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  let b := rightBaseN2 z
  have hint : IntegrableOn (n2StepInc z 0) (firstOpenSet b 0) P :=
    (integrable_n2StepInc h hr z 0).integrableOn
  let c1 : List (ℤ × Set LocalNoise) := [(b, {.forceOne}), (b + 1, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(b, {y | y ≠ .forceOne}), (b - 1, {.forceOne}), (b + 1, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(b, {y | y ≠ .forceOne}), (b - 1, {y | y ≠ .forceOne}), (b + 1, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, 0), (cylOfList c2, -1), (cylOfList c3, -(1 / 2 : ℝ))]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet b 0 := by
    ext u
    simp only [pieces, c1, c2, c3, List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion,
      exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons, cylOfList_nil,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true,
      firstOpenSet_def, Nat.not_lt_zero, IsEmpty.forall_iff, Int.ofNat_zero, add_zero]
    cases hu0 : u b <;> cases hum1 : u (b - 1) <;> simp
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint := by
    simp only [pieces, c1, c2, c3, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    refine ⟨⟨?_, ?_⟩, ?_, trivial, .nil⟩ <;>
      · rw [Set.disjoint_left]; intro u h1 h2
        simp only [cylOfList_cons, cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_univ, and_true] at h1 h2
        simp_all
  have hbold : (b : ℝ) - modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) = 0 :=
    rightBaseN2_sub_old_S1 hz
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n2StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hu_open : u (b + 1) = .openSite := by
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [c1, c2, c3, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu <;> tauto
    have ha' : nextRightBoundary2 z 0 u = b := by
      cases hz0 : z 0
      · have hb : b = -1 := by rw [show b = rightBaseN2 z from rfl, rightBaseN2_def, hz0]; rfl
        rw [hb] at hu_open ⊢
        have hu0 : u 0 = .openSite := by convert hu_open using 2; omega
        rw [nextRightBoundary2_def, ite_eq_left (by simp [hz0, hu0])]; norm_num
      · have hb : b = 0 := by rw [show b = rightBaseN2 z from rfl, rightBaseN2_def, hz0]; rfl
        rw [hb] at hu_open ⊢
        rw [nextRightBoundary2_of_firstOpen (k := 0) (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
          hu_open, ite_eq_right (by simp [hz0]), Int.ofNat_zero, add_zero]
    have hwin0_false : ∀ x : LocalNoise, x ≠ .forceOne →
        decide (envelopeLocalFn 2
          (fun k : Fin 2 ↦ padRight z 0 (b + (k.1 : ℤ))) x = .one) = false := by
      intro x hx
      cases x
      · simp
      · exact absurd rfl hx
      · simp only [envelopeLocalFn_openSite, decide_eq_false_iff_not]
        cases hz0 : z 0
        · have hz1 : z 1 = true := hz.resolve_right (by simp [hz0])
          have hb : b = -1 := by rw [show b = rightBaseN2 z from rfl, rightBaseN2_def, hz0]; rfl
          rw [hb]; split_ifs with ha h1
          · have ha0 := ha 0; simp [hz1] at ha0
          · simp
          · simp
        · have hb : b = 0 := by rw [show b = rightBaseN2 z from rfl, rightBaseN2_def, hz0]; rfl
          rw [hb]; split_ifs with ha h1
          · have ha1 := ha 1; simp at ha1
          · simp
          · simp
    have hwinm1_false : ∀ x : LocalNoise, x ≠ .forceOne →
        decide (envelopeLocalFn 2
          (fun k : Fin 2 ↦ padRight z 0 (b - 1 + (k.1 : ℤ))) x = .one) = false := by
      intro x hx
      cases x
      · simp
      · exact absurd rfl hx
      · simp only [envelopeLocalFn_openSite, decide_eq_false_iff_not]
        cases hz0 : z 0
        · have hz1 : z 1 = true := hz.resolve_right (by simp [hz0])
          have hb : b = -1 := by rw [show b = rightBaseN2 z from rfl, rightBaseN2_def, hz0]; rfl
          rw [hb]; split_ifs with ha h1
          · have ha1 := ha 1; simp [hz1] at ha1
          · simp
          · simp
        · have hb : b = 0 := by rw [show b = rightBaseN2 z from rfl, rightBaseN2_def, hz0]; rfl
          rw [hb]; split_ifs with ha h1
          · have ha1 := ha 1; simp [hz0] at ha1
          · simp
          · simp
    rw [n2StepInc_def]; dsimp only
    rw [ha', modPos2_eq, modPos2_eq, nextBoundarySeq2_zero_eval 0, nextBoundarySeq2_zero_eval 1]
    have hb0 : b - (0 : ℕ) = b := by omega
    have hb1 : b - (1 : ℕ) = b - 1 := by omega
    rw [hb0, hb1]
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [c1, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rw [hu.1]; simp; linarith [hbold]
    · simp only [c2, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hub, hum1, _⟩
      rw [hwin0_false _ hub, hum1]; simp; linarith [hbold]
    · simp only [c3, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hub, hum1, _⟩
      rw [hwin0_false _ hub, hwinm1_false _ hum1]
      simp only [toEnvelope_false, modOffset2_zero_zero]
      linarith [hbold]
  rw [eq_setIntegral_of_partition hint pieces
    (fun p hp ↦ by
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact measurableSet_cylOfList _)
    hdisj hcov heq]
  have hnodup1 : ([(b, ({.forceOne} : Set LocalNoise)), (b + 1, {.openSite})].map Prod.fst).Nodup :=
    by simp
  have hnodup2 : ∀ s1 s2 : Set LocalNoise,
      ([(b, s1), (b - 1, s2), (b + 1, {.openSite})].map Prod.fst).Nodup := fun _ _ ↦ by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hp1 := noiseLayerMeasure_cylOfList_real h c1 hnodup1
  have hp2 := noiseLayerMeasure_cylOfList_real h c2 (hnodup2 _ _)
  have hp3 := noiseLayerMeasure_cylOfList_real h c3 (hnodup2 _ _)
  simp only [pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hp1, hp2, hp3]
  simp only [c1, c2, c3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton]
  ring

/-- Exact 1-step drift `E[Δj̃ | f_t ∈ {(0, 1), (1, 0), (1, 1)}] = driftN2_S1 ε₀ ε₁` (`eq:1stepn21`).
-/
theorem integral_n2StepInc_eq_driftN2_S1 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 1 = true ∨ z 0 = true) (a : ℤ) :
    ∫ u, n2StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) = driftN2_S1 ε₀ ε₁ := by
  rw [integral_n2StepInc_eq_zero h hr z a]
  let P := noiseLayerMeasure ε₀ ε₁ h
  let b := rightBaseN2 z
  have hint := integrable_n2StepInc h hr z 0
  have hcompl : (⋃ k : ℕ, firstOpenSet b k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr b
  have hdecomp : ∫ u, n2StepInc z 0 u ∂P =
      ∑' k : ℕ, ∫ u in firstOpenSet b k, n2StepInc z 0 u ∂P := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      integral_iUnion (measurableSet_firstOpenSet b) (pairwise_disjoint_firstOpenSet b)
        hint.integrableOn]
  have hsum : Summable (fun k : ℕ ↦ ∫ u in firstOpenSet b k, n2StepInc z 0 u ∂P) :=
    summable_firstOpen_of_bound h hr b hint (5 / 2) 1 (by norm_num) zero_le_one
      fun k u hu ↦ by
        have habs := n2StepInc_abs_le_of_firstOpen_rightBase hu
        nlinarith [sq_nonneg (|n2StepInc z 0 u| - 1), sq_abs (n2StepInc z 0 u)]
  rw [hdecomp, Summable.tsum_eq_zero_add hsum,
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum)]
  have hbold : (rightBaseN2 z : ℝ) - modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) = 0 :=
    rightBaseN2_sub_old_S1 hz
  have h0 := setIntegral_firstOpen_zero_S1 h hr hz
  have h1 : ∫ u in firstOpenSet b 1, n2StepInc z 0 u ∂P =
      rParam ε₀ ε₁ * (0 * (ε₁ * ε₀) + (1 / 2) * ((1 - ε₁) * ε₀) +
        1 * (ε₁ * ε₁) + 1 * ((1 - ε₁) * ε₁)) := by
    have hev := integral_firstOpen_one_S1_n2StepInc h hz hint.integrableOn
    dsimp only at hev
    rw [hev, show (rightBaseN2 z : ℝ) =
      modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) by linarith [hbold]]
    ring
  have hm_exact : ∀ m : ℕ,
      ∫ u in firstOpenSet b (m + 2), n2StepInc z 0 u ∂P =
        (1 - rParam ε₀ ε₁) ^ m * rParam ε₀ ε₁ *
          ((((m : ℝ) + 1) * (ε₁ * ε₀) + ((m : ℝ) + 3 / 2) * ε₀ ^ 2) +
           (((m : ℝ) + 2) * (ε₀ * ε₁) + ((m : ℝ) + 2) * ε₁ ^ 2)) := fun m ↦ by
    have hev := integral_firstOpen_add_two_n2StepInc h z m hint.integrableOn
    dsimp only at hev
    rw [hev, show (rightBaseN2 z : ℝ) =
      modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) by linarith [hbold]]
    ring
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  have hgeom0 := tsum_geom_mul_r h hr
  have hgeom1 := tsum_nat_mul_geom_mul_r h hr
  rw [hq] at hgeom0 hgeom1
  obtain ⟨hε0, hε1, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hq0 : 0 ≤ ε₀ + ε₁ := add_nonneg hε0 hε1
  have hq1 : ε₀ + ε₁ < 1 := by rw [← hq]; linarith
  have hnorm : ‖ε₀ + ε₁‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have htail_eval :
      ∑' m : ℕ, (ε₀ + ε₁) ^ m * rParam ε₀ ε₁ *
        ((((m : ℝ) + 1) * (ε₁ * ε₀) + ((m : ℝ) + 3 / 2) * ε₀ ^ 2) +
         (((m : ℝ) + 2) * (ε₀ * ε₁) + ((m : ℝ) + 2) * ε₁ ^ 2)) =
      (ε₀ + ε₁) ^ 3 / rParam ε₀ ε₁ +
        (1 * (ε₁ * ε₀) + (3 / 2) * ε₀ ^ 2 + 2 * (ε₀ * ε₁) + 2 * ε₁ ^ 2) := by
    have hrew : ∀ m : ℕ, (ε₀ + ε₁) ^ m * rParam ε₀ ε₁ *
        ((((m : ℝ) + 1) * (ε₁ * ε₀) + ((m : ℝ) + 3 / 2) * ε₀ ^ 2) +
         (((m : ℝ) + 2) * (ε₀ * ε₁) + ((m : ℝ) + 2) * ε₁ ^ 2)) =
        ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * (ε₀ + ε₁) ^ 2 +
          ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) *
            (1 * (ε₁ * ε₀) + (3 / 2) * ε₀ ^ 2 + 2 * (ε₀ * ε₁) + 2 * ε₁ ^ 2) := fun m ↦ by ring
    simp_rw [hrew]
    have h1s : (∑' m : ℕ, ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * (ε₀ + ε₁) ^ 2) =
        ((ε₀ + ε₁) / rParam ε₀ ε₁) * (ε₀ + ε₁) ^ 2 := by
      rw [tsum_mul_right, hgeom1]
    have h0s : (∑' m : ℕ, ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) *
          (1 * (ε₁ * ε₀) + (3 / 2) * ε₀ ^ 2 + 2 * (ε₀ * ε₁) + 2 * ε₁ ^ 2)) =
        1 * (1 * (ε₁ * ε₀) + (3 / 2) * ε₀ ^ 2 + 2 * (ε₀ * ε₁) + 2 * ε₁ ^ 2) := by
      rw [tsum_mul_right, hgeom0]
    rw [Summable.tsum_add
      (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right _).mul_right _)
      (((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_right _),
      h1s, h0s]
    ring
  have htail : ∑' m : ℕ, ∫ u in firstOpenSet b (m + 1 + 1), n2StepInc z 0 u ∂P =
      ∑' m : ℕ, (ε₀ + ε₁) ^ m * rParam ε₀ ε₁ *
        ((((m : ℝ) + 1) * (ε₁ * ε₀) + ((m : ℝ) + 3 / 2) * ε₀ ^ 2) +
         (((m : ℝ) + 2) * (ε₀ * ε₁) + ((m : ℝ) + 2) * ε₁ ^ 2)) :=
    tsum_congr fun m ↦ by
      have := hm_exact m; rw [hq] at this; simpa [Nat.add_assoc] using this
  have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr.ne'
  change ∫ u in firstOpenSet b 0, n2StepInc z 0 u ∂P +
    (∫ u in firstOpenSet b 1, n2StepInc z 0 u ∂P +
      ∑' m : ℕ, ∫ u in firstOpenSet b (m + 1 + 1), n2StepInc z 0 u ∂P) = driftN2_S1 ε₀ ε₁
  rw [h0, h1, htail, htail_eval, driftN2_S1_def, rParam_eq]
  field_simp [hr']; ring

end OneStepS1N2

/-! ### Part 2: Global `(0, 0)` Partition Lower Bound (`eq:trans00`) and One-Step (`eq:inf00`) -/

section CaseZeroZeroOneStepN2

private lemma setIntegral_firstOpen_neg_one_zero_z00 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : IntegrableOn g (firstOpenSet (-1) 0) (noiseLayerMeasure ε₀ ε₁ h))
    (d00 dS1 : ℝ) (hd : d00 ≤ dS1)
    (hstep : ∀ u ∈ firstOpenSet (-1) 0,
      let z' := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u)
      n2StepInc z 0 u + (if z' 1 = true ∨ z' 0 = true then dS1 else d00) ≤ g u) :
    rParam ε₀ ε₁ *
      ((-(3 / 2 : ℝ) + d00) * (ε₀ * rParam ε₀ ε₁) +
       (-(3 / 2 : ℝ) + dS1) * (ε₀ * ε₁) +
       (-(1 : ℝ) + d00) * ε₀ ^ 2 +
       (-(1 / 2 : ℝ) + dS1) * (1 - ε₀)) ≤
      ∫ u in firstOpenSet (-1) 0, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let c1 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.openSite}), (0, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.forceOne}), (0, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (-2, {.forceZero}), (0, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(-1, {y | y ≠ .forceZero}), (0, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, -(3 / 2 : ℝ) + d00), (cylOfList c2, -(3 / 2 : ℝ) + dS1),
     (cylOfList c3, -(1 : ℝ) + d00), (cylOfList c4, -(1 / 2 : ℝ) + dS1)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet (-1) 0 := by
    ext u
    simp only [pieces, c1, c2, c3, c4, List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion,
      exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons, cylOfList_nil,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true,
      firstOpenSet_def, Nat.not_lt_zero, IsEmpty.forall_iff, Int.ofNat_zero, add_zero]
    cases hum1 : u (-1) <;> cases hum2 : u (-2) <;> simp
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint := by
    simp only [pieces, c1, c2, c3, c4, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, trivial, .nil⟩ <;>
      · rw [Set.disjoint_left]; intro u h1 h2
        simp only [cylOfList_cons, cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_univ, and_true] at h1 h2
        simp_all
  have hlb : ∀ p ∈ pieces, ∀ u ∈ p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet (-1) 0 := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hfo' := hfo
    rw [firstOpenSet_def] at hfo'
    have hu0 : u 0 = .openSite := by simpa using hfo'.2
    have ha' : nextRightBoundary2 z 0 u = -1 := by
      rw [nextRightBoundary2_def, ite_eq_left (by simp [hz0, hu0])]; norm_num
    have hbase := hstep u hfo
    dsimp only at hbase
    refine le_trans ?_ hbase
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hlow := n2_step_ge_neg_three_halves z 0 u
      have hmin : (if nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u) 1 = true ∨
          nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u) 0 = true then dS1 else d00) ≥ d00 := by
        split_ifs <;> linarith
      linarith
    · simp only [c2, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hum1, hum2, _⟩
      rw [n2StepInc_def]; dsimp only
      rw [ha', modPos2_eq, modPos2_eq, nextBoundarySeq2_zero_eval 0, nextBoundarySeq2_zero_eval 1]
      have h0 : (-1 : ℤ) - (0 : ℕ) = -1 := by omega
      have h1 : (-1 : ℤ) - (1 : ℕ) = -2 := by omega
      rw [h0, h1, hum1, hum2, hz1, hz0]
      simp; linarith
    · simp only [c3, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hum1, hum2, _⟩
      rw [n2StepInc_def]; dsimp only
      rw [ha', modPos2_eq, modPos2_eq, nextBoundarySeq2_zero_eval 0, nextBoundarySeq2_zero_eval 1]
      have h0 : (-1 : ℤ) - (0 : ℕ) = -1 := by omega
      have h1 : (-1 : ℤ) - (1 : ℕ) = -2 := by omega
      rw [h0, h1, hum1, hum2, hz1, hz0]
      simp
    · simp only [c4, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hum1, _⟩
      rw [n2StepInc_def]; dsimp only
      rw [ha', modPos2_eq, modPos2_eq, nextBoundarySeq2_zero_eval 0]
      have hz'0 : decide (envelopeLocalFn 2
          (fun k : Fin 2 ↦ padRight z 0 (-1 - (0 : ℕ) + (k.1 : ℤ)))
          (u (-1 - (0 : ℕ))) = .one) = true := by
        rw [show (-1 : ℤ) - (0 : ℕ) = -1 by omega]
        have hall0 : (fun k : Fin 2 ↦ padRight z 0 (-1 + (k.1 : ℤ))) = fun _ ↦ .zero := by
          funext k; fin_cases k
          · simp [hz1]
          · simp [hz0]
        cases hum1' : u (-1)
        · exact absurd hum1' hum1
        · simp
        · rw [hall0]; simp
      rw [hz'0, hz1, hz0]
      simp; linarith
  have hsum := sum_le_setIntegral_of_partition hg pieces
    (fun p hp ↦ by
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact measurableSet_cylOfList _)
    hdisj hcov hlb
  have hp1 := noiseLayerMeasure_cylOfList_real h c1 (by decide)
  have hp2 := noiseLayerMeasure_cylOfList_real h c2 (by decide)
  have hp3 := noiseLayerMeasure_cylOfList_real h c3 (by decide)
  have hp4 := noiseLayerMeasure_cylOfList_real h c4 (by decide)
  simp only [pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [hp1, hp2, hp3, hp4] at hsum
  simp only [c1, c2, c3, c4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton] at hsum
  linarith

private lemma setIntegral_firstOpen_neg_one_one_z00 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    {z : ℕ → Bool} (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : IntegrableOn g (firstOpenSet (-1) 1) (noiseLayerMeasure ε₀ ε₁ h))
    (d00 dS1 : ℝ)
    (hstep : ∀ u ∈ firstOpenSet (-1) 1,
      let z' := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u)
      n2StepInc z 0 u + (if z' 1 = true ∨ z' 0 = true then dS1 else d00) ≤ g u) :
    rParam ε₀ ε₁ *
      ((-(1 / 2 : ℝ) + dS1) * ((1 - ε₀) * ε₀) +
       (0 + d00) * ε₀ ^ 2 +
       (1 / 2 + dS1) * ε₁) ≤
      ∫ u in firstOpenSet (-1) 1, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let c1 : List (ℤ × Set LocalNoise) :=
    [(-1, {y | y ≠ .forceZero}), (0, {.forceZero}), (1, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(-1, {.forceZero}), (0, {.forceZero}), (1, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) := [(0, {.forceOne}), (1, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, -(1 / 2 : ℝ) + dS1), (cylOfList c2, 0 + d00), (cylOfList c3, 1 / 2 + dS1)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet (-1) 1 := by
    ext u
    simp only [pieces, c1, c2, c3, List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion,
      exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons, cylOfList_nil,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true,
      firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨hum1, hu0, hu1⟩ | ⟨hum1, hu0, hu1⟩ | ⟨hu0, hu1⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert hu1 using 2; omega⟩
        have : m = 0 := by omega
        subst this; simp [hu0]
    · rintro ⟨hprev, hu1⟩
      have hu0 : u 0 ≠ .openSite := by simpa using hprev 0 (by omega)
      have hu1' : u 1 = .openSite := by convert hu1 using 2; omega
      cases hu0c : u 0 <;> cases hum1c : u (-1) <;> simp_all
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint := by
    simp only [pieces, c1, c2, c3, List.map_cons, List.map_nil, List.pairwise_cons,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
      implies_true]
    refine ⟨⟨?_, ?_⟩, ?_, trivial, .nil⟩ <;>
      · rw [Set.disjoint_left]; intro u h1 h2
        simp only [cylOfList_cons, cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_univ, and_true] at h1 h2
        simp_all
  have hlb : ∀ p ∈ pieces, ∀ u ∈ p.1, p.2 ≤ g u := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet (-1) 1 := by
      rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    have hfo' := hfo
    rw [firstOpenSet_def] at hfo'
    have hu0_ne : u 0 ≠ .openSite := by simpa using hfo'.1 0 (by omega)
    have hu1_eq : u (0 + 1 + ((0 : ℕ) : ℤ)) = .openSite := by convert hfo'.2 using 2; omega
    have ha' : nextRightBoundary2 z 0 u = 0 := by
      rw [nextRightBoundary2_of_firstOpen (k := 0) (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
        hu1_eq, ite_eq_right (by simp [hu0_ne]), Int.ofNat_zero, add_zero]
    have hbase := hstep u hfo
    dsimp only at hbase
    refine le_trans ?_ hbase
    rw [n2StepInc_def]; dsimp only
    rw [ha', modPos2_eq, modPos2_eq, nextBoundarySeq2_zero_eval 0,
      nextBoundarySeq2_zero_eval 1, hz1, hz0]
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [c1, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hum1, hu0, _⟩
      have h1 : decide (envelopeLocalFn 2 (fun k : Fin 2 ↦ padRight z 0 (-1 + (k.1 : ℤ)))
          (u (-1)) = .one) = true := by
        have hall0 : (fun k : Fin 2 ↦ padRight z 0 (-1 + (k.1 : ℤ))) = fun _ ↦ .zero := by
          funext k; fin_cases k
          · simp [hz1]
          · simp [hz0]
        cases hum1' : u (-1)
        · exact absurd hum1' hum1
        · simp
        · rw [hall0]; simp
      have h1idx : (0 : ℤ) - (1 : ℕ) = -1 := by omega
      have h0idx : (0 : ℤ) - (0 : ℕ) = 0 := by omega
      rw [h1idx, h0idx, hu0, h1]
      simp; linarith
    · simp only [c2, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hum1, hu0, _⟩
      simp [hu0, hum1]
    · simp only [c3, cylOfList_cons, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hu
      rcases hu with ⟨hu0, _⟩
      simp [hu0]
  have hsum := sum_le_setIntegral_of_partition hg pieces
    (fun p hp ↦ by
      simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact measurableSet_cylOfList _)
    hdisj hcov hlb
  have hp1 := noiseLayerMeasure_cylOfList_real h c1 (by decide)
  have hp2 := noiseLayerMeasure_cylOfList_real h c2 (by decide)
  have hp3 := noiseLayerMeasure_cylOfList_real h c3 (by decide)
  simp only [pieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [hp1, hp2, hp3] at hsum
  simp only [c1, c2, c3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton] at hsum
  linarith

/-- Unified global `(0, 0)` lower bound:
`driftN2_00_lb + (probN2_00_star0 + probN2_00_00) * d00 + probN2_00_other * dS1 ≤ ∫ g ∂P`
whenever `d00 ≤ dS1` and `n2StepInc z 0 u + c_next ≤ g u`. -/
theorem integral_z00_general_le {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz1 : z 1 = false) (hz0 : z 0 = false)
    {g : NoiseLayer → ℝ} (hg : Integrable g (noiseLayerMeasure ε₀ ε₁ h))
    (d00 dS1 C : ℝ) (hd : d00 ≤ dS1) (hC : 0 ≤ C)
    (hstep : ∀ u : NoiseLayer,
      let z' := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u)
      n2StepInc z 0 u + (if z' 1 = true ∨ z' 0 = true then dS1 else d00) ≤ g u)
    (hbound : ∀ k : ℕ, ∀ u ∈ firstOpenSet (-1) k, |g u| ≤ ((k : ℝ) + 5 / 2) ^ 2 + C) :
    driftN2_00_lb ε₀ ε₁ +
      (probN2_00_star0 ε₀ ε₁ + probN2_00_00 ε₀ ε₁) * d00 +
      probN2_00_other ε₀ ε₁ * dS1 ≤
      ∫ u, g u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  let P := noiseLayerMeasure ε₀ ε₁ h
  have hcompl : (⋃ k : ℕ, firstOpenSet (-1) k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr (-1)
  have hdecomp : ∫ u, g u ∂P = ∑' k : ℕ, ∫ u in firstOpenSet (-1) k, g u ∂P := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      integral_iUnion (measurableSet_firstOpenSet (-1)) (pairwise_disjoint_firstOpenSet (-1))
        hg.integrableOn]
  have hsum : Summable (fun k : ℕ ↦ ∫ u in firstOpenSet (-1) k, g u ∂P) :=
    summable_firstOpen_of_bound h hr (-1) hg (5 / 2) C (by norm_num) hC hbound
  rw [hdecomp, Summable.tsum_eq_zero_add hsum,
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum)]
  have hb : rightBaseN2 z = -1 := by rw [rightBaseN2_def, hz0]; rfl
  have hold : modOffset2 (toEnvelope (z 1)) (toEnvelope (z 0)) = -(1 / 2 : ℝ) := by
    simp [hz1, hz0]
  have h0 := setIntegral_firstOpen_neg_one_zero_z00 h hz1 hz0 hg.integrableOn d00 dS1 hd
    (fun u _ ↦ hstep u)
  have h1 := setIntegral_firstOpen_neg_one_one_z00 h hz1 hz0 hg.integrableOn d00 dS1
    (fun u _ ↦ hstep u)
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  have hgeom0 := tsum_geom_mul_r h hr
  have hgeom1 := tsum_nat_mul_geom_mul_r h hr
  rw [hq] at hgeom0 hgeom1
  obtain ⟨hε0, hε1, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hq0 : 0 ≤ ε₀ + ε₁ := add_nonneg hε0 hε1
  have hq1 : ε₀ + ε₁ < 1 := by rw [← hq]; linarith
  have hnorm : ‖ε₀ + ε₁‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  let tailTerm : ℕ → ℝ := fun m ↦ (ε₀ + ε₁) ^ m * rParam ε₀ ε₁ *
    ((((m : ℝ) + 1 / 2 + dS1) * (ε₁ * ε₀) + ((m : ℝ) + 1 + d00) * ε₀ ^ 2) +
     (((m : ℝ) + 3 / 2 + dS1) * (ε₀ * ε₁) + ((m : ℝ) + 3 / 2 + dS1) * ε₁ ^ 2))
  have hrew : ∀ m : ℕ, tailTerm m =
      ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * (ε₀ + ε₁) ^ 2 +
        ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) *
          (((1 / 2 + dS1) * (ε₁ * ε₀) + (1 + d00) * ε₀ ^ 2) +
           ((3 / 2 + dS1) * (ε₀ * ε₁) + (3 / 2 + dS1) * ε₁ ^ 2)) := fun m ↦ by
    dsimp [tailTerm]; ring
  have htail_sum : Summable tailTerm := by
    change Summable (fun m ↦ tailTerm m)
    simp_rw [hrew]
    exact (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right _).mul_right _).add
      (((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_right _)
  have htail_eval : ∑' m : ℕ, tailTerm m =
      (ε₀ + ε₁) ^ 3 / rParam ε₀ ε₁ +
        (((1 / 2 + dS1) * (ε₁ * ε₀) + (1 + d00) * ε₀ ^ 2) +
         ((3 / 2 + dS1) * (ε₀ * ε₁) + (3 / 2 + dS1) * ε₁ ^ 2)) := by
    simp_rw [hrew]
    have h1s : (∑' m : ℕ, ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * (ε₀ + ε₁) ^ 2) =
        ((ε₀ + ε₁) / rParam ε₀ ε₁) * (ε₀ + ε₁) ^ 2 := by
      rw [tsum_mul_right, hgeom1]
    have h0s : (∑' m : ℕ, ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) *
          (((1 / 2 + dS1) * (ε₁ * ε₀) + (1 + d00) * ε₀ ^ 2) +
           ((3 / 2 + dS1) * (ε₀ * ε₁) + (3 / 2 + dS1) * ε₁ ^ 2))) =
        1 * (((1 / 2 + dS1) * (ε₁ * ε₀) + (1 + d00) * ε₀ ^ 2) +
           ((3 / 2 + dS1) * (ε₀ * ε₁) + (3 / 2 + dS1) * ε₁ ^ 2)) := by
      rw [tsum_mul_right, hgeom0]
    rw [Summable.tsum_add
      (((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right _).mul_right _)
      (((summable_geometric_of_lt_one hq0 hq1).mul_right _).mul_right _),
      h1s, h0s]
    ring
  have htail_le : ∑' m : ℕ, tailTerm m ≤
      ∑' m : ℕ, ∫ u in firstOpenSet (-1) (m + 1 + 1), g u ∂P := by
    refine Summable.tsum_le_tsum (fun m ↦ ?_) htail_sum ((summable_nat_add_iff 2).mpr hsum)
    have hle := setIntegral_firstOpen_add_two_general h z m
      (hg.integrableOn (s := firstOpenSet (rightBaseN2 z) (m + 2))) dS1 d00 dS1 dS1
      (fun u _ ↦ by
        have hu := hstep u
        dsimp only at hu
        refine le_trans (add_le_add_right ?_ (n2StepInc z 0 u)) hu
        set b1 := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u) 1
        set b0 := nextBoundarySeq2 z 0 u (nextRightBoundary2 z 0 u) 0
        cases b1 <;> cases b0 <;> simp)
    rw [hb, hold, hq] at hle
    have hconst_eq : tailTerm m =
        (ε₀ + ε₁) ^ m * rParam ε₀ ε₁ *
          (((((-1 : ℤ) : ℝ) + (m : ℝ) + 1 - -(1 / 2) + dS1) * (ε₁ * ε₀) +
            (((-1 : ℤ) : ℝ) + (m : ℝ) + 3 / 2 - -(1 / 2) + d00) * ε₀ ^ 2) +
           ((((-1 : ℤ) : ℝ) + (m : ℝ) + 2 - -(1 / 2) + dS1) * (ε₀ * ε₁) +
            (((-1 : ℤ) : ℝ) + (m : ℝ) + 2 - -(1 / 2) + dS1) * ε₁ ^ 2)) := by
      dsimp [tailTerm]; ring
    rw [hconst_eq]
    simpa [Nat.add_assoc] using hle
  have hid :
      driftN2_00_lb ε₀ ε₁ +
        (probN2_00_star0 ε₀ ε₁ + probN2_00_00 ε₀ ε₁) * d00 +
        probN2_00_other ε₀ ε₁ * dS1 =
      rParam ε₀ ε₁ *
        ((-(3 / 2 : ℝ) + d00) * (ε₀ * rParam ε₀ ε₁) +
         (-(3 / 2 : ℝ) + dS1) * (ε₀ * ε₁) +
         (-(1 : ℝ) + d00) * ε₀ ^ 2 +
         (-(1 / 2 : ℝ) + dS1) * (1 - ε₀)) +
      rParam ε₀ ε₁ *
        ((-(1 / 2 : ℝ) + dS1) * ((1 - ε₀) * ε₀) +
         (0 + d00) * ε₀ ^ 2 +
         (1 / 2 + dS1) * ε₁) +
      ((ε₀ + ε₁) ^ 3 / rParam ε₀ ε₁ +
        (((1 / 2 + dS1) * (ε₁ * ε₀) + (1 + d00) * ε₀ ^ 2) +
         ((3 / 2 + dS1) * (ε₀ * ε₁) + (3 / 2 + dS1) * ε₁ ^ 2))) := by
    have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr.ne'
    rw [driftN2_00_lb_def, probN2_00_other_def, probN2_00_star0_def, probN2_00_00_def, rParam_eq]
    field_simp [hr']; ring
  change driftN2_00_lb ε₀ ε₁ +
      (probN2_00_star0 ε₀ ε₁ + probN2_00_00 ε₀ ε₁) * d00 +
      probN2_00_other ε₀ ε₁ * dS1 ≤
    ∫ u in firstOpenSet (-1) 0, g u ∂P +
      (∫ u in firstOpenSet (-1) 1, g u ∂P +
        ∑' m : ℕ, ∫ u in firstOpenSet (-1) (m + 1 + 1), g u ∂P)
  linarith

/-- One-step drift lower bound `driftN2_00_lb ε₀ ε₁ ≤ E[Δj̃ | f_t = (0, 0)]` (`eq:inf00`). -/
theorem driftN2_00_lb_le_integral_n2StepInc {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 1 = false ∧ z 0 = false) (a : ℤ) :
    driftN2_00_lb ε₀ ε₁ ≤ ∫ u, n2StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  rw [integral_n2StepInc_eq_zero h hr z a]
  have hb : rightBaseN2 z = -1 := by rw [rightBaseN2_def, hz.2]; rfl
  have hlow := integral_z00_general_le h hr hz.1 hz.2 (integrable_n2StepInc h hr z 0) 0 0 1
    le_rfl zero_le_one (fun u ↦ by simp)
    (fun k u hu ↦ by
      have habs := n2StepInc_abs_le_of_firstOpen_rightBase (hb ▸ hu)
      nlinarith [sq_nonneg (|n2StepInc z 0 u| - 1), sq_abs (n2StepInc z 0 u)])
  linarith

/-- Uniform one-step drift lower bound `driftN2_00_lb ε₀ ε₁ ≤ E[Δj̃]` for every `z : ℕ → Bool`. -/
theorem driftN2_00_lb_le_integral_n2StepInc_all {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) (z : ℕ → Bool) (a : ℤ) :
    driftN2_00_lb ε₀ ε₁ ≤ ∫ u, n2StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) := by
  by_cases hz : z 1 = true ∨ z 0 = true
  · rw [integral_n2StepInc_eq_driftN2_S1 h hr hz a]
    exact driftN2_S1_ge_driftN2_00_lb h hr
  · push Not at hz
    exact driftN2_00_lb_le_integral_n2StepInc h hr
      ⟨Bool.eq_false_iff.mpr hz.1, Bool.eq_false_iff.mpr hz.2⟩ a

end CaseZeroZeroOneStepN2

end Papers.arxiv_2506_18632
