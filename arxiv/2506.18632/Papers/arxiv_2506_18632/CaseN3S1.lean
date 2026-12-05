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

public import Papers.arxiv_2506_18632.CaseN3Tail

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case `n = 3`: Exact One-Step Drift on `S₁`

Formalizes the exact one-step drift identity `integral_n3StepInc_eq_driftN3_S1` (`eq:driftS1`,
Section 4.2, `Ergodicity.tex:609`) for boundary configurations in `S₁` via the `k = 0, 1, 2, 3`
cylinder partitions and `(m + 4)` tail cylinders of Casse–Marcovici–Poutrel (`arXiv:2506.18632v1`).
Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section OneStepS1N3

theorem disj_one_zero : Disjoint ({.forceOne} : Set LocalNoise) {.forceZero} := by simp

theorem disj_one_neOne : Disjoint ({.forceOne} : Set LocalNoise) {y | y ≠ .forceOne} := by simp

theorem disj_zero_neZero : Disjoint ({.forceZero} : Set LocalNoise) {y | y ≠ .forceZero} := by simp

theorem disj_open_neOpen : Disjoint ({.openSite} : Set LocalNoise) {y | y ≠ .openSite} := by simp

theorem disj_open_one : Disjoint ({.openSite} : Set LocalNoise) {.forceOne} := by simp

theorem disj_open_zero : Disjoint ({.openSite} : Set LocalNoise) {.forceZero} := by simp

theorem disj_cylOfList (a : ℤ) {s₁ s₂ : Set LocalNoise} (hdis : Disjoint s₁ s₂)
    {c₁ c₂ : List (ℤ × Set LocalNoise)} (h1 : (a, s₁) ∈ c₁) (h2 : (a, s₂) ∈ c₂) :
    Disjoint (cylOfList c₁) (cylOfList c₂) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  exact Set.disjoint_left.mp hdis
    ((mem_cylOfList_iff u c₁).mp hu1 (a, s₁) h1)
    ((mem_cylOfList_iff u c₂).mp hu2 (a, s₂) h2)

theorem pairwise_cyl_cons {A : Set NoiseLayer} {v : ℝ} {ps : List (Set NoiseLayer × ℝ)}
    (hA : ∀ p ∈ ps, Disjoint A p.1) (hps : (ps.map Prod.fst).Pairwise Disjoint) :
    (((A, v) :: ps).map Prod.fst).Pairwise Disjoint := by
  rw [List.map_cons, List.pairwise_cons]
  refine ⟨fun B hB ↦ ?_, hps⟩
  rcases List.mem_map.mp hB with ⟨p, hp, rfl⟩
  exact hA p hp

theorem pairwise_cylOfList_cons {c : List (ℤ × Set LocalNoise)} {v : ℝ}
    {ps : List (List (ℤ × Set LocalNoise) × ℝ)}
    (hc : ∀ p ∈ ps, Disjoint (cylOfList c) (cylOfList p.1))
    (hps : (ps.map fun p ↦ cylOfList p.1).Pairwise Disjoint) :
    (((c, v) :: ps).map fun p ↦ cylOfList p.1).Pairwise Disjoint := by
  rw [List.map_cons, List.pairwise_cons]
  refine ⟨fun B hB ↦ ?_, hps⟩
  rcases List.mem_map.mp hB with ⟨p, hp, rfl⟩
  exact hc p hp

theorem pairwise_cyl4 {c₁ c₂ c₃ c₄ : List (ℤ × Set LocalNoise)} {v₁ v₂ v₃ v₄ : ℝ}
    (h12 : Disjoint (cylOfList c₁) (cylOfList c₂))
    (h13 : Disjoint (cylOfList c₁) (cylOfList c₃))
    (h14 : Disjoint (cylOfList c₁) (cylOfList c₄))
    (h23 : Disjoint (cylOfList c₂) (cylOfList c₃))
    (h24 : Disjoint (cylOfList c₂) (cylOfList c₄))
    (h34 : Disjoint (cylOfList c₃) (cylOfList c₄)) :
    ([(cylOfList c₁, v₁), (cylOfList c₂, v₂), (cylOfList c₃, v₃),
      (cylOfList c₄, v₄)].map Prod.fst).Pairwise Disjoint :=
  pairwise_cyl_cons (by simp [h12, h13, h14])
    (pairwise_cyl_cons (by simp [h23, h24])
      (pairwise_cyl_cons (by simp [h34]) (by simp)))

theorem cylReal2 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) {a₁ a₂ : ℤ} (h12 : a₁ ≠ a₂)
    (s₁ s₂ : Set LocalNoise) :
    (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList [(a₁, s₁), (a₂, s₂)]) =
      (noisePMF ε₀ ε₁ h).toMeasure.real s₁ * (noisePMF ε₀ ε₁ h).toMeasure.real s₂ := by
  rw [noiseLayerMeasure_cylOfList_real h _ (nodup_of_distinct2 h12 _ _)]; simp

theorem cylReal3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) {a₁ a₂ a₃ : ℤ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (s₁ s₂ s₃ : Set LocalNoise) :
    (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList [(a₁, s₁), (a₂, s₂), (a₃, s₃)]) =
      (noisePMF ε₀ ε₁ h).toMeasure.real s₁ * (noisePMF ε₀ ε₁ h).toMeasure.real s₂ *
        (noisePMF ε₀ ε₁ h).toMeasure.real s₃ := by
  rw [noiseLayerMeasure_cylOfList_real h _ (nodup_of_distinct3 h12 h13 h23 _ _ _)]
  simp [mul_assoc]

theorem cylReal4 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) {a₁ a₂ a₃ a₄ : ℤ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄)
    (h34 : a₃ ≠ a₄) (s₁ s₂ s₃ s₄ : Set LocalNoise) :
    (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList [(a₁, s₁), (a₂, s₂), (a₃, s₃), (a₄, s₄)]) =
      (noisePMF ε₀ ε₁ h).toMeasure.real s₁ * (noisePMF ε₀ ε₁ h).toMeasure.real s₂ *
        (noisePMF ε₀ ε₁ h).toMeasure.real s₃ * (noisePMF ε₀ ε₁ h).toMeasure.real s₄ := by
  rw [noiseLayerMeasure_cylOfList_real h _ (nodup_of_distinct4 h12 h13 h14 h23 h24 h34 _ _ _ _)]
  simp [mul_assoc]

theorem cylReal5 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) {a₁ a₂ a₃ a₄ a₅ : ℤ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅) (h23 : a₂ ≠ a₃)
    (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅) (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h45 : a₄ ≠ a₅)
    (s₁ s₂ s₃ s₄ s₅ : Set LocalNoise) :
    (noiseLayerMeasure ε₀ ε₁ h).real
        (cylOfList [(a₁, s₁), (a₂, s₂), (a₃, s₃), (a₄, s₄), (a₅, s₅)]) =
      (noisePMF ε₀ ε₁ h).toMeasure.real s₁ * (noisePMF ε₀ ε₁ h).toMeasure.real s₂ *
        (noisePMF ε₀ ε₁ h).toMeasure.real s₃ * (noisePMF ε₀ ε₁ h).toMeasure.real s₄ *
        (noisePMF ε₀ ε₁ h).toMeasure.real s₅ := by
  rw [noiseLayerMeasure_cylOfList_real h _
    (nodup_of_distinct5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 _ _ _ _ _)]
  simp [mul_assoc]

private lemma measurableSet_cylPieces (pieces : List (List (ℤ × Set LocalNoise) × ℝ)) :
    ∀ q ∈ pieces.map (fun p ↦ (cylOfList p.1, p.2)), MeasurableSet q.1 := by
  intro q hq
  rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
  exact measurableSet_cylOfList p.1

private lemma iUnion_cylPieces (pieces : List (List (ℤ × Set LocalNoise) × ℝ)) {S : Set NoiseLayer}
    (hcov : (⋃ p ∈ pieces, cylOfList p.1) = S) :
    (⋃ q ∈ pieces.map (fun p ↦ (cylOfList p.1, p.2)), q.1) = S := by
  rw [← hcov]; ext u
  constructor
  · intro hu; rcases Set.mem_iUnion₂.mp hu with ⟨q, hq, huq⟩
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hp, huq⟩
  · intro hu; rcases Set.mem_iUnion₂.mp hu with ⟨p, hp, hup⟩
    exact Set.mem_iUnion₂.mpr ⟨(cylOfList p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hup⟩

theorem eq_setIntegral_of_cylPartition {μ : Measure NoiseLayer} [IsFiniteMeasure μ]
    {g : NoiseLayer → ℝ} {S : Set NoiseLayer} (hg : IntegrableOn g S μ)
    (pieces : List (List (ℤ × Set LocalNoise) × ℝ))
    (hdisj : (pieces.map fun p ↦ cylOfList p.1).Pairwise Disjoint)
    (hcov : (⋃ p ∈ pieces, cylOfList p.1) = S)
    (heq : ∀ p ∈ pieces, ∀ u ∈ cylOfList p.1, g u = p.2) :
    ∫ u in S, g u ∂μ = (pieces.map fun p ↦ p.2 * μ.real (cylOfList p.1)).sum := by
  have hsum : ((pieces.map fun p ↦ (cylOfList p.1, p.2)).map fun q ↦ q.2 * μ.real q.1).sum =
      (pieces.map fun p ↦ p.2 * μ.real (cylOfList p.1)).sum := by
    simp [List.map_map, Function.comp_def]
  rw [← hsum]
  refine eq_setIntegral_of_partition hg (pieces.map fun p ↦ (cylOfList p.1, p.2))
    (measurableSet_cylPieces pieces) (by simpa [List.map_map, Function.comp_def] using hdisj)
    (iUnion_cylPieces pieces hcov) ?_
  intro q hq u hu
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  exact heq p hp u hu

theorem sum_le_setIntegral_of_cylPartition {μ : Measure NoiseLayer} [IsFiniteMeasure μ]
    {g : NoiseLayer → ℝ} {S : Set NoiseLayer} (hg : IntegrableOn g S μ)
    (pieces : List (List (ℤ × Set LocalNoise) × ℝ))
    (hdisj : (pieces.map fun p ↦ cylOfList p.1).Pairwise Disjoint)
    (hcov : (⋃ p ∈ pieces, cylOfList p.1) = S)
    (hlb : ∀ p ∈ pieces, ∀ u ∈ cylOfList p.1, p.2 ≤ g u) :
    (pieces.map fun p ↦ p.2 * μ.real (cylOfList p.1)).sum ≤ ∫ u in S, g u ∂μ := by
  have hsum : ((pieces.map fun p ↦ (cylOfList p.1, p.2)).map fun q ↦ q.2 * μ.real q.1).sum =
      (pieces.map fun p ↦ p.2 * μ.real (cylOfList p.1)).sum := by
    simp [List.map_map, Function.comp_def]
  rw [← hsum]
  refine sum_le_setIntegral_of_partition hg (pieces.map fun p ↦ (cylOfList p.1, p.2))
    (measurableSet_cylPieces pieces) (by simpa [List.map_map, Function.comp_def] using hdisj)
    (iUnion_cylPieces pieces hcov) ?_
  intro q hq u hu
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  exact hlb p hp u hu

private lemma eq_setIntegral_firstOpen_S1_4 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (k : ℕ)
    (c₁ c₂ c₃ c₄ : List (ℤ × Set LocalNoise)) (v₁ v₂ v₃ v₄ : ℝ)
    (hdisj : ([(cylOfList c₁, v₁), (cylOfList c₂, v₂), (cylOfList c₃, v₃),
      (cylOfList c₄, v₄)].map Prod.fst).Pairwise Disjoint)
    (hcov : (⋃ p ∈ [(cylOfList c₁, v₁), (cylOfList c₂, v₂), (cylOfList c₃, v₃),
      (cylOfList c₄, v₄)], p.1) = firstOpenSet (rightBaseN3 z) k)
    (heq : ∀ p ∈ [(cylOfList c₁, v₁), (cylOfList c₂, v₂), (cylOfList c₃, v₃),
      (cylOfList c₄, v₄)], ∀ u ∈ p.1, n3StepInc z 0 u = p.2) :
    ∫ u in firstOpenSet (rightBaseN3 z) k, n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      v₁ * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList c₁) +
        v₂ * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList c₂) +
        v₃ * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList c₃) +
        v₄ * (noiseLayerMeasure ε₀ ε₁ h).real (cylOfList c₄) := by
  have hm : ∀ p ∈ [(cylOfList c₁, v₁), (cylOfList c₂, v₂), (cylOfList c₃, v₃),
      (cylOfList c₄, v₄)], MeasurableSet p.1 := fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact measurableSet_cylOfList _
  rw [eq_setIntegral_of_partition (integrable_n3StepInc h hr z 0).integrableOn _ hm hdisj hcov heq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma rightBaseN3_sub_old_S1 {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) :
    (rightBaseN3 z : ℝ) -
      (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) = 0 := by
  cases hz0 : z 0
  · cases hz1 : z 1
    · have hz2 : z 2 = true := hz.resolve_right (by simp [hz1, hz0])
      rw [rightBaseN3_def, hz0, hz1, hz2]; simp
    · rw [rightBaseN3_def, hz0, hz1]; simp
  · rw [rightBaseN3_def, hz0]; simp

private lemma n3StepInc_S1_of_firstOpen {z : ℕ → Bool}
    (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) {u : NoiseLayer} {k : ℕ}
    (hu : u ∈ firstOpenSet (rightBaseN3 z) k) :
    n3StepInc z 0 u = (k : ℝ) +
      (if u (rightBaseN3 z + (k : ℤ)) = .forceOne then 0
       else if u (rightBaseN3 z + (k : ℤ) - 1) = .forceOne then -1
       else if u (rightBaseN3 z + (k : ℤ) - 2) = .forceOne then -2 else -1) := by
  set b := rightBaseN3 z
  have ha' : nextRightBoundary3 z 0 u = b + (k : ℤ) :=
    nextRightBoundary3_zero_eq_of_firstOpen_rightBase hu
  have h0 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 0 =
      decide (u (b + (k : ℤ)) = .forceOne) := by
    rw [ha']
    have hidx : b + (k : ℤ) - ((0 : ℕ) : ℤ) = b + (k : ℤ) := by omega
    rw [nextBoundarySeq3_zero_S1_ge hz u (by omega), hidx]
  have h1 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 1 =
      decide (u (b + (k : ℤ) - 1) = .forceOne) := by
    rw [ha']
    have hidx : b + (k : ℤ) - ((1 : ℕ) : ℤ) = b + (k : ℤ) - 1 := by omega
    rw [nextBoundarySeq3_zero_S1_ge hz u (by omega), hidx]
  have h2 : nextBoundarySeq3 z 0 u (nextRightBoundary3 z 0 u) 2 =
      decide (u (b + (k : ℤ) - 2) = .forceOne) := by
    rw [ha']
    have hidx : b + (k : ℤ) - ((2 : ℕ) : ℤ) = b + (k : ℤ) - 2 := by omega
    rw [nextBoundarySeq3_zero_S1_ge hz u (by omega), hidx]
  have hbold := rightBaseN3_sub_old_S1 hz
  rw [n3StepInc_def]; dsimp only
  rw [modPos3_eq, modPos3_eq, h0, h1, h2, ha']
  by_cases u0 : u (b + (k : ℤ)) = .forceOne
  · simp [u0]; linarith
  · by_cases u1 : u (b + (k : ℤ) - 1) = .forceOne
    · simp [u0, u1]; linarith
    · by_cases u2 : u (b + (k : ℤ) - 2) = .forceOne
      · simp [u0, u1, u2]; linarith
      · simp [u0, u1, u2]; linarith

private lemma setIntegral_firstOpen_zero_S1_N3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) :
    ∫ u in firstOpenSet (rightBaseN3 z) 0, n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      rParam ε₀ ε₁ * (-(ε₁ - 1) * (ε₁ ^ 2 - ε₁ - 1)) := by
  let b := rightBaseN3 z
  let ne1 : Set LocalNoise := {y | y ≠ .forceOne}
  let c1 : List (ℤ × Set LocalNoise) := [(b, {.forceOne}), (b + 1, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) := [(b, ne1), (b - 1, {.forceOne}), (b + 1, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(b, ne1), (b - 1, ne1), (b - 2, {.forceOne}), (b + 1, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(b, ne1), (b - 1, ne1), (b - 2, ne1), (b + 1, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, 0), (cylOfList c2, -1), (cylOfList c3, -2), (cylOfList c4, -1)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet b 0 := by
    ext u
    simp only [pieces, c1, c2, c3, c4, ne1, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ,
      and_true, firstOpenSet_def, Nat.not_lt_zero, IsEmpty.forall_iff, Int.ofNat_zero, add_zero]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩) <;>
        exact ⟨fun _ ↦ trivial, by simpa using h1⟩
    · intro ⟨_, h1⟩
      have h1' : u (b + 1) = .openSite := by simpa using h1
      by_cases h0 : u b = .forceOne
      · left; exact ⟨h0, h1'⟩
      · by_cases hm1 : u (b - 1) = .forceOne
        · right; left; exact ⟨h0, hm1, h1'⟩
        · by_cases hm2 : u (b - 2) = .forceOne
          · right; right; left; exact ⟨h0, hm1, hm2, h1'⟩
          · right; right; right; exact ⟨h0, hm1, hm2, h1'⟩
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint :=
    pairwise_cyl4
      (disj_cylOfList b disj_one_neOne (by simp [c1]) (by simp [c2, ne1]))
      (disj_cylOfList b disj_one_neOne (by simp [c1]) (by simp [c3, ne1]))
      (disj_cylOfList b disj_one_neOne (by simp [c1]) (by simp [c4, ne1]))
      (disj_cylOfList (b - 1) disj_one_neOne (by simp [c2]) (by simp [c3, ne1]))
      (disj_cylOfList (b - 1) disj_one_neOne (by simp [c2]) (by simp [c4, ne1]))
      (disj_cylOfList (b - 2) disj_one_neOne (by simp [c3]) (by simp [c4, ne1]))
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n3StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b 0 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    rw [n3StepInc_S1_of_firstOpen hz hfo]
    simp only [Nat.cast_zero, add_zero, zero_add]
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, ne1, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · dsimp only [b] at hu
      rw [ite_eq_left (by simpa using hu.1)]
    · dsimp only [b] at hu
      rw [ite_eq_right (by simpa using hu.1), ite_eq_left hu.2.1]
    · dsimp only [b] at hu
      rw [ite_eq_right (by simpa using hu.1), ite_eq_right hu.2.1, ite_eq_left hu.2.2.1]
    · dsimp only [b] at hu
      rw [ite_eq_right (by simpa using hu.1), ite_eq_right hu.2.1, ite_eq_right hu.2.2.1]
  dsimp only [pieces] at hdisj hcov heq
  rw [eq_setIntegral_firstOpen_S1_4 h hr 0 c1 c2 c3 c4 0 (-1) (-2) (-1) hdisj hcov heq]
  dsimp only [c2, c3, c4]
  rw [zero_mul, zero_add, cylReal3 h (by omega) (by omega) (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ne1, pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton, rParam_eq]; ring

private lemma setIntegral_firstOpen_one_S1_N3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) :
    ∫ u in firstOpenSet (rightBaseN3 z) 1, n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      rParam ε₀ ε₁ * (ε₁ * (ε₀ * ε₁ - ε₀ + 1)) := by
  let b := rightBaseN3 z
  let ne1 : Set LocalNoise := {y | y ≠ .forceOne}
  let c1 : List (ℤ × Set LocalNoise) := [(b + 1, {.forceOne}), (b + 2, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(b + 1, {.forceZero}), (b, {.forceOne}), (b + 2, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(b + 1, {.forceZero}), (b, ne1), (b - 1, {.forceOne}), (b + 2, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(b + 1, {.forceZero}), (b, ne1), (b - 1, ne1), (b + 2, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, 1), (cylOfList c2, 0), (cylOfList c3, -1), (cylOfList c4, 0)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet b 1 := by
    ext u
    simp only [pieces, c1, c2, c3, c4, ne1, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ,
      and_true, firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, _, h2⟩ | ⟨h1, _, _, h2⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h2 using 2; omega⟩
        have : m = 0 := by omega
        subst this; simp [h1]
    · rintro ⟨hp, h2⟩
      have h1 : u (b + 1) ≠ .openSite := by simpa using hp 0 (by omega)
      have h2' : u (b + 2) = .openSite := by convert h2 using 2; omega
      by_cases h1o : u (b + 1) = .forceOne
      · left; exact ⟨h1o, h2'⟩
      · have h1z : u (b + 1) = .forceZero := by cases hc : u (b + 1) <;> simp_all
        by_cases h0o : u b = .forceOne
        · right; left; exact ⟨h1z, h0o, h2'⟩
        · by_cases hm1 : u (b - 1) = .forceOne
          · right; right; left; exact ⟨h1z, h0o, hm1, h2'⟩
          · right; right; right; exact ⟨h1z, h0o, hm1, h2'⟩
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint :=
    pairwise_cyl4
      (disj_cylOfList (b + 1) disj_one_zero (by simp [c1]) (by simp [c2]))
      (disj_cylOfList (b + 1) disj_one_zero (by simp [c1]) (by simp [c3]))
      (disj_cylOfList (b + 1) disj_one_zero (by simp [c1]) (by simp [c4]))
      (disj_cylOfList b disj_one_neOne (by simp [c2]) (by simp [c3, ne1]))
      (disj_cylOfList b disj_one_neOne (by simp [c2]) (by simp [c4, ne1]))
      (disj_cylOfList (b - 1) disj_one_neOne (by simp [c3]) (by simp [c4, ne1]))
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n3StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b 1 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    rw [n3StepInc_S1_of_firstOpen hz hfo]
    simp only [Nat.cast_one]
    have hs1 : rightBaseN3 z + (1 : ℤ) - 1 = rightBaseN3 z := by omega
    have hs2 : rightBaseN3 z + (1 : ℤ) - 2 = rightBaseN3 z - 1 := by omega
    simp only [hs1, hs2]
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, ne1, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · dsimp only [b] at hu
      rw [ite_eq_left hu.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_left hu.2.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_right hu.2.1, ite_eq_left hu.2.2.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_right hu.2.1, ite_eq_right hu.2.2.1]; norm_num
  dsimp only [pieces] at hdisj hcov heq
  rw [eq_setIntegral_firstOpen_S1_4 h hr 1 c1 c2 c3 c4 1 0 (-1) 0 hdisj hcov heq]
  dsimp only [c1, c3]
  rw [zero_mul, add_zero, zero_mul, add_zero, cylReal2 h (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ne1, pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton, rParam_eq]; ring

private lemma setIntegral_firstOpen_two_S1_N3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) :
    ∫ u in firstOpenSet (rightBaseN3 z) 2, n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      rParam ε₀ ε₁ * (-ε₀ ^ 2 * ε₁ + ε₀ ^ 2 + 3 * ε₀ * ε₁ + 2 * ε₁ ^ 2) := by
  let b := rightBaseN3 z
  let ne1 : Set LocalNoise := {y | y ≠ .forceOne}
  let noOpen : Set LocalNoise := {y | y ≠ .openSite}
  let c1 : List (ℤ × Set LocalNoise) :=
    [(b + 2, {.forceOne}), (b + 1, noOpen), (b + 3, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(b + 2, {.forceZero}), (b + 1, {.forceOne}), (b + 3, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(b + 2, {.forceZero}), (b + 1, {.forceZero}), (b, {.forceOne}), (b + 3, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(b + 2, {.forceZero}), (b + 1, {.forceZero}), (b, ne1), (b + 3, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, 2), (cylOfList c2, 1), (cylOfList c3, 0), (cylOfList c4, 1)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet b 2 := by
    ext u
    simp only [pieces, c1, c2, c3, c4, ne1, noOpen, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ,
      and_true, firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h2, h1, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h2, h1, _, h3⟩ | ⟨h2, h1, _, h3⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h3 using 2; omega⟩
        rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
        · simp [h1]
        · convert show u (b + 2) ≠ .openSite by simp_all using 2; omega
    · rintro ⟨hp, h3⟩
      have h1 : u (b + 1) ≠ .openSite := by simpa using hp 0 (by omega)
      have h2 : u (b + 2) ≠ .openSite := by
        have := hp 1 (by omega); convert this using 2; omega
      have h3' : u (b + 3) = .openSite := by convert h3 using 2; omega
      by_cases h2o : u (b + 2) = .forceOne
      · left; exact ⟨h2o, h1, h3'⟩
      · have h2z : u (b + 2) = .forceZero := by cases hc : u (b + 2) <;> simp_all
        by_cases h1o : u (b + 1) = .forceOne
        · right; left; exact ⟨h2z, h1o, h3'⟩
        · have h1z : u (b + 1) = .forceZero := by cases hc : u (b + 1) <;> simp_all
          by_cases h0o : u b = .forceOne
          · right; right; left; exact ⟨h2z, h1z, h0o, h3'⟩
          · right; right; right; exact ⟨h2z, h1z, h0o, h3'⟩
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint :=
    pairwise_cyl4
      (disj_cylOfList (b + 2) disj_one_zero (by simp [c1]) (by simp [c2]))
      (disj_cylOfList (b + 2) disj_one_zero (by simp [c1]) (by simp [c3]))
      (disj_cylOfList (b + 2) disj_one_zero (by simp [c1]) (by simp [c4]))
      (disj_cylOfList (b + 1) disj_one_zero (by simp [c2]) (by simp [c3]))
      (disj_cylOfList (b + 1) disj_one_zero (by simp [c2]) (by simp [c4]))
      (disj_cylOfList b disj_one_neOne (by simp [c3]) (by simp [c4, ne1]))
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n3StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b 2 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    rw [n3StepInc_S1_of_firstOpen hz hfo]
    simp only [Nat.cast_ofNat, add_sub_assoc]
    norm_num
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, ne1, noOpen, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · dsimp only [b] at hu
      rw [ite_eq_left hu.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_left hu.2.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_right (by simp [hu.2.1]), ite_eq_left hu.2.2.1]
      norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_right (by simp [hu.2.1]), ite_eq_right hu.2.2.1]
      norm_num
  dsimp only [pieces] at hdisj hcov heq
  rw [eq_setIntegral_firstOpen_S1_4 h hr 2 c1 c2 c3 c4 2 1 0 1 hdisj hcov heq]
  dsimp only [c1, c2, c4]
  rw [zero_mul, add_zero, cylReal3 h (by omega) (by omega) (by omega),
    cylReal3 h (by omega) (by omega) (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ne1, noOpen, pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton,
    rParam_eq]; ring

private lemma setIntegral_firstOpen_three_S1_N3 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true) :
    ∫ u in firstOpenSet (rightBaseN3 z) 3, n3StepInc z 0 u ∂(noiseLayerMeasure ε₀ ε₁ h) =
      rParam ε₀ ε₁ * (2 * ε₀ ^ 3 + 6 * ε₀ ^ 2 * ε₁ + 8 * ε₀ * ε₁ ^ 2 + 3 * ε₁ ^ 3) := by
  let b := rightBaseN3 z
  let noOpen : Set LocalNoise := {y | y ≠ .openSite}
  let c1 : List (ℤ × Set LocalNoise) :=
    [(b + 3, {.forceOne}), (b + 2, noOpen), (b + 1, noOpen), (b + 4, {.openSite})]
  let c2 : List (ℤ × Set LocalNoise) :=
    [(b + 3, {.forceZero}), (b + 2, {.forceOne}), (b + 1, noOpen), (b + 4, {.openSite})]
  let c3 : List (ℤ × Set LocalNoise) :=
    [(b + 3, {.forceZero}), (b + 2, {.forceZero}), (b + 1, {.forceOne}), (b + 4, {.openSite})]
  let c4 : List (ℤ × Set LocalNoise) :=
    [(b + 3, {.forceZero}), (b + 2, {.forceZero}), (b + 1, {.forceZero}), (b + 4, {.openSite})]
  let pieces : List (Set NoiseLayer × ℝ) :=
    [(cylOfList c1, 3), (cylOfList c2, 2), (cylOfList c3, 1), (cylOfList c4, 2)]
  have hcov : (⋃ p ∈ pieces, p.1) = firstOpenSet b 3 := by
    ext u
    simp only [pieces, c1, c2, c3, c4, noOpen, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_iUnion, exists_prop, exists_eq_or_imp, exists_eq_left, cylOfList_cons,
      cylOfList_nil, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ,
      and_true, firstOpenSet_def]
    refine ⟨?_, ?_⟩
    · rintro (⟨h3, h2, h1, h4⟩ | ⟨h3, h2, h1, h4⟩ | ⟨h3, h2, h1, h4⟩ | ⟨h3, h2, h1, h4⟩) <;>
      · refine ⟨fun m hm ↦ ?_, by convert h4 using 2; omega⟩
        rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl
        · simp [h1]
        · convert show u (b + 2) ≠ .openSite by simp_all using 2; omega
        · convert show u (b + 3) ≠ .openSite by simp_all using 2; omega
    · rintro ⟨hp, h4⟩
      have h1 : u (b + 1) ≠ .openSite := by simpa using hp 0 (by omega)
      have h2 : u (b + 2) ≠ .openSite := by
        have := hp 1 (by omega); convert this using 2; omega
      have h3 : u (b + 3) ≠ .openSite := by
        have := hp 2 (by omega); convert this using 2; omega
      have h4' : u (b + 4) = .openSite := by convert h4 using 2; omega
      by_cases h3o : u (b + 3) = .forceOne
      · left; exact ⟨h3o, h2, h1, h4'⟩
      · have h3z : u (b + 3) = .forceZero := by cases hc : u (b + 3) <;> simp_all
        by_cases h2o : u (b + 2) = .forceOne
        · right; left; exact ⟨h3z, h2o, h1, h4'⟩
        · have h2z : u (b + 2) = .forceZero := by cases hc : u (b + 2) <;> simp_all
          by_cases h1o : u (b + 1) = .forceOne
          · right; right; left; exact ⟨h3z, h2z, h1o, h4'⟩
          · have h1z : u (b + 1) = .forceZero := by cases hc : u (b + 1) <;> simp_all
            right; right; right; exact ⟨h3z, h2z, h1z, h4'⟩
  have hdisj : (pieces.map Prod.fst).Pairwise Disjoint :=
    pairwise_cyl4
      (disj_cylOfList (b + 3) disj_one_zero (by simp [c1]) (by simp [c2]))
      (disj_cylOfList (b + 3) disj_one_zero (by simp [c1]) (by simp [c3]))
      (disj_cylOfList (b + 3) disj_one_zero (by simp [c1]) (by simp [c4]))
      (disj_cylOfList (b + 2) disj_one_zero (by simp [c2]) (by simp [c3]))
      (disj_cylOfList (b + 2) disj_one_zero (by simp [c2]) (by simp [c4]))
      (disj_cylOfList (b + 1) disj_one_zero (by simp [c3]) (by simp [c4]))
  have heq : ∀ p ∈ pieces, ∀ u ∈ p.1, n3StepInc z 0 u = p.2 := by
    intro p hp u hu
    have hfo : u ∈ firstOpenSet b 3 := by rw [← hcov]; exact Set.mem_iUnion₂.mpr ⟨p, hp, hu⟩
    rw [n3StepInc_S1_of_firstOpen hz hfo]
    simp only [Nat.cast_ofNat, add_sub_assoc]
    norm_num
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, noOpen, cylOfList_cons, cylOfList_nil, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true] at hu
    · dsimp only [b] at hu
      rw [ite_eq_left hu.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_left hu.2.1]; norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_right (by simp [hu.2.1]), ite_eq_left hu.2.2.1]
      norm_num
    · dsimp only [b] at hu
      rw [ite_eq_right (by simp [hu.1]), ite_eq_right (by simp [hu.2.1]),
        ite_eq_right (by simp [hu.2.2.1])]; norm_num
  dsimp only [pieces] at hdisj hcov heq
  rw [eq_setIntegral_firstOpen_S1_4 h hr 3 c1 c2 c3 c4 3 2 1 2 hdisj hcov heq]
  dsimp only [c1, c2, c3, c4]
  rw [cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    cylReal4 h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [noOpen, pmf_toMeasure_real_compl_singleton, pmf_toMeasure_real_singleton,
    rParam_eq]; ring

/-- Exact 1-step drift `E[Δj̃ | f_t ∈ S₁] = driftN3_S1 ε₀ ε₁` (`eq:driftS1`, `Ergodicity.tex:609`).
-/
theorem integral_n3StepInc_eq_driftN3_S1 {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (hr : 0 < rParam ε₀ ε₁) {z : ℕ → Bool} (hz : z 2 = true ∨ z 1 = true ∨ z 0 = true)
    (a : ℤ) :
    ∫ u, n3StepInc z a u ∂(noiseLayerMeasure ε₀ ε₁ h) = driftN3_S1 ε₀ ε₁ := by
  rw [integral_n3StepInc_eq_zero h hr z a]
  let P := noiseLayerMeasure ε₀ ε₁ h
  let b := rightBaseN3 z
  have hint := integrable_n3StepInc h hr z 0
  have hcompl : (⋃ k : ℕ, firstOpenSet b k) =ᵐ[P] Set.univ := by
    rw [iUnion_firstOpenSet_eq_compl_noOpenSet, Filter.eventuallyEqSet_univ,
      MeasureTheory.mem_ae_iff, compl_compl]
    exact noiseLayerMeasure_noOpenSet_eq_zero h hr b
  have hdecomp : ∫ u, n3StepInc z 0 u ∂P =
      ∑' k : ℕ, ∫ u in firstOpenSet b k, n3StepInc z 0 u ∂P := by
    rw [← setIntegral_univ, setIntegral_congr_set hcompl.symm,
      integral_iUnion (measurableSet_firstOpenSet b) (pairwise_disjoint_firstOpenSet b)
        hint.integrableOn]
  have hsum : Summable (fun k : ℕ ↦ ∫ u in firstOpenSet b k, n3StepInc z 0 u ∂P) :=
    summable_firstOpen_of_bound h hr b hint 4 1 (by norm_num) zero_le_one
      fun k u hu ↦ by
        have habs := n3StepInc_abs_le_of_firstOpen_rightBase hu
        nlinarith [sq_nonneg (|n3StepInc z 0 u| - 1), sq_abs (n3StepInc z 0 u)]
  rw [hdecomp, Summable.tsum_eq_zero_add hsum,
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mpr hsum),
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 2).mpr hsum),
    Summable.tsum_eq_zero_add ((summable_nat_add_iff 3).mpr hsum)]
  have hbold := rightBaseN3_sub_old_S1 hz
  have h0 := setIntegral_firstOpen_zero_S1_N3 h hr hz
  have h1 := setIntegral_firstOpen_one_S1_N3 h hr hz
  have h2 := setIntegral_firstOpen_two_S1_N3 h hr hz
  have h3 := setIntegral_firstOpen_three_S1_N3 h hr hz
  have hq : 1 - rParam ε₀ ε₁ = ε₀ + ε₁ := by rw [rParam_eq]; ring
  have hgeom0 := tsum_geom_mul_r h hr
  have hgeom1 := tsum_nat_mul_geom_mul_r h hr
  rw [hq] at hgeom0 hgeom1
  obtain ⟨hε0, hε1, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
  have hq0 : 0 ≤ ε₀ + ε₁ := add_nonneg hε0 hε1
  have hq1 : ε₀ + ε₁ < 1 := by rw [← hq]; linarith
  have hnorm : ‖ε₀ + ε₁‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  let coeff1 : ℝ := (ε₀ + ε₁) ^ 3 * ε₁ + (ε₀ + ε₁) ^ 2 * ε₁ * ε₀ +
    (ε₀ + ε₁) * ε₁ * ε₀ ^ 2 + ε₁ * ε₀ ^ 3 + ε₀ ^ 4
  let coeff0 : ℝ := 4 * ((ε₀ + ε₁) ^ 3 * ε₁) + 3 * ((ε₀ + ε₁) ^ 2 * ε₁ * ε₀) +
    2 * ((ε₀ + ε₁) * ε₁ * ε₀ ^ 2) + 3 * (ε₁ * ε₀ ^ 3) + 3 * ε₀ ^ 4
  have hcoeff1_eq : coeff1 = (ε₀ + ε₁) ^ 3 * (ε₀ + ε₁) := by dsimp [coeff1]; ring
  have hm_exact : ∀ m : ℕ,
      ∫ u in firstOpenSet b (m + 4), n3StepInc z 0 u ∂P =
        ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * coeff1 +
          ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * coeff0 := fun m ↦ by
    have hev := integral_firstOpen_add_four_n3StepInc h z m hint.integrableOn
    dsimp only at hev
    rw [hev, show (rightBaseN3 z : ℝ) =
      (modOffset3 (toEnvelope (z 2)) (toEnvelope (z 1)) (toEnvelope (z 0)) : ℝ) by
        linarith [hbold], hq]
    dsimp [coeff1, coeff0]; ring
  have htail_eval :
      ∑' m : ℕ, (((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * coeff1 +
        ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * coeff0) =
      ((ε₀ + ε₁) / rParam ε₀ ε₁) * coeff1 + coeff0 := by
    have h1s : (∑' m : ℕ, ((m : ℝ) * (ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * coeff1) =
        ((ε₀ + ε₁) / rParam ε₀ ε₁) * coeff1 := by rw [tsum_mul_right, hgeom1]
    have h0s : (∑' m : ℕ, ((ε₀ + ε₁) ^ m * rParam ε₀ ε₁) * coeff0) = 1 * coeff0 := by
      rw [tsum_mul_right, hgeom0]
    rw [Summable.tsum_add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right _ |>.mul_right _)
      ((summable_geometric_of_lt_one hq0 hq1).mul_right _ |>.mul_right _), h1s, h0s, one_mul]
  have htail : ∑' m : ℕ, ∫ u in firstOpenSet b (m + 1 + 1 + 1 + 1), n3StepInc z 0 u ∂P =
      ((ε₀ + ε₁) / rParam ε₀ ε₁) * coeff1 + coeff0 := by
    rw [← htail_eval]
    exact tsum_congr fun m ↦ by
      have := hm_exact m
      simpa [Nat.add_assoc] using this
  have hr' : 1 - ε₀ - ε₁ ≠ 0 := by simpa [rParam_eq] using hr.ne'
  change ∫ u in firstOpenSet b 0, n3StepInc z 0 u ∂P +
    (∫ u in firstOpenSet b 1, n3StepInc z 0 u ∂P +
      (∫ u in firstOpenSet b 2, n3StepInc z 0 u ∂P +
        (∫ u in firstOpenSet b 3, n3StepInc z 0 u ∂P +
          ∑' m : ℕ, ∫ u in firstOpenSet b (m + 1 + 1 + 1 + 1), n3StepInc z 0 u ∂P))) =
    driftN3_S1 ε₀ ε₁
  rw [h0, h1, h2, h3, htail, hcoeff1_eq, driftN3_S1_def, rParam_eq]
  dsimp [coeff0]
  field_simp [hr']; ring

end OneStepS1N3

end Papers.arxiv_2506_18632
