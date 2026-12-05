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

public import Papers.arxiv_2506_18632.IslandGeometry

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-!
# Island Coupling Convergence `P(X_0^{?^ℤ}(t) = ?) → 0` for `n = 2` and `n = 3`

Proves measurability of `goodFiniteSet` and `goodAllSet`, strict positivity `0 < P(goodAllSet)`
from `BoundaryWalks`, mutual independence across disjoint finite-horizon time blocks, and the limit
`P(graphicalEnv n (?^ℤ) ω t 0 = ?) → 0` for `(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}` with
`0 < rParam ε₀ ε₁`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section Convergence

private def iterWalkTrunc {α : Type*} (K : ℕ) (step : α × NoiseLayer → α) (x₀ : α)
    (f : Fin K → NoiseLayer) : ℕ → α
  | 0 => x₀
  | s + 1 => if hs : s < K then step (iterWalkTrunc K step x₀ f s, f ⟨s, hs⟩) else x₀

private lemma measurable_iterWalkTrunc {α : Type*} [MeasurableSpace α] (K : ℕ)
    (step : α × NoiseLayer → α) (hstep : Measurable step) (x₀ : α) :
    ∀ s : ℕ, Measurable (fun f : Fin K → NoiseLayer ↦ iterWalkTrunc K step x₀ f s)
  | 0 => measurable_const
  | s + 1 => by
    by_cases hs : s < K
    · have heq : (fun f : Fin K → NoiseLayer ↦ iterWalkTrunc K step x₀ f (s + 1)) =
          fun f ↦ step (iterWalkTrunc K step x₀ f s, f ⟨s, hs⟩) := by
        funext f; simp [iterWalkTrunc, hs]
      rw [heq]
      exact hstep.comp ((measurable_iterWalkTrunc K step hstep x₀ s).prodMk (measurable_pi_apply _))
    · have heq : (fun f : Fin K → NoiseLayer ↦ iterWalkTrunc K step x₀ f (s + 1)) =
          fun _ ↦ x₀ := by
        funext f; simp [iterWalkTrunc, hs]
      rw [heq]; exact measurable_const

private lemma iterWalkTrunc_eq_rightWalk2 (b₀ : Bool) (M K : ℕ) (ω' : NoiseGrid) :
    ∀ s ≤ K, iterWalkTrunc K walkStep2 (M, fun _ ↦ b₀) (fun u ↦ ω' u.1) s =
      rightWalk2 b₀ M s ω'
  | 0, _ => (rightWalk2_zero b₀ M ω').symm
  | s + 1, hs => by
    have hs_lt : s < K := Nat.lt_of_succ_le hs
    simp only [iterWalkTrunc, hs_lt, ↓reduceDIte, rightWalk2_succ]
    rw [iterWalkTrunc_eq_rightWalk2 b₀ M K ω' s hs_lt.le]

private lemma iterWalkTrunc_eq_rightWalk3 (b₀ : Bool) (M K : ℕ) (ω' : NoiseGrid) :
    ∀ s ≤ K, iterWalkTrunc K walkStep3 (M, fun _ ↦ b₀) (fun u ↦ ω' u.1) s =
      rightWalk3 b₀ M s ω'
  | 0, _ => (rightWalk3_zero b₀ M ω').symm
  | s + 1, hs => by
    have hs_lt : s < K := Nat.lt_of_succ_le hs
    simp only [iterWalkTrunc, hs_lt, ↓reduceDIte, rightWalk3_succ]
    rw [iterWalkTrunc_eq_rightWalk3 b₀ M K ω' s hs_lt.le]

private noncomputable def walkStateTrunc (n : ℕ) (b₀ : Bool) (M K s : ℕ)
    (f : Fin K → NoiseLayer) : ℤ × (ℕ → Bool) :=
  if n = 2 then iterWalkTrunc K walkStep2 (M, fun _ ↦ b₀) f s
  else iterWalkTrunc K walkStep3 (M, fun _ ↦ b₀) f s

private lemma measurable_walkStateTrunc (n : ℕ) (b₀ : Bool) (M K s : ℕ) :
    Measurable (fun f : Fin K → NoiseLayer ↦ walkStateTrunc n b₀ M K s f) := by
  by_cases hn : n = 2
  · simp only [walkStateTrunc, hn, ↓reduceIte]
    exact measurable_iterWalkTrunc K walkStep2 measurable_walkStep2 _ s
  · simp only [walkStateTrunc, hn, ↓reduceIte]
    exact measurable_iterWalkTrunc K walkStep3 measurable_walkStep3 _ s

private noncomputable def walkPosTrunc (n : ℕ) (b₀ : Bool) (M K s : ℕ)
    (f : Fin K → NoiseLayer) : ℝ :=
  if n = 2 then
    modPos2 (walkStateTrunc n b₀ M K s f).2 (walkStateTrunc n b₀ M K s f).1 +
      (1 / 2 : ℝ) * (s : ℝ)
  else
    modPos3 (walkStateTrunc n b₀ M K s f).2 (walkStateTrunc n b₀ M K s f).1 + (s : ℝ)

private lemma measurable_walkPosTrunc (n : ℕ) (b₀ : Bool) (M K s : ℕ) :
    Measurable (fun f : Fin K → NoiseLayer ↦ walkPosTrunc n b₀ M K s f) := by
  by_cases hn : n = 2
  · have heq : (fun f : Fin K → NoiseLayer ↦ walkPosTrunc n b₀ M K s f) =
        (fun p : ℤ × (ℕ → Bool) ↦ modPos2 p.2 p.1 + (1 / 2 : ℝ) * (s : ℝ)) ∘
          walkStateTrunc n b₀ M K s := by
      funext f; simp [walkPosTrunc, hn]
    rw [heq]
    exact (measurable_modPos2_pair.add_const _).comp (measurable_walkStateTrunc n b₀ M K s)
  · have heq : (fun f : Fin K → NoiseLayer ↦ walkPosTrunc n b₀ M K s f) =
        (fun p : ℤ × (ℕ → Bool) ↦ modPos3 p.2 p.1 + (s : ℝ)) ∘
          walkStateTrunc n b₀ M K s := by
      funext f; simp [walkPosTrunc, hn]
    rw [heq]
    exact (measurable_modPos3_pair.add_const _).comp (measurable_walkStateTrunc n b₀ M K s)

private lemma walkPosTrunc_eq_walkPos (n : ℕ) (b₀ : Bool) (M K : ℕ) (ω' : NoiseGrid)
    {s : ℕ} (hs : s ≤ K) :
    walkPosTrunc n b₀ M K s (fun u ↦ ω' u.1) = walkPos n b₀ M s ω' := by
  by_cases hn : n = 2
  · subst hn
    simp only [walkPosTrunc, walkStateTrunc, ↓reduceIte, walkPos_two, rightWalk2Pos_def]
    rw [iterWalkTrunc_eq_rightWalk2 b₀ M K ω' s hs]
  · simp only [walkPosTrunc, walkStateTrunc, hn, ↓reduceIte, walkPos_ne_two hn, rightWalk3Pos_def]
    rw [iterWalkTrunc_eq_rightWalk3 b₀ M K ω' s hs]

private noncomputable def goodFiniteCyl (n : ℕ) (b₀ : Bool) (M K : ℕ) :
    Set (Fin (K + 1) → NoiseLayer) :=
  {f | (∀ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f 0 i = initNoise b₀) ∧
    (∀ s : Fin (K + 1),
      1 ≤ walkPosTrunc n b₀ M K s.1 (fun u : Fin K ↦ f ⟨u.1 + 1, by omega⟩)) ∧
    (∀ s : Fin (K + 1),
      1 ≤ walkPosTrunc n b₀ M K s.1
        (fun u : Fin K ↦ mirrorConfig n (u.1 + 1) (f ⟨u.1 + 1, by omega⟩)))}

private lemma measurableSet_goodFiniteCyl (n : ℕ) (b₀ : Bool) (M K : ℕ) :
    MeasurableSet (goodFiniteCyl n b₀ M K) := by
  have h1 : MeasurableSet {f : Fin (K + 1) → NoiseLayer |
      ∀ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f 0 i = initNoise b₀} := by
    have heq : {f : Fin (K + 1) → NoiseLayer |
        ∀ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f 0 i = initNoise b₀} =
        ⋂ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          {f : Fin (K + 1) → NoiseLayer | f 0 i = initNoise b₀} := by
      ext f; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      (measurableSet_singleton _).preimage ((measurable_pi_apply i).comp (measurable_pi_apply 0))
  have hshiftMeas : Measurable (fun f : Fin (K + 1) → NoiseLayer ↦
      fun u : Fin K ↦ f ⟨u.1 + 1, by omega⟩) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨u.1 + 1, by omega⟩ : Fin (K + 1))
  have hmirMeas : Measurable (fun f : Fin (K + 1) → NoiseLayer ↦
      fun u : Fin K ↦ mirrorConfig n (u.1 + 1) (f ⟨u.1 + 1, by omega⟩)) :=
    measurable_pi_iff.mpr fun u ↦
      (measurable_mirrorConfig n (u.1 + 1)).comp
        (measurable_pi_apply (⟨u.1 + 1, by omega⟩ : Fin (K + 1)))
  have h2 : MeasurableSet {f : Fin (K + 1) → NoiseLayer | ∀ s : Fin (K + 1),
      1 ≤ walkPosTrunc n b₀ M K s.1 (fun u : Fin K ↦ f ⟨u.1 + 1, by omega⟩)} := by
    have heq : {f : Fin (K + 1) → NoiseLayer | ∀ s : Fin (K + 1),
        1 ≤ walkPosTrunc n b₀ M K s.1 (fun u : Fin K ↦ f ⟨u.1 + 1, by omega⟩)} =
        ⋂ s : Fin (K + 1), {f | 1 ≤ walkPosTrunc n b₀ M K s.1
          (fun u : Fin K ↦ f ⟨u.1 + 1, by omega⟩)} := by
      ext f; simp
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      measurableSet_Ici.preimage ((measurable_walkPosTrunc n b₀ M K s.1).comp hshiftMeas)
  have h3 : MeasurableSet {f : Fin (K + 1) → NoiseLayer | ∀ s : Fin (K + 1),
      1 ≤ walkPosTrunc n b₀ M K s.1
        (fun u : Fin K ↦ mirrorConfig n (u.1 + 1) (f ⟨u.1 + 1, by omega⟩))} := by
    have heq : {f : Fin (K + 1) → NoiseLayer | ∀ s : Fin (K + 1),
        1 ≤ walkPosTrunc n b₀ M K s.1
          (fun u : Fin K ↦ mirrorConfig n (u.1 + 1) (f ⟨u.1 + 1, by omega⟩))} =
        ⋂ s : Fin (K + 1), {f | 1 ≤ walkPosTrunc n b₀ M K s.1
          (fun u : Fin K ↦ mirrorConfig n (u.1 + 1) (f ⟨u.1 + 1, by omega⟩))} := by
      ext f; simp
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      measurableSet_Ici.preimage ((measurable_walkPosTrunc n b₀ M K s.1).comp hmirMeas)
  exact h1.inter (h2.inter h3)

private lemma mem_goodFiniteSet_iff_cyl (n : ℕ) (b₀ : Bool) (M K : ℕ) (ω : NoiseGrid) :
    ω ∈ goodFiniteSet n b₀ M K ↔ (fun u : Fin (K + 1) ↦ ω u.1) ∈ goodFiniteCyl n b₀ M K := by
  rw [mem_goodFiniteSet_iff, initBox_iff]
  simp only [goodFiniteCyl, Set.mem_ofPred_eq, Finset.mem_Icc, and_imp]
  have hsh : (fun u : Fin K ↦ ω (u.1 + 1)) = fun u : Fin K ↦ shiftTime 1 ω u.1 :=
    funext fun u ↦ (shiftTime_apply 1 ω u.1).symm
  have hmir : (fun u : Fin K ↦ mirrorConfig n (u.1 + 1) (ω (u.1 + 1))) =
      fun u : Fin K ↦ mirrorNoise n (shiftTime 1 ω) u.1 :=
    funext fun u ↦ by
      rw [congrFun (mirrorNoise_def n (shiftTime 1 ω)) u.1, shiftTime_apply]
  refine and_congr (forall₂_congr fun _ _ ↦ Iff.rfl) (and_congr ?_ ?_)
  · constructor
    · intro h ⟨s, hs⟩
      dsimp only
      rw [hsh, walkPosTrunc_eq_walkPos n b₀ M K (shiftTime 1 ω) (Nat.lt_succ_iff.mp hs)]
      exact h s (Nat.lt_succ_iff.mp hs)
    · intro h s hs
      have h' := h ⟨s, Nat.lt_succ_of_le hs⟩
      dsimp only at h'
      rwa [hsh, walkPosTrunc_eq_walkPos n b₀ M K (shiftTime 1 ω) hs] at h'
  · constructor
    · intro h ⟨s, hs⟩
      dsimp only
      rw [hmir, walkPosTrunc_eq_walkPos n b₀ M K _ (Nat.lt_succ_iff.mp hs)]
      exact h s (Nat.lt_succ_iff.mp hs)
    · intro h s hs
      have h' := h ⟨s, Nat.lt_succ_of_le hs⟩
      dsimp only at h'
      rwa [hmir, walkPosTrunc_eq_walkPos n b₀ M K _ hs] at h'

/-- Measurability of `goodFiniteSet n b₀ M K`. -/
theorem measurableSet_goodFiniteSet (n : ℕ) (b₀ : Bool) (M K : ℕ) :
    MeasurableSet (goodFiniteSet n b₀ M K) := by
  have heq : goodFiniteSet n b₀ M K =
      (fun ω : NoiseGrid ↦ fun u : Fin (K + 1) ↦ ω u.1) ⁻¹' goodFiniteCyl n b₀ M K := by
    ext ω; exact mem_goodFiniteSet_iff_cyl n b₀ M K ω
  rw [heq]
  exact (measurableSet_goodFiniteCyl n b₀ M K).preimage
    (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)

/-- Measurability of `goodAllSet n b₀ M`. -/
theorem measurableSet_goodAllSet (n : ℕ) (b₀ : Bool) (M : ℕ) :
    MeasurableSet (goodAllSet n b₀ M) := by
  rw [← iInter_goodFiniteSet_eq_goodAllSet]
  exact MeasurableSet.iInter (measurableSet_goodFiniteSet n b₀ M)

private lemma measurable_shiftTime_one_tail :
    @Measurable NoiseGrid NoiseGrid
      (⨆ s ∈ {s : ℕ | 1 ≤ s},
        (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s))
      MeasurableSpace.pi (shiftTime 1) := by
  let _ : MeasurableSpace NoiseGrid :=
    ⨆ s ∈ {s : ℕ | 1 ≤ s},
      (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s)
  refine measurable_pi_iff.mpr fun s ↦ ?_
  have hsub : (fun ω : NoiseGrid ↦ shiftTime 1 ω s) = fun ω ↦ ω (s + 1) :=
    funext fun ω ↦ shiftTime_apply 1 ω s
  rw [hsub, measurable_iff_comap_le]
  have h1 : 1 ≤ s + 1 := by omega
  exact le_iSup_of_le (s + 1) (le_iSup (fun _ : s + 1 ∈ {u : ℕ | 1 ≤ u} ↦
    (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω (s + 1))) h1)

private lemma measurable_blockSlice (S : Finset ℕ) (t₀ K : ℕ)
    (hS : ∀ u : Fin (K + 1), u.1 + t₀ ∈ S) (c : ℤ) :
    @Measurable NoiseGrid (Fin (K + 1) → NoiseLayer)
      (⨆ s ∈ (S : Set ℕ),
        (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s))
      MeasurableSpace.pi (fun ω u i ↦ ω (u.1 + t₀) (i + c)) := by
  let _ : MeasurableSpace NoiseGrid :=
    ⨆ s ∈ (S : Set ℕ),
      (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s)
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun i ↦ ?_
  have hsub : (fun ω : NoiseGrid ↦ ω (u.1 + t₀) (i + c)) =
      (fun v : NoiseLayer ↦ v (i + c)) ∘ (fun ω : NoiseGrid ↦ ω (u.1 + t₀)) := rfl
  rw [hsub]
  refine (measurable_pi_apply (i + c)).comp ?_
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le (u.1 + t₀) (le_iSup (fun _ : u.1 + t₀ ∈ (S : Set ℕ) ↦
    (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω (u.1 + t₀)))
    (Finset.mem_coe.mpr (hS u)))

private lemma exists_goodAll_pos {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    ∃ (b₀ : Bool) (M : ℕ), 1 ≤ M ∧
      0 < (noiseGridMeasure ε₀ ε₁ h).real (goodAllSet n b₀ M) := by
  let b₀ : Bool := decide (¬ 0 < ε₀)
  obtain ⟨M, hM1, hsurvR⟩ : ∃ M : ℕ, 1 ≤ M ∧
      (1 / 2 : ℝ) < (noiseGridMeasure ε₀ ε₁ h).real
        {ω' | ∀ s : ℕ, 1 ≤ walkPos n b₀ M s ω'} := by
    rcases hn with rfl | rfl
    · obtain ⟨M, hM1, hsurv⟩ := exists_threshold_rightWalk2_survival h h0b h1b hne hr b₀
      exact ⟨M, hM1, by simpa only [walkPos_two] using hsurv⟩
    · obtain ⟨M, hM1, hsurv⟩ := exists_threshold_rightWalk3_survival h h0b h1b hne hr b₀
      exact ⟨M, hM1, by simpa only [walkPos_ne_two (by omega : 3 ≠ 2)] using hsurv⟩
  refine ⟨b₀, M, hM1, ?_⟩
  let P := noiseGridMeasure ε₀ ε₁ h
  let S_R : Set NoiseGrid := {ω' | ∀ s : ℕ, 1 ≤ walkPos n b₀ M s ω'}
  have hS_R_meas : MeasurableSet S_R := by
    have heq : S_R = ⋂ K : ℕ, {ω' : NoiseGrid | ∀ s ≤ K, 1 ≤ walkPos n b₀ M s ω'} := by
      ext ω'; simp only [S_R, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h K s _ ↦ h s, fun h s ↦ h s s le_rfl⟩
    rw [heq]; refine MeasurableSet.iInter fun K ↦ ?_
    let projK : NoiseGrid → (Fin K → NoiseLayer) := fun ω' u ↦ ω' u.1
    have hprojK_meas : Measurable projK :=
      measurable_pi_iff.mpr fun u : Fin K ↦ measurable_pi_apply (u.1 : ℕ)
    have heqK : {ω' : NoiseGrid | ∀ s ≤ K, 1 ≤ walkPos n b₀ M s ω'} =
        projK ⁻¹' ⋂ s : Fin (K + 1),
          (fun f : Fin K → NoiseLayer ↦ walkPosTrunc n b₀ M K s.1 f) ⁻¹' Set.Ici (1 : ℝ) := by
      ext ω'; simp only [projK, Set.mem_preimage, Set.mem_iInter, Set.mem_Ici, Set.mem_ofPred_eq]
      constructor
      · intro h ⟨s, hs⟩
        rw [walkPosTrunc_eq_walkPos n b₀ M K ω' (Nat.lt_succ_iff.mp hs)]
        exact h s (Nat.lt_succ_iff.mp hs)
      · intro h s hs
        have h' := h ⟨s, Nat.lt_succ_of_le hs⟩
        rwa [walkPosTrunc_eq_walkPos n b₀ M K ω' hs] at h'
    rw [heqK]
    exact (MeasurableSet.iInter fun s : Fin (K + 1) ↦
      measurableSet_Ici.preimage (measurable_walkPosTrunc n b₀ M K s.1)).preimage hprojK_meas
  let S_L : Set NoiseGrid := mirrorNoise n ⁻¹' S_R
  have hS_L_meas : MeasurableSet S_L := hS_R_meas.preimage (measurable_mirrorNoise n)
  have hsurvL : (1 / 2 : ℝ) < P.real S_L := by
    rw [Measure.real_def, ← Measure.map_apply (measurable_mirrorNoise n) hS_R_meas,
      noiseGridMeasure_mirrorNoise, ← Measure.real_def]
    exact hsurvR
  have hinter_pos : 0 < P.real (S_R ∩ S_L) := by
    have hunion_le : P.real (S_R ∪ S_L) ≤ 1 := measureReal_le_one
    have hadd := measureReal_union_add_inter (μ := P) (s := S_R) hS_L_meas
    linarith
  let E_tail : Set NoiseGrid := shiftTime 1 ⁻¹' (S_R ∩ S_L)
  have htail_pos : 0 < P.real E_tail := by
    rw [Measure.real_def, ← Measure.map_apply (measurable_shiftTime 1) (hS_R_meas.inter hS_L_meas),
      noiseGridMeasure_shiftTime, ← Measure.real_def]
    exact hinter_pos
  let boxSlice : Set NoiseLayer :=
    ((Finset.Icc (-(M : ℤ)) (M : ℤ) : Finset ℤ) : Set ℤ).pi fun _ ↦ {initNoise b₀}
  have hbox_meas : MeasurableSet boxSlice :=
    .pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _
  let E_init : Set NoiseGrid := (fun ω : NoiseGrid ↦ ω 0) ⁻¹' boxSlice
  have hp_init_pos : 0 < (noisePMF ε₀ ε₁ h).toMeasure {initNoise b₀} := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    obtain ⟨h0a, h1a, _⟩ := (validNoiseParams_iff ε₀ ε₁).mp h
    by_cases hε0 : 0 < ε₀
    · have hb : b₀ = false := by simp [b₀, hε0]
      simp [hb, hε0]
    · have hε0_eq : ε₀ = 0 := le_antisymm (not_lt.mp hε0) h0a
      have hε1 : 0 < ε₁ := lt_of_le_of_ne h1a (by
        rcases hne with hne0 | hne1
        · exact absurd hε0_eq hne0
        · exact hne1.symm)
      have hb : b₀ = true := by simp [b₀, hε0]
      simp [hb, hε1]
  have hinit_pos : 0 < P E_init := by
    rw [show E_init = (fun ω : NoiseGrid ↦ ω 0) ⁻¹' boxSlice from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hbox_meas,
      noiseGridMeasure_map_eval, noiseLayerMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hp_init_pos.ne')
  have hinit_real_pos : 0 < P.real E_init :=
    ENNReal.toReal_pos hinit_pos.ne' (measure_ne_top P _)
  let m₀ : MeasurableSpace NoiseGrid :=
    (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω 0)
  let mTail : MeasurableSpace NoiseGrid :=
    ⨆ s ∈ {s : ℕ | 1 ≤ s},
      (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s)
  have hind : Indep m₀ mTail P := by
    let m : ℕ → MeasurableSpace NoiseGrid := fun s ↦
      (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s)
    have hm_le : ∀ s, m s ≤ MeasurableSpace.pi := fun s ↦ (measurable_pi_apply s).comap_le
    have hi : iIndep m P := by
      have hiFun : iIndepFun (fun s (ω : NoiseGrid) ↦ ω s) P := by
        dsimp [P]; rw [noiseGridMeasure_def]
        exact iIndepFun_infinitePi (X := fun _ (u : NoiseLayer) ↦ u) (fun _ ↦ measurable_id)
      exact hiFun.iIndep
    have hdisj : Disjoint ({0} : Set ℕ) {s : ℕ | 1 ≤ s} := by
      rw [Set.disjoint_left]; intro s hs1 hs2
      simp only [Set.mem_singleton_iff] at hs1
      simp only [Set.mem_ofPred_eq] at hs2
      omega
    have hle : m 0 ≤ ⨆ s ∈ ({0} : Set ℕ), m s :=
      le_iSup_of_le 0 (le_iSup (fun _ : 0 ∈ ({0} : Set ℕ) ↦ m 0) rfl)
    exact indep_of_indep_of_le_left (indep_iSup_of_disjoint hm_le hi hdisj) hle
  have hE_init_m : MeasurableSet[m₀] E_init := ⟨boxSlice, hbox_meas, rfl⟩
  have hE_tail_m : MeasurableSet[mTail] E_tail :=
    measurable_shiftTime_one_tail (hS_R_meas.inter hS_L_meas)
  have heq_good : goodAllSet n b₀ M = E_init ∩ E_tail := by
    ext ω
    rw [mem_goodAllSet_iff, initBox_iff]
    simp only [E_init, E_tail, boxSlice, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
      Finset.mem_coe, Finset.mem_Icc, Set.mem_singleton_iff, Set.mem_ofPred_eq, S_R, S_L]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i hi ↦ h1 i hi.1 hi.2, h2, h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨fun i hiL hiR ↦ h1 i ⟨hiL, hiR⟩, h2, h3⟩⟩
  have hprod : P (goodAllSet n b₀ M) = P E_init * P E_tail := by
    rw [heq_good]
    exact (hind.indepSet_of_measurableSet hE_init_m hE_tail_m).measure_inter_eq_mul
  have hreal_prod : P.real (goodAllSet n b₀ M) = P.real E_init * P.real E_tail := by
    simp only [Measure.real_def, hprod, ENNReal.toReal_mul]
  rw [hreal_prod]
  exact mul_pos hinit_real_pos htail_pos

private lemma indep_finiteBlocks_compl {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁)
    (n M K J t : ℕ) (b₀ : Bool) (c : ℕ → ℤ) (ht : J * (K + 1) ≤ t) :
    let L := K + 1
    let B : ℕ → Set NoiseGrid := fun m ↦
      (fun ω ↦ shiftNoise (c m) (shiftTime (t - (m + 1) * L) ω)) ⁻¹' goodFiniteSet n b₀ M K
    (noiseGridMeasure ε₀ ε₁ h) (⋂ m ∈ Finset.range J, (B m)ᶜ) =
      ∏ m ∈ Finset.range J, (noiseGridMeasure ε₀ ε₁ h) ((B m)ᶜ) := by
  intro L B
  let P := noiseGridMeasure ε₀ ε₁ h
  let mSite : ℕ → MeasurableSpace NoiseGrid := fun s ↦
    (MeasurableSpace.pi : MeasurableSpace NoiseLayer).comap (fun ω : NoiseGrid ↦ ω s)
  have hm_le : ∀ s, mSite s ≤ MeasurableSpace.pi := fun s ↦ (measurable_pi_apply s).comap_le
  have hind : iIndep mSite P := by
    have hiFun : iIndepFun (fun s (ω : NoiseGrid) ↦ ω s) P := by
      dsimp [P]; rw [noiseGridMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ (u : NoiseLayer) ↦ u) (fun _ ↦ measurable_id)
    exact hiFun.iIndep
  let S : ℕ → Finset ℕ := fun m ↦ Finset.Ico (t - (m + 1) * L) (t - (m + 1) * L + L)
  let mBlk : ℕ → MeasurableSpace NoiseGrid := fun m ↦ ⨆ s ∈ (S m : Set ℕ), mSite s
  have hB_meas : ∀ m, MeasurableSet[mBlk m] (B m) := by
    intro m
    let proj : NoiseGrid → (Fin (K + 1) → NoiseLayer) :=
      fun ω u i ↦ ω (u.1 + (t - (m + 1) * L)) (i + c m)
    have hpre : B m = proj ⁻¹' goodFiniteCyl n b₀ M K := by
      ext ω
      simp only [B, Set.mem_preimage, mem_goodFiniteSet_iff_cyl]
      have harg : (fun u : Fin (K + 1) ↦ shiftNoise (c m) (shiftTime (t - (m + 1) * L) ω) u.1) =
          proj ω := by
        funext u i; simp [proj, shiftNoise_apply, shiftTime_apply]
      rw [harg]
    have hproj_meas := measurable_blockSlice (S m) (t - (m + 1) * L) K (fun u ↦ by
      simp only [S, Finset.mem_Ico]; have hu : u.1 < K + 1 := u.2; change _ ∧ _; omega) (c m)
    rw [hpre]
    exact hproj_meas (measurableSet_goodFiniteCyl n b₀ M K)
  have hS_disj : ∀ r < J, ∀ s < r, Disjoint (S r) (S s) := by
    intro r hr s hs
    rw [Finset.disjoint_left]
    intro x hxr hxs
    simp only [S, Finset.mem_Ico] at hxr hxs
    have hrJ : (r + 1) * L ≤ t := le_trans (Nat.mul_le_mul_right L hr) ht
    have hsr : (s + 1) * L ≤ r * L := Nat.mul_le_mul_right L hs
    have hrL : r * L + L = (r + 1) * L := by ring
    omega
  have hind_prefix : ∀ r ≤ J,
      P (⋂ m ∈ Finset.range r, (B m)ᶜ) = ∏ m ∈ Finset.range r, P ((B m)ᶜ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Finset.range_add_one, Finset.prod_insert Finset.notMem_range_self]
      have hinter_eq : (⋂ m ∈ insert r (Finset.range r), (B m)ᶜ) =
          (B r)ᶜ ∩ ⋂ m ∈ Finset.range r, (B m)ᶜ := by
        ext ω; simp [Set.mem_iInter, Finset.mem_insert]
      rw [hinter_eq]
      let T : Set ℕ := (((Finset.range r).biUnion S : Finset ℕ) : Set ℕ)
      let mPrev : MeasurableSpace NoiseGrid := ⨆ s ∈ T, mSite s
      have hdisj_set : Disjoint (S r : Set ℕ) T := by
        rw [Set.disjoint_left]
        intro x hxr hxbi
        simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range] at hxr hxbi
        rcases hxbi with ⟨s, hs, hxs⟩
        exact (Finset.disjoint_left.mp (hS_disj r hr s hs)) hxr hxs
      have hind_step : Indep (mBlk r) mPrev P := indep_iSup_of_disjoint hm_le hind hdisj_set
      have hBr_m : MeasurableSet[mBlk r] (B r)ᶜ := (hB_meas r).compl
      have hrest_m : MeasurableSet[mPrev] (⋂ m ∈ Finset.range r, (B m)ᶜ) := by
        let _ : MeasurableSpace NoiseGrid := mPrev
        refine Finset.measurableSet_biInter (Finset.range r) fun s hs ↦ ?_
        have hle : mBlk s ≤ mPrev :=
          iSup₂_le fun u hu ↦ le_iSup_of_le u (le_iSup (fun _ : u ∈ T ↦ mSite u)
            (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, hs, hu⟩)))
        exact hle _ (hB_meas s).compl
      rw [(hind_step.indepSet_of_measurableSet hBr_m hrest_m).measure_inter_eq_mul,
        ih (Nat.le_of_succ_le hr)]
  exact hind_prefix J le_rfl

/-- Main quantitative convergence theorem (`\label{eq:goal}`, Sections 2–4, `Ergodicity.tex:327`,
`405-407`): for `n ∈ {2, 3}` and `(ε₀, ε₁) ∈ [0, 1/2]^2 \ {(0, 0)}` with `0 < rParam ε₀ ε₁`, the
probability that site `0` remains `.unknown` at time `t` starting from `?^ℤ` converges to `0` as
`t → ∞`. -/
theorem tendsto_unknown_zero_of_pos_rParam {n : ℕ} (hn : n = 2 ∨ n = 3)
    {ε₀ ε₁ : ℝ} (h : ValidNoiseParams ε₀ ε₁) (h0b : ε₀ ≤ 1 / 2) (h1b : ε₁ ≤ 1 / 2)
    (hne : ε₀ ≠ 0 ∨ ε₁ ≠ 0) (hr : 0 < rParam ε₀ ε₁) :
    Tendsto (fun t : ℕ ↦ (noiseGridMeasure ε₀ ε₁ h).real
      {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}) atTop (𝓝 0) := by
  let P := noiseGridMeasure ε₀ ε₁ h
  obtain ⟨b₀, M, _, hp₀_pos⟩ := exists_goodAll_pos hn h h0b h1b hne hr
  let p₀ : ℝ := P.real (goodAllSet n b₀ M)
  have hp₀_le : p₀ ≤ 1 := measureReal_le_one
  have h1mp_nn : 0 ≤ 1 - p₀ := by linarith
  have h1mp_lt : 1 - p₀ < 1 := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_lim : Tendsto (fun J : ℕ ↦ (1 - p₀) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1mp_nn h1mp_lt
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 2) (by linarith)
  let J : ℕ := max J₀ 1
  have hpow_lt : (1 - p₀) ^ J < ε / 2 := by
    have := hJ₀ J (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h1mp_nn _)] at this
    exact this
  have htail_lim : Tendsto (fun K : ℕ ↦ P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M))
      atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun K : ℕ ↦ P (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M))
        atTop (𝓝 (P (⋂ K : ℕ, (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M)))) := by
      refine tendsto_measure_iInter_atTop (fun K ↦
          ((measurableSet_goodFiniteSet n b₀ M K).diff
            (measurableSet_goodAllSet n b₀ M)).nullMeasurableSet)
        (fun K₁ K₂ hle ↦ Set.sdiff_subset_sdiff_left (antitone_goodFiniteSet n b₀ M hle))
        ⟨0, measure_ne_top P _⟩
    have hemp : (⋂ K : ℕ, (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M)) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have h_all : ω ∈ goodAllSet n b₀ M := by
        rw [← iInter_goodFiniteSet_eq_goodAllSet]; exact Set.mem_iInter.mpr fun K ↦ (hmem K).1
      exact (hmem 0).2 h_all
    rw [hemp, measure_empty] at hdiff_lim
    have hreal_lim := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hdiff_lim
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using hreal_lim
  have hJtail_lim : Tendsto (fun K : ℕ ↦ (J : ℝ) *
      P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M)) atTop (𝓝 0) := by
    simpa using htail_lim.const_mul (J : ℝ)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hJtail_lim) (ε / 2) (by linarith)
  have htail_lt : (J : ℝ) * P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) < ε / 2 := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)] at this
    exact this
  let L : ℕ := K + 1
  refine ⟨J * L, fun t ht ↦ ?_⟩
  have hnn : 0 ≤ P.real {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} :=
    measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  let c : ℕ → ℤ := fun m ↦ -centerIdx n ((m + 1) * L - 1)
  let φ : ℕ → NoiseGrid → NoiseGrid := fun m ω ↦ shiftNoise (c m) (shiftTime (t - (m + 1) * L) ω)
  let A : ℕ → Set NoiseGrid := fun m ↦ φ m ⁻¹' goodAllSet n b₀ M
  let B : ℕ → Set NoiseGrid := fun m ↦ φ m ⁻¹' goodFiniteSet n b₀ M K
  have hφ_meas : ∀ m, Measurable (φ m) := fun m ↦
    (measurable_shiftNoise (c m)).comp (measurable_shiftTime _)
  have hφ_map : ∀ m, P.map (φ m) = P := fun m ↦ by
    have hcomp : φ m = shiftNoise (c m) ∘ shiftTime (t - (m + 1) * L) := rfl
    rw [hcomp, ← Measure.map_map (measurable_shiftNoise (c m)) (measurable_shiftTime _),
      noiseGridMeasure_shiftTime, noiseGridMeasure_shiftNoise]
  have hsub_unk : {ω : NoiseGrid | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown} ⊆
      (⋂ m ∈ Finset.range J, (B m)ᶜ) ∪ ⋃ m ∈ Finset.range J, (B m \ A m) := by
    intro ω hω
    have hnotA : ∀ m ∈ Finset.range J, ω ∉ A m := by
      intro m hm hmem
      have hm_lt : m < J := Finset.mem_range.mp hm
      have hmul : (m + 1) * L ≤ t := le_trans (Nat.mul_le_mul_right L hm_lt) ht
      have hs_pos : 1 ≤ (m + 1) * L := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos K)
      have hne := graphicalEnv_centerIdx_ne_unknown_of_goodAll hn hmem ((m + 1) * L - 1)
      have hk_eq : (m + 1) * L - 1 + 1 = (m + 1) * L := Nat.sub_add_cancel hs_pos
      rw [hk_eq] at hne
      have hle := graphicalEnv_le_shiftNoise_shiftTime n (c m) (t - (m + 1) * L) ((m + 1) * L) ω
        (centerIdx n ((m + 1) * L - 1))
      have ht_eq : t - (m + 1) * L + (m + 1) * L = t := Nat.sub_add_cancel hmul
      have hi_eq : centerIdx n ((m + 1) * L - 1) + c m = 0 := by dsimp [c]; omega
      rw [ht_eq, hi_eq] at hle
      have hunk : graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown := hω
      rw [hunk] at hle
      dsimp only [φ] at hne
      rcases (envelopeLe_iff _ _).mp hle with heq | heq
      · exact hne heq.symm
      · exact hne heq
    by_cases hB : ∀ m ∈ Finset.range J, ω ∉ B m
    · left; simp only [Set.mem_iInter, Set.mem_compl_iff]; exact hB
    · push Not at hB; rcases hB with ⟨m, hm, hmB⟩
      right; exact Set.mem_biUnion hm ⟨hmB, hnotA m hm⟩
  have hmeas_B : ∀ m, MeasurableSet (B m) := fun m ↦
    (measurableSet_goodFiniteSet n b₀ M K).preimage (hφ_meas m)
  have hB_prod : P.real (⋂ m ∈ Finset.range J, (B m)ᶜ) =
      ∏ m ∈ Finset.range J, P.real ((B m)ᶜ) := by
    have hraw := indep_finiteBlocks_compl h n M K J t b₀ c ht
    change P (⋂ m ∈ Finset.range J, (B m)ᶜ) = ∏ m ∈ Finset.range J, P ((B m)ᶜ) at hraw
    simp only [Measure.real_def, hraw, ENNReal.toReal_prod]
  have hB_compl_le : ∀ m, P.real ((B m)ᶜ) ≤ 1 - p₀ := fun m ↦ by
    have hBm : P.real (B m) = P.real (goodFiniteSet n b₀ M K) := by
      rw [Measure.real_def, Measure.real_def,
        ← Measure.map_apply (hφ_meas m) (measurableSet_goodFiniteSet n b₀ M K), hφ_map]
    have hp₀_le_Bm : p₀ ≤ P.real (B m) := by
      rw [hBm]; exact measureReal_mono (goodAllSet_subset_goodFiniteSet n b₀ M K)
    rw [probReal_compl_eq_one_sub (hmeas_B m)]
    linarith
  have hprod_le : P.real (⋂ m ∈ Finset.range J, (B m)ᶜ) ≤ (1 - p₀) ^ J := by
    rw [hB_prod]
    calc ∏ m ∈ Finset.range J, P.real ((B m)ᶜ)
        ≤ ∏ _m ∈ Finset.range J, (1 - p₀) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun m _ ↦ hB_compl_le m)
      _ = (1 - p₀) ^ J := by simp
  have h_diff_eq : ∀ m, P.real (B m \ A m) =
      P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) := fun m ↦ by
    have hpre : B m \ A m = φ m ⁻¹' (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) := rfl
    rw [hpre, Measure.real_def, Measure.real_def,
      ← Measure.map_apply (hφ_meas m)
        ((measurableSet_goodFiniteSet n b₀ M K).diff (measurableSet_goodAllSet n b₀ M)),
      hφ_map]
  have hunion_diff_le : P.real (⋃ m ∈ Finset.range J, (B m \ A m)) ≤
      (J : ℝ) * P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) := by
    calc P.real (⋃ m ∈ Finset.range J, (B m \ A m))
        ≤ ∑ m ∈ Finset.range J, P.real (B m \ A m) := measureReal_biUnion_finset_le _ _
      _ = ∑ _m ∈ Finset.range J, P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) :=
          Finset.sum_congr rfl fun m _ ↦ h_diff_eq m
      _ = (J : ℝ) * P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) := by simp
  calc P.real {ω | graphicalEnv n (fun _ ↦ .unknown) ω t 0 = .unknown}
      ≤ P.real ((⋂ m ∈ Finset.range J, (B m)ᶜ) ∪ ⋃ m ∈ Finset.range J, (B m \ A m)) :=
        measureReal_mono hsub_unk
    _ ≤ P.real (⋂ m ∈ Finset.range J, (B m)ᶜ) +
          P.real (⋃ m ∈ Finset.range J, (B m \ A m)) :=
        measureReal_union_le _ _
    _ ≤ (1 - p₀) ^ J + (J : ℝ) * P.real (goodFiniteSet n b₀ M K \ goodAllSet n b₀ M) :=
        add_le_add hprod_le hunion_diff_le
    _ < ε / 2 + ε / 2 := add_lt_add hpow_lt htail_lt
    _ = ε := add_halves ε

end Convergence

end Papers.arxiv_2506_18632
