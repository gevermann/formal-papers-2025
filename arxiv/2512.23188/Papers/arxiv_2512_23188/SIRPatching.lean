module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23188.ExistenceUniqueness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subinterval Patching and Global Horizon Extension for the SIR FBODE

Two-subinterval and recursive `N`-subinterval gluing of bounded SIR FBODE solutions across
arbitrary horizons `[0, T]`, global multi-population Nash equilibrium recovery, and explicit
calibrated and beyond-short-time witnesses (`Remark`, Numerical benefit) from Huaning Liu, Junke
Yang, Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı, *Incorporating Authority
Perception, Economic Status, and Behavioral Response in Infectious Disease Control*
(`arXiv:2512.23188`, SI Section 2, lines 599--601).

## Main declarations

* `patch_subinterval_boundedSIRFBODESolution`: two-subinterval gluing at matching interface `b`.
* `patch_partition_boundedSIRFBODESolution`,
  `patch_partition_boundedSIRFBODESolution_of_boundedPolicy`: `N`-subinterval recursive
  backward-forward patching on `0 = t_0 ≤ ... ≤ t_N = T` yielding a global
  `IsBoundedSIRFBODESolution`.
* `exists_boundedMFGNashEquilibrium_of_patched_partition`,
  `exists_boundedMFGNashEquilibrium_of_patched_partition_of_boundedPolicy`: global bounded
  multi-population MFG Nash equilibrium on `[0, T]` from patched subinterval runs.
* `exists_patched_beyond_shortTime_witness`: concrete non-vacuity witness on horizon
  `T = 2 > sirShortTimeBound P 1`.

## Source correspondence

* SI Section 2 (`Remark` Numerical benefit, lines 599--601) & `\label{assu:fbode}`
  (with `\bar{\lambda} ≤ 1`) of `arXiv:2512.23188`:
  `patch_subinterval_boundedSIRFBODESolution`, `patch_partition_boundedSIRFBODESolution`,
  `patch_partition_boundedSIRFBODESolution_of_boundedPolicy`,
  `exists_boundedMFGNashEquilibrium_of_patched_partition`,
  `exists_boundedMFGNashEquilibrium_of_patched_partition_of_boundedPolicy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

private lemma continuousOn_if_le_Icc {E : Type*} [TopologicalSpace E]
    {f g : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c)) (hfg : f b = g b) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Icc a c) := by
  have hun : Icc a c = Icc a b ∪ Icc b c := by
    ext t; simp only [mem_Icc, mem_union]; constructor
    · intro ht; cases le_total t b with
      | inl h => exact Or.inl ⟨ht.1, h⟩
      | inr h => exact Or.inr ⟨h, ht.2⟩
    · rintro (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hun]
  refine ContinuousOn.union_of_isClosed (hf.congr fun t ht ↦ by simp [ht.2])
    (hg.congr fun t ht ↦ ?_) isClosed_Icc isClosed_Icc
  by_cases htb : t ≤ b
  · simp [le_antisymm htb ht.1, hfg]
  · simp [htb]

private lemma hasDerivAt_if_le_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ F : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc b c))
    (hf_eq : f₁ b = f₂ b) (hF : ContinuousOn F (Icc a c))
    (hd₁ : ∀ t ∈ Ioo a b, HasDerivAt f₁ (F t) t)
    (hd₂ : ∀ t ∈ Ioo b c, HasDerivAt f₂ (F t) t) :
    ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ if s ≤ b then f₁ s else f₂ s) (F t) t := by
  let f : ℝ → E := fun s ↦ if s ≤ b then f₁ s else f₂ s
  have hf : ContinuousOn f (Icc a c) := continuousOn_if_le_Icc hab hbc hf₁ hf₂ hf_eq
  have hint_ab : ∀ t ∈ Icc a b, ∫ s in a..t, F s = f t - f a := fun t ht ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.mono (Icc_subset_Icc_right (ht.2.trans hbc))) (fun s hs ↦ ?_)
      ((hF.mono (Icc_subset_Icc_right (ht.2.trans hbc))).intervalIntegrable_of_Icc ht.1)
    have hsb : s < b := hs.2.trans_le ht.2
    have hev : f₁ =ᶠ[𝓝 s] f := Filter.eventually_of_mem (Iio_mem_nhds hsb) fun r hr ↦ by
      dsimp only [f]; simp [hr.le]
    exact (hd₁ s ⟨hs.1, hsb⟩).congr_of_eventuallyEq hev.symm
  have hint_bc : ∀ t ∈ Icc b c, ∫ s in b..t, F s = f t - f b := fun t ht ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.mono (Icc_subset_Icc hab ht.2)) (fun s hs ↦ ?_)
      ((hF.mono (Icc_subset_Icc hab ht.2)).intervalIntegrable_of_Icc ht.1)
    have hsb : b < s := hs.1
    have hev : f₂ =ᶠ[𝓝 s] f := Filter.eventually_of_mem (Ioi_mem_nhds hsb) fun r hr ↦ by
      dsimp only [f]; simp [hr.not_ge]
    exact (hd₂ s ⟨hsb, hs.2.trans_le ht.2⟩).congr_of_eventuallyEq hev.symm
  have hint_ac : ∀ t ∈ Icc a c, ∫ s in a..t, F s = f t - f a := fun t ht ↦ by
    cases le_total t b with
    | inl htb => exact hint_ab t ⟨ht.1, htb⟩
    | inr hbt =>
      have hadd : (∫ s in a..b, F s) + ∫ s in b..t, F s = ∫ s in a..t, F s :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hF.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc hab)
          ((hF.mono (Icc_subset_Icc hab ht.2)).intervalIntegrable_of_Icc hbt)
      rw [hint_ab b ⟨hab, le_rfl⟩, hint_bc t ⟨hbt, ht.2⟩] at hadd
      exact hadd.symm.trans (by abel)
  intro t ht
  have hev : (fun r ↦ f a + ∫ s in a..r, F s) =ᶠ[𝓝 t] f :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ by
      dsimp only; rw [hint_ac r hr]; abel
  exact ((intervalIntegral.integral_hasDerivAt_right
    ((hF.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ⟨Icc a c, Icc_mem_nhds ht.1 ht.2, hF.aestronglyMeasurable measurableSet_Icc⟩
    (hF.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (f a)).congr_of_eventuallyEq hev.symm

private lemma continuousOn_patched_kfpDrift {P : EpidemicParams} (k : PopulationGroup)
    {a c V : ℝ} (hV : 0 ≤ V) {lam : Policy}
    (hlam_c : ∀ l e, ContinuousOn (lam l e) (Icc a c)) {p u : ℝ → StateVec} {z : ℝ → ℝ}
    (hp_c : ContinuousOn p (Icc a c)) (hu_c : ContinuousOn u (Icc a c))
    (hz_c : ContinuousOn z (Icc a c)) : ContinuousOn (fun t ↦ controlledSIRDrift P k (z t)
      (optAlpha P lam k t (z t) (u t) .S) (optNuBounded P k hV (u t)) (p t)) (Icc a c) := by
  have ha := continuousOn_optAlphaS_Icc (P := P) k hlam_c hz_c hu_c
  have hnu := continuousOn_optNuBounded_Icc P k hV hu_c
  have hpS := (EuclideanSpace.proj (𝕜 := ℝ) .S).continuous.comp_continuousOn hp_c
  have hpI := (EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn hp_c
  have hpR := (EuclideanSpace.proj (𝕜 := ℝ) .R).continuous.comp_continuousOn hp_c
  refine continuousOn_stateVec ?_ ?_ ?_
  · simp only [controlledSIRDrift_S]
    exact (((((continuousOn_const.mul ha).mul hz_c).neg.mul hpS).sub
      ((continuousOn_const.mul hnu).mul hpS)).add (continuousOn_const.mul hpR))
  · simp only [controlledSIRDrift_I]
    exact (((continuousOn_const.mul ha).mul hz_c).mul hpS).sub (continuousOn_const.mul hpI)
  · simp only [controlledSIRDrift_R]
    exact ((continuousOn_const.mul hpI).add ((continuousOn_const.mul hnu).mul hpS)).sub
      (continuousOn_const.mul hpR)

private lemma continuousOn_patched_hjbDrift {P : EpidemicParams} (k : PopulationGroup)
    {a c V : ℝ} (hV : 0 ≤ V) {lam : Policy}
    (hlam_c : ∀ l e, ContinuousOn (lam l e) (Icc a c)) {u : ℝ → StateVec} {z : ℝ → ℝ}
    (hu_c : ContinuousOn u (Icc a c)) (hz_c : ContinuousOn z (Icc a c)) :
    ContinuousOn (fun t ↦ sirHJBDriftBounded P lam k hV t (z t) (u t)) (Icc a c) := by
  have ha := continuousOn_optAlphaS_Icc (P := P) k hlam_c hz_c hu_c
  have hd := continuousOn_desiredSocialization_Icc (P := P) hlam_c k .S
  have hnu := continuousOn_optNuBounded_Icc P k hV hu_c
  have huS := (EuclideanSpace.proj (𝕜 := ℝ) .S).continuous.comp_continuousOn hu_c
  have huI := (EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn hu_c
  have huR := (EuclideanSpace.proj (𝕜 := ℝ) .R).continuous.comp_continuousOn hu_c
  refine continuousOn_stateVec ?_ ?_ ?_
  · simp only [sirHJBDriftBounded_S]
    exact (((((continuousOn_const.mul ha).mul hz_c).mul (huS.sub huI)).add
      ((continuousOn_const.mul hnu).mul (huS.sub huR))).sub
      (continuousOn_const.mul ((hd.sub ha).pow 2))).sub (continuousOn_const.mul (hnu.pow 2))
  · simp only [sirHJBDriftBounded_I]
    exact (continuousOn_const.mul (huI.sub huR)).sub continuousOn_const
  · simp only [sirHJBDriftBounded_R]; exact continuousOn_const.mul (huR.sub huS)

/-- Two-subinterval patching: two subinterval bounded SIR FBODE solutions on `[a, b]` and
`[b, c]` matching at interface `b` (`p₂ b = p₁ b`, `u₁ b = u₂ b`) glue smoothly into a solution
on `[a, c]`. -/
theorem patch_subinterval_boundedSIRFBODESolution {P : EpidemicParams} {lam : Policy}
    {a b c V : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hV : 0 ≤ V)
    (hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc a c))
    {p_init u_term : PopulationGroup → StateVec}
    {p₁ u₁ : PopulationGroup → ℝ → StateVec} {z₁ : PopulationGroup → ℝ → ℝ}
    {p₂ u₂ : PopulationGroup → ℝ → StateVec} {z₂ : PopulationGroup → ℝ → ℝ}
    (hsol₁ : IsSubintervalBoundedSIRFBODESolution P lam a b V hV p_init (fun k ↦ u₂ k b) p₁ u₁ z₁)
    (hsol₂ : IsSubintervalBoundedSIRFBODESolution P lam b c V hV (fun k ↦ p₁ k b) u_term p₂ u₂ z₂) :
    let p := fun k t ↦ if t ≤ b then p₁ k t else p₂ k t
    let u := fun k t ↦ if t ≤ b then u₁ k t else u₂ k t
    let z := fun k t ↦ if t ≤ b then z₁ k t else z₂ k t
    IsSubintervalBoundedSIRFBODESolution P lam a c V hV p_init u_term p u z := by
  intro p u z
  rw [isSubintervalBoundedSIRFBODESolution_def] at hsol₁ hsol₂ ⊢
  rcases hsol₁ with ⟨hp₁_c, hu₁_c, hp₁_a, hu₁_b, hp₁_m, hp₁_d, hu₁_d, hz₁_eq⟩
  rcases hsol₂ with ⟨hp₂_c, hu₂_c, hp₂_b, hu₂_c0, hp₂_m, hp₂_d, hu₂_d, hz₂_eq⟩
  have hp_c (k : PopulationGroup) : ContinuousOn (p k) (Icc a c) :=
    continuousOn_if_le_Icc hab hbc (hp₁_c k) (hp₂_c k) (hp₂_b k).symm
  have hu_c (k : PopulationGroup) : ContinuousOn (u k) (Icc a c) :=
    continuousOn_if_le_Icc hab hbc (hu₁_c k) (hu₂_c k) (hu₁_b k)
  have hz_eq (k : PopulationGroup) (t : ℝ) (ht : t ∈ Icc a c) :
      z k t = aggregateInfectedSocialization P (fun l s ↦ desiredSocialization P lam l .I s)
        p k t := by
    dsimp only [z, p]; by_cases htb : t ≤ b
    · simp only [htb, ↓reduceIte]
      rw [hz₁_eq k t ⟨ht.1, htb⟩, aggregateInfectedSocialization_def,
        aggregateInfectedSocialization_def]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [htb, ↓reduceIte]
    · have hbt : b ≤ t := (not_le.mp htb).le
      simp only [htb, ↓reduceIte]
      rw [hz₂_eq k t ⟨hbt, ht.2⟩, aggregateInfectedSocialization_def,
        aggregateInfectedSocialization_def]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [htb, ↓reduceIte]
  have hz_c (k : PopulationGroup) : ContinuousOn (z k) (Icc a c) := by
    have hcont : ContinuousOn (fun t ↦ ∑ l : PopulationGroup,
        P.w k l * desiredSocialization P lam l .I t * p l t .I * P.m l) (Icc a c) :=
      continuousOn_finsetSum Finset.univ fun l _ ↦
        ((continuousOn_const.mul (continuousOn_desiredSocialization_Icc (P := P) hlam_c l .I)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) .I).continuous.comp_continuousOn (hp_c l))).mul
          continuousOn_const
    exact hcont.congr fun t ht ↦
      (hz_eq k t ht).trans (aggregateInfectedSocialization_def P _ p k t)
  refine ⟨hp_c, hu_c, fun k ↦ by dsimp only [p]; simp only [hab, ↓reduceIte, hp₁_a k],
    fun k ↦ by
      dsimp only [u]; by_cases hcb : c ≤ b
      · have hbc_eq : b = c := le_antisymm hbc hcb
        simp only [hcb, ↓reduceIte]; rw [← hbc_eq, hu₁_b k, hbc_eq, hu₂_c0 k]
      · simp only [hcb, ↓reduceIte, hu₂_c0 k],
    fun k t ht ↦ by
      dsimp only [p]; split_ifs with htb
      · exact hp₁_m k t ⟨ht.1, htb⟩
      · exact hp₂_m k t ⟨(not_le.mp htb).le, ht.2⟩,
    fun k ↦ hasDerivAt_if_le_Icc hab hbc (hp₁_c k) (hp₂_c k) (hp₂_b k).symm
      (continuousOn_patched_kfpDrift k hV hlam_c (hp_c k) (hu_c k) (hz_c k))
      (fun t ht ↦ by
        have htb := ht.2.le
        simpa only [p, u, z, htb, ↓reduceIte] using hp₁_d k t ht)
      (fun t ht ↦ by
        have hnt := not_le.mpr ht.1
        simpa only [p, u, z, hnt, ↓reduceIte] using hp₂_d k t ht),
    fun k ↦ hasDerivAt_if_le_Icc hab hbc (hu₁_c k) (hu₂_c k) (hu₁_b k)
      (continuousOn_patched_hjbDrift k hV hlam_c (hu_c k) (hz_c k))
      (fun t ht ↦ by
        have htb := ht.2.le
        simpa only [u, z, htb, ↓reduceIte] using hu₁_d k t ht)
      (fun t ht ↦ by
        have hnt := not_le.mpr ht.1
        simpa only [u, z, hnt, ↓reduceIte] using hu₂_d k t ht),
    hz_eq⟩

/-- Multi-subinterval recursive patching: gluing `N > 0` consecutive subinterval bounded SIR
FBODE solutions on a partition `0 = t_0 ≤ ... ≤ t_N = T` matching at every interface yields a
global `IsBoundedSIRFBODESolution` on `[0, T]`. -/
theorem patch_partition_boundedSIRFBODESolution {P : EpidemicParams} {lam : Policy} {T V : ℝ}
    (hV : 0 ≤ V) (hlam : IsContinuousPolicy lam T) {N : ℕ} (hN : 0 < N)
    (times : Fin (N + 1) → ℝ) (ht0 : times 0 = 0)
    (htN : times ⟨N, Nat.lt_succ_self N⟩ = T) (hmono : ∀ i : Fin N, times i.castSucc ≤ times i.succ)
    (pLoc uLoc : Fin N → PopulationGroup → ℝ → StateVec)
    (zLoc : Fin N → PopulationGroup → ℝ → ℝ)
    (p_init u_term : Fin N → PopulationGroup → StateVec)
    (hsol : ∀ i : Fin N, IsSubintervalBoundedSIRFBODESolution P lam (times i.castSucc)
      (times i.succ) V hV (p_init i) (u_term i) (pLoc i) (uLoc i) (zLoc i))
    (hp0 : p_init ⟨0, hN⟩ = P.p0)
    (hp_link : ∀ i (hi : i + 1 < N),
      p_init ⟨i + 1, hi⟩ = fun k ↦ pLoc ⟨i, Nat.lt_of_succ_lt hi⟩ k (times ⟨i + 1, by omega⟩))
    (hu_link : ∀ i (hi : i + 1 < N),
      u_term ⟨i, Nat.lt_of_succ_lt hi⟩ = fun k ↦ uLoc ⟨i + 1, hi⟩ k (times ⟨i + 1, by omega⟩))
    (huT : u_term ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = fun _ ↦ 0) :
    ∃ p u : PopulationGroup → ℝ → StateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsBoundedSIRFBODESolution P lam T V hV p u z := by
  have h0_le : ∀ m : ℕ, (hm : m < N + 1) → 0 ≤ times ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin (N + 1)) = 0 from rfl, ht0]
    | succ m ih =>
      intro hm
      exact (ih (Nat.lt_of_succ_lt hm)).trans (hmono ⟨m, Nat.lt_of_succ_lt_succ hm⟩)
  have h_le_T : ∀ m : ℕ, (hm : m < N + 1) → times ⟨m, hm⟩ ≤ T := fun m hm ↦ by
    suffices ∀ d m (hm : m < N + 1), m + d = N → times ⟨m, hm⟩ ≤ T from
      this (N - m) m hm (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hm))
    intro d; induction d with
    | zero =>
      intro m hm hd
      have hfin : (⟨m, hm⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hd
      rw [hfin, htN]
    | succ d ih =>
      intro m hm hd
      exact (hmono ⟨m, by omega⟩).trans (ih (m + 1) (by omega) (by omega))
  have hprefix : ∀ m : ℕ, (hm : m < N) → ∃ p u : PopulationGroup → ℝ → StateVec,
      ∃ z : PopulationGroup → ℝ → ℝ, IsSubintervalBoundedSIRFBODESolution P lam
        0 (times ⟨m + 1, Nat.succ_lt_succ hm⟩) V hV P.p0 (u_term ⟨m, hm⟩) p u z ∧
        ∀ k, p k (times ⟨m + 1, Nat.succ_lt_succ hm⟩) =
          pLoc ⟨m, hm⟩ k (times ⟨m + 1, Nat.succ_lt_succ hm⟩) := by
    intro m; induction m with
    | zero =>
      intro hm
      refine ⟨pLoc ⟨0, hm⟩, uLoc ⟨0, hm⟩, zLoc ⟨0, hm⟩, ?_, fun _ ↦ rfl⟩
      have h0 := hsol ⟨0, hm⟩
      rw [show (⟨0, hm⟩ : Fin N).castSucc = 0 from rfl, ht0, hp0] at h0
      exact h0
    | succ m ih =>
      intro hm
      obtain ⟨p₁, u₁, z₁, hsol₁, hp₁_end⟩ := ih (Nat.lt_of_succ_lt hm)
      have h0_m : 0 ≤ times ⟨m + 1, by omega⟩ := h0_le (m + 1) (by omega)
      have hm_m1 : times ⟨m + 1, by omega⟩ ≤ times ⟨m + 2, by omega⟩ := hmono ⟨m + 1, hm⟩
      have hm1_T : times ⟨m + 2, by omega⟩ ≤ T := h_le_T (m + 2) (by omega)
      have hlam_c : ∀ k e, ContinuousOn (lam k e) (Icc 0 (times ⟨m + 2, by omega⟩)) :=
        fun k e ↦ (hlam.continuousOn k e).mono (Icc_subset_Icc le_rfl hm1_T)
      have hsol₁' : IsSubintervalBoundedSIRFBODESolution P lam 0 (times ⟨m + 1, by omega⟩) V hV
          P.p0 (fun k ↦ uLoc ⟨m + 1, hm⟩ k (times ⟨m + 1, by omega⟩)) p₁ u₁ z₁ := by
        simpa only [← hu_link m hm] using hsol₁
      have hp_eq : (fun k ↦ p₁ k (times ⟨m + 1, by omega⟩)) = p_init ⟨m + 1, hm⟩ := by
        ext k; rw [hp₁_end k, hp_link m hm]
      have hsol₂ : IsSubintervalBoundedSIRFBODESolution P lam (times ⟨m + 1, by omega⟩)
          (times ⟨m + 2, by omega⟩) V hV (fun k ↦ p₁ k (times ⟨m + 1, by omega⟩))
          (u_term ⟨m + 1, hm⟩) (pLoc ⟨m + 1, hm⟩) (uLoc ⟨m + 1, hm⟩) (zLoc ⟨m + 1, hm⟩) := by
        have h2 := hsol ⟨m + 1, hm⟩
        change IsSubintervalBoundedSIRFBODESolution P lam (times ⟨m + 1, by omega⟩)
          (times ⟨m + 2, by omega⟩) V hV (p_init ⟨m + 1, hm⟩) (u_term ⟨m + 1, hm⟩)
          (pLoc ⟨m + 1, hm⟩) (uLoc ⟨m + 1, hm⟩) (zLoc ⟨m + 1, hm⟩) at h2
        rwa [← hp_eq] at h2
      refine ⟨_, _, _, patch_subinterval_boundedSIRFBODESolution h0_m hm_m1 hV hlam_c hsol₁' hsol₂,
        fun k ↦ ?_⟩
      change (if times ⟨m + 2, by omega⟩ ≤ times ⟨m + 1, by omega⟩ then
        p₁ k (times ⟨m + 2, by omega⟩) else pLoc ⟨m + 1, hm⟩ k (times ⟨m + 2, by omega⟩)) = _
      by_cases hle : times ⟨m + 2, by omega⟩ ≤ times ⟨m + 1, by omega⟩
      · have heq := le_antisymm hm_m1 hle
        simp only [hle, ↓reduceIte]; rw [← heq, hp₁_end k]
        have h2 := hsol ⟨m + 1, hm⟩
        rw [isSubintervalBoundedSIRFBODESolution_def] at h2
        have hp₂_init : pLoc ⟨m + 1, hm⟩ k (times ⟨m + 1, by omega⟩) = p_init ⟨m + 1, hm⟩ k :=
          h2.2.2.1 k
        rw [hp₂_init, hp_link m hm]
      · simp only [hle, ↓reduceIte]
  have hmN : N - 1 < N := Nat.sub_lt hN zero_lt_one
  obtain ⟨p, u, z, hsol_all, -⟩ := hprefix (N - 1) hmN
  have hNt : (⟨N - 1 + 1, Nat.succ_lt_succ hmN⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
    Fin.ext (Nat.sub_add_cancel hN)
  rw [hNt, htN, huT, isSubintervalBoundedSIRFBODESolution_zero_iff] at hsol_all
  exact ⟨p, u, z, hsol_all⟩

/-- Multi-subinterval recursive patching under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem patch_partition_boundedSIRFBODESolution_of_boundedPolicy {P : EpidemicParams}
    {lam : Policy} {T V barLam : ℝ} (hV : 0 ≤ V)
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1) {N : ℕ} (hN : 0 < N)
    (times : Fin (N + 1) → ℝ) (ht0 : times 0 = 0)
    (htN : times ⟨N, Nat.lt_succ_self N⟩ = T) (hmono : ∀ i : Fin N, times i.castSucc ≤ times i.succ)
    (pLoc uLoc : Fin N → PopulationGroup → ℝ → StateVec)
    (zLoc : Fin N → PopulationGroup → ℝ → ℝ)
    (p_init u_term : Fin N → PopulationGroup → StateVec)
    (hsol : ∀ i : Fin N, IsSubintervalBoundedSIRFBODESolution P lam (times i.castSucc)
      (times i.succ) V hV (p_init i) (u_term i) (pLoc i) (uLoc i) (zLoc i))
    (hp0 : p_init ⟨0, hN⟩ = P.p0)
    (hp_link : ∀ i (hi : i + 1 < N),
      p_init ⟨i + 1, hi⟩ = fun k ↦ pLoc ⟨i, Nat.lt_of_succ_lt hi⟩ k (times ⟨i + 1, by omega⟩))
    (hu_link : ∀ i (hi : i + 1 < N),
      u_term ⟨i, Nat.lt_of_succ_lt hi⟩ = fun k ↦ uLoc ⟨i + 1, hi⟩ k (times ⟨i + 1, by omega⟩))
    (huT : u_term ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = fun _ ↦ 0) :
    ∃ p u : PopulationGroup → ℝ → StateVec, ∃ z : PopulationGroup → ℝ → ℝ,
      IsBoundedSIRFBODESolution P lam T V hV p u z :=
  patch_partition_boundedSIRFBODESolution hV (hlam.toContinuous hbar) hN times ht0 htN hmono
    pLoc uLoc zLoc p_init u_term hsol hp0 hp_link hu_link huT

/-- Global Nash equilibrium from patched subintervals: gluing consecutive subinterval FBODE runs
on any finite partition `0 = t_0 ≤ ... ≤ t_N = T` produces a bounded multi-population mean-field
Nash equilibrium on `[0, T]`. -/
theorem exists_boundedMFGNashEquilibrium_of_patched_partition {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hlam : IsContinuousPolicy lam T) {N : ℕ} (hN : 0 < N) (times : Fin (N + 1) → ℝ)
    (ht0 : times 0 = 0) (htN : times ⟨N, Nat.lt_succ_self N⟩ = T)
    (hmono : ∀ i : Fin N, times i.castSucc ≤ times i.succ)
    (pLoc uLoc : Fin N → PopulationGroup → ℝ → StateVec)
    (zLoc : Fin N → PopulationGroup → ℝ → ℝ)
    (p_init u_term : Fin N → PopulationGroup → StateVec)
    (hsol : ∀ i : Fin N, IsSubintervalBoundedSIRFBODESolution P lam (times i.castSucc)
      (times i.succ) V hV (p_init i) (u_term i) (pLoc i) (uLoc i) (zLoc i))
    (hp0 : p_init ⟨0, hN⟩ = P.p0)
    (hp_link : ∀ i (hi : i + 1 < N),
      p_init ⟨i + 1, hi⟩ = fun k ↦ pLoc ⟨i, Nat.lt_of_succ_lt hi⟩ k (times ⟨i + 1, by omega⟩))
    (hu_link : ∀ i (hi : i + 1 < N),
      u_term ⟨i, Nat.lt_of_succ_lt hi⟩ = fun k ↦ uLoc ⟨i + 1, hi⟩ k (times ⟨i + 1, by omega⟩))
    (huT : u_term ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = fun _ ↦ 0) :
    ∃ (z : PopulationGroup → ℝ → ℝ) (hatAlpha : PopulationGroup → SIRState → ℝ → ℝ)
      (hatNu : PopulationGroup → ℝ → ℝ),
      IsBoundedMFGNashEquilibrium P lam T V z hatAlpha hatNu := by
  obtain ⟨p, u, z, hglob⟩ := patch_partition_boundedSIRFBODESolution hV hlam hN times ht0 htN hmono
    pLoc uLoc zLoc p_init u_term hsol hp0 hp_link hu_link huT
  exact ⟨z, _, _, (sirFBODE_bounded_verification hP hT hV hlam hglob).1⟩

/-- Global Nash equilibrium from patched subintervals under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem exists_boundedMFGNashEquilibrium_of_patched_partition_of_boundedPolicy
    {P : EpidemicParams} (hP : IsAdmissibleParams P) {lam : Policy} {T V barLam : ℝ}
    (hT : 0 ≤ T) (hV : 0 ≤ V) (hlam : IsBoundedContinuousPolicy lam T barLam)
    (hbar : barLam ≤ 1) {N : ℕ} (hN : 0 < N) (times : Fin (N + 1) → ℝ) (ht0 : times 0 = 0)
    (htN : times ⟨N, Nat.lt_succ_self N⟩ = T) (hmono : ∀ i : Fin N, times i.castSucc ≤ times i.succ)
    (pLoc uLoc : Fin N → PopulationGroup → ℝ → StateVec)
    (zLoc : Fin N → PopulationGroup → ℝ → ℝ)
    (p_init u_term : Fin N → PopulationGroup → StateVec)
    (hsol : ∀ i : Fin N, IsSubintervalBoundedSIRFBODESolution P lam (times i.castSucc)
      (times i.succ) V hV (p_init i) (u_term i) (pLoc i) (uLoc i) (zLoc i))
    (hp0 : p_init ⟨0, hN⟩ = P.p0)
    (hp_link : ∀ i (hi : i + 1 < N),
      p_init ⟨i + 1, hi⟩ = fun k ↦ pLoc ⟨i, Nat.lt_of_succ_lt hi⟩ k (times ⟨i + 1, by omega⟩))
    (hu_link : ∀ i (hi : i + 1 < N),
      u_term ⟨i, Nat.lt_of_succ_lt hi⟩ = fun k ↦ uLoc ⟨i + 1, hi⟩ k (times ⟨i + 1, by omega⟩))
    (huT : u_term ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = fun _ ↦ 0) :
    ∃ (z : PopulationGroup → ℝ → ℝ) (hatAlpha : PopulationGroup → SIRState → ℝ → ℝ)
      (hatNu : PopulationGroup → ℝ → ℝ),
      IsBoundedMFGNashEquilibrium P lam T V z hatAlpha hatNu :=
  exists_boundedMFGNashEquilibrium_of_patched_partition hP hT hV (hlam.toContinuous hbar) hN
    times ht0 htN hmono pLoc uLoc zLoc p_init u_term hsol hp0 hp_link hu_link huT

/-- Concrete long-horizon non-vacuity witness beyond the short-time threshold: patching `[0, 1]`
and `[1, 2]` yields a global `IsBoundedSIRFBODESolution` and `IsBoundedMFGNashEquilibrium` on
`[0, 2]` (`2 > 1 ≥ sirShortTimeBound P 1`). -/
theorem exists_patched_beyond_shortTime_witness :
    ∃ (P : EpidemicParams) (lam : Policy), IsAdmissibleParams P ∧ IsContinuousPolicy lam 2 ∧
      sirShortTimeBound P 1 < 2 ∧
      (∃ p u z, IsBoundedSIRFBODESolution P lam 2 1 zero_le_one p u z) ∧
      ∃ z hatAlpha hatNu, IsBoundedMFGNashEquilibrium P lam 2 1 z hatAlpha hatNu := by
  let P : EpidemicParams :=
    { calibratedSIRParams with cI := fun _ ↦ 0, p0 := fun _ ↦ sirBasisVec .S }
  have h0 := isAdmissibleParams_calibratedSIRParams
  have hP : IsAdmissibleParams P := by
    rw [isAdmissibleParams_def] at h0 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1,
      h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1, fun _ ↦ le_rfl, h0.2.2.2.2.2.2.2.2.2.2.1,
      fun _ ↦ sirBasisVec_mem_massSimplex .S⟩
  have hlam := isContinuousPolicy_strictPolicy 2
  have hst : sirShortTimeBound P 1 < 2 := by
    rw [sirShortTimeBound_def, sirSubintervalShortTimeBound_def]
    exact (min_le_left _ _).trans_lt (by norm_num)
  let pS : PopulationGroup → ℝ → StateVec := fun _ _ ↦ sirBasisVec .S
  let u0 : PopulationGroup → ℝ → StateVec := fun _ _ ↦ 0
  let z0 : PopulationGroup → ℝ → ℝ := fun _ _ ↦ 0
  have haS (k : PopulationGroup) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      optAlphaS P strictPolicy k t 0 0 = desiredSocialization P strictPolicy k .S t := by
    rw [optAlphaS_def]; simp only [PiLp.zero_apply, sub_zero, mul_zero, add_zero]
    have hdes := desiredSocialization_mem_Icc hP hlam k .S ht
    rw [show P.cLam k = 1 from calibratedSIRParams_cLam k]
    exact (Dynamics.quadControlMinimizer_eq_div_of_mem zero_le_one one_pos
      ⟨by linarith [hdes.1], by linarith [hdes.2]⟩).trans (by ring)
  have hloc (a b : ℝ) (ha0 : 0 ≤ a) (hb2 : b ≤ 2) : IsSubintervalBoundedSIRFBODESolution
      P strictPolicy a b 1 zero_le_one P.p0 (fun _ ↦ 0) pS u0 z0 := by
    rw [isSubintervalBoundedSIRFBODESolution_def]
    refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ _ ↦ sirBasisVec_mem_massSimplex .S, fun k t _ ↦ ?_, fun k t ht ↦ ?_, fun k _ _ ↦ ?_⟩
    · rw [show optNuBounded P k zero_le_one 0 = 0 by simp [optNuBounded_def]]
      rw [show controlledSIRDrift P k 0 _ 0 (sirBasisVec .S) = 0 from by
        ext e; cases e <;> simp [sirBasisVec_apply]]
      exact hasDerivAt_const t (sirBasisVec .S)
    · have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ha0.trans ht.1.le, ht.2.le.trans hb2⟩
      rw [show sirHJBDriftBounded P strictPolicy k zero_le_one t 0 0 = 0 from by
        ext e; cases e
        · simp [sirHJBDriftBounded_S, optNuBounded_def, haS k t ht2]
        · simp [sirHJBDriftBounded_I, P]
        · simp [sirHJBDriftBounded_R]]
      exact hasDerivAt_const t 0
    · rw [aggregateInfectedSocialization_def]; symm
      exact Finset.sum_eq_zero fun l _ ↦ by simp [pS, sirBasisVec_apply]
  have h1 : IsSubintervalBoundedSIRFBODESolution P strictPolicy 0 1 1 zero_le_one P.p0
      (fun k ↦ u0 k 1) pS u0 z0 := hloc 0 1 le_rfl (by norm_num)
  have h2 : IsSubintervalBoundedSIRFBODESolution P strictPolicy 1 2 1 zero_le_one
      (fun k ↦ pS k 1) (fun _ ↦ 0) pS u0 z0 := hloc 1 2 zero_le_one le_rfl
  have hpatch := patch_subinterval_boundedSIRFBODESolution zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    zero_le_one (fun k e ↦ hlam.continuousOn k e) h1 h2
  have hglob : ∃ p u z, IsBoundedSIRFBODESolution P strictPolicy 2 1 zero_le_one p u z := by
    refine ⟨_, _, _, (isSubintervalBoundedSIRFBODESolution_zero_iff P strictPolicy 2 1
      zero_le_one _ _ _).mp hpatch⟩
  obtain ⟨p, u, z, hsol⟩ := hglob
  exact ⟨P, strictPolicy, hP, hlam, hst, ⟨p, u, z, hsol⟩,
    ⟨z, _, _, (sirFBODE_bounded_verification hP (by norm_num) zero_le_one hlam hsol).1⟩⟩

end Papers.arxiv_2512_23188
