module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huitao Yang, "Greedy Selection under
   Independent Increments: A Toy Model Analysis", arXiv:2506.17941,
   https://arxiv.org/abs/2506.17941. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Papers.arxiv_2506_17941.Alignment

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measure Preservation and Local Jacobian of the Alignment Map

This module decomposes `alignCoordMap` into triangular predictable slice permutations on
discrete-time increments, proves unconditional measure preservation for arbitrary i.i.d.
processes starting at `0` with independent increments, and establishes the repaired local
differentiability and `|det| = 1` Jacobian statement for Huitao Yang's *Greedy Selection under
Independent Increments: A Toy Model Analysis* (`arXiv:2506.17941`).

## Main declarations

- `Papers.arxiv_2506_17941.diffCoord`, `cumSumCoord`, `diffLinearEquiv`, `diffEquiv`:
  linear and measurable equivalence between `CoordPathSpace N T` and increment arrays
  `Fin T → Fin N → ℝ`.
- `Papers.arxiv_2506_17941.slicePerm`, `sliceStep`, `sliceSeq`, `diffCoord_alignCoordMap`:
  predictable slice-by-slice permutation decomposition of `alignCoordMap`.
- `Papers.arxiv_2506_17941.measurePreserving_alignCoordMap`, `law_alignMap_eq`:
  unconditional measure preservation for arbitrary i.i.d. discrete-time processes starting at `0`
  with independent increments (without continuity, density, or local constancy assumptions).
- `Papers.arxiv_2506_17941.hasFDerivAt_alignCoordMap_of_locallyConst`:
  repaired local differentiability and `|det| = 1` Jacobian statement on neighborhoods where stage
  rankings are constant (signed determinant is `±1` in general; see `Errata`).

## Source correspondence

- Proposition `prop:measure-preservation` (`Measure Preservation`) and Appendix A.1:
  `diffLinearEquiv`, `diffCoord_alignCoordMap`, `measurePreserving_alignCoordMap`,
  `law_alignMap_eq`, `hasFDerivAt_alignCoordMap_of_locallyConst`.

## Formalization Notes

- Proposition `prop:measure-preservation` and Appendix A.1 claim unqualified a.e.
  differentiability for every `Alg` and signed Jacobian `+1`; compiling counterexamples appear in
  `Papers.arxiv_2506_17941.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2506_17941

open MeasureTheory ProbabilityTheory

/-! ### 1. Increment decomposition -/

/-- Discrete time-increment map `CoordPathSpace N T → (Fin T → Fin N → ℝ)`. -/
def diffCoord {N T : ℕ} (z : CoordPathSpace N T) : Fin T → Fin N → ℝ :=
  fun t i ↦ (prependZero z) i t.succ - (prependZero z) i t.castSucc

/-- Cumulative-sum inverse of `diffCoord`. -/
def cumSumCoord {N T : ℕ} (d : Fin T → Fin N → ℝ) : CoordPathSpace N T :=
  fun i t ↦ ∑ u : Fin T, if u.1 ≤ t.1 then d u i else 0

/-- Definition lemma for `diffCoord`. -/
lemma diffCoord_def {N T : ℕ} (z : CoordPathSpace N T) :
    diffCoord z = fun t i ↦ (prependZero z) i t.succ - (prependZero z) i t.castSucc := rfl

/-- Definition lemma for `cumSumCoord`. -/
lemma cumSumCoord_def {N T : ℕ} (d : Fin T → Fin N → ℝ) :
    cumSumCoord d = fun i t ↦ ∑ u : Fin T, if u.1 ≤ t.1 then d u i else 0 := rfl

@[simp, grind =]
lemma diffCoord_apply {N T : ℕ} (z : CoordPathSpace N T) (t : Fin T) (i : Fin N) :
    diffCoord z t i = (prependZero z) i t.succ - (prependZero z) i t.castSucc := rfl

@[simp, grind =]
lemma cumSumCoord_apply {N T : ℕ} (d : Fin T → Fin N → ℝ) (i : Fin N) (t : Fin T) :
    cumSumCoord d i t = ∑ u : Fin T, if u.1 ≤ t.1 then d u i else 0 := rfl

private lemma diffCoord_succ {N T : ℕ} (z : CoordPathSpace N T) (i : Fin N) (u : Fin T) :
    diffCoord z u i =
      if _ : u.1 = 0 then z i u
      else z i u - z i ⟨u.1 - 1, by omega⟩ := by
  rw [diffCoord_apply]
  split_ifs with hu
  · have hsucc : u.succ = Fin.succ u := rfl
    have hcast : u.castSucc = 0 := by ext; simp [hu]
    rw [hsucc, hcast, prependZero_succ, prependZero_zero, sub_zero]
  · have hpos : 0 < u.1 := Nat.pos_of_ne_zero hu
    have hsucc : u.succ = Fin.succ u := rfl
    have hcast : u.castSucc = Fin.succ ⟨u.1 - 1, by omega⟩ := by
      ext
      simp [Fin.val_castSucc]
      omega
    rw [hsucc, hcast, prependZero_succ, prependZero_succ]

@[simp]
lemma cumSumCoord_diffCoord {N T : ℕ} (z : CoordPathSpace N T) :
    cumSumCoord (diffCoord z) = z := by
  ext i t
  rw [cumSumCoord_apply]
  have hsum : ∀ m (hm : m < T),
      (∑ u : Fin T, if u.1 ≤ m then diffCoord z u i else 0) = z i ⟨m, hm⟩ := by
    intro m hm
    induction m with
    | zero =>
      have hsub : ∀ u : Fin T, (if u.1 ≤ 0 then diffCoord z u i else 0) =
          if u = ⟨0, hm⟩ then z i ⟨0, hm⟩ else 0 := by
        intro u
        by_cases hu : u.1 = 0
        · have hu0 : u = ⟨0, hm⟩ := Fin.ext hu
          subst hu0
          have hzero : diffCoord z ⟨0, hm⟩ i = z i ⟨0, hm⟩ := by
            rw [diffCoord_succ, dite_eq_left hu]
          rw [hzero]
          simp
        · have hle : ¬ u.1 ≤ 0 := by omega
          have hne : u ≠ ⟨0, hm⟩ := fun h ↦ hu (congrArg Fin.val h)
          simp [hle, hne]
      simp_rw [hsub]
      simp
    | succ m ih =>
      have hm0 : m < T := by omega
      have hsplit : ∀ u : Fin T,
          (if u.1 ≤ m + 1 then diffCoord z u i else 0) =
          (if u.1 ≤ m then diffCoord z u i else 0) +
          (if u = ⟨m + 1, hm⟩ then diffCoord z ⟨m + 1, hm⟩ i else 0) := by
        intro u
        by_cases h1 : u.1 ≤ m
        · have h2 : u.1 ≤ m + 1 := by omega
          have hne : u ≠ ⟨m + 1, hm⟩ := fun h ↦ by
            have hval : u.1 = m + 1 := congrArg Fin.val h
            omega
          simp [h1, h2, hne]
        · by_cases h2 : u.1 = m + 1
          · have hu : u = ⟨m + 1, hm⟩ := Fin.ext h2
            subst hu
            simp [h1]
          · have h3 : ¬ u.1 ≤ m + 1 := by omega
            have hne : u ≠ ⟨m + 1, hm⟩ := fun h ↦ h2 (congrArg Fin.val h)
            simp [h1, h3, hne]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ih hm0, diffCoord_succ]
      simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      ring
  exact hsum t.1 t.2

@[simp]
lemma diffCoord_cumSumCoord {N T : ℕ} (d : Fin T → Fin N → ℝ) :
    diffCoord (cumSumCoord d) = d := by
  ext t i
  rw [diffCoord_succ]
  split_ifs with ht
  · rw [cumSumCoord_apply]
    have hsub : ∀ u : Fin T, (if u.1 ≤ t.1 then d u i else 0) =
        if u = t then d t i else 0 := by
      intro u
      by_cases hu : u = t
      · subst hu
        simp
      · have hne : u.1 ≠ t.1 := fun h ↦ hu (Fin.ext h)
        have hnot : ¬ u.1 ≤ t.1 := by omega
        simp [hnot, hu]
    simp_rw [hsub]
    simp
  · rw [cumSumCoord_apply, cumSumCoord_apply]
    have hsplit : ∀ u : Fin T,
        (if u.1 ≤ t.1 then d u i else 0) =
        (if u.1 ≤ t.1 - 1 then d u i else 0) + (if u = t then d t i else 0) := by
      intro u
      by_cases h1 : u.1 ≤ t.1 - 1
      · have h2 : u.1 ≤ t.1 := by omega
        have hne : u ≠ t := fun h ↦ by
          have hval : u.1 = t.1 := congrArg Fin.val h
          omega
        simp [h1, h2, hne]
      · by_cases h2 : u = t
        · subst h2
          simp [h1]
        · have hne : u.1 ≠ t.1 := fun h ↦ h2 (Fin.ext h)
          have h3 : ¬ u.1 ≤ t.1 := by omega
          simp [h1, h3, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Linear equivalence `diffLinearEquiv` between `CoordPathSpace N T` and
time-indexed increments `Fin T → Fin N → ℝ`. -/
def diffLinearEquiv (N T : ℕ) : CoordPathSpace N T ≃ₗ[ℝ] (Fin T → Fin N → ℝ) where
  toFun := diffCoord
  invFun := cumSumCoord
  left_inv := cumSumCoord_diffCoord
  right_inv := diffCoord_cumSumCoord
  map_add' z₁ z₂ := by
    ext t i
    simp only [diffCoord_succ, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext t i
    simp only [diffCoord_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Measurable equivalence between `CoordPathSpace N T` and time-indexed increments
`Fin T → Fin N → ℝ`. -/
def diffEquiv (N T : ℕ) : CoordPathSpace N T ≃ᵐ (Fin T → Fin N → ℝ) where
  toEquiv := (diffLinearEquiv N T).toEquiv
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
    change Measurable fun z : CoordPathSpace N T ↦
      (prependZero z) i t.succ - (prependZero z) i t.castSucc
    exact
      ((measurable_pi_apply t.succ).comp ((measurable_pi_apply i).comp measurable_prependZero)).sub
      ((measurable_pi_apply t.castSucc).comp ((measurable_pi_apply i).comp measurable_prependZero))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ ?_
    change Measurable fun d : Fin T → Fin N → ℝ ↦
      ∑ u : Fin T, if u.1 ≤ t.1 then d u i else 0
    refine Finset.measurable_sum Finset.univ fun u _ ↦ ?_
    by_cases hu : u.1 ≤ t.1
    · simp only [hu, ↓reduceIte]
      exact (measurable_pi_apply i).comp (measurable_pi_apply u)
    · simp only [hu, ↓reduceIte]
      exact measurable_const

@[simp]
lemma diffEquiv_apply {N T : ℕ} (z : CoordPathSpace N T) :
    diffEquiv N T z = diffCoord z := rfl

@[simp]
lemma diffEquiv_symm_apply {N T : ℕ} (d : Fin T → Fin N → ℝ) :
    (diffEquiv N T).symm d = cumSumCoord d := rfl

/-! ### 2. Slicewise predictable permutation decomposition -/

/-- Single-slice predictable permutation applied at time `t : Fin T` to increment array `e`. -/
noncomputable def slicePerm {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (e : Fin T → Fin N → ℝ) (t : Fin T) : Equiv.Perm (Fin N) :=
  let j := s.stageOfTime t
  if hj : j.1 = 0 then 1
  else
    let jPrev : Fin k := ⟨j.1 - 1, by omega⟩
    let y := prependZero (cumSumCoord e)
    let x := alignMapInv s alg y
    stagePerm s alg x jPrev * (greedyPerm s y jPrev)⁻¹

/-- Definition lemma for `slicePerm`. -/
lemma slicePerm_def {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (e : Fin T → Fin N → ℝ) (t : Fin T) :
    slicePerm s alg e t =
      let j := s.stageOfTime t
      if hj : j.1 = 0 then 1
      else
        let jPrev : Fin k := ⟨j.1 - 1, by omega⟩
        let y := prependZero (cumSumCoord e)
        let x := alignMapInv s alg y
        stagePerm s alg x jPrev * (greedyPerm s y jPrev)⁻¹ := rfl

lemma slicePerm_eq_one_of_stageOfTime_zero {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (e : Fin T → Fin N → ℝ) {t : Fin T}
    (ht : (s.stageOfTime t).1 = 0) :
    slicePerm s alg e t = 1 := by
  rw [slicePerm_def, dite_eq_left ht]

lemma slicePerm_eq_of_stageOfTime_ne_zero {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (e : Fin T → Fin N → ℝ) {t : Fin T}
    (ht : (s.stageOfTime t).1 ≠ 0) :
    slicePerm s alg e t =
      let jPrev : Fin k := ⟨(s.stageOfTime t).1 - 1, by omega⟩
      let y := prependZero (cumSumCoord e)
      let x := alignMapInv s alg y
      stagePerm s alg x jPrev * (greedyPerm s y jPrev)⁻¹ := by
  rw [slicePerm_def, dite_eq_right ht]

lemma slicePerm_congr {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (t : Fin T) {e₁ e₂ : Fin T → Fin N → ℝ}
    (he : ∀ u : Fin T, u.1 < t.1 → e₁ u = e₂ u) :
    slicePerm s alg e₁ t = slicePerm s alg e₂ t := by
  dsimp only [slicePerm]
  split_ifs with hj
  · rfl
  · have hsp := s.stageOfTime_spec t
    have hprev_lt : s.times ⟨(s.stageOfTime t).1 - 1, by omega⟩ ≤ t.1 := by
      rw [← s.prevTime_of_pos (Nat.pos_of_ne_zero hj)]
      omega
    have hy_congr : ∀ i (t' : Fin (T + 1)),
        t'.1 ≤ s.times ⟨(s.stageOfTime t).1 - 1, by omega⟩ →
        prependZero (cumSumCoord e₁) i t' = prependZero (cumSumCoord e₂) i t' := by
      intro i t' ht'
      cases t' using Fin.cases with
      | zero => simp
      | succ u =>
        simp only [prependZero_succ, cumSumCoord_apply]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvu : v.1 ≤ u.1
        · have hv_lt : v.1 < t.1 := by
            have hu_val : (u.succ : ℕ) = u.1 + 1 := rfl
            omega
          simp only [hvu, ↓reduceIte, he v hv_lt]
        · simp [hvu]
    have hx_congr : ∀ i (t' : Fin (T + 1)),
        t'.1 ≤ s.times ⟨(s.stageOfTime t).1 - 1, by omega⟩ →
        alignMapInv s alg (prependZero (cumSumCoord e₁)) i t' =
          alignMapInv s alg (prependZero (cumSumCoord e₂)) i t' :=
      alignMapInv_congr_prefix s alg ((s.stageOfTime t).1 - 1) (by omega) hy_congr
    rw [stagePerm_congr s alg ⟨(s.stageOfTime t).1 - 1, by omega⟩ hx_congr,
      greedyPerm_congr s ⟨(s.stageOfTime t).1 - 1, by omega⟩ hy_congr]

lemma measurableSet_slicePerm_eq {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (t : Fin T) (π : Equiv.Perm (Fin N)) :
    MeasurableSet {e : Fin T → Fin N → ℝ | slicePerm s alg e t = π} := by
  dsimp only [slicePerm]
  split_ifs with hj
  · by_cases hπ : (1 : Equiv.Perm (Fin N)) = π
    · simp [hπ]
    · simp [hπ]
  · have hy_meas : Measurable (fun e : Fin T → Fin N → ℝ ↦ prependZero (cumSumCoord e)) :=
      measurable_prependZero.comp (diffEquiv N T).symm.measurable
    have hx_meas : Measurable (fun e : Fin T → Fin N → ℝ ↦
        alignMapInv s alg (prependZero (cumSumCoord e))) :=
      (measurable_alignMapInv s alg).comp hy_meas
    let jPrev : Fin k := ⟨(s.stageOfTime t).1 - 1, by omega⟩
    have hset :
        {e : Fin T → Fin N → ℝ |
          stagePerm s alg (alignMapInv s alg (prependZero (cumSumCoord e))) jPrev *
              (greedyPerm s (prependZero (cumSumCoord e)) jPrev)⁻¹ = π} =
        ⋃ σ₁ : Equiv.Perm (Fin N), ⋃ σ₂ : Equiv.Perm (Fin N),
          if σ₁ * σ₂⁻¹ = π then
            {e | stagePerm s alg (alignMapInv s alg (prependZero (cumSumCoord e))) jPrev = σ₁} ∩
              {e | greedyPerm s (prependZero (cumSumCoord e)) jPrev = σ₂}
          else ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro he
        refine ⟨stagePerm s alg (alignMapInv s alg (prependZero (cumSumCoord e))) jPrev,
          greedyPerm s (prependZero (cumSumCoord e)) jPrev, ?_⟩
        simp [he]
      · rintro ⟨σ₁, σ₂, h⟩
        split_ifs at h with hmul
        · rw [h.1, h.2, hmul]
        · simp at h
    rw [hset]
    refine MeasurableSet.iUnion fun σ₁ ↦ MeasurableSet.iUnion fun σ₂ ↦ ?_
    split_ifs
    · exact (hx_meas (measurableSet_stagePerm_eq s alg jPrev σ₁)).inter
        (hy_meas (measurableSet_stagePerm_eq s (greedyAlg s) jPrev σ₂))
    · exact MeasurableSet.empty

/-- Single-slice update map applying `slicePerm s alg e t` on coordinate `t` and keeping all
other slices fixed. -/
noncomputable def sliceStep {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (t : Fin T) (e : Fin T → Fin N → ℝ) :
    Fin T → Fin N → ℝ :=
  fun u m ↦ if u = t then e t (slicePerm s alg e t m) else e u m

@[simp]
lemma sliceStep_apply {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (t : Fin T) (e : Fin T → Fin N → ℝ)
    (u : Fin T) (m : Fin N) :
    sliceStep s alg t e u m = if u = t then e t (slicePerm s alg e t m) else e u m := rfl

lemma measurable_sliceStep {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (t : Fin T) :
    Measurable (sliceStep s alg t) := by
  classical
  refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun m ↦ ?_
  by_cases hu : u = t
  · subst hu
    simp only [sliceStep_apply, ↓reduceIte]
    intro B hB
    have hpre : (fun e : Fin T → Fin N → ℝ ↦ e u (slicePerm s alg e u m)) ⁻¹' B =
        ⋃ π : Equiv.Perm (Fin N),
          {e | slicePerm s alg e u = π} ∩ (fun e ↦ e u (π m)) ⁻¹' B := by
      ext e
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro he
        exact ⟨_, rfl, he⟩
      · rintro ⟨π, hπ, he⟩
        rwa [hπ]
    rw [hpre]
    refine MeasurableSet.iUnion fun π ↦ (measurableSet_slicePerm_eq s alg u π).inter ?_
    exact ((measurable_pi_apply (π m)).comp (measurable_pi_apply u)) hB
  · simp only [sliceStep_apply, hu, ↓reduceIte]
    exact (measurable_pi_apply m).comp (measurable_pi_apply u)

/-- Sequential composition of `sliceStep` across time slices `0, 1, ..., r - 1`. -/
noncomputable def sliceSeq {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) : ℕ → (Fin T → Fin N → ℝ) → (Fin T → Fin N → ℝ)
  | 0, d => d
  | r + 1, d =>
    if hr : r < T then sliceStep s alg ⟨r, hr⟩ (sliceSeq s alg r d)
    else sliceSeq s alg r d

lemma sliceSeq_eq_of_ge {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (d : Fin T → Fin N → ℝ) (r : ℕ) {u : Fin T}
    (hu : r ≤ u.1) :
    sliceSeq s alg r d u = d u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hr : r < T
    · have hne : u ≠ ⟨r, hr⟩ := fun h ↦ by
        have hval : u.1 = r := congrArg Fin.val h
        omega
      simp only [sliceSeq, hr, ↓reduceDIte]
      ext m
      rw [sliceStep_apply, ite_eq_right hne]
      exact congrFun (ih (by omega)) m
    · simp only [sliceSeq, hr, ↓reduceDIte]
      exact ih (by omega)

private lemma alignMap_diff_eq_sliceSeq_aux {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) :
    ∀ r (_hr : r ≤ T) (t : Fin T), t.1 < r →
      sliceSeq s alg r (diffCoord z) t =
        diffCoord (alignCoordMap s alg z) t := by
  intro r _
  induction r with
  | zero =>
    intro t ht
    omega
  | succ r ih =>
    intro t ht
    have hrT : r < T := by omega
    have hagree : ∀ u : Fin T, u.1 < r →
        sliceSeq s alg r (diffCoord z) u = diffCoord (alignCoordMap s alg z) u :=
      fun u hu ↦ ih (by omega) u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
    · have ht_ne : t ≠ ⟨r, hrT⟩ := fun h ↦ by
        have hval : t.1 = r := congrArg Fin.val h
        omega
      simp only [sliceSeq, hrT, ↓reduceDIte]
      ext m
      rw [sliceStep_apply, ite_eq_right ht_ne]
      exact congrFun (hagree t hlt) m
    · have ht_eq : t = ⟨r, hrT⟩ := Fin.ext heq
      subst ht_eq
      simp only [sliceSeq, hrT, ↓reduceDIte]
      ext m
      rw [sliceStep_apply, ite_eq_left rfl, sliceSeq_eq_of_ge s alg (diffCoord z) r le_rfl]
      have hsp_eq : slicePerm s alg (sliceSeq s alg r (diffCoord z)) ⟨r, hrT⟩ =
          slicePerm s alg (diffCoord (alignCoordMap s alg z)) ⟨r, hrT⟩ :=
        slicePerm_congr s alg ⟨r, hrT⟩ hagree
      rw [hsp_eq]
      let x := prependZero z
      let y := alignMap s alg x
      have hy_eq : prependZero (cumSumCoord (diffCoord (alignCoordMap s alg z))) = y := by
        rw [cumSumCoord_diffCoord]
        exact prependZero_extractPositive (alignMap_prependZero_zero s alg z)
      have hx_eq : alignMapInv s alg y = x := alignMapInv_alignMap s alg x
      have hdiff_y : diffCoord (alignCoordMap s alg z) ⟨r, hrT⟩ m =
          y m (⟨r, hrT⟩ : Fin T).succ - y m (⟨r, hrT⟩ : Fin T).castSucc := by
        rw [diffCoord_apply, alignCoordMap_def,
          prependZero_extractPositive (alignMap_prependZero_zero s alg z)]
      rw [hdiff_y]
      dsimp only [slicePerm]
      split_ifs with hj
      · have hsucc_le : ((⟨r, hrT⟩ : Fin T).succ : ℕ) ≤ s.times ⟨0, s.k_pos⟩ := by
          have hsp := (s.stageOfTime_spec ⟨r, hrT⟩).2
          have h0 : s.stageOfTime ⟨r, hrT⟩ = ⟨0, s.k_pos⟩ := Fin.ext hj
          simpa [h0] using hsp
        have hcast_le : ((⟨r, hrT⟩ : Fin T).castSucc : ℕ) ≤ s.times ⟨0, s.k_pos⟩ := by
          have : ((⟨r, hrT⟩ : Fin T).castSucc : ℕ) ≤ ((⟨r, hrT⟩ : Fin T).succ : ℕ) :=
            Nat.le_succ r
          exact this.trans hsucc_le
        simp only [Equiv.Perm.one_apply, y]
        rw [alignMap_eq_of_le_first s alg x m hsucc_le,
          alignMap_eq_of_le_first s alg x m hcast_le, diffCoord_apply]
      · have hsp := s.stageOfTime_spec ⟨r, hrT⟩
        set j := s.stageOfTime ⟨r, hrT⟩
        have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
        set jPrev : Fin k := ⟨j.1 - 1, by omega⟩
        have hj_val : jPrev.1 + 1 = j.1 := Nat.sub_add_cancel hj_pos
        have hj_lt : jPrev.1 + 1 < k := by rw [hj_val]; exact j.2
        have hj_eq : j = ⟨jPrev.1 + 1, hj_lt⟩ := Fin.ext hj_val.symm
        have hprev_eq : s.times jPrev = s.prevTime j := (s.prevTime_of_pos hj_pos).symm
        have hr_ge : s.times jPrev < r + 1 := by
          rw [hprev_eq]
          exact hsp.1
        have hr_le : r + 1 ≤ s.times j := hsp.2
        have hsucc_eq : y m (⟨r, hrT⟩ : Fin T).succ - y m (s.timeFin jPrev) =
            x (stagePerm s alg x jPrev ((greedyPerm s y jPrev)⁻¹ m)) (⟨r, hrT⟩ : Fin T).succ -
              x (stagePerm s alg x jPrev ((greedyPerm s y jPrev)⁻¹ m)) (s.timeFin jPrev) := by
          simpa [hj_eq] using alignMap_increment_eq s alg x (r := jPrev.1) hj_lt m
            (t := (⟨r, hrT⟩ : Fin T).succ) hr_ge (by simpa [hj_eq] using hr_le)
        have hcast_eq : y m (⟨r, hrT⟩ : Fin T).castSucc - y m (s.timeFin jPrev) =
            x (stagePerm s alg x jPrev ((greedyPerm s y jPrev)⁻¹ m))
              (⟨r, hrT⟩ : Fin T).castSucc -
              x (stagePerm s alg x jPrev ((greedyPerm s y jPrev)⁻¹ m)) (s.timeFin jPrev) := by
          by_cases hrc : r = s.times jPrev
          · have htf : (⟨r, hrT⟩ : Fin T).castSucc = s.timeFin jPrev := by
              ext
              simp [hrc]
            rw [htf, sub_self, sub_self]
          · have hgt : s.times jPrev < ((⟨r, hrT⟩ : Fin T).castSucc : ℕ) := by
              change s.times jPrev < r
              omega
            have hle : ((⟨r, hrT⟩ : Fin T).castSucc : ℕ) ≤ s.times j := by
              change r ≤ s.times j
              omega
            simpa [hj_eq] using alignMap_increment_eq s alg x (r := jPrev.1) hj_lt m
              (t := (⟨r, hrT⟩ : Fin T).castSucc) hgt (by simpa [hj_eq] using hle)
        have hperm_eq :
            (stagePerm s alg
              (alignMapInv s alg (prependZero (cumSumCoord (diffCoord (alignCoordMap s alg z)))))
              ⟨j.1 - 1, by omega⟩ *
              (greedyPerm s (prependZero (cumSumCoord (diffCoord (alignCoordMap s alg z))))
                ⟨j.1 - 1, by omega⟩)⁻¹) m =
            stagePerm s alg x jPrev ((greedyPerm s y jPrev)⁻¹ m) := by
          rw [hy_eq, hx_eq]
          rfl
        rw [hperm_eq, diffCoord_apply]
        linarith

/-- Slicewise increment decomposition: `diffCoord (alignCoordMap s alg z)` agrees with the
sequential predictable permutation operator `sliceSeq s alg T (diffCoord z)`. -/
lemma diffCoord_alignCoordMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) :
    diffCoord (alignCoordMap s alg z) = sliceSeq s alg T (diffCoord z) := by
  ext t m
  exact congrFun (alignMap_diff_eq_sliceSeq_aux s alg z T le_rfl t t.2).symm m

/-! ### 3. Unconditional measure preservation -/

private lemma measurePreserving_sliceStep {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (ν : Fin T → Measure ℝ)
    [∀ t, IsProbabilityMeasure (ν t)] (t : Fin T) :
    MeasurePreserving (sliceStep s alg t)
      (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u)
      (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u) := by
  let μ : Fin T → Measure (Fin N → ℝ) := fun u ↦ Measure.pi fun _ : Fin N ↦ ν u
  have hmeas : Measurable (sliceStep s alg t) := measurable_sliceStep s alg t
  refine ⟨hmeas, ?_⟩
  let p : Fin T → Prop := fun u ↦ u = t
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ Fin N → ℝ) p
  let he := measurePreserving_piEquivPiSubtypeProd μ p
  let σOf : ((u : {u : Fin T // ¬ p u}) → Fin N → ℝ) → Equiv.Perm (Fin N) :=
    fun y₂ ↦ slicePerm s alg (e.symm (fun _ ↦ 0, y₂)) t
  have hσ_eq : ∀ y₁ y₂, slicePerm s alg (e.symm (y₁, y₂)) t = σOf y₂ := by
    intro y₁ y₂
    refine slicePerm_congr s alg t fun u hu ↦ ?_
    have hne : u ≠ t := Fin.ne_of_lt hu
    simp [e, p, hne]
  let G : ((u : {u : Fin T // p u}) → Fin N → ℝ) ×
        ((u : {u : Fin T // ¬ p u}) → Fin N → ℝ) →
      ((u : {u : Fin T // p u}) → Fin N → ℝ) ×
        ((u : {u : Fin T // ¬ p u}) → Fin N → ℝ) :=
    fun q ↦ (fun u i ↦ q.1 u (σOf q.2 i), q.2)
  have hG_eq : e ∘ sliceStep s alg t = G ∘ e := by
    ext1 d
    ext1
    · ext ⟨u, hu⟩ i
      have hut : u = t := hu
      subst hut
      change sliceStep s alg u d u i = d u (σOf (e d).2 i)
      rw [sliceStep_apply, ite_eq_left rfl]
      have hsym : e.symm (e d) = d := e.symm_apply_apply d
      have h1 : slicePerm s alg d u = σOf (e d).2 := by
        simpa [hsym] using hσ_eq (e d).1 (e d).2
      rw [h1]
    · ext ⟨u, hu⟩ i
      have hut : u ≠ t := hu
      change sliceStep s alg t d u i = d u i
      rw [sliceStep_apply, ite_eq_right hut]
  have hG_fun_eq : G = e ∘ sliceStep s alg t ∘ e.symm := by
    ext1 q
    calc G q = G (e (e.symm q)) := by rw [e.apply_symm_apply]
      _ = (G ∘ e) (e.symm q) := rfl
      _ = (e ∘ sliceStep s alg t) (e.symm q) := congrFun hG_eq.symm (e.symm q)
  have hG_meas : Measurable G := by
    rw [hG_fun_eq]
    exact e.measurable.comp (hmeas.comp e.symm.measurable)
  have hslice_mp : ∀ y₂,
      MeasurePreserving (fun y₁ : (u : {u : Fin T // p u}) → Fin N → ℝ ↦
        fun u i ↦ y₁ u (σOf y₂ i))
        (@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1)
        (@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1) := by
    intro y₂
    let instU : Unique {u : Fin T // p u} := ⟨⟨t, rfl⟩, fun ⟨_, hv⟩ ↦ Subtype.ext hv⟩
    let u₀ := MeasurableEquiv.piUnique (fun _ : {u : Fin T // p u} ↦ Fin N → ℝ)
    have hdef : μ (default : {u : Fin T // p u}).1 = μ t := by
      rw [show (default : {u : Fin T // p u}).1 = t from (default : {u : Fin T // p u}).2]
    have hu₀ : MeasurePreserving u₀
        (@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1)
        (μ t) := by
      rw [← hdef]
      convert measurePreserving_piUnique (fun u : {u : Fin T // p u} ↦ μ u.1)
    let pπ := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) (σOf y₂)⁻¹
    have hpπ : MeasurePreserving pπ (μ t) (μ t) :=
      measurePreserving_piCongrLeft (fun _ : Fin N ↦ ν t) (σOf y₂)⁻¹
    have hcomp_eq : (fun y₁ : (u : {u : Fin T // p u}) → Fin N → ℝ ↦
        fun u i ↦ y₁ u (σOf y₂ i)) = u₀.symm ∘ pπ ∘ u₀ := by
      ext y₁ ⟨u, hu⟩ i
      have hsub : (⟨u, hu⟩ : {v : Fin T // p v}) = default := Subsingleton.elim _ _
      simp only [Function.comp_apply, u₀, pπ]
      change y₁ ⟨u, hu⟩ ((σOf y₂) i) =
        (Equiv.piCongrLeft (fun _ : Fin N ↦ ℝ) (σOf y₂)⁻¹) (y₁ default) i
      rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq, hsub]
      rfl
    rw [hcomp_eq]
    exact hu₀.symm.comp (hpπ.comp hu₀)
  have hG_mp : MeasurePreserving G
      ((@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1).prod
        (Measure.pi fun u : {u : Fin T // ¬ p u} ↦ μ u.1))
      ((@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1).prod
        (Measure.pi fun u : {u : Fin T // ¬ p u} ↦ μ u.1)) := by
    refine ⟨hG_meas, ?_⟩
    ext A hA
    rw [Measure.map_apply hG_meas hA, Measure.prod_apply_symm (hG_meas hA),
      Measure.prod_apply_symm hA]
    refine lintegral_congr fun y₂ ↦ ?_
    let sPre : Set ((u : {u : Fin T // p u}) → Fin N → ℝ) := (fun y₁ ↦ (y₁, y₂)) ⁻¹' A
    have hpre : (fun y₁ ↦ (y₁, y₂)) ⁻¹' (G ⁻¹' A) =
        (fun y₁ u i ↦ y₁ u (σOf y₂ i)) ⁻¹' sPre := by
      ext y₁
      rfl
    change (@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1)
        ((fun y₁ ↦ (y₁, y₂)) ⁻¹' (G ⁻¹' A)) =
      (@Measure.pi {u : Fin T // p u} (fun _ ↦ Fin N → ℝ) (Subtype.fintype p) _
          fun u ↦ μ u.1) sPre
    rw [hpre]
    have hmA : MeasurableSet sPre := hA.preimage measurable_prodMk_right
    rw [(hslice_mp y₂).measure_preimage hmA.nullMeasurableSet]
  have hconj : sliceStep s alg t = e.symm ∘ G ∘ e := by
    ext1 d
    have := congrArg (e.symm) (congrFun hG_eq d)
    simpa [Function.comp_apply] using this
  have hmp_full : MeasurePreserving (e.symm ∘ G ∘ e) (Measure.pi μ) (Measure.pi μ) :=
    he.symm.comp (hG_mp.comp he)
  rw [← hconj] at hmp_full
  exact hmp_full.map_eq

lemma measurePreserving_sliceSeq {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (ν : Fin T → Measure ℝ)
    [∀ t, IsProbabilityMeasure (ν t)] (r : ℕ) :
    MeasurePreserving (sliceSeq s alg r)
      (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u)
      (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u) := by
  induction r with
  | zero => exact MeasurePreserving.id _
  | succ r ih =>
    by_cases hr : r < T
    · have heq : sliceSeq s alg (r + 1) = sliceStep s alg ⟨r, hr⟩ ∘ sliceSeq s alg r := by
        ext d u m
        simp [sliceSeq, hr]
      rw [heq]
      exact (measurePreserving_sliceStep s alg ν ⟨r, hr⟩).comp ih
    · have heq : sliceSeq s alg (r + 1) = sliceSeq s alg r := by
        ext d u m
        simp [sliceSeq, hr]
      rw [heq]
      exact ih

/-- Unconditional measure preservation of `alignCoordMap` under any product law of independent
increments across time `Fin T` and i.i.d. coordinates `Fin N`. -/
theorem measurePreserving_alignCoordMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (ν : Fin T → Measure ℝ)
    [∀ t, IsProbabilityMeasure (ν t)] :
    MeasurePreserving (alignCoordMap s alg)
      ((Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u).map (diffEquiv N T).symm)
      ((Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u).map (diffEquiv N T).symm) := by
  have heq : alignCoordMap s alg =
      (diffEquiv N T).symm ∘ sliceSeq s alg T ∘ diffEquiv N T := by
    ext z i t
    calc alignCoordMap s alg z i t
        = (diffEquiv N T).symm (diffEquiv N T (alignCoordMap s alg z)) i t := by
          rw [(diffEquiv N T).symm_apply_apply]
      _ = (diffEquiv N T).symm (sliceSeq s alg T (diffCoord z)) i t := by
          rw [diffEquiv_apply, diffCoord_alignCoordMap]
  rw [heq]
  have h1 : MeasurePreserving (diffEquiv N T)
      ((Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u).map (diffEquiv N T).symm)
      (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u) :=
    { measurable := (diffEquiv N T).measurable
      map_eq := by rw [MeasurableEquiv.map_map_symm] }
  have h2 := measurePreserving_sliceSeq s alg ν T
  have h3 : MeasurePreserving (diffEquiv N T).symm
      (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u)
      ((Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u).map (diffEquiv N T).symm) :=
    { measurable := (diffEquiv N T).symm.measurable
      map_eq := rfl }
  exact h3.comp (h2.comp h1)

/-- For `N` i.i.d. discrete-time stochastic processes `X i t ω` starting a.s. at `0` with
independent increments, the joint law of `X` on `PathSpace N T` is preserved by
`alignMap s alg`. -/
theorem law_alignMap_eq {N T k : ℕ} (s : SelectionSchedule N T k) (alg : IterativeSelectionAlg s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Fin (T + 1) → Ω → ℝ)
    (hX_meas : ∀ i t, Measurable (X i t))
    (hX_zero : ∀ i, ∀ᵐ ω ∂P, X i 0 ω = 0)
    (hX_indep : iIndepFun (fun i ω t ↦ X i t ω) P)
    (hX_ident : ∀ i j, IdentDistrib (fun ω t ↦ X i t ω) (fun ω t ↦ X j t ω) P P)
    (hX_inc : ∀ i, HasIndepIncrements (fun t ω ↦ X i t ω) P) :
    P.map (fun ω ↦ alignMap s alg (fun i t ↦ X i t ω)) =
      P.map (fun ω i t ↦ X i t ω) := by
  have hk_N : 0 < N := lt_of_lt_of_le (by omega) s.two_le_N
  let i₀ : Fin N := ⟨0, hk_N⟩
  let dX : Fin N → Fin T → Ω → ℝ := fun i t ω ↦ X i t.succ ω - X i t.castSucc ω
  have hdX_meas : ∀ i t, Measurable (dX i t) := fun i t ↦
    (hX_meas i t.succ).sub (hX_meas i t.castSucc)
  let ν : Fin T → Measure ℝ := fun t ↦ P.map (dX i₀ t)
  have hν_prob : ∀ t, IsProbabilityMeasure (ν t) := fun t ↦ by
    dsimp only [ν]
    infer_instance
  have hlaw_coord :
      P.map (fun ω i (t : Fin T) ↦ X i t.succ ω) =
        (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u).map (diffEquiv N T).symm := by
    let Z : Ω → CoordPathSpace N T := fun ω i t ↦ X i t.succ ω
    have hZ_meas : Measurable Z :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hX_meas i t.succ
    have hdiff_ae : (fun ω ↦ diffCoord (Z ω)) =ᵐ[P] (fun ω t i ↦ dX i t ω) := by
      have hall : ∀ᵐ ω ∂P, ∀ i, X i 0 ω = 0 := ae_all_iff.mpr hX_zero
      filter_upwards [hall] with ω hω
      ext t i
      cases t with | mk u hu =>
      cases u with
      | zero =>
        rw [diffCoord_apply]
        have h0 : (⟨0, hu⟩ : Fin T).castSucc = 0 := rfl
        have h1 : (⟨0, hu⟩ : Fin T).succ = Fin.succ ⟨0, hu⟩ := rfl
        rw [h0, h1, prependZero_succ, prependZero_zero, sub_zero]
        change X i (Fin.succ ⟨0, hu⟩) ω = X i (⟨0, hu⟩ : Fin T).succ ω - X i 0 ω
        rw [hω i, sub_zero]
      | succ u =>
        have hu0 : u < T := by omega
        rw [diffCoord_apply]
        have h0 : (⟨u + 1, hu⟩ : Fin T).castSucc = Fin.succ ⟨u, hu0⟩ := rfl
        have h1 : (⟨u + 1, hu⟩ : Fin T).succ = Fin.succ ⟨u + 1, hu⟩ := rfl
        rw [h0, h1, prependZero_succ, prependZero_succ]
        dsimp [Z, dX]
    have hmap_diff :
        P.map (fun ω ↦ diffEquiv N T (Z ω)) =
          P.map (fun ω t i ↦ dX i t ω) :=
      Measure.map_congr hdiff_ae
    have h_indep_coord : iIndepFun (fun (i : Fin N) (ω : Ω) (t : Fin T) ↦ dX i t ω) P := by
      refine hX_indep.comp (fun _ (f : Fin (T + 1) → ℝ) (t : Fin T) ↦
        f t.succ - f t.castSucc) fun _ ↦ ?_
      refine measurable_pi_iff.mpr fun (t : Fin T) ↦
        (measurable_pi_apply t.succ).sub (measurable_pi_apply t.castSucc)
    have h_indep_time : ∀ i : Fin N, iIndepFun (fun (t : Fin T) (ω : Ω) ↦ dX i t ω) P := by
      intro i
      simpa [dX] using hX_inc i T id monotone_id
    have hdX_ident : ∀ i t, IdentDistrib (dX i t) (dX i₀ t) P P := by
      intro i t
      have hf : Measurable (fun f : Fin (T + 1) → ℝ ↦ f t.succ - f t.castSucc) :=
        (measurable_pi_apply t.succ).sub (measurable_pi_apply t.castSucc)
      exact (hX_ident i i₀).comp hf
    let M₁ := P.map (fun ω (p : Fin N × Fin T) ↦ dX p.1 p.2 ω)
    have hM₁_meas : Measurable (fun ω (p : Fin N × Fin T) ↦ dX p.1 p.2 ω) :=
      measurable_pi_iff.mpr fun p ↦ hdX_meas p.1 p.2
    have hM₁_eq : M₁ = Measure.pi (fun p : Fin N × Fin T ↦ ν p.2) := by
      refine (Measure.pi_eq fun S hS ↦ ?_).symm
      rw [Measure.map_apply hM₁_meas (MeasurableSet.univ_pi hS)]
      have hpre : (fun ω (p : Fin N × Fin T) ↦ dX p.1 p.2 ω) ⁻¹' (Set.univ.pi S) =
          ⋂ i : Fin N, (fun ω (t : Fin T) ↦ dX i t ω) ⁻¹' (Set.univ.pi fun t ↦ S (i, t)) := by
        ext ω
        simp [Set.mem_pi]
      rw [hpre, h_indep_coord.meas_iInter (fun i ↦
        ⟨Set.univ.pi fun t ↦ S (i, t), MeasurableSet.univ_pi fun t ↦ hS (i, t), rfl⟩)]
      have hprod_i : ∀ i : Fin N,
          P ((fun ω (t : Fin T) ↦ dX i t ω) ⁻¹' (Set.univ.pi fun t ↦ S (i, t))) =
            ∏ t : Fin T, ν t (S (i, t)) := by
        intro i
        have hpre_t : (fun ω (t : Fin T) ↦ dX i t ω) ⁻¹' (Set.univ.pi fun t ↦ S (i, t)) =
            ⋂ t : Fin T, dX i t ⁻¹' S (i, t) := by
          ext ω
          simp [Set.mem_pi]
        rw [hpre_t, (h_indep_time i).meas_iInter (fun t ↦ ⟨S (i, t), hS (i, t), rfl⟩)]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have hmap_eq : P.map (dX i t) = ν t := (hdX_ident i t).map_eq
        rw [← Measure.map_apply (hdX_meas i t) (hS (i, t)), hmap_eq]
      simp_rw [hprod_i]
      exact (Fintype.prod_prod_type (fun p : Fin N × Fin T ↦ ν p.2 (S p))).symm
    let swap : (Fin N × Fin T → ℝ) ≃ᵐ (Fin T → Fin N → ℝ) :=
      { toFun := fun f t i ↦ f (i, t)
        invFun := fun g p ↦ g p.2 p.1
        left_inv := fun f ↦ by ext ⟨i, t⟩; rfl
        right_inv := fun g ↦ by ext t i; rfl
        measurable_toFun := measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦
          measurable_pi_apply (i, t)
        measurable_invFun := measurable_pi_iff.mpr fun p ↦
          (measurable_pi_apply p.1).comp (measurable_pi_apply p.2) }
    have hM₂_eq :
        (Measure.pi fun t : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν t).map swap.symm =
          Measure.pi (fun p : Fin N × Fin T ↦ ν p.2) := by
      refine (Measure.pi_eq fun S hS ↦ ?_).symm
      rw [Measure.map_apply swap.symm.measurable (MeasurableSet.univ_pi hS)]
      have hpre : swap.symm ⁻¹' (Set.univ.pi S) =
          Set.univ.pi fun t : Fin T ↦ Set.univ.pi fun i : Fin N ↦ S (i, t) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, swap]
        change (∀ p : Fin N × Fin T, g p.2 p.1 ∈ S p) ↔ ∀ (t : Fin T) (i : Fin N), g t i ∈ S (i, t)
        rw [Prod.forall]
        exact ⟨fun h t i ↦ h i t, fun h i t ↦ h t i⟩
      rw [hpre, Measure.pi_pi]
      have hpi : ∀ t : Fin T,
          (Measure.pi fun _ : Fin N ↦ ν t) (Set.univ.pi fun i : Fin N ↦ S (i, t)) =
            ∏ i : Fin N, ν t (S (i, t)) := fun t ↦ Measure.pi_pi _ _
      simp_rw [hpi]
      rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
      exact (Fintype.prod_prod_type (fun p : Fin N × Fin T ↦ ν p.2 (S p))).symm
    have hmap_swap :
        P.map (fun ω t i ↦ dX i t ω) =
          Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u := by
      have h1 : (fun ω t i ↦ dX i t ω) = swap ∘ (fun ω (p : Fin N × Fin T) ↦ dX p.1 p.2 ω) := rfl
      rw [h1, ← Measure.map_map swap.measurable hM₁_meas]
      change M₁.map swap = _
      rw [hM₁_eq, ← hM₂_eq, MeasurableEquiv.map_map_symm]
    rw [← hmap_diff] at hmap_swap
    have hmap_Z :
        P.map (fun ω ↦ diffEquiv N T (Z ω)) =
          Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u := hmap_swap
    have hZ_law : P.map Z =
        (Measure.pi fun u : Fin T ↦ Measure.pi fun _ : Fin N ↦ ν u).map (diffEquiv N T).symm := by
      have h1 : Z = (diffEquiv N T).symm ∘ (fun ω ↦ diffEquiv N T (Z ω)) := by
        ext1 ω
        exact ((diffEquiv N T).symm_apply_apply (Z ω)).symm
      have hz_comp : Measurable (fun ω ↦ diffEquiv N T (Z ω)) :=
        (diffEquiv N T).measurable.comp hZ_meas
      rw [h1, ← Measure.map_map (diffEquiv N T).symm.measurable hz_comp, hmap_Z]
    exact hZ_law
  have hZ_meas : Measurable (fun ω i (t : Fin T) ↦ X i t.succ ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hX_meas i t.succ
  have hX_ae : (fun ω ↦ prependZero (fun i (t : Fin T) ↦ X i t.succ ω)) =ᵐ[P]
      (fun ω i t ↦ X i t ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ i, X i 0 ω = 0 := ae_all_iff.mpr hX_zero
    filter_upwards [hall] with ω hω
    ext i t
    cases t using Fin.cases with
    | zero => simp [hω i]
    | succ t => simp
  have hY_ae : (fun ω ↦ alignMap s alg (fun i t ↦ X i t ω)) =ᵐ[P]
      (fun ω ↦ prependZero (alignCoordMap s alg (fun i (t : Fin T) ↦ X i t.succ ω))) := by
    filter_upwards [hX_ae] with ω hω
    rw [← hω, alignCoordMap_def, prependZero_extractPositive (alignMap_prependZero_zero s alg _)]
  have h_align_Z :
      P.map (fun ω ↦ alignCoordMap s alg (fun i (t : Fin T) ↦ X i t.succ ω)) =
        P.map (fun ω i (t : Fin T) ↦ X i t.succ ω) := by
    have hcomp :
        (fun ω ↦ alignCoordMap s alg (fun i (t : Fin T) ↦ X i t.succ ω)) =
          ⇑(alignCoordEquiv s alg) ∘ (fun ω i (t : Fin T) ↦ X i t.succ ω) := rfl
    rw [hcomp, ← Measure.map_map (alignCoordEquiv s alg).measurable hZ_meas, hlaw_coord]
    exact (measurePreserving_alignCoordMap s alg ν).map_eq
  rw [Measure.map_congr hY_ae, ← Measure.map_congr hX_ae]
  have h1 : (fun ω ↦ prependZero (alignCoordMap s alg (fun i (t : Fin T) ↦ X i t.succ ω))) =
      prependZero ∘ (fun ω ↦ alignCoordMap s alg (fun i (t : Fin T) ↦ X i t.succ ω)) := rfl
  have h2 : (fun ω ↦ prependZero (fun i (t : Fin T) ↦ X i t.succ ω)) =
      prependZero ∘ (fun ω i (t : Fin T) ↦ X i t.succ ω) := rfl
  have hmeas_alignZ : Measurable (fun ω ↦ alignCoordMap s alg (fun i (t : Fin T) ↦ X i t.succ ω)) :=
    (alignCoordEquiv s alg).measurable.comp hZ_meas
  rw [h1, h2, ← Measure.map_map measurable_prependZero hmeas_alignZ,
    ← Measure.map_map measurable_prependZero hZ_meas, h_align_Z]

/-! ### 4. Repaired local differentiability and Jacobian `|det| = 1` -/

/-- Coordinate-level increment formula for `alignCoordMap`: on each positive time slice `t`,
`diffCoord (alignCoordMap s alg z) t` permutes `diffCoord z t` by the stage-`(j-1)` alignment
permutation (or `1` on the first stage). -/
lemma diffCoord_alignCoordMap_apply {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) (t : Fin T) (m : Fin N) :
    diffCoord (alignCoordMap s alg z) t m =
      diffCoord z t (slicePerm s alg (diffCoord (alignCoordMap s alg z)) t m) := by
  have h1 := congrFun (congrFun (diffCoord_alignCoordMap s alg z) t) m
  have hrec : ∀ r (_hr : r ≤ T), t.1 < r →
      sliceSeq s alg r (diffCoord z) t m =
        diffCoord z t (slicePerm s alg (sliceSeq s alg t.1 (diffCoord z)) t m) := by
    intro r _ htr
    induction r with
    | zero => omega
    | succ r ih =>
      have hrT : r < T := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp htr with hlt | heq
      · have ht_ne : t ≠ ⟨r, hrT⟩ := fun h ↦ by
          have hval : t.1 = r := congrArg Fin.val h
          omega
        simp only [sliceSeq, hrT, ↓reduceDIte]
        rw [sliceStep_apply, ite_eq_right ht_ne]
        exact ih (by omega) hlt
      · have ht_eq : t = ⟨r, hrT⟩ := Fin.ext heq
        subst ht_eq
        simp only [sliceSeq, hrT, ↓reduceDIte]
        rw [sliceStep_apply, ite_eq_left rfl]
        change sliceSeq s alg r (diffCoord z) ⟨r, hrT⟩
          (slicePerm s alg (sliceSeq s alg r (diffCoord z)) ⟨r, hrT⟩ m) = _
        rw [sliceSeq_eq_of_ge s alg (diffCoord z) r le_rfl]
  have hsp : slicePerm s alg (sliceSeq s alg t.1 (diffCoord z)) t =
      slicePerm s alg (diffCoord (alignCoordMap s alg z)) t := by
    refine slicePerm_congr s alg t fun u hu ↦ ?_
    exact alignMap_diff_eq_sliceSeq_aux s alg z t.1 (Nat.le_of_lt t.2) u hu
  rw [h1, hrec T le_rfl t.2, hsp]

/-- Continuous linear permutation on `Fin T → Fin N → ℝ` applying `π t` on each time slice `t`. -/
noncomputable def permSlicesCLM {N T : ℕ} (π : Fin T → Equiv.Perm (Fin N)) :
    (Fin T → Fin N → ℝ) →L[ℝ] (Fin T → Fin N → ℝ) :=
  ContinuousLinearMap.pi fun t ↦
    ContinuousLinearMap.pi fun m ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) (π t m)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ Fin N → ℝ) t)

@[simp, grind =]
lemma permSlicesCLM_apply {N T : ℕ} (π : Fin T → Equiv.Perm (Fin N))
    (d : Fin T → Fin N → ℝ) (t : Fin T) (m : Fin N) :
    permSlicesCLM π d t m = d t (π t m) := rfl

/-- Continuous linear map realizing `diffCoord`. -/
noncomputable def diffCLM (N T : ℕ) : CoordPathSpace N T →L[ℝ] (Fin T → Fin N → ℝ) :=
  ContinuousLinearMap.pi fun t ↦
    ContinuousLinearMap.pi fun i ↦
      if ht : t.1 = 0 then
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) t).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin T → ℝ) i)
      else
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) t) -
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ)
            ⟨t.1 - 1, by omega⟩)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin T → ℝ) i)

/-- Continuous linear map realizing `cumSumCoord`. -/
noncomputable def cumSumCLM (N T : ℕ) : (Fin T → Fin N → ℝ) →L[ℝ] CoordPathSpace N T :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.pi fun t ↦
      ∑ u : Fin T,
        if u.1 ≤ t.1 then
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ Fin N → ℝ) u)
        else 0

lemma diffCLM_apply {N T : ℕ} (z : CoordPathSpace N T) :
    diffCLM N T z = diffCoord z := by
  ext t i
  simp only [diffCLM, ContinuousLinearMap.pi_apply]
  split_ifs with ht
  · rw [diffCoord_succ, dite_eq_left ht]
    simp
  · rw [diffCoord_succ, dite_eq_right ht]
    simp

lemma cumSumCLM_apply {N T : ℕ} (d : Fin T → Fin N → ℝ) :
    cumSumCLM N T d = cumSumCoord d := by
  ext i t
  simp only [cumSumCLM, ContinuousLinearMap.pi_apply, sum_apply,
    cumSumCoord_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

/-- Product permutation on `Fin T × Fin N` acting slicewise by `π t`. -/
def sliceProdPerm {N T : ℕ} (π : Fin T → Equiv.Perm (Fin N)) : Equiv.Perm (Fin T × Fin N) where
  toFun p := (p.1, π p.1 p.2)
  invFun p := (p.1, (π p.1)⁻¹ p.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- Definition lemma for `sliceProdPerm`. -/
lemma sliceProdPerm_def {N T : ℕ} (π : Fin T → Equiv.Perm (Fin N)) :
    sliceProdPerm π =
      { toFun := fun p ↦ (p.1, π p.1 p.2)
        invFun := fun p ↦ (p.1, (π p.1)⁻¹ p.2)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp } := rfl

@[simp, grind =]
lemma sliceProdPerm_apply {N T : ℕ} (π : Fin T → Equiv.Perm (Fin N)) (p : Fin T × Fin N) :
    sliceProdPerm π p = (p.1, π p.1 p.2) := rfl

/-- Exact signed determinant of the conjugated slice-permutation operator
`cumSumCLM ∘ permSlicesCLM π ∘ diffCLM`. -/
lemma det_conj_permSlicesCLM {N T : ℕ} (π : Fin T → Equiv.Perm (Fin N)) :
    let L : CoordPathSpace N T →L[ℝ] CoordPathSpace N T :=
      (cumSumCLM N T).comp ((permSlicesCLM π).comp (diffCLM N T))
    LinearMap.det (L : CoordPathSpace N T →ₗ[ℝ] CoordPathSpace N T) =
      (Equiv.Perm.sign (sliceProdPerm π) : ℤ) := by
  intro L
  have hL_conj : (L : CoordPathSpace N T →ₗ[ℝ] CoordPathSpace N T) =
      ((diffLinearEquiv N T).symm : (Fin T → Fin N → ℝ) →ₗ[ℝ] CoordPathSpace N T) ∘ₗ
        (permSlicesCLM π : (Fin T → Fin N → ℝ) →ₗ[ℝ] (Fin T → Fin N → ℝ)) ∘ₗ
          (((diffLinearEquiv N T).symm.symm : CoordPathSpace N T ≃ₗ[ℝ] (Fin T → Fin N → ℝ)) :
            CoordPathSpace N T →ₗ[ℝ] (Fin T → Fin N → ℝ)) := by
    ext z i t
    simp [L, diffCLM_apply, cumSumCLM_apply]
    rfl
  rw [hL_conj, LinearMap.det_conj
    (permSlicesCLM π : (Fin T → Fin N → ℝ) →ₗ[ℝ] (Fin T → Fin N → ℝ))
    (diffLinearEquiv N T).symm]
  let cur : (Fin T → Fin N → ℝ) ≃ₗ[ℝ] (Fin T × Fin N → ℝ) :=
    { toFun := fun f p ↦ f p.1 p.2
      invFun := fun g t m ↦ g (t, m)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hperm_conj :
      (permSlicesCLM π : (Fin T → Fin N → ℝ) →ₗ[ℝ] (Fin T → Fin N → ℝ)) =
        (cur.symm : (Fin T × Fin N → ℝ) →ₗ[ℝ] (Fin T → Fin N → ℝ)) ∘ₗ
          Matrix.toLin' ((sliceProdPerm π).permMatrix ℝ) ∘ₗ
            ((cur.symm.symm : (Fin T → Fin N → ℝ) ≃ₗ[ℝ] (Fin T × Fin N → ℝ)) :
              (Fin T → Fin N → ℝ) →ₗ[ℝ] (Fin T × Fin N → ℝ)) := by
    refine LinearMap.ext fun v ↦ funext fun t ↦ funext fun m ↦ ?_
    change permSlicesCLM π v t m =
      (Matrix.toLin' ((sliceProdPerm π).permMatrix ℝ) (cur v)) (t, m)
    rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
    rfl
  rw [hperm_conj, LinearMap.det_conj (Matrix.toLin' ((sliceProdPerm π).permMatrix ℝ)) cur.symm,
    LinearMap.det_toLin', Matrix.det_permutation]

/-- Repaired local differentiability and `|det| = 1` Jacobian property for Proposition
`prop:measure-preservation` (Appendix A.1): whenever `stagePerm` on `x` and `greedyPerm` on
`alignMap s alg x` are locally constant on a neighborhood of `prependZero z₀`, `alignCoordMap` is
locally equal to a linear permutation conjugated by `diffLinearEquiv`, hence Fréchet
differentiable at `z₀` with Jacobian determinant `±1` (so `|det| = 1`). -/
theorem hasFDerivAt_alignCoordMap_of_locallyConst {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z₀ : CoordPathSpace N T)
    (hconst : ∃ U ∈ nhds z₀, ∀ z ∈ U, ∀ j : Fin k,
      stagePerm s alg (prependZero z) j = stagePerm s alg (prependZero z₀) j ∧
      greedyPerm s (alignMap s alg (prependZero z)) j =
        greedyPerm s (alignMap s alg (prependZero z₀)) j) :
    ∃ L : CoordPathSpace N T →L[ℝ] CoordPathSpace N T,
      HasFDerivAt (alignCoordMap s alg) L z₀ ∧
        |LinearMap.det (L : CoordPathSpace N T →ₗ[ℝ] CoordPathSpace N T)| = 1 := by
  obtain ⟨U, hU, hU_eq⟩ := hconst
  let π : Fin T → Equiv.Perm (Fin N) := fun t ↦
    let j := s.stageOfTime t
    if hj : j.1 = 0 then 1
    else
      let jPrev : Fin k := ⟨j.1 - 1, by omega⟩
      stagePerm s alg (prependZero z₀) jPrev *
        (greedyPerm s (alignMap s alg (prependZero z₀)) jPrev)⁻¹
  let L : CoordPathSpace N T →L[ℝ] CoordPathSpace N T :=
    (cumSumCLM N T).comp ((permSlicesCLM π).comp (diffCLM N T))
  refine ⟨L, ?_, ?_⟩
  · refine (L.hasFDerivAt (x := z₀)).congr_of_eventuallyEq ?_
    filter_upwards [hU] with z hz
    have hdiff_eq : diffCoord (alignCoordMap s alg z) = permSlicesCLM π (diffCoord z) := by
      ext t m
      rw [diffCoord_alignCoordMap_apply s alg z t m]
      simp only [permSlicesCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply]
      congr 2
      have hsp_eq : slicePerm s alg (diffCoord (alignCoordMap s alg z)) t = π t := by
        dsimp only [slicePerm, π]
        split_ifs with hj
        · rfl
        · set jPrev : Fin k := ⟨(s.stageOfTime t).1 - 1, by omega⟩
          have hy_eq : prependZero (cumSumCoord (diffCoord (alignCoordMap s alg z))) =
              alignMap s alg (prependZero z) := by
            rw [cumSumCoord_diffCoord, alignCoordMap_def]
            exact prependZero_extractPositive (alignMap_prependZero_zero s alg z)
          have hx_eq : alignMapInv s alg
              (prependZero (cumSumCoord (diffCoord (alignCoordMap s alg z)))) =
              prependZero z := by
            rw [hy_eq, alignMapInv_alignMap]
          rw [hx_eq, hy_eq, (hU_eq z hz jPrev).1, (hU_eq z hz jPrev).2]
      rw [hsp_eq]
    calc alignCoordMap s alg z
        = cumSumCoord (diffCoord (alignCoordMap s alg z)) := (cumSumCoord_diffCoord _).symm
      _ = cumSumCoord (permSlicesCLM π (diffCoord z)) := by rw [hdiff_eq]
      _ = L z := by simp [L, diffCLM_apply, cumSumCLM_apply]
  · rw [det_conj_permSlicesCLM π]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (sliceProdPerm π)) with hsign | hsign <;>
      simp [hsign]

end Papers.arxiv_2506_17941
