module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Johannes Jaerisch,
   "Equality of Hölder exponents for distribution functions of Gibbs measures",
   arXiv:2509.11527 (v1), https://arxiv.org/abs/2509.11527. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ConformalIFS.GibbsMultifractal

import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2509_11527.Adjacency

/-!
# Non-Differentiability, Equality of Hölder Exponents, and Multifractal Spectrum

Formalizes Section 3 (Proposition 3.8, Theorem 3.1) and Corollary 4.1 of `arXiv:2509.11527v1` for
`F = cdf (μ.map π)`:
1. `no_nonzero_tendsto_div_pow_sub_cdf` (Proposition 3.8): no nonzero finite limit
   `lim_{y → x} (F y - F x) / (y - x)^k = L ≠ 0`.
2. `pointwiseHolderExponent_cdf_eq_simplePointwiseHolderExponent`,
   `pointwiseHolderExponent_cdf_apply_eq`,
   `pointwiseHolderLevelSet_cdf_eq_simplePointwiseHolderLevelSet`,
   `pointwiseHolderLevelSet_cdf_eq_lowerPointwiseDimLevelSet` (Theorem 3.1): `α_F = α̃_F`.
3. `dimH_pointwiseHolderLevelSet_cdf_eq_of_mem_Icc`,
   `pointwiseHolderLevelSet_cdf_eq_empty_of_notMem_Icc`,
   `dimH_pointwiseHolderLevelSet_cdf_eq` (Corollary 4.1): `dim_H E_F(α) = β*(α)` on
   `[α₋, α₊]` and `E_F(α) = ∅` outside.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- Proposition 3.8: `no_nonzero_tendsto_div_pow_sub_cdf`.
- Theorem 3.1: `pointwiseHolderExponent_cdf_eq_simplePointwiseHolderExponent`,
  `pointwiseHolderExponent_cdf_apply_eq`,
  `pointwiseHolderLevelSet_cdf_eq_simplePointwiseHolderLevelSet`.
- Corollary 4.1: `dimH_pointwiseHolderLevelSet_cdf_eq_of_mem_Icc`,
  `pointwiseHolderLevelSet_cdf_eq_empty_of_notMem_Icc`,
  `dimH_pointwiseHolderLevelSet_cdf_eq`.

## Formalization Notes

None.
-/

public section

open Dynamics Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2509_11527

/-! ### Section 1: Alphabet Re-Indexing to Ordered Branches on `Fin N` -/

section AlphabetReindex

private lemma wordMap_comp_equiv {ι ι' : Type*} (Φ : ι → ℝ → ℝ) (e : ι' ≃ ι) (w : Word ι') :
    wordMap (Φ ∘ e) w = wordMap Φ (w.map e) := by
  induction w with
  | nil => rfl
  | cons i u ih => simp [wordMap_cons, ih]

private lemma isConformalIFS_reindex {ι ι' : Type*} [Countable ι'] [Nonempty ι']
    {Φ : ι → ℝ → ℝ} {X V : Set ℝ} (h : IsConformalIFS Φ X V) (e : ι' ≃ ι) :
    IsConformalIFS (Φ ∘ e) X V := by
  obtain ⟨α, hα, hhold⟩ := h.holder_fderiv_V
  obtain ⟨ξ, hξ, hcontr⟩ := h.contraction_lt_one
  obtain ⟨K, hK, hbdp⟩ := h.bdp
  exact
    { countable_index := inferInstance, nonempty_index := inferInstance,
      isCompact_X := h.isCompact_X, isConnected_X := h.isConnected_X,
      nonempty_interior_X := h.nonempty_interior_X, mapsTo_X := fun i ↦ h.mapsTo_X (e i),
      osc_mapsTo := fun i ↦ h.osc_mapsTo (e i),
      osc_pairwise := fun _ _ hij ↦ h.osc_pairwise (e.injective.ne hij),
      cone_pos := h.cone_pos, isOpen_V := h.isOpen_V, isBounded_V := h.isBounded_V,
      isConnected_V := h.isConnected_V, X_subset_V := h.X_subset_V,
      mapsTo_V := fun i ↦ h.mapsTo_V (e i), isOpen_image_V := fun i ↦ h.isOpen_image_V (e i),
      injOn_V := fun i ↦ h.injOn_V (e i), contDiffOn_V := fun i ↦ h.contDiffOn_V (e i),
      holder_fderiv_V := ⟨α, hα, fun i ↦ hhold (e i)⟩,
      conformalAt_V := fun i ↦ h.conformalAt_V (e i),
      contraction_lt_one := ⟨ξ, hξ, fun i ↦ hcontr (e i)⟩,
      bdp := ⟨K, hK, fun w ↦ by simpa [wordMap_comp_equiv] using hbdp (w.map e)⟩ }

private noncomputable def equivFinOrdered {ι : Type*} [Fintype ι]
    (Φ : ι → ℝ → ℝ) (a b : ℝ) : Fin (Fintype.card ι) ≃ ι :=
  let e₀ := (Fintype.equivFin ι).symm
  (Tuple.sort (fun i ↦ sInf (Φ (e₀ i) '' Icc a b))).trans e₀

private lemma ordered_branches_of_equivFinOrdered {ι : Type*} [Fintype ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V) :
    let e := equivFinOrdered Φ a b
    ∀ i : Fin (Fintype.card ι), (hi : i.1 + 1 < Fintype.card ι) →
      sSup ((Φ ∘ e) i '' Icc a b) ≤ sInf ((Φ ∘ e) ⟨i.1 + 1, hi⟩ '' Icc a b) := by
  intro e i hi
  have hne : Nonempty (Fin (Fintype.card ι)) := ⟨i⟩
  let h' := isConformalIFS_reindex h e
  let j : Fin (Fintype.card ι) := ⟨i.1 + 1, hi⟩
  have hij : i ≠ j := fun heq ↦ by have := congrArg Fin.val heq; dsimp [j] at this; omega
  let e₀ := (Fintype.equivFin ι).symm
  let g : Fin (Fintype.card ι) → ℝ := fun k ↦ sInf (Φ (e₀ k) '' Icc a b)
  have hinf_le : sInf ((Φ ∘ e) i '' Icc a b) ≤ sInf ((Φ ∘ e) j '' Icc a b) :=
    Tuple.monotone_sort g (Nat.le_succ i.1)
  have hdisj : Disjoint ((Φ ∘ e) i '' Ioo a b) ((Φ ∘ e) j '' Ioo a b) := by
    rw [← interior_Icc]; exact h'.osc_pairwise hij
  have hi_Ioo : (Φ ∘ e) i '' Ioo a b =
      Ioo (sInf ((Φ ∘ e) i '' Icc a b)) (sSup ((Φ ∘ e) i '' Icc a b)) := by
    rw [← wordMap_singleton (Φ ∘ e) i, wordMap_image_Ioo_eq_Ioo_sInf_sSup h' [i], wordMap_singleton]
  have hj_Ioo : (Φ ∘ e) j '' Ioo a b =
      Ioo (sInf ((Φ ∘ e) j '' Icc a b)) (sSup ((Φ ∘ e) j '' Icc a b)) := by
    rw [← wordMap_singleton (Φ ∘ e) j, wordMap_image_Ioo_eq_Ioo_sInf_sSup h' [j], wordMap_singleton]
  have hj_lt : sInf ((Φ ∘ e) j '' Icc a b) < sSup ((Φ ∘ e) j '' Icc a b) := by
    rw [← wordMap_singleton (Φ ∘ e) j]; exact sInf_lt_sSup_wordMap_image_Icc h' [j]
  by_contra hgt; push Not at hgt
  let lo := sInf ((Φ ∘ e) j '' Icc a b)
  let hi_v := min (sSup ((Φ ∘ e) i '' Icc a b)) (sSup ((Φ ∘ e) j '' Icc a b))
  have hlt_min : lo < hi_v := lt_min hgt hj_lt
  let m : ℝ := (lo + hi_v) / 2
  have hm_lo : lo < m := by dsimp [m]; linarith
  have hm_hi_v : m < hi_v := by dsimp [m]; linarith
  rw [hi_Ioo, hj_Ioo] at hdisj
  exact Set.disjoint_left.mp hdisj
    ⟨hinf_le.trans_lt hm_lo, hm_hi_v.trans_le (min_le_left _ _)⟩
    ⟨hm_lo, hm_hi_v.trans_le (min_le_right _ _)⟩

private def mapOneSidedSeq {ι ι' : Type*} (e : ι' ≃ ι)
    (ω : OneSidedMarkovSpace (FullRel ι')) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨fun n ↦ e (ω.1 n), fun _ ↦ trivial⟩

private lemma mapOneSidedSeq_apply_symm {ι ι' : Type*} (e : ι' ≃ ι)
    (ω : OneSidedMarkovSpace (FullRel ι)) : mapOneSidedSeq e (mapOneSidedSeq e.symm ω) = ω := by
  ext n; simp [mapOneSidedSeq]

private lemma measurable_mapOneSidedSeq {ι ι' : Type*} [MeasurableSpace ι]
    [MeasurableSpace ι'] [MeasurableSingletonClass ι'] [Finite ι'] (e : ι' ≃ ι) :
    Measurable (mapOneSidedSeq e) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun n ↦ ?_)
  have he_meas : Measurable e := fun s _ ↦ by
    rw [← Set.biUnion_of_singleton (e ⁻¹' s)]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ measurableSet_singleton i
  exact he_meas.comp (measurable_val_apply_oneSided (FullRel ι') n)

private lemma codingMap_reindex {ι ι' : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (e : ι' ≃ ι) (h : IsConformalIFS Φ (Icc a b) V) (h' : IsConformalIFS (Φ ∘ e) (Icc a b) V)
    (ω : ℕ → ι') : h'.codingMap ω = h.codingMap (fun n ↦ e (ω n)) := by
  refine (h.existsUnique_mem_iInter_wordMap_seqRestrict (fun n ↦ e (ω n))).unique
    (mem_iInter.mpr fun n ↦ ?_)
    (h.existsUnique_mem_iInter_wordMap_seqRestrict (fun n ↦ e (ω n))).choose_spec.1
  have hseq : seqRestrict (fun k ↦ e (ω k)) n = (seqRestrict ω n).map e := by
    have haux : ∀ m (f : ℕ → ι'), seqRestrict (fun k ↦ e (f k)) m = (seqRestrict f m).map e :=
      fun m ↦ Nat.rec (fun _ ↦ rfl) (fun m ih f ↦ by
        rw [seqRestrict_succ, seqRestrict_succ, List.map_cons]
        exact congrArg (e (f 0) :: ·) (ih (seqShift f))) m
    exact haux n ω
  have hmem := h'.codingMap_mem_wordMap_image ω n
  rwa [wordMap_comp_equiv, ← hseq] at hmem

private lemma oneDimGeometricPotential_reindex {ι ι' : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ}
    {V : Set ℝ} (e : ι' ≃ ι) (h : IsConformalIFS Φ (Icc a b) V)
    (h' : IsConformalIFS (Φ ∘ e) (Icc a b) V) (ω : OneSidedMarkovSpace (FullRel ι')) :
    oneDimGeometricPotential h' ω = oneDimGeometricPotential h (mapOneSidedSeq e ω) := by
  rw [oneDimGeometricPotential_apply, oneDimGeometricPotential_apply]
  congr 3; exact codingMap_reindex e h h' (oneSidedMarkovShift (FullRel ι') ω).1

private lemma isOneSidedHolder_reindex {ι ι' : Type*} {ρ : ℝ}
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ) (e : ι' ≃ ι) :
    IsOneSidedHolder ρ (ψ ∘ mapOneSidedSeq e) := by
  refine ⟨hψ.1, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hψ.2.1; exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB ⟨mapOneSidedSeq e x, rfl⟩⟩
  · obtain ⟨M, hM⟩ := hψ.2.2; refine ⟨M, ?_⟩; rintro _ ⟨n, rfl⟩
    have hvar : oneSidedVar n (ψ ∘ mapOneSidedSeq e) ≤ oneSidedVar n ψ := by
      refine Real.sSup_le ?_ (oneSidedVar_nonneg n ψ)
      rintro _ ⟨x, y, hagr, rfl⟩
      refine le_csSup (⟨2 * oneSidedSupNorm ψ, ?_⟩ :
        BddAbove {r : ℝ | ∃ u v : OneSidedMarkovSpace (FullRel ι),
          OneSidedAgreesUpTo n u v ∧ r = |ψ u - ψ v|})
        ⟨mapOneSidedSeq e x, mapOneSidedSeq e y, fun k hk ↦ congrArg e (hagr k hk), rfl⟩
      rintro _ ⟨u, v, _, rfl⟩
      exact (abs_sub _ _).trans (by
        linarith [abs_apply_le_oneSidedSupNorm hψ u, abs_apply_le_oneSidedSupNorm hψ v])
    exact (div_le_div_of_nonneg_right hvar (pow_nonneg hψ.1.le n)).trans (hM ⟨n, rfl⟩)

private lemma sftTopologicalPressure_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (e : ι' ≃ ι) :
    sftTopologicalPressure (FullRel ι') (ψ ∘ mapOneSidedSeq e) =
      sftTopologicalPressure (FullRel ι) ψ := by
  classical
  have hop : ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι')),
      (sftTransferOp (FullRel ι') (ψ ∘ mapOneSidedSeq e))^[n] (fun _ ↦ 1) x =
        (sftTransferOp (FullRel ι) ψ)^[n] (fun _ ↦ 1) (mapOneSidedSeq e x) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sftTransferOp_def,
        sftTransferOp_def]
      have hterm : ∀ a : ι',
          (if h : FullRel ι' a (x.1 0) then
              Real.exp ((ψ ∘ mapOneSidedSeq e) (oneSidedMarkovCons a x h)) *
                (sftTransferOp (FullRel ι') (ψ ∘ mapOneSidedSeq e))^[m] (fun _ ↦ 1)
                  (oneSidedMarkovCons a x h)
            else 0) =
          (if h : FullRel ι (e a) ((mapOneSidedSeq e x).1 0) then
              Real.exp (ψ (oneSidedMarkovCons (e a) (mapOneSidedSeq e x) h)) *
                (sftTransferOp (FullRel ι) ψ)^[m] (fun _ ↦ 1)
                  (oneSidedMarkovCons (e a) (mapOneSidedSeq e x) h)
            else 0) := fun a ↦ by
        have hcons : mapOneSidedSeq e (oneSidedMarkovCons a x trivial) =
            oneSidedMarkovCons (e a) (mapOneSidedSeq e x) trivial := by ext k; cases k <;> rfl
        simp [ih, hcons]
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
      exact e.sum_comp (fun b ↦ if h : FullRel ι b ((mapOneSidedSeq e x).1 0) then
        Real.exp (ψ (oneSidedMarkovCons b (mapOneSidedSeq e x) h)) *
          (sftTransferOp (FullRel ι) ψ)^[m] (fun _ ↦ 1)
            (oneSidedMarkovCons b (mapOneSidedSeq e x) h) else 0)
  have hpart : ∀ n : ℕ, sftPartitionSum (FullRel ι') (ψ ∘ mapOneSidedSeq e) n =
      sftPartitionSum (FullRel ι) ψ n := fun n ↦ by
    rw [sftPartitionSum_def, sftPartitionSum_def]; congr 1; ext r; simp only [mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨mapOneSidedSeq e x, (hop n x).symm.trans hx⟩,
      fun ⟨y, hy⟩ ↦ ⟨mapOneSidedSeq e.symm y, by rw [hop n, mapOneSidedSeq_apply_symm, hy]⟩⟩
  simp only [sftTopologicalPressure_def, hpart]

private lemma isOneSidedGibbsMeasure_reindex {ι ι' : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace ι'] [MeasurableSingletonClass ι']
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (e : ι' ≃ ι) :
    IsOneSidedGibbsMeasure (FullRel ι') (ψ ∘ mapOneSidedSeq e) 0
      (μ.map (mapOneSidedSeq e.symm)) := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hm_symm : Measurable (mapOneSidedSeq e.symm) := measurable_mapOneSidedSeq e.symm
  have hprob' : IsProbabilityMeasure (μ.map (mapOneSidedSeq e.symm)) :=
    ⟨by rw [Measure.map_apply hm_symm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hcomm : oneSidedMarkovShift (FullRel ι') ∘ mapOneSidedSeq e.symm =
      mapOneSidedSeq e.symm ∘ oneSidedMarkovShift (FullRel ι) := by ext y n; rfl
  have hmp' : MeasurePreserving (oneSidedMarkovShift (FullRel ι'))
      (μ.map (mapOneSidedSeq e.symm)) (μ.map (mapOneSidedSeq e.symm)) := by
    refine ⟨measurable_oneSidedMarkovShift (FullRel ι'), ?_⟩
    rw [Measure.map_map (measurable_oneSidedMarkovShift (FullRel ι')) hm_symm, hcomm,
      ← Measure.map_map hm_symm (measurable_oneSidedMarkovShift (FullRel ι)), hμ.2.1.map_eq]
  obtain ⟨_, _, c₁, hc₁, c₂, hc₂, hb⟩ := hμ
  refine ⟨hprob', hmp', c₁, hc₁, c₂, hc₂, fun n hn x ↦ ?_⟩
  have hpre : mapOneSidedSeq e.symm ⁻¹'
      oneSidedCylinder (FullRel ι') (fun j : Fin n ↦ x.1 j.1) =
      oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ (mapOneSidedSeq e x).1 j.1) := by
    ext y; simp only [mem_preimage, mem_oneSidedCylinder_iff, mapOneSidedSeq]
    exact forall_congr' fun j ↦ e.symm_apply_eq
  have hmeas_eq : (μ.map (mapOneSidedSeq e.symm)).real
      (oneSidedCylinder (FullRel ι') (fun j : Fin n ↦ x.1 j.1)) =
      μ.real (oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ (mapOneSidedSeq e x).1 j.1)) := by
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply hm_symm (measurableSet_oneSidedCylinder _ _), hpre]
  have hbirk : birkhoffSum (oneSidedMarkovShift (FullRel ι')) (ψ ∘ mapOneSidedSeq e) n x =
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n (mapOneSidedSeq e x) := by
    rw [birkhoffSum, birkhoffSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hshift : mapOneSidedSeq e ((oneSidedMarkovShift (FullRel ι'))^[k] x) =
        (oneSidedMarkovShift (FullRel ι))^[k] (mapOneSidedSeq e x) := by
      ext m; simp [mapOneSidedSeq, oneSidedMarkovShift_iterate_val_apply]
    simp [hshift]
  rw [hmeas_eq, hbirk]; exact hb n hn (mapOneSidedSeq e x)

private lemma not_isFullShiftCohomologous_reindex {ι ι' : Type*}
    {ψ φ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hnot : ¬ IsFullShiftCohomologous ψ φ) (e : ι' ≃ ι) :
    ¬ IsFullShiftCohomologous (ψ ∘ mapOneSidedSeq e) (φ ∘ mapOneSidedSeq e) := by
  rintro ⟨η', ⟨B, hB⟩, hη'⟩
  refine hnot ⟨η' ∘ mapOneSidedSeq e.symm, ⟨B, fun y ↦ hB _⟩, fun y ↦ ?_⟩
  have h0 := hη' (mapOneSidedSeq e.symm y)
  have hshift : oneSidedMarkovShift (FullRel ι') (mapOneSidedSeq e.symm y) =
      mapOneSidedSeq e.symm (oneSidedMarkovShift (FullRel ι) y) := by ext n; rfl
  simp only [Pi.sub_apply, Function.comp_apply, mapOneSidedSeq_apply_symm, hshift] at h0 ⊢
  exact h0

end AlphabetReindex

/-! ### Section 2: Periodic-Word Exponential Bounds and Ordered `Fin N` Contradiction -/

section OrderedNoPositiveDerivative

private lemma seqRestrict_getElem_eq {α : Type*} (f : ℕ → α) (n : ℕ) :
    ∀ (j : ℕ) (hj : j < (seqRestrict f n).length), (seqRestrict f n)[j]'hj = f j := by
  induction n generalizing f with
  | zero => intro _ hj; simp at hj
  | succ k ih =>
    intro j hj; cases j with
    | zero => rfl
    | succ m =>
      simpa [seqRestrict_succ, seqShift_apply] using ih (seqShift f) m (Nat.lt_of_succ_lt_succ hj)

private lemma cylinder_seqRestrict_eq {ι : Type*} (ω₀ : ℕ → ι) (n : ℕ) :
    oneSidedCylinder (FullRel ι) (wordToFin (seqRestrict ω₀ n)) =
      oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ ω₀ j.1) := by
  ext y; simp only [mem_oneSidedCylinder_iff]; constructor
  · intro hy j
    have hlen : j.1 < (seqRestrict ω₀ n).length := by rw [length_seqRestrict]; exact j.2
    exact (hy ⟨j.1, hlen⟩).trans (seqRestrict_getElem_eq ω₀ n j.1 hlen)
  · intro hy j
    exact (hy ⟨j.1, Nat.lt_of_lt_of_eq j.2 (length_seqRestrict ω₀ n)⟩).trans
      (seqRestrict_getElem_eq ω₀ n j.1 j.2).symm

private lemma birkhoffSum_periodicSeq_shift {ι : Type*}
    (f : OneSidedMarkovSpace (FullRel ι) → ℝ) {l : ℕ} (hl : 0 < l) (w : Fin l → ι) (j₀ : ℕ) :
    birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l
        ((oneSidedMarkovShift (FullRel ι))^[j₀] (periodicSeq hl w)) =
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l (periodicSeq hl w) := by
  let σ := oneSidedMarkovShift (FullRel ι); let x := periodicSeq hl w
  have h1 := birkhoffSum_add_right_apply (f := σ) f l j₀ x
  have h2 := birkhoffSum_add_right_apply (f := σ) f j₀ l x
  rw [(isPeriodicPt_periodicSeq hl w).eq] at h1; rw [Nat.add_comm] at h2; linarith

private lemma periodicOneSidedSeq_ofFn_eq_periodicSeq {ι : Type*} {l : ℕ} (hl : 0 < l)
    (w : Fin l → ι) :
    periodicOneSidedSeq (by simpa using hl : 0 < (List.ofFn w).length) = periodicSeq hl w := by
  ext n; simp

private lemma periodicOneSidedSeq_append_self {ι : Type*} (u : Word ι) (hu : 0 < u.length) :
    periodicOneSidedSeq (by simp; omega : 0 < (u ++ u).length) = periodicOneSidedSeq hu := by
  ext n; simp only [periodicOneSidedSeq_val_apply, List.length_append]
  have hmod : n % (u.length + u.length) % u.length = n % u.length := by
    rw [← two_mul u.length, Nat.mod_mul_left_mod]
  by_cases hlt : n % (u.length + u.length) < u.length
  · rw [List.getElem_append_left hlt]; congr 1; exact (Nat.mod_eq_of_lt hlt).symm.trans hmod
  · rw [List.getElem_append_right (by omega)]; congr 1
    have hlt2 : n % (u.length + u.length) - u.length < u.length := by
      have := Nat.mod_lt n (by omega : 0 < u.length + u.length); omega
    have hsub : n % (u.length + u.length) = (n % (u.length + u.length) - u.length) + u.length := by
      omega
    have hm2 : n % (u.length + u.length) % u.length = n % (u.length + u.length) - u.length := by
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    exact hm2.symm.trans hmod

private def repeatWord {α : Type*} (τ : Word α) : ℕ → Word α
  | 0 => []
  | m + 1 => repeatWord τ m ++ τ

private lemma length_repeatWord {α : Type*} (τ : Word α) (m : ℕ) :
    (repeatWord τ m).length = m * τ.length := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => simp [repeatWord, ih, Nat.succ_mul]

private lemma repeatWord_three_prefix {α : Type*} (τ : Word α) {m : ℕ} (hm : 3 ≤ m) :
    (τ ++ τ ++ τ) <+: repeatWord τ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
  induction d with
  | zero => simp [repeatWord, List.append_assoc]
  | succ d ih =>
    rw [show 3 + (d + 1) = (3 + d) + 1 by omega, repeatWord]
    exact ih.trans (List.prefix_append _ _)

private def prependWordOneSided {ι : Type*} (w : Word ι)
    (y : OneSidedMarkovSpace (FullRel ι)) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨seqAppendWord w y.1, fun _ ↦ trivial⟩

private lemma seqAppendWord_lt {ι : Type*} (u : Word ι) (f : ℕ → ι) (i : ℕ) (hi : i < u.length) :
    seqAppendWord u f i = u[i]'hi := by
  induction u generalizing f i with
  | nil => simp at hi
  | cons a u ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [seqAppendWord_cons, seqPrepend_succ]; exact ih f j (Nat.lt_of_succ_lt_succ hi)

private lemma seqAppendWord_add_len {ι : Type*} (u : Word ι) (f : ℕ → ι) (j : ℕ) :
    seqAppendWord u f (j + u.length) = f j := by
  induction u generalizing f j with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_succ, seqAppendWord_cons, seqPrepend_succ]
    exact ih f j

private lemma prependWordOneSided_mem_cylinder {ι : Type*} (w : Word ι)
    (y : OneSidedMarkovSpace (FullRel ι)) :
    prependWordOneSided w y ∈ oneSidedCylinder (FullRel ι) (wordToFin w) := fun j ↦
  seqAppendWord_lt w y.1 j.1 j.2

private lemma prependWordOneSided_repeatWord_periodic {ι : Type*} {τ : Word ι} (hτ : 0 < τ.length)
    (m : ℕ) :
    prependWordOneSided (repeatWord τ m) (periodicOneSidedSeq hτ) = periodicOneSidedSeq hτ := by
  have hper1 : prependWordOneSided τ (periodicOneSidedSeq hτ) = periodicOneSidedSeq hτ := by
    ext n; dsimp [prependWordOneSided]
    by_cases hlt : n < τ.length
    · rw [seqAppendWord_lt τ _ n hlt]; simp [Nat.mod_eq_of_lt hlt]
    · have hsub : n = (n - τ.length) + τ.length := by omega
      have hmod : (n - τ.length) % τ.length = n % τ.length := by
        conv_rhs => rw [hsub, Nat.add_mod_right]
      conv_lhs => rw [hsub]
      rw [seqAppendWord_add_len]; simp [hmod]
  induction m with
  | zero => rfl
  | succ m ih =>
    ext n; dsimp [prependWordOneSided]
    rw [repeatWord, seqAppendWord_append, show seqAppendWord τ (periodicOneSidedSeq hτ).1 =
      (periodicOneSidedSeq hτ).1 from congrArg Subtype.val hper1]
    exact congrArg (fun z : OneSidedMarkovSpace (FullRel ι) ↦ z.1 n) ih

private lemma oneSidedAgreesUpTo_of_prefix {ι : Type*} {u w : Word ι} (hp : u <+: w)
    {x y : OneSidedMarkovSpace (FullRel ι)}
    (hx : x ∈ oneSidedCylinder (FullRel ι) (wordToFin w))
    (hy : y ∈ oneSidedCylinder (FullRel ι) (wordToFin u)) :
    OneSidedAgreesUpTo u.length x y := fun k hk ↦ by
  rcases hp with ⟨v, rfl⟩
  have hxk := hx ⟨k, by rw [List.length_append]; omega⟩
  simp only [wordToFin_apply, List.getElem_append_left hk] at hxk
  exact hxk.trans (hy ⟨k, hk⟩).symm

private lemma odd_pow_add_one_sub_bounds {k : ℕ} (hk : Odd k) :
    ∃ b₁ > 0, ∃ b₂ > 0, ∀ u : ℝ, 1 ≤ u →
      b₁ * u ^ (k - 1) ≤ u ^ k + (1 - u) ^ k ∧
      u ^ k + (1 - u) ^ k ≤ b₂ * u ^ (k - 1) ∧
      u ^ k - (1 - u) ^ k ≤ 2 * u ^ k := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hbd⟩ := Real.exists_bounds_add_one_sub_pow_div_pow_sub_one hk
  refine ⟨b₁, hb₁, b₂, hb₂, fun u hu ↦ ⟨(hbd u hu).1, (hbd u hu).2, ?_⟩⟩
  have hpow : (1 - u) ^ k = -((u - 1) ^ k) := by rw [← neg_sub u 1, hk.neg_pow]
  have hle : (u - 1) ^ k ≤ u ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  rw [hpow]; linarith

private lemma eq_of_two_sided_exp_bounds {a b C₁ C₂ M₁ M₂ : ℝ} (hC₁ : 0 < C₁) (hM₁ : 0 < M₁)
    (h1 : ∀ m : ℕ, 3 ≤ m → C₁ * Real.exp ((m : ℝ) * a) ≤ M₂ * Real.exp ((m : ℝ) * b))
    (h2 : ∀ m : ℕ, 3 ≤ m → M₁ * Real.exp ((m : ℝ) * b) ≤ C₂ * Real.exp ((m : ℝ) * a)) :
    a = b := by
  have hstep : ∀ x y P Q : ℝ, 0 < P →
      (∀ m : ℕ, 3 ≤ m → P * Real.exp ((m : ℝ) * x) ≤ Q * Real.exp ((m : ℝ) * y)) → x ≤ y := by
    intro x y P Q hP hPQ; by_contra hgt; push Not at hgt
    have hd : 0 < x - y := sub_pos.mpr hgt
    let K : ℝ := max (Q / P) 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Real.log K / (x - y))
    let m : ℕ := max m₀ 3
    have hlt := hm₀.trans_le (Nat.cast_le.mpr (le_max_left m₀ 3))
    have hexp_gt : Q / P < Real.exp ((m : ℝ) * (x - y)) :=
      (le_max_left _ _).trans_lt <| (Real.exp_log hK).symm.trans_lt <|
        Real.exp_lt_exp.mpr ((div_lt_iff₀ hd).mp hlt)
    have h_ineq := hPQ m (le_max_right _ _)
    have hexp_le : Real.exp ((m : ℝ) * (x - y)) ≤ Q / P := by
      rw [mul_sub, Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) hP]; linarith
    linarith
  exact le_antisymm (hstep a b C₁ M₂ hC₁ h1) (hstep b a M₁ C₂ hM₁ h2)

private lemma tendsto_cyl_secant_bounds {ι : Type*} {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ}
    (h : IsConformalIFS Φ (Icc a b) V) (F : StieltjesFunction ℝ) {k : ℕ} (hk : Odd k)
    {x L : ℝ} (hL : 0 < L)
    (hT : Tendsto (fun y ↦ (F y - F x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L))
    (ω₀ : ℕ → ι) (hω₀ : h.codingMap ω₀ = x) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁,
      let wn := seqRestrict ω₀ n
      let sn := min (wordMap Φ wn a) (wordMap Φ wn b)
      let tn := max (wordMap Φ wn a) (wordMap Φ wn b)
      2 * (1 / 2 : ℝ) ^ k * (L / 2) ≤ (F tn - F sn) / (tn - sn) ^ k ∧
      (F tn - F sn) / (tn - sn) ^ k ≤ 2 * L := by
  have hk_pos : 0 < k := hk.pos
  obtain ⟨C_d, _, ξ_d, hξ_d, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  have hCpow0 : Tendsto (fun n : ℕ ↦ C_d * ξ_d ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ_d.1.le hξ_d.2)
  obtain ⟨δ₀, hδ₀, hδ₀_bds⟩ := Metric.tendsto_nhdsWithin_nhds.mp hT (L / 2) (half_pos hL)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hCpow0.eventually (gt_mem_nhds hδ₀))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  dsimp only
  let wn := seqRestrict ω₀ n
  let sn := min (wordMap Φ wn a) (wordMap Φ wn b)
  let tn := max (wordMap Φ wn a) (wordMap Φ wn b)
  have hst_lt : sn < tn := min_lt_max.mpr (h.wordMap_endpoints_ne wn)
  have hdiam_eq : tn - sn = diam (wordMap Φ wn '' Icc a b) := by
    rw [h.wordMap_image_Icc_eq_Icc wn, Real.diam_Icc hst_lt.le]
  have hdiam_lt : tn - sn < δ₀ := by
    rw [hdiam_eq]; have hpow := hdiam_pow wn; rw [length_seqRestrict] at hpow
    exact hpow.trans_lt (hN₁ n hn)
  have hx_mem : x ∈ Icc sn tn := by
    rw [← hω₀, ← h.wordMap_image_Icc_eq_Icc wn]; exact h.codingMap_mem_wordMap_image ω₀ n
  have hcomb := Real.sub_div_pow_eq_convex_combo F hk hst_lt.ne x
  let rn : ℝ := (tn - x) / (tn - sn)
  have hrn0 : 0 ≤ rn := div_nonneg (sub_nonneg.mpr hx_mem.2) (sub_pos.mpr hst_lt).le
  have hrn1 : rn ≤ 1 := (div_le_one (sub_pos.mpr hst_lt)).mpr (by linarith [hx_mem.1])
  have h1rn : (x - sn) / (tn - sn) = 1 - rn := by
    dsimp [rn]; field_simp [(sub_pos.mpr hst_lt).ne']; ring
  rw [h1rn] at hcomb
  have hterm1 : rn ^ k * (L / 2) ≤ rn ^ k * ((F tn - F x) / (tn - x) ^ k) ∧
      rn ^ k * ((F tn - F x) / (tn - x) ^ k) ≤ rn ^ k * (2 * L) := by
    by_cases htx : tn = x
    · subst htx; simp [rn, hk_pos.ne']
    · have hdist : dist tn x < δ₀ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hx_mem.2 (Ne.symm htx)))]
        linarith [hx_mem.1]
      have hq := abs_lt.mp (Real.dist_eq _ L ▸ hδ₀_bds htx hdist)
      exact ⟨mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hrn0 k),
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hrn0 k)⟩
  have hterm2 : (1 - rn) ^ k * (L / 2) ≤ (1 - rn) ^ k * ((F sn - F x) / (sn - x) ^ k) ∧
      (1 - rn) ^ k * ((F sn - F x) / (sn - x) ^ k) ≤ (1 - rn) ^ k * (2 * L) := by
    by_cases hsx : sn = x
    · subst hsx
      have h10 : 1 - rn = 0 := by dsimp [rn]; rw [div_self (sub_pos.mpr hst_lt).ne', sub_self]
      simp [h10, hk_pos.ne']
    · have hdist : dist sn x < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hx_mem.1 hsx))]
        linarith [hx_mem.2]
      have hq := abs_lt.mp (Real.dist_eq _ L ▸ hδ₀_bds hsx hdist)
      exact ⟨mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (sub_nonneg.mpr hrn1) k),
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (sub_nonneg.mpr hrn1) k)⟩
  constructor
  · calc 2 * (1 / 2 : ℝ) ^ k * (L / 2)
        ≤ (rn ^ k + (1 - rn) ^ k) * (L / 2) :=
          mul_le_mul_of_nonneg_right (Real.two_mul_half_pow_le_add_one_sub_pow k rn)
            (half_pos hL).le
      _ ≤ (F tn - F sn) / (tn - sn) ^ k := by linarith [hterm1.1, hterm2.1, hcomb]
  · calc (F tn - F sn) / (tn - sn) ^ k
        ≤ (rn ^ k + (1 - rn) ^ k) * (2 * L) := by linarith [hterm1.2, hterm2.2, hcomb]
      _ ≤ 1 * (2 * L) :=
          mul_le_mul_of_nonneg_right (Real.add_one_sub_pow_le_one hk_pos hrn0 hrn1) (by positivity)
      _ = 2 * L := one_mul _

private lemma secant_linear_bounds_of_unm {F : ℝ → ℝ} {k : ℕ} (hk : Odd k)
    {x L b₁ b₂ εm um_bd : ℝ} (hL : 0 < L) (hb₁ : 0 < b₁) (hεm : εm = (1 / 4) * L * b₁ / um_bd)
    {snm tnm : ℝ} (hst_nm : snm < tnm) (hx_not : x < snm ∨ tnm < x)
    (hb_odd : ∀ u : ℝ, 1 ≤ u → b₁ * u ^ (k - 1) ≤ u ^ k + (1 - u) ^ k ∧
      u ^ k + (1 - u) ^ k ≤ b₂ * u ^ (k - 1) ∧ u ^ k - (1 - u) ^ k ≤ 2 * u ^ k)
    (hunm_bd : max ((tnm - x) / (tnm - snm)) (1 - (tnm - x) / (tnm - snm)) ≤ um_bd)
    (hQt : |(F tnm - F x) / (tnm - x) ^ k - L| < εm)
    (hQs : |(F snm - F x) / (snm - x) ^ k - L| < εm) :
    let unm := max ((tnm - x) / (tnm - snm)) (1 - (tnm - x) / (tnm - snm))
    (1 / 2) * L * (unm ^ k + (1 - unm) ^ k) ≤ (F tnm - F snm) / (tnm - snm) ^ k ∧
    (F tnm - F snm) / (tnm - snm) ^ k ≤ (3 / 2) * L * (unm ^ k + (1 - unm) ^ k) := by
  intro unm
  have hk_pos : 0 < k := hk.pos
  let rnm : ℝ := (tnm - x) / (tnm - snm)
  have hu1 : 1 ≤ unm := by
    rcases hx_not with hx_lt | hx_gt
    · exact (le_max_left _ _).trans' ((one_lt_div (sub_pos.mpr hst_nm)).mpr (by linarith)).le
    · have : rnm < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hst_nm)
      exact (le_max_right _ _).trans' (by linarith)
  have hu_pos : 0 < unm := zero_lt_one.trans_le hu1
  have hum_bd_pos : 0 < um_bd := hu_pos.trans_le hunm_bd
  have hεm_pos : 0 < εm := by rw [hεm]; positivity
  have hcomb := Real.sub_div_pow_eq_convex_combo F hk hst_nm.ne x
  have h1rnm : (x - snm) / (tnm - snm) = 1 - rnm := by
    dsimp [rnm]; field_simp [(sub_pos.mpr hst_nm).ne']; ring
  rw [h1rnm] at hcomb
  let Qt := (F tnm - F x) / (tnm - x) ^ k; let Qs := (F snm - F x) / (snm - x) ^ k
  let Q₁ := if rnm ≥ 1 - rnm then Qt else Qs; let Q₂ := if rnm ≥ 1 - rnm then Qs else Qt
  have hQ₁ : |Q₁ - L| < εm := by dsimp [Q₁]; split_ifs <;> assumption
  have hQ₂ : |Q₂ - L| < εm := by dsimp [Q₂]; split_ifs <;> assumption
  have hlin : rnm ^ k * Qt + (1 - rnm) ^ k * Qs = unm ^ k * Q₁ + (1 - unm) ^ k * Q₂ := by
    rcases le_or_gt (1 - rnm) rnm with hge | hlt
    · have hunm_eq : unm = rnm := max_eq_left hge; simp only [Q₁, Q₂, hge, ↓reduceIte, hunm_eq]
    · have hunm_eq : unm = 1 - rnm := max_eq_right hlt.le
      have hnot : ¬ (1 - rnm ≤ rnm) := not_le.mpr hlt
      simp only [Q₁, Q₂, hnot, ↓reduceIte, hunm_eq]; ring
  have h1u_pow_nonneg : 0 ≤ -(1 - unm) ^ k := by
    rw [← neg_sub unm 1, hk.neg_pow, neg_neg]; exact pow_nonneg (by linarith) k
  have hodd_u := hb_odd unm hu1
  have hε_bound : εm * (unm ^ k - (1 - unm) ^ k) ≤ (1 / 2) * L * (unm ^ k + (1 - unm) ^ k) := by
    have h1 : εm * (unm ^ k - (1 - unm) ^ k) ≤ εm * (2 * unm ^ k) :=
      mul_le_mul_of_nonneg_left hodd_u.2.2 hεm_pos.le
    have h2 : εm * (2 * unm ^ k) ≤ ((1 / 4) * L * b₁ / unm) * (2 * unm ^ k) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hεm]; exact div_le_div_of_nonneg_left (by positivity) hu_pos hunm_bd
    have huk : unm ^ k = unm * unm ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    have h3 : ((1 / 4) * L * b₁ / unm) * (2 * unm ^ k) = (1 / 2) * L * (b₁ * unm ^ (k - 1)) := by
      rw [huk]; field_simp [hu_pos.ne']; ring
    have h4 : (1 / 2) * L * (b₁ * unm ^ (k - 1)) ≤ (1 / 2) * L * (unm ^ k + (1 - unm) ^ k) :=
      mul_le_mul_of_nonneg_left hodd_u.1 (by positivity)
    linarith
  have hQ₁_bds := abs_lt.mp hQ₁; have hQ₂_bds := abs_lt.mp hQ₂
  rw [hcomb, hlin]
  constructor
  · have h1 : unm ^ k * (L - εm) ≤ unm ^ k * Q₁ :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hu_pos.le k)
    have h2 : (-(1 - unm) ^ k) * Q₂ ≤ (-(1 - unm) ^ k) * (L + εm) :=
      mul_le_mul_of_nonneg_left (by linarith) h1u_pow_nonneg
    linarith
  · have h1 : unm ^ k * Q₁ ≤ unm ^ k * (L + εm) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hu_pos.le k)
    have h2 : (-(1 - unm) ^ k) * (L - εm) ≤ (-(1 - unm) ^ k) * Q₂ :=
      mul_le_mul_of_nonneg_left (by linarith) h1u_pow_nonneg
    linarith

private lemma geometric_unm_bounds_for_m {N : ℕ}
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {x : ℝ} {ω₀ : ℕ → Fin N} (hω₀ : h.codingMap ω₀ = x)
    {τ : Word (Fin N)} (hτ_len : 3 ≤ τ.length)
    {Cφ Dφ ρφ : ℝ} (hCφ : 1 ≤ Cφ) (hρφ : ρφ ∈ Ioo (0 : ℝ) 1)
    (hφ_hol : IsOneSidedHolder ρφ (oneDimGeometricPotential h))
    (hDφ_eq : Dφ = oneSidedHolderSeminorm ρφ (oneDimGeometricPotential h) * (ρφ / (1 - ρφ)))
    (hdiam_bds : ∀ (w : Word (Fin N)) (z : OneSidedMarkovSpace (FullRel (Fin N))),
      z ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin w) →
        Cφ⁻¹ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N)))
          (oneDimGeometricPotential h) w.length z) ≤ diam (wordMap Φ w '' Icc a b) ∧
        diam (wordMap Φ w '' Icc a b) ≤ Cφ * Real.exp (birkhoffSum
          (oneSidedMarkovShift (FullRel (Fin N))) (oneDimGeometricPotential h) w.length z))
    {n m : ℕ} (hm3 : 3 ≤ m) {w_sep : Word (Fin N)}
    (hw_sep_len : w_sep.length = n + 3 * τ.length)
    (hw_sep_pref : seqRestrict ω₀ n <+: w_sep)
    (hsep_cases : (sSup (wordMap Φ (seqRestrict ω₀ n ++ τ ++ τ ++ τ) '' Icc a b) ≤
        sInf (wordMap Φ w_sep '' Icc a b) ∧ sSup (wordMap Φ w_sep '' Icc a b) ≤ h.codingMap ω₀) ∨
      (h.codingMap ω₀ ≤ sInf (wordMap Φ w_sep '' Icc a b) ∧
        sSup (wordMap Φ w_sep '' Icc a b) ≤
          sInf (wordMap Φ (seqRestrict ω₀ n ++ τ ++ τ ++ τ) '' Icc a b))) :
    let φ := oneDimGeometricPotential h
    let σ := oneSidedMarkovShift (FullRel (Fin N))
    let ℓ := τ.length
    let τbar := periodicOneSidedSeq (by omega : 0 < τ.length)
    let Sφ := birkhoffSum σ φ ℓ τbar
    let ω : OneSidedMarkovSpace (FullRel (Fin N)) := ⟨ω₀, fun _ ↦ trivial⟩
    let wn := seqRestrict ω₀ n
    let wnm := wn ++ repeatWord τ m
    let sn := min (wordMap Φ wn a) (wordMap Φ wn b)
    let tn := max (wordMap Φ wn a) (wordMap Φ wn b)
    let snm := min (wordMap Φ wnm a) (wordMap Φ wnm b)
    let tnm := max (wordMap Φ wnm a) (wordMap Φ wnm b)
    let rnm := (tnm - x) / (tnm - snm)
    let unm := max rnm (1 - rnm)
    let U₁ := Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) * (Cφ * Real.exp Dφ)⁻¹
    let U₂ := Cφ * (Cφ⁻¹ * Real.exp (-Dφ))⁻¹
    sn < tn ∧ snm < tnm ∧ Icc snm tnm ⊆ Icc sn tn ∧ x ∈ Icc sn tn ∧ (x < snm ∨ tnm < x) ∧
    1 ≤ unm ∧ Cφ⁻¹ * Real.exp (birkhoffSum σ φ n ω) ≤ tn - sn ∧
    tn - sn ≤ Cφ * Real.exp (birkhoffSum σ φ n ω) ∧
    Cφ⁻¹ * Real.exp (-Dφ) * Real.exp (birkhoffSum σ φ n ω) * Real.exp ((m : ℝ) * Sφ) ≤ tnm - snm ∧
    tnm - snm ≤ Cφ * Real.exp Dφ * Real.exp (birkhoffSum σ φ n ω) * Real.exp ((m : ℝ) * Sφ) ∧
    U₁ * Real.exp (-((m : ℝ) * Sφ)) ≤ unm ∧ unm ≤ U₂ * Real.exp (-((m : ℝ) * Sφ)) := by
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel (Fin N))
  let ℓ := τ.length; have hτ_pos : 0 < τ.length := by omega
  let τbar := periodicOneSidedSeq hτ_pos
  let Sφ := birkhoffSum σ φ ℓ τbar
  have hCφ_pos : 0 < Cφ := zero_lt_one.trans_le hCφ
  let ω : OneSidedMarkovSpace (FullRel (Fin N)) := ⟨ω₀, fun _ ↦ trivial⟩
  let wn := seqRestrict ω₀ n; let wnm := wn ++ repeatWord τ m
  have hwn_len : wn.length = n := length_seqRestrict ω₀ n
  have hwnm_len : wnm.length = n + m * ℓ := by simp [wnm, hwn_len, length_repeatWord, ℓ]
  let sn := min (wordMap Φ wn a) (wordMap Φ wn b)
  let tn := max (wordMap Φ wn a) (wordMap Φ wn b)
  let snm := min (wordMap Φ wnm a) (wordMap Φ wnm b)
  let tnm := max (wordMap Φ wnm a) (wordMap Φ wnm b)
  have hst_n_lt : sn < tn := min_lt_max.mpr (h.wordMap_endpoints_ne wn)
  have hst_nm_lt : snm < tnm := min_lt_max.mpr (h.wordMap_endpoints_ne wnm)
  have hdiam_n_eq : tn - sn = diam (wordMap Φ wn '' Icc a b) := by
    rw [h.wordMap_image_Icc_eq_Icc wn, Real.diam_Icc hst_n_lt.le]
  have hdiam_nm_eq : tnm - snm = diam (wordMap Φ wnm '' Icc a b) := by
    rw [h.wordMap_image_Icc_eq_Icc wnm, Real.diam_Icc hst_nm_lt.le]
  have hsub_n : Icc snm tnm ⊆ Icc sn tn := by
    rw [← h.wordMap_image_Icc_eq_Icc wnm, ← h.wordMap_image_Icc_eq_Icc wn, wordMap_append,
      image_comp]
    exact image_mono (h.wordMap_mapsTo_X _).image_subset
  have hsub_3 : Icc snm tnm ⊆ wordMap Φ (wn ++ τ ++ τ ++ τ) '' Icc a b := by
    rcases repeatWord_three_prefix τ hm3 with ⟨rest, hrest⟩
    rw [← h.wordMap_image_Icc_eq_Icc wnm, show wnm = (wn ++ τ ++ τ ++ τ) ++ rest by
      dsimp [wnm]; rw [← hrest]; simp [List.append_assoc], wordMap_append, image_comp]
    exact image_mono (h.wordMap_mapsTo_X _).image_subset
  have hsub_3_inf : sInf (wordMap Φ (wn ++ τ ++ τ ++ τ) '' Icc a b) ≤ snm :=
    csInf_le (h.isCompact_wordMap_image_X _).bddBelow (hsub_3 (left_mem_Icc.mpr hst_nm_lt.le))
  have hsub_3_sup : tnm ≤ sSup (wordMap Φ (wn ++ τ ++ τ ++ τ) '' Icc a b) :=
    le_csSup (h.isCompact_wordMap_image_X _).bddAbove (hsub_3 (right_mem_Icc.mpr hst_nm_lt.le))
  have hsep_inf_lt_sup : sInf (wordMap Φ w_sep '' Icc a b) < sSup (wordMap Φ w_sep '' Icc a b) :=
    sInf_lt_sSup_wordMap_image_Icc h w_sep
  let z_sep := prependWordOneSided w_sep τbar
  let z_nm := prependWordOneSided wnm τbar
  have hz_sep : z_sep ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin w_sep) :=
    prependWordOneSided_mem_cylinder w_sep τbar
  have hz_nm : z_nm ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin wnm) :=
    prependWordOneSided_mem_cylinder wnm τbar
  have hz_ω : ω ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin wn) := fun j ↦
    (seqRestrict_getElem_eq ω₀ n j.1 j.2).symm
  have hagr_nm : OneSidedAgreesUpTo n z_nm ω := by
    rw [← hwn_len]; exact oneSidedAgreesUpTo_of_prefix (List.prefix_append _ _) hz_nm hz_ω
  have hSφ_nm_diff : |birkhoffSum σ φ n z_nm - birkhoffSum σ φ n ω| ≤ Dφ := by
    rw [hDφ_eq]; exact abs_birkhoffSum_sub_le_of_agrees hρφ.1 hρφ.2 hφ_hol hagr_nm
  have hsh_nm : σ^[n] z_nm = τbar := by
    have h1 : σ^[wn.length] (prependWordOneSided wnm τbar) =
        prependWordOneSided (repeatWord τ m) τbar := by
      ext j
      simp only [σ, oneSidedMarkovShift_iterate_val_apply, prependWordOneSided]
      rw [seqAppendWord_append, seqAppendWord_add_len]
    rw [hwn_len] at h1
    exact h1.trans (prependWordOneSided_repeatWord_periodic hτ_pos m)
  have hSφ_nm_eq : birkhoffSum σ φ wnm.length z_nm = birkhoffSum σ φ n z_nm + (m : ℝ) * Sφ := by
    rw [hwnm_len, birkhoffSum_add_right_apply, hsh_nm, show m * ℓ = m * τ.length from rfl]
    simpa [nsmul_eq_mul, Sφ, ℓ] using
      birkhoffSum_mul_of_isPeriodicPt φ (isPeriodicPt_periodicOneSidedSeq hτ_pos) m
  have hd_nm_hi : tnm - snm ≤ Cφ * Real.exp Dφ * Real.exp (birkhoffSum σ φ n ω) *
      Real.exp ((m : ℝ) * Sφ) := by
    rw [hdiam_nm_eq]
    have h1 := (hdiam_bds wnm z_nm hz_nm).2
    rw [hSφ_nm_eq, Real.exp_add] at h1
    have h2 : Real.exp (birkhoffSum σ φ n z_nm) ≤ Real.exp Dφ * Real.exp (birkhoffSum σ φ n ω) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hSφ_nm_diff).2])
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos ((m : ℝ) * Sφ)).le) hCφ_pos.le
    linarith
  have hd_nm_lo : Cφ⁻¹ * Real.exp (-Dφ) * Real.exp (birkhoffSum σ φ n ω) *
      Real.exp ((m : ℝ) * Sφ) ≤ tnm - snm := by
    rw [hdiam_nm_eq]
    have h1 := (hdiam_bds wnm z_nm hz_nm).1
    rw [hSφ_nm_eq, Real.exp_add] at h1
    have h2 : Real.exp (-Dφ) * Real.exp (birkhoffSum σ φ n ω) ≤
        Real.exp (birkhoffSum σ φ n z_nm) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hSφ_nm_diff).1])
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos ((m : ℝ) * Sφ)).le) (by positivity : (0 : ℝ) ≤
        Cφ⁻¹)
    linarith
  have hd_n_lo : Cφ⁻¹ * Real.exp (birkhoffSum σ φ n ω) ≤ tn - sn := by
    rw [hdiam_n_eq]; simpa [hwn_len] using (hdiam_bds wn ω hz_ω).1
  have hd_n_hi : tn - sn ≤ Cφ * Real.exp (birkhoffSum σ φ n ω) := by
    rw [hdiam_n_eq]; simpa [hwn_len] using (hdiam_bds wn ω hz_ω).2
  have hdiam_sep_eq : diam (wordMap Φ w_sep '' Icc a b) =
      sSup (wordMap Φ w_sep '' Icc a b) - sInf (wordMap Φ w_sep '' Icc a b) := by
    have himg := wordMap_image_Icc_eq_Icc_sInf_sSup h w_sep
    have hlen := Real.diam_Icc hsep_inf_lt_sup.le
    rwa [← himg] at hlen
  have hx_mem_n : x ∈ Icc sn tn := by
    rw [← hω₀, ← h.wordMap_image_Icc_eq_Icc wn]; exact h.codingMap_mem_wordMap_image ω₀ n
  let rnm : ℝ := (tnm - x) / (tnm - snm)
  let unm : ℝ := max rnm (1 - rnm)
  have hx_not : x < snm ∨ tnm < x := by
    rw [hω₀] at hsep_cases
    rcases hsep_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (lt_of_le_of_lt (hsub_3_sup.trans h1) (hsep_inf_lt_sup.trans_le h2))
    · exact Or.inl (lt_of_le_of_lt h1 (hsep_inf_lt_sup.trans_le (h2.trans hsub_3_inf)))
  have hsep_le_prod : diam (wordMap Φ w_sep '' Icc a b) ≤ unm * (tnm - snm) := by
    rw [hdiam_sep_eq]; rw [hω₀] at hsep_cases
    rcases hsep_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hprod : (1 - rnm) * (tnm - snm) = x - snm := by
        dsimp [rnm]; field_simp [(sub_pos.mpr hst_nm_lt).ne']; ring
      have hle : x - snm ≤ unm * (tnm - snm) :=
        hprod ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_pos.mpr hst_nm_lt).le
      linarith [hsub_3_sup]
    · have hprod : rnm * (tnm - snm) = tnm - x := div_mul_cancel₀ _ (sub_pos.mpr hst_nm_lt).ne'
      have hle : tnm - x ≤ unm * (tnm - snm) :=
        hprod ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_pos.mpr hst_nm_lt).le
      linarith [hsub_3_inf]
  have hprod_le_n : unm * (tnm - snm) ≤ tn - sn := by
    rcases hx_not with hx_lt | hx_gt
    · have hr_gt : 1 < rnm := (one_lt_div (sub_pos.mpr hst_nm_lt)).mpr (by linarith)
      have hmax : unm = rnm := max_eq_left (by linarith)
      rw [hmax, div_mul_cancel₀ _ (sub_pos.mpr hst_nm_lt).ne']
      linarith [(hsub_n (right_mem_Icc.mpr hst_nm_lt.le)).2, hx_mem_n.1]
    · have hr_neg : rnm < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hst_nm_lt)
      have hmax : unm = 1 - rnm := max_eq_right (by linarith)
      rw [hmax, show (1 - rnm) * (tnm - snm) = x - snm by
        dsimp [rnm]; field_simp [(sub_pos.mpr hst_nm_lt).ne']; ring]
      linarith [(hsub_n (left_mem_Icc.mpr hst_nm_lt.le)).1, hx_mem_n.2]
  have hu1 : 1 ≤ unm := by
    rcases hx_not with hx_lt | hx_gt
    · exact (le_max_left _ _).trans' ((one_lt_div (sub_pos.mpr hst_nm_lt)).mpr (by linarith)).le
    · have : rnm < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hst_nm_lt)
      exact (le_max_right _ _).trans' (by linarith)
  have hunm_hi : unm ≤ Cφ * (Cφ⁻¹ * Real.exp (-Dφ))⁻¹ * Real.exp (-((m : ℝ) * Sφ)) := by
    have hden_pos : 0 < Cφ⁻¹ * Real.exp (-Dφ) * Real.exp (birkhoffSum σ φ n ω) *
        Real.exp ((m : ℝ) * Sφ) := by positivity
    calc unm = (unm * (tnm - snm)) / (tnm - snm) :=
          (mul_div_cancel_right₀ _ (sub_pos.mpr hst_nm_lt).ne').symm
      _ ≤ (tn - sn) / (tnm - snm) :=
          div_le_div_of_nonneg_right hprod_le_n (sub_pos.mpr hst_nm_lt).le
      _ ≤ (Cφ * Real.exp (birkhoffSum σ φ n ω)) / (Cφ⁻¹ * Real.exp (-Dφ) *
            Real.exp (birkhoffSum σ φ n ω) * Real.exp ((m : ℝ) * Sφ)) :=
          div_le_div₀ (by positivity) hd_n_hi hden_pos hd_nm_lo
      _ = Cφ * (Cφ⁻¹ * Real.exp (-Dφ))⁻¹ * Real.exp (-((m : ℝ) * Sφ)) := by
          rw [Real.exp_neg]
          field_simp [hCφ_pos.ne', (Real.exp_pos (birkhoffSum σ φ n ω)).ne',
            (Real.exp_pos Dφ).ne', (Real.exp_pos ((m : ℝ) * Sφ)).ne']
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hSφ_sep_diff : |birkhoffSum σ φ n z_sep - birkhoffSum σ φ n ω| ≤ Dφ := by
    rw [hDφ_eq]
    exact abs_birkhoffSum_sub_le_of_agrees hρφ.1 hρφ.2 hφ_hol
      (hwn_len ▸ oneSidedAgreesUpTo_of_prefix hw_sep_pref hz_sep hz_ω)
  have hSφ_sep : birkhoffSum σ φ w_sep.length z_sep ≥
      birkhoffSum σ φ n ω - Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ := by
    rw [hw_sep_len, birkhoffSum_add_right_apply]
    have htail : -(3 * ℓ : ℕ) * oneSidedSupNorm φ ≤ birkhoffSum σ φ (3 * ℓ) (σ^[n] z_sep) := by
      rw [birkhoffSum]
      have hsum : ∑ _ ∈ Finset.range (3 * ℓ), (-oneSidedSupNorm φ) ≤
          ∑ j ∈ Finset.range (3 * ℓ), φ (σ^[j] (σ^[n] z_sep)) :=
        Finset.sum_le_sum fun j _ ↦
          (neg_le_neg (abs_apply_le_oneSidedSupNorm hφ_hol _)).trans (neg_abs_le _)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum
    linarith [(abs_le.mp hSφ_sep_diff).1]
  have hd_sep_lo : Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) *
      Real.exp (birkhoffSum σ φ n ω) ≤ diam (wordMap Φ w_sep '' Icc a b) := by
    have h1 := (hdiam_bds w_sep z_sep hz_sep).1
    have h2 : Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) * Real.exp (birkhoffSum σ φ n ω) ≤
        Real.exp (birkhoffSum σ φ w_sep.length z_sep) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Cφ⁻¹)]
  have hunm_lo : Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) *
      (Cφ * Real.exp Dφ)⁻¹ * Real.exp (-((m : ℝ) * Sφ)) ≤ unm := by
    have hden_pos : 0 < Cφ * Real.exp Dφ * Real.exp (birkhoffSum σ φ n ω) *
        Real.exp ((m : ℝ) * Sφ) := by positivity
    calc Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) * (Cφ * Real.exp Dφ)⁻¹ *
            Real.exp (-((m : ℝ) * Sφ))
        = (Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) *
            Real.exp (birkhoffSum σ φ n ω)) / (Cφ * Real.exp Dφ *
            Real.exp (birkhoffSum σ φ n ω) * Real.exp ((m : ℝ) * Sφ)) := by
          rw [Real.exp_neg]
          field_simp [hCφ_pos.ne', (Real.exp_pos (birkhoffSum σ φ n ω)).ne',
            (Real.exp_pos Dφ).ne', (Real.exp_pos ((m : ℝ) * Sφ)).ne']
      _ ≤ diam (wordMap Φ w_sep '' Icc a b) / (tnm - snm) :=
          div_le_div₀ (by positivity) hd_sep_lo (sub_pos.mpr hst_nm_lt) hd_nm_hi
      _ ≤ (unm * (tnm - snm)) / (tnm - snm) :=
          div_le_div_of_nonneg_right hsep_le_prod (sub_pos.mpr hst_nm_lt).le
      _ = unm := mul_div_cancel_right₀ _ (sub_pos.mpr hst_nm_lt).ne'
  exact ⟨hst_n_lt, hst_nm_lt, hsub_n, hx_mem_n, hx_not, hu1, hd_n_lo, hd_n_hi, hd_nm_lo,
    hd_nm_hi, hunm_lo, hunm_hi⟩

private lemma birkhoff_secant_exp_step {k m : ℕ}
    {L c₁ c₂ Cφ Dφ Dψ b₁ b₂ U₁ U₂ Sφ Sψ Sdiff Snφ Snψ d_n d_nm F_n F_nm unm Q_nm : ℝ}
    (hL : 0 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCφ : 1 ≤ Cφ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hU₁ : 0 ≤ U₁) (hSdiff : Sdiff = Sψ - (k : ℝ) * Sφ) (hdn_lt : 0 < d_n) (hdnm_lt : 0 < d_nm)
    (hdn_lo : Cφ⁻¹ * Real.exp Snφ ≤ d_n) (hdn_hi : d_n ≤ Cφ * Real.exp Snφ)
    (hdnm_lo : Cφ⁻¹ * Real.exp (-Dφ) * Real.exp Snφ * Real.exp ((m : ℝ) * Sφ) ≤ d_nm)
    (hdnm_hi : d_nm ≤ Cφ * Real.exp Dφ * Real.exp Snφ * Real.exp ((m : ℝ) * Sφ))
    (hμn_lo : c₁ * Real.exp Snψ ≤ F_n) (hμn_hi : F_n ≤ c₂ * Real.exp Snψ)
    (hμnm_lo : c₁ * Real.exp (-Dψ) * Real.exp Snψ * Real.exp ((m : ℝ) * Sψ) ≤ F_nm)
    (hμnm_hi : F_nm ≤ c₂ * Real.exp Dψ * Real.exp Snψ * Real.exp ((m : ℝ) * Sψ))
    (hFn_bds : 2 * (1 / 2 : ℝ) ^ k * (L / 2) ≤ F_n / d_n ^ k ∧ F_n / d_n ^ k ≤ 2 * L)
    (hQ_eq : Q_nm = F_nm / d_nm ^ k)
    (hQ_sec : (1 / 2) * L * (unm ^ k + (1 - unm) ^ k) ≤ Q_nm ∧
      Q_nm ≤ (3 / 2) * L * (unm ^ k + (1 - unm) ^ k))
    (hu_lo : b₁ * unm ^ (k - 1) ≤ unm ^ k + (1 - unm) ^ k)
    (hu_hi : unm ^ k + (1 - unm) ^ k ≤ b₂ * unm ^ (k - 1))
    (hunm_lo : U₁ * Real.exp (-((m : ℝ) * Sφ)) ≤ unm)
    (hunm_hi : unm ≤ U₂ * Real.exp (-((m : ℝ) * Sφ))) :
    let A₁ : ℝ := 2 * (1 / 2 : ℝ) ^ k * (L / 2)
    let A₂ : ℝ := 2 * L
    let M₁ : ℝ := (c₁ / c₂) * Real.exp (-Dψ) * (Cφ⁻¹ / (Cφ * Real.exp Dφ)) ^ k * A₁
    let M₂ : ℝ := (c₂ / c₁) * Real.exp Dψ * (Cφ / (Cφ⁻¹ * Real.exp (-Dφ))) ^ k * A₂
    let B₁ : ℝ := (1 / 2) * L * b₁ * U₁ ^ (k - 1)
    let B₂ : ℝ := (3 / 2) * L * b₂ * U₂ ^ (k - 1)
    B₁ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) ≤ M₂ * Real.exp ((m : ℝ) * Sdiff) ∧
    M₁ * Real.exp ((m : ℝ) * Sdiff) ≤ B₂ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) := by
  intro A₁ A₂ M₁ M₂ B₁ B₂
  have hCφ_pos : 0 < Cφ := zero_lt_one.trans_le hCφ
  have hFn_nn : 0 ≤ F_nm := le_trans (by positivity) hμnm_lo
  have hunm_nn : 0 ≤ unm := le_trans (mul_nonneg hU₁ (Real.exp_pos _).le) hunm_lo
  have hexp_n : A₁ * (Cφ⁻¹) ^ k / c₂ ≤ Real.exp Snψ / (Real.exp Snφ) ^ k ∧
      Real.exp Snψ / (Real.exp Snφ) ^ k ≤ A₂ * Cφ ^ k / c₁ := by
    have h1 : A₁ * (Cφ⁻¹ * Real.exp Snφ) ^ k ≤ c₂ * Real.exp Snψ :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdn_lo k) (by positivity)).trans
        ((le_div_iff₀ (pow_pos hdn_lt k)).mp hFn_bds.1)).trans hμn_hi
    have h2 : c₁ * Real.exp Snψ ≤ A₂ * (Cφ * Real.exp Snφ) ^ k :=
      hμn_lo.trans (((div_le_iff₀ (pow_pos hdn_lt k)).mp hFn_bds.2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdn_lt.le hdn_hi k) (by positivity)))
    rw [mul_pow] at h1 h2
    exact ⟨(div_le_div_iff₀ hc₂ (pow_pos (Real.exp_pos _) k)).mpr (by linarith),
      (div_le_div_iff₀ (pow_pos (Real.exp_pos _) k) hc₁).mpr (by linarith)⟩
  have hexp_m_id : Real.exp ((m : ℝ) * Sψ) / (Real.exp ((m : ℝ) * Sφ)) ^ k =
      Real.exp ((m : ℝ) * Sdiff) := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub, hSdiff]; congr 1; ring
  have hM₁_eq : M₁ = (c₁ * Real.exp (-Dψ) / (Cφ * Real.exp Dφ) ^ k) * (A₁ * (Cφ⁻¹) ^ k / c₂) := by
    dsimp [M₁]; rw [div_pow]; ring
  have hM₂_eq : M₂ = (c₂ * Real.exp Dψ / (Cφ⁻¹ * Real.exp (-Dφ)) ^ k) * (A₂ * Cφ ^ k / c₁) := by
    dsimp [M₂]; rw [div_pow]; ring
  have hquot_lo : M₁ * Real.exp ((m : ℝ) * Sdiff) ≤ Q_nm := by
    have hden_hi : d_nm ^ k ≤
        (Cφ * Real.exp Dφ) ^ k * (Real.exp Snφ) ^ k * (Real.exp ((m : ℝ) * Sφ)) ^ k := by
      calc d_nm ^ k ≤ (Cφ * Real.exp Dφ * Real.exp Snφ * Real.exp ((m : ℝ) * Sφ)) ^ k :=
            pow_le_pow_left₀ hdnm_lt.le hdnm_hi k
        _ = _ := by ring
    have hstep := mul_le_mul_of_nonneg_left hexp_n.1 (by positivity :
      0 ≤ c₁ * Real.exp (-Dψ) / (Cφ * Real.exp Dφ) ^ k)
    calc M₁ * Real.exp ((m : ℝ) * Sdiff)
        = (c₁ * Real.exp (-Dψ) / (Cφ * Real.exp Dφ) ^ k) * (A₁ * (Cφ⁻¹) ^ k / c₂) *
            Real.exp ((m : ℝ) * Sdiff) := by rw [hM₁_eq]
      _ ≤ (c₁ * Real.exp (-Dψ) / (Cφ * Real.exp Dφ) ^ k) * (Real.exp Snψ / (Real.exp Snφ) ^ k) *
            Real.exp ((m : ℝ) * Sdiff) := mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = (c₁ * Real.exp (-Dψ) * Real.exp Snψ * Real.exp ((m : ℝ) * Sψ)) /
            ((Cφ * Real.exp Dφ) ^ k * (Real.exp Snφ) ^ k * (Real.exp ((m : ℝ) * Sφ)) ^ k) := by
          rw [← hexp_m_id]; ring
      _ ≤ Q_nm := by rw [hQ_eq]; exact div_le_div₀ hFn_nn hμnm_lo (pow_pos hdnm_lt k) hden_hi
  have hquot_hi : Q_nm ≤ M₂ * Real.exp ((m : ℝ) * Sdiff) := by
    have hden_lo : (Cφ⁻¹ * Real.exp (-Dφ)) ^ k * (Real.exp Snφ) ^ k *
        (Real.exp ((m : ℝ) * Sφ)) ^ k ≤ d_nm ^ k := by
      calc _ = (Cφ⁻¹ * Real.exp (-Dφ) * Real.exp Snφ * Real.exp ((m : ℝ) * Sφ)) ^ k := by ring
        _ ≤ d_nm ^ k := pow_le_pow_left₀ (by positivity) hdnm_lo k
    have hstep := mul_le_mul_of_nonneg_left hexp_n.2
      (by positivity : 0 ≤ c₂ * Real.exp Dψ / (Cφ⁻¹ * Real.exp (-Dφ)) ^ k)
    calc Q_nm ≤ (c₂ * Real.exp Dψ * Real.exp Snψ * Real.exp ((m : ℝ) * Sψ)) /
            ((Cφ⁻¹ * Real.exp (-Dφ)) ^ k * (Real.exp Snφ) ^ k * (Real.exp ((m : ℝ) * Sφ)) ^ k) := by
          rw [hQ_eq]; exact div_le_div₀ (by positivity) hμnm_hi (by positivity) hden_lo
      _ = (c₂ * Real.exp Dψ / (Cφ⁻¹ * Real.exp (-Dφ)) ^ k) *
            (Real.exp Snψ / (Real.exp Snφ) ^ k) * Real.exp ((m : ℝ) * Sdiff) := by
          rw [← hexp_m_id]; ring
      _ ≤ M₂ * Real.exp ((m : ℝ) * Sdiff) := by
          rw [hM₂_eq]; exact mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
  have hexp_pow : (Real.exp (-((m : ℝ) * Sφ))) ^ (k - 1) =
      Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpoly_lo : B₁ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) ≤ Q_nm := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hU₁ (Real.exp_pos _).le) hunm_lo (k - 1)
    calc B₁ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ)))
        = (1 / 2) * L * (b₁ * (U₁ * Real.exp (-((m : ℝ) * Sφ))) ^ (k - 1)) := by
          dsimp [B₁]; rw [mul_pow, hexp_pow]; ring
      _ ≤ (1 / 2) * L * (unm ^ k + (1 - unm) ^ k) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hpow hb₁.le).trans hu_lo)
            (by positivity)
      _ ≤ Q_nm := hQ_sec.1
  have hpoly_hi : Q_nm ≤ B₂ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) := by
    have hpow := pow_le_pow_left₀ hunm_nn hunm_hi (k - 1)
    calc Q_nm ≤ (3 / 2) * L * (unm ^ k + (1 - unm) ^ k) := hQ_sec.2
      _ ≤ (3 / 2) * L * (b₂ * (U₂ * Real.exp (-((m : ℝ) * Sφ))) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (hu_hi.trans (mul_le_mul_of_nonneg_left hpow hb₂.le))
            (by positivity)
      _ = B₂ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) := by
          dsimp [B₂]; rw [mul_pow, hexp_pow]; ring
  exact ⟨hpoly_lo.trans hquot_hi, hquot_lo.trans hpoly_hi⟩

private lemma periodic_word_exp_bounds_for_m {N : ℕ} (hN : 2 ≤ N)
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel (Fin N)) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {μ : Measure (OneSidedMarkovSpace (FullRel (Fin N)))} [IsProbabilityMeasure μ]
    (hno : NullSingletonClass (μ.map (fun ω ↦ h.codingMap ω.1)))
    {k : ℕ} (hk : Odd k) {x L : ℝ} (hL : 0 < L)
    (hT : Tendsto (fun y ↦
      (cdf (μ.map (fun ω ↦ h.codingMap ω.1)) y -
        cdf (μ.map (fun ω ↦ h.codingMap ω.1)) x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L))
    {ω₀ : ℕ → Fin N} (hω₀ : h.codingMap ω₀ = x)
    {τ : Word (Fin N)} (hτ_len : 3 ≤ τ.length)
    (hτ_01 : τ[0]'(by omega) ≠ τ[1]'(by omega))
    {c₁ c₂ Cφ Dφ Dψ ρφ b₁ b₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCφ : 1 ≤ Cφ)
    (hρφ : ρφ ∈ Ioo (0 : ℝ) 1) (hφ_hol : IsOneSidedHolder ρφ (oneDimGeometricPotential h))
    (hDφ_eq : Dφ = oneSidedHolderSeminorm ρφ (oneDimGeometricPotential h) * (ρφ / (1 - ρφ)))
    (hDψ_eq : Dψ = oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ)))
    (hgibbs : ∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin N))),
      c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N))) ψ n z) ≤
        μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ∧
      μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ≤
        c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N))) ψ n z))
    (hdiam_bds : ∀ (w : Word (Fin N)) (z : OneSidedMarkovSpace (FullRel (Fin N))),
      z ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin w) →
        Cφ⁻¹ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N)))
          (oneDimGeometricPotential h) w.length z) ≤ diam (wordMap Φ w '' Icc a b) ∧
        diam (wordMap Φ w '' Icc a b) ≤ Cφ * Real.exp (birkhoffSum
          (oneSidedMarkovShift (FullRel (Fin N))) (oneDimGeometricPotential h) w.length z))
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hb_odd : ∀ u : ℝ, 1 ≤ u → b₁ * u ^ (k - 1) ≤ u ^ k + (1 - u) ^ k ∧
      u ^ k + (1 - u) ^ k ≤ b₂ * u ^ (k - 1) ∧ u ^ k - (1 - u) ^ k ≤ 2 * u ^ k)
    {C_d ξ_d : ℝ} (hξ_d : ξ_d ∈ Ioo (0 : ℝ) 1)
    (hdiam_pow : ∀ w : Word (Fin N), diam (wordMap Φ w '' Icc a b) ≤ C_d * ξ_d ^ w.length)
    (N₁ : ℕ)
    (hN₁_bds : ∀ n ≥ N₁,
      let wn := seqRestrict ω₀ n
      let sn := min (wordMap Φ wn a) (wordMap Φ wn b)
      let tn := max (wordMap Φ wn a) (wordMap Φ wn b)
      2 * (1 / 2 : ℝ) ^ k * (L / 2) ≤
        (cdf (μ.map (fun ω ↦ h.codingMap ω.1)) tn -
          cdf (μ.map (fun ω ↦ h.codingMap ω.1)) sn) / (tn - sn) ^ k ∧
      (cdf (μ.map (fun ω ↦ h.codingMap ω.1)) tn -
        cdf (μ.map (fun ω ↦ h.codingMap ω.1)) sn) / (tn - sn) ^ k ≤ 2 * L)
    (m : ℕ) (hm3 : 3 ≤ m) :
    let φ := oneDimGeometricPotential h
    let σ := oneSidedMarkovShift (FullRel (Fin N))
    let ℓ := τ.length
    let τbar := periodicOneSidedSeq (by omega : 0 < τ.length)
    let Sφ := birkhoffSum σ φ ℓ τbar
    let Sdiff := birkhoffSum σ (ψ - (k : ℝ) • φ) ℓ τbar
    let A₁ : ℝ := 2 * (1 / 2 : ℝ) ^ k * (L / 2)
    let A₂ : ℝ := 2 * L
    let U₁ : ℝ := Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) * (Cφ * Real.exp Dφ)⁻¹
    let U₂ : ℝ := Cφ * (Cφ⁻¹ * Real.exp (-Dφ))⁻¹
    let M₁ : ℝ := (c₁ / c₂) * Real.exp (-Dψ) * (Cφ⁻¹ / (Cφ * Real.exp Dφ)) ^ k * A₁
    let M₂ : ℝ := (c₂ / c₁) * Real.exp Dψ * (Cφ / (Cφ⁻¹ * Real.exp (-Dφ))) ^ k * A₂
    let B₁ : ℝ := (1 / 2) * L * b₁ * U₁ ^ (k - 1)
    let B₂ : ℝ := (3 / 2) * L * b₂ * U₂ ^ (k - 1)
    B₁ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) ≤ M₂ * Real.exp ((m : ℝ) * Sdiff) ∧
    M₁ * Real.exp ((m : ℝ) * Sdiff) ≤ B₂ * Real.exp ((m : ℝ) * (-(((k - 1 : ℕ) : ℝ) * Sφ))) := by
  have hnt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  let F : StieltjesFunction ℝ := cdf (μ.map (fun ω ↦ h.codingMap ω.1))
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel (Fin N))
  let ℓ := τ.length; have hτ_pos : 0 < τ.length := by omega
  let τbar := periodicOneSidedSeq hτ_pos
  let Sφ := birkhoffSum σ φ ℓ τbar
  let Sψ := birkhoffSum σ ψ ℓ τbar
  let Sdiff := birkhoffSum σ (ψ - (k : ℝ) • φ) ℓ τbar
  have hSdiff_eq : Sdiff = Sψ - (k : ℝ) * Sφ := by
    simp [Sdiff, Sψ, Sφ, birkhoffSum, Finset.sum_sub_distrib, Finset.mul_sum]
  let U₁ : ℝ := Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) * (Cφ * Real.exp Dφ)⁻¹
  let U₂ : ℝ := Cφ * (Cφ⁻¹ * Real.exp (-Dφ))⁻¹
  let εm : ℝ := (1 / 4) * L * b₁ / (U₂ * Real.exp (-((m : ℝ) * Sφ)))
  obtain ⟨δm, hδm_pos, hδm_bds⟩ := Metric.tendsto_nhdsWithin_nhds.mp hT εm (by positivity)
  have hCpow0 : Tendsto (fun n : ℕ ↦ C_d * ξ_d ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hξ_d.1.le hξ_d.2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hCpow0.eventually (gt_mem_nhds hδm_pos))
  obtain ⟨n, ⟨w_sep, hw_sep_len, hw_sep_pref, hsep_cases⟩, hn_gt⟩ :=
    (infinite_exists_separating_cylinder_wordMap_Icc hN h hord (τ := τ) hτ_len hτ_01 ω₀).exists_gt
      (max N₁ N₂)
  obtain ⟨hst_n_lt, hst_nm_lt, hsub_n, hx_mem_n, hx_not, hu1, hd_n_lo, hd_n_hi,
      hd_nm_lo, hd_nm_hi, hunm_lo, hunm_hi⟩ :=
    geometric_unm_bounds_for_m h hω₀ hτ_len hCφ hρφ hφ_hol hDφ_eq hdiam_bds hm3
      hw_sep_len hw_sep_pref hsep_cases
  let ω : OneSidedMarkovSpace (FullRel (Fin N)) := ⟨ω₀, fun _ ↦ trivial⟩
  let wn := seqRestrict ω₀ n; let wnm := wn ++ repeatWord τ m
  let z_nm := prependWordOneSided wnm τbar
  have hwn_len : wn.length = n := length_seqRestrict ω₀ n
  have hwnm_len : wnm.length = n + m * ℓ := by simp [wnm, hwn_len, length_repeatWord, ℓ]
  let sn := min (wordMap Φ wn a) (wordMap Φ wn b)
  let tn := max (wordMap Φ wn a) (wordMap Φ wn b)
  let snm := min (wordMap Φ wnm a) (wordMap Φ wnm b)
  let tnm := max (wordMap Φ wnm a) (wordMap Φ wnm b)
  let unm := max ((tnm - x) / (tnm - snm)) (1 - (tnm - x) / (tnm - snm))
  have hdiam_n_lt : tn - sn < δm := by
    rw [show tn - sn = diam (wordMap Φ wn '' Icc a b) by
      rw [h.wordMap_image_Icc_eq_Icc wn, Real.diam_Icc hst_n_lt.le]]
    have hpow := hdiam_pow wn; rw [hwn_len] at hpow
    exact hpow.trans_lt (hN₂ n (le_trans (le_max_right _ _) hn_gt.le))
  have happrox : ∀ {y : ℝ}, y ∈ Icc sn tn → y ≠ x → |(F y - F x) / (y - x) ^ k - L| < εm := by
    intro y hy hyx
    have hdist : dist y x < δm := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, hx_mem_n.2, hdiam_n_lt],
        by linarith [hy.2, hx_mem_n.1, hdiam_n_lt]⟩
    exact Real.dist_eq _ L ▸ hδm_bds hyx hdist
  have hsec := secant_linear_bounds_of_unm hk hL hb₁ rfl hst_nm_lt hx_not hb_odd hunm_hi
    (happrox (hsub_n (right_mem_Icc.mpr hst_nm_lt.le)) (by rcases hx_not with h1 | h2 <;> linarith))
    (happrox (hsub_n (left_mem_Icc.mpr hst_nm_lt.le)) (by rcases hx_not with h1 | h2 <;> linarith))
  have hz_nm : z_nm ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin wnm) :=
    prependWordOneSided_mem_cylinder wnm τbar
  have hz_ω : ω ∈ oneSidedCylinder (FullRel (Fin N)) (wordToFin wn) := fun j ↦
    (seqRestrict_getElem_eq ω₀ n j.1 j.2).symm
  have hSψ_nm_diff : |birkhoffSum σ ψ n z_nm - birkhoffSum σ ψ n ω| ≤ Dψ := by
    rw [hDψ_eq]
    exact abs_birkhoffSum_sub_le_of_agrees hρ.1 hρ.2 hψ
      (hwn_len ▸ oneSidedAgreesUpTo_of_prefix (List.prefix_append _ _) hz_nm hz_ω)
  have hsh_nm : σ^[n] z_nm = τbar := by
    have h1 : σ^[wn.length] (prependWordOneSided wnm τbar) =
        prependWordOneSided (repeatWord τ m) τbar := by
      ext j; simp only [σ, oneSidedMarkovShift_iterate_val_apply, prependWordOneSided]
      rw [seqAppendWord_append, seqAppendWord_add_len]
    rw [hwn_len] at h1; exact h1.trans (prependWordOneSided_repeatWord_periodic hτ_pos m)
  have hSψ_nm_eq : birkhoffSum σ ψ wnm.length z_nm = birkhoffSum σ ψ n z_nm + (m : ℝ) * Sψ := by
    rw [hwnm_len, birkhoffSum_add_right_apply, hsh_nm, show m * ℓ = m * τ.length from rfl]
    simpa [nsmul_eq_mul, Sψ, ℓ] using
      birkhoffSum_mul_of_isPeriodicPt ψ (isPeriodicPt_periodicOneSidedSeq hτ_pos) m
  have hF_n : F tn - F sn =
      μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ ω.1 j.1)) := by
    rw [← cylinder_seqRestrict_eq ω₀ n]; exact (map_codingMap_wordMap_intervals h hno wn).2.2.2
  have hcyl_nm : oneSidedCylinder (FullRel (Fin N)) (wordToFin wnm) =
      oneSidedCylinder (FullRel (Fin N)) (fun j : Fin wnm.length ↦ z_nm.1 j.1) := by
    ext y; simp only [mem_oneSidedCylinder_iff]; exact forall_congr' fun j ↦ by rw [hz_nm j]
  have hF_nm : F tnm - F snm =
      μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin wnm.length ↦ z_nm.1 j.1)) :=
    hcyl_nm ▸ (map_codingMap_wordMap_intervals h hno wnm).2.2.2
  have hμ_nm_lo : c₁ * Real.exp (-Dψ) * Real.exp (birkhoffSum σ ψ n ω) *
      Real.exp ((m : ℝ) * Sψ) ≤ F tnm - F snm := by
    have h1 : Real.exp (-Dψ) * Real.exp (birkhoffSum σ ψ n ω) ≤
        Real.exp (birkhoffSum σ ψ n z_nm) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hSψ_nm_diff).1])
    calc c₁ * Real.exp (-Dψ) * Real.exp (birkhoffSum σ ψ n ω) * Real.exp ((m : ℝ) * Sψ)
        = c₁ * (Real.exp (-Dψ) * Real.exp (birkhoffSum σ ψ n ω) * Real.exp ((m : ℝ) * Sψ)) := by
          ring
      _ ≤ c₁ * Real.exp (birkhoffSum σ ψ wnm.length z_nm) := by
          rw [hSψ_nm_eq, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hc₁.le
      _ ≤ F tnm - F snm := hF_nm ▸ (hgibbs wnm.length z_nm).1
  have hμ_nm_hi : F tnm - F snm ≤ c₂ * Real.exp Dψ * Real.exp (birkhoffSum σ ψ n ω) *
      Real.exp ((m : ℝ) * Sψ) := by
    have h1 : Real.exp (birkhoffSum σ ψ n z_nm) ≤
        Real.exp Dψ * Real.exp (birkhoffSum σ ψ n ω) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hSψ_nm_diff).2])
    calc F tnm - F snm ≤ c₂ * Real.exp (birkhoffSum σ ψ wnm.length z_nm) :=
          hF_nm ▸ (hgibbs wnm.length z_nm).2
      _ ≤ c₂ * (Real.exp Dψ * Real.exp (birkhoffSum σ ψ n ω) * Real.exp ((m : ℝ) * Sψ)) := by
          rw [hSψ_nm_eq, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hc₂.le
      _ = c₂ * Real.exp Dψ * Real.exp (birkhoffSum σ ψ n ω) * Real.exp ((m : ℝ) * Sψ) := by ring
  exact birkhoff_secant_exp_step hL hc₁ hc₂ hCφ hb₁ hb₂ (by positivity) hSdiff_eq
    (sub_pos.mpr hst_n_lt) (sub_pos.mpr hst_nm_lt) hd_n_lo hd_n_hi hd_nm_lo hd_nm_hi
    (hF_n ▸ (hgibbs n ω).1) (hF_n ▸ (hgibbs n ω).2) hμ_nm_lo hμ_nm_hi
    (hN₁_bds n (le_trans (le_max_left _ _) hn_gt.le)) rfl hsec
    (hb_odd unm hu1).1 (hb_odd unm hu1).2.1 hunm_lo hunm_hi

private lemma periodic_word_ratio_eq_one {N : ℕ} (hN : 2 ≤ N)
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel (Fin N)) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {μ : Measure (OneSidedMarkovSpace (FullRel (Fin N)))} [IsProbabilityMeasure μ]
    (hno : NullSingletonClass (μ.map (fun ω ↦ h.codingMap ω.1)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgibbs : ∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin N))),
      c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N))) ψ n z) ≤
        μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ∧
      μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ≤
        c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N))) ψ n z))
    {k : ℕ} (hk : Odd k) {x L : ℝ} (hL : 0 < L)
    (hT : Tendsto (fun y ↦
      (cdf (μ.map (fun ω ↦ h.codingMap ω.1)) y -
        cdf (μ.map (fun ω ↦ h.codingMap ω.1)) x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L))
    {ω₀ : ℕ → Fin N} (hω₀ : h.codingMap ω₀ = x)
    (τ : Word (Fin N)) (hτ_len : 3 ≤ τ.length)
    (hτ_01 : τ[0]'(by omega) ≠ τ[1]'(by omega)) :
    let φ := oneDimGeometricPotential h
    let σ := oneSidedMarkovShift (FullRel (Fin N))
    let τbar := periodicOneSidedSeq (by omega : 0 < τ.length)
    birkhoffSum σ ψ τ.length τbar / birkhoffSum σ φ τ.length τbar = 1 := by
  have hk_pos : 0 < k := hk.pos
  let F : StieltjesFunction ℝ := cdf (μ.map (fun ω ↦ h.codingMap ω.1))
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel (Fin N))
  have hτ_pos : 0 < τ.length := by omega
  let ℓ := τ.length; let τbar := periodicOneSidedSeq hτ_pos
  obtain ⟨_, _, hφ_neg⟩ := oneDimGeometricPotential_neg h
  have hSφ_neg : birkhoffSum σ φ ℓ τbar < 0 := by
    rw [birkhoffSum]
    exact Finset.sum_neg (fun m _ ↦ (hφ_neg _).2) ⟨0, Finset.mem_range.mpr hτ_pos⟩
  obtain ⟨Cφ, hCφ1, hdiam_bds⟩ := exists_diam_wordMap_Icc_birkhoffSum_bounds h
  obtain ⟨ρφ, hρφ, hφ_hol⟩ := isOneSidedHolder_oneDimGeometricPotential h
  obtain ⟨b₁, hb₁, b₂, hb₂, hb_odd⟩ := odd_pow_add_one_sub_bounds hk
  obtain ⟨C_d, _, ξ_d, hξ_d, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  obtain ⟨N₁, hN₁_bds⟩ := tendsto_cyl_secant_bounds h F hk hL hT ω₀ hω₀
  let Dφ : ℝ := oneSidedHolderSeminorm ρφ φ * (ρφ / (1 - ρφ))
  let Dψ : ℝ := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
  let A₁ : ℝ := 2 * (1 / 2 : ℝ) ^ k * (L / 2)
  let U₁ : ℝ := Cφ⁻¹ * Real.exp (-Dφ - (3 * ℓ : ℕ) * oneSidedSupNorm φ) * (Cφ * Real.exp Dφ)⁻¹
  let M₁ : ℝ := (c₁ / c₂) * Real.exp (-Dψ) * (Cφ⁻¹ / (Cφ * Real.exp Dφ)) ^ k * A₁
  let B₁ : ℝ := (1 / 2) * L * b₁ * U₁ ^ (k - 1)
  have hexp_m := fun m (hm3 : 3 ≤ m) ↦
    periodic_word_exp_bounds_for_m hN h hord hρ hψ hno hk hL hT hω₀ hτ_len hτ_01
      hc₁ hc₂ hCφ1 hρφ hφ_hol rfl rfl hgibbs hdiam_bds hb₁ hb₂ hb_odd hξ_d hdiam_pow N₁ hN₁_bds
      m hm3
  have hrate_eq : -(((k - 1 : ℕ) : ℝ) * birkhoffSum σ φ ℓ τbar) =
      birkhoffSum σ (ψ - (k : ℝ) • φ) ℓ τbar :=
    eq_of_two_sided_exp_bounds (by positivity : 0 < B₁) (by positivity : 0 < M₁)
      (fun m hm ↦ (hexp_m m hm).1) (fun m hm ↦ (hexp_m m hm).2)
  have hsub_sum : birkhoffSum σ (ψ - (k : ℝ) • φ) ℓ τbar =
      birkhoffSum σ ψ ℓ τbar - (k : ℝ) * birkhoffSum σ φ ℓ τbar := by
    simp [birkhoffSum, Finset.sum_sub_distrib, Finset.mul_sum]
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hsub_sum, hk_cast] at hrate_eq
  rw [div_eq_iff hSφ_neg.ne, one_mul]; linarith

/-- Ordered-alphabet Proposition 3.8 under explicit cylinder Gibbs bounds. -/
theorem no_nonzero_tendsto_div_pow_sub_cdf_ordered {N : ℕ} (hN : 2 ≤ N)
    {Φ : Fin N → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    (hord : ∀ i : Fin N, (hi : i.1 + 1 < N) →
      sSup (Φ i '' Icc a b) ≤ sInf (Φ ⟨i.1 + 1, hi⟩ '' Icc a b))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel (Fin N)) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel (Fin N)) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel (Fin N)))} [IsProbabilityMeasure μ]
    (hno : NullSingletonClass (μ.map (fun ω ↦ h.codingMap ω.1)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgibbs : ∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin N))),
      c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N))) ψ n z) ≤
        μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ∧
      μ.real (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ≤
        c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N))) ψ n z))
    (k : ℕ) (x L : ℝ) (hL : L ≠ 0) :
    ¬ Tendsto (fun y ↦ (cdf (μ.map (fun ω ↦ h.codingMap ω.1)) y -
      cdf (μ.map (fun ω ↦ h.codingMap ω.1)) x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 L) := by
  have hnt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  intro hT
  let π : OneSidedMarkovSpace (FullRel (Fin N)) → ℝ := fun ω ↦ h.codingMap ω.1
  let ν : Measure ℝ := μ.map π
  let F : StieltjesFunction ℝ := cdf ν
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_map_codingMap h
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsub : Tendsto (fun y ↦ F y - F x) (𝓝 x) (𝓝 0) := by
      simpa [F] using ((Measure.continuous_cdf_of_noAtoms ν).continuousAt (x := x)).tendsto.sub
        (tendsto_const_nhds (x := F x))
    exact hL (tendsto_nhds_unique hT (by simpa using tendsto_nhdsWithin_of_tendsto_nhds hsub))
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · exact hL (Real.tendsto_div_pow_sub_eq_zero_of_monotone_of_even F.mono hk_even hT)
  by_cases hx_lim : x ∉ h.limitSet
  · have hclosed : IsClosed h.limitSet := by
      rw [show h.limitSet = h.codingMap '' univ by ext z; simp [IsConformalIFS.limitSet_def]]
      exact (isCompact_univ.image h.continuous_codingMap).isClosed
    have hnull : ν h.limitSetᶜ = 0 := by
      rw [Measure.map_apply (measurable_codingMap_oneSided h) hclosed.isOpen_compl.measurableSet]
      have hemp : π ⁻¹' h.limitSetᶜ = ∅ := by
        ext ω; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact ⟨ω.1, rfl⟩
      rw [hemp, measure_empty]
    have hev := ProbabilityTheory.cdf_eventuallyEq_const_of_notMem ν hclosed hnull hx_lim
    have h0 : Tendsto (fun y ↦ (F y - F x) / (y - x) ^ k) (𝓝[≠] x) (𝓝 0) :=
      tendsto_const_nhds.congr'
        ((eventually_nhdsWithin_of_eventually_nhds hev).mono fun y hy ↦ by simp [F, hy])
    exact hL (tendsto_nhds_unique hT h0)
  push Not at hx_lim
  have hL_pos : 0 < L :=
    lt_of_le_of_ne (Real.tendsto_div_pow_sub_nonneg_of_monotone F.mono k hT) hL.symm
  obtain ⟨ω₀, hω₀⟩ := hx_lim
  let φ := oneDimGeometricPotential h
  let σ := oneSidedMarkovShift (FullRel (Fin N))
  let Sfin : Finset ℝ := insert 1
    (Finset.univ.image fun i : Fin N ↦ ψ (constOneSidedFull i) / φ (constOneSidedFull i))
  have hsub : periodicBirkhoffRatios φ ψ 1 ⊆ (Sfin : Set ℝ) := by
    rintro r ⟨l, hl, _, w, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, Sfin]
    by_cases hconst : ∀ j : Fin l, w j = w ⟨0, hl⟩
    · right; refine ⟨w ⟨0, hl⟩, ?_⟩
      have hseq : periodicSeq hl w = constOneSidedFull (w ⟨0, hl⟩) := by
        ext n; simp [hconst ⟨n % l, Nat.mod_lt n hl⟩]
      have hshift : ∀ m : ℕ, σ^[m] (constOneSidedFull (w ⟨0, hl⟩)) =
          constOneSidedFull (w ⟨0, hl⟩) := fun m ↦ by
        ext n; simp [σ, oneSidedMarkovShift_iterate_val_apply]
      have hs (g : OneSidedMarkovSpace (FullRel (Fin N)) → ℝ) :
          ∑ m ∈ Finset.range l, g (σ^[m] (constOneSidedFull (w ⟨0, hl⟩))) =
            (l : ℝ) * g (constOneSidedFull (w ⟨0, hl⟩)) := by
        simp [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hseq, birkhoffSum, birkhoffSum, hs ψ, hs φ,
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hl.ne')]
    · left
      have hadj : ∃ (j₀ : ℕ) (hj₀ : j₀ < l),
          w ⟨j₀, hj₀⟩ ≠ w ⟨(j₀ + 1) % l, Nat.mod_lt _ hl⟩ := by
        by_contra hall; push Not at hall
        refine hconst fun ⟨jv, hjv⟩ ↦ ?_
        induction jv with
        | zero => rfl
        | succ m ih =>
          have hm_lt : m < l := Nat.lt_of_succ_lt hjv
          have hstep := hall m hm_lt
          rw [show (⟨(m + 1) % l, Nat.mod_lt _ hl⟩ : Fin l) = ⟨m + 1, hjv⟩ from
            Fin.ext (Nat.mod_eq_of_lt hjv)] at hstep
          exact hstep.symm.trans (ih hm_lt)
      obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hadj
      have hl2 : 2 ≤ l := by
        by_contra hlt2; have hl1 : l = 1 := by omega
        subst hl1; have hj0 : j₀ = 0 := by omega
        subst hj0; exact hj₀_ne rfl
      let w' : Fin l → Fin N := fun j ↦ w ⟨(j.1 + j₀) % l, Nat.mod_lt _ hl⟩
      have hw'_01 : w' ⟨0, hl⟩ ≠ w' ⟨1, hl2⟩ := by
        simpa [w', Nat.zero_add, Nat.mod_eq_of_lt hj₀_lt, Nat.add_comm 1 j₀] using hj₀_ne
      have hseq' : periodicSeq hl w' = σ^[j₀] (periodicSeq hl w) := by
        ext n
        simp only [periodicSeq_val_apply, w', σ, oneSidedMarkovShift_iterate_val_apply,
          Nat.mod_add_mod]
      have hrat' : birkhoffSum σ ψ l (periodicSeq hl w') /
          birkhoffSum σ φ l (periodicSeq hl w') = 1 := by
        by_cases hl3 : 3 ≤ l
        · let τ : Word (Fin N) := List.ofFn w'
          simpa [τ, periodicOneSidedSeq_ofFn_eq_periodicSeq hl w'] using
            periodic_word_ratio_eq_one hN h hord hρ hψ hno hc₁ hc₂ hgibbs hk_odd hL_pos hT hω₀ τ
              (by simp [τ, hl3]) (by simpa [τ] using hw'_01)
        · have hl2_eq : l = 2 := by omega
          subst hl2_eq
          let u : Word (Fin N) := List.ofFn w'; let τ : Word (Fin N) := u ++ u
          have hτ : 3 ≤ τ.length := by simp [τ, u]
          have hτ01 : τ[0]'(by omega) ≠ τ[1]'(by omega) := by
            simp only [τ, List.getElem_append_left (by simp [u] : 0 < u.length),
              List.getElem_append_left (by simp [u] : 1 < u.length), u, List.getElem_ofFn]
            exact hw'_01
          have h1 := periodic_word_ratio_eq_one hN h hord hρ hψ hno hc₁ hc₂ hgibbs
            hk_odd hL_pos hT hω₀ τ hτ hτ01
          have hper2 : periodicOneSidedSeq (by omega : 0 < τ.length) = periodicSeq hl w' := by
            rw [periodicOneSidedSeq_append_self u (by simp [u]),
              periodicOneSidedSeq_ofFn_eq_periodicSeq hl w']
          dsimp only at h1
          rwa [hper2, show τ.length = 2 + 2 by simp [τ, u],
            birkhoffSum_add_right_apply σ ψ 2 2 (periodicSeq hl w'),
            birkhoffSum_add_right_apply σ φ 2 2 (periodicSeq hl w'),
            (isPeriodicPt_periodicSeq hl w').eq, ← two_mul, ← two_mul,
            mul_div_mul_left _ _ two_ne_zero] at h1
      rwa [hseq', birkhoffSum_periodicSeq_shift, birkhoffSum_periodicSeq_shift] at hrat'
  obtain ⟨hcoh_dim, hsing⟩ := isFullShiftCohomologous_dimH_of_finite_periodicBirkhoffRatios
    h hρ hψ hP 1 (Sfin.finite_toSet.subset hsub)
  let τ₀ : Word (Fin N) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
  have hrat1 := periodic_word_ratio_eq_one hN h hord hρ hψ hno hc₁ hc₂ hgibbs hk_odd hL_pos hT hω₀
    τ₀ (by simp [τ₀]) (by simp [τ₀, Fin.ext_iff])
  have hmem_rat : (1 : ℝ) ∈ periodicBirkhoffRatios φ ψ 1 := by
    refine ⟨τ₀.length, by simp [τ₀], by simp [τ₀], wordToFin τ₀, ?_⟩
    have hseq0 : periodicSeq (by simp [τ₀] : 0 < τ₀.length) (wordToFin τ₀) =
        periodicOneSidedSeq (by simp [τ₀] : 0 < τ₀.length) := by
      ext n; simp
    rw [hseq0, hrat1]
  rw [hsing, Set.mem_singleton_iff] at hmem_rat
  rw [← hmem_rat, one_smul] at hcoh_dim
  exact hnotcoh hcoh_dim

end OrderedNoPositiveDerivative

/-! ### Section 3: Main Theorems (Proposition 3.8, Theorem 3.1, Corollary 4.1) -/

section MainResults

/-- **Proposition 3.8**: for a finitely generated 1D conformal IFS
on `Icc a b` with the OSC, a zero-pressure `ρ`-Hölder potential `ψ` not cohomologous to
`oneDimGeometricPotential h`, and a Gibbs measure `μ`, the distribution function
`F := cdf (μ.map (fun ω ↦ h.codingMap ω.1))` cannot have a nonzero finite limit
`lim_{y → x} (F y - F x) / (y - x)^k = L ≠ 0` for any `k : ℕ` and `x : ℝ`. -/
theorem no_nonzero_tendsto_div_pow_sub_cdf {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) :
    ∀ (k : ℕ) (x L : ℝ), L ≠ 0 →
      ¬ Tendsto (fun y ↦
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) y -
          cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) x) /
            (y - x) ^ k) (𝓝[≠] x) (𝓝 L) := by
  let N := Fintype.card ι
  have hN : 2 ≤ N := Fintype.one_lt_card
  have hnt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  let e : Fin N ≃ ι := equivFinOrdered Φ a b
  let h' : IsConformalIFS (Φ ∘ e) (Icc a b) V := isConformalIFS_reindex h e
  have hP' : sftTopologicalPressure (FullRel (Fin N)) (ψ ∘ mapOneSidedSeq e) = 0 := by
    rw [sftTopologicalPressure_reindex e, hP]
  have hnotcoh' :
      ¬ IsFullShiftCohomologous (ψ ∘ mapOneSidedSeq e) (oneDimGeometricPotential h') := by
    rw [show oneDimGeometricPotential h' = oneDimGeometricPotential h ∘ mapOneSidedSeq e from
      funext fun ω ↦ oneDimGeometricPotential_reindex e h h' ω]
    exact not_isFullShiftCohomologous_reindex hnotcoh e
  have hmap_eq : (μ.map (mapOneSidedSeq e.symm)).map
        (fun ω : OneSidedMarkovSpace (FullRel (Fin N)) ↦ h'.codingMap ω.1) =
      μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1) := by
    rw [Measure.map_map (measurable_codingMap_oneSided h') (measurable_mapOneSidedSeq e.symm)]
    congr 1; ext y; simp only [Function.comp_apply, codingMap_reindex e h h']
    congr 1; ext n; simp [mapOneSidedSeq]
  have hμ' : IsOneSidedGibbsMeasure (FullRel (Fin N)) (ψ ∘ mapOneSidedSeq e) 0
      (μ.map (mapOneSidedSeq e.symm)) := isOneSidedGibbsMeasure_reindex hμ e
  have _ : IsProbabilityMeasure (μ.map (mapOneSidedSeq e.symm)) := hμ'.1
  have hψ' := isOneSidedHolder_reindex hψ e
  have hno' := noAtoms_map_codingMap h' hμ' hψ' hρ
  obtain ⟨c₁, hc₁, c₂, hc₂, hgibbs⟩ := hμ'.exists_pos_mul_bounds
  have hgibbs' : ∀ (n : ℕ) (z : OneSidedMarkovSpace (FullRel (Fin N))),
      c₁ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N)))
          (ψ ∘ mapOneSidedSeq e) n z) ≤
        (μ.map (mapOneSidedSeq e.symm)).real
          (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ∧
      (μ.map (mapOneSidedSeq e.symm)).real
          (oneSidedCylinder (FullRel (Fin N)) (fun j : Fin n ↦ z.1 j.1)) ≤
        c₂ * Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel (Fin N)))
          (ψ ∘ mapOneSidedSeq e) n z) := fun n z ↦ by
    simpa [neg_zero, zero_mul, zero_add] using hgibbs n z
  intro k x L hL
  rw [← hmap_eq]
  exact no_nonzero_tendsto_div_pow_sub_cdf_ordered hN h' (ordered_branches_of_equivFinOrdered h)
    hρ hψ' hP' hnotcoh' hno' hc₁ hc₂ hgibbs' k x L hL

/-- **Theorem 3.1**, pointwise equality `α_F(t) = α̃_F(t)` at every `t : ℝ`. -/
theorem pointwiseHolderExponent_cdf_apply_eq {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (t : ℝ) :
    MeasureTheory.pointwiseHolderExponent
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) t =
      Real.simplePointwiseHolderExponent
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) t := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  let ν := μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_map_codingMap h
  have hno := no_nonzero_tendsto_div_pow_sub_cdf h hρ hψ hP hnotcoh hμ
  rw [ProbabilityTheory.pointwiseHolderExponent_cdf_eq_lowerPointwiseDim_of_odd_no_pos_limit ν
      fun k _ L hL ↦ hno k t L hL.ne',
    ProbabilityTheory.simplePointwiseHolderExponent_cdf_eq_lowerPointwiseDim ν t]

/-- **Theorem 3.1**, function-level equality `α_F = α̃_F`. -/
theorem pointwiseHolderExponent_cdf_eq_simplePointwiseHolderExponent {ι : Type*} [Fintype ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) :
    MeasureTheory.pointwiseHolderExponent
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) =
      Real.simplePointwiseHolderExponent
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) :=
  funext fun t ↦ pointwiseHolderExponent_cdf_apply_eq h hρ hψ hP hnotcoh hμ t

/-- Equality of polynomial and simple pointwise Hölder level sets `E_F(α) = Ẽ_F(α)`. -/
theorem pointwiseHolderLevelSet_cdf_eq_simplePointwiseHolderLevelSet {ι : Type*} [Fintype ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (α : ℝ) :
    Real.pointwiseHolderLevelSet
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) α =
      Real.simplePointwiseHolderLevelSet
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) α := by
  ext t
  simp only [Real.mem_pointwiseHolderLevelSet, Real.mem_simplePointwiseHolderLevelSet,
    pointwiseHolderExponent_cdf_apply_eq h hρ hψ hP hnotcoh hμ t]

/-- Identification `E_F(α) = lowerPointwiseDimLevelSet (μ.map π) α` under Theorem 3.1. -/
theorem pointwiseHolderLevelSet_cdf_eq_lowerPointwiseDimLevelSet {ι : Type*} [Fintype ι]
    [Nontrivial ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (α : ℝ) :
    Real.pointwiseHolderLevelSet
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) α =
      lowerPointwiseDimLevelSet
        (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) α := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  have hprob_ν : IsProbabilityMeasure
      (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1)) :=
    isProbabilityMeasure_map_codingMap h
  rw [pointwiseHolderLevelSet_cdf_eq_simplePointwiseHolderLevelSet h hρ hψ hP hnotcoh hμ α,
    ProbabilityTheory.simplePointwiseHolderLevelSet_cdf_eq _ α]

/-- **Corollary 4.1**, spectrum branch on `[α₋, α₊]`. -/
theorem dimH_pointwiseHolderLevelSet_cdf_eq_of_mem_Icc {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) {α : ℝ}
    (hα : α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    dimH (Real.pointwiseHolderLevelSet
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) α) =
      ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α) := by
  rw [pointwiseHolderLevelSet_cdf_eq_lowerPointwiseDimLevelSet h hρ hψ hP hnotcoh hμ α]
  exact Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq_of_mem_Icc h hμ hψ hρ hα

/-- **Corollary 4.1**, emptiness outside `[α₋, α₊]`. -/
theorem pointwiseHolderLevelSet_cdf_eq_empty_of_notMem_Icc {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) {α : ℝ}
    (hα : α ∉ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
      (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)) :
    Real.pointwiseHolderLevelSet
      (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) α = ∅ := by
  rw [pointwiseHolderLevelSet_cdf_eq_lowerPointwiseDimLevelSet h hρ hψ hP hnotcoh hμ α]
  exact Dynamics.lowerPointwiseDimLevelSet_map_codingMap_eq_empty_of_notMem_Icc h hμ hψ hρ hα

/-- **Corollary 4.1**, unified multifractal spectrum formula. -/
theorem dimH_pointwiseHolderLevelSet_cdf_eq {ι : Type*} [Fintype ι] [Nontrivial ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Φ : ι → ℝ → ℝ} {a b : ℝ} {V : Set ℝ} (h : IsConformalIFS Φ (Icc a b) V)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hP : sftTopologicalPressure (FullRel ι) ψ = 0)
    (hnotcoh : ¬ IsFullShiftCohomologous ψ (oneDimGeometricPotential h))
    {μ : Measure (OneSidedMarkovSpace (FullRel ι))}
    (hμ : IsOneSidedGibbsMeasure (FullRel ι) ψ 0 μ) (α : ℝ) :
    dimH (Real.pointwiseHolderLevelSet
        (cdf (μ.map (fun ω : OneSidedMarkovSpace (FullRel ι) ↦ h.codingMap ω.1))) α) =
      if α ∈ Icc (birkhoffRatioLower (oneDimGeometricPotential h) ψ)
        (birkhoffRatioUpper (oneDimGeometricPotential h) ψ)
      then ENNReal.ofReal (sftBetaStar (FullRel ι) (oneDimGeometricPotential h) ψ α)
      else 0 := by
  rw [pointwiseHolderLevelSet_cdf_eq_lowerPointwiseDimLevelSet h hρ hψ hP hnotcoh hμ α]
  exact Dynamics.dimH_lowerPointwiseDimLevelSet_map_codingMap_eq h hμ hψ hρ α

end MainResults

end Papers.arxiv_2509_11527
