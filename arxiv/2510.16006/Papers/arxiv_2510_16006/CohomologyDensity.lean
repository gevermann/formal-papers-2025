module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Kozyreva, V. V. Ryzhikov, "Generic
   extensions are recurrent for aperiodic probability automorphisms", arXiv:2510.16006,
   https://arxiv.org/abs/2510.16006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16006.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Density of the Cohomology Class of the Trivial Extension

This module formalizes Section 2 (Lemma 1) of Kozyreva and Ryzhikov (`arXiv:2510.16006`,
`kr.tex`): for an aperiodic measure-algebra automorphism `S` on a
standard probability space `(Ω, μ)`, the vertical cohomology class of the direct product
`prodHom S 1` (`S × Id`) is dense in `MeasureTheory.MeasureAlgebraAut.skewExtensions S` (`Ext(S)`).

## Main declarations

- `Papers.«arxiv-2510.16006».exists_finset_rect_dist_lt`: `L¹` approximation of any element of
  `MeasureAlgebra (μ.prod μ)` by a finite union of measurable rectangles.
- `Papers.«arxiv-2510.16006».exists_vertical_conj_prodHom_one_near`: explicit Rokhlin-tower
  construction of a vertical automorphism `J ∈ verticalAutomorphisms μ` such that
  `J⁻¹ * prodHom S 1 * J` approximates a given `R ∈ skewExtensions S` on any finite family of
  elements of `MeasureAlgebra (μ.prod μ)`.
- `Papers.«arxiv-2510.16006».lemma_1_dense_trivialCohomologyClass`: Lemma 1 of the paper —
  `Dense (trivialCohomologyClass S)` in `↥(MeasureAlgebraAut.skewExtensions S)` whenever
  `MeasureAlgebraAut.IsAperiodic S`.

## Source correspondence

`kr.tex` (`arXiv:2510.16006v1`):
- Section 2, Lemma 1 (`kr.tex:115-145`): `lemma_1_dense_trivialCohomologyClass`.
-/

public section

namespace Papers.arxiv_2510_16006

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal symmDiff Topology

section RectangleApproximation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
private lemma compl_iUnion_rect_eq {L : ℕ} (A B : Fin L → Set Ω) :
    (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)ᶜ =
      ⋃ k : Fin (2 ^ L),
        (⋂ ℓ : Fin L,
          if (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin L → Bool) = 2 ^ L)).symm k ℓ
          then (A ℓ)ᶜ else A ℓ) ×ˢ
        (⋂ ℓ : Fin L,
          if (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin L → Bool) = 2 ^ L)).symm k ℓ
          then univ else (B ℓ)ᶜ) := by
  let e : (Fin L → Bool) ≃ Fin (2 ^ L) := Fintype.equivFinOfCardEq (by simp)
  change (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)ᶜ =
    ⋃ k : Fin (2 ^ L),
      (⋂ ℓ : Fin L, if e.symm k ℓ then (A ℓ)ᶜ else A ℓ) ×ˢ
      (⋂ ℓ : Fin L, if e.symm k ℓ then univ else (B ℓ)ᶜ)
  ext ⟨x, y⟩
  simp only [mem_compl_iff, mem_iUnion, mem_prod, mem_iInter, not_exists]
  refine ⟨fun h ↦ ?_, fun ⟨k, hx, hy⟩ ℓ hmem ↦ ?_⟩
  · classical
    let f : Fin L → Bool := fun ℓ ↦ decide (x ∉ A ℓ)
    refine ⟨e f, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · rw [e.symm_apply_apply]
      by_cases hxA : x ∈ A ℓ <;> simp [f, hxA]
    · rw [e.symm_apply_apply]
      by_cases hxA : x ∈ A ℓ
      · simp only [f, hxA, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          mem_compl_iff]
        exact fun hyB ↦ h ℓ ⟨hxA, hyB⟩
      · simp [f, hxA]
  · have hxℓ := hx ℓ
    have hyℓ := hy ℓ
    cases hbool : e.symm k ℓ
    · simp only [hbool, Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hyℓ
      exact hyℓ hmem.2
    · simp only [hbool, ↓reduceIte, mem_compl_iff] at hxℓ
      exact hxℓ hmem.1

private lemma approxRect_iUnion_fin {N : ℕ} (L : Fin N → ℕ)
    (A B : ∀ n : Fin N, Fin (L n) → Set Ω)
    (hA : ∀ n ℓ, MeasurableSet (A n ℓ)) (hB : ∀ n ℓ, MeasurableSet (B n ℓ)) :
    ∃ (M : ℕ) (C D : Fin M → Set Ω),
      (∀ m, MeasurableSet (C m)) ∧ (∀ m, MeasurableSet (D m)) ∧
      (⋃ n : Fin N, ⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ) = ⋃ m : Fin M, C m ×ˢ D m := by
  classical
  let SigmaIdx := Σ n : Fin N, Fin (L n)
  let M : ℕ := Fintype.card SigmaIdx
  let e : SigmaIdx ≃ Fin M := Fintype.equivFin SigmaIdx
  refine ⟨M, fun m ↦ A (e.symm m).1 (e.symm m).2, fun m ↦ B (e.symm m).1 (e.symm m).2,
    fun m ↦ hA _ _, fun m ↦ hB _ _, ?_⟩
  ext p
  simp only [mem_iUnion]
  refine ⟨fun ⟨n, ℓ, hp⟩ ↦ ⟨e ⟨n, ℓ⟩, by rw [e.symm_apply_apply]; exact hp⟩,
    fun ⟨m, hp⟩ ↦ ⟨(e.symm m).1, (e.symm m).2, hp⟩⟩

private lemma exists_finset_rect_measure_symmDiff_lt (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (L : ℕ) (A B : Fin L → Set Ω),
      (∀ ℓ, MeasurableSet (A ℓ)) ∧ (∀ ℓ, MeasurableSet (B ℓ)) ∧
      (μ.prod μ) (E ∆ (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)) < ε := by
  revert ε
  induction E, hE using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    intro ε hε
    refine ⟨0, Fin.elim0, Fin.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0, ?_⟩
    have hemp : (μ.prod μ) ((∅ : Set (Ω × Ω)) ∆ ⋃ ℓ : Fin 0,
        (Fin.elim0 ℓ : Set Ω) ×ˢ (Fin.elim0 ℓ : Set Ω)) = 0 := by
      have hset : ((∅ : Set (Ω × Ω)) ∆ ⋃ ℓ : Fin 0,
          (Fin.elim0 ℓ : Set Ω) ×ˢ (Fin.elim0 ℓ : Set Ω)) = ∅ := by
        ext p; simp
      rw [hset]; exact measure_empty
    exact hemp ▸ hε
  | basic s hs =>
    intro ε hε
    rcases hs with ⟨A₀, hA₀, B₀, hB₀, rfl⟩
    refine ⟨1, fun _ ↦ A₀, fun _ ↦ B₀, fun _ ↦ hA₀, fun _ ↦ hB₀, ?_⟩
    have hemp : (μ.prod μ) ((A₀ ×ˢ B₀) ∆ ⋃ _ℓ : Fin 1, A₀ ×ˢ B₀) = 0 := by
      have hset : ((A₀ ×ˢ B₀) ∆ ⋃ _ℓ : Fin 1, A₀ ×ˢ B₀) = ∅ := by
        ext p
        simp only [mem_symmDiff, mem_iUnion, exists_const, and_not_self, or_self,
          mem_empty_iff_false]
      rw [hset]; exact measure_empty
    exact hemp ▸ hε
  | compl t ht ih =>
    intro ε hε
    obtain ⟨L, A, B, hA, hB, hlt⟩ := ih hε
    let e : (Fin L → Bool) ≃ Fin (2 ^ L) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨2 ^ L,
      fun k ↦ ⋂ ℓ : Fin L, if e.symm k ℓ then (A ℓ)ᶜ else A ℓ,
      fun k ↦ ⋂ ℓ : Fin L, if e.symm k ℓ then univ else (B ℓ)ᶜ,
      fun k ↦ MeasurableSet.iInter fun ℓ ↦ by cases e.symm k ℓ <;> simp [hA ℓ],
      fun k ↦ MeasurableSet.iInter fun ℓ ↦ by cases e.symm k ℓ <;> simp [hB ℓ], ?_⟩
    rw [← compl_iUnion_rect_eq A B, compl_symmDiff_compl]
    exact hlt
  | iUnion f _ hfm ih =>
    intro ε hε
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    let g : ℕ → Set (Ω × Ω) := fun N ↦ ⋃ n ∈ Finset.range N, f n
    have hg_mono : Monotone g := fun a b hab ↦
      biUnion_mono (Finset.range_mono hab) fun _ _ ↦ Subset.rfl
    have hg_union : (⋃ N : ℕ, g N) = ⋃ n : ℕ, f n := by
      ext p
      simp only [g, mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, n, _, hp⟩ ↦ ⟨n, hp⟩, fun ⟨n, hp⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hp⟩⟩
    have hg_meas : ∀ N : ℕ, MeasurableSet (g N) := fun N ↦
      Finset.measurableSet_biUnion _ fun n _ ↦ hfm n
    have htend : Tendsto (fun N : ℕ ↦ (μ.prod μ) (g N)) atTop (𝓝 ((μ.prod μ) (⋃ n, f n))) := by
      rw [← hg_union]
      exact tendsto_measure_iUnion_atTop hg_mono
    have hfin : (μ.prod μ) (⋃ n, f n) ≠ ∞ := measure_ne_top (μ.prod μ) _
    have hlt_tail : ∀ᶠ N : ℕ in atTop, (μ.prod μ) ((⋃ n, f n) \ g N) < ε / 2 := by
      have hsub_sub : ∀ N : ℕ, g N ⊆ ⋃ n, f n := fun N ↦
        iUnion₂_subset fun n _ ↦ subset_iUnion f n
      have htend_diff : Tendsto (fun N : ℕ ↦ (μ.prod μ) ((⋃ n, f n) \ g N)) atTop (𝓝 0) := by
        have hrew : (fun N : ℕ ↦ (μ.prod μ) ((⋃ n, f n) \ g N)) =
            fun N : ℕ ↦ (μ.prod μ) (⋃ n, f n) - (μ.prod μ) (g N) :=
          funext fun N ↦ measure_sdiff (hsub_sub N) (hg_meas N).nullMeasurableSet
            (measure_ne_top (μ.prod μ) _)
        rw [hrew, ← tsub_self ((μ.prod μ) (⋃ n, f n))]
        exact ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl hfin)
      exact htend_diff (Iio_mem_nhds hε2)
    obtain ⟨N, hN_tail⟩ := hlt_tail.exists
    rcases eq_or_ne N 0 with rfl | hN0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0, ?_⟩
      have hg0 : g 0 = ∅ := by simp [g]
      have hset2 : (⋃ ℓ : Fin 0, (Fin.elim0 ℓ : Set Ω) ×ˢ (Fin.elim0 ℓ : Set Ω)) = ∅ := by
        ext p; simp
      have hset3 : ((⋃ i, f i) ∆ (∅ : Set (Ω × Ω))) = ⋃ i, f i := by ext p; simp [mem_symmDiff]
      rw [hg0, sdiff_empty] at hN_tail
      rw [hset2, hset3]
      exact hN_tail.trans_le ENNReal.half_le_self
    · have hN_pos : (0 : ℝ≥0∞) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hN_ne_top : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
      have hεN : 0 < (ε / 2) / N := ENNReal.div_pos hε2.ne' hN_ne_top
      choose L A B hA hB happrox using fun n : Fin N ↦ ih n.1 hεN
      obtain ⟨M, C, D, hC, hD, hU_eq⟩ := approxRect_iUnion_fin L A B hA hB
      refine ⟨M, C, D, hC, hD, ?_⟩
      rw [← hU_eq]
      have hsymm_sub : (⋃ n, f n) ∆ (⋃ n : Fin N, ⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ) ⊆
          ((⋃ n, f n) \ g N) ∪
            ⋃ n : Fin N, (f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) := by
        intro p hp
        rcases hp with ⟨hpU, hpV⟩ | ⟨hpV, hpU⟩
        · by_cases hpN : p ∈ g N
          · simp only [g, mem_iUnion, Finset.mem_range] at hpN
            rcases hpN with ⟨n, hnN, hfn⟩
            refine Or.inr (mem_iUnion.mpr ⟨⟨n, hnN⟩, Or.inl ⟨hfn, fun hmem ↦ ?_⟩⟩)
            exact hpV (mem_iUnion.mpr ⟨⟨n, hnN⟩, hmem⟩)
          · exact Or.inl ⟨hpU, hpN⟩
        · simp only [mem_iUnion] at hpV
          rcases hpV with ⟨n, ℓ, hn⟩
          refine Or.inr (mem_iUnion.mpr ⟨n, Or.inr ⟨mem_iUnion.mpr ⟨ℓ, hn⟩, fun hfn ↦ ?_⟩⟩)
          exact hpU (mem_iUnion.mpr ⟨n.1, hfn⟩)
      have hmeas_sum : (μ.prod μ)
          (⋃ n : Fin N, f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) < ε / 2 := by
        have hle : (μ.prod μ) (⋃ n : Fin N, f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) ≤
            ∑ n : Fin N, (μ.prod μ) (f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) :=
          measure_iUnion_fintype_le _ _
        let n₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
        have hn₀ : n₀ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ n₀
        have hsplit1 :
            (∑ n : Fin N, (μ.prod μ) (f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ))) =
              (μ.prod μ) (f n₀.1 ∆ (⋃ ℓ : Fin (L n₀), A n₀ ℓ ×ˢ B n₀ ℓ)) +
                ∑ n ∈ Finset.univ.erase n₀,
                  (μ.prod μ) (f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) :=
          (Finset.add_sum_erase _ _ hn₀).symm
        have hsplit2 : (∑ _n : Fin N, (ε / 2) / N) =
            (ε / 2) / N + ∑ _n ∈ Finset.univ.erase n₀, (ε / 2) / N :=
          (Finset.add_sum_erase _ _ hn₀).symm
        have hlt_sum :
            (∑ n : Fin N, (μ.prod μ) (f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ))) <
              ∑ _n : Fin N, (ε / 2) / N := by
          rw [hsplit1, hsplit2]
          exact ENNReal.add_lt_add_of_lt_of_le
            (ENNReal.sum_ne_top.mpr fun n _ ↦ measure_ne_top (μ.prod μ) _)
            (happrox n₀)
            (Finset.sum_le_sum fun n _ ↦ (happrox n).le)
        have hsum_eq : (∑ _n : Fin N, (ε / 2) / N) = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.mul_div_cancel hN_pos.ne' hN_ne_top]
        exact hle.trans_lt (hsum_eq ▸ hlt_sum)
      have hadd_lt : (μ.prod μ) ((⋃ n, f n) \ g N) +
          (μ.prod μ) (⋃ n : Fin N, f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) < ε / 2 + ε / 2 :=
        ENNReal.add_lt_add hN_tail hmeas_sum
      calc
        (μ.prod μ) ((⋃ n, f n) ∆ (⋃ n : Fin N, ⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ))
          ≤ (μ.prod μ) (((⋃ n, f n) \ g N) ∪
              ⋃ n : Fin N, f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) :=
              measure_mono hsymm_sub
        _ ≤ (μ.prod μ) ((⋃ n, f n) \ g N) +
              (μ.prod μ) (⋃ n : Fin N, f n.1 ∆ (⋃ ℓ : Fin (L n), A n ℓ ×ˢ B n ℓ)) :=
              measure_union_le _ _
        _ < ε / 2 + ε / 2 := hadd_lt
        _ = ε := ENNReal.add_halves ε

/-- Any element `q : MeasureAlgebra (μ.prod μ)` can be approximated within any `η > 0` by the
measure-algebra class of a finite union of measurable rectangles `⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ`. -/
theorem exists_finset_rect_dist_lt (q : MeasureAlgebra (μ.prod μ)) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (A B : Fin L → Set Ω) (hA : ∀ ℓ, MeasurableSet (A ℓ))
      (hB : ∀ ℓ, MeasurableSet (B ℓ)),
      dist q (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)
        (MeasurableSet.iUnion fun ℓ ↦ (hA ℓ).prod (hB ℓ))) < η := by
  induction q using MeasureAlgebra.ind with | _ E hE =>
  obtain ⟨L, A, B, hA, hB, hlt⟩ :=
    exists_finset_rect_measure_symmDiff_lt (μ := μ) E hE (ENNReal.ofReal_pos.mpr hη)
  refine ⟨L, A, B, hA, hB, ?_⟩
  rw [MeasureAlgebra.dist_mk_mk]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt

end RectangleApproximation

/-! ### 2. Rokhlin-Tower Coboundary Approximation and Density (Lemma 1) -/

section CohomologyDensityProof

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] in
private lemma inf_symmDiff_inf_le_right {α : Type*} [BooleanAlgebra α] (u v₁ v₂ : α) :
    (u ⊓ v₁) ∆ (u ⊓ v₂) ≤ v₁ ∆ v₂ := by
  rw [symmDiff_def, symmDiff_def, sup_le_iff]
  refine ⟨?_, ?_⟩
  · rw [sdiff_inf, sup_le_iff]
    refine ⟨?_, (sdiff_le_sdiff_right inf_le_right).trans le_sup_left⟩
    calc (u ⊓ v₁) \ u ≤ u \ u := sdiff_le_sdiff_right inf_le_left
      _ = ⊥ := sdiff_self
      _ ≤ v₁ ∆ v₂ := bot_le
  · rw [sdiff_inf, sup_le_iff]
    refine ⟨?_, (sdiff_le_sdiff_right inf_le_right).trans le_sup_right⟩
    calc (u ⊓ v₂) \ u ≤ u \ u := sdiff_le_sdiff_right inf_le_left
      _ = ⊥ := sdiff_self
      _ ≤ v₁ ∆ v₂ := bot_le

private lemma dist_skewProdAut_rect_le {S : MeasureAlgebraAut μ}
    {τ₁ τ₂ : Ω → MeasureAlgebraAut μ} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    {G : Set Ω} (hG : MeasurableSet G) (hagree : ∀ᵐ x ∂μ, x ∈ G → τ₁ x = τ₂ x)
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    dist (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
        (MeasureAlgebra.mk (μ.prod μ) (A ×ˢ B) (hA.prod hB)))
      (MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
        (MeasureAlgebra.mk (μ.prod μ) (A ×ˢ B) (hA.prod hB))) ≤ (μ Gᶜ).toReal := by
  rw [← MeasureAlgebra.fstProd_inf_sndProd μ A B hA hB,
    MeasureAlgebraAut.map_inf, MeasureAlgebraAut.map_inf,
    MeasureAlgebraAut.skewProdAut_fstProd, MeasureAlgebraAut.skewProdAut_fstProd]
  have hdist_le : dist (MeasureAlgebra.fstProd μ (S (MeasureAlgebra.mk μ A hA)) ⊓
        MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
          (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB)))
      (MeasureAlgebra.fstProd μ (S (MeasureAlgebra.mk μ A hA)) ⊓
        MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
          (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB))) ≤
      dist (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
          (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB)))
        (MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
          (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB))) := by
    rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
    have hfin : (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
        (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB)) ∆
        MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
        (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB))).measure ≠ ∞ := by
      induction (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
        (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB)) ∆
        MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
        (MeasureAlgebra.sndProd μ (MeasureAlgebra.mk μ B hB))) using MeasureAlgebra.ind with
      | _ E _ => rw [MeasureAlgebra.measure_mk]; exact measure_ne_top (μ.prod μ) E
    exact ENNReal.toReal_mono hfin
      (MeasureAlgebra.measure_mono (inf_symmDiff_inf_le_right _ _ _))
  refine hdist_le.trans ?_
  rw [← MeasureAlgebraAut.integral_dist_skewProdAut_sndProd S τ₁ τ₂ hτ₁ hτ₂]
  let b : MeasureAlgebra μ := MeasureAlgebra.mk μ B hB
  let φ : Ω → ℝ := fun x ↦ dist (τ₁ x b) (τ₂ x b)
  have hφ_meas : Measurable φ := by
    let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
    have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
    exact continuous_dist.measurable.comp
      (((MeasureAlgebraAut.continuous_eval b).measurable.comp hτ₁).prodMk
        ((MeasureAlgebraAut.continuous_eval b).measurable.comp hτ₂))
  have hφ_nonneg : ∀ x : Ω, 0 ≤ φ x := fun _ ↦ dist_nonneg
  have hφ_int : Integrable φ μ :=
    (integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg dist_nonneg, MeasureAlgebra.dist_eq]
        calc ((τ₁ x b ∆ τ₂ x b).measure).toReal
            ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top μ univ)
                ((MeasureAlgebra.measure_mono le_top).trans MeasureAlgebra.measure_top.le)
          _ = 1 := by simp)
  have hlint_le : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ μ Gᶜ := by
    have hae_le : (fun x ↦ ENNReal.ofReal (φ x)) ≤ᵐ[μ] Gᶜ.indicator 1 := by
      filter_upwards [hagree] with x hx
      by_cases hxG : x ∈ G
      · simp [φ, hxG, hx hxG]
      · have hxGc : x ∈ Gᶜ := hxG
        rw [indicator_of_mem hxGc, Pi.one_apply, ENNReal.ofReal_le_one]
        dsimp only [φ]
        rw [MeasureAlgebra.dist_eq]
        calc ((τ₁ x b ∆ τ₂ x b).measure).toReal
            ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top μ univ)
                ((MeasureAlgebra.measure_mono le_top).trans MeasureAlgebra.measure_top.le)
          _ = 1 := by simp
    calc ∫⁻ x, ENNReal.ofReal (φ x) ∂μ
        ≤ ∫⁻ x, Gᶜ.indicator 1 x ∂μ := lintegral_mono_ae hae_le
      _ = μ Gᶜ := lintegral_indicator_one hG.compl
  have hofReal_le : ENNReal.ofReal (∫ x, φ x ∂μ) ≤ μ Gᶜ := by
    rwa [ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nonneg)]
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ Gᶜ) hofReal_le
  rwa [ENNReal.toReal_ofReal (integral_nonneg hφ_nonneg)] at htoReal

omit [StandardBorelSpace Ω] in
private lemma dist_sup_le_measureAlgebra {ν : Measure (Ω × Ω)} [IsFiniteMeasure ν]
    (x₁ x₂ y₁ y₂ : MeasureAlgebra ν) :
    dist (x₁ ⊔ y₁) (x₂ ⊔ y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  have hsub : (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
    rw [symmDiff_def, sup_le_iff, sdiff_le_iff, sdiff_le_iff]
    refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
    · exact (le_symmDiff_sup_right x₁ x₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_right y₁ y₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
    · exact (le_symmDiff_sup_left x₁ x₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_left y₁ y₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h1 := MeasureAlgebra.measure_mono hsub
  have h2 : ((x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)).measure ≤ (x₁ ∆ x₂).measure + (y₁ ∆ y₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (x₁ ∆ x₂) (y₁ ∆ y₂)).le
  have hf1 : (x₁ ∆ x₂).measure ≠ ∞ := by
    induction (x₁ ∆ x₂) using MeasureAlgebra.ind with | _ A _ =>
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top ν A
  have hf2 : (y₁ ∆ y₂).measure ≠ ∞ := by
    induction (y₁ ∆ y₂) using MeasureAlgebra.ind with | _ B _ =>
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top ν B
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

private lemma dist_skewProdAut_finset_rect_le {S : MeasureAlgebraAut μ}
    {τ₁ τ₂ : Ω → MeasureAlgebraAut μ} (hτ₁ : Measurable τ₁) (hτ₂ : Measurable τ₂)
    {G : Set Ω} (hG : MeasurableSet G) (hagree : ∀ᵐ x ∂μ, x ∈ G → τ₁ x = τ₂ x)
    {L : ℕ} (A B : Fin L → Set Ω) (hA : ∀ ℓ, MeasurableSet (A ℓ))
    (hB : ∀ ℓ, MeasurableSet (B ℓ)) :
    dist (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
        (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)
          (MeasurableSet.iUnion fun ℓ ↦ (hA ℓ).prod (hB ℓ))))
      (MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
        (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)
          (MeasurableSet.iUnion fun ℓ ↦ (hA ℓ).prod (hB ℓ)))) ≤ L * (μ Gᶜ).toReal := by
  induction L with
  | zero =>
    simp only [iUnion_of_empty, MeasureAlgebra.mk_empty, MeasureAlgebraAut.map_bot, dist_self,
      CharP.cast_eq_zero, zero_mul, le_rfl]
  | succ L ih =>
    have hU_eq : (⋃ ℓ : Fin (L + 1), A ℓ ×ˢ B ℓ) =
        (⋃ ℓ : Fin L, A ℓ.castSucc ×ˢ B ℓ.castSucc) ∪ (A (Fin.last L) ×ˢ B (Fin.last L)) := by
      ext p
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
    have hU_meas1 : MeasurableSet (⋃ ℓ : Fin L, A ℓ.castSucc ×ˢ B ℓ.castSucc) :=
      MeasurableSet.iUnion fun ℓ ↦ (hA ℓ.castSucc).prod (hB ℓ.castSucc)
    have hU_meas2 : MeasurableSet (A (Fin.last L) ×ˢ B (Fin.last L)) :=
      (hA (Fin.last L)).prod (hB (Fin.last L))
    have hmk_eq : MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin (L + 1), A ℓ ×ˢ B ℓ)
          (MeasurableSet.iUnion fun ℓ ↦ (hA ℓ).prod (hB ℓ)) =
        MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ.castSucc ×ˢ B ℓ.castSucc) hU_meas1 ⊔
          MeasureAlgebra.mk (μ.prod μ) (A (Fin.last L) ×ˢ B (Fin.last L)) hU_meas2 := by
      rw [← MeasureAlgebra.mk_union, MeasureAlgebra.mk_eq_mk_iff, hU_eq, symmDiff_self]
      exact measure_empty
    rw [hmk_eq, MeasureAlgebraAut.map_sup, MeasureAlgebraAut.map_sup]
    have h1 := ih (fun ℓ ↦ A ℓ.castSucc) (fun ℓ ↦ B ℓ.castSucc)
      (fun ℓ ↦ hA ℓ.castSucc) (fun ℓ ↦ hB ℓ.castSucc)
    have h2 := dist_skewProdAut_rect_le (S := S) hτ₁ hτ₂ hG hagree
      (A (Fin.last L)) (B (Fin.last L)) (hA (Fin.last L)) (hB (Fin.last L))
    have htri := dist_sup_le_measureAlgebra
      (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
        (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ.castSucc ×ˢ B ℓ.castSucc) hU_meas1))
      (MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
        (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ.castSucc ×ˢ B ℓ.castSucc) hU_meas1))
      (MeasureAlgebraAut.skewProdAut S τ₁ hτ₁
        (MeasureAlgebra.mk (μ.prod μ) (A (Fin.last L) ×ˢ B (Fin.last L)) hU_meas2))
      (MeasureAlgebraAut.skewProdAut S τ₂ hτ₂
        (MeasureAlgebra.mk (μ.prod μ) (A (Fin.last L) ×ˢ B (Fin.last L)) hU_meas2))
    push_cast
    linarith

private noncomputable def rokhlinCoboundary
    (s s_inv : Ω → Ω) (τ : Ω → MeasureAlgebraAut μ) (N : ℕ) (B : Set Ω) :
    Ω → MeasureAlgebraAut μ :=
  (List.finRange N).foldr
    (fun (j : Fin N) (f : Ω → MeasureAlgebraAut μ) (x : Ω) ↦
      @ite _ (x ∈ s^[j.1] '' B) (Classical.propDecidable _)
        (MeasureAlgebraAut.skewCocycle s τ (s_inv^[j.1] x) j.1)⁻¹
        (f x))
    (fun _ ↦ 1)

private lemma measurable_rokhlinCoboundary
    {s s_inv : Ω → Ω} (hs : Measurable s) (hs_inv : Measurable s_inv)
    {τ : Ω → MeasureAlgebraAut μ} (hτ : Measurable τ)
    (N : ℕ) (B : Set Ω) (hmeas : ∀ j : Fin N, MeasurableSet (s^[j.1] '' B)) :
    Measurable (rokhlinCoboundary s s_inv τ N B) := by
  classical
  let step : Fin N → (Ω → MeasureAlgebraAut μ) → (Ω → MeasureAlgebraAut μ) :=
    fun j f x ↦ if x ∈ s^[j.1] '' B then
      (MeasureAlgebraAut.skewCocycle s τ (s_inv^[j.1] x) j.1)⁻¹ else f x
  have hstep : ∀ j f, Measurable f → Measurable (step j f) := fun j f hf ↦ by
    refine Measurable.ite (hmeas j) ?_ hf
    exact ((MeasureAlgebraAut.measurable_skewCocycle hs hτ j.1).comp
      (hs_inv.iterate j.1)).inv
  have hfold : ∀ l : List (Fin N), Measurable (l.foldr step (fun _ ↦ 1)) := by
    intro l
    induction l with
    | nil => exact measurable_const
    | cons j js ih => exact hstep j _ ih
  have hcongr : rokhlinCoboundary s s_inv τ N B =
      (List.finRange N).foldr step (fun _ ↦ 1) := by
    dsimp only [rokhlinCoboundary]
  rw [hcongr]
  exact hfold (List.finRange N)

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
private lemma rokhlinCoboundary_apply_of_mem
    {s s_inv : Ω → Ω} {τ : Ω → MeasureAlgebraAut μ} {N : ℕ} {B : Set Ω}
    (hdisj : Pairwise (Disjoint on fun j : Fin N ↦ s^[j.1] '' B))
    {j : Fin N} {x : Ω} (hx : x ∈ s^[j.1] '' B) :
    rokhlinCoboundary s s_inv τ N B x =
      (MeasureAlgebraAut.skewCocycle s τ (s_inv^[j.1] x) j.1)⁻¹ := by
  classical
  let step : Fin N → (Ω → MeasureAlgebraAut μ) → (Ω → MeasureAlgebraAut μ) :=
    fun k f y ↦ if y ∈ s^[k.1] '' B then
      (MeasureAlgebraAut.skewCocycle s τ (s_inv^[k.1] y) k.1)⁻¹ else f y
  have hfold : ∀ (l : List (Fin N)), j ∈ l →
      (l.foldr step (fun _ ↦ 1)) x =
        (MeasureAlgebraAut.skewCocycle s τ (s_inv^[j.1] x) j.1)⁻¹ := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons k ks ih =>
      simp only [List.foldr_cons, step]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hx]
      · have hnot : x ∉ s^[k.1] '' B :=
          Set.disjoint_right.mp (hdisj hkj) hx
        simp only [hnot, ↓reduceIte]
        exact ih (List.mem_of_ne_of_mem hkj.symm hl)
  have hcongr : rokhlinCoboundary s s_inv τ N B x =
      ((List.finRange N).foldr step (fun _ ↦ 1)) x := by
    dsimp only [rokhlinCoboundary]
  rw [hcongr]
  exact hfold (List.finRange N) (List.mem_finRange j)

/-- **Rokhlin-tower coboundary approximation**: for an aperiodic automorphism `S`, any
`R ∈ skewExtensions S`, any finite family `q : Fin K → MeasureAlgebra (μ.prod μ)`, and any
`δ > 0`, there exists `J ∈ verticalAutomorphisms μ` such that
`dist ((J⁻¹ * prodHom S 1 * J) (q k)) (R (q k)) < δ` and
`dist ((J⁻¹ * prodHom S 1 * J)⁻¹ (q k)) (R⁻¹ (q k)) < δ` for all `k : Fin K`. -/
theorem exists_vertical_conj_prodHom_one_near {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) [MeasureAlgebraAut.IsAperiodic S]
    {K : ℕ} (q : Fin K → MeasureAlgebra (μ.prod μ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J ∈ MeasureAlgebraAut.verticalAutomorphisms μ,
      ∀ k : Fin K,
        dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) (q k))
          ((R : MeasureAlgebraAut (μ.prod μ)) (q k)) < δ ∧
        dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ (q k))
          ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (q k)) < δ := by
  let τ : Ω → MeasureAlgebraAut μ := fiberAut R
  have hτ : Measurable τ := measurable_fiberAut R
  have hR_eq : MeasureAlgebraAut.skewProdAut S τ hτ = R := skewProdAut_fiberAut R
  let s : Ω → Ω := baseRealization S
  let s_inv : Ω → Ω := baseRealizationInv S
  have hs : MeasurePreserving s μ μ := measurePreserving_baseRealization S
  have hs_inv : MeasurePreserving s_inv μ μ := measurePreserving_baseRealizationInv S
  have hss : s_inv ∘ s =ᵐ[μ] id := baseRealizationInv_comp_ae S
  have hs's : s ∘ s_inv =ᵐ[μ] id := baseRealization_comp_inv_ae S
  have hs_alg := baseRealization_alg S
  have happrox_q : ∀ k : Fin K, ∃ (L : ℕ) (A B : Fin L → Set Ω)
      (hA : ∀ ℓ, MeasurableSet (A ℓ)) (hB : ∀ ℓ, MeasurableSet (B ℓ)),
      dist (q k) (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A ℓ ×ˢ B ℓ)
        (MeasurableSet.iUnion fun ℓ ↦ (hA ℓ).prod (hB ℓ))) < δ / 3 :=
    fun k ↦ exists_finset_rect_dist_lt (q k) (by positivity)
  choose L A B hA hB hq_dist using happrox_q
  let Lmax : ℕ := Finset.univ.sup L + 1
  have hLmax_pos : (0 : ℝ) < Lmax := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hL_le : ∀ k : Fin K, (L k : ℝ) ≤ Lmax := fun k ↦ by
    exact_mod_cast (Finset.le_sup (f := L) (Finset.mem_univ k)).trans (Nat.le_succ _)
  let η : ℝ := (δ / 3) / Lmax
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos hη)
  let N : ℕ := N₀ + 2
  have hN1 : 1 ≤ N := by omega
  have hN_inv : (1 : ℝ) / N < η / 2 := by
    have hle : (1 : ℝ) / N ≤ 1 / ((N₀ : ℝ) + 1) := by
      gcongr
      exact_mod_cast (show N₀ + 1 ≤ N by omega)
    exact hle.trans_lt (by simpa using hN₀)
  obtain ⟨Base, hBase_meas, hdisj, hmeas, hvol, hshift, hinv, herr⟩ :=
    MeasureAlgebraAut.IsAperiodic.exists_rokhlin_tower_of_realization S s s_inv hs hs_inv
      hss hs's hs_alg hN1 (ENNReal.ofReal_pos.mpr (half_pos hη))
  let σ : Ω → MeasureAlgebraAut μ := rokhlinCoboundary s s_inv τ N Base
  have hσ_meas : Measurable σ :=
    measurable_rokhlinCoboundary hs.measurable hs_inv.measurable hτ N Base hmeas
  let J : MeasureAlgebraAut (μ.prod μ) := MeasureAlgebraAut.skewProdAut 1 σ hσ_meas
  have hJ_mem : J ∈ MeasureAlgebraAut.verticalAutomorphisms μ :=
    MeasureAlgebraAut.skewProdAut_mem_skewExtensions 1 σ hσ_meas
  let τ1 : Ω → MeasureAlgebraAut μ := fun x ↦ (σ (s x))⁻¹ * 1 * σ x
  have hτ1_meas : Measurable τ1 :=
    (((hσ_meas.comp hs.measurable).inv.mul measurable_const).mul hσ_meas)
  have hconj_eq : J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J =
      MeasureAlgebraAut.skewProdAut S τ1 hτ1_meas := by
    rw [← MeasureAlgebraAut.skewProdAut_one_eq_prodHom S]
    exact MeasureAlgebraAut.skewProdAut_conj_of_realization s s_inv hs hs_inv hss hs's hs_alg
  let G : Set Ω := ⋃ j : Fin N, ⋃ (_ : j.1 + 1 < N), s^[j.1] '' Base
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hmeas j
  have hG_compl_lt : (μ Gᶜ).toReal < η := by
    let lastIdx : Fin N := ⟨N - 1, by omega⟩
    have hsub : Gᶜ ⊆ (univ \ ⋃ j : Fin N, s^[j.1] '' Base) ∪ (s^[lastIdx.1] '' Base) := by
      intro x hx
      by_cases hU : x ∈ ⋃ j : Fin N, s^[j.1] '' Base
      · simp only [mem_iUnion] at hU
        rcases hU with ⟨j, hj⟩
        have hj_not_lt : ¬ (j.1 + 1 < N) := fun hlt ↦
          hx (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hj⟩⟩)
        have hj_eq : j = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
        exact Or.inr (hj_eq ▸ hj)
      · exact Or.inl ⟨mem_univ x, hU⟩
    have hNBase : (N : ℝ) * (μ Base).toReal ≤ 1 := by
      have hsum : (∑ j : Fin N, μ (s^[j.1] '' Base)) = μ (⋃ j : Fin N, s^[j.1] '' Base) := by
        rw [measure_iUnion (fun i j hij ↦ hdisj hij) hmeas,
          tsum_eq_sum (s := Finset.univ) fun i hi ↦ (hi (Finset.mem_univ i)).elim]
      have hsum_eq : (∑ j : Fin N, μ (s^[j.1] '' Base)) = N • μ Base := by
        simp [hvol]
      have hle_one : N • μ Base ≤ 1 := by
        rw [← hsum_eq, hsum, ← measure_univ (μ := μ)]
        exact measure_mono (subset_univ _)
      have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hle_one
      simpa [nsmul_eq_mul] using htoReal
    have hlast_le : (μ (s^[lastIdx.1] '' Base)).toReal < η / 2 := by
      rw [hvol lastIdx]
      have hNpos : (0 : ℝ) < N := by positivity
      have hle : (μ Base).toReal ≤ 1 / N := (le_div_iff₀' hNpos).mpr hNBase
      exact hle.trans_lt hN_inv
    have herr_real : (μ (univ \ ⋃ j : Fin N, s^[j.1] '' Base)).toReal < η / 2 :=
      ENNReal.toReal_lt_of_lt_ofReal herr
    have hmeas_le : (μ Gᶜ).toReal ≤
        (μ (univ \ ⋃ j : Fin N, s^[j.1] '' Base)).toReal + (μ (s^[lastIdx.1] '' Base)).toReal := by
      have hf1 : μ (univ \ ⋃ j : Fin N, s^[j.1] '' Base) ≠ ∞ := measure_ne_top _ _
      have hf2 : μ (s^[lastIdx.1] '' Base) ≠ ∞ := measure_ne_top _ _
      rw [← ENNReal.toReal_add hf1 hf2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    linarith
  have hagree : ∀ᵐ x ∂μ, x ∈ G → τ1 x = τ x := by
    filter_upwards [hss] with x hx_ss hxG
    simp only [G, mem_iUnion, exists_prop] at hxG
    rcases hxG with ⟨j, hjN, hxj⟩
    obtain ⟨hx₀B, hsjx⟩ := hinv j x hxj
    let x₀ : Ω := s_inv^[j.1] x
    let j1 : Fin N := ⟨j.1 + 1, hjN⟩
    have hsx_mem : s x ∈ s^[j1.1] '' Base := by
      refine ⟨x₀, hx₀B, ?_⟩
      change s^[j.1 + 1] (s_inv^[j.1] x) = s x
      rw [Function.iterate_succ_apply', hsjx]
    have hsx_inv : s_inv^[j1.1] (s x) = x₀ := by
      change s_inv^[j.1 + 1] (s x) = s_inv^[j.1] x
      rw [Function.iterate_succ_apply, show s_inv (s x) = x from hx_ss]
    have hσx : σ x = (MeasureAlgebraAut.skewCocycle s τ x₀ j.1)⁻¹ :=
      rokhlinCoboundary_apply_of_mem hdisj hxj
    have hσsx : σ (s x) = (MeasureAlgebraAut.skewCocycle s τ x₀ (j.1 + 1))⁻¹ := by
      change rokhlinCoboundary s s_inv τ N Base (s x) = _
      rw [rokhlinCoboundary_apply_of_mem hdisj hsx_mem, hsx_inv]
    simp only [τ1]
    rw [hσsx, hσx, inv_inv, mul_one, MeasureAlgebraAut.skewCocycle_succ, hsjx]
    group
  refine ⟨J, hJ_mem, fun k ↦ ?_⟩
  let U := MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin (L k), A k ℓ ×ˢ B k ℓ)
    (MeasurableSet.iUnion fun ℓ ↦ (hA k ℓ).prod (hB k ℓ))
  have htri_fwd : dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) (q k))
      ((R : MeasureAlgebraAut (μ.prod μ)) (q k)) < δ := by
    have h1 : dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) (q k))
        ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) U) < δ / 3 := by
      rw [(J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J).dist_apply]; exact hq_dist k
    have h2 : dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) U)
        ((R : MeasureAlgebraAut (μ.prod μ)) U) < δ / 3 := by
      rw [hconj_eq, ← hR_eq]
      have hle := dist_skewProdAut_finset_rect_le (S := S) hτ1_meas hτ hG_meas hagree
        (A k) (B k) (hA k) (hB k)
      have hmul : (L k : ℝ) * (μ Gᶜ).toReal < δ / 3 := by
        calc (L k : ℝ) * (μ Gᶜ).toReal
            ≤ Lmax * (μ Gᶜ).toReal := mul_le_mul_of_nonneg_right (hL_le k) ENNReal.toReal_nonneg
          _ < Lmax * η := mul_lt_mul_of_pos_left hG_compl_lt hLmax_pos
          _ = δ / 3 := mul_div_cancel₀ (δ / 3) hLmax_pos.ne'
      exact hle.trans_lt hmul
    have h3 : dist ((R : MeasureAlgebraAut (μ.prod μ)) U)
        ((R : MeasureAlgebraAut (μ.prod μ)) (q k)) < δ / 3 := by
      rw [(R : MeasureAlgebraAut (μ.prod μ)).dist_apply, dist_comm]; exact hq_dist k
    calc dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) (q k))
          ((R : MeasureAlgebraAut (μ.prod μ)) (q k))
        ≤ dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) (q k))
            ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) U) +
          dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J) U)
            ((R : MeasureAlgebraAut (μ.prod μ)) U) +
          dist ((R : MeasureAlgebraAut (μ.prod μ)) U)
            ((R : MeasureAlgebraAut (μ.prod μ)) (q k)) := dist_triangle4 _ _ _ _
      _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = δ := by ring
  have htri_inv : dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ (q k))
      ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (q k)) < δ := by
    have h1 : dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ (q k))
        ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ U) < δ / 3 := by
      rw [(J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹.dist_apply]; exact hq_dist k
    have h3 : dist ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ U)
        ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (q k)) < δ / 3 := by
      rw [(R : MeasureAlgebraAut (μ.prod μ))⁻¹.dist_apply, dist_comm]; exact hq_dist k
    have hinv_conj : (J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ =
        MeasureAlgebraAut.skewProdAut S⁻¹ (fun x ↦ (τ1 (s_inv x))⁻¹)
          (hτ1_meas.inv.comp hs_inv.measurable) := by
      rw [hconj_eq]
      exact MeasureAlgebraAut.skewProdAut_inv_of_realization s s_inv hs hs_inv hss hs's hs_alg
    have hinv_R : (R : MeasureAlgebraAut (μ.prod μ))⁻¹ =
        MeasureAlgebraAut.skewProdAut S⁻¹ (fun x ↦ (τ (s_inv x))⁻¹)
          (hτ.inv.comp hs_inv.measurable) := by
      rw [← hR_eq]
      exact MeasureAlgebraAut.skewProdAut_inv_of_realization s s_inv hs hs_inv hss hs's hs_alg
    let Ginv : Set Ω := s_inv ⁻¹' G
    have hGinv_meas : MeasurableSet Ginv := hs_inv.measurable hG_meas
    have hGinv_compl : μ Ginvᶜ = μ Gᶜ := by
      change μ (s_inv ⁻¹' Gᶜ) = μ Gᶜ
      exact hs_inv.measure_preimage hG_meas.compl.nullMeasurableSet
    have hagree_inv : ∀ᵐ x ∂μ, x ∈ Ginv → (τ1 (s_inv x))⁻¹ = (τ (s_inv x))⁻¹ := by
      filter_upwards [hs_inv.quasiMeasurePreserving.ae hagree] with x hx hmem
      simp only [hx hmem]
    have h2 : dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ U)
        ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ U) < δ / 3 := by
      rw [hinv_conj, hinv_R]
      have hle := dist_skewProdAut_finset_rect_le (S := S⁻¹)
        (hτ1_meas.inv.comp hs_inv.measurable) (hτ.inv.comp hs_inv.measurable)
        hGinv_meas hagree_inv (A k) (B k) (hA k) (hB k)
      rw [hGinv_compl] at hle
      have hmul : (L k : ℝ) * (μ Gᶜ).toReal < δ / 3 := by
        calc (L k : ℝ) * (μ Gᶜ).toReal
            ≤ Lmax * (μ Gᶜ).toReal := mul_le_mul_of_nonneg_right (hL_le k) ENNReal.toReal_nonneg
          _ < Lmax * η := mul_lt_mul_of_pos_left hG_compl_lt hLmax_pos
          _ = δ / 3 := mul_div_cancel₀ (δ / 3) hLmax_pos.ne'
      exact hle.trans_lt hmul
    calc dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ (q k))
          ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (q k))
        ≤ dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ (q k))
            ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ U) +
          dist ((J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J)⁻¹ U)
            ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ U) +
          dist ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ U)
            ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (q k)) := dist_triangle4 _ _ _ _
      _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = δ := by ring
  exact ⟨htri_fwd, htri_inv⟩

/-- **Lemma 1** (`arXiv:2510.16006`, Section 2): For an aperiodic measure-algebra automorphism
`S : MeasureAlgebraAut μ` on a standard probability space `(Ω, μ)`, the cohomology class of the
trivial skew-product extension `prodHom S 1` (`S × Id`) is dense in `skewExtensions S`. -/
theorem lemma_1_dense_trivialCohomologyClass (S : MeasureAlgebraAut μ)
    [MeasureAlgebraAut.IsAperiodic S] :
    Dense (trivialCohomologyClass S) := by
  let a : ℕ → MeasureAlgebra (μ.prod μ) := denseSeq (MeasureAlgebra (μ.prod μ))
  have ha : DenseRange a := denseRange_denseSeq (MeasureAlgebra (μ.prod μ))
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨R, hRU⟩ := hUne
  obtain ⟨W, hW_open, hUW_eq⟩ := isOpen_induced_iff.mp hU
  have hRW : (R : MeasureAlgebraAut (μ.prod μ)) ∈ W := by rwa [← hUW_eq] at hRU
  obtain ⟨ε, hε, hball⟩ := (MeasureAlgebraAut.mem_nhds_iff_halmosDist ha).mp (hW_open.mem_nhds hRW)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 8 by positivity)
  have hM_tail : (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) < ε / 2 := by
    have hpow : (1 / 2 : ℝ) ^ (M + 1) ≤ 1 / ((M : ℝ) + 1) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
    have hlt : (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) ≤ 4 * (1 / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  let δ : ℝ := (ε / 2) / (4 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨J, hJ, hnear⟩ := exists_vertical_conj_prodHom_one_near R
    (fun k : Fin (M + 1) ↦ a k.1) hδ
  let Q : MeasureAlgebraAut (μ.prod μ) := J⁻¹ * MeasureAlgebraAut.prodHom S 1 * J
  have hQ_mem : Q ∈ MeasureAlgebraAut.skewExtensions S :=
    MeasureAlgebraAut.conj_mem_skewExtensions
      (MeasureAlgebraAut.prodHom_mem_skewExtensions S 1) hJ
  let R' : ↥(MeasureAlgebraAut.skewExtensions S) := ⟨Q, hQ_mem⟩
  have hdist_lt : MeasureAlgebraAut.halmosDist a Q (R : MeasureAlgebraAut (μ.prod μ)) < ε := by
    rw [MeasureAlgebraAut.halmosDist_def]
    have hsumm : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i *
        (dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
          dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i)))) :=
      MeasureAlgebraAut.summable_halmosDist_term a Q R
    rw [← hsumm.sum_add_tsum_nat_add (M + 1)]
    have hhead : (∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i *
        (dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
          dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i)))) < ε / 2 := by
      have hterm_lt : ∀ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i *
          (dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
            dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i))) <
          2 * δ := fun i hi ↦ by
        obtain ⟨hfwd, hinv⟩ := hnear ⟨i, Finset.mem_range.mp hi⟩
        have hpow_le : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        calc (1 / 2 : ℝ) ^ i *
              (dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
                dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i)))
            ≤ 1 * (dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
                dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i))) :=
              mul_le_mul_of_nonneg_right hpow_le (add_nonneg dist_nonneg dist_nonneg)
          _ = dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
                dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i)) := one_mul _
          _ < δ + δ := add_lt_add hfwd hinv
          _ = 2 * δ := by ring
      calc (∑ i ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ i *
            (dist (Q (a i)) ((R : MeasureAlgebraAut (μ.prod μ)) (a i)) +
              dist (Q⁻¹ (a i)) ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a i))))
          < ∑ _i ∈ Finset.range (M + 1), (2 * δ) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ hterm_lt
        _ = ((M : ℝ) + 1) * (2 * δ) := by simp
        _ = ε / 4 := by
            dsimp only [δ]
            have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hM1]
        _ < ε / 2 := by linarith
    have htail : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) *
        (dist (Q (a (i + (M + 1)))) ((R : MeasureAlgebraAut (μ.prod μ)) (a (i + (M + 1)))) +
          dist (Q⁻¹ (a (i + (M + 1))))
            ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a (i + (M + 1)))))) < ε / 2 := by
      have hdist_le : ∀ u v : MeasureAlgebra (μ.prod μ), dist u v ≤ 1 := fun u v ↦ by
        rw [MeasureAlgebra.dist_eq]
        calc ((u ∆ v).measure).toReal
            ≤ ((μ.prod μ) univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _)
                ((MeasureAlgebra.measure_mono le_top).trans MeasureAlgebra.measure_top.le)
          _ = 1 := by simp
      have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (M + 1)) * 2) := by
        have hg := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity)
          (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (M + 1)) |>.mul_right 2
        refine hg.congr fun i ↦ ?_
        ring
      have htsum_le : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) *
          (dist (Q (a (i + (M + 1)))) ((R : MeasureAlgebraAut (μ.prod μ)) (a (i + (M + 1)))) +
            dist (Q⁻¹ (a (i + (M + 1))))
              ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a (i + (M + 1)))))) ≤
          ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) * 2 := by
        refine (summable_nat_add_iff (M + 1) |>.mpr hsumm).tsum_le_tsum (fun i ↦ ?_) hgeom
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hd1 := hdist_le (Q (a (i + (M + 1))))
          ((R : MeasureAlgebraAut (μ.prod μ)) (a (i + (M + 1))))
        have hd2 := hdist_le (Q⁻¹ (a (i + (M + 1))))
          ((R : MeasureAlgebraAut (μ.prod μ))⁻¹ (a (i + (M + 1))))
        linarith
      have hgeom_eq : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (M + 1)) * 2) =
          (4 : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
        have hrew : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (M + 1)) * 2) =
            fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ (M + 1) * 2) := funext fun i ↦ by
          rw [pow_add]; ring
        rw [hrew, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        ring
      exact htsum_le.trans_lt (hgeom_eq ▸ hM_tail)
    linarith
  refine ⟨R', ?_, ?_⟩
  · rw [← hUW_eq]
    exact hball hdist_lt
  · rw [mem_trivialCohomologyClass_iff, isCohomologous_iff_inv_conj]
    exact ⟨J, hJ, rfl⟩

end CohomologyDensityProof

end Papers.arxiv_2510_16006

end
