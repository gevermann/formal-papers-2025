module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.JointIncrement

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Componentwise Monotonicity and Lebesgue Measurability

This module establishes the coordinatewise characterization of componentwise monotonicity on closed
rectangles `Icc a b ⊆ Fin n → ℝ`, shows that the anchored joint increment `x ↦ jointIncrement f a x`
of a jointly monotone function is both jointly and componentwise monotone increasing, and proves
that every componentwise monotone function on `Icc a b` is Lebesgue measurable.

## Main declarations

* `Papers.arxiv_2505_01300.monotoneOn_iff_forall_coord`
* `Papers.arxiv_2505_01300.isJointMonotoneOn_jointIncrement_left`
* `Papers.arxiv_2505_01300.monotoneOn_jointIncrement_left`
* `Papers.arxiv_2505_01300.monotoneOn_aemeasurable_Icc`
* `Papers.arxiv_2505_01300.antitoneOn_aemeasurable_Icc`
* `Papers.arxiv_2505_01300.monotoneOn_aestronglyMeasurable_Icc`
* `Papers.arxiv_2505_01300.antitoneOn_aestronglyMeasurable_Icc`

## Source correspondence

Formalized from `main.tex` (Section 2.1, Definition 2.1,
Remark at lines 207–210, Lemma 2.1 at lines 212–304, and Lemma 2.2 at lines 308–345).
-/

public section

open Filter Set MeasureTheory
open scoped Topology Function

namespace Papers.arxiv_2505_01300

section ComponentwiseMonotone

variable {n : ℕ}

/-! ### Componentwise monotonicity and measurability on closed rectangles -/

/-- A function `f` is componentwise monotone increasing on `Icc a b` (`MonotoneOn f (Icc a b)`)
if and only if it is monotone in each coordinate separately. -/
theorem monotoneOn_iff_forall_coord {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} :
    MonotoneOn f (Icc a b) ↔
      ∀ x ∈ Icc a b, ∀ i : Fin n, ∀ c d : ℝ,
        c ∈ Icc (a i) (b i) → d ∈ Icc (a i) (b i) → c ≤ d →
          f (Function.update x i c) ≤ f (Function.update x i d) := by
  constructor
  · intro hf x hx i c d hc hd hcd
    have hmem : ∀ r ∈ Icc (a i) (b i), Function.update x i r ∈ Icc a b :=
      fun r hr ↦ ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj, hr.1, hx.1 j],
        fun j ↦ by by_cases hj : j = i <;> simp [hj, hr.2, hx.2 j]⟩
    exact hf (hmem c hc) (hmem d hd)
      (fun j ↦ by by_cases hj : j = i <;> simp [hj, hcd])
  · intro hcoord x hx y hy hxy
    let z : ℕ → (Fin n → ℝ) := fun k i ↦ if i.1 < k then y i else x i
    have hz_mem : ∀ k, z k ∈ Icc a b := fun k ↦
      ⟨fun i ↦ by dsimp only [z]; split_ifs <;> [exact hy.1 i; exact hx.1 i],
       fun i ↦ by dsimp only [z]; split_ifs <;> [exact hy.2 i; exact hx.2 i]⟩
    have hmono : ∀ k ≤ n, f x ≤ f (z k) := by
      intro k hk
      induction k with
      | zero =>
        have hz0 : z 0 = x := by ext i; simp [z]
        rw [hz0]
      | succ k ih =>
        let i : Fin n := ⟨k, hk⟩
        have hz_k : Function.update (z k) i (x i) = z k := by
          ext j; by_cases hj : j = i
          · subst hj; simp [z, i]
          · simp [hj]
        have hz_succ : Function.update (z k) i (y i) = z (k + 1) := by
          ext j; by_cases hj : j = i
          · subst hj; simp [z, i]
          · have hj' : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
            by_cases hlt : j.1 < k
            · simp [z, hj, hlt, Nat.lt_succ_of_lt hlt]
            · simp [z, hj, hlt, show ¬j.1 < k + 1 by omega]
        have hstep := hcoord (z k) (hz_mem k) i (x i) (y i)
          ⟨hx.1 i, hx.2 i⟩ ⟨hy.1 i, hy.2 i⟩ (hxy i)
        rw [hz_k, hz_succ] at hstep; exact (ih (Nat.le_of_lt hk)).trans hstep
    have hzn : z n = y := by ext i; simp [z, i.isLt]
    simpa [hzn] using hmono n le_rfl

/-- If `f` is jointly monotone increasing on `s`, then `x ↦ jointIncrement f a x` is also jointly
monotone increasing on `s`. -/
theorem isJointMonotoneOn_jointIncrement_left {f : (Fin n → ℝ) → ℝ}
    {s : Set (Fin n → ℝ)} (hf : IsJointMonotoneOn f s) (a : Fin n → ℝ) :
    IsJointMonotoneOn (fun x ↦ jointIncrement f a x) s := by
  rw [isJointMonotoneOn_iff]
  intro u v hu hv huv
  rw [jointIncrement_jointIncrement_left]
  exact hf.nonneg hu hv huv

/-- If `f` is jointly monotone increasing on `Icc a b`, then `x ↦ jointIncrement f a x` is
componentwise monotone increasing on `Icc a b`. -/
theorem monotoneOn_jointIncrement_left {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointMonotoneOn f (Icc a b)) :
    MonotoneOn (fun x ↦ jointIncrement f a x) (Icc a b) := by
  rw [monotoneOn_iff_forall_coord]
  intro x hx k c d hc hd hcd
  have hsplit := jointIncrement_split_coord f a (Function.update x k d) k c
  rw [Function.update_idem] at hsplit; rw [hsplit]
  have ha_mem : Function.update a k c ∈ Icc a b :=
    ⟨fun j ↦ by by_cases hj : j = k <;> simp [hj, hc.1],
     fun j ↦ by by_cases hj : j = k <;> simp [hj, hc.2, (hx.1 j).trans (hx.2 j)]⟩
  have hx_mem : Function.update x k d ∈ Icc a b :=
    ⟨fun j ↦ by by_cases hj : j = k <;> simp [hj, hd.1, hx.1 j],
     fun j ↦ by by_cases hj : j = k <;> simp [hj, hd.2, hx.2 j]⟩
  have hle : Function.update a k c ≤ Function.update x k d := fun j ↦ by
    by_cases hj : j = k
    · subst hj; simp [hcd]
    · simp [hj, hx.1 j]
  linarith [hf.nonneg ha_mem hx_mem hle]

private lemma aemeasurable_Icc_aux :
    ∀ (n : ℕ) {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ},
      MonotoneOn f (Icc a b) → AEMeasurable f (volume.restrict (Icc a b))
  | 0, f, a, b, _ =>
    Measurable.aemeasurable fun s _ ↦
      Subsingleton.set_cases MeasurableSet.empty MeasurableSet.univ (f ⁻¹' s)
  | n + 1, f, a, b, hf => by
    by_cases hab : a ≤ b
    · refine NullMeasurable.aemeasurable (nullMeasurable_of_Iio fun c ↦ ?_)
      let i : Fin (n + 1) := Fin.last n
      let a' : Fin n → ℝ := fun j ↦ a (i.succAbove j)
      let b' : Fin n → ℝ := fun j ↦ b (i.succAbove j)
      let T : (Fin n → ℝ) → Set ℝ := fun x' ↦
        insert (a i) {t ∈ Icc (a i) (b i) | f (i.insertNth t x') < c}
      let g : (Fin n → ℝ) → ℝ := fun x' ↦ sSup (T x')
      have hT_ne : ∀ x', (T x').Nonempty := fun x' ↦ ⟨a i, Set.mem_insert _ _⟩
      have hT_bdd : ∀ x', BddAbove (T x') := fun x' ↦ ⟨b i, fun t ht ↦ by
        rcases ht with rfl | ⟨ht, _⟩
        · exact hab i
        · exact ht.2⟩
      have hg_antitone : AntitoneOn g (Icc a' b') := fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦
        csSup_le_csSup (hT_bdd x₁) (hT_ne x₂) fun t ht ↦ by
          rcases ht with rfl | ⟨ht_mem, hft⟩
          · exact Set.mem_insert _ _
          · right; refine ⟨ht_mem, lt_of_le_of_lt ?_ hft⟩
            refine hf (Fin.insertNth_mem_Icc.mpr ⟨ht_mem, hx₁⟩)
              (Fin.insertNth_mem_Icc.mpr ⟨ht_mem, hx₂⟩)
              (i.forall_iff_succAbove.mpr ⟨by simp, fun j ↦ by simp [hx₁₂ j]⟩)
      have hg_aem : AEMeasurable g (volume.restrict (Icc a' b')) := by
        convert (aemeasurable_Icc_aux n hg_antitone.neg).neg; ext x; simp
      let gInd : (Fin n → ℝ) → ℝ := (Icc a' b').indicator g
      have hgInd_aem : AEMeasurable gInd volume :=
        (aemeasurable_indicator_iff measurableSet_Icc).mpr hg_aem
      let e : (Fin (n + 1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).trans
          MeasurableEquiv.prodComm
      have he_swap : MeasurePreserving (MeasurableEquiv.prodComm :
          ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ) volume volume := by
        rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
      have he := he_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i)
      let S : Set (Fin (n + 1) → ℝ) := f ⁻¹' Iio c ∩ Icc a b
      let S' : Set ((Fin n → ℝ) × ℝ) := e.symm ⁻¹' S
      let A_co : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ Icc a' b' ∧ p.2 ∈ Ico (a i) (gInd p.1)}
      have hA_co_nm : NullMeasurableSet A_co volume := by
        rw [Measure.volume_eq_prod]
        exact nullMeasurableSet_region_between_co volume aemeasurable_const hgInd_aem
          measurableSet_Icc.nullMeasurableSet
      have he_symm_apply : ∀ p : (Fin n → ℝ) × ℝ, e.symm p = i.insertNth p.2 p.1 := fun _ ↦ rfl
      have hA_co_sub : A_co ⊆ S' := by
        rintro ⟨x', t⟩ ⟨hx', ht_low, ht_high⟩
        dsimp only [gInd] at ht_high; rw [indicator_of_mem hx'] at ht_high
        obtain ⟨s, hsT, hts⟩ := (lt_csSup_iff (hT_bdd x') (hT_ne x')).mp ht_high
        rcases hsT with rfl | ⟨hs_mem, hfs⟩
        · exact ((ne_of_gt (lt_of_le_of_lt ht_low hts)) rfl).elim
        · have ht_mem : t ∈ Icc (a i) (b i) := ⟨ht_low, hts.le.trans hs_mem.2⟩
          refine ⟨?_, Fin.insertNth_mem_Icc.mpr ⟨ht_mem, hx'⟩⟩
          rw [mem_preimage, mem_Iio, he_symm_apply]
          refine lt_of_le_of_lt (hf (Fin.insertNth_mem_Icc.mpr ⟨ht_mem, hx'⟩)
            (Fin.insertNth_mem_Icc.mpr ⟨hs_mem, hx'⟩)
            (i.forall_iff_succAbove.mpr ⟨by simp [hts.le], fun j ↦ by simp⟩)) hfs
      have hS'_diff_sub : S' \ A_co ⊆ {p : (Fin n → ℝ) × ℝ | p.2 = gInd p.1} := by
        rintro ⟨x', t⟩ ⟨⟨hft, hIcc⟩, hpA⟩
        rw [he_symm_apply] at hft hIcc
        obtain ⟨ht_mem, hx'⟩ := Fin.insertNth_mem_Icc.mp hIcc
        have hle : t ≤ gInd x' := by
          dsimp only [gInd]; rw [indicator_of_mem hx']
          exact le_csSup (hT_bdd x') (Or.inr ⟨ht_mem, hft⟩)
        exact by_contra fun hne ↦ hpA ⟨hx', ht_mem.1, lt_of_le_of_ne hle hne⟩
      have hgraph_null : volume {p : (Fin n → ℝ) × ℝ | p.2 = gInd p.1} = 0 := by
        rw [Measure.volume_eq_prod]
        let g₀ := hgInd_aem.mk gInd
        let N : Set (Fin n → ℝ) := {x' | gInd x' ≠ g₀ x'}
        have hN : volume N = 0 := ae_iff.mp hgInd_aem.ae_eq_mk
        have hsub_union : {p : (Fin n → ℝ) × ℝ | p.2 = gInd p.1} ⊆
            Prod.fst ⁻¹' N ∪ {p : (Fin n → ℝ) × ℝ | p.2 = g₀ p.1} := by
          rintro ⟨x', t⟩ hpt; by_cases hxN : x' ∈ N
          · exact Or.inl hxN
          · right; simp only [N, mem_ofPred_eq, not_not] at hxN; exact hpt.trans hxN
        have hfst_null : (volume.prod (volume : Measure ℝ)) (Prod.fst ⁻¹' N) = 0 :=
          MeasureTheory.QuasiMeasurePreserving.preimage_null Measure.quasiMeasurePreserving_fst hN
        have hg₀_null :
            (volume.prod (volume : Measure ℝ)) {p : (Fin n → ℝ) × ℝ | p.2 = g₀ p.1} = 0 := by
          rw [Measure.prod_apply (measurableSet_graph hgInd_aem.measurable_mk)]; simp [Set.preimage]
        exact measure_mono_null hsub_union (measure_union_null hfst_null hg₀_null)
      have hS'_nm : NullMeasurableSet S' volume := by
        rw [show S' = A_co ∪ (S' \ A_co) from (union_sdiff_cancel hA_co_sub).symm]
        exact hA_co_nm.union
          (NullMeasurableSet.of_null (measure_mono_null hS'_diff_sub hgraph_null))
      have hS_nm : NullMeasurableSet S volume := by
        rw [show S = e ⁻¹' S' from by ext x; simp [S', S]]
        exact hS'_nm.preimage he.quasiMeasurePreserving
      obtain ⟨t, htm, ht_ae⟩ := hS_nm
      refine ⟨t, htm, ?_⟩
      have hres1 : f ⁻¹' Iio c =ᵐ[volume.restrict (Icc a b)] S := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; simp [S, hx]
      exact hres1.trans (ht_ae.filter_mono (ae_mono Measure.restrict_le_self))
    · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]; exact aemeasurable_zero_measure

/-- Every componentwise monotone increasing function on `Icc a b` is almost-everywhere measurable
with respect to Lebesgue measure restricted to `Icc a b`. -/
theorem monotoneOn_aemeasurable_Icc {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : MonotoneOn f (Icc a b)) : AEMeasurable f (volume.restrict (Icc a b)) :=
  aemeasurable_Icc_aux n hf

/-- Every componentwise monotone decreasing function on `Icc a b` is almost-everywhere measurable
with respect to Lebesgue measure restricted to `Icc a b`. -/
theorem antitoneOn_aemeasurable_Icc {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : AntitoneOn f (Icc a b)) : AEMeasurable f (volume.restrict (Icc a b)) := by
  convert (aemeasurable_Icc_aux n hf.neg).neg; ext x; simp

/-- Every componentwise monotone increasing function on `Icc a b` is almost-everywhere strongly
measurable with respect to Lebesgue measure restricted to `Icc a b`. -/
theorem monotoneOn_aestronglyMeasurable_Icc {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : MonotoneOn f (Icc a b)) : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
  (monotoneOn_aemeasurable_Icc hf).aestronglyMeasurable

/-- Every componentwise monotone decreasing function on `Icc a b` is almost-everywhere strongly
measurable with respect to Lebesgue measure restricted to `Icc a b`. -/
theorem antitoneOn_aestronglyMeasurable_Icc {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : AntitoneOn f (Icc a b)) : AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
  (antitoneOn_aemeasurable_Icc hf).aestronglyMeasurable

end ComponentwiseMonotone

end Papers.arxiv_2505_01300
