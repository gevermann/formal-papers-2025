module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.MatchingCounting
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Method, Yao Averaging, and Protocol-to-Global Transformation

This module formalizes Section 1.3 and Sections 2.2–2.3 of *Multi-Pass Streaming Lower Bounds for
Approximating Max-Cut* (`arXiv:2503.23404`, `introduction.tex:207-220` and
`structure_vs_randomness.tex:62-234`):

* **Lemma 1.6** (`discrepancy_of_partition`, `discrepancy_method`, `lem:disc_easy`): discrepancy
  upper bound for any deterministic protocol (and exact equality under optimal leaf labeling).
* **Yao averaging** (`exists_det_protocol_adv_ge`): every public-coin `RandNIHProtocol` with
  `CostLE c` admits a deterministic `NIHProtocol` of depth `≤ c` with at least as large advantage.
* **Lemma 2.6** (`decomposition_lemma`, `lem:reg`): algorithmic decomposition of any subset
  `A ⊆ Ω_{z'}` into disjoint `z_{(i)}`-global subsets with average potential increase `≤ 2`.
* **Lemma 2.9** (`arbitrary_to_global`, `lem:arbitrary_to_global`): transformation of any
  `r`-bit deterministic protocol into an `r`-round `GlobalProtocol` without decreasing advantage.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Discrepancy Method (Lemma 1.6) and Yao Averaging -/

section DiscrepancyAndYao

/-- General discrepancy inequality on any finite disjoint partition `L` of `α` on which `f` is
constant (`introduction.tex:207-220`, `lem:disc_easy`). -/
theorem discrepancy_of_partition {α : Type*}
    (D₁ D₀ : PMF α) (f : α → Bool) (L : List (Finset α × Bool))
    (hcov : ∀ x : α, ∃ p ∈ L, x ∈ p.1)
    (hdisj : L.Pairwise fun p q => Disjoint p.1 q.1)
    (hconst : ∀ p ∈ L, ∀ x ∈ p.1, f x = p.2) :
    |(D₁.toOuterMeasure {x | f x = true}).toReal -
      (D₀.toOuterMeasure {x | f x = true}).toReal| ≤
      (1 / 2 : ℝ) * (L.map fun p =>
        |(D₁.toOuterMeasure (p.1 : Set α)).toReal -
          (D₀.toOuterMeasure (p.1 : Set α)).toReal|).sum := by
  classical
  have hmeas_sum (D : PMF α) (L' : List (Finset α × Bool))
      (hd : L'.Pairwise fun p q => Disjoint p.1 q.1) :
      (D.toOuterMeasure ((L'.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α)).toReal =
        (L'.map fun p => (D.toOuterMeasure (p.1 : Set α)).toReal).sum := by
    induction L' with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hd
      have hdisj_a : Disjoint a.1 (t.foldr (fun p acc => p.1 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxt
        have hmem_fold : ∀ (M : List (Finset α × Bool)),
            x ∈ M.foldr (fun p acc => p.1 ∪ acc) ∅ → ∃ p ∈ M, x ∈ p.1 := by
          intro M
          induction M with
          | nil => intro h; simp at h
          | cons b s ihs =>
            intro h
            rcases mem_union.mp h with hb | hs
            · exact ⟨b, List.mem_cons_self .., hb⟩
            · obtain ⟨p, hp, hxp⟩ := ihs hs
              exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        obtain ⟨p, hp, hxp⟩ := hmem_fold t hxt
        exact Finset.disjoint_left.mp (hd.1 p hp) hxa hxp
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hadd : D.toOuterMeasure ((a.1 ∪ t.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) =
          D.toOuterMeasure (a.1 : Set α) +
            D.toOuterMeasure ((t.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) := by
        rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
          PMF.toOuterMeasure_apply_finset, Finset.sum_union hdisj_a]
      rw [hadd, ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top D _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top D _), ih hd.2]
  have hmem_fold_iff (M : List (Finset α × Bool)) (x : α) :
      x ∈ M.foldr (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ p ∈ M, x ∈ p.1 := by
    induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]
  have huniv : ((L.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) = Set.univ := by
    ext x; simp [hmem_fold_iff, hcov x]
  have hsum_all (D : PMF α) : (L.map fun p => (D.toOuterMeasure (p.1 : Set α)).toReal).sum = 1 := by
    have huniv_one : D.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
    rw [← hmeas_sum D L hdisj, huniv, huniv_one, ENNReal.toReal_one]
  set Lt := L.filter fun p => p.2 = true
  set Lf := L.filter fun p => p.2 = false
  have htrue_set : {x : α | f x = true} =
    ((Lt.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hmem_fold_iff, Lt, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · intro hfx
      obtain ⟨p, hpL, hxp⟩ := hcov x
      exact ⟨p, ⟨hpL, (hconst p hpL x hxp).symm.trans hfx⟩, hxp⟩
    · rintro ⟨p, ⟨hpL, hp2⟩, hxp⟩
      exact (hconst p hpL x hxp).trans hp2
  have hsplit_sum (g : Finset α × Bool → ℝ) (M : List (Finset α × Bool)) :
      (M.map g).sum = ((M.filter fun p => p.2 = true).map g).sum +
        ((M.filter fun p => p.2 = false).map g).sum := by
    induction M with
    | nil => simp
    | cons a t ih =>
      cases ha : a.2 <;> simp [ha, ih] <;> ring
  let Δ (p : Finset α × Bool) : ℝ :=
    (D₁.toOuterMeasure (p.1 : Set α)).toReal - (D₀.toOuterMeasure (p.1 : Set α)).toReal
  have hsum_sub (M : List (Finset α × Bool)) :
      (M.map Δ).sum =
        (M.map fun p => (D₁.toOuterMeasure (p.1 : Set α)).toReal).sum -
          (M.map fun p => (D₀.toOuterMeasure (p.1 : Set α)).toReal).sum := by
    induction M with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Δ, ih]; ring
  have habs_sum_le (M : List (Finset α × Bool)) : |(M.map Δ).sum| ≤ (M.map fun p => |Δ p|).sum := by
    induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  have htot0 : (L.map Δ).sum = 0 := by rw [hsum_sub, hsum_all D₁, hsum_all D₀, sub_self]
  have hS_eq : (Lt.map Δ).sum = -((Lf.map Δ).sum) := by linarith [hsplit_sum Δ L]
  have hLHS : (D₁.toOuterMeasure {x | f x = true}).toReal -
      (D₀.toOuterMeasure {x | f x = true}).toReal = (Lt.map Δ).sum := by
    rw [htrue_set, hmeas_sum D₁ Lt (hdisj.filter _), hmeas_sum D₀ Lt (hdisj.filter _), hsum_sub]
  rw [hLHS]
  have h1 := habs_sum_le Lt
  have h2 := habs_sum_le Lf
  have h3 := hsplit_sum (fun p => |Δ p|) L
  have hneg : |(Lt.map Δ).sum| = |(Lf.map Δ).sum| := by rw [hS_eq, abs_neg]
  linarith

/-- Optimal leaf labeling achieves exact equality in the discrepancy method
(`structure_vs_randomness.tex:231`). -/
theorem discrepancy_of_partition_opt_eq {α : Type*}
    (D₁ D₀ : PMF α) (f : α → Bool) (L : List (Finset α × Bool))
    (hcov : ∀ x : α, ∃ p ∈ L, x ∈ p.1)
    (hdisj : L.Pairwise fun p q => Disjoint p.1 q.1)
    (hconst : ∀ p ∈ L, ∀ x ∈ p.1, f x = p.2)
    (hopt : ∀ p ∈ L, p.2 = decide ((D₀.toOuterMeasure (p.1 : Set α)).toReal ≤
      (D₁.toOuterMeasure (p.1 : Set α)).toReal)) :
    |(D₁.toOuterMeasure {x | f x = true}).toReal -
      (D₀.toOuterMeasure {x | f x = true}).toReal| =
      (1 / 2 : ℝ) * (L.map fun p =>
        |(D₁.toOuterMeasure (p.1 : Set α)).toReal -
          (D₀.toOuterMeasure (p.1 : Set α)).toReal|).sum := by
  classical
  have hmeas_sum (D : PMF α) (L' : List (Finset α × Bool))
      (hd : L'.Pairwise fun p q => Disjoint p.1 q.1) :
      (D.toOuterMeasure ((L'.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α)).toReal =
        (L'.map fun p => (D.toOuterMeasure (p.1 : Set α)).toReal).sum := by
    induction L' with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hd
      have hdisj_a : Disjoint a.1 (t.foldr (fun p acc => p.1 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxt
        have hmem_fold : ∀ (M : List (Finset α × Bool)),
            x ∈ M.foldr (fun p acc => p.1 ∪ acc) ∅ → ∃ p ∈ M, x ∈ p.1 := by
          intro M
          induction M with
          | nil => intro h; simp at h
          | cons b s ihs =>
            intro h; rcases mem_union.mp h with hb | hs
            · exact ⟨b, List.mem_cons_self .., hb⟩
            · obtain ⟨p, hp, hxp⟩ := ihs hs; exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        obtain ⟨p, hp, hxp⟩ := hmem_fold t hxt
        exact Finset.disjoint_left.mp (hd.1 p hp) hxa hxp
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hadd : D.toOuterMeasure ((a.1 ∪ t.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) =
          D.toOuterMeasure (a.1 : Set α) +
            D.toOuterMeasure ((t.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) := by
        rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
          PMF.toOuterMeasure_apply_finset, Finset.sum_union hdisj_a]
      rw [hadd, ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top D _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top D _), ih hd.2]
  have hmem_fold_iff (M : List (Finset α × Bool)) (x : α) :
      x ∈ M.foldr (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ p ∈ M, x ∈ p.1 := by
    induction M with
    | nil => simp
    | cons a t ih => simp only [List.foldr_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]
  have huniv : ((L.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) = Set.univ := by
    ext x; simp [hmem_fold_iff, hcov x]
  have hsum_all (D : PMF α) : (L.map fun p => (D.toOuterMeasure (p.1 : Set α)).toReal).sum = 1 := by
    have huniv_one : D.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
    rw [← hmeas_sum D L hdisj, huniv, huniv_one, ENNReal.toReal_one]
  set Lt := L.filter fun p => p.2 = true
  set Lf := L.filter fun p => p.2 = false
  have htrue_set : {x : α | f x = true} =
    ((Lt.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hmem_fold_iff, Lt, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · intro hfx; obtain ⟨p, hpL, hxp⟩ := hcov x
      exact ⟨p, ⟨hpL, (hconst p hpL x hxp).symm.trans hfx⟩, hxp⟩
    · rintro ⟨p, ⟨hpL, hp2⟩, hxp⟩; exact (hconst p hpL x hxp).trans hp2
  have hsplit_sum (g : Finset α × Bool → ℝ) (M : List (Finset α × Bool)) :
      (M.map g).sum = ((M.filter fun p => p.2 = true).map g).sum +
        ((M.filter fun p => p.2 = false).map g).sum := by
    induction M with
    | nil => simp
    | cons a t ih =>
      cases ha : a.2 <;> simp [ha, ih] <;> ring
  let Δ (p : Finset α × Bool) : ℝ :=
    (D₁.toOuterMeasure (p.1 : Set α)).toReal - (D₀.toOuterMeasure (p.1 : Set α)).toReal
  have hsum_sub (M : List (Finset α × Bool)) :
      (M.map Δ).sum =
        (M.map fun p => (D₁.toOuterMeasure (p.1 : Set α)).toReal).sum -
          (M.map fun p => (D₀.toOuterMeasure (p.1 : Set α)).toReal).sum := by
    induction M with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Δ, ih]; ring
  have htot0 : (L.map Δ).sum = 0 := by rw [hsum_sub, hsum_all D₁, hsum_all D₀, sub_self]
  have hS_eq : (Lt.map Δ).sum = -((Lf.map Δ).sum) := by linarith [hsplit_sum Δ L]
  have hLt_eq : (Lt.map Δ).sum = (Lt.map fun p => |Δ p|).sum := by
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hpL : p ∈ L := (List.mem_filter.mp hp).1
    have hp2 : p.2 = true := of_decide_eq_true (List.mem_filter.mp hp).2
    have hle : (D₀.toOuterMeasure (p.1 : Set α)).toReal ≤
      (D₁.toOuterMeasure (p.1 : Set α)).toReal :=
      of_decide_eq_true ((hopt p hpL).symm.trans hp2)
    exact (abs_of_nonneg (sub_nonneg.mpr hle)).symm
  have hLf_eq : -((Lf.map Δ).sum) = (Lf.map fun p => |Δ p|).sum := by
    have hneg_sum (M : List (Finset α × Bool)) : -(M.map Δ).sum = (M.map fun p => -Δ p).sum := by
      induction M with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hneg_sum]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hpL : p ∈ L := (List.mem_filter.mp hp).1
    have hp2 : p.2 = false := of_decide_eq_true (List.mem_filter.mp hp).2
    have hnot : ¬((D₀.toOuterMeasure (p.1 : Set α)).toReal ≤
        (D₁.toOuterMeasure (p.1 : Set α)).toReal) :=
      of_decide_eq_false ((hopt p hpL).symm.trans hp2)
    exact (abs_of_neg (sub_neg.mpr (not_le.mp hnot))).symm
  have hLHS : (D₁.toOuterMeasure {x | f x = true}).toReal -
      (D₀.toOuterMeasure {x | f x = true}).toReal = (Lt.map Δ).sum := by
    rw [htrue_set, hmeas_sum D₁ Lt (hdisj.filter _), hmeas_sum D₀ Lt (hdisj.filter _), hsum_sub]
  have hnonneg : 0 ≤ (Lt.map Δ).sum := by
    rw [hLt_eq]
    exact List.sum_nonneg fun r hr => by
      rcases List.mem_map.mp hr with ⟨p, _, rfl⟩; exact abs_nonneg _
  rw [hLHS, abs_of_nonneg hnonneg, hsplit_sum (fun p => |Δ p|) L, ← hLt_eq, ← hLf_eq, ← hS_eq]
  ring

/-- Leaf rectangles and output bits of a deterministic `NIHProtocol` starting from rectangle `R`. -/
def NIHProtocol.leaves {K : ℕ} {X : Fin K → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    NIHProtocol X Bool → (∀ i, Finset (X i)) → List ((∀ i, Finset (X i)) × Bool)
  | .output b, R => [(R, b)]
  | .speak i send p₀ p₁, R =>
      let R₀ := Function.update R i ((R i).filter fun x => send x = false)
      let R₁ := Function.update R i ((R i).filter fun x => send x = true)
      p₀.leaves R₀ ++ p₁.leaves R₁

private theorem NIHProtocol.leaves_spec {K : ℕ} {X : Fin K → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (prot : NIHProtocol X Bool) (R : ∀ i, Finset (X i)) :
    (∀ x : ∀ i, X i, (∀ i, x i ∈ R i) →
      ∃ p ∈ prot.leaves R, (∀ i, x i ∈ p.1 i)) ∧
    (∀ p ∈ prot.leaves R, ∀ i, p.1 i ⊆ R i) ∧
    ((prot.leaves R).Pairwise fun p q => Disjoint (Fintype.piFinset p.1) (Fintype.piFinset q.1)) ∧
    (∀ p ∈ prot.leaves R, ∀ x : ∀ i, X i, (∀ i, x i ∈ p.1 i) → prot.run x = p.2) := by
  induction prot generalizing R with
  | output b =>
    refine ⟨fun x hx => ⟨(R, b), List.mem_cons_self .., hx⟩,
      fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact fun _ => Subset.rfl,
      by simp [NIHProtocol.leaves],
      fun p hp x _ => by rcases List.mem_singleton.mp hp with rfl; rfl⟩
  | speak i send p₀ p₁ ih₀ ih₁ =>
    set R₀ := Function.update R i ((R i).filter fun x => send x = false)
    set R₁ := Function.update R i ((R i).filter fun x => send x = true)
    rcases ih₀ R₀ with ⟨hcov₀, hsub₀, hdisj₀, hrun₀⟩
    rcases ih₁ R₁ with ⟨hcov₁, hsub₁, hdisj₁, hrun₁⟩
    have hR₀_sub (j : Fin K) : R₀ j ⊆ R j := by
      by_cases hji : j = i
      · subst hji; simp [R₀, filter_subset]
      · simp [R₀, hji]
    have hR₁_sub (j : Fin K) : R₁ j ⊆ R j := by
      by_cases hji : j = i
      · subst hji; simp [R₁, filter_subset]
      · simp [R₁, hji]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      cases hs : send (x i)
      · have hx₀ : ∀ j, x j ∈ R₀ j := fun j => by
          by_cases hji : j = i
          · subst hji; simp [R₀, hx j, hs]
          · simp [R₀, hji, hx j]
        obtain ⟨p, hp, hxp⟩ := hcov₀ x hx₀
        exact ⟨p, List.mem_append_left _ hp, hxp⟩
      · have hx₁ : ∀ j, x j ∈ R₁ j := fun j => by
          by_cases hji : j = i
          · subst hji; simp [R₁, hx j, hs]
          · simp [R₁, hji, hx j]
        obtain ⟨p, hp, hxp⟩ := hcov₁ x hx₁
        exact ⟨p, List.mem_append_right _ hp, hxp⟩
    · intro p hp j
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact (hsub₀ p hp₀ j).trans (hR₀_sub j)
      · exact (hsub₁ p hp₁ j).trans (hR₁_sub j)
    · rw [NIHProtocol.leaves, List.pairwise_append]
      refine ⟨hdisj₀, hdisj₁, fun p hp₀ q hp₁ => ?_⟩
      rw [Finset.disjoint_left]
      intro x hxp hxq
      have h1 : x i ∈ R i ∧ send (x i) = false := by
        simpa [R₀] using hsub₀ p hp₀ i (Fintype.mem_piFinset.mp hxp i)
      have h2 : x i ∈ R i ∧ send (x i) = true := by
        simpa [R₁] using hsub₁ q hp₁ i (Fintype.mem_piFinset.mp hxq i)
      have hc := h1.2; rw [hc] at h2; cases h2.2
    · intro p hp x hxp
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · have h1 : x i ∈ R i ∧ send (x i) = false := by
          simpa [R₀] using hsub₀ p hp₀ i (hxp i)
        rw [NIHProtocol.run_speak, h1.2]
        exact hrun₀ p hp₀ x hxp
      · have h2 : x i ∈ R i ∧ send (x i) = true := by
          simpa [R₁] using hsub₁ p hp₁ i (hxp i)
        rw [NIHProtocol.run_speak, h2.2]
        exact hrun₁ p hp₁ x hxp

/-- **Lemma 1.6** (`introduction.tex:207-220`, `lem:disc_easy`):
for any deterministic NIH protocol `prot`, its advantage is at most half the total discrepancy over
its leaf rectangles. -/
theorem discrepancy_method {K : ℕ} {X : Fin K → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (D₁ D₀ : PMF (∀ i, X i)) (prot : NIHProtocol X Bool) :
    detAdv D₁ D₀ prot ≤
      (1 / 2 : ℝ) * ((prot.leaves fun _ => univ).map fun p =>
        |(D₁.toOuterMeasure (Fintype.piFinset p.1 : Set (∀ i, X i))).toReal -
          (D₀.toOuterMeasure (Fintype.piFinset p.1 : Set (∀ i, X i))).toReal|).sum := by
  classical
  rcases prot.leaves_spec (fun _ => univ) with ⟨hcov, _, hdisj, hrun⟩
  let L := (prot.leaves fun _ => univ).map fun p => (Fintype.piFinset p.1, p.2)
  have h := discrepancy_of_partition D₁ D₀ prot.run L
    (fun x => by
      obtain ⟨p, hp, hxp⟩ := hcov x (fun _ => mem_univ _)
      exact ⟨(Fintype.piFinset p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩,
        Fintype.mem_piFinset.mpr hxp⟩)
    (by
      rw [List.pairwise_map]
      exact hdisj)
    (fun q hq x hxq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hrun p hp x (Fintype.mem_piFinset.mp hxq))
  simpa only [detAdv_eq, L, List.map_map, Function.comp_def] using h

/-- **Yao averaging**: any randomized public-coin NIH protocol `μ` with `CostLE c` admits a
deterministic protocol `prot` of depth `≤ c` with `randAdv D₁ D₀ μ ≤ detAdv D₁ D₀ prot`. -/
theorem exists_det_protocol_adv_ge {K : ℕ} {X : Fin K → Type*}
    (D₁ D₀ : PMF (∀ i, X i)) (μ : RandNIHProtocol X Bool) {c : ℕ} (hcost : μ.CostLE c) :
    ∃ prot : NIHProtocol X Bool, prot.depth ≤ c ∧ randAdv D₁ D₀ μ ≤ detAdv D₁ D₀ prot := by
  -- Express `μ.bind (fun p => D.map p.run) {true}` as `∑' p, (μ p).toReal * D {y | p.run y = true}`
  have hprob_eq (D : PMF (∀ i, X i)) :
      ((μ.bind fun prot => D.map prot.run).toOuterMeasure {true}).toReal =
        ∑' prot : NIHProtocol X Bool,
          (μ prot).toReal * (D.toOuterMeasure {y | prot.run y = true}).toReal := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hfin (prot : NIHProtocol X Bool) :
        μ prot * (D.map prot.run).toOuterMeasure {true} ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top μ prot)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    rw [ENNReal.tsum_toReal_eq hfin]
    congr 1; funext prot
    rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
    rfl
  have hμ_sum : Summable (fun prot : NIHProtocol X Bool => (μ prot).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top : (∑' p, μ p) ≠ ⊤)
  have hμ_tsum : ∑' prot : NIHProtocol X Bool, (μ prot).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun p => PMF.apply_ne_top μ p), μ.tsum_coe, ENNReal.toReal_one]
  have hD_le1 (D : PMF (∀ i, X i)) (prot : NIHProtocol X Bool) :
      (D.toOuterMeasure {y | prot.run y = true}).toReal ≤ 1 := by
    have h1 : D.toOuterMeasure {y | prot.run y = true} ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_le_one D _
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  have hsum1 : Summable fun prot =>
      (μ prot).toReal * (D₁.toOuterMeasure {y | prot.run y = true}).toReal :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hD_le1 D₁ p)) hμ_sum
  have hsum0 : Summable fun prot =>
      (μ prot).toReal * (D₀.toOuterMeasure {y | prot.run y = true}).toReal :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hD_le1 D₀ p)) hμ_sum
  have hsum_adv : Summable fun prot => (μ prot).toReal * detAdv D₁ D₀ prot := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg ENNReal.toReal_nonneg (by rw [detAdv_eq]; exact abs_nonneg _))
      (fun p => ?_) (hμ_sum.mul_left 2)
    have hbd : detAdv D₁ D₀ p ≤ 2 := by
      rw [detAdv_eq]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
        linarith [hD_le1 D₁ p, hD_le1 D₀ p])
    calc (μ p).toReal * detAdv D₁ D₀ p ≤ (μ p).toReal * 2 :=
          mul_le_mul_of_nonneg_left hbd ENNReal.toReal_nonneg
      _ = 2 * (μ p).toReal := mul_comm _ _
  have hrand_le_tsum : randAdv D₁ D₀ μ ≤
      ∑' prot : NIHProtocol X Bool, (μ prot).toReal * detAdv D₁ D₀ prot := by
    rw [randAdv_eq, hprob_eq D₁, hprob_eq D₀, ← hsum1.tsum_sub hsum0]
    have heq : (fun prot =>
          (μ prot).toReal * (D₁.toOuterMeasure {y | prot.run y = true}).toReal -
            (μ prot).toReal * (D₀.toOuterMeasure {y | prot.run y = true}).toReal) =
        fun prot => (μ prot).toReal *
          ((D₁.toOuterMeasure {y | prot.run y = true}).toReal -
            (D₀.toOuterMeasure {y | prot.run y = true}).toReal) := by
      funext prot; ring
    rw [heq]
    have habs_eq : (fun prot => |(μ prot).toReal *
          ((D₁.toOuterMeasure {y | prot.run y = true}).toReal -
            (D₀.toOuterMeasure {y | prot.run y = true}).toReal)|) =
        fun prot => (μ prot).toReal * detAdv D₁ D₀ prot := by
      funext prot; rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, detAdv_eq]
    have hle := norm_tsum_le_tsum_norm (f := fun prot => (μ prot).toReal *
      ((D₁.toOuterMeasure {y | prot.run y = true}).toReal -
        (D₀.toOuterMeasure {y | prot.run y = true}).toReal))
      (by simpa only [Real.norm_eq_abs, habs_eq] using hsum_adv)
    simpa only [Real.norm_eq_abs, habs_eq] using hle
  -- Pick a protocol in `μ.support` achieving at least the average
  by_contra hnone
  push Not at hnone
  have hlt_supp : ∀ prot ∈ μ.support, detAdv D₁ D₀ prot < randAdv D₁ D₀ μ := fun prot hp =>
    hnone prot (RandNIHProtocol.costLE_iff.mp hcost prot hp)
  obtain ⟨prot₀, hprot₀⟩ := μ.support_nonempty
  have hμ₀_pos : 0 < (μ prot₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff μ prot₀).mp hprot₀) (PMF.apply_ne_top μ prot₀)
  have hstrict : (∑' prot, (μ prot).toReal * detAdv D₁ D₀ prot) <
      ∑' prot, (μ prot).toReal * randAdv D₁ D₀ μ := by
    refine hsum_adv.tsum_lt_tsum (i := prot₀) (fun prot => ?_) ?_ (hμ_sum.mul_right _)
    · by_cases hp : prot ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hlt_supp prot hp).le ENNReal.toReal_nonneg
      · have h0 : μ prot = 0 := by simpa [PMF.mem_support_iff] using hp
        simp [h0]
    · exact mul_lt_mul_of_pos_left (hlt_supp prot₀ hprot₀) hμ₀_pos
  rw [tsum_mul_right, hμ_tsum, one_mul] at hstrict
  linarith

end DiscrepancyAndYao

/-! ### Elementary Information-Theoretic Inequalities -/

section EntropyAux

/-- Elementary telescoping bound for the lower Riemann sum of `log₂(1 / (1 - x))` on `[0, 1]`
(`structure_vs_randomness.tex:119-123`): for positive `a : Fin k → ℝ` with total `A = ∑ i, a i`
and tail sums `S i = ∑ j with i ≤ j, a j`,
`∑ i, (a i / A) * log₂(A / S i) ≤ 2`. -/
theorem riemann_log2_le {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ i : Fin k, (a i / ∑ j, a j) *
      Real.logb 2 ((∑ j, a j) / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j) ≤ 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  set A : ℝ := ∑ j : Fin k, a j
  have hA_pos : 0 < A := sum_pos (fun j _ => ha j) (by
    rw [univ_nonempty_iff]; exact ⟨⟨0, hk_pos⟩⟩)
  -- Tail proportions `t m = (∑_{j ≥ m} a j) / A` for `m ≤ k`
  let t (m : ℕ) : ℝ := (∑ j ∈ univ.filter (fun j : Fin k => m ≤ j.1), a j) / A
  have ht0 : t 0 = 1 := by
    have hf : univ.filter (fun j : Fin k => 0 ≤ j.1) = univ := by ext j; simp
    simp only [t, hf]
    exact div_self hA_pos.ne'
  have htk : t k = 0 := by
    have hf : univ.filter (fun j : Fin k => k ≤ j.1) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]; exact j.2
    simp only [t, hf, sum_empty, zero_div]
  have ht_pos (i : Fin k) : 0 < t i.1 := by
    refine div_pos (sum_pos (fun j _ => ha j) ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩) hA_pos
  have ht_nonneg (m : ℕ) : 0 ≤ t m :=
    div_nonneg (sum_nonneg fun j _ => (ha j).le) hA_pos.le
  have ht_diff (i : Fin k) : t i.1 - t (i.1 + 1) = a i / A := by
    simp only [t, ← sub_div]
    congr 1
    have hsp : univ.filter (fun j : Fin k => i.1 ≤ j.1) =
        insert i (univ.filter (fun j : Fin k => i.1 + 1 ≤ j.1)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hni : i ∉ univ.filter (fun j : Fin k => i.1 + 1 ≤ j.1) := by simp
    rw [hsp, sum_insert hni]; ring
  -- Potential `φ(x) = if x = 0 then 0 else x - x ln x` satisfies `(x - y)(-ln x) ≤ φ(x) - φ(y)`
  let φ (x : ℝ) : ℝ := if x = 0 then 0 else x - x * Real.log x
  have hstep (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
      (x - y) * (-Real.log x) ≤ φ x - φ y := by
    rcases hy.eq_or_lt with rfl | hy_pos
    · simp only [φ, hx.ne', ↓reduceIte, sub_zero]
      linarith
    · simp only [φ, hx.ne', hy_pos.ne', ↓reduceIte]
      have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy_pos)
      rw [Real.log_div hx.ne' hy_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hy_pos.le
      have hydiv : y * (x / y - 1) = x - y := by field_simp
      rw [hydiv] at hmul
      linarith
  have hln_sum : ∑ i : Fin k, (a i / A) *
      Real.log (A / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j) ≤ 1 := by
    have hterm (i : Fin k) :
        (a i / A) * Real.log (A / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j) ≤
          φ (t i.1) - φ (t (i.1 + 1)) := by
      have hflt : univ.filter (fun j : Fin k => i ≤ j) =
          univ.filter (fun j : Fin k => i.1 ≤ j.1) := by
        ext j; simp only [mem_filter, mem_univ, true_and]; rfl
      have hlog_eq : Real.log (A / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j) =
          -Real.log (t i.1) := by
        rw [hflt, ← Real.log_inv, inv_div]
      rw [← ht_diff i, hlog_eq]
      exact hstep (t i.1) (t (i.1 + 1)) (ht_pos i) (ht_nonneg (i.1 + 1))
    calc ∑ i : Fin k, (a i / A) *
            Real.log (A / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j)
        ≤ ∑ i : Fin k, (φ (t i.1) - φ (t (i.1 + 1))) := sum_le_sum fun i _ => hterm i
      _ = ∑ m ∈ range k, (φ (t m) - φ (t (m + 1))) := by
          rw [Fin.sum_univ_eq_sum_range (fun m => φ (t m) - φ (t (m + 1))) k]
      _ = φ (t 0) - φ (t k) := by
          have htel (N : ℕ) : ∑ m ∈ range N, (φ (t m) - φ (t (m + 1))) = φ (t 0) - φ (t N) := by
            induction N with
            | zero => simp
            | succ r ihr => rw [sum_range_succ, ihr]; ring
          exact htel k
      _ = 1 := by simp [φ, ht0, htk]
  have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hln2_pos : 0 < Real.log 2 := by linarith
  have hrew : ∑ i : Fin k, (a i / A) *
      Real.logb 2 (A / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j) =
      (∑ i : Fin k, (a i / A) *
        Real.log (A / ∑ j ∈ univ.filter (fun j : Fin k => i ≤ j), a j)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => by rw [Real.logb, mul_div_assoc]
  rw [hrew, div_le_iff₀ hln2_pos]
  linarith

/-- Binary entropy is at most `1`: for `p, q > 0` with `p + q = 1`,
`p * log₂(1 / p) + q * log₂(1 / q) ≤ 1` (`structure_vs_randomness.tex:218`). -/
theorem binary_entropy_le_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    p * Real.logb 2 (1 / p) + q * Real.logb 2 (1 / q) ≤ 1 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * q) by positivity)
  have hl1 : Real.log (1 / (2 * p)) = Real.log (1 / p) - Real.log 2 := by
    rw [show 1 / (2 * p) = (1 / p) / 2 by ring, Real.log_div (by positivity) (by norm_num)]
  have hl2 : Real.log (1 / (2 * q)) = Real.log (1 / q) - Real.log 2 := by
    rw [show 1 / (2 * q) = (1 / q) / 2 by ring, Real.log_div (by positivity) (by norm_num)]
  rw [hl1] at h1; rw [hl2] at h2
  have hm1 := mul_le_mul_of_nonneg_left h1 hp.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hq.le
  have hc1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
  have hc2 : q * (1 / (2 * q) - 1) = 1 / 2 - q := by field_simp
  rw [hc1] at hm1; rw [hc2] at hm2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : p * Real.log (1 / p) + q * Real.log (1 / q) ≤ Real.log 2 := by nlinarith
  have hrew : p * Real.logb 2 (1 / p) + q * Real.logb 2 (1 / q) =
      (p * Real.log (1 / p) + q * Real.log (1 / q)) / Real.log 2 := by
    simp only [Real.logb]; ring
  rw [hrew, div_le_one hln2_pos]
  exact hsum

end EntropyAux

/-! ### Lemma 2.6: Decomposition Lemma (`structure_vs_randomness.tex:64-124`) -/

section DecompositionLemma

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **Lemma 2.6** (`structure_vs_randomness.tex:64-124`, `lem:reg`):
every nonempty subset `A ⊆ Ω_{z'}` admits a disjoint decomposition `A = ⋃_{i} A_{(i)}` into
nonempty `z_{(i)}`-global subsets with `Subsumes z_{(i)} z'` and average potential increase at
most `2`. -/
theorem decomposition_lemma {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    {A : Finset (LabeledMatching U m)} (hA : A ⊆ restrictedSpace m z') (hAne : A.Nonempty) :
    ∃ (k : ℕ) (subZ : Fin k → SignedGraph U) (subA : Fin k → Finset (LabeledMatching U m)),
      (∀ i, IsRestriction m (subZ i)) ∧
      (∀ i, Subsumes (subZ i) z') ∧
      (∀ i, IsGlobalSet (subZ i) (subA i)) ∧
      (∀ i, (subA i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (subA i) (subA j)) ∧
      univ.biUnion subA = A ∧
      ∑ i : Fin k, (((subA i).card : ℝ) / (A.card : ℝ)) *
        (((supp (subZ i)).card : ℝ) +
          Real.logb 2 (((restrictedSpace m (subZ i)).card : ℝ) / ((subA i).card : ℝ))) ≤
        ((supp z').card : ℝ) +
          Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ)) + 2 := by
  classical
  -- Strong induction on `A.card` producing a list with the per-step tail density inequality
  have hind : ∀ (N : ℕ) (B : Finset (LabeledMatching U m)),
      B.card = N → B ⊆ restrictedSpace m z' → B.Nonempty →
      ∃ L : List (SignedGraph U × Finset (LabeledMatching U m)),
        (∀ p ∈ L, IsRestriction m p.1 ∧ Subsumes p.1 z' ∧ IsGlobalSet p.1 p.2 ∧ p.2.Nonempty) ∧
        (L.Pairwise fun p q => Disjoint p.2 q.2) ∧
        L.foldr (fun p acc => p.2 ∪ acc) ∅ = B ∧
        (∀ i : Fin L.length,
          ((supp (L.get i).1).card : ℝ) +
            Real.logb 2 (((restrictedSpace m (L.get i).1).card : ℝ) / ((L.get i).2.card : ℝ)) ≤
          ((supp z').card : ℝ) +
            Real.logb 2 (((restrictedSpace m z').card : ℝ) /
              (((L.drop i.1).foldr (fun p acc => p.2 ∪ acc)
                (∅ : Finset (LabeledMatching U m))).card : ℝ))) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro B hBcard hBsub hBne
      by_cases hglob : IsGlobalSet z' B
      · refine ⟨[(z', B)], ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases List.mem_singleton.mp hp with rfl
          exact ⟨hz', Subsumes.refl z', hglob, hBne⟩
        · simp
        · simp
        · intro i
          rcases i with ⟨i, hi⟩
          simp only [List.length_cons, List.length_nil] at hi
          obtain rfl : i = 0 := by omega
          simp
      · -- Find a violating restriction `z₀` maximizing `|supp(z₀)|`
        let V : Finset (SignedGraph U) := univ.filter fun z =>
          IsRestriction m z ∧ Subsumes z z' ∧
            (2 : ℝ) ^ ((supp z).card - (supp z').card) *
              ((B.card : ℝ) / ((restrictedSpace m z').card : ℝ)) <
            (((B ∩ restrictedSpace m z).card : ℝ) / ((restrictedSpace m z).card : ℝ))
        have hVne : V.Nonempty := by
          rw [isGlobalSet_iff] at hglob
          push Not at hglob
          obtain ⟨z, hzR, hzSub, hlt⟩ := hglob hBsub
          rw [inter_eq_left.mpr hBsub] at hlt
          exact ⟨z, mem_filter.mpr ⟨mem_univ _, hzR, hzSub, hlt⟩⟩
        obtain ⟨z₀, hz₀V, hz₀max⟩ := Finset.exists_max_image V (fun z => (supp z).card) hVne
        rcases (mem_filter.mp hz₀V).2 with ⟨hz₀R, hz₀Sub, hz₀viol⟩
        set B₀ := B ∩ restrictedSpace m z₀
        have hB₀ne : B₀.Nonempty := by
          rw [← card_pos]
          have hpos : (0 : ℝ) < (B₀.card : ℝ) := by
            have h1 : (0 : ℝ) < (2 : ℝ) ^ ((supp z₀).card - (supp z').card) *
                ((B.card : ℝ) / ((restrictedSpace m z').card : ℝ)) :=
              mul_pos (by positivity) (div_pos (Nat.cast_pos.mpr hBne.card_pos)
                (Nat.cast_pos.mpr hz'.card_pos))
            have h2 := (lt_div_iff₀ (Nat.cast_pos.mpr hz₀R.card_pos)).mp (h1.trans hz₀viol)
            linarith
          exact_mod_cast hpos
        have hB₀glob : IsGlobalSet z₀ B₀ := by
          rw [isGlobalSet_iff]
          refine ⟨inter_subset_right, fun z hzR hzSub => ?_⟩
          by_contra hgt
          push Not at hgt
          have hsub_z : restrictedSpace m z ⊆ restrictedSpace m z₀ :=
            restrictedSpace_subset_of_subsumes hzSub
          have hinter1 : B₀ ∩ restrictedSpace m z = B ∩ restrictedSpace m z := by
            rw [inter_assoc, inter_eq_right.mpr hsub_z]
          have hinter2 : B₀ ∩ restrictedSpace m z₀ = B₀ := inter_eq_left.mpr inter_subset_right
          rw [hinter1, hinter2] at hgt
          have hsz1 : (supp z').card ≤ (supp z₀).card := card_le_card hz₀Sub.supp_subset
          have hsz2 : (supp z₀).card ≤ (supp z).card := card_le_card hzSub.supp_subset
          have hpow : (2 : ℝ) ^ ((supp z).card - (supp z₀).card) *
              (2 : ℝ) ^ ((supp z₀).card - (supp z').card) =
              (2 : ℝ) ^ ((supp z).card - (supp z').card) := by
            rw [← pow_add]; congr 1; omega
          have hzV : z ∈ V := by
            refine mem_filter.mpr ⟨mem_univ _, hzR, hzSub.trans hz₀Sub, ?_⟩
            calc (2 : ℝ) ^ ((supp z).card - (supp z').card) *
                    ((B.card : ℝ) / ((restrictedSpace m z').card : ℝ))
                = (2 : ℝ) ^ ((supp z).card - (supp z₀).card) *
                    ((2 : ℝ) ^ ((supp z₀).card - (supp z').card) *
                      ((B.card : ℝ) / ((restrictedSpace m z').card : ℝ))) := by rw [← hpow]; ring
              _ < (2 : ℝ) ^ ((supp z).card - (supp z₀).card) *
                    ((B₀.card : ℝ) / ((restrictedSpace m z₀).card : ℝ)) :=
                  mul_lt_mul_of_pos_left hz₀viol (by positivity)
              _ < ((B ∩ restrictedSpace m z).card : ℝ) / ((restrictedSpace m z).card : ℝ) := hgt
          have hle_max : (supp z).card ≤ (supp z₀).card := hz₀max z hzV
          have hsupp_eq : supp z₀ = supp z :=
            Finset.eq_of_subset_of_card_le hzSub.supp_subset hle_max
          have hzeq : z = z₀ := by
            funext e
            by_cases he : e ∈ supp z₀
            · exact hzSub e (mem_supp.mp he)
            · have he1 : z₀ e = .zero := by by_contra h; exact he (mem_supp.mpr h)
              have he2 : z e = .zero := by
                by_contra h; exact he (hsupp_eq.symm ▸ mem_supp.mpr h)
              rw [he1, he2]
          subst hzeq
          rw [Nat.sub_self, pow_zero, one_mul] at hgt
          exact lt_irrefl _ hgt
        -- Step density bound: `|supp z₀| + log₂(|Ω_{z₀}| / |B₀|) ≤ |supp z'| + log₂(|Ω_{z'}| /
        -- |B|)`
        have hstep_log : ((supp z₀).card : ℝ) +
              Real.logb 2 (((restrictedSpace m z₀).card : ℝ) / (B₀.card : ℝ)) ≤
            ((supp z').card : ℝ) +
              Real.logb 2 (((restrictedSpace m z').card : ℝ) / (B.card : ℝ)) := by
          have hsz : (supp z').card ≤ (supp z₀).card := card_le_card hz₀Sub.supp_subset
          have hratio_le : ((restrictedSpace m z₀).card : ℝ) / (B₀.card : ℝ) *
                (2 : ℝ) ^ ((supp z₀).card - (supp z').card) ≤
              ((restrictedSpace m z').card : ℝ) / (B.card : ℝ) := by
            have h1 := hz₀viol.le
            have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
            have hB₀pos : (0 : ℝ) < (B₀.card : ℝ) := Nat.cast_pos.mpr hB₀ne.card_pos
            have hsp0 : (0 : ℝ) < ((restrictedSpace m z₀).card : ℝ) :=
              Nat.cast_pos.mpr hz₀R.card_pos
            have hsp' : (0 : ℝ) < ((restrictedSpace m z').card : ℝ) :=
              Nat.cast_pos.mpr hz'.card_pos
            rw [mul_div_assoc', div_le_div_iff₀ hsp' hsp0] at h1
            rw [mul_comm, mul_div_assoc', div_le_div_iff₀ hB₀pos hBpos]
            linarith
          have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num)
            (mul_pos (div_pos (Nat.cast_pos.mpr hz₀R.card_pos) (Nat.cast_pos.mpr hB₀ne.card_pos))
              (by positivity)) hratio_le
          rw [Real.logb_mul (div_pos (Nat.cast_pos.mpr hz₀R.card_pos)
              (Nat.cast_pos.mpr hB₀ne.card_pos)).ne' (by positivity),
            Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
              Nat.cast_sub hsz] at hlog_le
          linarith
        set Brest := B \ B₀
        by_cases hrem : Brest = ∅
        · have hB₀_eq : B₀ = B := by
            refine Finset.eq_of_subset_of_card_le inter_subset_left ?_
            have := Finset.sdiff_eq_empty_iff_subset.mp hrem
            exact card_le_card this
          refine ⟨[(z₀, B₀)], ?_, ?_, ?_, ?_⟩
          · intro p hp; rcases List.mem_singleton.mp hp with rfl
            exact ⟨hz₀R, hz₀Sub, hB₀glob, hB₀ne⟩
          · simp
          · simp [hB₀_eq]
          · intro i
            rcases i with ⟨i, hi⟩
            simp only [List.length_cons, List.length_nil] at hi
            obtain rfl : i = 0 := by omega
            simp only [List.get_eq_getElem, List.getElem_cons_zero, List.drop_zero,
              List.foldr_cons, List.foldr_nil, union_empty]
            have hstep' := hstep_log
            rw [hB₀_eq] at hstep' ⊢
            exact hstep'
        · have hrem_ne : Brest.Nonempty := nonempty_iff_ne_empty.mpr hrem
          have hB₀sub : B₀ ⊆ B := inter_subset_left
          have hrem_lt : Brest.card < N := by
            rw [← hBcard, card_sdiff_of_subset hB₀sub]
            have := hB₀ne.card_pos; have := card_le_card hB₀sub; omega
          obtain ⟨Lrest, hLrest_prop, hLrest_disj, hLrest_cov, hLrest_log⟩ :=
            ih Brest.card hrem_lt Brest rfl (sdiff_subset.trans hBsub) hrem_ne
          refine ⟨(z₀, B₀) :: Lrest, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hz₀R, hz₀Sub, hB₀glob, hB₀ne⟩
            · exact hLrest_prop p hp'
          · rw [List.pairwise_cons]
            refine ⟨fun p hp => ?_, hLrest_disj⟩
            have hp_sub : p.2 ⊆ Brest := by
              rw [← hLrest_cov]
              intro x hx
              have hmem : ∀ (M : List (SignedGraph U × Finset (LabeledMatching U m))),
                  p ∈ M → x ∈ p.2 → x ∈ M.foldr (fun q acc => q.2 ∪ acc) ∅ := by
                intro M
                induction M with
                | nil => intro h; simp at h
                | cons a t iht =>
                  intro h hxp; rcases List.mem_cons.mp h with rfl | ht
                  · exact mem_union_left _ hxp
                  · exact mem_union_right _ (iht ht hxp)
              exact hmem Lrest hp hx
            exact Finset.disjoint_of_subset_right hp_sub disjoint_sdiff_self_right
          · simp only [List.foldr_cons, hLrest_cov, Brest, union_sdiff_of_subset hB₀sub]
          · intro i
            rcases i with ⟨i, hi⟩
            cases i with
            | zero =>
              simp only [List.get_eq_getElem, List.getElem_cons_zero, List.drop_zero,
                List.foldr_cons, hLrest_cov, Brest, union_sdiff_of_subset hB₀sub]
              exact hstep_log
            | succ j =>
              have hj : j < Lrest.length := by simp at hi; omega
              simpa only [List.get_eq_getElem, List.getElem_cons_succ, List.drop_succ_cons] using
                hLrest_log ⟨j, hj⟩
  obtain ⟨L, hLprop, hLdisj, hLcov, hLlog⟩ := hind A.card A rfl hA hAne
  refine ⟨L.length, fun i => (L.get i).1, fun i => (L.get i).2,
    fun i => (hLprop _ (List.get_mem L i)).1,
    fun i => (hLprop _ (List.get_mem L i)).2.1,
    fun i => (hLprop _ (List.get_mem L i)).2.2.1,
    fun i => (hLprop _ (List.get_mem L i)).2.2.2, ?_, ?_, ?_⟩
  · -- Pairwise disjointness
    intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_get.mp hLdisj i j hlt
    · exact (List.pairwise_iff_get.mp hLdisj j i hgt).symm
  · -- Union equals `A`
    have hfold_biUnion (M : List (SignedGraph U × Finset (LabeledMatching U m))) :
        M.foldr (fun p acc => p.2 ∪ acc) ∅ = univ.biUnion fun i : Fin M.length => (M.get i).2 := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · intro hx
        have hmem : ∀ (K : List (SignedGraph U × Finset (LabeledMatching U m))),
            x ∈ K.foldr (fun p acc => p.2 ∪ acc) ∅ → ∃ p ∈ K, x ∈ p.2 := by
          intro K; induction K with
          | nil => intro h; simp at h
          | cons a t iht =>
            intro h; rcases mem_union.mp h with ha | ht
            · exact ⟨a, List.mem_cons_self .., ha⟩
            · obtain ⟨p, hp, hxp⟩ := iht ht; exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        obtain ⟨p, hp, hxp⟩ := hmem M hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨i, hxp⟩
      · rintro ⟨i, hxi⟩
        have hmem : ∀ (K : List (SignedGraph U × Finset (LabeledMatching U m))) (p : _),
            p ∈ K → x ∈ p.2 → x ∈ K.foldr (fun q acc => q.2 ∪ acc) ∅ := by
          intro K p; induction K with
          | nil => intro h; simp at h
          | cons a t iht =>
            intro h hxp; rcases List.mem_cons.mp h with rfl | ht
            · exact mem_union_left _ hxp
            · exact mem_union_right _ (iht ht hxp)
        exact hmem M (M.get i) (List.get_mem M i) hxi
    rw [← hfold_biUnion L, hLcov]
  · -- Potential inequality via `riemann_log2_le`
    have hdisj_fin : Set.PairwiseDisjoint (univ : Finset (Fin L.length))
        (fun i => (L.get i).2) := by
      intro i _ j _ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact List.pairwise_iff_get.mp hLdisj i j hlt
      · exact (List.pairwise_iff_get.mp hLdisj j i hgt).symm
    have hcard_drop (i : Fin L.length) :
        ((L.drop i.1).foldr (fun p acc => p.2 ∪ acc)
            (∅ : Finset (LabeledMatching U m))).card =
          ∑ j ∈ univ.filter (fun j : Fin L.length => i ≤ j), (L.get j).2.card := by
      have hset : (L.drop i.1).foldr (fun p acc => p.2 ∪ acc)
            (∅ : Finset (LabeledMatching U m)) =
          (univ.filter fun j : Fin L.length => i ≤ j).biUnion fun j => (L.get j).2 := by
        ext x
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        have hmem_fold : ∀ (M : List (SignedGraph U × Finset (LabeledMatching U m))),
            x ∈ M.foldr (fun p acc => p.2 ∪ acc) ∅ ↔ ∃ p ∈ M, x ∈ p.2 := by
          intro M; induction M with
          | nil => simp
          | cons a t iht => simp only [List.foldr_cons, mem_union, iht, List.mem_cons,
            exists_eq_or_imp]
        rw [hmem_fold, List.exists_mem_iff_getElem]
        constructor
        · rintro ⟨m, hm, hxm⟩
          simp only [List.length_drop, List.getElem_drop] at hm hxm
          exact ⟨⟨i.1 + m, by omega⟩, by simp [Fin.le_def], hxm⟩
        · rintro ⟨j, hij, hxj⟩
          refine ⟨j.1 - i.1, by simp only [List.length_drop]; have : i.1 ≤ j.1 := hij; omega, ?_⟩
          simp only [List.getElem_drop]
          have heq : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
          simpa only [heq, List.get_eq_getElem] using hxj
      rw [hset, Finset.card_biUnion (fun a _ b _ hne => hdisj_fin (mem_univ a) (mem_univ b) hne)]
    have hcard_A : A.card = ∑ j : Fin L.length, (L.get j).2.card := by
      have hcov' : univ.biUnion (fun j : Fin L.length => (L.get j).2) = A := by
        have hfold_biUnion : L.foldr (fun p acc => p.2 ∪ acc) ∅ =
            univ.biUnion fun i : Fin L.length => (L.get i).2 := by
          ext x; simp only [mem_biUnion, mem_univ, true_and]
          have hmem_fold : ∀ (M : List (SignedGraph U × Finset (LabeledMatching U m))),
              x ∈ M.foldr (fun p acc => p.2 ∪ acc) ∅ ↔ ∃ p ∈ M, x ∈ p.2 := by
            intro M; induction M with
            | nil => simp
            | cons a t iht =>
              simp only [List.foldr_cons, mem_union, iht, List.mem_cons, exists_eq_or_imp]
          rw [hmem_fold, List.exists_mem_iff_get]
        rw [← hfold_biUnion, hLcov]
      rw [← hcov', Finset.card_biUnion (fun a _ b _ hne => hdisj_fin (mem_univ a) (mem_univ b) hne)]
    have hsum_w : ∑ i : Fin L.length, (((L.get i).2.card : ℝ) / (A.card : ℝ)) = 1 := by
      rw [← Finset.sum_div, hcard_A]; push_cast
      exact div_self (by
        have hpos : 0 < A.card := hAne.card_pos
        rw [hcard_A] at hpos; exact_mod_cast hpos.ne')
    have hterm_le (i : Fin L.length) :
        (((L.get i).2.card : ℝ) / (A.card : ℝ)) *
          (((supp (L.get i).1).card : ℝ) +
            Real.logb 2 (((restrictedSpace m (L.get i).1).card : ℝ) / ((L.get i).2.card : ℝ))) ≤
        (((L.get i).2.card : ℝ) / (A.card : ℝ)) *
          (((supp z').card : ℝ) +
            Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ)) +
            Real.logb 2 ((A.card : ℝ) /
              ∑ j ∈ univ.filter (fun j : Fin L.length => i ≤ j), ((L.get j).2.card : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hli := hLlog i
      rw [hcard_drop i] at hli
      push_cast at hli
      set S_i : ℝ := ∑ j ∈ univ.filter (fun j : Fin L.length => i ≤ j), ((L.get j).2.card : ℝ)
      have hSi_pos : 0 < S_i := sum_pos
        (fun j _ => Nat.cast_pos.mpr (hLprop _ (List.get_mem L j)).2.2.2.card_pos)
        ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
      have hsp_pos : (0 : ℝ) < ((restrictedSpace m z').card : ℝ) := Nat.cast_pos.mpr hz'.card_pos
      have hlog_split : Real.logb 2 (((restrictedSpace m z').card : ℝ) / S_i) =
          Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ)) +
            Real.logb 2 ((A.card : ℝ) / S_i) := by
        rw [← Real.logb_mul (div_pos hsp_pos hA_pos).ne' (div_pos hA_pos hSi_pos).ne']
        congr 1; field_simp
      linarith
    have hriem := riemann_log2_le (fun i : Fin L.length => ((L.get i).2.card : ℝ))
      (fun i => Nat.cast_pos.mpr (hLprop _ (List.get_mem L i)).2.2.2.card_pos)
    have hA_cast : (A.card : ℝ) = ∑ j : Fin L.length, ((L.get j).2.card : ℝ) := by
      rw [hcard_A]; push_cast; rfl
    rw [← hA_cast] at hriem
    calc ∑ i : Fin L.length, (((L.get i).2.card : ℝ) / (A.card : ℝ)) * _
        ≤ ∑ i : Fin L.length, (((L.get i).2.card : ℝ) / (A.card : ℝ)) *
            (((supp z').card : ℝ) +
              Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ)) +
              Real.logb 2 ((A.card : ℝ) /
                ∑ j ∈ univ.filter (fun j : Fin L.length => i ≤ j), ((L.get j).2.card : ℝ))) :=
          sum_le_sum fun i _ => hterm_le i
      _ = (∑ i : Fin L.length, (((L.get i).2.card : ℝ) / (A.card : ℝ))) *
            (((supp z').card : ℝ) +
              Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ))) +
          ∑ i : Fin L.length, (((L.get i).2.card : ℝ) / (A.card : ℝ)) *
            Real.logb 2 ((A.card : ℝ) /
              ∑ j ∈ univ.filter (fun j : Fin L.length => i ≤ j), ((L.get j).2.card : ℝ)) := by
          rw [Finset.sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => by ring
      _ ≤ 1 * (((supp z').card : ℝ) +
            Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ))) + 2 := by
          rw [hsum_w]; linarith
      _ = ((supp z').card : ℝ) +
            Real.logb 2 (((restrictedSpace m z').card : ℝ) / (A.card : ℝ)) + 2 := by ring

end DecompositionLemma

/-! ### Global Protocol Leaves and Lemma 2.9 (`structure_vs_randomness.tex:162-234`) -/

section GlobalProtocolTransform

/-- A leaf record `(ζ, R, ans)` of a `GlobalProtocol`. -/
structure GlobalLeaf (U : Type*) [Fintype U] [DecidableEq U] (m K : ℕ) where
  /-- Leaf restriction tuple `ζ`. -/
  zeta : Fin K → SignedGraph U
  /-- Leaf rectangle `R`. -/
  rect : Fin K → Finset (LabeledMatching U m)
  /-- Leaf output bit. -/
  ans : Bool
  /-- Each coordinate is `zeta i`-global. -/
  isGlobal : IsGlobalRect zeta rect
  /-- Each coordinate is nonempty. -/
  nonempty : ∀ i, (rect i).Nonempty

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Collect all leaves of a `GlobalProtocol`. -/
def GlobalProtocol.leaves {m K : ℕ} :
    {ζ : Fin K → SignedGraph U} → {R : Fin K → Finset (LabeledMatching U m)} →
    GlobalProtocol U m K ζ R → List (GlobalLeaf U m K)
  | ζ, R, .leaf hglob hne ans => [⟨ζ, R, ans, hglob, hne⟩]
  | _, _, .round _ _ _ _ _ _ _ _ _ _ children =>
      (List.finRange _).flatMap fun j => (children j).leaves

/-- Leaves of a leaf `GlobalProtocol`. -/
@[simp] theorem GlobalProtocol.leaves_leaf {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (hglob : IsGlobalRect ζ R)
    (hne : ∀ i, (R i).Nonempty) (ans : Bool) :
    (GlobalProtocol.leaf hglob hne ans).leaves = [⟨ζ, R, ans, hglob, hne⟩] := by rfl

/-- Leaves of a round `GlobalProtocol`. -/
@[simp] theorem GlobalProtocol.leaves_round {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (hglob : IsGlobalRect ζ R)
    (hne : ∀ i, (R i).Nonempty) (speaker : Fin K) (k : ℕ)
    (subZ : Fin k → SignedGraph U) (subA : Fin k → Finset (LabeledMatching U m))
    (hsub : ∀ j, Subsumes (subZ j) (ζ speaker))
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (subA j₁) (subA j₂))
    (hcover : univ.biUnion subA = R speaker)
    (hpot : (∑ j : Fin k,
      (((rectSet (Function.update R speaker (subA j))).card : ℝ) / ((rectSet R).card : ℝ)) *
        potential (Function.update ζ speaker (subZ j)) (Function.update R speaker (subA j))) ≤
      potential ζ R + 3)
    (children : ∀ j : Fin k, GlobalProtocol U m K
      (Function.update ζ speaker (subZ j)) (Function.update R speaker (subA j))) :
    (GlobalProtocol.round hglob hne speaker k subZ subA hsub hdisj hcover hpot children).leaves =
      (List.finRange k).flatMap fun j => (children j).leaves := by rfl

/-- Leaf partition specification for `GlobalProtocol.leaves`. -/
theorem GlobalProtocol.leaves_spec {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)} (gp : GlobalProtocol U m K ζ R) :
    (∀ y ∈ rectSet R, ∃ L ∈ gp.leaves, y ∈ rectSet L.rect) ∧
    (∀ L ∈ gp.leaves, rectSet L.rect ⊆ rectSet R) ∧
    (gp.leaves.Pairwise fun L₁ L₂ => Disjoint (rectSet L₁.rect) (rectSet L₂.rect)) ∧
    (∀ L ∈ gp.leaves, ∀ y ∈ rectSet L.rect, gp.run y = L.ans) := by
  induction gp with
  | leaf hglob hne ans =>
    refine ⟨fun y hy => ⟨⟨_, _, ans, hglob, hne⟩, List.mem_cons_self .., hy⟩,
      fun L hL => by rcases List.mem_singleton.mp hL with rfl; exact Subset.rfl,
      by simp [GlobalProtocol.leaves],
      fun L hL y _ => by rcases List.mem_singleton.mp hL with rfl; rfl⟩
  | @round ζ R hglob hne speaker k subZ subA hsub hdisj hcover hpot children ih =>
    have hsub_R (j : Fin k) : rectSet (Function.update R speaker (subA j)) ⊆ rectSet R := by
      intro y hy
      rw [mem_rectSet] at hy ⊢
      intro i
      by_cases hi : i = speaker
      · subst hi
        have := hy i
        simp only [Function.update_self] at this
        rw [← hcover]; exact mem_biUnion.mpr ⟨j, mem_univ _, this⟩
      · simpa [Function.update_of_ne hi] using hy i
    have hdisj_ch (j₁ j₂ : Fin k) (hne' : j₁ ≠ j₂) :
        Disjoint (rectSet (Function.update R speaker (subA j₁)))
          (rectSet (Function.update R speaker (subA j₂))) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have a1 : y speaker ∈ subA j₁ := by simpa using (mem_rectSet.mp h1) speaker
      have a2 : y speaker ∈ subA j₂ := by simpa using (mem_rectSet.mp h2) speaker
      exact Finset.disjoint_left.mp (hdisj hne') a1 a2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      have hsp : y speaker ∈ R speaker := (mem_rectSet.mp hy) speaker
      rw [← hcover, mem_biUnion] at hsp
      obtain ⟨j, _, hyj⟩ := hsp
      have hy_upd : y ∈ rectSet (Function.update R speaker (subA j)) := by
        rw [mem_rectSet]
        intro i
        by_cases hi : i = speaker
        · subst hi; simpa using hyj
        · simp [Function.update_of_ne hi, (mem_rectSet.mp hy) i]
      obtain ⟨L, hL, hyL⟩ := (ih j).1 y hy_upd
      exact ⟨L, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hL⟩, hyL⟩
    · intro L hL
      rcases List.mem_flatMap.mp hL with ⟨j, _, hLj⟩
      exact ((ih j).2.1 L hLj).trans (hsub_R j)
    · rw [GlobalProtocol.leaves]
      -- Pairwise over `flatMap` on `List.finRange k`
      have hpw_flat : ∀ (js : List (Fin k)), js.Nodup →
          (js.flatMap fun j => (children j).leaves).Pairwise
            (fun L₁ L₂ => Disjoint (rectSet L₁.rect) (rectSet L₂.rect)) := by
        intro js hnd
        induction js with
        | nil => simp
        | cons j₀ rest ihr =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(ih j₀).2.2.1, ihr hnd.2, fun L₁ h1 L₂ h2 => ?_⟩
          rcases List.mem_flatMap.mp h2 with ⟨j₁, hj₁, hL₂⟩
          have hne' : j₀ ≠ j₁ := fun h => hnd.1 (h ▸ hj₁)
          exact (hdisj_ch j₀ j₁ hne').mono ((ih j₀).2.1 L₁ h1) ((ih j₁).2.1 L₂ hL₂)
      exact hpw_flat (List.finRange k) (List.nodup_finRange k)
    · intro L hL y hyL
      rcases List.mem_flatMap.mp hL with ⟨j, _, hLj⟩
      have hy_upd : y ∈ rectSet (Function.update R speaker (subA j)) := (ih j).2.1 L hLj hyL
      have hyj : y speaker ∈ subA j := by simpa using (mem_rectSet.mp hy_upd) speaker
      have hex : ∃ j', y speaker ∈ subA j' := ⟨j, hyj⟩
      rw [GlobalProtocol.run_round, dite_eq_left hex]
      generalize hc : hex.choose = j'
      have hj' : j' = j := by
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj hne') (hc ▸ hex.choose_spec) hyj
      clear hc
      subst hj'
      exact (ih j').2.2.2 L hLj y hyL

/-- Advantage of a `GlobalProtocol` for distinguishing `D₁` and `D₀`. -/
noncomputable def globalAdv {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)}
    (D₁ D₀ : PMF (Fin K → LabeledMatching U m)) (gp : GlobalProtocol U m K ζ R) : ℝ :=
  |(D₁.toOuterMeasure {y | gp.run y = true}).toReal -
    (D₀.toOuterMeasure {y | gp.run y = true}).toReal|

theorem globalAdv_eq {m K : ℕ} {ζ : Fin K → SignedGraph U}
    {R : Fin K → Finset (LabeledMatching U m)}
    (D₁ D₀ : PMF (Fin K → LabeledMatching U m)) (gp : GlobalProtocol U m K ζ R) :
    globalAdv D₁ D₀ gp =
      |(D₁.toOuterMeasure {y | gp.run y = true}).toReal -
        (D₀.toOuterMeasure {y | gp.run y = true}).toReal| := by
  rfl

/-- **Lemma 2.9** (`structure_vs_randomness.tex:162-234`, `lem:arbitrary_to_global`):
given any deterministic `NIHProtocol` of depth `≤ r` on `(Ω^{U, m})^K` (`2m ≤ |U|`) and any two
distributions `D₁, D₀`, there exists a `GlobalProtocol` starting from `(0, Ω^K)` with at most `r`
rounds whose advantage is at least `detAdv D₁ D₀ prot`. -/
theorem arbitrary_to_global {m K : ℕ} (hmn : 2 * m ≤ Fintype.card U)
    (D₁ D₀ : PMF (Fin K → LabeledMatching U m))
    (prot : NIHProtocol (fun _ : Fin K => LabeledMatching U m) Bool) :
    ∃ gp : GlobalProtocol U m K (fun _ => zeroConstraint U) (fun _ => univ),
      gp.rounds ≤ prot.depth ∧ detAdv D₁ D₀ prot ≤ globalAdv D₁ D₀ gp := by
  classical
  have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
  -- Recursive construction maintaining leaf optimality and `prot.run`-monochromaticity
  have hbuild : ∀ (p : NIHProtocol (fun _ : Fin K => LabeledMatching U m) Bool)
      (ζ : Fin K → SignedGraph U) (R : Fin K → Finset (LabeledMatching U m)),
      IsGlobalRect ζ R → (∀ i, IsRestriction m (ζ i)) → (∀ i, (R i).Nonempty) →
      ∃ gp : GlobalProtocol U m K ζ R,
        gp.rounds ≤ p.depth ∧
        (∀ L ∈ gp.leaves,
          L.ans = decide ((D₀.toOuterMeasure (rectSet L.rect : Set _)).toReal ≤
            (D₁.toOuterMeasure (rectSet L.rect : Set _)).toReal)) ∧
        (∀ L ∈ gp.leaves, ∃ b : Bool, ∀ y ∈ rectSet L.rect, p.run y = b) := by
    intro p
    induction p with
    | output b =>
      intro ζ R hglob _ hne
      let ans := decide ((D₀.toOuterMeasure (rectSet R : Set _)).toReal ≤
        (D₁.toOuterMeasure (rectSet R : Set _)).toReal)
      refine ⟨GlobalProtocol.leaf hglob hne ans, le_rfl, ?_, ?_⟩
      · intro L hL; rcases List.mem_singleton.mp hL with rfl; rfl
      · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨b, fun _ _ => rfl⟩
    | speak speaker send p₀ p₁ ih₀ ih₁ =>
      intro ζ R hglob hrest hne
      set A := R speaker
      set A₀ := A.filter fun x => send x = false
      set A₁ := A.filter fun x => send x = true
      have hA_union : A₀ ∪ A₁ = A := by
        ext x; simp only [A₀, A₁, mem_union, mem_filter]
        cases send x <;> simp
      have hA_disj : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]; intro x h0 h1
        have a := (mem_filter.mp h0).2; have b := (mem_filter.mp h1).2
        rw [a] at b; cases b
      by_cases h0e : A₀ = ∅
      · have hA₁_eq : A₁ = A := by rw [← hA_union, h0e, empty_union]
        obtain ⟨gp, hr, hopt, hmono⟩ := ih₁ ζ R hglob hrest hne
        refine ⟨gp, hr.trans (by rw [NIHProtocol.depth_speak]; omega), hopt, fun L hL => ?_⟩
        obtain ⟨b, hb⟩ := hmono L hL
        refine ⟨b, fun y hy => ?_⟩
        have hyA : y speaker ∈ A := (mem_rectSet.mp (gp.leaves_spec.2.1 L hL hy)) speaker
        have hy1 : y speaker ∈ A₁ := hA₁_eq.symm ▸ hyA
        have hst : send (y speaker) = true := (mem_filter.mp hy1).2
        rw [NIHProtocol.run_speak, hst]
        exact hb y hy
      · by_cases h1e : A₁ = ∅
        · have hA₀_eq : A₀ = A := by rw [← hA_union, h1e, union_empty]
          obtain ⟨gp, hr, hopt, hmono⟩ := ih₀ ζ R hglob hrest hne
          refine ⟨gp, hr.trans (by rw [NIHProtocol.depth_speak]; omega), hopt, fun L hL => ?_⟩
          obtain ⟨b, hb⟩ := hmono L hL
          refine ⟨b, fun y hy => ?_⟩
          have hyA : y speaker ∈ A := (mem_rectSet.mp (gp.leaves_spec.2.1 L hL hy)) speaker
          have hy0 : y speaker ∈ A₀ := hA₀_eq.symm ▸ hyA
          have hsf : send (y speaker) = false := (mem_filter.mp hy0).2
          rw [NIHProtocol.run_speak, hsf]
          exact hb y hy
        · -- Both `A₀` and `A₁` are nonempty: decompose both via Lemma 2.6
          have hA₀ne : A₀.Nonempty := nonempty_iff_ne_empty.mpr h0e
          have hA₁ne : A₁.Nonempty := nonempty_iff_ne_empty.mpr h1e
          have hAsub : A ⊆ restrictedSpace m (ζ speaker) :=
            (isGlobalSet_iff.mp ((isGlobalRect_iff.mp hglob) speaker)).1
          obtain ⟨k₀, subZ₀, subA₀, hR₀, hS₀, hG₀, hN₀, hD₀, hU₀, hP₀⟩ :=
            decomposition_lemma (hrest speaker) ((filter_subset _ _).trans hAsub) hA₀ne
          obtain ⟨k₁, subZ₁, subA₁, hR₁, hS₁, hG₁, hN₁, hD₁, hU₁, hP₁⟩ :=
            decomposition_lemma (hrest speaker) ((filter_subset _ _).trans hAsub) hA₁ne
          change univ.biUnion subA₀ = A₀ at hU₀
          change univ.biUnion subA₁ = A₁ at hU₁
          let subZ : Fin (k₀ + k₁) → SignedGraph U := Fin.addCases subZ₀ subZ₁
          let subA : Fin (k₀ + k₁) → Finset (LabeledMatching U m) := Fin.addCases subA₀ subA₁
          have hsub_all (j : Fin (k₀ + k₁)) : Subsumes (subZ j) (ζ speaker) := by
            induction j using Fin.addCases with
            | left a => simpa [subZ] using hS₀ a
            | right b => simpa [subZ] using hS₁ b
          have hrest_upd (j : Fin (k₀ + k₁)) (i : Fin K) :
              IsRestriction m (Function.update ζ speaker (subZ j) i) := by
            by_cases hi : i = speaker
            · subst hi; simp only [Function.update_self]
              induction j using Fin.addCases with
              | left a => simpa [subZ] using hR₀ a
              | right b => simpa [subZ] using hR₁ b
            · simp only [Function.update_of_ne hi]; exact hrest i
          have hglob_upd (j : Fin (k₀ + k₁)) :
              IsGlobalRect (Function.update ζ speaker (subZ j))
                (Function.update R speaker (subA j)) := by
            rw [isGlobalRect_iff]
            intro i
            by_cases hi : i = speaker
            · subst hi; simp only [Function.update_self]
              induction j using Fin.addCases with
              | left a => simpa [subZ, subA] using hG₀ a
              | right b => simpa [subZ, subA] using hG₁ b
            · simp only [Function.update_of_ne hi]; exact (isGlobalRect_iff.mp hglob) i
          have hne_upd (j : Fin (k₀ + k₁)) (i : Fin K) :
              (Function.update R speaker (subA j) i).Nonempty := by
            by_cases hi : i = speaker
            · subst hi; simp only [Function.update_self]
              induction j using Fin.addCases with
              | left a => simpa [subA] using hN₀ a
              | right b => simpa [subA] using hN₁ b
            · simp only [Function.update_of_ne hi]; exact hne i
          have hdisj_all : Pairwise fun j₁ j₂ : Fin (k₀ + k₁) => Disjoint (subA j₁) (subA j₂) := by
            intro j₁ j₂ hne'
            induction j₁ using Fin.addCases with
            | left a₁ =>
              induction j₂ using Fin.addCases with
              | left a₂ =>
                simp only [subA, Fin.addCases_left]
                exact hD₀ (fun h => hne' (by rw [h]))
              | right b₂ =>
                simp only [subA, Fin.addCases_left, Fin.addCases_right]
                have h1 : subA₀ a₁ ⊆ A₀ := by
                  rw [← hU₀]; exact subset_biUnion_of_mem subA₀ (mem_univ a₁)
                have h2 : subA₁ b₂ ⊆ A₁ := by
                  rw [← hU₁]; exact subset_biUnion_of_mem subA₁ (mem_univ b₂)
                exact hA_disj.mono h1 h2
            | right b₁ =>
              induction j₂ using Fin.addCases with
              | left a₂ =>
                simp only [subA, Fin.addCases_left, Fin.addCases_right]
                have h1 : subA₁ b₁ ⊆ A₁ := by
                  rw [← hU₁]; exact subset_biUnion_of_mem subA₁ (mem_univ b₁)
                have h2 : subA₀ a₂ ⊆ A₀ := by
                  rw [← hU₀]; exact subset_biUnion_of_mem subA₀ (mem_univ a₂)
                exact hA_disj.symm.mono h1 h2
              | right b₂ =>
                simp only [subA, Fin.addCases_right]
                exact hD₁ (fun h => hne' (by rw [h]))
          have hcover_all : univ.biUnion subA = A := by
            ext x
            simp only [mem_biUnion, mem_univ, true_and]
            constructor
            · rintro ⟨j, hj⟩
              induction j using Fin.addCases with
              | left a =>
                simp only [subA, Fin.addCases_left] at hj
                rw [← hA_union]; exact mem_union_left _ (hU₀ ▸ mem_biUnion.mpr ⟨a, mem_univ _, hj⟩)
              | right b =>
                simp only [subA, Fin.addCases_right] at hj
                rw [← hA_union]; exact mem_union_right _ (hU₁ ▸ mem_biUnion.mpr ⟨b, mem_univ _, hj⟩)
            · intro hx
              rw [← hA_union, mem_union] at hx
              rcases hx with h0 | h1
              · rw [← hU₀, mem_biUnion] at h0
                obtain ⟨a, _, ha⟩ := h0
                exact ⟨Fin.castAdd k₁ a, by simpa [subA] using ha⟩
              · rw [← hU₁, mem_biUnion] at h1
                obtain ⟨b, _, hb⟩ := h1
                exact ⟨Fin.natAdd k₀ b, by simpa [subA] using hb⟩
          -- Verify potential inequality `≤ potential ζ R + 3` using Lemma 2.6 +
          -- `binary_entropy_le_one`
          have hpot_all : ∑ j : Fin (k₀ + k₁),
                (((rectSet (Function.update R speaker (subA j))).card : ℝ) /
                  ((rectSet R).card : ℝ)) *
                potential (Function.update ζ speaker (subZ j))
                  (Function.update R speaker (subA j)) ≤ potential ζ R + 3 := by
            have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (hne speaker).card_pos
            have hA₀_pos : (0 : ℝ) < (A₀.card : ℝ) := Nat.cast_pos.mpr hA₀ne.card_pos
            have hA₁_pos : (0 : ℝ) < (A₁.card : ℝ) := Nat.cast_pos.mpr hA₁ne.card_pos
            have hcard_ratio (B : Finset (LabeledMatching U m)) :
                ((rectSet (Function.update R speaker B)).card : ℝ) / ((rectSet R).card : ℝ) =
                  (B.card : ℝ) / (A.card : ℝ) := by
              rw [card_rectSet, card_rectSet]
              have hprod1 := Finset.mul_prod_erase (univ : Finset (Fin K))
                (fun i => (Function.update R speaker B i).card) (mem_univ speaker)
              have hprod2 := Finset.mul_prod_erase (univ : Finset (Fin K))
                (fun i => (R i).card) (mem_univ speaker)
              have hrest_eq : ∏ i ∈ univ.erase speaker, (Function.update R speaker B i).card =
                  ∏ i ∈ univ.erase speaker, (R i).card :=
                prod_congr rfl fun i hi => by simp [Function.update_of_ne (ne_of_mem_erase hi)]
              rw [← hprod1, ← hprod2, Function.update_self, hrest_eq]
              push_cast
              have hrest_pos : (0 : ℝ) < ∏ i ∈ univ.erase speaker, ((R i).card : ℝ) :=
                Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hne i).card_pos
              have hrest_pos' : (∏ i ∈ univ.erase speaker, ((R i).card : ℝ)) ≠ 0 := hrest_pos.ne'
              exact mul_div_mul_right _ _ hrest_pos'
            have hpot_diff (z : SignedGraph U) (B : Finset (LabeledMatching U m)) :
                potential (Function.update ζ speaker z) (Function.update R speaker B) =
                  potential ζ R -
                    (((supp (ζ speaker)).card : ℝ) +
                      Real.logb 2 (((restrictedSpace m (ζ speaker)).card : ℝ) / (A.card : ℝ))) +
                    (((supp z).card : ℝ) +
                      Real.logb 2 (((restrictedSpace m z).card : ℝ) / (B.card : ℝ))) := by
              rw [potential_eq, potential_eq,
                ← Finset.add_sum_erase _ _ (mem_univ speaker),
                ← Finset.add_sum_erase _ _ (mem_univ speaker)]
              have hrest_eq : ∑ i ∈ univ.erase speaker,
                    (((supp (Function.update ζ speaker z i)).card : ℝ) +
                      Real.logb 2 (((restrictedSpace m (Function.update ζ speaker z i)).card : ℝ) /
                        ((Function.update R speaker B i).card : ℝ))) =
                  ∑ i ∈ univ.erase speaker,
                    (((supp (ζ i)).card : ℝ) +
                      Real.logb 2 (((restrictedSpace m (ζ i)).card : ℝ) / ((R i).card : ℝ))) :=
                sum_congr rfl fun i hi => by
                  simp [Function.update_of_ne (ne_of_mem_erase hi)]
              rw [Function.update_self, Function.update_self, hrest_eq]; ring
            simp_rw [hcard_ratio, hpot_diff]
            have hsum_w0 : ∑ a : Fin k₀, ((subA₀ a).card : ℝ) = (A₀.card : ℝ) := by
              have h := congrArg Finset.card hU₀
              rw [Finset.card_biUnion (fun a _ b _ hne' => hD₀ hne')] at h
              exact_mod_cast h
            have hsum_w1 : ∑ b : Fin k₁, ((subA₁ b).card : ℝ) = (A₁.card : ℝ) := by
              have h := congrArg Finset.card hU₁
              rw [Finset.card_biUnion (fun a _ b _ hne' => hD₁ hne')] at h
              exact_mod_cast h
            have hA_sum : (A₀.card : ℝ) + (A₁.card : ℝ) = (A.card : ℝ) := by
              have := card_union_of_disjoint hA_disj
              rw [hA_union] at this; exact_mod_cast this.symm
            set p0 : ℝ := (A₀.card : ℝ) / (A.card : ℝ)
            set p1 : ℝ := (A₁.card : ℝ) / (A.card : ℝ)
            have hp0 : 0 < p0 := div_pos hA₀_pos hA_pos
            have hp1 : 0 < p1 := div_pos hA₁_pos hA_pos
            have hp01 : p0 + p1 = 1 := by simp only [p0, p1, ← add_div, hA_sum, div_self hA_pos.ne']
            have hsp_pos : (0 : ℝ) < ((restrictedSpace m (ζ speaker)).card : ℝ) :=
              Nat.cast_pos.mpr (hrest speaker).card_pos
            have hlog_split0 :
                Real.logb 2 (((restrictedSpace m (ζ speaker)).card : ℝ) / (A₀.card : ℝ)) =
                Real.logb 2 (((restrictedSpace m (ζ speaker)).card : ℝ) / (A.card : ℝ)) +
                  Real.logb 2 (1 / p0) := by
              rw [← Real.logb_mul (div_pos hsp_pos hA_pos).ne' (div_pos one_pos hp0).ne']
              congr 1; simp only [p0]; field_simp
            have hlog_split1 :
                Real.logb 2 (((restrictedSpace m (ζ speaker)).card : ℝ) / (A₁.card : ℝ)) =
                Real.logb 2 (((restrictedSpace m (ζ speaker)).card : ℝ) / (A.card : ℝ)) +
                  Real.logb 2 (1 / p1) := by
              rw [← Real.logb_mul (div_pos hsp_pos hA_pos).ne' (div_pos one_pos hp1).ne']
              congr 1; simp only [p1]; field_simp
            set C₀ : ℝ := potential ζ R -
              (((supp (ζ speaker)).card : ℝ) +
                Real.logb 2 (((restrictedSpace m (ζ speaker)).card : ℝ) / (A.card : ℝ)))
            have hleft : ∑ a : Fin k₀, (((subA₀ a).card : ℝ) / (A.card : ℝ)) *
                  (C₀ + (((supp (subZ₀ a)).card : ℝ) +
                    Real.logb 2
                      (((restrictedSpace m (subZ₀ a)).card : ℝ) / ((subA₀ a).card : ℝ)))) ≤
                p0 * (potential ζ R + Real.logb 2 (1 / p0) + 2) := by
              have hrew : ∑ a : Fin k₀, (((subA₀ a).card : ℝ) / (A.card : ℝ)) *
                    (C₀ + (((supp (subZ₀ a)).card : ℝ) +
                      Real.logb 2
                        (((restrictedSpace m (subZ₀ a)).card : ℝ) / ((subA₀ a).card : ℝ)))) =
                  p0 * (C₀ + ∑ a : Fin k₀, (((subA₀ a).card : ℝ) / (A₀.card : ℝ)) *
                    (((supp (subZ₀ a)).card : ℝ) +
                      Real.logb 2
                        (((restrictedSpace m (subZ₀ a)).card : ℝ) / ((subA₀ a).card : ℝ)))) := by
                have hw0' : ∑ a : Fin k₀, ((subA₀ a).card : ℝ) / (A.card : ℝ) = p0 := by
                  rw [← Finset.sum_div, hsum_w0]
                have h1 : p0 * C₀ =
                    ∑ a : Fin k₀, ((subA₀ a).card : ℝ) / (A.card : ℝ) * C₀ := by
                  rw [← hw0', Finset.sum_mul]
                have h2 : p0 * ∑ a : Fin k₀, (((subA₀ a).card : ℝ) / (A₀.card : ℝ)) *
                      (((supp (subZ₀ a)).card : ℝ) +
                        Real.logb 2 (((restrictedSpace m (subZ₀ a)).card : ℝ) /
                          ((subA₀ a).card : ℝ))) =
                    ∑ a : Fin k₀, (((subA₀ a).card : ℝ) / (A.card : ℝ)) *
                      (((supp (subZ₀ a)).card : ℝ) +
                        Real.logb 2 (((restrictedSpace m (subZ₀ a)).card : ℝ) /
                          ((subA₀ a).card : ℝ))) := by
                  rw [Finset.mul_sum]
                  refine sum_congr rfl fun a _ => ?_
                  simp only [p0]; field_simp
                rw [mul_add, h1, h2, ← sum_add_distrib]
                refine sum_congr rfl fun a _ => by ring
              rw [hrew]
              refine mul_le_mul_of_nonneg_left ?_ hp0.le
              linarith [hP₀, hlog_split0]
            have hright : ∑ b : Fin k₁, (((subA₁ b).card : ℝ) / (A.card : ℝ)) *
                  (C₀ + (((supp (subZ₁ b)).card : ℝ) +
                    Real.logb 2
                      (((restrictedSpace m (subZ₁ b)).card : ℝ) / ((subA₁ b).card : ℝ)))) ≤
                p1 * (potential ζ R + Real.logb 2 (1 / p1) + 2) := by
              have hrew : ∑ b : Fin k₁, (((subA₁ b).card : ℝ) / (A.card : ℝ)) *
                    (C₀ + (((supp (subZ₁ b)).card : ℝ) +
                      Real.logb 2
                        (((restrictedSpace m (subZ₁ b)).card : ℝ) / ((subA₁ b).card : ℝ)))) =
                  p1 * (C₀ + ∑ b : Fin k₁, (((subA₁ b).card : ℝ) / (A₁.card : ℝ)) *
                    (((supp (subZ₁ b)).card : ℝ) +
                      Real.logb 2
                        (((restrictedSpace m (subZ₁ b)).card : ℝ) / ((subA₁ b).card : ℝ)))) := by
                have hw1' : ∑ b : Fin k₁, ((subA₁ b).card : ℝ) / (A.card : ℝ) = p1 := by
                  rw [← Finset.sum_div, hsum_w1]
                have h1 : p1 * C₀ =
                    ∑ b : Fin k₁, ((subA₁ b).card : ℝ) / (A.card : ℝ) * C₀ := by
                  rw [← hw1', Finset.sum_mul]
                have h2 : p1 * ∑ b : Fin k₁, (((subA₁ b).card : ℝ) / (A₁.card : ℝ)) *
                      (((supp (subZ₁ b)).card : ℝ) +
                        Real.logb 2 (((restrictedSpace m (subZ₁ b)).card : ℝ) /
                          ((subA₁ b).card : ℝ))) =
                    ∑ b : Fin k₁, (((subA₁ b).card : ℝ) / (A.card : ℝ)) *
                      (((supp (subZ₁ b)).card : ℝ) +
                        Real.logb 2 (((restrictedSpace m (subZ₁ b)).card : ℝ) /
                          ((subA₁ b).card : ℝ))) := by
                  rw [Finset.mul_sum]
                  refine sum_congr rfl fun b _ => ?_
                  simp only [p1]; field_simp
                rw [mul_add, h1, h2, ← sum_add_distrib]
                refine sum_congr rfl fun b _ => by ring
              rw [hrew]
              refine mul_le_mul_of_nonneg_left ?_ hp1.le
              linarith [hP₁, hlog_split1]
            rw [Fin.sum_univ_add]
            simp only [subA, subZ, Fin.addCases_left, Fin.addCases_right]
            have hent := binary_entropy_le_one hp0 hp1 hp01
            calc _ ≤ p0 * (potential ζ R + Real.logb 2 (1 / p0) + 2) +
                    p1 * (potential ζ R + Real.logb 2 (1 / p1) + 2) := add_le_add hleft hright
              _ = (p0 + p1) * (potential ζ R + 2) +
                    (p0 * Real.logb 2 (1 / p0) + p1 * Real.logb 2 (1 / p1)) := by ring
              _ ≤ 1 * (potential ζ R + 2) + 1 := by rw [hp01]; linarith
              _ = potential ζ R + 3 := by ring
          -- Build children recursively
          have hch_ex (j : Fin (k₀ + k₁)) :
              ∃ gp : GlobalProtocol U m K (Function.update ζ speaker (subZ j))
                (Function.update R speaker (subA j)),
                gp.rounds ≤ max p₀.depth p₁.depth ∧
                (∀ L ∈ gp.leaves,
                  L.ans = decide ((D₀.toOuterMeasure (rectSet L.rect : Set _)).toReal ≤
                    (D₁.toOuterMeasure (rectSet L.rect : Set _)).toReal)) ∧
                (∀ L ∈ gp.leaves, ∃ b : Bool, ∀ y ∈ rectSet L.rect,
                  (NIHProtocol.speak speaker send p₀ p₁).run y = b) := by
            induction j using Fin.addCases with
            | left a =>
              obtain ⟨gp, hr, hopt, hmono⟩ := ih₀ _ _ (hglob_upd (Fin.castAdd k₁ a))
                (hrest_upd (Fin.castAdd k₁ a)) (hne_upd (Fin.castAdd k₁ a))
              refine ⟨gp, hr.trans (le_max_left _ _), hopt, fun L hL => ?_⟩
              obtain ⟨b, hb⟩ := hmono L hL
              refine ⟨b, fun y hy => ?_⟩
              have hyA : y speaker ∈ subA₀ a := by
                simpa [subA] using (mem_rectSet.mp (gp.leaves_spec.2.1 L hL hy)) speaker
              have hy0 : y speaker ∈ A₀ := hU₀ ▸ mem_biUnion.mpr ⟨a, mem_univ _, hyA⟩
              have hsf : send (y speaker) = false := (mem_filter.mp hy0).2
              rw [NIHProtocol.run_speak, hsf]
              exact hb y hy
            | right c =>
              obtain ⟨gp, hr, hopt, hmono⟩ := ih₁ _ _ (hglob_upd (Fin.natAdd k₀ c))
                (hrest_upd (Fin.natAdd k₀ c)) (hne_upd (Fin.natAdd k₀ c))
              refine ⟨gp, hr.trans (le_max_right _ _), hopt, fun L hL => ?_⟩
              obtain ⟨b, hb⟩ := hmono L hL
              refine ⟨b, fun y hy => ?_⟩
              have hyA : y speaker ∈ subA₁ c := by
                simpa [subA] using (mem_rectSet.mp (gp.leaves_spec.2.1 L hL hy)) speaker
              have hy1 : y speaker ∈ A₁ := hU₁ ▸ mem_biUnion.mpr ⟨c, mem_univ _, hyA⟩
              have hst : send (y speaker) = true := (mem_filter.mp hy1).2
              rw [NIHProtocol.run_speak, hst]
              exact hb y hy
          let children : ∀ j : Fin (k₀ + k₁),
              GlobalProtocol U m K (Function.update ζ speaker (subZ j))
                (Function.update R speaker (subA j)) := fun j => (hch_ex j).choose
          let gp : GlobalProtocol U m K ζ R :=
            GlobalProtocol.round hglob hne speaker (k₀ + k₁) subZ subA hsub_all hdisj_all
              hcover_all hpot_all children
          refine ⟨gp, ?_, ?_, ?_⟩
          · simp only [gp, GlobalProtocol.rounds_round, NIHProtocol.depth_speak]
            have hsup : (univ.sup fun j : Fin (k₀ + k₁) => (children j).rounds) ≤
                max p₀.depth p₁.depth :=
              Finset.sup_le fun j _ => (hch_ex j).choose_spec.1
            omega
          · intro L hL
            rcases List.mem_flatMap.mp hL with ⟨j, _, hLj⟩
            exact (hch_ex j).choose_spec.2.1 L hLj
          · intro L hL
            rcases List.mem_flatMap.mp hL with ⟨j, _, hLj⟩
            exact (hch_ex j).choose_spec.2.2 L hLj
  -- Root rectangle `(0, Ω^K)` is trivially global and nonempty
  have hglob0 : IsGlobalRect (fun _ : Fin K => zeroConstraint U)
      (fun _ : Fin K => (univ : Finset (LabeledMatching U m))) := by
    rw [isGlobalRect_iff]
    intro _
    rw [isGlobalSet_iff]
    refine ⟨by simp, fun z hz _ => ?_⟩
    rw [univ_inter, univ_inter, restrictedSpace_zeroConstraint,
      div_self (Nat.cast_pos.mpr hz.card_pos).ne',
      div_self (Nat.cast_pos.mpr Fintype.card_pos).ne', mul_one]
    exact one_le_pow₀ (by norm_num)
  have hrest0 (i : Fin K) : IsRestriction m (zeroConstraint U) := by
    rw [isRestriction_iff_nonempty, restrictedSpace_zeroConstraint]; exact univ_nonempty
  obtain ⟨gp, hrounds, hopt, hmono⟩ := hbuild prot _ _ hglob0 hrest0 (fun _ => univ_nonempty)
  refine ⟨gp, hrounds, ?_⟩
  rcases gp.leaves_spec with ⟨hcov, _, hdisj, hrun⟩
  have hrect_univ : rectSet (fun _ : Fin K => (univ : Finset (LabeledMatching U m))) = univ := by
    ext y; simp
  -- Discrepancy upper bound for `prot` using `gp.leaves` (each monochromatic for `prot.run`)
  let L_prot := gp.leaves.map fun L =>
    (rectSet L.rect, if h : L ∈ gp.leaves then (hmono L h).choose else false)
  have hprot_le := discrepancy_of_partition D₁ D₀ prot.run L_prot
    (fun y => by
      obtain ⟨L, hL, hyL⟩ := hcov y (hrect_univ ▸ mem_univ y)
      exact ⟨_, List.mem_map.mpr ⟨L, hL, rfl⟩, hyL⟩)
    (by rw [List.pairwise_map]; exact hdisj)
    (fun p hp y hyp => by
      rcases List.mem_map.mp hp with ⟨L, hL, rfl⟩
      simp only [dite_eq_left hL]
      exact (hmono L hL).choose_spec y hyp)
  -- Exact discrepancy equality for `gp` using `gp.leaves` (optimal leaf bits)
  let L_gp := gp.leaves.map fun L => (rectSet L.rect, L.ans)
  have hgp_eq := discrepancy_of_partition_opt_eq D₁ D₀ gp.run L_gp
    (fun y => by
      obtain ⟨L, hL, hyL⟩ := hcov y (hrect_univ ▸ mem_univ y)
      exact ⟨_, List.mem_map.mpr ⟨L, hL, rfl⟩, hyL⟩)
    (by rw [List.pairwise_map]; exact hdisj)
    (fun p hp y hyp => by
      rcases List.mem_map.mp hp with ⟨L, hL, rfl⟩
      exact hrun L hL y hyp)
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨L, hL, rfl⟩
      exact hopt L hL)
  rw [detAdv_eq, globalAdv_eq, hgp_eq]
  simpa only [L_prot, L_gp, List.map_map, Function.comp_def] using hprot_le

end GlobalProtocolTransform

end Papers.arxiv_2503_23404
