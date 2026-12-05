module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12196.Defs
public import Papers.arxiv_2504_12196.Preliminaries
public import Papers.arxiv_2504_12196.ConnectorsAndWarnke
public import Papers.arxiv_2504_12196.Section3GreedyWald
public import PaperLib.Probability.Concentration.TypicalBoundedDifferences
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section 3 (Part 2): Slice Decomposition, Connector Surgery, and Warnke Concentration

Formalization of the concentration part of Section 3 (`\label{sec:3}`,
`LongOrderedPaths_rev_4_1_2026.tex`, `L551–596`) of Dudek–Frieze–Pegden (*Loose paths in random
ordered hypergraphs*, `arXiv:2504.12196`, rev. 2026-04-02), proving the lower bound for
$\sqrt{\log n} / n^{(r-1)/4} \ll p \le 1 - o(1)$ via vertex-max slice decomposition, connector
surgery, and Warnke's typical bounded differences inequality (`ConnectorsAndWarnke.lean`,
`PaperLib.Probability.Concentration.TypicalBoundedDifferences`), building on
`Section3GreedyWald.lean`.

## Main declarations

- `Papers.arxiv_2504_12196.sec3_lower_bound_expectedGreedyStep`:
  a.a.s. lower bound `ℓ_max ≥ (1 - ε) * n / expectedGreedyStep r (p n)`.
- `Papers.arxiv_2504_12196.sec3_lower_bound_const`:
  Section 3 a.a.s. lower bound for `p ≥ c > 0` (Theorem 1.1 and Corollary 1.2).
- `Papers.arxiv_2504_12196.sec3_lower_bound_sparse`:
  Section 3 a.a.s. sparse lower bound `ℓ_max ≥ c₁ * n * p^(1/(r-1))` (Theorem 1.4).

## Source correspondence

- Section 3 (`LongOrderedPaths_rev_4_1_2026.tex`, `L551–596`): vertex-max slice partition (`L551`),
  connector surgery (`L554–568`), Warnke concentration and lower bounds (`L569–595`).

## Formalization Notes

None (uses the repaired Lemma 2.3 from `ConnectorsAndWarnke.lean`).
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval

/-! ### Part 2: Vertex-max slice partition, connector surgery, and typical bounded differences -/

section SliceAndWarnke

private def sliceOf {r n : ℕ} (hr : 1 ≤ r) (e : EdgeIndex r (Fin n)) : Fin n :=
  e.1.max' (Finset.card_pos.mp (by rw [e.2]; omega))

private abbrev MaxEdgeSlice (r n : ℕ) (hr : 1 ≤ r) (i : Fin n) : Type :=
  {e : EdgeIndex r (Fin n) // sliceOf hr e = i}

private def sliceFun {r n : ℕ} (hr : 1 ≤ r) (ω : EdgeConfig r (Fin n)) :
    ∀ i : Fin n, MaxEdgeSlice r n hr i → Bool :=
  fun _ e ↦ ω e.1

private def sliceInv {r n : ℕ} (hr : 1 ≤ r)
    (W : ∀ i : Fin n, MaxEdgeSlice r n hr i → Bool) : EdgeConfig r (Fin n) :=
  fun e ↦ W (sliceOf hr e) ⟨e, rfl⟩

private def sliceEquiv (r n : ℕ) (hr : 1 ≤ r) :
    EdgeConfig r (Fin n) ≃ᵐ ∀ i : Fin n, MaxEdgeSlice r n hr i → Bool where
  toFun := sliceFun hr
  invFun := sliceInv hr
  left_inv _ := rfl
  right_inv W := by funext i e; rcases e with ⟨e, rfl⟩; rfl
  measurable_toFun :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  measurable_invFun := Measurable.of_eval fun e ↦
    (measurable_pi_apply (⟨e, rfl⟩ : MaxEdgeSlice r n hr (sliceOf hr e))).comp
      (measurable_pi_apply (sliceOf hr e))

private lemma map_sliceEquiv_hypergraphMeasure {r n : ℕ} (hr : 1 ≤ r) (p : I) :
    (hypergraphMeasure r (Fin n) p).map (sliceEquiv r n hr) =
      Measure.pi (fun i : Fin n ↦ bernoulliHomMeasure (MaxEdgeSlice r n hr i) p) := by
  refine Measure.ext_of_singleton fun W ↦ ?_
  have hpre : sliceEquiv r n hr ⁻¹' {W} = {sliceInv hr W} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ((sliceEquiv r n hr).toEquiv.eq_symm_apply).symm
  rw [Measure.map_apply (sliceEquiv r n hr).measurable (measurableSet_singleton W), hpre,
    hypergraphMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_singleton,
    Measure.pi_singleton]
  simp_rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  rw [← Fintype.prod_fiberwise (sliceOf hr)]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.prod_congr _ _ fun ⟨e, he⟩ ↦ by subst he; rfl

private lemma one_le_of_hasConnectorProp {r a n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    (h : HasConnectorProp r a H) : 1 ≤ a := by
  by_contra ha
  have ha0 : a = 0 := by omega
  subst ha0
  by_cases hr2 : r = 2
  · subst hr2
    obtain ⟨_, _, h1, _⟩ :=
      (hasConnectorProp_two_iff 0 H).mp h ∅ ∅ (Finset.disjoint_empty_left ∅) rfl rfl
    simp at h1
  · obtain ⟨_, _, h1, _⟩ := (hasConnectorProp_of_ne_two_iff hr2 0 H).mp h ∅ ∅ ∅
      (Finset.disjoint_empty_left ∅) (Finset.disjoint_empty_left ∅)
      (Finset.disjoint_empty_left ∅) rfl rfl rfl
    simp at h1

private lemma mem_foldr_union_iff' {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ e ∈ L, x ∈ e := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun hx ↦ hx.elim (fun h ↦ ⟨a, .inl rfl, h⟩) (fun ⟨e, he, h⟩ ↦ ⟨e, .inr he, h⟩),
      fun ⟨e, he, hx⟩ ↦ he.elim (fun h ↦ .inl (h ▸ hx)) (fun h ↦ .inr ⟨e, h, hx⟩)⟩

private lemma getLast?_take_succ {α : Type*} (l : List α) {n : ℕ} (hn : n < l.length) :
    (l.take (n + 1)).getLast? = some l[n] := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hnt : n < t.length := by simpa using hn
      rw [List.take_succ_cons]
      cases ht : t.take (n + 1) with
      | nil =>
        have hc := congrArg List.length ht
        rw [List.length_take_of_le (by omega), List.length_nil] at hc; omega
      | cons b u => have ih' := ih hnt; rw [ht] at ih'; simpa [List.getLast?_cons_cons] using ih'

private lemma isOrderedLoosePath_of_max'_ne {r n : ℕ} {i : Fin n}
    {H H' : TauCeti.UniformHypergraph r (Fin n)}
    (hagree : ∀ e : Finset (Fin n), ∀ hne : e.Nonempty,
      e.max' hne ≠ i → (e ∈ H.edges ↔ e ∈ H'.edges))
    {L : List (Finset (Fin n))} (hL : IsOrderedLoosePath H L)
    (hne : ∀ e ∈ L, ∃ hne : e.Nonempty, e.max' hne ≠ i) :
    IsOrderedLoosePath H' L := by
  obtain ⟨hmem, hchain⟩ := (isOrderedLoosePath_iff H L).mp hL
  refine (isOrderedLoosePath_iff H' L).mpr ⟨fun e he ↦ ?_, hchain⟩
  obtain ⟨h1, h2⟩ := hne e he; exact (hagree e h1 h2).mp (hmem e he)

private lemma exists_connector_edge_min_max {r a n : ℕ}
    {H₁ : TauCeti.UniformHypergraph r (Fin n)} (hconn : HasConnectorProp r a H₁)
    {A₁ A₂ A₃ : Finset (Fin n)} {v₀ i : Fin n}
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃)
    (hc1 : #A₁ = a) (hc2 : #A₂ = a) (hc3 : #A₃ = a)
    (hA₁ : ∀ x ∈ A₁, x ≤ v₀) (hv₀ : v₀ < i) (hA₂ : ∀ z ∈ A₂, i < z)
    (hA₃ : ∀ y ∈ A₃, v₀ < y ∧ y < i) :
    ∃ f ∈ H₁.edges, ∃ hnef : f.Nonempty, f.min' hnef ∈ A₁ ∧ f.max' hnef ∈ A₂ := by
  have hpart : ∃ f ∈ H₁.edges, #(A₁ ∩ f) = 1 ∧ #(A₂ ∩ f) = 1 ∧
      ∀ w ∈ f, w ∈ A₁ ∩ f ∨ w ∈ A₂ ∩ f ∨ w ∈ A₃ ∩ f := by
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨f, hf, h1, h2⟩ := (hasConnectorProp_two_iff a H₁).mp hconn A₁ A₂ h12 hc1 hc2
      have hd : Disjoint (A₁ ∩ f) (A₂ ∩ f) := Finset.disjoint_left.mpr fun x x1 x2 ↦
        Finset.disjoint_left.mp h12 (Finset.mem_inter.mp x1).1 (Finset.mem_inter.mp x2).1
      have heqf : A₁ ∩ f ∪ A₂ ∩ f = f := Finset.eq_of_subset_of_card_le
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        (by rw [Finset.card_union_of_disjoint hd, h1, h2, H₁.edge_card f hf])
      refine ⟨f, hf, h1, h2, fun w hw ↦ ?_⟩
      rw [← heqf, Finset.mem_union] at hw; exact hw.elim .inl (fun h ↦ .inr (.inl h))
    · obtain ⟨f, hf, h1, h2, h3⟩ := (hasConnectorProp_of_ne_two_iff hr2 a H₁).mp hconn
        A₁ A₂ A₃ h12 h13 h23 hc1 hc2 hc3
      have hd12 : Disjoint (A₁ ∩ f) (A₂ ∩ f) := Finset.disjoint_left.mpr fun x x1 x2 ↦
        Finset.disjoint_left.mp h12 (Finset.mem_inter.mp x1).1 (Finset.mem_inter.mp x2).1
      have hd12_3 : Disjoint (A₁ ∩ f ∪ A₂ ∩ f) (A₃ ∩ f) := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun x x1 x3 ↦
            Finset.disjoint_left.mp h13 (Finset.mem_inter.mp x1).1 (Finset.mem_inter.mp x3).1,
         Finset.disjoint_left.mpr fun x x2 x3 ↦
            Finset.disjoint_left.mp h23 (Finset.mem_inter.mp x2).1 (Finset.mem_inter.mp x3).1⟩
      have heqf : A₁ ∩ f ∪ A₂ ∩ f ∪ A₃ ∩ f = f := Finset.eq_of_subset_of_card_le
        (Finset.union_subset (Finset.union_subset Finset.inter_subset_right
          Finset.inter_subset_right) Finset.inter_subset_right)
        (by rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
              h1, h2, h3, H₁.edge_card f hf]; omega)
      refine ⟨f, hf, h1, h2, fun w hw ↦ ?_⟩
      rw [← heqf, Finset.mem_union, Finset.mem_union] at hw; tauto
  rcases hpart with ⟨f, hfH₁, hc1f, hc2f, hcov⟩
  obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp hc1f
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp hc2f
  have hv₁_mem : v₁ ∈ A₁ ∩ f := hv₁ ▸ Finset.mem_singleton_self v₁
  have hv₂_mem : v₂ ∈ A₂ ∩ f := hv₂ ▸ Finset.mem_singleton_self v₂
  have hv₁_le := hA₁ v₁ (Finset.mem_inter.mp hv₁_mem).1
  have hv₂_gt := hA₂ v₂ (Finset.mem_inter.mp hv₂_mem).1
  have hnef : f.Nonempty := ⟨v₁, (Finset.mem_inter.mp hv₁_mem).2⟩
  refine ⟨f, hfH₁, hnef, ?_, ?_⟩
  · have hmin : f.min' hnef = v₁ := (Finset.min'_eq_iff _ _ _).mpr
      ⟨(Finset.mem_inter.mp hv₁_mem).2, fun w hw ↦ by
        rcases hcov w hw with hw1 | hw2 | hw3
        · rw [hv₁, Finset.mem_singleton] at hw1; exact hw1.symm.le
        · rw [hv₂, Finset.mem_singleton] at hw2
          exact hw2 ▸ (hv₁_le.trans hv₀.le).trans hv₂_gt.le
        · exact hv₁_le.trans (hA₃ w (Finset.mem_inter.mp hw3).1).1.le⟩
    rw [hmin]; exact (Finset.mem_inter.mp hv₁_mem).1
  · have hmax : f.max' hnef = v₂ := (Finset.max'_eq_iff _ _ _).mpr
      ⟨(Finset.mem_inter.mp hv₂_mem).2, fun w hw ↦ by
        rcases hcov w hw with hw1 | hw2 | hw3
        · rw [hv₁, Finset.mem_singleton] at hw1
          exact hw1 ▸ (hv₁_le.trans hv₀.le).trans hv₂_gt.le
        · rw [hv₂, Finset.mem_singleton] at hw2; exact hw2.le
        · exact (hA₃ w (Finset.mem_inter.mp hw3).1).2.le.trans hv₂_gt.le⟩
    rw [hmax]; exact (Finset.mem_inter.mp hv₂_mem).1

private lemma connector_surgery_aux {r a n : ℕ} (hr : 2 ≤ r) {i : Fin n}
    {H₁ H H' : TauCeti.UniformHypergraph r (Fin n)}
    (hagree : ∀ e : Finset (Fin n), ∀ hne : e.Nonempty,
      e.max' hne ≠ i → (e ∈ H.edges ↔ e ∈ H'.edges))
    (hconn : HasConnectorProp r a H₁)
    (hf_mem : ∀ f ∈ H₁.edges, ∀ hne : f.Nonempty, f.max' hne ≠ i → f ∈ H.edges ∧ f ∈ H'.edges)
    {es : List (Finset (Fin n))} (hes : IsOrderedLoosePath H es) :
    ∃ es' : List (Finset (Fin n)),
      IsOrderedLoosePath H es' ∧ IsOrderedLoosePath H' es' ∧ es.length ≤ es'.length + 3 * a := by
  have ha1 : 1 ≤ a := one_le_of_hasConnectorProp hconn
  have hes_ne : ∀ k (hk : k < es.length), es[k].Nonempty :=
    fun k hk ↦ hes.nonempty_of_mem (by omega) (List.getElem_mem hk)
  by_cases hex : ∃ idx : ℕ, ∃ hidx : idx < es.length, es[idx].max' (hes_ne idx hidx) = i
  · rcases hex with ⟨idx, hidx, hmax_idx⟩
    have htake : ∀ m, m ≤ idx → IsOrderedLoosePath H' (es.take m) := fun m hm ↦
      isOrderedLoosePath_of_max'_ne hagree (hes.take m) fun e he ↦ by
        rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩; rw [List.length_take] at hk
        have hne_e : (es[k]'(by omega)).Nonempty := hes_ne _ (by omega)
        refine ⟨by simpa [List.getElem_take] using hne_e, ?_⟩
        simp only [List.getElem_take]
        exact (hmax_idx ▸ hes.max'_lt_max'_of_lt hr (by omega : k < idx) hidx
          hne_e (hes_ne idx hidx)).ne
    have hdrop : ∀ m, idx < m → IsOrderedLoosePath H' (es.drop m) := fun m hm ↦
      isOrderedLoosePath_of_max'_ne hagree (hes.drop m) fun e he ↦ by
        rcases List.getElem_of_mem he with ⟨k, hk, rfl⟩; rw [List.length_drop] at hk
        have hne_e : (es[m + k]'(by omega)).Nonempty := hes_ne _ (by omega)
        refine ⟨by simpa [List.getElem_drop] using hne_e, ?_⟩
        simp only [List.getElem_drop]
        exact (hmax_idx ▸ hes.max'_lt_max'_of_lt hr (by omega : idx < m + k) (by omega)
          (hes_ne idx hidx) hne_e).ne'
    by_cases hm1 : idx < 2 * a
    · exact ⟨es.drop (idx + 1), hes.drop (idx + 1), hdrop (idx + 1) (by omega),
        by simp only [List.length_drop]; omega⟩
    · by_cases hm2 : es.length - (idx + 1) < a + 1
      · exact ⟨es.take idx, hes.take idx, htake idx (by omega),
          by simp only [List.length_take]; omega⟩
      · have hidx_ge : 2 * a ≤ idx := Nat.le_of_not_lt hm1
        have htail_ge : idx + a + 2 ≤ es.length := by omega
        let f₁ : Fin a → Fin n := fun t ↦ es[idx - 2 * a + t.1].max' (hes_ne _ (by omega))
        have hf₁_mono : StrictMono f₁ := fun t₁ t₂ hlt ↦
          hes.max'_lt_max'_of_lt hr (by have : t₁.1 < t₂.1 := hlt; omega) (by omega)
            (hes_ne _ (by omega)) (hes_ne _ (by omega))
        let A₁ : Finset (Fin n) := Finset.univ.image f₁
        have hA₁_card : #A₁ = a := by
          rw [Finset.card_image_of_injective _ hf₁_mono.injective, Finset.card_univ,
            Fintype.card_fin]
        let f₂ : Fin a → Fin n := fun t ↦ es[idx + 2 + t.1].min' (hes_ne _ (by omega))
        have hf₂_mono : StrictMono f₂ := fun t₁ t₂ hlt ↦
          hes.min'_lt_min'_of_lt hr (by have : t₁.1 < t₂.1 := hlt; omega) (by omega)
            (hes_ne _ (by omega)) (hes_ne _ (by omega))
        let A₂ : Finset (Fin n) := Finset.univ.image f₂
        have hA₂_card : #A₂ = a := by
          rw [Finset.card_image_of_injective _ hf₂_mono.injective, Finset.card_univ,
            Fintype.card_fin]
        let v₀ : Fin n := es[idx - a].min' (hes_ne (idx - a) (by omega))
        have hv₀_lt_i : v₀ < i :=
          (hes.min'_lt_min'_of_lt hr (by omega : idx - a < idx) hidx
            (hes_ne _ (by omega)) (hes_ne idx hidx)).trans
            (hmax_idx ▸ hes.min'_lt_max'_of_mem hr (List.getElem_mem hidx) (hes_ne idx hidx))
        have hA₁_le_v₀ : ∀ x ∈ A₁, x ≤ v₀ := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          exact hes.max'_le_min'_of_lt hr (by omega : idx - 2 * a + t.1 < idx - a) (by omega)
            (hes_ne _ (by omega)) (hes_ne _ (by omega))
        have hi_lt_A₂ : ∀ z ∈ A₂, i < z := fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
          exact hmax_idx ▸ hes.max'_lt_min'_of_succ_lt hr (by omega : idx + 1 < idx + 2 + t.1)
            (by omega) (hes_ne idx hidx) (hes_ne _ (by omega))
        let M : List (Finset (Fin n)) := (es.drop (idx - a)).take a
        have hM_path : IsOrderedLoosePath H M := (hes.drop (idx - a)).take a
        have hM_len : M.length = a := by simp only [M, List.length_take, List.length_drop]; omega
        let U : Finset (Fin n) := M.foldr (· ∪ ·) ∅
        have hU_card : #U = a * (r - 1) + 1 := by
          rw [hM_path.card_foldr_union hr (List.ne_nil_of_length_pos (by omega)), hM_len]
        have hv₀_mem_U : v₀ ∈ U := mem_foldr_union_iff'.mpr
          ⟨M[0]'(by omega), List.getElem_mem (by omega),
            by simp only [M, List.getElem_take, List.getElem_drop, add_zero]
               exact Finset.min'_mem _ (hes_ne (idx - a) (by omega))⟩
        have hU_bd : ∀ y ∈ U, v₀ ≤ y ∧ y < i := fun y hy ↦ by
          rcases mem_foldr_union_iff'.mp hy with ⟨e, heM, hye⟩
          rcases List.getElem_of_mem heM with ⟨k, hkM, rfl⟩
          have hka : k < a := by omega
          have he_eq : M[k]'hkM = es[idx - a + k]'(by omega) := by
            simp only [M, List.getElem_take, List.getElem_drop]
          have hye' : y ∈ es[idx - a + k]'(by omega) := he_eq ▸ hye
          refine ⟨?_, (Finset.le_max' _ y hye').trans_lt (hmax_idx ▸ hes.max'_lt_max'_of_lt hr
            (by omega : idx - a + k < idx) hidx (hes_ne _ (by omega)) (hes_ne idx hidx))⟩
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact Finset.min'_le _ y hye'
          · exact ((hes.min'_lt_max'_of_mem hr (List.getElem_mem (by omega))
              (hes_ne (idx - a) (by omega))).le.trans (hes.max'_le_min'_of_lt hr
              (by omega : idx - a < idx - a + k) (by omega)
              (hes_ne (idx - a) (by omega)) (hes_ne _ (by omega)))).trans
              (Finset.min'_le _ y hye')
        obtain ⟨A₃, hA₃_sub, hA₃_card⟩ := Finset.exists_subset_card_eq (show a ≤ #(U.erase v₀) by
          rw [Finset.card_erase_of_mem hv₀_mem_U, hU_card, Nat.add_sub_cancel]
          exact Nat.le_mul_of_pos_right a (by omega))
        have hA₃_bd : ∀ y ∈ A₃, v₀ < y ∧ y < i := fun y hy ↦
          ⟨lt_of_le_of_ne (hU_bd y (Finset.mem_erase.mp (hA₃_sub hy)).2).1
            (Finset.mem_erase.mp (hA₃_sub hy)).1.symm,
            (hU_bd y (Finset.mem_erase.mp (hA₃_sub hy)).2).2⟩
        obtain ⟨f, hfH₁, hnef, hfmin, hfmax⟩ := exists_connector_edge_min_max hconn
          (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
            not_lt_of_ge ((hA₁_le_v₀ x hx₁).trans hv₀_lt_i.le) (hi_lt_A₂ x hx₂))
          (Finset.disjoint_left.mpr fun x hx₁ hx₃ ↦
            not_lt_of_ge (hA₁_le_v₀ x hx₁) (hA₃_bd x hx₃).1)
          (Finset.disjoint_left.mpr fun z hz₂ hz₃ ↦
            not_lt_of_gt (hi_lt_A₂ z hz₂) (hA₃_bd z hz₃).2)
          hA₁_card hA₂_card hA₃_card hA₁_le_v₀ hv₀_lt_i hi_lt_A₂ hA₃_bd
        obtain ⟨hfH, hfH'⟩ := hf_mem f hfH₁ hnef (hi_lt_A₂ (f.max' hnef) hfmax).ne'
        rcases Finset.mem_image.mp hfmin with ⟨t₁, _, ht₁⟩
        rcases Finset.mem_image.mp hfmax with ⟨t₂, _, ht₂⟩
        let j₁ : ℕ := idx - 2 * a + t₁.1; let j₂ : ℕ := idx + 2 + t₂.1
        have hj₁_lt : j₁ < idx := by dsimp only [j₁]; omega
        have hj₂_gt : idx < j₂ := by dsimp only [j₂]; omega
        have hj₂_lt : j₂ < es.length := by dsimp only [j₂]; omega
        let Q₁ := es.take (j₁ + 1); let Q₂ := es.drop j₂
        have hlink₁ : ∀ e₁ ∈ Q₁.getLast?, ∀ e₂ ∈ ([f] : List (Finset (Fin n))).head?,
            ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂ :=
          fun e₁ he₁ e₂ he₂ ↦ by
            rw [getLast?_take_succ es (by omega : j₁ < es.length)] at he₁
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he₁ he₂
            rw [← he₁, ← he₂]; exact ⟨hes_ne j₁ (by omega), hnef, ht₁⟩
        have hlink₂ : ∀ e₁ ∈ (Q₁ ++ [f]).getLast?, ∀ e₂ ∈ Q₂.head?,
            ∃ (h₁ : e₁.Nonempty) (h₂ : e₂.Nonempty), e₁.max' h₁ = e₂.min' h₂ :=
          fun e₁ he₁ e₂ he₂ ↦ by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil f []),
              List.getLast?_singleton] at he₁
            have hq2 : Q₂.head? = some es[j₂] := by
              dsimp only [Q₂]; rw [← List.cons_getElem_drop_succ (h := hj₂_lt)]; rfl
            rw [hq2] at he₂; simp only [Option.mem_def, Option.some.injEq] at he₁ he₂
            rw [← he₁, ← he₂]; exact ⟨hnef, hes_ne j₂ hj₂_lt, ht₂.symm⟩
        refine ⟨Q₁ ++ [f] ++ Q₂,
          IsOrderedLoosePath.append_iff.mpr ⟨IsOrderedLoosePath.append_iff.mpr
            ⟨hes.take (j₁ + 1), (isOrderedLoosePath_singleton H f).mpr hfH, hlink₁⟩,
            hes.drop j₂, hlink₂⟩,
          IsOrderedLoosePath.append_iff.mpr ⟨IsOrderedLoosePath.append_iff.mpr
            ⟨htake (j₁ + 1) (by omega), (isOrderedLoosePath_singleton H' f).mpr hfH', hlink₁⟩,
            hdrop j₂ hj₂_gt, hlink₂⟩, ?_⟩
        simp only [List.length_append, List.length_singleton, Q₁, Q₂, List.length_take,
          List.length_drop]
        have hj₁_ge : idx - 2 * a ≤ j₁ := Nat.le_add_right _ _
        have hj₂_le : j₂ ≤ idx + 1 + a := by dsimp only [j₂]; have := t₂.2; omega
        omega
  · push Not at hex
    refine ⟨es, hes, isOrderedLoosePath_of_max'_ne hagree hes fun e he ↦ ?_, by omega⟩
    rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
    exact ⟨hes_ne idx hidx, hex idx hidx⟩

private lemma hasTypicalBoundedDifferences_maxOrderedLoosePathLength {r n : ℕ} (hr : 2 ≤ r)
    (hr1 : 1 ≤ r) (p : I) :
    HasTypicalBoundedDifferences
      (fun W : ∀ i : Fin n, MaxEdgeSlice r n hr1 i → Bool ↦
        (maxOrderedLoosePathLength (fromEdgeConfig ((sliceEquiv r n hr1).symm W)) : ℝ))
      {W | HasConnectorProp r (connectorSize r p n)
        (fromEdgeConfig ((sliceEquiv r n hr1).symm W))}
      (fun _ ↦ 3 * (connectorSize r p n : ℝ)) (fun _ ↦ (n : ℝ)) := by
  classical
  rw [hasTypicalBoundedDifferences_iff]; intro i W W' hWW'
  let φ := sliceEquiv r n hr1; let a := connectorSize r p n
  let H₁ := fromEdgeConfig (φ.symm W); let H₂ := fromEdgeConfig (φ.symm W')
  split_ifs with hW
  · have hW' : HasConnectorProp r a H₁ := hW
    have hagree : ∀ e : Finset (Fin n), ∀ hne : e.Nonempty,
        e.max' hne ≠ i → (e ∈ H₁.edges ↔ e ∈ H₂.edges) := fun e hne hmax ↦ by
      by_cases he : #e = r
      · simp only [H₁, H₂, mem_edges_fromEdgeConfig_of_card he]
        change sliceInv hr1 W ⟨e, he⟩ = true ↔ sliceInv hr1 W' ⟨e, he⟩ = true
        have hsl : sliceOf hr1 ⟨e, he⟩ ≠ i := by simpa [sliceOf] using hmax
        rw [sliceInv, sliceInv, hWW' (sliceOf hr1 ⟨e, he⟩) hsl]
      · simp only [H₁, H₂, mem_edges_fromEdgeConfig_iff]
        exact ⟨fun ⟨h, _⟩ ↦ absurd h he, fun ⟨h, _⟩ ↦ absurd h he⟩
    have h₁₂ : maxOrderedLoosePathLength H₁ ≤ maxOrderedLoosePathLength H₂ + 3 * a := by
      obtain ⟨es, hes, _⟩ := (le_maxOrderedLoosePathLength_iff (H := H₁) hr).mp le_rfl
      obtain ⟨es', _, hes'₂, hlen'⟩ :=
        connector_surgery_aux hr hagree hW' (fun f hf hne hm ↦ ⟨hf, (hagree f hne hm).mp hf⟩) hes
      have hle := (le_maxOrderedLoosePathLength_iff hr).mpr ⟨es', hes'₂, rfl⟩; omega
    have h₂₁ : maxOrderedLoosePathLength H₂ ≤ maxOrderedLoosePathLength H₁ + 3 * a := by
      obtain ⟨es, hes, _⟩ := (le_maxOrderedLoosePathLength_iff (H := H₂) hr).mp le_rfl
      obtain ⟨es', _, hes'₁, hlen'⟩ :=
        connector_surgery_aux hr (fun e hne hm ↦ (hagree e hne hm).symm) hW'
          (fun f hf hne hm ↦ ⟨(hagree f hne hm).mp hf, hf⟩) hes
      have hle := (le_maxOrderedLoosePathLength_iff hr).mpr ⟨es', hes'₁, rfl⟩; omega
    exact abs_sub_le_iff.mpr ⟨by exact_mod_cast (by omega : (maxOrderedLoosePathLength H₁ : ℤ) -
        (maxOrderedLoosePathLength H₂ : ℤ) ≤ 3 * (a : ℤ)),
      by exact_mod_cast (by omega : (maxOrderedLoosePathLength H₂ : ℤ) -
        (maxOrderedLoosePathLength H₁ : ℤ) ≤ 3 * (a : ℤ))⟩
  · have hbd : ∀ V : ∀ i : Fin n, MaxEdgeSlice r n hr1 i → Bool,
        (maxOrderedLoosePathLength (fromEdgeConfig (φ.symm V)) : ℝ) ≤ (n : ℝ) := fun V ↦ by
      exact_mod_cast (maxOrderedLoosePathLength_le_div (fromEdgeConfig (φ.symm V)) hr).trans (by
        rw [Fintype.card_fin]; exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    have hWbd := hbd W; have hW'bd := hbd W'
    change (maxOrderedLoosePathLength H₁ : ℝ) ≤ (n : ℝ) at hWbd
    change (maxOrderedLoosePathLength H₂ : ℝ) ≤ (n : ℝ) at hW'bd
    exact abs_sub_le_iff.mpr
      ⟨by linarith [(Nat.cast_nonneg (maxOrderedLoosePathLength H₂) : (0 : ℝ) ≤ _)],
       by linarith [(Nat.cast_nonneg (maxOrderedLoosePathLength H₁) : (0 : ℝ) ≤ _)]⟩

end SliceAndWarnke

/-! ### Part 3: Asymptotic concentration lower bounds (Section 3) -/

section Sec3Theorems

private lemma tendsto_sqrt_log_div_rpow {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4))
      atTop (nhds 0) := by
  have hr_pos : (0 : ℝ) < ((r : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ) ^ (((r : ℝ) - 1) / 2)))
      atTop (nhds 0) := by
    have h0 := ((isLittleO_log_rpow_atTop hr_pos).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h0
  refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.sqrt_div (Real.log_nonneg (by exact_mod_cast hn)),
    Real.sqrt_eq_rpow ((n : ℝ) ^ (((r : ℝ) - 1) / 2)), ← Real.rpow_mul hn_pos.le]
  congr 2; ring

private lemma tendsto_rpow_quarter_mul_log_div {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) *
        (Real.log (n : ℝ)) ^ (1 / (2 * ((r : ℝ) - 1))) / (n : ℝ))
      atTop (nhds 0) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hexp_pos : (0 : ℝ) < 1 / (2 * ((r : ℝ) - 1)) := by positivity
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (3 * ((r : ℝ) - 1) / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < 3 * ((r : ℝ) - 1) / 2)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun n : ℕ ↦
      (Real.log (n : ℝ) / (n : ℝ) ^ (3 * ((r : ℝ) - 1) / 2)) ^ (1 / (2 * ((r : ℝ) - 1))))
      atTop (nhds 0) := by
    have hc := ((Real.continuous_rpow_const hexp_pos.le).continuousAt (x := (0 : ℝ))).tendsto.comp
      (h0.comp tendsto_natCast_atTop_atTop)
    simpa only [Real.zero_rpow hexp_pos.ne', Function.comp_def] using hc
  refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.div_rpow hlog_nn (by positivity), ← Real.rpow_mul hn_pos.le,
    show (3 * ((r : ℝ) - 1) / 2) * (1 / (2 * ((r : ℝ) - 1))) = 3 / 4 by
      field_simp [hr1_pos.ne']; ring]
  rw [div_eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne' hn_pos.ne']
  have hn1 : (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  conv_lhs => rhs; rw [hn1]
  ring

private lemma connectorSize_ge_uniform {r n : ℕ} (hr : 2 ≤ r) {q : I} (hq : 0 < (q : ℝ))
    (hlog : (max 20 (r - 2) : ℝ) ≤ (4 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1))) :
    max 20 (r - 2) ≤ connectorSize r q n := by
  have hlb : (4 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (connectorSize r q n : ℝ) := by
    rcases eq_or_lt_of_le hr with rfl | hr3
    · rw [show (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 by norm_num, Real.rpow_one, connectorSize_two]
      exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hq).mpr (by linarith [q.2.2]))
        (by positivity)).trans (Nat.le_ceil _)
    · have hr2 : (1 : ℝ) ≤ ((r : ℝ) - 2) ^ (r - 2) := one_le_pow₀ (by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        linarith)
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        linarith
      have h4 : 4 ≤ 4 * ((r : ℝ) - 2) ^ (r - 2) / (q : ℝ) := by
        rw [le_div_iff₀ hq]; nlinarith [q.2.2]
      rw [connectorSize_of_ne_two (by omega)]
      exact (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)).trans (Nat.le_ceil _)
  exact_mod_cast hlog.trans hlb

private lemma connectorSize_upper_bounds {r n : ℕ} (hr : 2 ≤ r) (hn : 3 ≤ n) {q : I}
    (hq : 0 < (q : ℝ)) (hlog1 : 1 < Real.log (n : ℝ))
    (hf₀_lt : Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) < (q : ℝ)) :
    let K : ℝ := (max 4 (4 * ((r : ℝ) - 2) ^ (r - 2))) ^ (1 / ((r : ℝ) - 1))
    (connectorSize r q n : ℝ) ≤
        2 * K * (Real.log (n : ℝ) / (q : ℝ)) ^ (1 / ((r : ℝ) - 1)) ∧
      (connectorSize r q n : ℝ) ≤
        2 * K * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / (2 * ((r : ℝ) - 1))) := by
  intro K
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith [le_max_left 4 (4 * ((r : ℝ) - 2) ^ (r - 2))])
    (by positivity)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : 1 ≤ K * (Real.log (n : ℝ) / (q : ℝ)) ^ (1 / ((r : ℝ) - 1)) :=
    one_le_mul_of_one_le_of_one_le hK1
      (Real.one_le_rpow ((le_div_iff₀ hq).mpr (by linarith [q.2.2])) (by positivity))
  have ha_ub : (connectorSize r q n : ℝ) ≤
      2 * K * (Real.log (n : ℝ) / (q : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by
    linarith [connectorSize_le_real hr (by omega : 1 ≤ n) hq]
  have hlogp : Real.log (n : ℝ) / (q : ℝ) ≤
      (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
    let f₀ := Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4)
    have hf₀_pos : 0 < f₀ := by positivity
    calc Real.log (n : ℝ) / (q : ℝ)
        ≤ Real.log (n : ℝ) / f₀ := div_le_div_of_nonneg_left hlog_pos.le hf₀_pos hf₀_lt.le
      _ = ((Real.log (n : ℝ)) ^ (1 : ℝ) / (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) *
            (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
          dsimp only [f₀]; rw [Real.sqrt_eq_rpow, Real.rpow_one, div_div_eq_mul_div]; ring
      _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
          rw [← Real.rpow_sub hlog_pos]; norm_num
  have hrp := Real.rpow_le_rpow (div_nonneg hlog_pos.le hq.le) hlogp
    (by positivity : 0 ≤ 1 / ((r : ℝ) - 1))
  have hex1 : (1 / 2 : ℝ) * (1 / ((r : ℝ) - 1)) = 1 / (2 * ((r : ℝ) - 1)) := by
    field_simp [hr1_pos.ne']
  have hex2 : (((r : ℝ) - 1) / 4) * (1 / ((r : ℝ) - 1)) = 1 / 4 := by
    field_simp [hr1_pos.ne']
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlog_pos.le,
    ← Real.rpow_mul hn_pos.le, hex1, hex2] at hrp
  refine ⟨ha_ub, ?_⟩
  calc (connectorSize r q n : ℝ)
      ≤ 2 * K * (Real.log (n : ℝ) / (q : ℝ)) ^ (1 / ((r : ℝ) - 1)) := ha_ub
    _ ≤ 2 * K * ((Real.log (n : ℝ)) ^ (1 / (2 * ((r : ℝ) - 1))) *
          (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = 2 * K * (n : ℝ) ^ (1 / 4 : ℝ) *
          (Real.log (n : ℝ)) ^ (1 / (2 * ((r : ℝ) - 1))) := by ring

private lemma warnke_exp_term_lt {r n : ℕ} (hr : 2 ≤ r) {q : I} (hq : 0 < (q : ℝ))
    {c₂ K ε δ η : ℝ} (hc₂ : 0 < c₂) (hK1 : 1 ≤ K) (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hn_pos : (0 : ℝ) < n) (hlog_pos : 0 < Real.log (n : ℝ))
    (hEx_pos : 0 < expectedGreedyStep r q)
    (hEx_ub : expectedGreedyStep r q ≤ c₂ / (q : ℝ) ^ (1 / ((r : ℝ) - 1)))
    (ha_pos : 0 < (connectorSize r q n : ℝ))
    (ha_ub : (connectorSize r q n : ℝ) ≤
      2 * K * (Real.log (n : ℝ) / (q : ℝ)) ^ (1 / ((r : ℝ) - 1)))
    (h3a : 3 * (connectorSize r q n : ℝ) ≤ (n : ℝ)) (ha1 : 1 ≤ connectorSize r q n)
    (hp_gt : Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) / δ < (q : ℝ))
    (hδ_exp : 2 * Real.exp (-((ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) /
      δ ^ (4 / ((r : ℝ) - 1)))) < η / 2) :
    let a := connectorSize r q n
    let t := (ε / 2) * (n : ℝ) / expectedGreedyStep r q
    2 * Real.exp (-t ^ 2 / (2 * ∑ _i : Fin n,
      (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2)) < η / 2 := by
  intro a t
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hcoord : ∀ _ : Fin n,
      0 ≤ 3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ)) ∧
      3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ)) ≤ 4 * (a : ℝ) := fun _ ↦ by
    have h1 : 0 ≤ (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr h3a)
    have hn4 : (n : ℝ) ^ (-4 : ℤ) * (n : ℝ) ≤ 1 := by
      rw [zpow_neg, inv_mul_eq_div, div_le_one (by positivity)]
      exact_mod_cast Nat.le_self_pow (by norm_num) n
    have h2 : (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hn4
    have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    exact ⟨by linarith, by linarith⟩
  have hdenom_pos : 0 < 2 * ∑ _i : Fin n,
      (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2 := by
    have h0 : 0 < 3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ)) := by
      linarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-4 : ℤ)) (sub_nonneg.mpr h3a)]
    have : ∑ _i : Fin n, (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2 =
        (n : ℝ) * (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this]; positivity
  have hdenom_le : 2 * ∑ _i : Fin n,
      (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2 ≤
      128 * K ^ 2 * (n : ℝ) * (Real.log (n : ℝ) / (q : ℝ)) ^ (2 / ((r : ℝ) - 1)) := by
    have hsum_le : ∑ _i : Fin n,
        (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2 ≤
        (n : ℝ) * (4 * (a : ℝ)) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hcoord i).1 (hcoord i).2 2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have ha2 : (a : ℝ) ^ 2 ≤
        4 * K ^ 2 * (Real.log (n : ℝ) / (q : ℝ)) ^ (2 / ((r : ℝ) - 1)) := by
      have hsq := pow_le_pow_left₀ ha_pos.le ha_ub 2
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul (div_nonneg hlog_pos.le hq.le),
        show (1 / ((r : ℝ) - 1)) * ((2 : ℕ) : ℝ) = 2 / ((r : ℝ) - 1) by push_cast; ring] at hsq
      linarith
    nlinarith
  have ht2_ge : (ε ^ 2 / (4 * c₂ ^ 2)) * (n : ℝ) ^ 2 * (q : ℝ) ^ (2 / ((r : ℝ) - 1)) ≤ t ^ 2 := by
    have ht_lb : (ε / (2 * c₂)) * (n : ℝ) * (q : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ t := by
      dsimp only [t]; rw [div_eq_mul_inv]
      calc (ε / (2 * c₂)) * (n : ℝ) * (q : ℝ) ^ (1 / ((r : ℝ) - 1))
          = (ε / 2) * (n : ℝ) * (c₂ / (q : ℝ) ^ (1 / ((r : ℝ) - 1)))⁻¹ := by
            rw [inv_div]; ring
        _ ≤ (ε / 2) * (n : ℝ) * (expectedGreedyStep r q)⁻¹ := by gcongr
    have hsq := pow_le_pow_left₀ (by positivity) ht_lb 2
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq.le,
      show (1 / ((r : ℝ) - 1)) * ((2 : ℕ) : ℝ) = 2 / ((r : ℝ) - 1) by push_cast; ring] at hsq
    calc (ε ^ 2 / (4 * c₂ ^ 2)) * (n : ℝ) ^ 2 * (q : ℝ) ^ (2 / ((r : ℝ) - 1))
        = (ε / (2 * c₂)) ^ 2 * (n : ℝ) ^ 2 * (q : ℝ) ^ (2 / ((r : ℝ) - 1)) := by ring
      _ ≤ t ^ 2 := hsq
  have hp4 : (Real.log (n : ℝ)) ^ (2 / ((r : ℝ) - 1)) /
      (δ ^ (4 / ((r : ℝ) - 1)) * (n : ℝ)) ≤ (q : ℝ) ^ (4 / ((r : ℝ) - 1)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hp_gt.le (by positivity : 0 ≤ 4 / ((r : ℝ) - 1))
    rw [Real.div_rpow (by positivity) hδ_pos.le,
      Real.div_rpow (Real.sqrt_nonneg _) (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hlog_pos.le, ← Real.rpow_mul hn_pos.le,
      show (1 / 2 : ℝ) * (4 / ((r : ℝ) - 1)) = 2 / ((r : ℝ) - 1) by ring,
      show (((r : ℝ) - 1) / 4) * (4 / ((r : ℝ) - 1)) = 1 by field_simp [hr1_pos.ne'],
      Real.rpow_one, div_div] at h1
    simpa only [mul_comm (n : ℝ)] using h1
  have hp22 : (q : ℝ) ^ (2 / ((r : ℝ) - 1)) * (q : ℝ) ^ (2 / ((r : ℝ) - 1)) =
      (q : ℝ) ^ (4 / ((r : ℝ) - 1)) := by rw [← Real.rpow_add hq]; congr 1; ring
  have hK_ne : K ≠ 0 := (zero_lt_one.trans_le hK1).ne'
  have hr_alg : ((ε ^ 2 / (4 * c₂ ^ 2)) * (n : ℝ) ^ 2 * (q : ℝ) ^ (2 / ((r : ℝ) - 1))) /
        (128 * K ^ 2 * (n : ℝ) * (Real.log (n : ℝ) / (q : ℝ)) ^ (2 / ((r : ℝ) - 1))) =
      (ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) * (n : ℝ) * (q : ℝ) ^ (4 / ((r : ℝ) - 1)) /
        (Real.log (n : ℝ)) ^ (2 / ((r : ℝ) - 1)) := by
    rw [Real.div_rpow hlog_pos.le hq.le, ← hp22]
    field_simp [hn_pos.ne', hc₂.ne', hK_ne,
      (Real.rpow_pos_of_pos hlog_pos (2 / ((r : ℝ) - 1))).ne',
      (Real.rpow_pos_of_pos hq (2 / ((r : ℝ) - 1))).ne']
    ring
  have hquot : (ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) / δ ^ (4 / ((r : ℝ) - 1)) ≤
      t ^ 2 / (2 * ∑ _i : Fin n,
        (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2) := by
    calc (ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) / δ ^ (4 / ((r : ℝ) - 1))
        = (ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) * (n : ℝ) *
            ((Real.log (n : ℝ)) ^ (2 / ((r : ℝ) - 1)) /
              (δ ^ (4 / ((r : ℝ) - 1)) * (n : ℝ))) /
            (Real.log (n : ℝ)) ^ (2 / ((r : ℝ) - 1)) := by
          field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hδ_pos _).ne',
            (Real.rpow_pos_of_pos hlog_pos _).ne']
      _ ≤ (ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) * (n : ℝ) * (q : ℝ) ^ (4 / ((r : ℝ) - 1)) /
            (Real.log (n : ℝ)) ^ (2 / ((r : ℝ) - 1)) := by gcongr
      _ = ((ε ^ 2 / (4 * c₂ ^ 2)) * (n : ℝ) ^ 2 * (q : ℝ) ^ (2 / ((r : ℝ) - 1))) /
            (128 * K ^ 2 * (n : ℝ) *
              (Real.log (n : ℝ) / (q : ℝ)) ^ (2 / ((r : ℝ) - 1))) := hr_alg.symm
      _ ≤ t ^ 2 / (2 * ∑ _i : Fin n,
            (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2) :=
          div_le_div₀ (by positivity) ht2_ge hdenom_pos hdenom_le
  have hexp_le : 2 * Real.exp (-t ^ 2 / (2 * ∑ _i : Fin n,
        (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2)) ≤
      2 * Real.exp (-((ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)) / δ ^ (4 / ((r : ℝ) - 1)))) := by
    rw [neg_div]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hquot)) (by norm_num)
  exact hexp_le.trans_lt hδ_exp

/-- **Section 3 GREEDY concentration bound in terms of `expectedGreedyStep`** (`L537–595`):
for `2 ≤ r`, `√(log n) / n^((r-1)/4) ≪ p n`, and `ε > 0`, a.a.s.
`ℓ_max ≥ (1 - ε) * n / expectedGreedyStep r (p n)`. -/
theorem sec3_lower_bound_expectedGreedyStep {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4))
      =o[Filter.atTop] (fun n ↦ (p n : ℝ))) {ε : ℝ} (hε : 0 < ε) :
    HoldsAAS (r := r) p
      (fun n H ↦ (1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) ≤
        (maxOrderedLoosePathLength H : ℝ)) := by
  by_cases hε1 : 1 ≤ ε
  · refine holdsAAS_of_compl_tendsto_zero ?_
    have h0 : (fun n : ℕ ↦ (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ (1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) ≤
          (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)}) = fun _ ↦ 0 := by
      ext n
      have hempty : {ω : EdgeConfig r (Fin n) |
          ¬ (1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) ≤
            (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω <|
          (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
            (expectedGreedyStep_nonneg r (p n))).trans (Nat.cast_nonneg _)
      rw [hempty, measureReal_empty]
    rw [h0]; exact tendsto_const_nhds
  have hε_lt : ε < 1 := lt_of_not_ge hε1
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, hEx_bd⟩ := exists_const_le_expectedGreedyStep_le hr
  let K : ℝ := (max 4 (4 * ((r : ℝ) - 2) ^ (r - 2))) ^ (1 / ((r : ℝ) - 1))
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith [le_max_left 4 (4 * ((r : ℝ) - 2) ^ (r - 2))])
    (by positivity)
  let C₀ : ℝ := ε ^ 2 / (512 * c₂ ^ 2 * K ^ 2)
  have hC₀ : 0 < C₀ := by positivity
  refine holdsAAS_of_compl_tendsto_zero (tendsto_order.2
    ⟨fun _ h ↦ Eventually.of_forall fun _ ↦ lt_of_lt_of_le h measureReal_nonneg, fun η hη ↦ ?_⟩)
  let M : ℝ := max 1 (Real.log (4 / η) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min 1 ((C₀ / M) ^ (((r : ℝ) - 1) / 4))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hC₀ hM_pos) _)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_exp : 2 * Real.exp (-(C₀ / δ ^ (4 / ((r : ℝ) - 1)))) < η / 2 := by
    have hpow : δ ^ (4 / ((r : ℝ) - 1)) ≤ C₀ / M := by
      calc δ ^ (4 / ((r : ℝ) - 1))
          ≤ ((C₀ / M) ^ (((r : ℝ) - 1) / 4)) ^ (4 / ((r : ℝ) - 1)) :=
            Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by positivity)
        _ = (C₀ / M) ^ ((((r : ℝ) - 1) / 4) * (4 / ((r : ℝ) - 1))) :=
            (Real.rpow_mul (div_pos hC₀ hM_pos).le _ _).symm
        _ = C₀ / M := by
            rw [show (((r : ℝ) - 1) / 4) * (4 / ((r : ℝ) - 1)) = 1 by
              field_simp [hr1_pos.ne'], Real.rpow_one]
    have hM_le : M ≤ C₀ / δ ^ (4 / ((r : ℝ) - 1)) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos _), mul_comm]; exact (le_div_iff₀ hM_pos).mp hpow
    have hlog_lt : Real.log (4 / η) < C₀ / δ ^ (4 / ((r : ℝ) - 1)) :=
      (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _)).trans_le hM_le
    have hexp_lt : Real.exp (-(C₀ / δ ^ (4 / ((r : ℝ) - 1)))) < η / 4 := by
      calc Real.exp (-(C₀ / δ ^ (4 / ((r : ℝ) - 1))))
          < Real.exp (-Real.log (4 / η)) := Real.exp_lt_exp.mpr (neg_lt_neg hlog_lt)
        _ = η / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  have h15 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-15 : ℤ)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 15)⁻¹) atTop (nhds 0) :=
      ((tendsto_pow_atTop (by norm_num : 15 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa only [mul_zero] using
      (hpow.congr fun n : ℕ ↦ (zpow_neg (n : ℝ) 15).symm).const_mul 2
  have hconn_growth : ∀ᶠ n : ℕ in atTop,
      (max 20 (r - 2) : ℝ) ≤ (4 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 1 / ((r : ℝ) - 1))).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_ge_atTop _
  have hp_small : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) / (p n : ℝ) < δ :=
    (isMuchLess_iff _ _).mp (isMuchLess_of_isLittleO hp) |>.eventually (gt_mem_nhds hδ_pos)
  have hp_ev_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) := by
    filter_upwards [hp.bound one_pos, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hf0_pos : 0 < Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
      positivity
    rw [one_mul, Real.norm_of_nonneg hf0_pos.le, Real.norm_of_nonneg (p n).2.1] at hn
    exact hf0_pos.trans_le hn
  have hEx_small : ∀ᶠ n : ℕ in atTop, 1 + c₂ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have hq : Tendsto (fun n : ℕ ↦ (1 + c₂ * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
      have hsum : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + c₂ * (n : ℝ) ^ (-(3 / 4 : ℝ)))
          atTop (nhds 0) := by
        simpa using tendsto_natCast_atTop_atTop.inv_tendsto_atTop.add
          (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
            tendsto_natCast_atTop_atTop).const_mul c₂)
      refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [add_div, one_div, mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']; norm_num
    filter_upwards [eventually_ge_atTop 1,
      hq.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    exact ((div_lt_iff₀ hn_pos).mp hlt).le
  have ha_small : ∀ᶠ n : ℕ in atTop,
      3 * (2 * K * (n : ℝ) ^ (1 / 4 : ℝ) *
        (Real.log (n : ℝ)) ^ (1 / (2 * ((r : ℝ) - 1)))) ≤ (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ ↦ 6 * K * ((n : ℝ) ^ (1 / 4 : ℝ) *
        (Real.log (n : ℝ)) ^ (1 / (2 * ((r : ℝ) - 1))) / (n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_quarter_mul_log_div hr).const_mul (6 * K)
    filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds zero_lt_one)]
      with n hn hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [mul_div_assoc'] at hlt; have h1 := ((div_lt_iff₀ hn_pos).mp hlt).le; linarith
  filter_upwards [eventually_ge_atTop 3, h15.eventually (gt_mem_nhds (half_pos hη)),
    hp_small, hp_ev_pos, hconn_growth, hEx_small, ha_small]
    with n hn3 h15n hp_s hp_pos hconn_n hEx_n ha_n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have h27 : (2.7182818286 : ℝ) ≤ 3 := by norm_num
    exact Real.exp_one_lt_d9.trans_le (h27.trans (by exact_mod_cast hn3))
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  let f₀ : ℝ := Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4)
  have hf₀_pos : 0 < f₀ := by positivity
  have hp_gt : f₀ / δ < (p n : ℝ) := (div_lt_iff₀ hδ_pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hp_pos).mp hp_s)
  have hf₀_lt_p : f₀ < (p n : ℝ) := (le_div_self hf₀_pos.le hδ_pos hδ_le1).trans_lt hp_gt
  have ha_conn : max 20 (r - 2) ≤ connectorSize r (p n) n :=
    connectorSize_ge_uniform hr hp_pos hconn_n
  let a := connectorSize r (p n) n
  have ha20 : 20 ≤ a := (le_max_left 20 (r - 2)).trans ha_conn
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hEx_pos : 0 < expectedGreedyStep r (p n) :=
    lt_of_lt_of_le (div_pos hc₁ (Real.rpow_pos_of_pos hp_pos _)) (hEx_bd (p n) hp_pos).1
  have hEx_ub : expectedGreedyStep r (p n) ≤ c₂ * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hf₀_rpow : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := by
      have h1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) = (1 / (n : ℝ) ^ (((r : ℝ) - 1) / 4)) ^
          (1 / ((r : ℝ) - 1)) := by
        rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          ← Real.rpow_mul hn_pos.le, Real.rpow_neg hn_pos.le,
          show (((r : ℝ) - 1) / 4) * (1 / ((r : ℝ) - 1)) = 1 / 4 by
            field_simp [hr1_pos.ne'],
          ← one_div]
      have h2 : 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 4) ≤ f₀ :=
        div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hlog1.le) (by positivity)
      exact h1 ▸ Real.rpow_le_rpow (by positivity) (h2.trans hf₀_lt_p.le) (by positivity)
    calc expectedGreedyStep r (p n)
        ≤ c₂ / (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) := (hEx_bd (p n) hp_pos).2
      _ ≤ c₂ / (n : ℝ) ^ (-(1 / 4 : ℝ)) := by gcongr
      _ = c₂ * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_neg hn_pos.le, div_inv_eq_mul]
  obtain ⟨ha_ub, ha_ub_n⟩ := connectorSize_upper_bounds hr hn3 hp_pos hlog1 hf₀_lt_p
  have h3a_le_n : 3 * (a : ℝ) ≤ (n : ℝ) := by nlinarith
  have hr1 : 1 ≤ r := by omega
  let φ := sliceEquiv r n hr1
  let μ : ∀ i : Fin n, Measure (MaxEdgeSlice r n hr1 i → Bool) :=
    fun i ↦ bernoulliHomMeasure (MaxEdgeSlice r n hr1 i) (p n)
  let f : (∀ i : Fin n, MaxEdgeSlice r n hr1 i → Bool) → ℝ :=
    fun W ↦ (maxOrderedLoosePathLength (fromEdgeConfig (φ.symm W)) : ℝ)
  let Γ : Set (∀ i : Fin n, MaxEdgeSlice r n hr1 i → Bool) :=
    {W | HasConnectorProp r a (fromEdgeConfig (φ.symm W))}
  let t : ℝ := (ε / 2) * (n : ℝ) / expectedGreedyStep r (p n)
  have ht_pos : 0 ≤ t := by positivity
  have hmp_φ : MeasurePreserving φ (hypergraphMeasure r (Fin n) (p n)) (Measure.pi μ) :=
    ⟨φ.measurable, map_sliceEquiv_hypergraphMeasure hr1 (p n)⟩
  have hf_meas : Measurable f :=
    measurable_from_top.comp (measurable_maxOrderedLoosePathLength.comp φ.symm.measurable)
  have hE_eq : ∫ W, f W ∂Measure.pi μ =
      ∫ ω, (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)
        ∂hypergraphMeasure r (Fin n) (p n) := by
    rw [← hmp_φ.map_eq, integral_map φ.measurable.aemeasurable hf_meas.aestronglyMeasurable]
    rfl
  have hE_lb : (n - 1 : ℝ) / expectedGreedyStep r (p n) - 1 ≤ ∫ W, f W ∂Measure.pi μ :=
    hE_eq ▸ sub_one_div_expectedGreedyStep_le_integral_maxOrderedLoosePathLength hr hp_pos
      (by omega)
  have hsub_fail :
      {ω : EdgeConfig r (Fin n) |
        ¬ (1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) ≤
          (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)} ⊆
      φ ⁻¹' {W | t ≤ |f W - ∫ W', f W' ∂Measure.pi μ|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_preimage] at hω ⊢
    have hY : f (φ ω) = (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ) := rfl
    have hmul : 1 + expectedGreedyStep r (p n) ≤ (ε / 2) * (n : ℝ) := by linarith
    have hgap : (1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) + t ≤
        (n - 1 : ℝ) / expectedGreedyStep r (p n) - 1 := by
      rw [← sub_nonneg]
      have heq : ((n - 1 : ℝ) / expectedGreedyStep r (p n) - 1) -
          ((1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) + t) =
          ((ε / 2) * (n : ℝ) - (1 + expectedGreedyStep r (p n))) /
            expectedGreedyStep r (p n) := by
        dsimp only [t]; field_simp [hEx_pos.ne']; ring
      rw [heq]; exact div_nonneg (sub_nonneg.mpr hmul) hEx_pos.le
    have hle : f (φ ω) < ∫ W', f W' ∂Measure.pi μ - t := by linarith [hω, hY, hE_lb, hgap]
    calc t ≤ ∫ W', f W' ∂Measure.pi μ - f (φ ω) := le_sub_iff_add_le.mpr (by linarith)
      _ = -(f (φ ω) - ∫ W', f W' ∂Measure.pi μ) := by ring
      _ ≤ |f (φ ω) - ∫ W', f W' ∂Measure.pi μ| := neg_le_abs _
  have hwarnke :=
    (hasTypicalBoundedDifferences_maxOrderedLoosePathLength hr hr1
      (p n)).measureReal_abs_sub_integral_ge_le μ hf_meas (Set.toFinite _).measurableSet
      (fun _ ↦ h3a_le_n)
      (fun _ : Fin n ↦ by positivity : ∀ _ : Fin n, 0 < (n : ℝ) ^ (-4 : ℤ)) ht_pos
  have hΓ_eq : (Measure.pi μ).real Γᶜ =
      (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ HasConnectorProp r a (fromEdgeConfig ω)} := by
    have hpre : φ ⁻¹' Γᶜ = {ω | ¬ HasConnectorProp r a (fromEdgeConfig ω)} := by
      ext ω; simp [Γ, φ]
    rw [← hpre, hmp_φ.measureReal_preimage (Set.toFinite Γᶜ).measurableSet.nullMeasurableSet]
  have hbad_meas : MeasurableSet {W | t ≤ |f W - ∫ W', f W' ∂Measure.pi μ|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hf_meas.sub measurable_const))
  have hprob_le : (hypergraphMeasure r (Fin n) (p n)).real
      {ω | ¬ (1 - ε) * (n : ℝ) / expectedGreedyStep r (p n) ≤
        (maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ)} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ _i : Fin n,
        (3 * (a : ℝ) + (n : ℝ) ^ (-4 : ℤ) * ((n : ℝ) - 3 * (a : ℝ))) ^ 2)) +
      2 * (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ HasConnectorProp r a (fromEdgeConfig ω)} *
        ∑ _i : Fin n, ((n : ℝ) ^ (-4 : ℤ))⁻¹ := by
    calc (hypergraphMeasure r (Fin n) (p n)).real _
        ≤ (hypergraphMeasure r (Fin n) (p n)).real
            (φ ⁻¹' {W | t ≤ |f W - ∫ W', f W' ∂Measure.pi μ|}) :=
          measureReal_mono hsub_fail
      _ = (Measure.pi μ).real {W | t ≤ |f W - ∫ W', f W' ∂Measure.pi μ|} :=
          hmp_φ.measureReal_preimage hbad_meas.nullMeasurableSet
      _ ≤ _ := by rw [← hΓ_eq]; exact hwarnke
  have hterm2 : 2 * (hypergraphMeasure r (Fin n) (p n)).real
      {ω | ¬ HasConnectorProp r a (fromEdgeConfig ω)} *
      ∑ _i : Fin n, ((n : ℝ) ^ (-4 : ℤ))⁻¹ < η / 2 := by
    have hc := hypergraphMeasure_real_not_hasConnectorProp_le hr (by omega : 1 ≤ n)
      hp_pos ha_conn
    have hsum_inv : ∑ _i : Fin n, ((n : ℝ) ^ (-4 : ℤ))⁻¹ = (n : ℝ) ^ (5 : ℕ) := by
      simp [zpow_neg]; ring
    have hpow_eq : (n : ℝ) ^ (-20 : ℤ) * (n : ℝ) ^ (5 : ℕ) = (n : ℝ) ^ (-15 : ℤ) := by
      rw [← zpow_natCast (n : ℝ) 5, ← zpow_add₀ hn_pos.ne']; norm_num
    calc 2 * (hypergraphMeasure r (Fin n) (p n)).real
          {ω | ¬ HasConnectorProp r a (fromEdgeConfig ω)} *
          ∑ _i : Fin n, ((n : ℝ) ^ (-4 : ℤ))⁻¹
        ≤ 2 * (n : ℝ) ^ (-20 : ℤ) * (n : ℝ) ^ (5 : ℕ) := by rw [hsum_inv]; gcongr
      _ = 2 * (n : ℝ) ^ (-15 : ℤ) := by rw [mul_assoc, hpow_eq]
      _ < η / 2 := h15n
  have hterm1 := warnke_exp_term_lt hr hp_pos hc₂ hK1 hε hδ_pos hn_pos hlog_pos hEx_pos
    (hEx_bd (p n) hp_pos).2 ha_pos ha_ub h3a_le_n (by omega) hp_gt hδ_exp
  linarith

/-- **Section 3 lower bound for constant / bounded-away-from-0 `p`** (`L534–595`, for Theorem 1.1
and Corollary 1.2): when `p n ≥ c > 0` eventually, a.a.s.
`ℓ_max ≥ (1 - ε) * n / (r - p - r*(1-p)^r + (p*r+1)*(1-p)^r / p^2)`. -/
theorem sec3_lower_bound_const {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ (p n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HoldsAAS (r := r) p
      (fun n H ↦ (1 - ε) * (n : ℝ) /
        ((r : ℝ) - (p n : ℝ) - (r : ℝ) * (1 - (p n : ℝ)) ^ r +
          ((p n : ℝ) * (r : ℝ) + 1) * (1 - (p n : ℝ)) ^ r / (p n : ℝ) ^ 2) ≤
        (maxOrderedLoosePathLength H : ℝ)) := by
  rcases hc with ⟨c, hc_pos, hcp⟩
  have hp_lo : (fun n : ℕ ↦
      Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4)) =o[Filter.atTop]
      (fun n ↦ (p n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c' hc'
    filter_upwards [hcp,
      (tendsto_sqrt_log_div_rpow hr).eventually (gt_mem_nhds (mul_pos hc' hc_pos))]
      with n hpn hlt
    rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity)),
      Real.norm_of_nonneg (p n).2.1]
    exact hlt.le.trans (mul_le_mul_of_nonneg_left hpn hc'.le)
  refine (sec3_lower_bound_expectedGreedyStep hr hp_lo hε).mono_eventually ?_
  filter_upwards [hcp] with n hpn H hH
  have hpn_pos : 0 < (p n : ℝ) := lt_of_lt_of_le hc_pos hpn
  have hle_den := (expectedGreedyStep_ge_and_le hr hpn_pos).2
  have hex_pos : 0 < expectedGreedyStep r (p n) := by
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_const_le_expectedGreedyStep_le hr
    exact lt_of_lt_of_le (div_pos hc₁ (Real.rpow_pos_of_pos hpn_pos _)) (hbd (p n) hpn_pos).1
  by_cases hε1 : 1 ≤ ε
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
      (hex_pos.le.trans hle_den)).trans (Nat.cast_nonneg _)
  · exact (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      hex_pos hle_den).trans hH

/-- **Section 3 sparse lower bound** (`L534–595`, for Theorem 1.4 upper range):
when `√(log n) / n^((r-1)/4) ≪ p n`, there exists `c₁ > 0` such that a.a.s.
`ℓ_max ≥ c₁ * n * (p n)^(1 / (r - 1))`. -/
theorem sec3_lower_bound_sparse {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4))
      =o[Filter.atTop] (fun n ↦ (p n : ℝ))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ HoldsAAS (r := r) p
      (fun n H ↦ c₁ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤
        (maxOrderedLoosePathLength H : ℝ)) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := exists_const_le_expectedGreedyStep_le hr
  have hp_ev_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ) := by
    filter_upwards [hp.bound one_pos, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hf0_pos : 0 < Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
      positivity
    rw [one_mul, Real.norm_of_nonneg hf0_pos.le, Real.norm_of_nonneg (p n).2.1] at hn
    exact hf0_pos.trans_le hn
  refine ⟨1 / (2 * c₂), by positivity, ?_⟩
  refine (sec3_lower_bound_expectedGreedyStep hr hp (ε := 1 / 2) (by norm_num)).mono_eventually ?_
  filter_upwards [hp_ev_pos] with n hp_pos H hH
  have hEx_pos : 0 < expectedGreedyStep r (p n) := by
    obtain ⟨c₀, _, hc₀, _, hbd0⟩ := exists_const_le_expectedGreedyStep_le hr
    exact lt_of_lt_of_le (div_pos hc₀ (Real.rpow_pos_of_pos hp_pos _)) (hbd0 (p n) hp_pos).1
  have hEx_le := (hbd (p n) hp_pos).2
  have hmul : (1 / (2 * c₂)) * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1)) =
      (1 - 1 / 2) * (n : ℝ) / (c₂ / (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
    field_simp [hc₂.ne', (Real.rpow_pos_of_pos hp_pos _).ne']; ring
  rw [hmul]
  exact (div_le_div_of_nonneg_left (by positivity) hEx_pos hEx_le).trans hH

end Sec3Theorems

end Papers.arxiv_2504_12196
