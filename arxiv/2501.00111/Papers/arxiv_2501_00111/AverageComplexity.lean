module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cunha, Mário Medina, "Binary Jumbled
   Indexing: Suffix tree histogram", arXiv:2501.00111, https://arxiv.org/abs/2501.00111.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2501_00111.AverageRuns
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average-Case `Θ(n^2)` Complexity of `SFTree`

This module formalizes the average-case complexity analysis of the suffix-tree histogram algorithm
`SFTree` in Section 4 (`main.tex:907-910`) and the Abstract (`main.tex:465`) of Luís Cunha and
Mário Medina, *Binary Jumbled Indexing: Suffix tree histogram* (`arXiv:2501.00111`):

- Exact factor-collision count (`card_collision_eq`): for all `0 ≤ p < q < n` and `q + L ≤ n`,
  exactly `2^(n - L)` binary strings of length `n` satisfy `w[p..p+L) = w[q..q+L)` (valid even
  when the two intervals overlap).
- Deterministic deduplication bound (`jbm2017Pairs_le_sfTreeIndexedCount_add_collisions`): relates
  the `JBM2017` pair count `(jbm2017Pairs true w).length` to the number of distinct odd-length
  `1`-starting run-factors `sfTreeIndexedCount true w`, short factors (`≤ n * L₀`), and colliding
  length-`≥ L₀` factors.
- Quantitative average-case bounds (`averageSfTreeIndexedCount_bounds`) and exact asymptotic order
  `averageSfTreeIndexedCount =Θ(n^2)` (`averageSfTreeIndexedCount_isTheta`), together with the
  worst-case existence corollary `exists_word_quad_sfTreeIndexedCount`.
-/

public section

namespace Papers.arxiv_2501_00111

open scoped BigOperators
open Filter Asymptotics

/-! ### Exact Factor-Collision Count (`2^(n - L)`) -/

/-- Helper: reconstruct a colliding `n`-bit string uniquely from its restriction to
`S = {i : Fin n | ¬(q ≤ i ∧ i < q + L)}` by copying `[p, p + L)` onto `[q, q + L)`. -/
private def collisionExtend {n p q L : ℕ} (hpq : p < q) (hqL : q + L ≤ n)
    (f : (Finset.univ.filter fun i : Fin n ↦ ¬(q ≤ i.1 ∧ i.1 < q + L)) → Bool)
    (i : Fin n) : Bool :=
  if h : q ≤ i.1 ∧ i.1 < q + L then
    collisionExtend hpq hqL f ⟨p + (i.1 - q), by omega⟩
  else
    f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
termination_by i.1
decreasing_by omega

/-- Exact factor-collision count: for `0 ≤ p < q < n` and `L ≤ n - q`, the number of binary
strings `w : Fin n → Bool` whose length-`L` factors at `p` and `q` coincide is exactly
`2 ^ (n - L)` (valid even when the intervals `[p, p + L)` and `[q, q + L)` overlap). -/
theorem card_collision_eq {n p q L : ℕ} (hpq : p < q) (hqL : q + L ≤ n) :
    (Finset.univ.filter fun w : Fin n → Bool ↦
      (List.ofFn w).extract p (p + L) = (List.ofFn w).extract q (q + L)).card =
      2 ^ (n - L) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬(q ≤ i.1 ∧ i.1 < q + L)
  have hScard : S.card = n - L := by
    have hcomp : S = Finset.univ \ (Finset.univ.filter fun i : Fin n ↦ q ≤ i.1 ∧ i.1 < q + L) := by
      ext i; simp [S]
    have hbad : (Finset.univ.filter fun i : Fin n ↦ q ≤ i.1 ∧ i.1 < q + L).card = L := by
      conv_rhs => rw [← Finset.card_range L]
      refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - q) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ h1 i₂ h2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        exact ⟨⟨q + t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by dsimp; omega⟩
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hbad]
  -- Pointwise characterization of the collision condition.
  have hcoll_iff : ∀ w : Fin n → Bool,
      ((List.ofFn w).extract p (p + L) = (List.ofFn w).extract q (q + L)) ↔
        ∀ t (ht : t < L), w ⟨p + t, by omega⟩ = w ⟨q + t, by omega⟩ := by
    intro w
    constructor
    · intro hEq t ht
      have h1 := congrArg (fun l ↦ l[t]?) hEq
      rw [List.getElem?_extract (List.ofFn w) (by omega),
        List.getElem?_extract (List.ofFn w) (by omega),
        List.getElem?_ofFn, List.getElem?_ofFn,
        dite_eq_left_of_eq_true (eq_true (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega))] at h1
      exact Option.some.inj h1
    · intro hall
      apply List.ext_getElem
      · rw [length_extract_of_le (List.ofFn w) (by simp; omega),
          length_extract_of_le (List.ofFn w) (by simp; omega)]
        omega
      · intro t ht1 ht2
        have htL : t < L := by
          rw [length_extract_of_le (List.ofFn w) (by simp; omega)] at ht1
          omega
        have h1 : ((List.ofFn w).extract p (p + L))[t]? =
            some ((List.ofFn w).extract p (p + L))[t] := List.getElem?_eq_getElem ht1
        have h2 : ((List.ofFn w).extract q (q + L))[t]? =
            some ((List.ofFn w).extract q (q + L))[t] := List.getElem?_eq_getElem ht2
        rw [List.getElem?_extract (List.ofFn w) (by omega), List.getElem?_ofFn,
          dite_eq_left_of_eq_true (eq_true (by omega))] at h1
        rw [List.getElem?_extract (List.ofFn w) (by omega), List.getElem?_ofFn,
          dite_eq_left_of_eq_true (eq_true (by omega))] at h2
        rw [← Option.some.inj h1, ← Option.some.inj h2]
        exact hall t htL
  have hextend_mem : ∀ (f : S → Bool) (i : S), collisionExtend hpq hqL f i.1 = f i := by
    intro f i
    have hnot : ¬(q ≤ i.1.1 ∧ i.1.1 < q + L) := (Finset.mem_filter.mp i.2).2
    rw [collisionExtend, dite_eq_right_of_eq_false (eq_false hnot)]
  have hextend_coll : ∀ (f : S → Bool) (t : ℕ) (ht : t < L),
      collisionExtend hpq hqL f ⟨p + t, by omega⟩ =
        collisionExtend hpq hqL f ⟨q + t, by omega⟩ := by
    intro f t ht
    conv_rhs => rw [collisionExtend]
    rw [dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
    congr 1; exact Fin.ext (by simp)
  have hextend_eq : ∀ (w : Fin n → Bool),
      (∀ t (ht : t < L), w ⟨p + t, by omega⟩ = w ⟨q + t, by omega⟩) →
      collisionExtend hpq hqL (fun i : S ↦ w i.1) = w := by
    intro w hw
    funext i
    obtain ⟨m, hm⟩ : ∃ m, i.1 = m := ⟨i.1, rfl⟩
    induction m using Nat.strong_induction_on generalizing i with
    | _ m ih =>
      rw [collisionExtend]
      split_ifs with h
      · have hprev := ih (p + (i.1 - q)) (by omega) ⟨p + (i.1 - q), by omega⟩ rfl
        rw [hprev]
        have hstep := hw (i.1 - q) (by omega)
        have hidx : (⟨q + (i.1 - q), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rwa [hidx] at hstep
      · rfl
  have hcard_fun : Fintype.card (S → Bool) = 2 ^ (n - L) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hScard]
  rw [← hcard_fun, ← Finset.card_univ]
  refine Finset.card_bij (fun (w : Fin n → Bool) _ ↦ (fun i : S ↦ w i.1)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro w₁ h1 w₂ h2 hEq
    rw [Finset.mem_filter] at h1 h2
    have hw1 := hextend_eq w₁ ((hcoll_iff w₁).mp h1.2)
    have hw2 := hextend_eq w₂ ((hcoll_iff w₂).mp h2.2)
    rw [← hw1, ← hw2, hEq]
  · intro f _
    refine ⟨collisionExtend hpq hqL f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hcoll_iff _).mpr (hextend_coll f)⟩, ?_⟩
    funext i
    exact hextend_mem f i

/-! ### Deterministic Deduplication and Average-Case `Θ(n^2)` Bounds for `SFTree` -/

/-- Deterministic deduplication bound: for every binary word `w` of length `n` and threshold `L₀`,
the difference `(jbm2017Pairs true w).length - sfTreeIndexedCount true w` is bounded above by the
number of short slices (`≤ n * L₀`) plus the number of colliding slice triples `(p, q, L)` with
`p < q`, `L₀ ≤ L`, `q + L ≤ n`. -/
theorem jbm2017Pairs_le_sfTreeIndexedCount_add_collisions (w : List Bool) (L₀ : ℕ) :
    (jbm2017Pairs true w).length ≤
      sfTreeIndexedCount true w +
      w.length * L₀ +
      (((Finset.range w.length ×ˢ Finset.range w.length) ×ˢ Finset.Icc L₀ w.length).filter
        fun t ↦ t.1.1 < t.1.2 ∧ t.1.2 + t.2 ≤ w.length ∧
          w.extract t.1.1 (t.1.1 + t.2) = w.extract t.1.2 (t.1.2 + t.2)).card := by
  let P : Finset (ℕ × ℕ) := (jbm2017Pairs true w).toFinset
  let φ : ℕ × ℕ → List (Bool × ℕ) := fun p ↦ (rle w).extract p.1 p.2
  have hP_card : P.card = (jbm2017Pairs true w).length :=
    List.toFinset_card_of_nodup (nodup_jbm2017Pairs true w)
  have himg_sub : P.image φ ⊆ (sfTreeOddFactors true w).toFinset := by
    intro f hf
    rw [Finset.mem_image] at hf
    rcases hf with ⟨⟨u, v⟩, hp, rfl⟩
    rw [List.mem_toFinset] at hp ⊢
    rcases mem_jbm2017Pairs_iff.mp hp with ⟨huv, hvlen, hub?, hodd⟩
    refine mem_sfTreeOddFactors_iff.mpr ⟨List.extract_isInfix _ _ _, ?_, ?_⟩
    · rw [length_extract_of_le (rle w) hvlen]; exact hodd
    · rw [List.head?_eq_getElem?, List.getElem?_extract (rle w) (by omega), Nat.add_zero]
      exact hub?
  have himg_le : (P.image φ).card ≤ sfTreeIndexedCount true w := by
    calc
      (P.image φ).card ≤ (sfTreeOddFactors true w).toFinset.card := Finset.card_le_card himg_sub
      _ = sfTreeIndexedCount true w := List.toFinset_card_of_nodup (nodup_sfTreeOddFactors true w)
  let binLen : ℕ × ℕ → ℕ := fun p ↦ rlePrefixLen (rle w) p.2 - rlePrefixLen (rle w) p.1
  let P_first : Finset (ℕ × ℕ) :=
    P.filter fun p ↦ ∀ q ∈ P, φ q = φ p → p.1 ≤ q.1
  let P_short : Finset (ℕ × ℕ) :=
    P.filter fun p ↦ binLen p < L₀
  let P_dup : Finset (ℕ × ℕ) :=
    P.filter fun p ↦ L₀ ≤ binLen p ∧ ∃ q ∈ P, φ q = φ p ∧ q.1 < p.1
  have hcover : P ⊆ P_first ∪ (P_short ∪ P_dup) := by
    intro p hp
    by_cases hmin : ∀ q ∈ P, φ q = φ p → p.1 ≤ q.1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hmin⟩)
    · push Not at hmin
      rcases hmin with ⟨q, hq, hφ, hlt⟩
      by_cases hsh : binLen p < L₀
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hsh⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, by omega, ⟨q, hq, hφ, hlt⟩⟩))
  have hfirst_le : P_first.card ≤ (P.image φ).card := by
    have hinj : Set.InjOn φ P_first := by
      intro p₁ h1 p₂ h2 hEq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have h12 : p₁.1 ≤ p₂.1 := h1.2 p₂ h2.1 hEq.symm
      have h21 : p₂.1 ≤ p₁.1 := h2.2 p₁ h1.1 hEq
      have hfst : p₁.1 = p₂.1 := le_antisymm h12 h21
      have hp1 := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp h1.1)
      have hp2 := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp h2.1)
      have hlen1 : (φ p₁).length = p₁.2 - p₁.1 := length_extract_of_le (rle w) hp1.2.1
      have hlen2 : (φ p₂).length = p₂.2 - p₂.1 := length_extract_of_le (rle w) hp2.2.1
      have hlenEq := congrArg List.length hEq
      rw [hlen1, hlen2] at hlenEq
      exact Prod.ext hfst (by omega)
    calc
      P_first.card = (P_first.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (P.image φ).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hpref_strict : ∀ {a b : ℕ}, a < b → b ≤ (rle w).length →
      rlePrefixLen (rle w) a < rlePrefixLen (rle w) b := by
    intro a b hab hb
    have hpos : 0 < ((rle w)[a]'(by omega)).2 := pos_of_mem_rle (List.getElem_mem (by omega))
    have h1 := rlePrefixLen_succ (rle w) (k := a) (by omega)
    have h2 := rlePrefixLen_mono (rle w) (by omega : a + 1 ≤ b)
    omega
  have hpref_inj : ∀ {a b : ℕ}, a ≤ (rle w).length → b ≤ (rle w).length →
      rlePrefixLen (rle w) a = rlePrefixLen (rle w) b → a = b := by
    intro a b ha hb hEq
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hEq (ne_of_lt (hpref_strict hlt hb))
    · exact heq
    · exact absurd hEq.symm (ne_of_lt (hpref_strict hgt ha))
  have hshort_le : P_short.card ≤ w.length * L₀ := by
    have hinj : P_short.card ≤ (Finset.range w.length ×ˢ Finset.range L₀).card := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦ (rlePrefixLen (rle w) p.1, binLen p)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        have hpair := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp hp.1)
        have hlt1 : rlePrefixLen (rle w) p.1 < rlePrefixLen (rle w) p.2 :=
          hpref_strict hpair.1 hpair.2.1
        have hle2 : rlePrefixLen (rle w) p.2 ≤ w.length := by
          rw [← rlePrefixLen_length w]; exact rlePrefixLen_mono _ hpair.2.1
        rw [Finset.mem_coe, Finset.mem_product]
        dsimp only
        exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hp.2⟩
      · intro p₁ h1 p₂ h2 hEq
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        have hp1 := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp h1.1)
        have hp2 := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp h2.1)
        simp only [Prod.mk.injEq] at hEq
        have hfst : p₁.1 = p₂.1 := hpref_inj (by omega) (by omega) hEq.1
        have hle1 : rlePrefixLen (rle w) p₁.1 ≤ rlePrefixLen (rle w) p₁.2 :=
          rlePrefixLen_mono _ (Nat.le_of_lt hp1.1)
        have hle2 : rlePrefixLen (rle w) p₂.1 ≤ rlePrefixLen (rle w) p₂.2 :=
          rlePrefixLen_mono _ (Nat.le_of_lt hp2.1)
        have hsnd_pref : rlePrefixLen (rle w) p₁.2 = rlePrefixLen (rle w) p₂.2 := by
          dsimp only [binLen] at hEq
          omega
        exact Prod.ext hfst (hpref_inj hp1.2.1 hp2.2.1 hsnd_pref)
    simpa [Finset.card_product] using hinj
  let Cset := ((Finset.range w.length ×ˢ Finset.range w.length) ×ˢ Finset.Icc L₀ w.length).filter
    fun t ↦ t.1.1 < t.1.2 ∧ t.1.2 + t.2 ≤ w.length ∧
      w.extract t.1.1 (t.1.1 + t.2) = w.extract t.1.2 (t.1.2 + t.2)
  have hdup_le : P_dup.card ≤ Cset.card := by
    classical
    let pick : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p ↦
      if h : ∃ q ∈ P, φ q = φ p ∧ q.1 < p.1 then
        ((rlePrefixLen (rle w) (Classical.choose h).1, rlePrefixLen (rle w) p.1), binLen p)
      else ((0, 0), 0)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      rcases hp with ⟨hpP, hlen_ge, hex⟩
      have hpair_p := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp hpP)
      have hpick : pick p =
          ((rlePrefixLen (rle w) (Classical.choose hex).1, rlePrefixLen (rle w) p.1), binLen p) :=
        dite_eq_left_of_eq_true (eq_true hex)
      have hqspec : Classical.choose hex ∈ P ∧ φ (Classical.choose hex) = φ p ∧
          (Classical.choose hex).1 < p.1 := Classical.choose_spec hex
      generalize Classical.choose hex = q at hpick hqspec
      have hpair_q := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp hqspec.1)
      rw [Finset.mem_coe, hpick]
      have hqp_lt : rlePrefixLen (rle w) q.1 < rlePrefixLen (rle w) p.1 :=
        hpref_strict hqspec.2.2 (by omega)
      have hp_lt : rlePrefixLen (rle w) p.1 < rlePrefixLen (rle w) p.2 :=
        hpref_strict hpair_p.1 hpair_p.2.1
      have hp2_le : rlePrefixLen (rle w) p.2 ≤ w.length := by
        rw [← rlePrefixLen_length w]; exact rlePrefixLen_mono _ hpair_p.2.1
      have hbin_eq : binLen q = binLen p := by
        dsimp only [binLen]
        rw [← length_decodeRle_extract (rle w) (Nat.le_of_lt hpair_q.1),
          ← length_decodeRle_extract (rle w) (Nat.le_of_lt hpair_p.1)]
        exact congrArg (fun xs ↦ (decodeRle xs).length) hqspec.2.1
      have hq_end : rlePrefixLen (rle w) q.1 + binLen p = rlePrefixLen (rle w) q.2 := by
        have := rlePrefixLen_mono (rle w) (Nat.le_of_lt hpair_q.1)
        dsimp only [binLen] at hbin_eq ⊢
        omega
      have hp_end : rlePrefixLen (rle w) p.1 + binLen p = rlePrefixLen (rle w) p.2 := by
        dsimp only [binLen]; omega
      have hextr_eq :
          w.extract (rlePrefixLen (rle w) q.1) (rlePrefixLen (rle w) q.1 + binLen p) =
          w.extract (rlePrefixLen (rle w) p.1) (rlePrefixLen (rle w) p.1 + binLen p) := by
        rw [hq_end, hp_end, extract_rlePrefixLen w (Nat.le_of_lt hpair_q.1),
          extract_rlePrefixLen w (Nat.le_of_lt hpair_p.1)]
        exact congrArg decodeRle hqspec.2.1
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      dsimp only
      exact ⟨⟨⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        Finset.mem_Icc.mpr ⟨hlen_ge, by dsimp only [binLen]; omega⟩⟩,
        hqp_lt, by omega, hextr_eq⟩
    · intro p₁ h1 p₂ h2 hEq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hp1 := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp h1.1)
      have hp2 := mem_jbm2017Pairs_iff.mp (List.mem_toFinset.mp h2.1)
      simp only [pick, h1.2.2, h2.2.2, ↓reduceDIte, Prod.mk.injEq] at hEq
      have hfst : p₁.1 = p₂.1 := hpref_inj (by omega) (by omega) hEq.1.2
      have hle1 : rlePrefixLen (rle w) p₁.1 ≤ rlePrefixLen (rle w) p₁.2 :=
        rlePrefixLen_mono _ (Nat.le_of_lt hp1.1)
      have hle2 : rlePrefixLen (rle w) p₂.1 ≤ rlePrefixLen (rle w) p₂.2 :=
        rlePrefixLen_mono _ (Nat.le_of_lt hp2.1)
      have hsnd_pref : rlePrefixLen (rle w) p₁.2 = rlePrefixLen (rle w) p₂.2 := by
        dsimp only [binLen] at hEq
        omega
      exact Prod.ext hfst (hpref_inj hp1.2.1 hp2.2.1 hsnd_pref)
  calc
    (jbm2017Pairs true w).length = P.card := hP_card.symm
    _ ≤ (P_first ∪ (P_short ∪ P_dup)).card := Finset.card_le_card hcover
    _ ≤ P_first.card + (P_short ∪ P_dup).card := Finset.card_union_le _ _
    _ ≤ P_first.card + (P_short.card + P_dup.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ sfTreeIndexedCount true w + (w.length * L₀ + Cset.card) :=
        Nat.add_le_add (hfirst_le.trans himg_le) (Nat.add_le_add hshort_le hdup_le)
    _ = sfTreeIndexedCount true w + w.length * L₀ + Cset.card := by omega

/-- Average number of distinct odd-length `1`-starting run-factors indexed by `SFTree` over
`{0, 1}^n` (Section 4, `main.tex:907-910`). -/
@[expose]
noncomputable def averageSfTreeIndexedCount (n : ℕ) : ℝ :=
  (∑ w : Fin n → Bool, (sfTreeIndexedCount true (List.ofFn w) : ℝ)) / (2 ^ n : ℝ)

/-- Quantitative lower and upper bounds on `averageSfTreeIndexedCount n` for `n ≥ 2`:
`(n + 1)(n + 6) / 32 - 2 n ⌈log₂ n⌉ - 2 ≤ averageSfTreeIndexedCount n ≤ (n + 1)(n + 6) / 32`. -/
theorem averageSfTreeIndexedCount_bounds {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1) * ((n : ℝ) + 6) / 32 - 2 * (n : ℝ) * (Nat.clog 2 n : ℝ) - 2 ≤
      averageSfTreeIndexedCount n ∧
    averageSfTreeIndexedCount n ≤ ((n : ℝ) + 1) * ((n : ℝ) + 6) / 32 := by
  constructor
  · let L₀ := 2 * Nat.clog 2 n
    let Tset : Finset ((ℕ × ℕ) × ℕ) :=
      ((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.Icc L₀ n).filter
        fun t ↦ t.1.1 < t.1.2 ∧ t.1.2 + t.2 ≤ n
    have havg_coll :
        (∑ w : Fin n → Bool,
          ((Tset.filter fun t ↦
            (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
              (List.ofFn w).extract t.1.2 (t.1.2 + t.2)).card : ℝ)) / (2 ^ n : ℝ) ≤ 2 := by
      have hswap :
          ∑ w : Fin n → Bool,
            ((Tset.filter fun t ↦
              (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
                (List.ofFn w).extract t.1.2 (t.1.2 + t.2)).card : ℝ) =
          ∑ t ∈ Tset,
            ((Finset.univ.filter fun w : Fin n → Bool ↦
              (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
                (List.ofFn w).extract t.1.2 (t.1.2 + t.2)).card : ℝ) := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      rw [hswap, Finset.sum_div]
      have hterm : ∀ t ∈ Tset,
          ((Finset.univ.filter fun w : Fin n → Bool ↦
            (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
              (List.ofFn w).extract t.1.2 (t.1.2 + t.2)).card : ℝ) / (2 ^ n : ℝ) =
          (1 / 2 : ℝ) ^ t.2 := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [card_collision_eq ht.2.1 ht.2.2]
        have hle : t.2 ≤ n := by omega
        have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - t.2) * (2 : ℝ) ^ t.2 := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        push_cast
        rw [hpow, one_div, inv_pow]
        have h1 : (2 : ℝ) ^ (n - t.2) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : (2 : ℝ) ^ t.2 ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h1, h2]
      rw [Finset.sum_congr rfl hterm]
      have hsub : Tset ⊆ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.Icc L₀ n :=
        Finset.filter_subset _ _
      have hle_prod : ∑ t ∈ Tset, (1 / 2 : ℝ) ^ t.2 ≤
          ∑ t ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.Icc L₀ n, (1 / 2 : ℝ) ^ t.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      have hprod_eval :
          ∑ t ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.Icc L₀ n, (1 / 2 : ℝ) ^ t.2 =
          ((n : ℝ) ^ 2) * ∑ L ∈ Finset.Icc L₀ n, (1 / 2 : ℝ) ^ L := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Finset.card_product, Finset.card_range,
          nsmul_eq_mul, Nat.cast_mul]
        ring
      have hgeom : ∑ L ∈ Finset.Icc L₀ n, (1 / 2 : ℝ) ^ L ≤ 2 * (1 / 2 : ℝ) ^ L₀ := by
        by_cases hL : L₀ ≤ n
        · have hsum_r : ∑ L ∈ Finset.Icc L₀ n, (1 / 2 : ℝ) ^ L =
              (1 / 2 : ℝ) ^ L₀ * ∑ k ∈ Finset.range (n - L₀ + 1), (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun L _ ↦ L - L₀) ?_ ?_ ?_ ?_
            · intro L hLm
              rw [Finset.mem_Icc] at hLm
              exact Finset.mem_range.mpr (by omega)
            · intro L₁ h1 L₂ h2 hEq
              rw [Finset.mem_Icc] at h1 h2; omega
            · intro k hk
              rw [Finset.mem_range] at hk
              exact ⟨L₀ + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro L hLm
              rw [Finset.mem_Icc] at hLm
              rw [← pow_add, Nat.add_sub_cancel' hLm.1]
          rw [hsum_r]
          have hgeo_le : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 := by
            intro m
            have hclosed : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
              induction m with
              | zero => simp
              | succ j ih =>
                rw [Finset.sum_range_succ, ih, pow_succ]
                ring
            rw [hclosed]
            have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
            linarith
          have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L₀ := by positivity
          nlinarith [hgeo_le (n - L₀ + 1)]
        · have hempty : Finset.Icc L₀ n = ∅ := Finset.Icc_eq_empty hL
          rw [hempty, Finset.sum_empty]
          positivity
      have hpow_ge : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ L₀ := by
        have hnat : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
        have hsq : n ^ 2 ≤ 2 ^ L₀ := by
          calc
            n ^ 2 = n * n := by ring
            _ ≤ 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n := Nat.mul_le_mul hnat hnat
            _ = 2 ^ L₀ := by rw [← pow_add]; congr 1; omega
        exact_mod_cast hsq
      have hmul_le : ((n : ℝ) ^ 2) * (2 * (1 / 2 : ℝ) ^ L₀) ≤ 2 := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ L₀ := by positivity
        rw [one_div, inv_pow]
        have h1 : (n : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ L₀)⁻¹) = 2 * ((n : ℝ) ^ 2 / (2 : ℝ) ^ L₀) := by
          ring
        rw [h1]
        have hdiv : (n : ℝ) ^ 2 / (2 : ℝ) ^ L₀ ≤ 1 := (div_le_one h2pos).mpr hpow_ge
        linarith
      calc
        ∑ t ∈ Tset, (1 / 2 : ℝ) ^ t.2
            ≤ ((n : ℝ) ^ 2) * ∑ L ∈ Finset.Icc L₀ n, (1 / 2 : ℝ) ^ L := by
              rw [← hprod_eval]; exact hle_prod
        _ ≤ ((n : ℝ) ^ 2) * (2 * (1 / 2 : ℝ) ^ L₀) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ 2 := hmul_le
    have hpt : ∀ w : Fin n → Bool,
        ((jbm2017Pairs true (List.ofFn w)).length : ℝ) ≤
          (sfTreeIndexedCount true (List.ofFn w) : ℝ) +
          (n : ℝ) * (L₀ : ℝ) +
          ((Tset.filter fun t ↦
            (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
              (List.ofFn w).extract t.1.2 (t.1.2 + t.2)).card : ℝ) := by
      intro w
      have hnat := jbm2017Pairs_le_sfTreeIndexedCount_add_collisions (List.ofFn w) L₀
      rw [List.length_ofFn] at hnat
      have hfeq :
          (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.Icc L₀ n).filter
            fun t ↦ t.1.1 < t.1.2 ∧ t.1.2 + t.2 ≤ n ∧
              (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
                (List.ofFn w).extract t.1.2 (t.1.2 + t.2)) =
          Tset.filter (fun t ↦
            (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
              (List.ofFn w).extract t.1.2 (t.1.2 + t.2)) := by
        ext t
        simp only [Tset, Finset.mem_filter]
        tauto
      rw [hfeq] at hnat
      exact_mod_cast hnat
    have hsum_le :
        averageJbm2017Pairs n ≤
          averageSfTreeIndexedCount n + (n : ℝ) * (L₀ : ℝ) +
          (∑ w : Fin n → Bool,
            ((Tset.filter fun t ↦
              (List.ofFn w).extract t.1.1 (t.1.1 + t.2) =
                (List.ofFn w).extract t.1.2 (t.1.2 + t.2)).card : ℝ)) / (2 ^ n : ℝ) := by
      have h1 := averageJbm2017Pairs_le_of_pointwise hpt
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hconst : (∑ _w : Fin n → Bool, (n : ℝ) * (L₀ : ℝ)) / (2 ^ n : ℝ) =
          (n : ℝ) * (L₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact mul_div_cancel_left₀ _ (ne_of_gt h2pos)
      unfold averageSfTreeIndexedCount
      rw [← hconst, ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact h1
    rw [averageJbm2017Pairs_eq hn] at hsum_le
    have hL0_cast : (L₀ : ℝ) = 2 * (Nat.clog 2 n : ℝ) := by
      dsimp only [L₀]; push_cast; ring
    rw [hL0_cast] at hsum_le
    linarith
  · rw [← averageJbm2017Pairs_eq hn]
    unfold averageSfTreeIndexedCount
    refine le_averageJbm2017Pairs_of_pointwise fun w ↦ ?_
    have h := sfTreeIndexedCount_le_jbm2017 true (List.ofFn w)
    rw [← length_jbm2017Pairs] at h
    exact_mod_cast h

/-- Helper: `1000 * (m + 1) ≤ 2 ^ m` for all `m ≥ 15`. -/
private theorem thousand_mul_succ_le_pow_two {m : ℕ} (hm : 15 ≤ m) :
    1000 * (m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    omega

/-- Average-case quadratic complexity of `SFTree` (Abstract, `main.tex:465`; Section 4,
`main.tex:907-910`): the expected number of distinct odd-length `1`-starting run-factors
indexed by `SFTree` is `Θ(n^2)`. -/
theorem averageSfTreeIndexedCount_isTheta :
    averageSfTreeIndexedCount =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hup := (averageSfTreeIndexedCount_bounds hn).2
    have hnn : 0 ≤ averageSfTreeIndexedCount n := by
      unfold averageSfTreeIndexedCount
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by positivity)]
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    nlinarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨64, Filter.eventually_atTop.mpr ⟨2 ^ 15 + 1, fun n hn ↦ ?_⟩⟩
    have hn2 : 2 ≤ n := by omega
    have hlo := (averageSfTreeIndexedCount_bounds hn2).1
    have hnn : 0 ≤ averageSfTreeIndexedCount n := by
      unfold averageSfTreeIndexedCount
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    have hclog_ge : 16 ≤ Nat.clog 2 n := by
      by_contra hlt
      have hle : Nat.clog 2 n ≤ 15 := by omega
      have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hle
      omega
    have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hlt_clog : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by decide)).mp hlt_clog
    have hclog_bound : 1000 * Nat.clog 2 n ≤ n := by
      have h := thousand_mul_succ_le_pow_two (m := Nat.clog 2 n - 1) (by omega)
      have hsub : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
      rw [hsub] at h
      omega
    have hclog_real : (1000 : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hclog_bound
    have hn_real : (32769 : ℝ) ≤ (n : ℝ) := by
      have : 32769 ≤ n := by omega
      exact_mod_cast this
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by positivity)]
    nlinarith

/-- Worst-case `Ω(n^2)` distinct factors for `SFTree`: for every `n ≥ 2 ^ 15 + 1`, there exists
a binary word `w` of length `n` with `sfTreeIndexedCount true w ≥ n^2 / 64` distinct maximal
`1`-run-enclosing factors. -/
theorem exists_word_quad_sfTreeIndexedCount {n : ℕ} (hn : 2 ^ 15 + 1 ≤ n) :
    ∃ w : List Bool, w.length = n ∧ (n : ℝ) ^ 2 / 64 ≤ (sfTreeIndexedCount true w : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hlo := (averageSfTreeIndexedCount_bounds hn2).1
  have hclog_ge : 16 ≤ Nat.clog 2 n := by
    by_contra hlt
    have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have hclog_bound : 1000 * Nat.clog 2 n ≤ n := by
    have h := thousand_mul_succ_le_pow_two (m := Nat.clog 2 n - 1) (by omega)
    rw [show Nat.clog 2 n - 1 + 1 = Nat.clog 2 n by omega] at h
    omega
  have hclog_real : (1000 : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hclog_bound
  have hn_real : (32769 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 32769 ≤ n by omega)
  have havg_ge : (n : ℝ) ^ 2 / 64 ≤ averageSfTreeIndexedCount n := by nlinarith
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ w : Fin n → Bool,
      (sfTreeIndexedCount true (List.ofFn w) : ℝ) < (n : ℝ) ^ 2 / 64 :=
    fun w ↦ hnone (List.ofFn w) (List.length_ofFn)
  have hsum_lt :
      ∑ w : Fin n → Bool, (sfTreeIndexedCount true (List.ofFn w) : ℝ) <
        ∑ _w : Fin n → Bool, ((n : ℝ) ^ 2 / 64) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun w _ ↦ hlt_all w)
  have hconst : ∑ _w : Fin n → Bool, ((n : ℝ) ^ 2 / 64) = (2 ^ n : ℝ) * ((n : ℝ) ^ 2 / 64) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  rw [hconst] at hsum_lt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have havg_lt : averageSfTreeIndexedCount n < (n : ℝ) ^ 2 / 64 := by
    unfold averageSfTreeIndexedCount
    exact (div_lt_iff₀ h2pos).mpr (by linarith)
  linarith

end Papers.arxiv_2501_00111

end
