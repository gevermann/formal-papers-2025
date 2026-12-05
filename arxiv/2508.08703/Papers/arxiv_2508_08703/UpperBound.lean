module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.OneSidedRegularity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Sublinear Upper Bound on `f_k(n)` (`thm:upperbound`)

This module formalizes Section 3 (`sec:upper`) and Theorem `thm:upperbound` of Skottova and
Steiner (*Critical edge sets in vertex-critical graphs*, `arXiv:2508.08703`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Using Conlon and Fox's quantitative one-sided regularity lemma
(`SimpleGraph.conlonFox_oneSided_regularity`) with `ε = (log n) ^ (-1 / conlonFoxConst)`, every
sufficiently large `k`-vertex-critical graph (`k ≥ 4`) contains a critical edge set of size at
most `n / (log n) ^ c` for `c = 1 / SimpleGraph.conlonFoxConst` (`= 1 / 60`), yielding
`f_k(n) = O(n / (log n) ^ c)`.

## Main declarations

- `Papers.arxiv_2508_08703.exists_critical_edgeFinset_le_of_isVertexCritical`: existence of a
  critical edge finset of size at most `(Real.log n) ^ (-1 / conlonFoxConst) * n` in any
  sufficiently large `k`-vertex-critical graph (`k ≥ 4`).
- `Papers.arxiv_2508_08703.extremalEdgeCritCount_le_div_log_eventually`: asymptotic inequality
  `f_k(n) ≤ n / (log n) ^ (1 / conlonFoxConst)` along `Filter.atTop`.
- `Papers.arxiv_2508_08703.extremalEdgeCritCount_isBigO`: Theorem `thm:upperbound`,
  `∃ c > 0, ∀ k ≥ 4, f_k(n) = O(n / (log n) ^ c)`.

## Source correspondence

Corresponds to Section 1 (`thm:upperbound`, lines 228–231) and Section 3 (`sec:upper`, lines
310–344) of `main.tex` (`arXiv:2508.08703`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

section Helpers

private lemma sum_card_filter_interedges {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    ∑ v ∈ X, #(Y.filter (G.Adj v)) = #(G.interedges X Y) := by
  classical
  let f : V → Finset (V × V) := fun v ↦
    (Y.filter (G.Adj v)).map ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hdisj : (X : Set V).PairwiseDisjoint f := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    simp only [f, Finset.mem_map] at h₁ h₂
    obtain ⟨_, _, h₁'⟩ := h₁
    obtain ⟨_, _, h₂'⟩ := h₂
    exact hne (((Prod.ext_iff.mp h₁').1).trans ((Prod.ext_iff.mp h₂').1).symm)
  have hbi : X.biUnion f = G.interedges X Y := by
    ext ⟨x, y⟩
    simp only [f, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, mem_interedges_iff]
    constructor
    · rintro ⟨v, hv, w, ⟨hw, hadj⟩, hvw⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hvw
      exact ⟨hv, hw, hadj⟩
    · rintro ⟨hx, hy, hadj⟩
      exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
  rw [← hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun v _ ↦ (Finset.card_map _).symm

private lemma sum_parts_card_filter {V : Type*} [DecidableEq V] {s : Finset V}
    (Q : Finpartition s) (p : V → Prop) [DecidablePred p] :
    ∑ Y ∈ Q.parts, #(Y.filter p) = #(s.filter p) := by
  have hdisj : (Q.parts : Set (Finset V)).PairwiseDisjoint (fun Y ↦ Y.filter p) :=
    fun _ hA _ hB hAB ↦
      (Q.disjoint hA hB hAB).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hbi : Q.parts.biUnion (fun Y ↦ Y.filter p) = s.filter p := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨Y, hY, hwY, hpw⟩
      exact ⟨Q.biUnion_parts ▸ Finset.mem_biUnion.mpr ⟨Y, hY, hwY⟩, hpw⟩
    · rintro ⟨hws, hpw⟩
      have hw : w ∈ Q.parts.biUnion id := by simpa only [Q.biUnion_parts] using hws
      obtain ⟨Y, hY, hwY⟩ := Finset.mem_biUnion.mp hw
      exact ⟨Y, hY, hwY, hpw⟩
  rw [← hbi, Finset.card_biUnion hdisj]

end Helpers

section UpperBound

/-- Quantitative regularity step: for `k ≥ 4`, `n ≥ 2`, and
`ε := (Real.log n) ^ (-(1 / SimpleGraph.conlonFoxConst))` satisfying `ε < 1 / (2 * (k - 1))`,
every `k`-vertex-critical graph `G` of order `n` admits a critical edge finset `R` of cardinality
at most `ε * n` whose deletion leaves `G - R` `(k - 1)`-colorable. -/
theorem exists_critical_edgeFinset_le_of_isVertexCritical {k n : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n)
    (hε_lt : (Real.log (n : ℝ)) ^ (-(1 / SimpleGraph.conlonFoxConst)) <
      1 / (2 * ((k : ℝ) - 1)))
    {G : SimpleGraph (Fin n)} (hG : G.IsVertexCritical k) :
    ∃ R : Finset (Sym2 (Fin n)),
      (R.card : ℝ) ≤ (Real.log (n : ℝ)) ^ (-(1 / SimpleGraph.conlonFoxConst)) * (n : ℝ) ∧
      (G.deleteEdges (R : Set (Sym2 (Fin n)))).Colorable (k - 1) := by
  classical
  set C : ℝ := SimpleGraph.conlonFoxConst
  set c : ℝ := 1 / C
  set ε : ℝ := (Real.log (n : ℝ)) ^ (-c)
  have hC_pos : 0 < C := SimpleGraph.conlonFoxConst_pos
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hlog_pos (-c)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hε_half : ε < 1 / 2 := by
    have h2le : (2 : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hle : 1 / (2 * ((k : ℝ) - 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2le
    exact hε_lt.trans_le hle
  have hexp_eq : Real.exp (ε ^ (-C)) = (n : ℝ) := by
    have hrpow : ε ^ (-C) = Real.log (n : ℝ) := by
      dsimp [ε]
      rw [← Real.rpow_mul hlog_pos.le (-c) (-C), neg_mul_neg,
        show c * C = 1 from one_div_mul_cancel hC_pos.ne', Real.rpow_one]
    rw [hrpow, Real.exp_log (by positivity)]
  obtain ⟨P, -, hP_card, hP_reg⟩ := SimpleGraph.conlonFox_oneSided_regularity G hε_pos hε_half
  have hP_lt_n : P.parts.card < n := by
    rw [hexp_eq] at hP_card
    exact_mod_cast hP_card
  have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
    intro h
    have := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at this
    omega
  have hP_ne : P.parts.Nonempty := P.parts_nonempty huniv_ne
  obtain ⟨V₁, hV₁_mem, hV₁_max⟩ := Finset.exists_max_image P.parts Finset.card hP_ne
  have hV₁_ge2 : 2 ≤ V₁.card := by
    by_contra hle
    have hsum : n ≤ P.parts.card := by
      calc n = #(Finset.univ : Finset (Fin n)) := (Finset.card_fin n).symm
        _ = ∑ X ∈ P.parts, X.card := P.sum_card_parts.symm
        _ ≤ ∑ _X ∈ P.parts, 1 := Finset.sum_le_sum fun X hX ↦ by
            have := hV₁_max X hX
            omega
        _ = P.parts.card := by simp
    omega
  have hV₁_ne : V₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q, -, hQ_reg⟩ := hP_reg V₁ hV₁_mem
  have hcol : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable (k - 1) := by
    have hvc := hG
    rw [show k = (k - 1) + 1 by omega, isVertexCritical_succ_iff_colorable] at hvc
    exact hvc.2
  let col : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Coloring (Fin (k - 1)) :=
    fun v ↦ Classical.choice (hcol v)
  let classOnV₁ : Fin n → Fin (k - 1) → Finset (Fin n) := fun v a ↦
    (V₁.erase v).filter fun w ↦ ∃ hw : w ≠ v, col v ⟨w, hw⟩ = a
  have hc₀_ex : ∀ v : Fin n, ∃ a₀ : Fin (k - 1),
      ∀ a : Fin (k - 1), (classOnV₁ v a).card ≤ (classOnV₁ v a₀).card := fun v ↦ by
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image Finset.univ
      (fun a ↦ (classOnV₁ v a).card) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨a₀, fun a ↦ ha₀ a (Finset.mem_univ a)⟩
  let c₀ : Fin n → Fin (k - 1) := fun v ↦ (hc₀_ex v).choose
  let colClass : Fin n → Finset (Fin n) := fun v ↦
    Finset.univ.filter fun w ↦ ∃ hw : w ≠ v, col v ⟨w, hw⟩ = c₀ v
  have hclass_eq : ∀ v : Fin n, classOnV₁ v (c₀ v) = colClass v ∩ V₁ := by
    intro v
    ext w
    simp only [classOnV₁, colClass, Finset.mem_inter, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, true_and]
    tauto
  have hcolV₁ : ∀ v ∈ V₁, ε * (#V₁ : ℝ) ≤ (#(colClass v ∩ V₁) : ℝ) := by
    intro v hv
    have hdisj :
        ((Finset.univ : Finset (Fin (k - 1))) : Set _).PairwiseDisjoint (classOnV₁ v) := by
      intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨_, hw₁', ha₁⟩ := Finset.mem_filter.mp hw₁
      obtain ⟨_, hw₂', ha₂⟩ := Finset.mem_filter.mp hw₂
      exact hne (ha₁.symm.trans ha₂)
    have hbi : (Finset.univ : Finset (Fin (k - 1))).biUnion (classOnV₁ v) = V₁.erase v := by
      ext w
      simp only [classOnV₁, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, hw, _⟩
        exact hw
      · intro hw
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        exact ⟨col v ⟨w, hwv⟩, hw, hwv, rfl⟩
    have hnat_le : V₁.card - 1 ≤ (k - 1) * #(colClass v ∩ V₁) := by
      calc V₁.card - 1 = (V₁.erase v).card := (Finset.card_erase_of_mem hv).symm
        _ = ∑ a : Fin (k - 1), (classOnV₁ v a).card := by
            rw [← hbi, Finset.card_biUnion hdisj]
        _ ≤ ∑ _a : Fin (k - 1), (classOnV₁ v (c₀ v)).card :=
            Finset.sum_le_sum fun a _ ↦ (hc₀_ex v).choose_spec a
        _ = (k - 1) * #(colClass v ∩ V₁) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hclass_eq v]
    have hreal_le : (#V₁ : ℝ) - 1 ≤ ((k : ℝ) - 1) * (#(colClass v ∩ V₁) : ℝ) := by
      have hcast : ((V₁.card - 1 : ℕ) : ℝ) ≤ (((k - 1) * #(colClass v ∩ V₁) : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      push_cast [show 1 ≤ V₁.card by omega, show 1 ≤ k by omega] at hcast
      exact hcast
    have hεk : ε * ((k : ℝ) - 1) < 1 / 2 := by
      calc ε * ((k : ℝ) - 1) < (1 / (2 * ((k : ℝ) - 1))) * ((k : ℝ) - 1) :=
            mul_lt_mul_of_pos_right hε_lt hk1_pos
        _ = 1 / 2 := by field_simp
    have hV₁_2 : (2 : ℝ) ≤ (#V₁ : ℝ) := by exact_mod_cast hV₁_ge2
    have hmul : ((k : ℝ) - 1) * (ε * (#V₁ : ℝ)) ≤ ((k : ℝ) - 1) * (#(colClass v ∩ V₁) : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hk1_pos
  have hcol_indep : ∀ v u w : Fin n, u ∈ colClass v → w ∈ colClass v → ¬ G.Adj u w := by
    intro v u w hu hw hadj
    simp only [colClass, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    obtain ⟨hu_ne, hcu⟩ := hu
    obtain ⟨hw_ne, hcw⟩ := hw
    exact (col v).valid (by exact hadj) (hcu.trans hcw.symm)
  let S : Fin n → Finset (Fin n) := fun v ↦
    Finset.univ.filter fun w ↦ G.Adj v w ∧ w ∈ colClass v
  have hY_bd : ∀ Y ∈ Q.parts,
      ∑ v ∈ V₁, (#(Y.filter (fun w ↦ G.Adj v w ∧ w ∈ colClass v)) : ℝ) ≤
        ε * (#V₁ : ℝ) * (#Y : ℝ) := by
    intro Y hY
    by_cases hd_le : (G.edgeDensity V₁ Y : ℝ) ≤ ε
    · calc ∑ v ∈ V₁, (#(Y.filter (fun w ↦ G.Adj v w ∧ w ∈ colClass v)) : ℝ)
          ≤ ∑ v ∈ V₁, (#(Y.filter (G.Adj v)) : ℝ) := by
              refine Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun w hw ↦ ?_)
              obtain ⟨hwY, hadj, _⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr ⟨hwY, hadj⟩
        _ = (#(G.interedges V₁ Y) : ℝ) := by
              exact_mod_cast sum_card_filter_interedges G V₁ Y
        _ = (#V₁ * #Y : ℝ) * (G.edgeDensity V₁ Y : ℝ) :=
              (G.card_mul_card_mul_edgeDensity_real V₁ Y).symm
        _ ≤ (#V₁ * #Y : ℝ) * ε := by
              exact mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ = ε * (#V₁ : ℝ) * (#Y : ℝ) := by ring
    · have hd_gt : ε < (G.edgeDensity V₁ Y : ℝ) := lt_of_not_ge hd_le
      obtain ⟨_, _, α, hα⟩ := (SimpleGraph.isEpsRegular_iff G ε V₁ Y).mp (hQ_reg Y hY)
      have hV₁_self : ε * (#V₁ : ℝ) ≤ (#V₁ : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (#V₁ : ℝ) from Nat.cast_nonneg _]
      have hY_self : ε * (#Y : ℝ) ≤ (#Y : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (#Y : ℝ) from Nat.cast_nonneg _]
      obtain ⟨_, hVY_lt⟩ := hα V₁ Finset.Subset.rfl Y Finset.Subset.rfl hV₁_self hY_self
      have hα_pos : 0 < α := by linarith
      have hv_lt : ∀ v ∈ V₁, (#(colClass v ∩ Y) : ℝ) < ε * (#Y : ℝ) := by
        intro v hv
        by_contra! hge
        have hinter_empty : G.interedges (colClass v ∩ V₁) (colClass v ∩ Y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨x, y⟩ hxy
          rw [mem_interedges_iff] at hxy
          obtain ⟨hx, hy, hadj⟩ := hxy
          exact hcol_indep v x y (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hadj
        have hd0 : G.edgeDensity (colClass v ∩ V₁) (colClass v ∩ Y) = 0 := by
          rw [edgeDensity_def, hinter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
        obtain ⟨hAB_gt, _⟩ := hα (colClass v ∩ V₁) Finset.inter_subset_right
          (colClass v ∩ Y) Finset.inter_subset_right (hcolV₁ v hv) hge
        rw [hd0, Rat.cast_zero] at hAB_gt
        linarith
      calc ∑ v ∈ V₁, (#(Y.filter (fun w ↦ G.Adj v w ∧ w ∈ colClass v)) : ℝ)
          ≤ ∑ v ∈ V₁, (#(colClass v ∩ Y) : ℝ) := by
              refine Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun w hw ↦ ?_)
              obtain ⟨hwY, _, hwc⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_inter.mpr ⟨hwc, hwY⟩
        _ ≤ ∑ _v ∈ V₁, (ε * (#Y : ℝ)) :=
              Finset.sum_le_sum fun v hv ↦ (hv_lt v hv).le
        _ = ε * (#V₁ : ℝ) * (#Y : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_Y : ∑ v ∈ V₁, (#(S v) : ℝ) ≤ ε * (#V₁ : ℝ) * (n : ℝ) := by
    calc ∑ v ∈ V₁, (#(S v) : ℝ)
        = ∑ v ∈ V₁, ∑ Y ∈ Q.parts, (#(Y.filter (fun w ↦ G.Adj v w ∧ w ∈ colClass v)) : ℝ) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            exact_mod_cast (sum_parts_card_filter Q (fun w ↦ G.Adj v w ∧ w ∈ colClass v)).symm
      _ = ∑ Y ∈ Q.parts, ∑ v ∈ V₁,
            (#(Y.filter (fun w ↦ G.Adj v w ∧ w ∈ colClass v)) : ℝ) := Finset.sum_comm
      _ ≤ ∑ Y ∈ Q.parts, ε * (#V₁ : ℝ) * (#Y : ℝ) := Finset.sum_le_sum hY_bd
      _ = ε * (#V₁ : ℝ) * ∑ Y ∈ Q.parts, (#Y : ℝ) := by rw [← Finset.mul_sum]
      _ = ε * (#V₁ : ℝ) * (n : ℝ) := by
            have hQsum : ∑ Y ∈ Q.parts, (#Y : ℝ) = (n : ℝ) := by
              have h := Q.sum_card_parts
              rw [Finset.card_univ, Fintype.card_fin] at h
              exact_mod_cast h
            rw [hQsum]
  obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image V₁ (fun v ↦ #(S v)) hV₁_ne
  have hv₀_le : (#(S v₀) : ℝ) ≤ ε * (n : ℝ) := by
    have hV₁_pos : (0 : ℝ) < (#V₁ : ℝ) := by exact_mod_cast hV₁_ne.card_pos
    have hmul : (#V₁ : ℝ) * (#(S v₀) : ℝ) ≤ (#V₁ : ℝ) * (ε * (n : ℝ)) := by
      calc (#V₁ : ℝ) * (#(S v₀) : ℝ)
          = ∑ _v ∈ V₁, (#(S v₀) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ V₁, (#(S v) : ℝ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            exact_mod_cast hv₀_min v hv
        _ ≤ ε * (#V₁ : ℝ) * (n : ℝ) := hsum_Y
        _ = (#V₁ : ℝ) * (ε * (n : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hV₁_pos
  let R : Finset (Sym2 (Fin n)) := (S v₀).image fun w ↦ s(v₀, w)
  refine ⟨R, le_trans (Nat.cast_le.mpr Finset.card_image_le) hv₀_le, ?_⟩
  refine ⟨Coloring.mk (fun w ↦ if hw : w = v₀ then c₀ v₀ else col v₀ ⟨w, hw⟩) ?_⟩
  intro u w huw
  obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp huw
  split_ifs with hu hw hw
  · exact absurd (hu.trans hw.symm) (G.ne_of_adj hadj)
  · intro heq
    apply hnmem
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hadj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, heq.symm⟩⟩, ?_⟩
    simp [hu]
  · intro heq
    apply hnmem
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw ▸ hadj.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, heq⟩⟩, ?_⟩
    simp [hw, Sym2.eq_swap]
  · exact (col v₀).valid hadj

/-- Quantitative asymptotic upper bound: for every `k ≥ 4`, eventually as `n → ∞`,
`f_k(n) ≤ n / (log n) ^ (1 / SimpleGraph.conlonFoxConst)`. -/
theorem extremalEdgeCritCount_le_div_log_eventually {k : ℕ} (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (extremalEdgeCritCount k n : ℝ) ≤
        (n : ℝ) / (Real.log (n : ℝ)) ^ (1 / SimpleGraph.conlonFoxConst) := by
  set C : ℝ := SimpleGraph.conlonFoxConst
  set c : ℝ := 1 / C
  have hC_pos : 0 < C := SimpleGraph.conlonFoxConst_pos
  have hc_pos : 0 < c := one_div_pos.mpr hC_pos
  let M : ℝ := 2 * ((k : ℝ) - 1)
  have hM_pos : 0 < M := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [M]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (M ^ C))
  rw [Filter.eventually_atTop]
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N₀) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right 2 N₀) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hexp_lt : Real.exp (M ^ C) < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast hnN₀)
  have hMC_lt : M ^ C < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt
  have hM_lt_pow : M < (Real.log (n : ℝ)) ^ c := by
    have hpow := Real.rpow_lt_rpow (by positivity : 0 ≤ M ^ C) hMC_lt hc_pos
    rw [← Real.rpow_mul hM_pos.le C c, show C * c = 1 from mul_one_div_cancel hC_pos.ne',
      Real.rpow_one] at hpow
    exact hpow
  have hε_lt : (Real.log (n : ℝ)) ^ (-c) < 1 / M := by
    rw [Real.rpow_neg hlog_pos.le, one_div]
    exact inv_strictAnti₀ hM_pos hM_lt_pow
  have hdiv_eq : (Real.log (n : ℝ)) ^ (-c) * (n : ℝ) =
      (n : ℝ) / (Real.log (n : ℝ)) ^ c := by
    rw [Real.rpow_neg hlog_pos.le, inv_mul_eq_div]
  by_cases hpos : 1 ≤ extremalEdgeCritCount k n
  · obtain ⟨G, hG⟩ := existsKRGraphOrder_extremalEdgeCritCount (by omega : 2 ≤ k) hpos
    obtain ⟨R, hR_card, hR_col⟩ :=
      exists_critical_edgeFinset_le_of_isVertexCritical hk hn2 hε_lt hG.isVertexCritical
    have hR_gt : extremalEdgeCritCount k n < R.card := by
      by_contra hle
      exact (isKRGraph_iff_finset (by omega : 1 ≤ k)).mp hG |>.2 R (by omega) hR_col
    have hcast : (extremalEdgeCritCount k n : ℝ) ≤ (R.card : ℝ) := by
      exact_mod_cast hR_gt.le
    exact hcast.trans (hR_card.trans_eq hdiv_eq)
  · have hz : extremalEdgeCritCount k n = 0 := by omega
    rw [hz, Nat.cast_zero]
    exact div_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlog_pos.le c)

/-- **Sublinear upper bound on `f_k(n)`**: there exists an absolute constant `c > 0` such that
`f_k(n) = O(n / (log n) ^ c)` as `n → ∞` for every `k ≥ 4`. -/
theorem extremalEdgeCritCount_isBigO :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 4 ≤ k →
      (fun n : ℕ ↦ (extremalEdgeCritCount k n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) / (Real.log n) ^ c := by
  refine ⟨1 / SimpleGraph.conlonFoxConst, one_div_pos.mpr SimpleGraph.conlonFoxConst_pos,
    fun k hk ↦ ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, extremalEdgeCritCount_le_div_log_eventually hk]
    with n hn2 hle
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hrhs_nn : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ (1 / SimpleGraph.conlonFoxConst) :=
    div_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hlog_pos.le _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn, one_mul]
  exact hle

end UpperBound

end Papers.arxiv_2508_08703
