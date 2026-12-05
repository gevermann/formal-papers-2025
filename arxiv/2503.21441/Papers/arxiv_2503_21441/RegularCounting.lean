module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21441.Container
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Sparse Subgraphs in Regular Graphs

This module formalizes Section 5 (`sect:countingSparseSubgraphs`, `main.tex:826-879`) of Cameron
Seth, *A Tolerant Independent Set Tester* (`arXiv:2503.21441`):

* `Papers.arxiv_2503_21441.d_regular_isEpsFar`: every `d`-regular graph on `n` vertices is
  `ε`-far from having an independent set of size `⌊(1/2 + ε n / d + 1 / n) n⌋` (`main.tex:836-839`).
* `Papers.arxiv_2503_21441.counting_sparse_subgraphs_regular`: Theorem
  `thm:countingSparseSubgraphs` (`main.tex:269-273`, restated `main.tex:832-877`), upper-bounding
  the number of induced subgraphs of a `d`-regular graph of edge density at most `(1 / k) (d / n)`.
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section RegularFar

/-- Every `d`-regular graph (`d ≥ 1`) on `n` vertices is `ε`-far from having an independent set
of size `⌊(1/2 + ε n / d + 1 / n) n⌋` (`main.tex:836-839`). -/
theorem d_regular_isEpsFar {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (ε : ℝ) :
    IsEpsFar G
      (fun H ↦ HasRhoIndepSet H
        (1 / 2 + ε * (Fintype.card V : ℝ) / (d : ℝ) + 1 / (Fintype.card V : ℝ))) ε := by
  classical
  rw [isEpsFar_hasRhoIndepSet_iff]
  intro S hScard
  by_cases hn0 : Fintype.card V = 0
  · rw [hn0, Nat.cast_zero]
    simp
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  have hn_pos_r : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set n : ℝ := (Fintype.card V : ℝ)
  set ρ : ℝ := 1 / 2 + ε * n / (d : ℝ) + 1 / n
  have hS_gt : n / 2 + ε * n ^ 2 / (d : ℝ) < (S.card : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ρ * n)
    rw [← hScard] at hlt
    have hrew : ρ * n - 1 = n / 2 + ε * n ^ 2 / (d : ℝ) := by
      simp only [ρ]
      field_simp [hn_pos_r.ne', hd_pos_r.ne']
      ring
    linarith
  have hdeg_split : ∀ v ∈ S,
      G.degree v = G.inducedDeg S v + G.inducedDeg (Finset.univ \ S) v := by
    intro v _
    have hpart : G.neighborFinset v =
        (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ (Finset.univ \ S)) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ (Finset.univ \ S)) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right Finset.disjoint_sdiff
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have h1 : (G.neighborFinset v ∩ S).card = G.inducedDeg S v := by
      rw [inducedDeg_eq_card_filter]
      congr 1
      ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      tauto
    have h2 : (G.neighborFinset v ∩ (Finset.univ \ S)).card = G.inducedDeg (Finset.univ \ S) v := by
      rw [inducedDeg_eq_card_filter]
      congr 1
      ext u
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      tauto
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard, h1, h2]
  have hsum_S : S.card * d = 2 * inducedEdgeCount G S + #(G.interedges S (Finset.univ \ S)) := by
    have h1 : ∑ v ∈ S, G.degree v = S.card * d := by
      rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
    rw [← h1, Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, ← two_mul_inducedEdgeCount,
      ← card_interedges_eq_sum_inducedDeg]
  have hinter_le : #(G.interedges S (Finset.univ \ S)) ≤ (Fintype.card V - S.card) * d := by
    rw [card_interedges_comm, card_interedges_eq_sum_inducedDeg]
    calc
      ∑ u ∈ Finset.univ \ S, G.inducedDeg S u
          ≤ ∑ u ∈ Finset.univ \ S, G.degree u := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [inducedDeg_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw ↦ ?_
            exact (G.mem_neighborFinset u w).mpr (Finset.mem_filter.mp hw).2
      _ = (Finset.univ \ S).card * d := by
            rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card V - S.card) * d := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hS_le_n : S.card ≤ Fintype.card V := by
    have := Finset.card_le_card (Finset.subset_univ S)
    simpa only [Finset.card_univ] using this
  have hcast1 : (S.card : ℝ) * (d : ℝ) =
      2 * (inducedEdgeCount G S : ℝ) + (#(G.interedges S (Finset.univ \ S)) : ℝ) := by
    exact_mod_cast hsum_S
  have hcast2 : (#(G.interedges S (Finset.univ \ S)) : ℝ) ≤ (n - (S.card : ℝ)) * (d : ℝ) := by
    have h : (#(G.interedges S (Finset.univ \ S)) : ℝ) ≤ ((Fintype.card V - S.card) * d : ℕ) := by
      exact_mod_cast hinter_le
    rwa [Nat.cast_mul, Nat.cast_sub hS_le_n] at h
  have h2E : (2 * (S.card : ℝ) - n) * (d : ℝ) ≤ 2 * (inducedEdgeCount G S : ℝ) := by linarith
  have hmul : 2 * ε * n ^ 2 ≤ (2 * (S.card : ℝ) - n) * (d : ℝ) := by
    have hrew2 : 2 * ε * n ^ 2 / (d : ℝ) = 2 * (ε * n ^ 2 / (d : ℝ)) := by ring
    have h1 : 2 * ε * n ^ 2 / (d : ℝ) ≤ 2 * (S.card : ℝ) - n := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hd_pos_r.le
    rwa [div_mul_cancel₀ _ hd_pos_r.ne'] at h2
  linarith

end RegularFar

section CountingUpperBound

private theorem choose_le_pow_counting (n j : ℕ) : n.choose j ≤ n ^ j := by
  have h1 : j.factorial * n.choose j = n.descFactorial j :=
    (Nat.descFactorial_eq_factorial_mul_choose n j).symm
  have h2 : n.descFactorial j ≤ n ^ j := Nat.descFactorial_le_pow n j
  have h3 : n.choose j ≤ j.factorial * n.choose j :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
  exact h3.trans (h1 ▸ h2)

/-- Number of subsets of a finite type `V` of size at most `B` is at most `(B + 1) * n ^ B`. -/
private theorem card_filter_card_le_bound {V : Type*} [Fintype V] (B : ℕ)
    (hn : 1 ≤ Fintype.card V) :
    #((Finset.univ : Finset (Finset V)).filter fun T ↦ T.card ≤ B) ≤
      (B + 1) * (Fintype.card V) ^ B := by
  classical
  have hsplit :
      #((Finset.univ : Finset (Finset V)).filter fun T ↦ T.card ≤ B) =
        ∑ j ∈ Finset.range (B + 1), (Fintype.card V).choose j := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun T : Finset V ↦ T.card) (t := Finset.range (B + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have heq : ((Finset.univ : Finset (Finset V)).filter fun T ↦ T.card ≤ B).filter
          (fun T ↦ T.card = j) = (Finset.univ : Finset V).powersetCard j := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjB, h⟩⟩
      rw [← Finset.card_eq_sum_ones, heq, Finset.card_powersetCard, Finset.card_univ]
    · intro T hT
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  rw [hsplit]
  calc
    ∑ j ∈ Finset.range (B + 1), (Fintype.card V).choose j
        ≤ ∑ _j ∈ Finset.range (B + 1), (Fintype.card V) ^ B := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (choose_le_pow_counting _ j).trans (Nat.pow_le_pow_right hn hjB)
    _ = (B + 1) * (Fintype.card V) ^ B := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Number of fingerprints in `ℱ` of sequence length `f` (on `V` with `|V| = n ≥ 1`) is at most
`(2 n) ^ (f + 2)` (`main.tex:856`). -/
private theorem card_filter_len_le {V : Type*} [Fintype V]
    (ℱ : Finset (Fingerprint V)) (hℱ : ∀ fp ∈ ℱ, fp.IsOn Finset.univ)
    {f : ℕ} (hn1 : 1 ≤ Fintype.card V) (hf_le_n : f ≤ Fintype.card V) :
    #(ℱ.filter fun fp ↦ fp.seq.length = f) ≤ (2 * Fintype.card V) ^ (f + 2) := by
  classical
  let fiber := ℱ.filter fun fp ↦ fp.seq.length = f
  let T := (Fin f → V × StepOp) × Option (Fin f × V)
  let encode : {fp : Fingerprint V // fp ∈ fiber} → T := fun ⟨fp, hfp⟩ ↦
    have hfp' := Finset.mem_filter.mp hfp
    have hlen : fp.seq.length = f := hfp'.2
    have hon : fp.IsOn Finset.univ := hℱ fp hfp'.1
    let hseq : Fin f → V × StepOp := fun i ↦ fp.seq[i.val]'(hlen ▸ i.2)
    let hrev : Option (Fin f × V) :=
      match hr : fp.rev with
      | none => none
      | some (idx, v) =>
        have hidx_lt : idx < f := hlen ▸ hon.rev_lt_length (Option.mem_def.mpr hr)
        some (⟨idx, hidx_lt⟩, v)
    (hseq, hrev)
  have hinj : Function.Injective encode := by
    rintro ⟨fp₁, hfp₁⟩ ⟨fp₂, hfp₂⟩ heq
    apply Subtype.ext
    have hlen₁ : fp₁.seq.length = f := (Finset.mem_filter.mp hfp₁).2
    have hlen₂ : fp₂.seq.length = f := (Finset.mem_filter.mp hfp₂).2
    have h1 : (encode ⟨fp₁, hfp₁⟩).1 = (encode ⟨fp₂, hfp₂⟩).1 := congrArg Prod.fst heq
    have h2 : (encode ⟨fp₁, hfp₁⟩).2 = (encode ⟨fp₂, hfp₂⟩).2 := congrArg Prod.snd heq
    apply Fingerprint.ext
    · apply List.ext_getElem (hlen₁.trans hlen₂.symm)
      intro i hi₁ hi₂
      exact congrFun h1 ⟨i, hlen₁ ▸ hi₁⟩
    · dsimp only [encode] at h2
      split at h2 <;> rename_i hr₁ <;> split at h2 <;> rename_i hr₂
      · rw [hr₁, hr₂]
      · exact nomatch h2
      · exact nomatch h2
      · injection h2 with hpair
        have hidx := congrArg (fun p ↦ p.1.1) hpair
        have hv := congrArg Prod.snd hpair
        dsimp only at hidx hv
        rw [hr₁, hr₂, hidx, hv]
  have hle := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe fiber] at hle
  have hcardT : Fintype.card T = (2 * Fintype.card V) ^ f * (f * Fintype.card V + 1) := by
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      card_stepOp]
    ring
  rw [hcardT] at hle
  refine hle.trans ?_
  have hfn : f * Fintype.card V + 1 ≤ (2 * Fintype.card V) ^ 2 := by
    have h1 : f * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_right _ hf_le_n
    have h2 : 1 ≤ Fintype.card V * Fintype.card V := Nat.mul_pos hn1 hn1
    nlinarith
  calc
    (2 * Fintype.card V) ^ f * (f * Fintype.card V + 1)
        ≤ (2 * Fintype.card V) ^ f * (2 * Fintype.card V) ^ 2 :=
          Nat.mul_le_mul_left _ hfn
    _ = (2 * Fintype.card V) ^ (f + 2) := (Nat.pow_add _ _ _).symm

/-- Parameter setup for `counting_sparse_subgraphs_regular` in the non-trivial regime
`2^20 * log₂³(n) < d ≤ n` and `k ≥ (2^16)³ * log₂⁹(n)` (`main.tex:843-845`). -/
private theorem counting_regular_params {n d k : ℝ}
    (hd_pos : 0 < d) (hd_le_n : d ≤ n) (h2n : (2 : ℝ) ≤ n)
    (hk : ((2 : ℝ) ^ (16 : ℕ)) ^ 3 * (Real.logb 2 n) ^ 9 ≤ k)
    (hd_big : (2 : ℝ) ^ (20 : ℕ) * (Real.logb 2 n) ^ 3 < d) :
    let Ln := Real.logb 2 n
    let c₁ : ℝ := 4096
    let ε : ℝ := if k < d ^ 3 then c₁ * d * Ln ^ 3 / (k ^ ((1 : ℝ) / 3) * n) else c₁ * Ln ^ 3 / n
    let ρ : ℝ := 1 / 2 + ε * n / d + 1 / n
    let ℓ : ℝ := 2 * ε * k * n / d
    0 < ε ∧ c₁ * Ln ^ 3 ≤ ε * n ∧
      ε * n / d ≤ c₁ * Ln ^ 3 / d + c₁ * Ln ^ 3 / k ^ ((1 : ℝ) / 3) ∧
      0 < ρ ∧ ρ ≤ 1 ∧ ε < ρ ^ 2 / 2 ∧
      64 * k ^ ((1 : ℝ) / 3) ≤ Real.sqrt ℓ ∧
      1024 * (Real.logb 2 (1 / ε)) ^ 4 ≤ ℓ ∧
      Real.logb 2 (8 * ρ / ε) ≤ 4 * Ln := by
  intro Ln c₁ ε ρ ℓ
  set t : ℝ := k ^ ((1 : ℝ) / 3)
  have hn_pos : 0 < n := by linarith
  have hLn_ge1 : 1 ≤ Ln := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2n
  have hLn_pos : 0 < Ln := by linarith
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hk_pos _
  have hk_eq : k = t ^ 3 := by
    simp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    norm_num
  have ht_ge : (2 : ℝ) ^ (16 : ℕ) * Ln ^ 3 ≤ t := by
    by_contra hlt
    push Not at hlt
    have hcube : t ^ 3 < ((2 : ℝ) ^ (16 : ℕ) * Ln ^ 3) ^ 3 :=
      pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
    have hrhs : ((2 : ℝ) ^ (16 : ℕ) * Ln ^ 3) ^ 3 = ((2 : ℝ) ^ (16 : ℕ)) ^ 3 * Ln ^ 9 := by ring
    linarith [hk_eq]
  have hn_gt_big : (2 : ℝ) ^ (20 : ℕ) < n := by
    have hLn3 : 1 ≤ Ln ^ 3 := one_le_pow₀ hLn_ge1
    have h1 : (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (20 : ℕ) * Ln ^ 3 :=
      le_mul_of_one_le_right (by positivity) hLn3
    linarith
  have hε_pos : 0 < ε := by
    simp only [ε]; split_ifs <;> positivity
  have hεn_lb : c₁ * Ln ^ 3 ≤ ε * n := by
    simp only [ε]
    split_ifs with hkd
    · have ht_lt_d : t < d := by
        by_contra hge
        push Not at hge
        have : d ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hd_pos.le hge 3
        linarith [hk_eq]
      have hrew : c₁ * d * Ln ^ 3 / (t * n) * n = (c₁ * Ln ^ 3) * (d / t) := by
        field_simp [ht_pos.ne', hn_pos.ne']
      rw [hrew]
      have hge1 : 1 ≤ d / t := (one_le_div ht_pos).mpr ht_lt_d.le
      exact le_mul_of_one_le_right (by positivity) hge1
    · field_simp [hn_pos.ne']
      exact le_rfl
  have hεn_div_d_ub : ε * n / d ≤ 1 / 16 := by
    simp only [ε]
    split_ifs with hkd
    · have hrew : c₁ * d * Ln ^ 3 / (t * n) * n / d = c₁ * Ln ^ 3 / t := by
        field_simp [hd_pos.ne', ht_pos.ne', hn_pos.ne']
      rw [hrew, div_le_div_iff₀ ht_pos (by norm_num)]
      have h16 : c₁ * 16 ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num [c₁]
      nlinarith only [h16, ht_ge, show (0 : ℝ) < Ln ^ 3 by positivity]
    · have hrew : c₁ * Ln ^ 3 / n * n / d = c₁ * Ln ^ 3 / d := by
        field_simp [hn_pos.ne']
      rw [hrew, div_le_div_iff₀ hd_pos (by norm_num)]
      have h16 : c₁ * 16 ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num [c₁]
      nlinarith only [h16, hd_big, show (0 : ℝ) < Ln ^ 3 by positivity]
  have hεn_div_d_rate : ε * n / d ≤ c₁ * Ln ^ 3 / d + c₁ * Ln ^ 3 / t := by
    simp only [ε]
    split_ifs with hkd
    · have hrew : c₁ * d * Ln ^ 3 / (t * n) * n / d = c₁ * Ln ^ 3 / t := by
        field_simp [hd_pos.ne', ht_pos.ne', hn_pos.ne']
      rw [hrew]
      have : 0 ≤ c₁ * Ln ^ 3 / d := by positivity
      linarith
    · have hrew : c₁ * Ln ^ 3 / n * n / d = c₁ * Ln ^ 3 / d := by
        field_simp [hn_pos.ne']
      rw [hrew]
      have : 0 ≤ c₁ * Ln ^ 3 / t := by positivity
      linarith
  have hℓ_lb : 2 * c₁ * t ^ 2 * Ln ^ 3 ≤ ℓ := by
    simp only [ℓ, ε]
    split_ifs with hkd
    · have hrew : 2 * (c₁ * d * Ln ^ 3 / (t * n)) * k * n / d = 2 * c₁ * t ^ 2 * Ln ^ 3 := by
        rw [hk_eq]
        field_simp [hd_pos.ne', ht_pos.ne', hn_pos.ne']
      exact hrew.ge
    · push Not at hkd
      have hd_le_t : d ≤ t := by
        by_contra hlt
        push Not at hlt
        have : t ^ 3 < d ^ 3 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
        linarith [hk_eq]
      have hrew : 2 * (c₁ * Ln ^ 3 / n) * k * n / d = 2 * c₁ * (k / d) * Ln ^ 3 := by
        field_simp [hn_pos.ne', hd_pos.ne']
      rw [hrew]
      have hkd_ge : t ^ 2 ≤ k / d := by
        rw [le_div_iff₀ hd_pos, hk_eq]
        have hsq : 0 ≤ t ^ 2 := sq_nonneg t
        calc
          t ^ 2 * d ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left hd_le_t hsq
          _ = t ^ 3 := by ring
      have hfac : 0 ≤ 2 * c₁ * Ln ^ 3 := by positivity
      calc
        2 * c₁ * t ^ 2 * Ln ^ 3 = (2 * c₁ * Ln ^ 3) * t ^ 2 := by ring
        _ ≤ (2 * c₁ * Ln ^ 3) * (k / d) := mul_le_mul_of_nonneg_left hkd_ge hfac
        _ = 2 * c₁ * (k / d) * Ln ^ 3 := by ring
  have hρ_gt_half : (1 / 2 : ℝ) < ρ := by
    simp only [ρ]
    have : 0 < ε * n / d + 1 / n := by positivity
    linarith
  have hρ_pos : 0 < ρ := by linarith
  have hρ_le1 : ρ ≤ 1 := by
    have h1n : 1 / n ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
    simp only [ρ]; linarith
  have hερ : ε < ρ ^ 2 / 2 := by
    have hε_le : ε ≤ 1 / 16 := by
      have h1 : ε = (ε * n / d) * (d / n) := by field_simp [hd_pos.ne', hn_pos.ne']
      have hdn : d / n ≤ 1 := (div_le_one hn_pos).mpr hd_le_n
      rw [h1]
      exact (mul_le_of_le_one_right (by positivity) hdn).trans hεn_div_d_ub
    nlinarith only [hρ_gt_half, hε_le]
  have hinv_ε_le_n : 1 / ε ≤ n := by
    rw [div_le_iff₀ hε_pos]
    have h1 : (1 : ℝ) ≤ c₁ * Ln ^ 3 := by
      have : 1 ≤ Ln ^ 3 := one_le_pow₀ hLn_ge1
      nlinarith only [this, show (1 : ℝ) ≤ c₁ by norm_num [c₁]]
    linarith
  have hlog_inv_ε : Real.logb 2 (1 / ε) ≤ Ln :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_ε_le_n
  have hsqrtℓ_lb : 64 * t ≤ Real.sqrt ℓ := by
    have hsq : (64 * t) ^ 2 ≤ ℓ := by
      have hLn3 : 1 ≤ Ln ^ 3 := one_le_pow₀ hLn_ge1
      have h2 : (4096 : ℝ) ≤ 2 * c₁ * Ln ^ 3 := by
        nlinarith only [hLn3, show c₁ = 4096 by rfl]
      have h1 : 4096 * t ^ 2 ≤ 2 * c₁ * t ^ 2 * Ln ^ 3 := by
        calc
          4096 * t ^ 2 ≤ (2 * c₁ * Ln ^ 3) * t ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
          _ = 2 * c₁ * t ^ 2 * Ln ^ 3 := by ring
      have hrew : (64 * t) ^ 2 = 4096 * t ^ 2 := by ring
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 * t)]
    exact Real.sqrt_le_sqrt hsq
  have hℓ_ge : 1024 * (Real.logb 2 (1 / ε)) ^ 4 ≤ ℓ := by
    have hlog_pos : 0 ≤ Real.logb 2 (1 / ε) := by
      apply Real.logb_nonneg (by norm_num)
      rw [one_le_div hε_pos]
      nlinarith only [hρ_pos, hρ_le1, hερ]
    have hpow4 : (Real.logb 2 (1 / ε)) ^ 4 ≤ Ln ^ 4 :=
      pow_le_pow_left₀ hlog_pos hlog_inv_ε 4
    have ht_sq : ((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6 ≤ t ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) ht_ge 2
      have hrew : ((2 : ℝ) ^ (16 : ℕ) * Ln ^ 3) ^ 2 = ((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6 := by ring
      linarith
    have hLn4_le : Ln ^ 4 ≤ Ln ^ 9 := by
      have h5 : 1 ≤ Ln ^ 5 := one_le_pow₀ hLn_ge1
      calc
        Ln ^ 4 = Ln ^ 4 * 1 := (mul_one _).symm
        _ ≤ Ln ^ 4 * Ln ^ 5 := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = Ln ^ 9 := by ring
    have h1 : 1024 * Ln ^ 4 ≤ 2 * c₁ * (((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6) * Ln ^ 3 := by
      have hrew : 2 * c₁ * (((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6) * Ln ^ 3 =
          (2 * c₁ * ((2 : ℝ) ^ (16 : ℕ)) ^ 2) * Ln ^ 9 := by ring
      rw [hrew]
      have hconst : (1024 : ℝ) ≤ 2 * c₁ * ((2 : ℝ) ^ (16 : ℕ)) ^ 2 := by norm_num [c₁]
      exact mul_le_mul hconst hLn4_le (by positivity) (by positivity)
    have h2 : 2 * c₁ * (((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6) * Ln ^ 3 ≤
        2 * c₁ * t ^ 2 * Ln ^ 3 := by
      have hfac : 0 ≤ 2 * c₁ * Ln ^ 3 := by positivity
      calc
        2 * c₁ * (((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6) * Ln ^ 3
            = (2 * c₁ * Ln ^ 3) * (((2 : ℝ) ^ (16 : ℕ)) ^ 2 * Ln ^ 6) := by ring
        _ ≤ (2 * c₁ * Ln ^ 3) * t ^ 2 := mul_le_mul_of_nonneg_left ht_sq hfac
        _ = 2 * c₁ * t ^ 2 * Ln ^ 3 := by ring
    linarith
  have hL_le : Real.logb 2 (8 * ρ / ε) ≤ 4 * Ln := by
    have harg : 8 * ρ / ε ≤ (2 : ℝ) ^ (3 : ℕ) * n := by
      have h1 : 8 * ρ / ε ≤ 8 * (1 / ε) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hε_pos.le
      have h2 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      linarith [mul_le_mul_of_nonneg_left hinv_ε_le_n (by norm_num : (0 : ℝ) ≤ 8)]
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) harg
    rw [Real.logb_mul (by norm_num) hn_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hle
    linarith
  exact ⟨hε_pos, hεn_lb, hεn_div_d_rate, hρ_pos, hρ_le1, hερ, hsqrtℓ_lb, hℓ_ge, hL_le⟩

/-- Container-family sum bound for `counting_sparse_subgraphs_regular`: given a container family
`ℱ` from `graph_container_lemma`, `∑_{fp ∈ ℱ} 2^|C(fp)| ≤ 2^(Ln + n / 2 + ε n² / d + 1)`. -/
private theorem counting_regular_container_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {ε ρ : ℝ}
    (hn_pos_nat : 0 < Fintype.card V) (hd_pos : (0 : ℝ) < (d : ℝ))
    (hε_pos : 0 < ε) (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1) (hερ : ε < ρ ^ 2 / 2)
    (hLn_ge1 : 1 ≤ Real.logb 2 (Fintype.card V : ℝ))
    (hεn_lb : 4096 * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 ≤ ε * (Fintype.card V : ℝ))
    (hρ_eq : ρ = 1 / 2 + ε * (Fintype.card V : ℝ) / (d : ℝ) + 1 / (Fintype.card V : ℝ))
    (hL_le : Real.logb 2 (8 * ρ / ε) ≤ 4 * Real.logb 2 (Fintype.card V : ℝ))
    (ℱ : Finset (Fingerprint V))
    (hℱ_on : ∀ fp ∈ ℱ, fp.IsOn Finset.univ ∧ 1 ≤ fp.seq.length)
    (hℱ_props : ∀ fp ∈ ℱ,
      let α : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * (Fintype.card V : ℝ))
      ε / (2 * ρ ^ 2) ≤ α ∧ α ≤ 1 ∧
      ((containerGen G fp).card : ℝ) = (1 - α) * (ρ * (Fintype.card V : ℝ)) ∧
      (fp.seq.length : ℝ) ≤ (32 * α * ρ ^ 2 * (Real.logb 2 (8 * ρ / ε)) ^ 2) / ε) :
    let n : ℝ := (Fintype.card V : ℝ)
    let Ln : ℝ := Real.logb 2 n
    ∑ fp ∈ ℱ, (2 : ℝ) ^ (containerGen G fp).card ≤
      (2 : ℝ) ^ (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1) := by
  classical
  intro n Ln
  have hn_pos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast hn_pos_nat
  have hLn_pos : 0 < Ln := by linarith
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  have hL_nn : 0 ≤ L := by
    have := four_le_logb_eight_rho_div_eps hε_pos hρ_pos hρ_le1 hερ.le
    linarith
  have hL2 : L ^ 2 ≤ 16 * Ln ^ 2 := by nlinarith only [hL_nn, hL_le, hLn_pos]
  set fMax : ℕ := ⌊512 * ρ ^ 2 * Ln ^ 2 / ε⌋₊
  have hfMax_le_n : fMax ≤ Fintype.card V := by
    have h1 : (fMax : ℝ) ≤ 512 * ρ ^ 2 * Ln ^ 2 / ε := Nat.floor_le (by positivity)
    have h2 : 512 * ρ ^ 2 * Ln ^ 2 / ε ≤ n := by
      rw [div_le_iff₀ hε_pos]
      have hLn2 : Ln ^ 2 ≤ Ln ^ 3 := by
        have := mul_le_mul_of_nonneg_left hLn_ge1 (sq_nonneg Ln)
        linarith [show Ln ^ 2 * Ln = Ln ^ 3 by ring]
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ_le1]
      have h3 : 512 * ρ ^ 2 * Ln ^ 2 ≤ 4096 * Ln ^ 3 := by
        have h3a : 512 * ρ ^ 2 ≤ 4096 := by linarith
        exact mul_le_mul h3a hLn2 (sq_nonneg Ln) (by norm_num)
      linarith
    have hle : (fMax : ℝ) ≤ (Fintype.card V : ℝ) := h1.trans h2
    exact_mod_cast hle
  have hlen_le_fMax : ∀ fp ∈ ℱ, fp.seq.length ≤ fMax := by
    intro fp hfp
    have hprops := hℱ_props fp hfp
    have hα_nn : 0 ≤ 1 - ((containerGen G fp).card : ℝ) / (ρ * n) :=
      le_trans (by positivity) hprops.1
    have hα_le1 : 1 - ((containerGen G fp).card : ℝ) / (ρ * n) ≤ 1 := hprops.2.1
    have h1 : (fp.seq.length : ℝ) ≤ 512 * ρ ^ 2 * Ln ^ 2 / ε := by
      refine hprops.2.2.2.trans (div_le_div_of_nonneg_right ?_ hε_pos.le)
      have h2 : 32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * L ^ 2 ≤ 512 * Ln ^ 2 := by
        have h2a : 32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) ≤ 32 := by linarith
        calc
          32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * L ^ 2
              ≤ 32 * (16 * Ln ^ 2) := mul_le_mul h2a hL2 (sq_nonneg L) (by norm_num)
          _ = 512 * Ln ^ 2 := by ring
      calc
        32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * ρ ^ 2 * L ^ 2
            = (32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * L ^ 2) * ρ ^ 2 := by ring
        _ ≤ (512 * Ln ^ 2) * ρ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ρ)
        _ = 512 * ρ ^ 2 * Ln ^ 2 := by ring
    exact Nat.le_floor h1
  have hfib :
      ∑ fp ∈ ℱ, (2 : ℝ) ^ (containerGen G fp).card =
        ∑ f ∈ Finset.Icc 1 fMax,
          ∑ fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f), (2 : ℝ) ^ (containerGen G fp).card := by
    symm
    refine Finset.sum_fiberwise_of_maps_to
      (s := ℱ) (t := Finset.Icc 1 fMax) (g := fun fp ↦ fp.seq.length)
      (f := fun fp ↦ (2 : ℝ) ^ (containerGen G fp).card) ?_
    intro fp hfp
    exact Finset.mem_Icc.mpr ⟨(hℱ_on fp hfp).2, hlen_le_fMax fp hfp⟩
  rw [hfib]
  have hper_f : ∀ f ∈ Finset.Icc 1 fMax,
      ∑ fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f), (2 : ℝ) ^ (containerGen G fp).card ≤
        (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1) := by
    intro f hf
    rcases Finset.mem_Icc.mp hf with ⟨hf1, hffMax⟩
    have hC_bound : ∀ fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f),
        ((containerGen G fp).card : ℝ) ≤
          n / 2 + ε * n ^ 2 / (d : ℝ) + 1 - 8 * (f : ℝ) * Ln := by
      intro fp hfp
      rcases Finset.mem_filter.mp hfp with ⟨hfpℱ, hflen⟩
      have hprops := hℱ_props fp hfpℱ
      set α : ℝ := 1 - ((containerGen G fp).card : ℝ) / (ρ * n)
      have hα_nn : 0 ≤ α := le_trans (by positivity) hprops.1
      have hlen_le : (f : ℝ) ≤ 512 * α * ρ ^ 2 * Ln ^ 2 / ε := by
        have h1 : (f : ℝ) ≤ 32 * α * ρ ^ 2 * L ^ 2 / ε := by
          rw [← hflen]; exact hprops.2.2.2
        refine h1.trans (div_le_div_of_nonneg_right ?_ hε_pos.le)
        have hfac : 0 ≤ 32 * α * ρ ^ 2 := by positivity
        calc
          32 * α * ρ ^ 2 * L ^ 2 ≤ 32 * α * ρ ^ 2 * (16 * Ln ^ 2) :=
            mul_le_mul_of_nonneg_left hL2 hfac
          _ = 512 * α * ρ ^ 2 * Ln ^ 2 := by ring
      have hαρn : (ε * (f : ℝ) * n) / (512 * Ln ^ 2) ≤ α * (ρ * n) := by
        have h1 : (f : ℝ) * ε ≤ 512 * α * ρ ^ 2 * Ln ^ 2 := (le_div_iff₀ hε_pos).mp hlen_le
        have h2 : (f : ℝ) * ε * n ≤ (512 * Ln ^ 2) * (α * (ρ * n)) := by
          have h3 : 512 * α * ρ ^ 2 * Ln ^ 2 * n ≤ (512 * Ln ^ 2) * (α * (ρ * n)) := by
            have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_pos, hρ_le1]
            have hfac : 0 ≤ 512 * α * Ln ^ 2 * n := by positivity
            calc
              512 * α * ρ ^ 2 * Ln ^ 2 * n = (512 * α * Ln ^ 2 * n) * ρ ^ 2 := by ring
              _ ≤ (512 * α * Ln ^ 2 * n) * ρ := mul_le_mul_of_nonneg_left hρ2 hfac
              _ = (512 * Ln ^ 2) * (α * (ρ * n)) := by ring
          have h4 := mul_le_mul_of_nonneg_right h1 hn_pos.le
          linarith
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h8fLn : 8 * (f : ℝ) * Ln ≤ (ε * (f : ℝ) * n) / (512 * Ln ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hεn_lb (Nat.cast_nonneg (α := ℝ) f)
        linarith [show 8 * (f : ℝ) * Ln * (512 * Ln ^ 2) = 4096 * Ln ^ 3 * (f : ℝ) by ring,
          show ε * (f : ℝ) * n = ε * n * (f : ℝ) by ring]
      have hρn_eq : ρ * n = n / 2 + ε * n ^ 2 / (d : ℝ) + 1 := by
        rw [hρ_eq]
        field_simp [hn_pos.ne', hd_pos.ne']
        ring
      have hCeq : ((containerGen G fp).card : ℝ) = ρ * n - α * (ρ * n) := by
        have := hprops.2.2.1
        linarith
      linarith
    have hsum_step :
        ∑ fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f), (2 : ℝ) ^ (containerGen G fp).card ≤
          (#(ℱ.filter fun fp ↦ fp.seq.length = f) : ℝ) *
            (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1 - 8 * (f : ℝ) * Ln) := by
      calc
        ∑ fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f), (2 : ℝ) ^ (containerGen G fp).card
            ≤ ∑ _fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f),
                (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1 - 8 * (f : ℝ) * Ln) := by
              refine Finset.sum_le_sum fun fp hfp ↦ ?_
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hC_bound fp hfp)
        _ = (#(ℱ.filter fun fp ↦ fp.seq.length = f) : ℝ) *
              (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1 - 8 * (f : ℝ) * Ln) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    refine hsum_step.trans ?_
    have hcnt_le := card_filter_len_le ℱ (fun fp hfp ↦ (hℱ_on fp hfp).1) hn_pos_nat
      (hffMax.trans hfMax_le_n)
    have hcnt_r : (#(ℱ.filter fun fp ↦ fp.seq.length = f) : ℝ) ≤ (2 * n) ^ (f + 2) := by
      change (#(ℱ.filter fun fp ↦ fp.seq.length = f) : ℝ) ≤ (2 * (Fintype.card V : ℝ)) ^ (f + 2)
      exact_mod_cast hcnt_le
    have h2n_eq : (2 * n) ^ (f + 2) = (2 : ℝ) ^ (((f : ℝ) + 2) * (Ln + 1)) := by
      have h2n : 2 * n = (2 : ℝ) ^ (Ln + 1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos, mul_comm]
      rw [h2n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hmul := mul_le_mul_of_nonneg_right (h2n_eq ▸ hcnt_r)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (n / 2 + ε * n ^ 2 / (d : ℝ) + 1 - 8 * (f : ℝ) * Ln))
    refine hmul.trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hf1_r : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf1
    have h6 : ((f : ℝ) + 2) * (Ln + 1) ≤ 8 * (f : ℝ) * Ln := by nlinarith only [hf1_r, hLn_ge1]
    linarith
  calc
    ∑ f ∈ Finset.Icc 1 fMax,
        ∑ fp ∈ ℱ.filter (fun fp ↦ fp.seq.length = f), (2 : ℝ) ^ (containerGen G fp).card
        ≤ ∑ _f ∈ Finset.Icc 1 fMax, (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1) :=
          Finset.sum_le_sum hper_f
    _ = (fMax : ℝ) * (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : fMax + 1 - 1 = fMax := by omega
          rw [this]
    _ ≤ (2 : ℝ) ^ Ln * (2 : ℝ) ^ (n / 2 + ε * n ^ 2 / (d : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
          change (fMax : ℝ) ≤ (Fintype.card V : ℝ)
          exact_mod_cast hfMax_le_n
    _ = (2 : ℝ) ^ (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring

/-- **Theorem `thm:countingSparseSubgraphs` (Counting Sparse Subgraphs in Regular Graphs,
`main.tex:269-273`, `832-877`)**:
There exist absolute constants `c > 0` and `C > 0` such that for any `d`-regular graph `G`
(`d ≥ 1`) on `n` vertices and any `k ≥ c log₂⁹(n)`, the number of vertex subsets `J ⊆ V` whose
induced subgraph `G[J]` has edge density at most `(1 / k) (d / n)` is at most
`2 ^ ((n / 2) * (1 + C log₂³(n) / d + C log₂³(n) / k^(1/3)))`. -/
theorem counting_sparse_subgraphs_regular :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ),
        1 ≤ d → G.IsRegularOfDegree d →
        ∀ k : ℝ, c * (Real.logb 2 (Fintype.card V : ℝ)) ^ 9 ≤ k →
          (Nat.card {J : Finset V //
            subgraphEdgeDensity G J ≤ (1 / k) * ((d : ℝ) / (Fintype.card V : ℝ))} : ℝ) ≤
            (2 : ℝ) ^ (((Fintype.card V : ℝ) / 2) *
              (1 + C * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 / (d : ℝ) +
                C * (Real.logb 2 (Fintype.card V : ℝ)) ^ 3 / k ^ ((1 : ℝ) / 3))) := by
  refine ⟨((2 : ℝ) ^ (16 : ℕ)) ^ 3, by positivity, (2 : ℝ) ^ (20 : ℕ), by positivity, ?_⟩
  intro V _ G _ d hd hreg k hk
  by_cases hn0 : Fintype.card V = 0
  · classical
    set n : ℝ := (Fintype.card V : ℝ)
    let sparse : Finset (Finset V) :=
      (Finset.univ : Finset (Finset V)).filter fun J ↦
        subgraphEdgeDensity G J ≤ (1 / k) * ((d : ℝ) / n)
    have hcard_eq :
        (Nat.card {J : Finset V //
          subgraphEdgeDensity G J ≤ (1 / k) * ((d : ℝ) / n)} : ℝ) = (sparse.card : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq]
    have hsp_le : sparse.card ≤ 1 := by
      have h1 := Finset.card_le_card (Finset.subset_univ sparse)
      rw [Finset.card_univ, Fintype.card_finset, hn0, pow_zero] at h1
      exact h1
    have hn_r : n = 0 := by simp [n, hn0]
    rw [hn_r, zero_div, zero_mul, Real.rpow_zero]
    exact_mod_cast hsp_le
  have hn_pos_nat : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  have hv₀ : Nonempty V := Fintype.card_pos_iff.mp hn_pos_nat
  have hd_lt_n : d < Fintype.card V := by
    rcases hv₀ with ⟨v₀⟩
    rw [← hreg v₀, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hlt : (G.neighborFinset v₀).card < (Finset.univ : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦
        G.notMem_neighborFinset_self v₀ (h ▸ Finset.mem_univ v₀))
    simpa only [Finset.card_univ] using hlt
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set Ln : ℝ := Real.logb 2 n
  set C : ℝ := (2 : ℝ) ^ (20 : ℕ)
  let sparse : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun J ↦
      subgraphEdgeDensity G J ≤ (1 / k) * ((d : ℝ) / n)
  have hcard_eq :
      (Nat.card {J : Finset V //
        subgraphEdgeDensity G J ≤ (1 / k) * ((d : ℝ) / n)} : ℝ) = (sparse.card : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  have hn_ge2 : 2 ≤ Fintype.card V := by omega
  have hn_pos : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast hn_pos_nat
  have h2n : (2 : ℝ) ≤ n := by
    change (2 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hn_ge2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le_n : (d : ℝ) ≤ n := by
    change (d : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hd_lt_n.le
  have hLn_ge1 : 1 ≤ Ln := by
    calc
      (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2n
  have hLn_pos : 0 < Ln := by linarith
  have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hk3_pos : 0 < k ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hk_pos _
  -- Trivial regime `d ≤ C * Ln³`: RHS ≥ 2^n ≥ |Finset V|
  by_cases hd_small : (d : ℝ) ≤ C * Ln ^ 3
  · have hsp_le : (sparse.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : sparse.card ≤ 2 ^ Fintype.card V := by
        have h := Finset.card_le_card (Finset.subset_univ sparse)
        rwa [Finset.card_univ, Fintype.card_finset] at h
      have hcast : (sparse.card : ℝ) ≤ ((2 : ℝ) ^ Fintype.card V) := by exact_mod_cast h1
      rwa [← Real.rpow_natCast] at hcast
    refine hsp_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hge1 : 1 ≤ C * Ln ^ 3 / (d : ℝ) := (one_le_div hd_pos).mpr hd_small
    have hnn : 0 ≤ C * Ln ^ 3 / k ^ ((1 : ℝ) / 3) := by positivity
    nlinarith only [hge1, hnn, hn_pos]
  push Not at hd_small
  have hn_gt_big : (2 : ℝ) ^ (20 : ℕ) < n := by
    have hLn3 : 1 ≤ Ln ^ 3 := one_le_pow₀ hLn_ge1
    have h1 : C ≤ C * Ln ^ 3 := le_mul_of_one_le_right (by positivity) hLn3
    linarith
  have hk3_ge : (2 : ℝ) ^ (16 : ℕ) * Ln ^ 3 ≤ k ^ ((1 : ℝ) / 3) := by
    by_contra hlt
    push Not at hlt
    have hcube : (k ^ ((1 : ℝ) / 3)) ^ 3 < ((2 : ℝ) ^ (16 : ℕ) * Ln ^ 3) ^ 3 :=
      pow_lt_pow_left₀ hlt hk3_pos.le (by norm_num)
    have hcub_eq : (k ^ ((1 : ℝ) / 3)) ^ 3 = k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have hrhs : ((2 : ℝ) ^ (16 : ℕ) * Ln ^ 3) ^ 3 = ((2 : ℝ) ^ (16 : ℕ)) ^ 3 * Ln ^ 9 := by ring
    linarith
  set c₁ : ℝ := 4096
  set ε : ℝ := if k < (d : ℝ) ^ 3 then c₁ * (d : ℝ) * Ln ^ 3 / (k ^ ((1 : ℝ) / 3) * n)
    else c₁ * Ln ^ 3 / n
  set ρ : ℝ := 1 / 2 + ε * n / (d : ℝ) + 1 / n
  set ℓ : ℝ := 2 * ε * k * n / (d : ℝ)
  set L : ℝ := Real.logb 2 (8 * ρ / ε)
  obtain ⟨hε_pos, hεn_lb, hεn_div_d_rate, hρ_pos, hρ_le1, hερ, hsqrtℓ_lb, hℓ_ge, hL_le⟩ :=
    counting_regular_params hd_pos hd_le_n h2n hk hd_small
  change 0 < ε at hε_pos
  change c₁ * Ln ^ 3 ≤ ε * n at hεn_lb
  change ε * n / (d : ℝ) ≤
    c₁ * Ln ^ 3 / (d : ℝ) + c₁ * Ln ^ 3 / k ^ ((1 : ℝ) / 3) at hεn_div_d_rate
  change 0 < ρ at hρ_pos
  change ρ ≤ 1 at hρ_le1
  change ε < ρ ^ 2 / 2 at hερ
  change 64 * k ^ ((1 : ℝ) / 3) ≤ Real.sqrt ℓ at hsqrtℓ_lb
  change 1024 * (Real.logb 2 (1 / ε)) ^ 4 ≤ ℓ at hℓ_ge
  change L ≤ 4 * Ln at hL_le
  have hsqrtℓ_pos : 0 < Real.sqrt ℓ := lt_of_lt_of_le (by positivity) hsqrtℓ_lb
  have hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε := d_regular_isEpsFar hd hreg ε
  obtain ⟨ℱ, hℱ_on, hℱ_props, hℱ_cover⟩ :=
    graph_container_lemma hε_pos hρ_pos hρ_le1 hερ hℓ_ge hfar
  have hL_nn : 0 ≤ L := by
    have := four_le_logb_eight_rho_div_eps hε_pos hρ_pos hρ_le1 hερ.le
    linarith
  -- Cover `sparse \ {∅}` by `C(fp)` plus at most `B` outside vertices
  set B : ℕ := ⌊(512 * Ln ^ 2 / Real.sqrt ℓ) * n⌋₊
  have hB_le_real : (B : ℝ) ≤ (512 * Ln ^ 2 / Real.sqrt ℓ) * n := Nat.floor_le (by positivity)
  let smallOut : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun T ↦ T.card ≤ B
  let coverSet : Fingerprint V → Finset (Finset V) := fun fp ↦
    ((containerGen G fp).powerset ×ˢ smallOut).image fun p ↦ p.1 ∪ p.2
  have hcover_nonempty : sparse \ {∅} ⊆ ℱ.biUnion coverSet := by
    intro J hJ
    rcases Finset.mem_sdiff.mp hJ with ⟨hJsp, hJne⟩
    have hJdens : subgraphEdgeDensity G J ≤ (1 / k) * ((d : ℝ) / n) :=
      (Finset.mem_filter.mp hJsp).2
    have hJpos_nat : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by
      simpa using hJne))
    have hJsparse : (inducedEdgeCount G J : ℝ) < (ε / (ℓ * ρ ^ 2)) * (J.card : ℝ) ^ 2 := by
      have hεℓ : (1 / (2 * k)) * ((d : ℝ) / n) = ε / ℓ := by
        simp only [ℓ]
        field_simp [hk_pos.ne', hn_pos.ne', hd_pos.ne', hε_pos.ne']
      have hρ_step : ε / ℓ ≤ ε / (ℓ * ρ ^ 2) := by
        have hℓ_pos : 0 < ℓ := by positivity
        rw [div_le_div_iff₀ hℓ_pos (by positivity)]
        have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ_le1]
        have : 0 ≤ ε * ℓ := by positivity
        nlinarith only [hρ2, this]
      by_cases hJ2 : 2 ≤ J.card
      · have hedge : (inducedEdgeCount G J : ℝ) ≤
            (1 / k) * ((d : ℝ) / n) * (J.card.choose 2 : ℝ) :=
          (subgraphEdgeDensity_le_iff hJ2).mp hJdens
        have hch_lt : (J.card.choose 2 : ℝ) < (J.card : ℝ) ^ 2 / 2 := by
          rw [Nat.choose_two_right]
          have hdiv : ((J.card * (J.card - 1) / 2 : ℕ) : ℝ) ≤
              ((J.card * (J.card - 1) : ℕ) : ℝ) / 2 := by exact_mod_cast Nat.cast_div_le
          have hcast : ((J.card * (J.card - 1) : ℕ) : ℝ) = (J.card : ℝ) * ((J.card : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ J.card), Nat.cast_one]
          have hJ_pos_r : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJpos_nat
          nlinarith only [hdiv, hcast, hJ_pos_r]
        have hlt1 : (inducedEdgeCount G J : ℝ) <
            (1 / k) * ((d : ℝ) / n) * ((J.card : ℝ) ^ 2 / 2) :=
          lt_of_le_of_lt hedge (mul_lt_mul_of_pos_left hch_lt (by positivity))
        have hrew : (1 / k) * ((d : ℝ) / n) * ((J.card : ℝ) ^ 2 / 2) =
            (1 / (2 * k)) * ((d : ℝ) / n) * (J.card : ℝ) ^ 2 := by ring
        rw [hrew, hεℓ] at hlt1
        exact lt_of_lt_of_le hlt1 (mul_le_mul_of_nonneg_right hρ_step (sq_nonneg _))
      · have hJ1 : J.card = 1 := by omega
        have hE0 : inducedEdgeCount G J = 0 := by
          simpa [hJ1] using inducedEdgeCount_le_choose_two G J
        rw [hE0, Nat.cast_zero, hJ1, Nat.cast_one, one_pow, mul_one]
        have hℓ_pos : 0 < ℓ := by positivity
        positivity
    obtain ⟨fp, hfpℱ, _, hJinter⟩ := hℱ_cover J hJsparse
    refine Finset.mem_biUnion.mpr ⟨fp, hfpℱ, Finset.mem_image.mpr ?_⟩
    refine ⟨(J ∩ containerGen G fp, J \ containerGen G fp), ?_, by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hα_le1 : 1 - ((containerGen G fp).card : ℝ) / (ρ * n) ≤ 1 := (hℱ_props fp hfpℱ).2.1
    have hJ_le_n : (J.card : ℝ) ≤ n := by
      change (J.card : ℝ) ≤ (Fintype.card V : ℝ)
      have := Finset.card_le_card (Finset.subset_univ J)
      simpa only [Finset.card_univ] using (Nat.cast_le (α := ℝ)).mpr this
    have hdiff_le : ((J \ containerGen G fp).card : ℝ) ≤ (512 * Ln ^ 2 / Real.sqrt ℓ) * n := by
      have hadd := Finset.card_sdiff_add_card_inter J (containerGen G fp)
      have hcast : ((J \ containerGen G fp).card : ℝ) + ((J ∩ containerGen G fp).card : ℝ) =
          (J.card : ℝ) := by exact_mod_cast hadd
      have hL2 : L ^ 2 ≤ 16 * Ln ^ 2 := by nlinarith only [hL_nn, hL_le, hLn_pos]
      have hαL : 32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * L ^ 2 / Real.sqrt ℓ ≤
          512 * Ln ^ 2 / Real.sqrt ℓ := by
        apply div_le_div_of_nonneg_right _ hsqrtℓ_pos.le
        have hα_nn : 0 ≤ 1 - ((containerGen G fp).card : ℝ) / (ρ * n) :=
          le_trans (by positivity) (hℱ_props fp hfpℱ).1
        calc
          32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * L ^ 2
              ≤ 32 * (16 * Ln ^ 2) :=
                mul_le_mul (by linarith) hL2 (sq_nonneg L) (by norm_num)
          _ = 512 * Ln ^ 2 := by ring
      have h1 : ((J \ containerGen G fp).card : ℝ) ≤
          (32 * (1 - ((containerGen G fp).card : ℝ) / (ρ * n)) * L ^ 2 / Real.sqrt ℓ) *
            (J.card : ℝ) := by linarith
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hαL (Nat.cast_nonneg _))
      exact h2.trans (mul_le_mul_of_nonneg_left hJ_le_n (by positivity))
    exact Nat.le_floor hdiff_le
  have hsparse_le :
      (sparse.card : ℝ) ≤
        1 + (smallOut.card : ℝ) * ∑ fp ∈ ℱ, (2 : ℝ) ^ (containerGen G fp).card := by
    have h1 : sparse.card ≤ 1 + (sparse \ {∅}).card := by
      have hsub : sparse ⊆ {∅} ∪ (sparse \ {∅}) := by
        intro J hJ
        by_cases h : J = ∅
        · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hJ, Finset.notMem_singleton.mpr h⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simpa only [Finset.card_singleton] using hle
    have h2 : (sparse \ {∅}).card ≤ ∑ fp ∈ ℱ, (coverSet fp).card :=
      (Finset.card_le_card hcover_nonempty).trans Finset.card_biUnion_le
    have h3 : ∀ fp ∈ ℱ, (coverSet fp).card ≤ 2 ^ (containerGen G fp).card * smallOut.card := by
      intro fp _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_powerset]
    have h4 : (sparse \ {∅}).card ≤ smallOut.card * ∑ fp ∈ ℱ, 2 ^ (containerGen G fp).card := by
      calc
        (sparse \ {∅}).card ≤ ∑ fp ∈ ℱ, (coverSet fp).card := h2
        _ ≤ ∑ fp ∈ ℱ, (2 ^ (containerGen G fp).card * smallOut.card) := Finset.sum_le_sum h3
        _ = smallOut.card * ∑ fp ∈ ℱ, 2 ^ (containerGen G fp).card := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h5 : sparse.card ≤ 1 + smallOut.card * ∑ fp ∈ ℱ, 2 ^ (containerGen G fp).card :=
      h1.trans (Nat.add_le_add_left h4 1)
    exact_mod_cast h5
  have hsum_ℱ := counting_regular_container_sum hn_pos_nat hd_pos hε_pos hρ_pos hρ_le1 hερ
    hLn_ge1 hεn_lb rfl hL_le ℱ hℱ_on hℱ_props
  have hB1_le_n : (B : ℝ) + 1 ≤ n := by
    have h1 : 512 * Ln ^ 2 / Real.sqrt ℓ ≤ 1 / 2 := by
      have h2 : 512 * Ln ^ 2 / Real.sqrt ℓ ≤ 512 * Ln ^ 2 / (64 * k ^ ((1 : ℝ) / 3)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtℓ_lb
      refine h2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hLn2 : Ln ^ 2 ≤ Ln ^ 3 := by
        have := mul_le_mul_of_nonneg_left hLn_ge1 (sq_nonneg Ln)
        linarith [show Ln ^ 2 * Ln = Ln ^ 3 by ring]
      nlinarith only [hk3_ge, hLn2, show (1024 : ℝ) ≤ 64 * (2 : ℝ) ^ (16 : ℕ) by norm_num]
    have h2 : (B : ℝ) ≤ n / 2 := hB_le_real.trans (by nlinarith only [h1, hn_pos])
    linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) by norm_num]
  have hsmallOut_le : (smallOut.card : ℝ) ≤ (2 : ℝ) ^ (((B : ℝ) + 1) * Ln) := by
    have hnat := card_filter_card_le_bound (V := V) B hn_pos_nat
    have hcast : (smallOut.card : ℝ) ≤ ((B : ℝ) + 1) * n ^ B := by
      change (smallOut.card : ℝ) ≤ ((B : ℝ) + 1) * (Fintype.card V : ℝ) ^ B
      exact_mod_cast hnat
    have h1 : ((B : ℝ) + 1) * n ^ B ≤ n ^ (B + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hB1_le_n (pow_nonneg hn_pos.le B)
    refine (hcast.trans h1).trans ?_
    have heq : n ^ (B + 1) = (2 : ℝ) ^ (((B : ℝ) + 1) * Ln) := by
      have h2n : n = (2 : ℝ) ^ Ln := (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      conv_lhs => rw [h2n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    exact heq.le
  have hcomb :
      (sparse.card : ℝ) ≤
        (2 : ℝ) ^ (1 + ((B : ℝ) + 1) * Ln + (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1)) := by
    have hprod :
        (smallOut.card : ℝ) * ∑ fp ∈ ℱ, (2 : ℝ) ^ (containerGen G fp).card ≤
          (2 : ℝ) ^ (((B : ℝ) + 1) * Ln + (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul hsmallOut_le hsum_ℱ
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by norm_num) _) (by positivity)
    have h1le : (1 : ℝ) ≤
        (2 : ℝ) ^ (((B : ℝ) + 1) * Ln + (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1)) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
    have h2eq : (2 : ℝ) ^ (1 + ((B : ℝ) + 1) * Ln + (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1)) =
        2 * (2 : ℝ) ^ (((B : ℝ) + 1) * Ln + (Ln + n / 2 + ε * n ^ 2 / (d : ℝ) + 1)) := by
      rw [add_assoc 1, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  refine hcomb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hBLn : (B : ℝ) * Ln ≤ (8 * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n := by
    have h1 : (B : ℝ) * Ln ≤ (512 * Ln ^ 3 / Real.sqrt ℓ) * n := by
      have := mul_le_mul_of_nonneg_right hB_le_real hLn_pos.le
      have heq : (512 * Ln ^ 2 / Real.sqrt ℓ) * n * Ln = (512 * Ln ^ 3 / Real.sqrt ℓ) * n := by ring
      linarith
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_right _ hn_pos.le
    have h2 : 512 * Ln ^ 3 / Real.sqrt ℓ ≤ 512 * Ln ^ 3 / (64 * k ^ ((1 : ℝ) / 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtℓ_lb
    have heq : 512 * Ln ^ 3 / (64 * k ^ ((1 : ℝ) / 3)) = 8 * Ln ^ 3 / k ^ ((1 : ℝ) / 3) := by
      field_simp [hk3_pos.ne']; ring
    linarith
  have hε_term : ε * n ^ 2 / (d : ℝ) ≤
      (c₁ * Ln ^ 3 / (d : ℝ)) * n + (c₁ * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n := by
    have h1 := mul_le_mul_of_nonneg_right hεn_div_d_rate hn_pos.le
    have hlhs : ε * n / (d : ℝ) * n = ε * n ^ 2 / (d : ℝ) := by ring
    linarith
  have hsmall_term : 2 * Ln + 2 ≤ (4 * Ln ^ 3 / (d : ℝ)) * n := by
    have h1 : 4 * Ln ≤ (4 * Ln ^ 3 / (d : ℝ)) * n := by
      have hLn2 : 1 ≤ Ln ^ 2 := one_le_pow₀ hLn_ge1
      have hdn : 1 ≤ n / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_n
      have hrew : (4 * Ln ^ 3 / (d : ℝ)) * n = (4 * Ln) * Ln ^ 2 * (n / (d : ℝ)) := by ring
      rw [hrew]
      have h2 : (4 * Ln) * 1 ≤ (4 * Ln) * Ln ^ 2 := mul_le_mul_of_nonneg_left hLn2 (by positivity)
      have h3 : (4 * Ln) * Ln ^ 2 * 1 ≤ (4 * Ln) * Ln ^ 2 * (n / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hdn (by positivity)
      linarith
    linarith
  have hrhs_expand :
      (n / 2) * (1 + C * Ln ^ 3 / (d : ℝ) + C * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) =
        n / 2 + ((C / 2) * Ln ^ 3 / (d : ℝ)) * n + ((C / 2) * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n := by
    ring
  rw [hrhs_expand]
  have hd_split : (c₁ * Ln ^ 3 / (d : ℝ)) * n + (4 * Ln ^ 3 / (d : ℝ)) * n =
      ((c₁ + 4) * Ln ^ 3 / (d : ℝ)) * n := by ring
  have hk_split : (c₁ * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n + (8 * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n =
      ((c₁ + 8) * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n := by ring
  have hd_cmp : ((c₁ + 4) * Ln ^ 3 / (d : ℝ)) * n ≤ ((C / 2) * Ln ^ 3 / (d : ℝ)) * n := by
    apply mul_le_mul_of_nonneg_right _ hn_pos.le
    apply div_le_div_of_nonneg_right _ hd_pos.le
    exact mul_le_mul_of_nonneg_right (by norm_num [c₁, C]) (by positivity)
  have hk_cmp : ((c₁ + 8) * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n ≤
      ((C / 2) * Ln ^ 3 / k ^ ((1 : ℝ) / 3)) * n := by
    apply mul_le_mul_of_nonneg_right _ hn_pos.le
    apply div_le_div_of_nonneg_right _ hk3_pos.le
    exact mul_le_mul_of_nonneg_right (by norm_num [c₁, C]) (by positivity)
  linarith

end CountingUpperBound

end Papers.arxiv_2503_21441
