module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Adler, Stefan Böttcher, Rita Hartel,
   "Compressing Hypergraphs using Suffix Sorting", arXiv:2506.05023,
   https://arxiv.org/abs/2506.05023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05023.SuffixOrder
public import CslibFrontier.Probability.Entropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space and Empirical Entropy Analysis of HyperCSA (`arXiv:2506.05023`)

This module formalizes the theoretical space and empirical-entropy bounds from Enno Adler,
Stefan Böttcher, and Rita Hartel, *"Compressing Hypergraphs using Suffix Sorting"*
(`arXiv:2506.05023`), Section "Theoretical Analysis of HyperCSA".

## Main definitions

- `Papers.arxiv_2506_05023.zeroOrderEntropy`: zero-order empirical entropy `H_0(T)` of a
  hypergraph's text `T` in bits.
- `Papers.arxiv_2506_05023.vertexPMF`: empirical vertex distribution `degree(v) / M_G` on
  `Fin |V_G|`.
- `Papers.arxiv_2506_05023.stringZeroOrderEntropy`, `Papers.arxiv_2506_05023.contextFollowing`,
  `Papers.arxiv_2506_05023.activeContexts`, `Papers.arxiv_2506_05023.kthOrderEntropy`:
  `k`-th order empirical entropy `H_k(T) = (1 / |T|) ∑_w |w_T| H_0(w_T)`.

## Main results

- `Papers.arxiv_2506_05023.bitvectorD_size_bound`: `D` has length `M_G + 1` and total bit
  footprint `1.45(M_G + 1)` with `0.25(M_G + 1)` rank and `0.2(M_G + 1)` select overhead.
- `Papers.arxiv_2506_05023.zeroOrderEntropy_eq_pmf_entropy`: connects `H_0(T)` directly to
  `Cslib.Probability.PMF.entropy (vertexPMF hG)`.
- `Papers.arxiv_2506_05023.zeroOrderEntropy_nonneg`,
  `Papers.arxiv_2506_05023.zeroOrderEntropy_le_log_verts`,
  `Papers.arxiv_2506_05023.totalRank_mul_zeroOrderEntropy_le`: `0 ≤ H_0(T) ≤ log₂ |V_G|` and
  `M_G H_0(T) ≤ M_G log₂ |V_G|`.
- `Papers.arxiv_2506_05023.kthOrderEntropy_zero`,
  `Papers.arxiv_2506_05023.kthOrderEntropy_nonneg`,
  `Papers.arxiv_2506_05023.kthOrderEntropy_le_zeroOrderEntropy`,
  `Papers.arxiv_2506_05023.kthOrderEntropy_constructT_le`: `0 ≤ H_k(T) ≤ H_0(T)`.
-/

public section

namespace Papers.arxiv_2506_05023

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

section TheoreticalAnalysis

variable {E : Type*}

/-- **Size of bitvector `D` with rank/select structures** (`arXiv:2506.05023`, Section "Theoretical
Analysis of HyperCSA"): `D` has length `M_G + 1`, and adding `0.25(M_G + 1)` bits for rank and
`0.2(M_G + 1)` bits for select totals `1.45(M_G + 1)` bits. -/
theorem bitvectorD_size_bound (G : MultiHypergraph ℕ E) :
    (bitvectorD (constructT G)).length = totalRank G + 1 ∧
      ((bitvectorD (constructT G)).length : ℝ) +
        (0.25 : ℝ) * ((bitvectorD (constructT G)).length : ℝ) +
        (0.2 : ℝ) * ((bitvectorD (constructT G)).length : ℝ) =
      (1.45 : ℝ) * ((totalRank G + 1 : ℕ) : ℝ) := by
  have hlen : (bitvectorD (constructT G)).length = totalRank G + 1 := by
    rw [bitvectorD_length, constructT_length]
  refine ⟨hlen, ?_⟩
  rw [hlen]
  ring

/-- **Zero-order empirical entropy `H_0(T)`** (`arXiv:2506.05023`, Section "Theoretical Analysis of
HyperCSA"): `H_0(T) = ∑_{v ∈ V_G} (degree(v) / M_G) log₂(M_G / degree(v))`. -/
@[expose] noncomputable def zeroOrderEntropy (G : MultiHypergraph ℕ E) : ℝ :=
  ∑ v ∈ G.verts,
    ((G.degree v : ℝ) / (totalRank G : ℝ)) * Real.logb 2 ((totalRank G : ℝ) / (G.degree v : ℝ))

/-- Empirical vertex probability mass function on `Fin |V_G|` with mass `degree(v) / M_G`. -/
@[expose] noncomputable def vertexPMF {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    PMF (Fin G.verts.card) :=
  PMF.ofFintype (fun v : Fin G.verts.card => (G.degree v.val : ENNReal) / (totalRank G : ENNReal))
    (by
      have hdiv : ∑ v : Fin G.verts.card, (G.degree v.val : ENNReal) / (totalRank G : ENNReal) =
          (∑ v : Fin G.verts.card, (G.degree v.val : ENNReal)) / (totalRank G : ENNReal) := by
        simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
      rw [hdiv]
      have hnat : ∑ v : Fin G.verts.card, G.degree v.val = totalRank G := by
        rw [totalRank_eq_sum_degree, Fin.sum_univ_eq_sum_range]
        conv_rhs => rw [hG.verts_eq_range]
      have hsum : ∑ v : Fin G.verts.card, (G.degree v.val : ENNReal) = (totalRank G : ENNReal) := by
        exact_mod_cast hnat
      rw [hsum]
      exact ENNReal.div_self (by exact_mod_cast hG.totalRank_pos.ne') (ENNReal.natCast_ne_top _))

/-- `zeroOrderEntropy G` equals the Shannon entropy `Cslib.Probability.PMF.entropy (vertexPMF hG)`
in bits. -/
theorem zeroOrderEntropy_eq_pmf_entropy {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    zeroOrderEntropy G = Cslib.Probability.PMF.entropy (vertexPMF hG) := by
  rw [Cslib.Probability.PMF.entropy_eq_sum_surprisal, zeroOrderEntropy]
  have hsum : ∑ v ∈ G.verts,
      ((G.degree v : ℝ) / (totalRank G : ℝ)) * Real.logb 2 ((totalRank G : ℝ) / (G.degree v : ℝ)) =
      ∑ v : Fin G.verts.card,
        ((G.degree v.val : ℝ) / (totalRank G : ℝ)) *
          Real.logb 2 ((totalRank G : ℝ) / (G.degree v.val : ℝ)) := by
    conv_lhs => rw [hG.verts_eq_range]
    exact (Fin.sum_univ_eq_sum_range (fun v =>
      ((G.degree v : ℝ) / (totalRank G : ℝ)) *
        Real.logb 2 ((totalRank G : ℝ) / (G.degree v : ℝ))) G.verts.card).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have happly : (vertexPMF hG v).toReal = (G.degree v.val : ℝ) / (totalRank G : ℝ) := by
    simp [vertexPMF, ENNReal.toReal_div]
  rw [Cslib.Probability.PMF.surprisal, happly, ← Real.logb_inv, inv_div]

/-- Nonnegativity of `H_0(T)` (`0 ≤ H_0(T)`). -/
theorem zeroOrderEntropy_nonneg {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    0 ≤ zeroOrderEntropy G := by
  rw [zeroOrderEntropy_eq_pmf_entropy hG]
  exact Cslib.Probability.PMF.entropy_nonneg (vertexPMF hG)

/-- **Upper bound on `H_0(T)`** (`arXiv:2506.05023`, Section "Theoretical Analysis of HyperCSA"):
`H_0(T) ≤ log₂ |V_G|`, and hence `M_G * H_0(T) ≤ M_G * log₂ |V_G|`. -/
theorem zeroOrderEntropy_le_log_verts {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    zeroOrderEntropy G ≤ Real.logb 2 G.verts.card := by
  rw [zeroOrderEntropy_eq_pmf_entropy hG]
  simpa only [Fintype.card_fin] using Cslib.Probability.PMF.entropy_le_log_card (vertexPMF hG)

/-- Total zero-order entropy bound `M_G * H_0(T) ≤ M_G * log₂ |V_G|`. -/
theorem totalRank_mul_zeroOrderEntropy_le {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    (totalRank G : ℝ) * zeroOrderEntropy G ≤ (totalRank G : ℝ) * Real.logb 2 G.verts.card :=
  mul_le_mul_of_nonneg_left (zeroOrderEntropy_le_log_verts hG) (Nat.cast_nonneg _)

/-- Zero-order empirical entropy of an arbitrary symbol string `s : List ℕ` (in bits). -/
@[expose] noncomputable def stringZeroOrderEntropy (s : List ℕ) : ℝ :=
  ∑ c ∈ s.toFinset,
    ((s.count c : ℝ) / (s.length : ℝ)) * Real.logb 2 ((s.length : ℝ) / (s.count c : ℝ))

/-- For a valid hypergraph `G`, `stringZeroOrderEntropy (constructT G) = zeroOrderEntropy G`. -/
theorem stringZeroOrderEntropy_constructT {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G) :
    stringZeroOrderEntropy (constructT G) = zeroOrderEntropy G := by
  rw [stringZeroOrderEntropy, zeroOrderEntropy]
  have hset : (constructT G).toFinset = G.verts := by
    ext v
    simp only [List.mem_toFinset]
    constructor
    · exact mem_verts_of_mem_constructT
    · intro hv
      have hpos : 0 < (constructT G).count v := by
        rw [constructT_count]; exact hG.pos_degree v hv
      exact List.count_pos_iff.mp hpos
  rw [hset]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [constructT_count, constructT_length]

/-- The string `w_T` of all symbols immediately following an occurrence of context `w` in `T`
(`arXiv:2506.05023`, Section "Theoretical Analysis of HyperCSA"). -/
@[expose] def contextFollowing (T w : List ℕ) : List ℕ :=
  ((List.range T.length).filter (fun i =>
    decide (i + w.length < T.length ∧ (T.drop i).take w.length = w))).filterMap
      (fun i => T[i + w.length]?)

/-- Set of all length-`k` contexts followed by at least one symbol in `T`. -/
@[expose] def activeContexts (T : List ℕ) (k : ℕ) : Finset (List ℕ) :=
  ((List.range (T.length - k)).map (fun i => (T.drop i).take k)).toFinset

/-- **`k`-th order empirical entropy `H_k(T)`** (`arXiv:2506.05023`, Section "Theoretical Analysis
of HyperCSA"): `H_k(T) = (1 / |T|) ∑_{w} |w_T| H_0(w_T)`. -/
@[expose] noncomputable def kthOrderEntropy (T : List ℕ) (k : ℕ) : ℝ :=
  ∑ w ∈ activeContexts T k,
    ((contextFollowing T w).length : ℝ) / (T.length : ℝ) *
      stringZeroOrderEntropy (contextFollowing T w)

private theorem stringZeroOrderEntropy_eq_negMulLog (s : List ℕ) :
    stringZeroOrderEntropy s =
      (∑ c ∈ s.toFinset, Real.negMulLog ((s.count c : ℝ) / (s.length : ℝ))) / Real.log 2 := by
  rw [stringZeroOrderEntropy, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Real.negMulLog, Real.logb]
  have hlog : Real.log ((s.length : ℝ) / (s.count c : ℝ)) =
      -Real.log ((s.count c : ℝ) / (s.length : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog]
  ring

private theorem stringZeroOrderEntropy_nonneg (s : List ℕ) :
    0 ≤ stringZeroOrderEntropy s := by
  rw [stringZeroOrderEntropy]
  refine Finset.sum_nonneg fun c hc => ?_
  have hpos : 0 < s.count c := List.count_pos_iff.mpr (List.mem_toFinset.mp hc)
  have hle : s.count c ≤ s.length := List.count_le_length
  have h1 : (1 : ℝ) ≤ (s.length : ℝ) / (s.count c : ℝ) := by
    rw [one_le_div (by exact_mod_cast hpos)]
    exact_mod_cast hle
  exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) h1)

/-- `H_k(T)` is nonnegative for every string `T` and context length `k`. -/
theorem kthOrderEntropy_nonneg (T : List ℕ) (k : ℕ) :
    0 ≤ kthOrderEntropy T k :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (stringZeroOrderEntropy_nonneg _)

/-- For `k = 0`, `H_0(T)` agrees with `stringZeroOrderEntropy T` on every nonempty string `T`. -/
theorem kthOrderEntropy_zero {T : List ℕ} (hT : 0 < T.length) :
    kthOrderEntropy T 0 = stringZeroOrderEntropy T := by
  have hctx : activeContexts T 0 = {[]} := by
    ext w
    simp only [activeContexts, Nat.sub_zero, List.mem_toFinset, List.mem_map, List.mem_range,
      List.take_zero, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, hw⟩ => hw.symm, fun hw => ⟨0, hT, hw.symm⟩⟩
  have hfol : contextFollowing T [] = T := by
    simp only [contextFollowing, List.length_nil, add_zero, List.take_zero, and_true]
    have hfilt : (List.range T.length).filter (fun i => decide (i < T.length)) =
        List.range T.length := by
      rw [List.filter_eq_self]
      intro i hi
      exact decide_eq_true (List.mem_range.mp hi)
    rw [hfilt]
    have haux : ∀ l : List ℕ, (∀ j ∈ l, j < T.length) →
        l.filterMap (fun j => T[j]?) = l.map (fun j => T.getD j 0) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro hl
        have ha : a < T.length := hl a List.mem_cons_self
        simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.map_cons,
          getD_eq_getElem T 0 ha]
        congr 1
        exact ih (fun j hj => hl j (List.mem_cons_of_mem a hj))
    have hmap := haux (List.range T.length) (fun j hj => List.mem_range.mp hj)
    rw [hmap]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, getD_eq_getElem T 0 hi2]
  have hTne : (T.length : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp [kthOrderEntropy, hctx, hfol, div_self hTne]

private theorem contextFollowing_count_sum (T : List ℕ) (k c : ℕ) :
    (T.take k).count c + ∑ w ∈ activeContexts T k, (contextFollowing T w).count c = T.count c := by
  have hsum_active : ∀ w ∈ activeContexts T k, w.length = k := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have hi_lt : i < T.length - k := List.mem_range.mp hi
    simp [List.length_take, List.length_drop]
    omega
  have hcnt_act : ∀ w ∈ activeContexts T k,
      (contextFollowing T w).count c =
        (Finset.univ.filter fun j : Fin T.length =>
          k ≤ j.val ∧ (T.drop (j.val - k)).take k = w ∧ T[j] = c).card := by
    intro w hw
    have hwlen := hsum_active w hw
    set filt := (List.range T.length).filter (fun i =>
      decide (i + w.length < T.length ∧ (T.drop i).take w.length = w))
    have hmap : contextFollowing T w = filt.map (fun i => T.getD (i + w.length) 0) := by
      have haux : ∀ l : List ℕ, (∀ i ∈ l, i + w.length < T.length) →
          l.filterMap (fun i => T[i + w.length]?) = l.map (fun i => T.getD (i + w.length) 0) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a tl ih =>
          intro hl
          have ha := hl a List.mem_cons_self
          simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.map_cons,
            getD_eq_getElem T 0 ha]
          congr 1
          exact ih (fun i hi => hl i (List.mem_cons_of_mem a hi))
      exact haux filt (fun i hi => by
        have := (List.mem_filter.mp hi).2
        simp only [decide_eq_true_eq] at this
        exact this.1)
    rw [hmap, List.count_eq_countP, List.countP_map]
    have hnodup : filt.Nodup := List.Nodup.filter _ List.nodup_range
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.Nodup.filter _ hnodup)]
    refine Finset.card_bij (fun i hi => ⟨i + w.length, by
        have hmem := List.mem_toFinset.mp hi
        have hf := (List.mem_filter.mp (List.mem_filter.mp hmem).1).2
        simp only [decide_eq_true_eq] at hf
        exact hf.1⟩) ?_ ?_ ?_
    · intro i hi
      have hmem := List.mem_filter.mp (List.mem_toFinset.mp hi)
      have hf := (List.mem_filter.mp hmem.1).2
      simp only [decide_eq_true_eq, Function.comp_def, beq_iff_eq] at hf hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_, ?_⟩
      · have hsub : i + w.length - k = i := by omega
        rw [hsub, ← hwlen]; exact hf.2
      · change T[i + w.length]'hf.1 = c
        rw [← getD_eq_getElem T 0 hf.1]
        exact hmem.2
    · intro i₁ _ i₂ _ heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.val - k, ?_, by apply Fin.ext; dsimp only; omega⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_filter]
      refine ⟨⟨List.mem_range.mpr (by omega), decide_eq_true ⟨by omega, ?_⟩⟩, ?_⟩
      · rw [hwlen]; exact hj.2.1
      · have hidx : j.val - k + w.length = j.val := by omega
        simp only [Function.comp_def, beq_iff_eq, hidx, getD_eq_getElem T 0 j.isLt]
        exact hj.2.2
  rw [Finset.sum_congr rfl hcnt_act]
  have hsum_biUnion :
      ∑ w ∈ activeContexts T k,
        (Finset.univ.filter fun j : Fin T.length =>
          k ≤ j.val ∧ (T.drop (j.val - k)).take k = w ∧ T[j] = c).card =
      (Finset.univ.filter fun j : Fin T.length => k ≤ j.val ∧ T[j] = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hk, _, hc⟩; exact ⟨hk, hc⟩
      · rintro ⟨hk, hc⟩
        refine ⟨(T.drop (j.val - k)).take k, ?_, hk, rfl, hc⟩
        simp only [activeContexts, List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨j.val - k, by omega, rfl⟩
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hne (hj1.2.1.symm.trans hj2.2.1)
  rw [hsum_biUnion]
  have htake : (T.take k).count c =
      (Finset.univ.filter fun j : Fin T.length => j.val < k ∧ T[j] = c).card := by
    cases k with
    | zero => simp
    | succ k' =>
      simpa only [Nat.lt_succ_iff] using count_take_succ_eq_card_filter T k' c
  have htot : T.count c = (Finset.univ.filter fun j : Fin T.length => T[j] = c).card := by
    have h := rankT_eq_card_filter T T.length c
    rw [rankT_of_ge T c (by omega)] at h
    rw [h]
    congr 1; ext j; simp
  rw [htake, htot, ← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega

private theorem contextFollowing_length_sum (T : List ℕ) (k : ℕ) :
    (T.take k).length + ∑ w ∈ activeContexts T k, (contextFollowing T w).length = T.length := by
  have hsum_act : ∀ w ∈ activeContexts T k, w.length = k := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have hi_lt : i < T.length - k := List.mem_range.mp hi
    simp [List.length_take, List.length_drop]
    omega
  have hlen_act : ∀ w ∈ activeContexts T k,
      (contextFollowing T w).length =
        (Finset.univ.filter fun j : Fin T.length =>
          k ≤ j.val ∧ (T.drop (j.val - k)).take k = w).card := by
    intro w hw
    have hwlen := hsum_act w hw
    set filt := (List.range T.length).filter (fun i =>
      decide (i + w.length < T.length ∧ (T.drop i).take w.length = w))
    have hmap : contextFollowing T w = filt.map (fun i => T.getD (i + w.length) 0) := by
      have haux : ∀ l : List ℕ, (∀ i ∈ l, i + w.length < T.length) →
          l.filterMap (fun i => T[i + w.length]?) = l.map (fun i => T.getD (i + w.length) 0) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a tl ih =>
          intro hl
          have ha := hl a List.mem_cons_self
          simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.map_cons,
            getD_eq_getElem T 0 ha]
          congr 1
          exact ih (fun i hi => hl i (List.mem_cons_of_mem a hi))
      exact haux filt (fun i hi => by
        have := (List.mem_filter.mp hi).2
        simp only [decide_eq_true_eq] at this
        exact this.1)
    rw [hmap, List.length_map, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    refine Finset.card_bij (fun i hi => ⟨i + w.length, by
        have hf := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
        simp only [decide_eq_true_eq] at hf
        exact hf.1⟩) ?_ ?_ ?_
    · intro i hi
      have hf := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
      simp only [decide_eq_true_eq] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by rw [show i + w.length - k = i by omega, ← hwlen]; exact hf.2⟩
    · intro i₁ _ i₂ _ heq
      have := congrArg Fin.val heq; dsimp only at this; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.val - k, ?_, by apply Fin.ext; dsimp only; omega⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨by omega, by rw [hwlen]; exact hj.2⟩⟩
  rw [Finset.sum_congr rfl hlen_act, ← Finset.card_biUnion]
  · have hbi :
        ((activeContexts T k).biUnion fun w =>
          Finset.univ.filter fun j : Fin T.length =>
            k ≤ j.val ∧ (T.drop (j.val - k)).take k = w) =
        Finset.univ.filter fun j : Fin T.length => k ≤ j.val := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hk, _⟩; exact hk
      · intro hk
        refine ⟨(T.drop (j.val - k)).take k, ?_, hk, rfl⟩
        simp only [activeContexts, List.mem_toFinset, List.mem_map, List.mem_range]
        exact ⟨j.val - k, by omega, rfl⟩
    rw [hbi]
    have hcard_ge : (Finset.univ.filter fun j : Fin T.length => k ≤ j.val).card = T.length - k := by
      have hbij : (Finset.univ.filter fun j : Fin T.length => k ≤ j.val).card =
          (Finset.Ico k T.length).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro _ _ _ _ h; exact Fin.ext h
        · intro n hn
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
          exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    rw [hcard_ge, List.length_take]
    omega
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact hne (hj1.2.symm.trans hj2.2)

/-- **Conditioning reduces empirical entropy (`H_k(T) ≤ H_0(T)`)** (`arXiv:2506.05023`, Section
"Theoretical Analysis of HyperCSA"): for every string `T` and context length `k`,
`kthOrderEntropy T k ≤ stringZeroOrderEntropy T`. -/
theorem kthOrderEntropy_le_zeroOrderEntropy (T : List ℕ) (k : ℕ) :
    kthOrderEntropy T k ≤ stringZeroOrderEntropy T := by
  rcases Nat.eq_zero_or_pos T.length with hT0 | hTpos
  · have hnil : T = [] := List.eq_nil_of_length_eq_zero hT0
    subst hnil
    simp [kthOrderEntropy, activeContexts, stringZeroOrderEntropy]
  · have hTne : (T.length : ℝ) ≠ 0 := by exact_mod_cast hTpos.ne'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let blocks : Finset (Option (List ℕ)) := insert none ((activeContexts T k).image some)
    let blk : Option (List ℕ) → List ℕ
      | none => T.take k
      | some w => contextFollowing T w
    let wt : Option (List ℕ) → ℝ := fun b => ((blk b).length : ℝ) / (T.length : ℝ)
    have hnone_notMem : (none : Option (List ℕ)) ∉ (activeContexts T k).image some := by
      simp
    have hwt_sum : ∑ b ∈ blocks, wt b = 1 := by
      rw [Finset.sum_insert hnone_notMem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [wt, blk, ← Finset.sum_div, ← add_div]
      have hlen := contextFollowing_length_sum T k
      have hcast : ((T.take k).length : ℝ) +
          ∑ w ∈ activeContexts T k, ((contextFollowing T w).length : ℝ) = (T.length : ℝ) := by
        exact_mod_cast hlen
      rw [hcast, div_self hTne]
    have hblk_ent : ∀ b ∈ blocks,
        stringZeroOrderEntropy (blk b) =
          (∑ c ∈ T.toFinset, Real.negMulLog (((blk b).count c : ℝ) / ((blk b).length : ℝ))) /
            Real.log 2 := by
      intro b hb
      rw [stringZeroOrderEntropy_eq_negMulLog]
      congr 1
      have hsub : (blk b).toFinset ⊆ T.toFinset := by
        intro c hc
        have hpos : 0 < (blk b).count c := List.count_pos_iff.mpr (List.mem_toFinset.mp hc)
        have htot := contextFollowing_count_sum T k c
        have hposT : 0 < T.count c := by
          rcases Finset.mem_insert.mp hb with rfl | himg
          · simp only [blk] at hpos; omega
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp himg
            simp only [blk] at hpos
            have hle_sum : (contextFollowing T w).count c ≤
                ∑ w' ∈ activeContexts T k, (contextFollowing T w').count c :=
              Finset.single_le_sum (f := fun w' => (contextFollowing T w').count c)
                (fun _ _ => Nat.zero_le _) hw
            omega
        exact List.mem_toFinset.mpr (List.count_pos_iff.mp hposT)
      refine Finset.sum_subset hsub fun c _ hc_not => ?_
      have hcnt0 : (blk b).count c = 0 := List.count_eq_zero.mpr (by simpa using hc_not)
      simp [hcnt0]
    have hstep :
        ∑ b ∈ blocks, wt b * stringZeroOrderEntropy (blk b) ≤ stringZeroOrderEntropy T := by
      have h1 : ∑ b ∈ blocks, wt b * stringZeroOrderEntropy (blk b) =
          (∑ c ∈ T.toFinset, ∑ b ∈ blocks,
            wt b * Real.negMulLog (((blk b).count c : ℝ) / ((blk b).length : ℝ))) / Real.log 2 := by
        have hrew : ∑ b ∈ blocks, wt b * stringZeroOrderEntropy (blk b) =
            ∑ b ∈ blocks, (∑ c ∈ T.toFinset,
              wt b * Real.negMulLog (((blk b).count c : ℝ) / ((blk b).length : ℝ))) /
                Real.log 2 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [hblk_ent b hb, mul_div_assoc', Finset.mul_sum]
        rw [hrew, ← Finset.sum_div, Finset.sum_comm]
      rw [h1, stringZeroOrderEntropy_eq_negMulLog]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) hlog2.le
      have hj := Real.concaveOn_negMulLog.le_map_sum (t := blocks)
        (w := wt) (p := fun b => ((blk b).count c : ℝ) / ((blk b).length : ℝ))
        (fun _ _ => by positivity) hwt_sum (fun _ _ => Set.mem_Ici.mpr (by positivity))
      simp only [smul_eq_mul] at hj
      have havg : ∑ b ∈ blocks, wt b * (((blk b).count c : ℝ) / ((blk b).length : ℝ)) =
          (T.count c : ℝ) / (T.length : ℝ) := by
        have hterm : ∀ b ∈ blocks,
            wt b * (((blk b).count c : ℝ) / ((blk b).length : ℝ)) =
              ((blk b).count c : ℝ) / (T.length : ℝ) := by
          intro b _
          dsimp only [wt]
          by_cases hl : ((blk b).length : ℝ) = 0
          · have hl0 : (blk b).length = 0 := by exact_mod_cast hl
            have hc0 : (blk b).count c = 0 := by
              have hle := List.count_le_length (l := blk b) (a := c); omega
            simp [hl, hc0]
          · field_simp [hl]
        rw [Finset.sum_congr rfl hterm, Finset.sum_insert hnone_notMem,
          Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), ← Finset.sum_div, ← add_div]
        have hcast : ((T.take k).count c : ℝ) +
            ∑ w ∈ activeContexts T k, ((contextFollowing T w).count c : ℝ) = (T.count c : ℝ) := by
          exact_mod_cast contextFollowing_count_sum T k c
        simp only [blk, hcast]
      rwa [havg] at hj
    have hsplit :
        ∑ b ∈ blocks, wt b * stringZeroOrderEntropy (blk b) =
          wt none * stringZeroOrderEntropy (T.take k) + kthOrderEntropy T k := by
      rw [Finset.sum_insert hnone_notMem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      rfl
    have hnonneg_pref : 0 ≤ wt none * stringZeroOrderEntropy (T.take k) :=
      mul_nonneg (by positivity) (stringZeroOrderEntropy_nonneg _)
    linarith

/-- Specialization of `H_k(T) ≤ H_0(T)` to `T = constructT G` for any valid hypergraph `G`. -/
theorem kthOrderEntropy_constructT_le {G : MultiHypergraph ℕ E} (hG : IsValidHypergraph G)
    (k : ℕ) :
    kthOrderEntropy (constructT G) k ≤ zeroOrderEntropy G := by
  rw [← stringZeroOrderEntropy_constructT hG]
  exact kthOrderEntropy_le_zeroOrderEntropy (constructT G) k

end TheoreticalAnalysis

end Papers.arxiv_2506_05023
