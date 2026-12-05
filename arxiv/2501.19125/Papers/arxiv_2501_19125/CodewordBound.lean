module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "Upper Bounds on the Minimum Distance of Structured
   LDPC Codes", arXiv:2501.19125, https://arxiv.org/abs/2501.19125. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, and Gilles Zémor,
"Upper Bounds on the Minimum Distance of Structured LDPC Codes", arXiv:2501.19125 (v1),
https://arxiv.org/abs/2501.19125. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_19125/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2501_19125.Basic
public import Papers.arxiv_2501_19125.Pairings
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.ZMod.Basic
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Lower Bound on Quasi-Colliding Column Subsets and the Finite-Blocklength Codeword Bound

This module formalizes the literal tuple family $M_k$, the repaired subset family `goodSubsets`
of $(k + 1)$-element column subsets of $\mathbf{M}$ admitting $k$ built-in quasi-colliding pairs of
tolerance $t$, the repaired lower bound `(n - m) * t ^ k ≤ (k + 1)! * |goodSubsets M t k|`, and
the finite-length packing condition (`\eqref{eq:packing condition}`,
`\eqref{eq:packing condition 2}`, `\eqref{eq:packing condition 3}`) yielding codewords of weight
$\le 2(k + 1) + t(k + 1)r$.

## Main declarations

* `paperMk`: the $\mathbb{Z}_{\ge 0}^m$-tuple set $M_k$ from `arXiv:2501.19125v1`.
* `goodSubsets`: the $(k + 1)$-element column subsets $S$ of $\mathbf{M}$ whose integer sum admits
  $k$ built-in quasi-colliding pairs of tolerance $t$.
* `lem_M_k_subset` and `lem_M_k_subset_real`: repaired lower bound
  `(n - m) * t ^ k ≤ (k + 1)! * |goodSubsets M t k|` for `2 * k < t` and `k = 0 ∨ t + k ≤ n - m`.
* `codeword_bound_of_packing_condition` and `hammingMinDist_le_of_packing`: minimum-distance upper
  bound $d_{\min} \le 2(k + 1) + t(k + 1)r$ whenever `r * (k + 1)! * (m + c)^c ≤ m * t^(k + c)`,
  `2 * k < t`, and `r * (t + k) ≤ m` (`c = k * (r - 2) + r`).

## Source correspondence

* `main.tex` (`arXiv:2501.19125v1`):
  * $M_k$ (`main.tex:109`): `paperMk`.
  * `\label{lem:M_k}` (repaired for column subsets): `lem_M_k_subset`, `lem_M_k_subset_real`.
  * `\eqref{eq:packing condition}`, `\eqref{eq:packing condition 2}`,
    `\eqref{eq:packing condition 3}`: `codeword_bound_of_packing_condition`,
    `hammingMinDist_le_of_packing`.

## Formalization Notes

In `arXiv:2501.19125v1`, `\label{lem:M_k}` states the strict inequality
$|M_k| > \frac{n - m}{(k + 1)!} t^k$ for the integer-tuple set $M_k$ whenever $t > 2k$; see
`Errata.lean` and `README.md#formalization-notes` for counterexamples when $k = 0$, when distinct
column subsets collide
under integer summation, and when $t + k > n - m$. Tracking $(k + 1)$-subsets `goodSubsets` with
`k = 0 ∨ t + k ≤ n - m` yields the non-strict bound
`(n - m) * t ^ k ≤ (k + 1)! * |goodSubsets M t k|`, which suffices for the packing step.
-/

@[expose] public section

open Finset Function Matrix Set
open TauCeti (LinearCode)

namespace Papers.arxiv_2501_19125

/-! ### Column-subset family `goodSubsets` and tuple set `paperMk` -/

/-- The $(k + 1)$-element subsets of columns of $\mathbf{M}$ whose $\mathbb{Z}_{\ge 0}^m$ sum
admits `k` built-in quasi-colliding pairs of tolerance `t`. -/
noncomputable def goodSubsets {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t k : ℕ) : Finset (Finset (Fin nCols)) :=
  by
    classical
    exact (Finset.univ.powersetCard (k + 1)).filter fun S ↦ HasBuiltinPairs t k (colIntSum M S)

/-- Defining equation for `Papers.arxiv_2501_19125.goodSubsets`. -/
theorem goodSubsets_def {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2)) (t k : ℕ) :
    goodSubsets M t k =
      by
        classical
        exact (Finset.univ.powersetCard (k + 1)).filter
          fun S ↦ HasBuiltinPairs t k (colIntSum M S) :=
  rfl

@[simp]
theorem mem_goodSubsets {m nCols : ℕ} {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} {t k : ℕ}
    {S : Finset (Fin nCols)} :
    S ∈ goodSubsets M t k ↔ S.card = k + 1 ∧ HasBuiltinPairs t k (colIntSum M S) := by
  classical
  simp [goodSubsets]

/-- The set $M_k \subset \mathbb{Z}_{\ge 0}^m$ from `arXiv:2501.19125v1` of integer column sums of
$(k + 1)$ distinct columns of $\mathbf{M}$ having at least `k` built-in quasi-colliding pairs of
tolerance `t`. -/
noncomputable def paperMk {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t k : ℕ) : Finset (Fin m → ℕ) :=
  (goodSubsets M t k).image (colIntSum M)

/-- Defining equation for `Papers.arxiv_2501_19125.paperMk`. -/
theorem paperMk_def {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2)) (t k : ℕ) :
    paperMk M t k = (goodSubsets M t k).image (colIntSum M) :=
  rfl

@[simp]
theorem mem_paperMk {m nCols : ℕ} {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} {t k : ℕ}
    {v : Fin m → ℕ} :
    v ∈ paperMk M t k ↔
      ∃ S : Finset (Fin nCols), S.card = k + 1 ∧ HasBuiltinPairs t k (colIntSum M S) ∧
        colIntSum M S = v := by
  rw [paperMk_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [mem_goodSubsets] at hS
    exact ⟨S, hS.1, hS.2, rfl⟩
  · rintro ⟨S, hcard, hbu, rfl⟩
    exact ⟨S, mem_goodSubsets.mpr ⟨hcard, hbu⟩, rfl⟩

/-! ### Extending $(q + 1)$-subsets with built-in pairs -/

private noncomputable def extCands {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t q : ℕ) (xs : List (Fin nCols)) : Finset (Fin nCols) :=
  by
    classical
    exact Finset.univ.filter fun j ↦
      j ∉ xs ∧ HasBuiltinPairs t (q + 1) (colIntSum M (insert j xs.toFinset))

private noncomputable def goodLists {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t : ℕ) : ℕ → Finset (List (Fin nCols))
  | 0 => (Finset.univ : Finset (Fin nCols)).image fun j ↦ [j]
  | q + 1 =>
    by
      classical
      exact (goodLists M t q).biUnion fun xs ↦ (extCands M t q xs).image fun j ↦ j :: xs

private lemma goodLists_spec {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2)) (t : ℕ) :
    ∀ q, ∀ xs ∈ goodLists M t q,
      xs.length = q + 1 ∧ xs.Nodup ∧ HasBuiltinPairs t q (colIntSum M xs.toFinset)
  | 0, xs, hxs => by
    rw [goodLists, Finset.mem_image] at hxs
    obtain ⟨j, _, rfl⟩ := hxs
    refine ⟨rfl, List.nodup_singleton j, ⟨0, rfl, fun _ h ↦ ?_, by simp⟩⟩
    exact absurd h (Multiset.notMem_zero _)
  | q + 1, xs, hxs => by
    classical
    rw [goodLists, Finset.mem_biUnion] at hxs
    obtain ⟨xs', hxs', hmem⟩ := hxs
    rw [Finset.mem_image] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    rw [extCands, Finset.mem_filter] at hj
    obtain ⟨hlen, hnodup, _⟩ := goodLists_spec M t q xs' hxs'
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hj.2.1, hnodup⟩, ?_⟩
    simpa [List.toFinset_cons] using hj.2.2

private lemma colIntSum_insert {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    {S : Finset (Fin nCols)} {j : Fin nCols} (hj : j ∉ S) :
    colIntSum M (insert j S) = colIntSum M S + fun i ↦ if M i j ≠ 0 then 1 else 0 := by
  ext i
  rw [Pi.add_apply, colIntSum_apply, colIntSum_apply, Finset.sum_insert hj, add_comm]

private lemma multiset_pair_le_of_add {α : Type*} {m : Multiset α} {a b : α}
    (ha : a ∈ m) (hb : b ∈ m) (hab : a ≠ b) :
    ({a} + {b} : Multiset α) ≤ m := by
  classical
  rw [Multiset.le_iff_count]
  intro x
  rw [Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
  by_cases hxa : x = a
  · subst hxa
    have hca : 1 ≤ m.count x := Multiset.count_pos.mpr ha
    have hxb : x ≠ b := hab
    simp only [↓reduceIte, hxb]
    omega
  · by_cases hxb : x = b
    · subst hxb
      have hcb : 1 ≤ m.count x := Multiset.count_pos.mpr hb
      simp only [↓reduceIte, hxa]
      omega
    · simp [hxa, hxb]

private lemma multiset_pair_le_self {α : Type*} [DecidableEq α] {m : Multiset α} {a : α}
    (ha : 2 ≤ m.count a) :
    ({a} + {a} : Multiset α) ≤ m := by
  rw [Multiset.le_iff_count]
  intro x
  rw [Multiset.count_add, Multiset.count_singleton]
  by_cases hxa : x = a
  · subst hxa
    simpa using ha
  · simp [hxa]

private lemma hasBuiltinPairs_insert_of_pair {m nCols t q : ℕ}
    {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} {S : Finset (Fin nCols)}
    {hbu : HasBuiltinPairs t q (colIntSum M S)} {j : Fin nCols} (hj : j ∉ S)
    {a b : Fin m} (hdist : circDist a b ≤ t)
    (hle : ({a} + {b} : Multiset (Fin m)) ≤
      toMultiset (reducedTuple t q (colIntSum M S) hbu) +
        toMultiset (fun i ↦ if M i j ≠ 0 then 1 else 0)) :
    HasBuiltinPairs t (q + 1) (colIntSum M (insert j S)) := by
  let Q := chosenBuiltinPairs t q (colIntSum M S) hbu
  refine ⟨(a, b) ::ₘ Q, ?_, ?_, ?_⟩
  · rw [Multiset.card_cons, chosenBuiltinPairs_card hbu]
  · intro p hp
    rw [Multiset.mem_cons] at hp
    rcases hp with rfl | hpQ
    · exact hdist
    · exact chosenBuiltinPairs_dist hbu p hpQ
  · rw [colIntSum_insert M hj, toMultiset_add]
    have hsub := chosenBuiltinPairs_le hbu
    have hsum : toMultiset (reducedTuple t q (colIntSum M S) hbu) +
        (Q.map Prod.fst + Q.map Prod.snd) = toMultiset (colIntSum M S) := by
      rw [toMultiset_reducedTuple]
      exact tsub_add_cancel_of_le hsub
    have hproj : ((a, b) ::ₘ Q).map Prod.fst + ((a, b) ::ₘ Q).map Prod.snd =
        ({a} + {b} : Multiset (Fin m)) + (Q.map Prod.fst + Q.map Prod.snd) := by
      rw [Multiset.map_cons, Multiset.map_cons]
      rw [← Multiset.singleton_add a (Q.map Prod.fst),
        ← Multiset.singleton_add b (Q.map Prod.snd)]
      abel
    have hle' : ({a} + {b} : Multiset (Fin m)) + (Q.map Prod.fst + Q.map Prod.snd) ≤
        (toMultiset (reducedTuple t q (colIntSum M S) hbu) +
          toMultiset (fun i ↦ if M i j ≠ 0 then 1 else 0)) +
          (Q.map Prod.fst + Q.map Prod.snd) :=
      add_le_add hle le_rfl
    rw [hproj, ← hsum]
    simpa [add_comm, add_left_comm, add_assoc] using hle'

private lemma exists_pair_of_two_le_tupleWeight {m t : ℕ} (hm : m ≤ 2 * t + 1)
    {v : Fin m → ℕ} (hv : 2 ≤ tupleWeight v) :
    ∃ a b : Fin m, circDist a b ≤ t ∧ ({a} + {b} : Multiset (Fin m)) ≤ toMultiset v := by
  by_cases hex : ∃ a : Fin m, 2 ≤ v a
  · obtain ⟨a, ha⟩ := hex
    refine ⟨a, a, by simp, multiset_pair_le_self ?_⟩
    simpa [count_toMultiset] using ha
  · push Not at hex
    have hle1 : ∀ i : Fin m, v i ≤ 1 := fun i ↦ Nat.lt_succ_iff.mp (hex i)
    let U := Finset.univ.filter fun i : Fin m ↦ 0 < v i
    have hU_card : U.card = tupleWeight v := by
      dsimp [U]
      rw [tupleWeight_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hle1 i
      by_cases h0 : 0 < v i <;> simp [h0] <;> omega
    have h1lt : 1 < U.card := by omega
    obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp h1lt
    rw [Finset.mem_filter] at haU hbU
    have ha_m : a ∈ toMultiset v := Multiset.count_pos.mp (by rw [count_toMultiset]; exact haU.2)
    have hb_m : b ∈ toMultiset v := Multiset.count_pos.mp (by rw [count_toMultiset]; exact hbU.2)
    have hdist : circDist a b ≤ t := by
      have h2 := two_mul_circDist_le a b
      omega
    exact ⟨a, b, hdist, multiset_pair_le_of_add ha_m hb_m hab⟩

private lemma card_puncturedBall_ge {m t : ℕ} (hm : 2 * t + 1 < m) (u : Fin m) :
    2 * t ≤ ((circClosedBall m u t).erase u).card := by
  have : NeZero m := ⟨(Fin.pos u).ne'⟩
  let f : Fin (2 * t + 1) → Fin m := fun d ↦ u + ⟨d.1, by omega⟩ - ⟨t, by omega⟩
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ hd
    have h1 : (⟨d₁.1, by omega⟩ : Fin m) = ⟨d₂.1, by omega⟩ := by
      dsimp [f] at hd
      exact add_left_cancel (sub_left_injective hd)
    have hval : (⟨d₁.1, by omega⟩ : Fin m).1 = (⟨d₂.1, by omega⟩ : Fin m).1 :=
      congrArg Fin.val h1
    exact Fin.ext hval
  have hf_mem : ∀ d : Fin (2 * t + 1), f d ∈ circClosedBall m u t := by
    intro d
    rw [mem_circClosedBall]
    dsimp [f]
    by_cases hdt : t ≤ d.1
    · have hdiff : f d - u = ⟨d.1 - t, by omega⟩ := by
        dsimp [f]
        have hsub : u + ⟨d.1, by omega⟩ - ⟨t, by omega⟩ - u =
            ⟨d.1, by omega⟩ - ⟨t, by omega⟩ := by abel
        rw [hsub]
        ext
        exact Fin.sub_val_of_le hdt
      have hdist_le : circDist u (f d) ≤ (f d - u).val := by
        rw [circDist_comm, circDist_def]
        exact Nat.min_le_left _ _
      rw [hdiff] at hdist_le
      exact hdist_le.trans (by dsimp; omega)
    · have htd : d.1 ≤ t := Nat.le_of_not_ge hdt
      have hdiff : u - f d = ⟨t - d.1, by omega⟩ := by
        dsimp [f]
        have hsub : u - (u + ⟨d.1, by omega⟩ - ⟨t, by omega⟩) =
            ⟨t, by omega⟩ - ⟨d.1, by omega⟩ := by abel
        rw [hsub]
        ext
        exact Fin.sub_val_of_le htd
      have hdist_le : circDist u (f d) ≤ (u - f d).val := by
        rw [circDist_def]
        exact Nat.min_le_left _ _
      rw [hdiff] at hdist_le
      exact hdist_le.trans (by dsimp; omega)
  have hsub : Finset.univ.map ⟨f, hf_inj⟩ ⊆ circClosedBall m u t := by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨d, _, rfl⟩ := hj
    exact hf_mem d
  have hball : 2 * t + 1 ≤ (circClosedBall m u t).card := by
    calc
      2 * t + 1 = (Finset.univ.map ⟨f, hf_inj⟩).card := by rw [Finset.card_map, Finset.card_fin]
      _ ≤ (circClosedBall m u t).card := Finset.card_le_card hsub
  have hu_mem : u ∈ circClosedBall m u t := by simp [mem_circClosedBall]
  rw [Finset.card_erase_of_mem hu_mem]
  omega

private lemma circDist_le_of_same_side {m t : ℕ} {i u₁ u₂ : Fin m}
    (h1 : (u₁ - i).val ≤ t) (h2 : (u₂ - i).val ≤ t) :
    circDist u₁ u₂ ≤ t := by
  have : NeZero m := ⟨(Fin.pos i).ne'⟩
  by_cases hle : (u₂ - i).val ≤ (u₁ - i).val
  · have hsub : u₁ - u₂ = (u₁ - i) - (u₂ - i) := by abel
    have hval : (u₁ - u₂).val = (u₁ - i).val - (u₂ - i).val := by
      rw [hsub]
      exact Fin.sub_val_of_le hle
    have hmin : circDist u₁ u₂ ≤ (u₁ - u₂).val := by
      rw [circDist_def]
      exact Nat.min_le_left _ _
    omega
  · have hle' : (u₁ - i).val ≤ (u₂ - i).val := Nat.le_of_not_ge hle
    have hsub : u₂ - u₁ = (u₂ - i) - (u₁ - i) := by abel
    have hval : (u₂ - u₁).val = (u₂ - i).val - (u₁ - i).val := by
      rw [hsub]
      exact Fin.sub_val_of_le hle'
    have hmin : circDist u₁ u₂ ≤ (u₂ - u₁).val := by
      rw [circDist_comm, circDist_def]
      exact Nat.min_le_left _ _
    omega

private lemma extCands_card_ge {m nCols r t k q : ℕ}
    {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (htk : 2 * k < t) (hq_lt : q < k) (htn : t + k ≤ nCols)
    {xs : List (Fin nCols)} (hxs : xs ∈ goodLists M t q) :
    t ≤ (extCands M t q xs).card := by
  classical
  have : NeZero m := ⟨hM.m_pos.ne'⟩
  obtain ⟨hlen, hnodup, hbu⟩ := goodLists_spec M t q xs hxs
  let S := xs.toFinset
  have hS_card : S.card = q + 1 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  let v := reducedTuple t q (colIntSum M S) hbu
  have hv_wt : tupleWeight v = (q + 1) * r - 2 * q := by
    rw [tupleWeight_reducedTuple, tupleWeight_colIntSum hM.hammingNorm_col, hS_card]
  have hr3 : 3 ≤ r := hM.three_le
  have hv_ge2 : 2 ≤ tupleWeight v := by
    rw [hv_wt]
    have h2 : 2 + 2 * q ≤ (q + 1) * r := by nlinarith
    omega
  by_cases hpair : ∃ a b : Fin m, circDist a b ≤ t ∧ ({a} + {b} : Multiset (Fin m)) ≤ toMultiset v
  · obtain ⟨a, b, hdist, hle⟩ := hpair
    have hsub : (Finset.univ \ S) ⊆ extCands M t q xs := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hj_xs : j ∉ xs := by simpa [S] using hj.2
      rw [extCands, Finset.mem_filter]
      refine ⟨Finset.mem_univ j, hj_xs, ?_⟩
      exact hasBuiltinPairs_insert_of_pair hj.2 hdist
        (hle.trans (le_self_add))
    have hcard_diff : t ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    exact hcard_diff.trans (Finset.card_le_card hsub)
  · by_cases hm_small : m ≤ 2 * t + 1
    · exact absurd (exists_pair_of_two_le_tupleWeight hm_small hv_ge2) hpair
    · have hm_gt : 2 * t + 1 < m := Nat.lt_of_not_ge hm_small
      have hv_le1 : ∀ i : Fin m, v i ≤ 1 := by
        intro i
        by_contra h2
        have hi : 2 ≤ v i := by omega
        apply hpair
        refine ⟨i, i, by simp, multiset_pair_le_self ?_⟩
        simpa [count_toMultiset] using hi
      let U : Finset (Fin m) := Finset.univ.filter fun i ↦ v i ≠ 0
      have hU_card : U.card = (q + 1) * r - 2 * q := by
        have hwt : U.card = tupleWeight v := by
          dsimp [U]
          rw [tupleWeight_def, Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := hv_le1 i
          by_cases h0 : v i = 0 <;> simp [h0]
          omega
        rw [hwt, hv_wt]
      have hU_sep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → t < circDist u₁ u₂ := by
        intro u₁ hu₁ u₂ hu₂ hne
        rw [Finset.mem_filter] at hu₁ hu₂
        by_contra hle
        apply hpair
        have ha : u₁ ∈ toMultiset v := Multiset.count_pos.mp (by
          rw [count_toMultiset]
          exact Nat.pos_of_ne_zero hu₁.2)
        have hb : u₂ ∈ toMultiset v := Multiset.count_pos.mp (by
          rw [count_toMultiset]
          exact Nat.pos_of_ne_zero hu₂.2)
        exact ⟨u₁, u₂, Nat.le_of_not_lt hle, multiset_pair_le_of_add ha hb hne⟩
      let R : Finset (Fin m) := U.biUnion fun u ↦ (circClosedBall m u t).erase u
      have hcover_le2 : ∀ i : Fin m,
          (U.filter fun u ↦ i ∈ (circClosedBall m u t).erase u).card ≤ 2 := by
        intro i
        let F := U.filter fun u ↦ i ∈ (circClosedBall m u t).erase u
        let g : Fin m → Bool := fun u ↦ decide ((u - i).val ≤ t)
        have hginj : Set.InjOn g (F : Set (Fin m)) := by
          intro u₁ hu₁ u₂ hu₂ hge
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem_circClosedBall] at hu₁ hu₂
          by_cases hs1 : (u₁ - i).val ≤ t
          · have hs2 : (u₂ - i).val ≤ t := by
              have hb : decide ((u₂ - i).val ≤ t) = true := by
                simpa [g, hs1] using hge.symm
              exact decide_eq_true_iff.mp hb
            have hd := circDist_le_of_same_side hs1 hs2
            by_contra hne
            exact absurd hd (not_le_of_gt (hU_sep u₁ hu₁.1 u₂ hu₂.1 hne))
          · have hs2 : ¬ (u₂ - i).val ≤ t := by
              intro hle2
              have hb : decide ((u₁ - i).val ≤ t) = true := by
                simpa [g, hle2] using hge
              exact hs1 (decide_eq_true_iff.mp hb)
            have hi1 : (i - u₁).val ≤ t := by
              have hmin := hu₁.2.2
              rw [circDist_def] at hmin
              omega
            have hi2 : (i - u₂).val ≤ t := by
              have hmin := hu₂.2.2
              rw [circDist_def] at hmin
              omega
            have hinv1 : ((-u₁) - (-i)).val ≤ t := by
              rwa [show (-u₁) - (-i) = i - u₁ from by abel]
            have hinv2 : ((-u₂) - (-i)).val ≤ t := by
              rwa [show (-u₂) - (-i) = i - u₂ from by abel]
            have hd := circDist_le_of_same_side hinv1 hinv2
            have hd' : circDist u₁ u₂ ≤ t := by
              have hsub1 : (-u₁) - (-u₂) = u₂ - u₁ := by abel
              have hsub2 : (-u₂) - (-u₁) = u₁ - u₂ := by abel
              simpa [circDist_def, hsub1, hsub2, min_comm] using hd
            by_contra hne
            exact absurd hd' (not_le_of_gt (hU_sep u₁ hu₁.1 u₂ hu₂.1 hne))
        calc
          F.card ≤ (Finset.univ : Finset Bool).card :=
            Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hginj
          _ = 2 := by decide
      have hdouble_R : U.card * (2 * t) ≤ R.card * 2 := by
        have hsum_eq : ∑ u ∈ U, ((circClosedBall m u t).erase u).card =
            ∑ i ∈ R, (U.filter fun u ↦ i ∈ (circClosedBall m u t).erase u).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          symm
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem _ hu)]
        have hlow : U.card * (2 * t) ≤ ∑ u ∈ U, ((circClosedBall m u t).erase u).card := by
          calc
            U.card * (2 * t) = ∑ _u ∈ U, 2 * t := by simp
            _ ≤ ∑ u ∈ U, ((circClosedBall m u t).erase u).card :=
              Finset.sum_le_sum fun u _ ↦ card_puncturedBall_ge hm_gt u
        have hupp : ∑ i ∈ R, (U.filter fun u ↦ i ∈ (circClosedBall m u t).erase u).card ≤
            R.card * 2 := by
          calc
            ∑ i ∈ R, (U.filter fun u ↦ i ∈ (circClosedBall m u t).erase u).card
                ≤ ∑ _i ∈ R, 2 := Finset.sum_le_sum fun i _ ↦ hcover_le2 i
            _ = R.card * 2 := by simp
        omega
      have hR_card : U.card * t ≤ R.card := by
        have hmul : (U.card * t) * 2 ≤ R.card * 2 := by linarith
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      let Q := chosenBuiltinPairs t q (colIntSum M S) hbu
      let P_rows : Finset (Fin m) := (Q.map Prod.fst + Q.map Prod.snd).toFinset
      have hP_card : P_rows.card ≤ 2 * q := by
        calc
          P_rows.card ≤ (Q.map Prod.fst + Q.map Prod.snd).card := Multiset.toFinset_card_le _
          _ = 2 * q := by
            rw [Multiset.card_add, Multiset.card_map, Multiset.card_map,
              chosenBuiltinPairs_card hbu]
            ring
      let R' := R \ P_rows
      have hR'_card : r * t ≤ R'.card := by
        have ht2 : 2 ≤ t := by omega
        have hr_sub : 1 ≤ r - 2 := by omega
        have hsub_eq : (q + 1) * r - 2 * q = r + q * (r - 2) := by
          refine Nat.sub_eq_of_eq_add ?_
          have hr2 : (r - 2) + 2 = r := Nat.sub_add_cancel (by omega)
          calc
            (q + 1) * r = r + q * r := by ring
            _ = r + q * ((r - 2) + 2) := by rw [hr2]
            _ = (r + q * (r - 2)) + 2 * q := by ring
        have hmain : r * t + 2 * q ≤ ((q + 1) * r - 2 * q) * t := by
          rw [hsub_eq, add_mul]
          have hrt2 : 2 ≤ (r - 2) * t := by nlinarith
          have hqt : 2 * q ≤ q * (r - 2) * t := by
            rw [mul_assoc, Nat.mul_comm 2 q]
            exact Nat.mul_le_mul_left q hrt2
          omega
        have hsdiff := Finset.card_sdiff_add_card_inter R P_rows
        have hinter_le : (R ∩ P_rows).card ≤ P_rows.card :=
          Finset.card_le_card Finset.inter_subset_right
        have hR_low : ((q + 1) * r - 2 * q) * t ≤ R.card := by
          rwa [← hU_card]
        dsimp [R']
        omega
      have hR'_prop : ∀ i ∈ R',
          (∃ u ∈ U, circDist u i ≤ t) ∧ colIntSum M S i = 0 := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        obtain ⟨hiR, hiP⟩ := hi
        rw [Finset.mem_biUnion] at hiR
        obtain ⟨u, huU, hi_ball⟩ := hiR
        rw [Finset.mem_erase, mem_circClosedBall] at hi_ball
        have hi_not_U : i ∉ U := by
          intro hiU
          exact absurd hi_ball.2 (not_le_of_gt (hU_sep u huU i hiU hi_ball.1.symm))
        have hvi0 : v i = 0 := by
          by_contra hne
          exact hi_not_U (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hQ0 : Multiset.count i (Q.map Prod.fst + Q.map Prod.snd) = 0 := by
          by_contra hne
          exact hiP (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
        have hcol0 : colIntSum M S i = 0 := by
          have hadd : toMultiset v + (Q.map Prod.fst + Q.map Prod.snd) =
              toMultiset (colIntSum M S) := by
            rw [toMultiset_reducedTuple]
            exact tsub_add_cancel_of_le (chosenBuiltinPairs_le hbu)
          have hcnt := congrArg (Multiset.count i) hadd
          rw [Multiset.count_add, count_toMultiset, count_toMultiset, hvi0, hQ0, add_zero] at hcnt
          exact hcnt.symm
        exact ⟨⟨u, huU, hi_ball.2⟩, hcol0⟩
      let E : Finset (Fin m × Fin nCols) :=
        (R' ×ˢ (Finset.univ : Finset (Fin nCols))).filter fun p ↦ M p.1 p.2 ≠ 0
      have hE_low : R'.card ≤ E.card := by
        have hrow : ∀ i ∈ R', ∃ j : Fin nCols, M i j ≠ 0 := by
          intro i _
          by_contra hzero
          push Not at hzero
          exact hM.row_ne_zero i (funext fun j ↦ hzero j)
        choose g hg using fun i : R' ↦ hrow i.1 i.2
        let φ : R' → Fin m × Fin nCols := fun i ↦ (i.1, g i)
        have hφ_inj : Function.Injective φ := fun a b hab ↦ Subtype.ext (congrArg Prod.fst hab)
        have hφ_mem : ∀ i : R', φ i ∈ E := fun i ↦ by
          dsimp [E]
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨i.2, Finset.mem_univ _⟩, hg i⟩
        calc
          R'.card = (Finset.univ : Finset R').card := (Fintype.card_coe R').symm
          _ = ((Finset.univ : Finset R').map ⟨φ, hφ_inj⟩).card := (Finset.card_map _).symm
          _ ≤ E.card := Finset.card_le_card fun p hp ↦ by
            rw [Finset.mem_map] at hp
            obtain ⟨i, _, rfl⟩ := hp
            exact hφ_mem i
      have hE_sub : E ⊆ (Finset.univ : Finset (Fin m)) ×ˢ (extCands M t q xs) := by
        intro ⟨i, j⟩ hij
        dsimp [E] at hij
        rw [Finset.mem_filter, Finset.mem_product] at hij
        obtain ⟨⟨hiR', _⟩, hMij⟩ := hij
        obtain ⟨⟨u, huU, hdist⟩, hcol0⟩ := hR'_prop i hiR'
        have hj_not_S : j ∉ S := by
          intro hjS
          rw [colIntSum_apply] at hcol0
          have hpos : 0 < ∑ j' ∈ S, if M i j' ≠ 0 then 1 else 0 :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjS |>.trans_lt' (by simp [hMij])
          omega
        have hj_not_xs : j ∉ xs := by simpa [S] using hj_not_S
        have hu_mem : u ∈ toMultiset v := by
          rw [Finset.mem_filter] at huU
          exact Multiset.count_pos.mp (by rw [count_toMultiset]; exact Nat.pos_of_ne_zero huU.2)
        have hi_mem : i ∈ toMultiset (fun x ↦ if M x j ≠ 0 then 1 else 0) := by
          exact Multiset.count_pos.mp (by rw [count_toMultiset]; simp [hMij])
        have hle_sum : ({u} + {i} : Multiset (Fin m)) ≤
            toMultiset v + toMultiset (fun x ↦ if M x j ≠ 0 then 1 else 0) :=
          add_le_add (Multiset.singleton_le.mpr hu_mem) (Multiset.singleton_le.mpr hi_mem)
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_not_xs, ?_⟩⟩
        exact hasBuiltinPairs_insert_of_pair hj_not_S hdist hle_sum
      have hE_upp : E.card ≤ (extCands M t q xs).card * r := by
        calc
          E.card ≤ (((Finset.univ : Finset (Fin m)) ×ˢ (extCands M t q xs)).filter
              (fun p ↦ M p.1 p.2 ≠ 0)).card := by
            refine Finset.card_le_card fun p hp ↦ ?_
            have hpE := hp
            dsimp [E] at hpE
            rw [Finset.mem_filter] at hpE
            exact Finset.mem_filter.mpr ⟨hE_sub hp, hpE.2⟩
          _ = ∑ j ∈ extCands M t q xs, (Finset.univ.filter fun i : Fin m ↦ M i j ≠ 0).card := by
            rw [Finset.card_filter, Finset.sum_product_right]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.card_filter]
          _ = ∑ _j ∈ extCands M t q xs, r := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj := hM.hammingNorm_col j
            rw [hammingNorm] at hj
            exact hj
          _ = (extCands M t q xs).card * r := by simp
      have hrt_le : r * t ≤ (extCands M t q xs).card * r := hR'_card.trans (hE_low.trans hE_upp)
      rw [Nat.mul_comm r t] at hrt_le
      exact Nat.le_of_mul_le_mul_right hrt_le (by omega)

private lemma goodLists_card_ge {m nCols r t k : ℕ}
    {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (htk : 2 * k < t) (htn : k = 0 ∨ t + k ≤ nCols) :
    ∀ q ≤ k, nCols * t ^ q ≤ (goodLists M t q).card
  | 0, _ => by
    have hinj : Function.Injective (fun j : Fin nCols ↦ ([j] : List (Fin nCols))) := by
      intro a b hab
      simpa using hab
    rw [goodLists, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      pow_zero, mul_one]
  | q + 1, hq1 => by
    have hq_lt : q < k := hq1
    have htn' : t + k ≤ nCols := htn.resolve_left (by omega)
    have ih := goodLists_card_ge hM htk htn q (Nat.le_of_lt hq_lt)
    have hdisj :
        ((goodLists M t q : Finset (List (Fin nCols))) : Set (List (Fin nCols))).PairwiseDisjoint
          fun xs ↦ (extCands M t q xs).image fun j ↦ j :: xs := by
      intro xs₁ _ xs₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ys hy₁ hy₂
      rw [Finset.mem_image] at hy₁ hy₂
      obtain ⟨j₁, _, rfl⟩ := hy₁
      obtain ⟨j₂, _, hEq⟩ := hy₂
      exact hne (List.cons.inj hEq).2.symm
    have hcard_eq : (goodLists M t (q + 1)).card =
        ∑ xs ∈ goodLists M t q, (extCands M t q xs).card := by
      rw [goodLists, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun xs _ ↦ Finset.card_image_of_injective _ fun j₁ j₂ h ↦
        (List.cons.inj h).1
    have hstep : (goodLists M t q).card * t ≤ (goodLists M t (q + 1)).card := by
      rw [hcard_eq]
      calc
        (goodLists M t q).card * t = ∑ _xs ∈ goodLists M t q, t := by simp
        _ ≤ ∑ xs ∈ goodLists M t q, (extCands M t q xs).card :=
          Finset.sum_le_sum fun xs hxs ↦ extCands_card_ge hM htk hq_lt htn' hxs
    calc
      nCols * t ^ (q + 1) = (nCols * t ^ q) * t := by rw [pow_succ, mul_assoc]
      _ ≤ (goodLists M t q).card * t := Nat.mul_le_mul_right t ih
      _ ≤ (goodLists M t (q + 1)).card := hstep

private lemma card_nodup_toFinset_eq_le {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α) (L : Finset (List α)),
      S.card = k → (∀ xs ∈ L, xs.Nodup ∧ xs.toFinset = S) → L.card ≤ Nat.factorial k
  | 0, S, L, hS, hL => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
    have hsub : L ⊆ {[]} := by
      intro xs hxs
      rw [Finset.mem_singleton]
      have htf := (hL xs hxs).2
      rw [hS0] at htf
      cases xs with
      | nil => rfl
      | cons a t =>
        have ha : a ∈ (∅ : Finset α) := by
          rw [← htf, List.mem_toFinset]
          exact List.mem_cons_self
        exact absurd ha (Finset.notMem_empty a)
    exact (Finset.card_le_card hsub).trans (by simp)
  | k + 1, S, L, hS, hL => by
    classical
    let La : α → Finset (List α) := fun a ↦
      (L.filter fun xs ↦ xs.head? = some a).image List.tail
    have hLa_card : ∀ a ∈ S, (La a).card ≤ Nat.factorial k := by
      intro a haS
      have hcard_er : (S.erase a).card = k := by
        rw [Finset.card_erase_of_mem haS, hS, Nat.add_sub_cancel]
      refine card_nodup_toFinset_eq_le k (S.erase a) (La a) hcard_er ?_
      intro tail htail
      rw [Finset.mem_image] at htail
      obtain ⟨xs, hxs, rfl⟩ := htail
      rw [Finset.mem_filter] at hxs
      obtain ⟨hnodup, htf⟩ := hL xs hxs.1
      cases xs with
      | nil => simp at hxs
      | cons b bs =>
        have hba : b = a := by simpa using hxs.2
        subst hba
        rw [List.nodup_cons] at hnodup
        refine ⟨hnodup.2, ?_⟩
        ext x
        rw [List.mem_toFinset, Finset.mem_erase, ← htf, List.mem_toFinset, List.mem_cons]
        constructor
        · intro hxb
          exact ⟨fun h ↦ hnodup.1 (h ▸ hxb), Or.inr hxb⟩
        · rintro ⟨hxne, rfl | hxb⟩
          · exact absurd rfl hxne
          · exact hxb
    have hL_sub : L ⊆ S.biUnion fun a ↦ (La a).image fun tail ↦ a :: tail := by
      intro xs hxs
      obtain ⟨_, htf⟩ := hL xs hxs
      cases xs with
      | nil =>
        have h0 : S = ∅ := by simpa using htf.symm
        rw [h0, Finset.card_empty] at hS
        omega
      | cons a tail =>
        have haS : a ∈ S := by
          rw [← htf, List.mem_toFinset]
          exact List.mem_cons_self
        rw [Finset.mem_biUnion]
        refine ⟨a, haS, Finset.mem_image.mpr ⟨tail, ?_, rfl⟩⟩
        exact Finset.mem_image.mpr ⟨a :: tail, Finset.mem_filter.mpr ⟨hxs, rfl⟩, rfl⟩
    calc
      L.card ≤ (S.biUnion fun a ↦ (La a).image fun tail ↦ a :: tail).card :=
        Finset.card_le_card hL_sub
      _ ≤ ∑ a ∈ S, ((La a).image fun tail ↦ a :: tail).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ S, (La a).card := Finset.sum_le_sum fun a _ ↦ Finset.card_image_le
      _ ≤ ∑ _a ∈ S, Nat.factorial k := Finset.sum_le_sum hLa_card
      _ = S.card * Nat.factorial k := by simp
      _ = Nat.factorial (k + 1) := by rw [hS, Nat.factorial_succ]

/-- **Lemma 5, repaired column-subset form**: if `M` satisfies
`IsStructuredLDPCMatrix M r`, `2 * k < t`, and `k = 0 ∨ t + k ≤ nCols`, then
`nCols * t ^ k ≤ (k + 1)! * |goodSubsets M t k|`. -/
theorem lem_M_k_subset {m nCols r t k : ℕ}
    {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (htk : 2 * k < t) (htn : k = 0 ∨ t + k ≤ nCols) :
    nCols * t ^ k ≤ Nat.factorial (k + 1) * (goodSubsets M t k).card := by
  classical
  have hL := goodLists_card_ge hM htk htn k le_rfl
  have hsub : (goodLists M t k).image List.toFinset ⊆ goodSubsets M t k := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨xs, hxs, rfl⟩ := hS
    obtain ⟨hlen, hnodup, hbu⟩ := goodLists_spec M t k xs hxs
    rw [mem_goodSubsets]
    exact ⟨by rw [List.toFinset_card_of_nodup hnodup, hlen], hbu⟩
  have hfiber : (goodLists M t k).card ≤
      Nat.factorial (k + 1) * (goodSubsets M t k).card := by
    have hsplit : (goodLists M t k).card =
        ∑ S ∈ (goodLists M t k).image List.toFinset,
          ((goodLists M t k).filter fun xs ↦ xs.toFinset = S).card :=
      Finset.card_eq_sum_card_fiberwise fun xs hxs ↦ Finset.mem_image_of_mem _ hxs
    rw [hsplit]
    calc
      ∑ S ∈ (goodLists M t k).image List.toFinset,
          ((goodLists M t k).filter fun xs ↦ xs.toFinset = S).card
          ≤ ∑ _S ∈ (goodLists M t k).image List.toFinset, Nat.factorial (k + 1) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hS_good := hsub hS
        rw [mem_goodSubsets] at hS_good
        refine card_nodup_toFinset_eq_le (k + 1) S _ hS_good.1 fun xs hxs ↦ ?_
        rw [Finset.mem_filter] at hxs
        exact ⟨(goodLists_spec M t k xs hxs.1).2.1, hxs.2⟩
      _ = ((goodLists M t k).image List.toFinset).card * Nat.factorial (k + 1) := by simp
      _ ≤ (goodSubsets M t k).card * Nat.factorial (k + 1) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = Nat.factorial (k + 1) * (goodSubsets M t k).card := Nat.mul_comm _ _
  exact hL.trans hfiber

/-- Real-valued statement of **Lemma 5** (repaired column-subset form):
$|goodSubsets\, M\, t\, k| \ge \frac{n_{\mathrm{cols}}}{(k + 1)!} t^k$. -/
theorem lem_M_k_subset_real {m nCols r t k : ℕ}
    {M : Matrix (Fin m) (Fin nCols) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (htk : 2 * k < t) (htn : k = 0 ∨ t + k ≤ nCols) :
    ((nCols : ℝ) / (Nat.factorial (k + 1) : ℝ)) * (t : ℝ) ^ k ≤
      ((goodSubsets M t k).card : ℝ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (k + 1))]
  have hnat := lem_M_k_subset hM htk htn
  have hr : ((nCols : ℝ) * (t : ℝ) ^ k) ≤
      ((goodSubsets M t k).card : ℝ) * (Nat.factorial (k + 1) : ℝ) := by
    have hr' : nCols * t ^ k ≤ Nat.factorial (k + 1) * (goodSubsets M t k).card := hnat
    have hr'' : ((nCols : ℝ) * (t : ℝ) ^ k) ≤
        ((Nat.factorial (k + 1) : ℝ) * ((goodSubsets M t k).card : ℝ)) := by
      exact_mod_cast hr'
    simpa [mul_comm] using hr''
  exact hr

/-! ### Packing condition (`\eqref{eq:packing condition}`–`\eqref{eq:packing condition 3}`) -/

/-- The reduced metric ball $B_{\tilde{\mathbf{v}}, t}^{\le}$ associated to a subset `S` of
columns of $\mathbf{M}$ (empty if `colIntSum M S` lacks `k` built-in pairs of tolerance `t`). -/
noncomputable def subsetBall {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t k : ℕ) (S : Finset (Fin nCols)) : Finset (Fin m → ℕ) :=
  by
    classical
    exact if h : HasBuiltinPairs t k (colIntSum M S) then
      pairingBall m t (reducedTuple t k (colIntSum M S) h)
    else ∅

/-- Defining equation for `Papers.arxiv_2501_19125.subsetBall`. -/
theorem subsetBall_def {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t k : ℕ) (S : Finset (Fin nCols)) :
    subsetBall M t k S =
      by
        classical
        exact if h : HasBuiltinPairs t k (colIntSum M S) then
          pairingBall m t (reducedTuple t k (colIntSum M S) h)
        else ∅ :=
  rfl

theorem subsetBall_eq_pairingBall {m nCols : ℕ} (M : Matrix (Fin m) (Fin nCols) (ZMod 2))
    (t k : ℕ) (S : Finset (Fin nCols)) (h : HasBuiltinPairs t k (colIntSum M S)) :
    subsetBall M t k S = pairingBall m t (reducedTuple t k (colIntSum M S) h) := by
  classical
  rw [subsetBall_def]
  simp only [h, ↓reduceDIte]

/-- **Packing condition (`\eqref{eq:packing condition}`)**: if the sum of the repaired ball sizes
over `goodSubsets M t k` exceeds `|weightSet m (k * (r - 2) + r)|`, then `structuredLDPCCode hm M`
has a nonzero codeword of Hamming weight at most `2 * (k + 1) + t * (k + 1) * r`. -/
theorem codeword_bound_of_packing_condition {n m r t k : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (hpack : (weightSet m (k * (r - 2) + r)).card <
      ∑ S ∈ goodSubsets M t k, (subsetBall M t k S).card) :
    ∃ w ∈ structuredLDPCCode hm M,
      w ≠ 0 ∧ hammingNorm w ≤ 2 * (k + 1) + t * (k + 1) * r := by
  classical
  let c := k * (r - 2) + r
  have hpack' : (weightSet m c).card < ∑ S ∈ goodSubsets M t k, (subsetBall M t k S).card := hpack
  have hr3 : 3 ≤ r := hM.three_le
  have hc_eq : (k + 1) * r - 2 * k = c := by
    have h1 : (k + 1) * r = k * r + r := by ring
    have h2 : k * (r - 2) + 2 * k = k * r := by
      calc
        k * (r - 2) + 2 * k = k * ((r - 2) + 2) := by ring
        _ = k * r := by rw [Nat.sub_add_cancel (by omega)]
    dsimp [c]
    omega
  have hball_sub : ∀ S ∈ goodSubsets M t k, subsetBall M t k S ⊆ weightSet m c := by
    intro S hS
    rw [mem_goodSubsets] at hS
    rw [subsetBall_eq_pairingBall M t k S hS.2]
    have hwt : tupleWeight (reducedTuple t k (colIntSum M S) hS.2) = c := by
      rw [tupleWeight_reducedTuple, tupleWeight_colIntSum hM.hammingNorm_col, hS.1, hc_eq]
    rw [← hwt]
    exact pairingBall_subset_weightSet m t _
  have hnot_disj :
      ¬ ((goodSubsets M t k : Set (Finset (Fin (n - m)))).PairwiseDisjoint
        (subsetBall M t k)) := by
    intro hdisj
    have hcard_bi : ((goodSubsets M t k).biUnion (subsetBall M t k)).card =
        ∑ S ∈ goodSubsets M t k, (subsetBall M t k S).card :=
      Finset.card_biUnion hdisj
    have hbi_sub : (goodSubsets M t k).biUnion (subsetBall M t k) ⊆ weightSet m c :=
      Finset.biUnion_subset.mpr hball_sub
    have hle := hcard_bi ▸ Finset.card_le_card hbi_sub
    omega
  rw [Set.PairwiseDisjoint, Set.Pairwise] at hnot_disj
  push Not at hnot_disj
  obtain ⟨S₁, hS₁, S₂, hS₂, hne, hnd⟩ := hnot_disj
  rw [Finset.mem_coe, mem_goodSubsets] at hS₁ hS₂
  have hinter : (subsetBall M t k S₁ ∩ subsetBall M t k S₂).Nonempty :=
    Finset.not_disjoint_iff_nonempty_inter.mp hnd
  rw [subsetBall_eq_pairingBall M t k S₁ hS₁.2,
    subsetBall_eq_pairingBall M t k S₂ hS₂.2] at hinter
  exact lem_metric_argument_of_subsets hm hM hS₁.1 hS₂.1 hne hS₁.2 hS₂.2 hinter

/-- **Finite-blocklength distance bound
(`\eqref{eq:packing condition 2}` & `\eqref{eq:packing condition 3}`)**:
for an $(n, m, r)$-structured LDPC code with `2 * k < t`, `r * (t + k) ≤ m`, and
`r * (k + 1)! * (m + c)^c ≤ m * t^(k + c)` (`c = k * (r - 2) + r`), the minimum distance
satisfies `d_min ≤ 2 * (k + 1) + t * (k + 1) * r`. -/
theorem hammingMinDist_le_of_packing {n m r t k : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    (htk : 2 * k < t) (htm : r * (t + k) ≤ m)
    (hpack : r * Nat.factorial (k + 1) * (m + (k * (r - 2) + r)) ^ (k * (r - 2) + r) ≤
      m * t ^ (k + (k * (r - 2) + r))) :
    Set.hammingMinDist (structuredLDPCCode hm M : Set (Fin n → ZMod 2)) ≤
      2 * (k + 1) + t * (k + 1) * r := by
  let c := k * (r - 2) + r
  obtain ⟨hr, hrm, hmr, _⟩ := hM.existence_bounds
  have hm_pos : 1 ≤ m := by omega
  have hc_pos : 1 ≤ c := by dsimp [c]; omega
  have htn : t + k ≤ n - m := by
    have hmul : r * (t + k) ≤ r * (n - m) := by
      rw [Nat.mul_comm r (n - m)]
      exact htm.trans hmr
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have htm_le : t ≤ m := by
    have h1 : t ≤ t + k := Nat.le_add_right t k
    have h2 : t + k ≤ r * (t + k) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (h2.trans htm)
  have hVc : Nat.factorial c * (weightSet m c).card < (m + c) ^ c := lem_V_c_lt hm_pos hc_pos
  have hMk : (n - m) * t ^ k ≤ Nat.factorial (k + 1) * (goodSubsets M t k).card :=
    lem_M_k_subset hM htk (Or.inr htn)
  have hc_eq : (k + 1) * r - 2 * k = c := by
    have h1 : (k + 1) * r = k * r + r := by ring
    have h2 : k * (r - 2) + 2 * k = k * r := by
      calc
        k * (r - 2) + 2 * k = k * ((r - 2) + 2) := by ring
        _ = k * r := by rw [Nat.sub_add_cancel (by omega)]
    dsimp [c]
    omega
  have hB_each : ∀ S ∈ goodSubsets M t k, t ^ c ≤ Nat.factorial c * (subsetBall M t k S).card := by
    intro S hS
    rw [mem_goodSubsets] at hS
    rw [subsetBall_eq_pairingBall M t k S hS.2]
    have hv_mem : reducedTuple t k (colIntSum M S) hS.2 ∈ weightSet m c := by
      rw [mem_weightSet_iff, tupleWeight_reducedTuple, tupleWeight_colIntSum hM.hammingNorm_col,
        hS.1, hc_eq]
    exact lem_B_v_t htm_le hv_mem
  let K : ℕ := r * Nat.factorial (k + 1) * Nat.factorial c
  have hK_pos : 0 < K := by
    dsimp [K]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hK_lt : K * (weightSet m c).card <
      K * ∑ S ∈ goodSubsets M t k, (subsetBall M t k S).card := by
    calc
      K * (weightSet m c).card
          = (r * Nat.factorial (k + 1)) * (Nat.factorial c * (weightSet m c).card) := by
        dsimp [K]; ring
      _ < (r * Nat.factorial (k + 1)) * (m + c) ^ c :=
        Nat.mul_lt_mul_of_pos_left hVc (Nat.mul_pos (by omega) (Nat.factorial_pos _))
      _ ≤ m * t ^ (k + c) := hpack
      _ ≤ ((n - m) * r) * t ^ (k + c) := Nat.mul_le_mul_right _ hmr
      _ = r * ((n - m) * t ^ k) * t ^ c := by rw [pow_add]; ring
      _ ≤ r * (Nat.factorial (k + 1) * (goodSubsets M t k).card) * t ^ c :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hMk)
      _ = r * Nat.factorial (k + 1) * ((goodSubsets M t k).card * t ^ c) := by ring
      _ = r * Nat.factorial (k + 1) * ∑ _S ∈ goodSubsets M t k, t ^ c := by simp
      _ ≤ r * Nat.factorial (k + 1) *
          ∑ S ∈ goodSubsets M t k, Nat.factorial c * (subsetBall M t k S).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum hB_each)
      _ = K * ∑ S ∈ goodSubsets M t k, (subsetBall M t k S).card := by
        rw [← Finset.mul_sum]
        dsimp [K]
        ring
  have hcond : (weightSet m c).card < ∑ S ∈ goodSubsets M t k, (subsetBall M t k S).card :=
    Nat.lt_of_mul_lt_mul_left hK_lt
  obtain ⟨w, hw_mem, hw_ne, hw_norm⟩ := codeword_bound_of_packing_condition hm hM hcond
  exact (Set.hammingMinDist_le_hammingNorm (structuredLDPCCode hm M).zero_mem hw_mem hw_ne).trans
    hw_norm

end Papers.arxiv_2501_19125
