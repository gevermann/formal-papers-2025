module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2508_06343.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_06343.CompleteGraphMMS
import Papers.arxiv_2508_06343.CompleteGraphReductions
import Papers.arxiv_2508_06343.Preliminaries

/-!
# Section 5: Split Graphs

This module formalizes Section 5 (`Split graphs`) of Blažej, Dębski, Lonc, Piecyk, and Rzążewski,
*On Approximate MMS Allocations on Restricted Graph Classes* (`arXiv:2508.06343`):

- `splitBeta` & `splitBeta_self`: the recurrence `β_{k, 0} = 1`,
  `β_{k, ℓ + 1} = (β_{k, ℓ} - 3 / (7 * 2^k - 3)) / 2`, and closed form
  `β_{k, k} = 4 / (7 * 2^k - 3)`.
- `exists_split_packings_inductive` (**Claim 2**): inductive
  construction of `2^ℓ` `(G, n)`-packings uniquely assigning each vertex of `I`.
- `exists_split_packings` (**Claim 1**): specialization at
  `ℓ = k` giving `2^k` `(G, n)`-packings with every bundle worth at least
  `(4 / (7 * 2^k - 3)) * mms`.
- `exists_mmsAllocation_of_isSplit` (**Theorem 4**, `\label{thm:splitintro}` & `main.tex:651-653`):
  every connected split graph and every nonempty set of agents of at most `2^k` types admits a
  `(3 / (7 * 2^k - 3))`-mms-allocation.
- `exists_mmsAllocation_of_isSplit_types` (**Corollary 1**, `main.tex:756-758`): for `p > 1` agent
  types, every connected split graph admits a `(3 / (14 * p - 17))`-mms-allocation.
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section SplitBetaRecurrence

/-- The approximation recurrence `β_{k, ℓ}` from Claim 2 (`main.tex:683`): `β_{k, 0} = 1` and
`β_{k, ℓ + 1} = (β_{k, ℓ} - 3 / (7 * 2^k - 3)) / 2`. -/
noncomputable def splitBeta (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 => (splitBeta k ℓ - 3 / (7 * (2 : ℝ) ^ k - 3)) / 2

theorem splitBeta_zero (k : ℕ) : splitBeta k 0 = 1 := by
  rfl

theorem splitBeta_succ (k ℓ : ℕ) :
    splitBeta k (ℓ + 1) = (splitBeta k ℓ - 3 / (7 * (2 : ℝ) ^ k - 3)) / 2 := by
  rfl

private lemma splitDenom_pos (k : ℕ) : (0 : ℝ) < 7 * (2 : ℝ) ^ k - 3 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  linarith

private lemma splitBeta_closed (k ℓ : ℕ) :
    splitBeta k ℓ =
      (1 / (2 : ℝ) ^ ℓ) * (1 + 3 / (7 * (2 : ℝ) ^ k - 3)) - 3 / (7 * (2 : ℝ) ^ k - 3) := by
  induction ℓ with
  | zero =>
    rw [splitBeta_zero]
    ring
  | succ ℓ ih =>
    rw [splitBeta_succ, ih]
    have h2 : (2 : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (by norm_num)
    have hd : 7 * (2 : ℝ) ^ k - 3 ≠ 0 := (splitDenom_pos k).ne'
    field_simp
    ring

/-- Closed form (`main.tex:746`): `β_{k, k} = 4 / (7 * 2^k - 3)`. -/
theorem splitBeta_self (k : ℕ) :
    splitBeta k k = 4 / (7 * (2 : ℝ) ^ k - 3) := by
  rw [splitBeta_closed]
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hd : 7 * (2 : ℝ) ^ k - 3 ≠ 0 := (splitDenom_pos k).ne'
  calc (1 / (2 : ℝ) ^ k) * (1 + 3 / (7 * (2 : ℝ) ^ k - 3)) - 3 / (7 * (2 : ℝ) ^ k - 3)
      = (1 / (2 : ℝ) ^ k) * ((7 * (2 : ℝ) ^ k) / (7 * (2 : ℝ) ^ k - 3)) -
          3 / (7 * (2 : ℝ) ^ k - 3) := by
            congr 2
            rw [one_add_div hd]
            ring
    _ = 7 / (7 * (2 : ℝ) ^ k - 3) - 3 / (7 * (2 : ℝ) ^ k - 3) := by
            congr 1
            rw [one_div_mul_eq_div, div_div]
            exact mul_div_mul_right 7 (7 * (2 : ℝ) ^ k - 3) h2
    _ = 4 / (7 * (2 : ℝ) ^ k - 3) := by
            rw [← sub_div]; norm_num

end SplitBetaRecurrence

section SplitBundleAndEventBound

variable {V : Type*}

/-- Removing any subset of the independent set `I` from a bundle in a split graph `(K, I)` leaves
a bundle. -/
private lemma isBundle_sdiff_subset_indep [DecidableEq V] {G : SimpleGraph V} {K I : Set V}
    (hKI : G.IsSplitPartition K I) {Q D : Finset V} (hQ : IsBundle G Q)
    (hD : ∀ v ∈ D, v ∈ I) : IsBundle G (Q \ D) := by
  rw [isBundle_iff]
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)
  by_cases hab : a = b
  · have hEq : (⟨a, ha⟩ : ((Q \ D : Finset V) : Set V)) = ⟨b, hb⟩ := Subtype.ext hab
    rw [hEq]
  · have htoK : ∀ (x : V) (hx : x ∈ Q \ D) (y : V) (hy : y ∈ Q) (hxy : x ≠ y),
        ∃ k : V, ∃ (hk : k ∈ Q \ D), k ∈ K ∧
          (G.induce ((Q \ D : Finset V) : Set V)).Reachable
            ⟨x, Finset.mem_coe.mpr hx⟩ ⟨k, Finset.mem_coe.mpr hk⟩ := by
      intro x hx y hy hxy
      rcases hKI.mem_or_mem x with hxK | hxI
      · exact ⟨x, hx, hxK, SimpleGraph.Reachable.refl _⟩
      · obtain ⟨p⟩ := ((isBundle_iff Q).mp hQ) ⟨x, (Finset.mem_sdiff.mp hx).1⟩ ⟨y, hy⟩
        cases p with
        | nil => exact absurd rfl hxy
        | @cons _ z _ hxz _ =>
          have hzI : z.1 ∉ I := fun hzI ↦ hKI.isIndepSet hxI hzI (G.ne_of_adj hxz) hxz
          have hzK : z.1 ∈ K := (hKI.mem_or_mem z.1).resolve_right hzI
          have hzD : z.1 ∉ D := fun hzD ↦ hzI (hD z.1 hzD)
          have hzQD : z.1 ∈ Q \ D := Finset.mem_sdiff.mpr ⟨z.2, hzD⟩
          have hadj : (G.induce ((Q \ D : Finset V) : Set V)).Adj
              ⟨x, Finset.mem_coe.mpr hx⟩ ⟨z.1, Finset.mem_coe.mpr hzQD⟩ := hxz
          exact ⟨z.1, hzQD, hzK, hadj.reachable⟩
    obtain ⟨ka, hkaQD, hkaK, hra⟩ := htoK a (Finset.mem_coe.mp ha) b hb'.1 hab
    obtain ⟨kb, hkbQD, hkbK, hrb⟩ := htoK b (Finset.mem_coe.mp hb) a ha'.1 (Ne.symm hab)
    have hkab : (G.induce ((Q \ D : Finset V) : Set V)).Reachable
        ⟨ka, Finset.mem_coe.mpr hkaQD⟩ ⟨kb, Finset.mem_coe.mpr hkbQD⟩ := by
      by_cases hkeq : ka = kb
      · have hEq : (⟨ka, Finset.mem_coe.mpr hkaQD⟩ : ((Q \ D : Finset V) : Set V)) =
            ⟨kb, Finset.mem_coe.mpr hkbQD⟩ := Subtype.ext hkeq
        rw [hEq]
      · exact SimpleGraph.Adj.reachable (hKI.isClique hkaK hkbK hkeq)
    exact hra.trans (hkab.trans hrb.symm)

/-- Layer-cake identity on a finite set `Q`: writing `∑ v ∈ X, w v` for `X ⊆ Q` in terms of
threshold counts `|(X.filter (y_j ≤ w ·))|`. -/
private lemma sum_eq_layer_cake {Q X : Finset V} (hXQ : X ⊆ Q) (w : V → ℝ) :
    let vals := Q.image w
    let r := vals.card
    let emb : Fin r ↪o ℝ := vals.orderEmbOfFin rfl
    let prev : Fin r → ℝ := fun j ↦ if _ : j.val = 0 then 0 else emb ⟨j.val - 1, by omega⟩
    bundleUtility w X =
      ∑ j : Fin r, (emb j - prev j) * ((X.filter fun v ↦ emb j ≤ w v).card : ℝ) := by
  classical
  intro vals r emb prev
  rw [bundleUtility_eq_sum]
  have hterm : ∀ j : Fin r,
      (emb j - prev j) * ((X.filter fun v ↦ emb j ≤ w v).card : ℝ) =
        ∑ v ∈ X, if emb j ≤ w v then emb j - prev j else 0 := by
    intro j
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hw_mem : w v ∈ vals := Finset.mem_image.mpr ⟨v, hXQ hv, rfl⟩
  let iso := vals.orderIsoOfFin rfl
  let m : Fin r := iso.symm ⟨w v, hw_mem⟩
  have hm_eq : emb m = w v := by
    have h1 : emb m = (iso m).1 := rfl
    rw [h1, iso.apply_symm_apply]
  have hcond : ∀ j : Fin r, (emb j ≤ w v) ↔ j.val ≤ m.val := by
    intro j
    rw [← hm_eq, emb.le_iff_le, Fin.le_def]
  have htele : ∀ t : ℕ, (ht : t < r) →
      (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.val ≤ t, (emb j - prev j)) = emb ⟨t, ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hflt : (Finset.univ.filter fun j : Fin r ↦ j.val ≤ 0) = {⟨0, ht⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hflt, Finset.sum_singleton]
      dsimp only [prev]
      rw [dite_eq_left rfl, sub_zero]
    | succ t ih =>
      intro ht
      have hflt : (Finset.univ.filter fun j : Fin r ↦ j.val ≤ t + 1) =
          insert ⟨t + 1, ht⟩ (Finset.univ.filter fun j : Fin r ↦ j.val ≤ t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨t + 1, ht⟩ : Fin r) ∉ Finset.univ.filter fun j : Fin r ↦ j.val ≤ t := by
        simp
      rw [hflt, Finset.sum_insert hnotmem, ih (by omega)]
      dsimp only [prev]
      rw [dite_eq_right (Nat.succ_ne_zero t)]
      have hsub : (⟨(t + 1) - 1, by omega⟩ : Fin r) = ⟨t, by omega⟩ := Fin.ext (by simp)
      rw [hsub]
      ring
  have hsum_eq : (∑ j : Fin r, if emb j ≤ w v then emb j - prev j else 0) =
      ∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.val ≤ m.val, (emb j - prev j) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcond j
  rw [hsum_eq, htele m.val m.isLt, Fin.eta, hm_eq]

/-- Threshold-to-utility bound: if `P ⊆ Q`, `0 ≤ w v ≤ M` on `Q`, and `|Q_θ| ≤ 2 * |P_θ| + 1` for
every threshold `θ`, then `w(Q) ≤ 2 * w(P) + M`. -/
private lemma utility_le_two_mul_add_max_of_threshold {Q P : Finset V}
    (hPQ : P ⊆ Q) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v ∈ Q, w v ≤ M)
    (hthr : ∀ θ : ℝ, (Q.filter fun v ↦ θ ≤ w v).card ≤ 2 * (P.filter fun v ↦ θ ≤ w v).card + 1) :
    bundleUtility w Q ≤ 2 * bundleUtility w P + M := by
  classical
  let vals := Q.image w
  let r := vals.card
  let emb : Fin r ↪o ℝ := vals.orderEmbOfFin rfl
  let prev : Fin r → ℝ := fun j ↦ if h : j.val = 0 then 0 else emb ⟨j.val - 1, by omega⟩
  have hQ_lc := sum_eq_layer_cake (Subset.rfl : Q ⊆ Q) w
  have hP_lc := sum_eq_layer_cake hPQ w
  dsimp only at hQ_lc hP_lc
  rw [hQ_lc, hP_lc]
  have hdiff_nonneg : ∀ j : Fin r, 0 ≤ emb j - prev j := by
    intro j
    dsimp only [prev]
    by_cases h0 : j.val = 0
    · rw [dite_eq_left h0, sub_zero]
      have hmem : emb j ∈ vals := vals.orderEmbOfFin_mem rfl j
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      exact hv ▸ hw v
    · rw [dite_eq_right h0]
      have hle : (⟨j.val - 1, by omega⟩ : Fin r) ≤ j := Fin.mk_le_mk.mpr (by omega)
      linarith [emb.monotone hle]
  have hsum_le : ∑ j : Fin r, (emb j - prev j) * ((Q.filter fun v ↦ emb j ≤ w v).card : ℝ) ≤
      ∑ j : Fin r, (emb j - prev j) * (2 * ((P.filter fun v ↦ emb j ≤ w v).card : ℝ) + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hc : ((Q.filter fun v ↦ emb j ≤ w v).card : ℝ) ≤
        2 * ((P.filter fun v ↦ emb j ≤ w v).card : ℝ) + 1 := by exact_mod_cast hthr (emb j)
    exact mul_le_mul_of_nonneg_left hc (hdiff_nonneg j)
  have hsum_rhs : ∑ j : Fin r, (emb j - prev j) *
        (2 * ((P.filter fun v ↦ emb j ≤ w v).card : ℝ) + 1) =
      2 * (∑ j : Fin r, (emb j - prev j) * ((P.filter fun v ↦ emb j ≤ w v).card : ℝ)) +
        ∑ j : Fin r, (emb j - prev j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_diff_le : ∑ j : Fin r, (emb j - prev j) ≤ M := by
    by_cases hr0 : r = 0
    · have : IsEmpty (Fin r) := by rw [hr0]; infer_instance
      simp [hM0]
    · have htele : ∀ t : ℕ, (ht : t < r) →
          (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.val ≤ t, (emb j - prev j)) =
            emb ⟨t, ht⟩ := by
        intro t
        induction t with
        | zero =>
          intro ht
          have hflt : (Finset.univ.filter fun j : Fin r ↦ j.val ≤ 0) = {⟨0, ht⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rw [hflt, Finset.sum_singleton]
          dsimp only [prev]
          rw [dite_eq_left rfl, sub_zero]
        | succ t ih =>
          intro ht
          have hflt : (Finset.univ.filter fun j : Fin r ↦ j.val ≤ t + 1) =
              insert ⟨t + 1, ht⟩ (Finset.univ.filter fun j : Fin r ↦ j.val ≤ t) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnotmem : (⟨t + 1, ht⟩ : Fin r) ∉
              Finset.univ.filter fun j : Fin r ↦ j.val ≤ t := by simp
          rw [hflt, Finset.sum_insert hnotmem, ih (by omega)]
          dsimp only [prev]
          rw [dite_eq_right (Nat.succ_ne_zero t)]
          have hsub : (⟨(t + 1) - 1, by omega⟩ : Fin r) = ⟨t, by omega⟩ := Fin.ext (by simp)
          rw [hsub]
          ring
      have hall : (Finset.univ : Finset (Fin r)) =
          Finset.univ.filter fun j : Fin r ↦ j.val ≤ r - 1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; omega
      rw [hall, htele (r - 1) (by omega)]
      have hmem : emb ⟨r - 1, by omega⟩ ∈ vals := vals.orderEmbOfFin_mem rfl ⟨r - 1, by omega⟩
      obtain ⟨v, hvQ, hv⟩ := Finset.mem_image.mp hmem
      exact hv ▸ hM v hvQ
  linarith

/-- Event-log threshold bound: if `Q ∩ If` is processed by a nodup event log `events` with no two
consecutive `false` entries and every `true` entry maximizing `w` among remaining vertices, then
`|Q_θ| ≤ 2 * |P_θ| + 1` for every `θ : ℝ`. -/
private lemma threshold_card_le_of_event_log [DecidableEq V] {Q P If : Finset V}
    {w : V → ℝ} {events : List (V × Bool)}
    (hnodup : (events.map Prod.fst).Nodup)
    (hdom : ∀ v, v ∈ Q ∩ If ↔ v ∈ events.map Prod.fst)
    (hP_mem : ∀ v ∈ Q, v ∈ P ↔ v ∉ If ∨ (v, true) ∈ events)
    (hno_consec : ∀ (t : ℕ) (ht : t + 1 < events.length),
      (events[t]'(by omega)).2 = false → (events[t + 1]'ht).2 = true)
    (hgreedy : ∀ (t₁ t₂ : ℕ) (_ : t₁ < t₂) (h2 : t₂ < events.length),
      (events[t₁]'(by omega)).2 = true → w (events[t₂]'h2).1 ≤ w (events[t₁]'(by omega)).1)
    (θ : ℝ) :
    (Q.filter fun v ↦ θ ≤ w v).card ≤ 2 * (P.filter fun v ↦ θ ≤ w v).card + 1 := by
  let L := events.length
  let Gains : Finset (Fin L) := Finset.univ.filter fun t : Fin L ↦
    θ ≤ w (events[t.val]'t.isLt).1 ∧ (events[t.val]'t.isLt).2 = true
  let Losses : Finset (Fin L) := Finset.univ.filter fun t : Fin L ↦
    θ ≤ w (events[t.val]'t.isLt).1 ∧ (events[t.val]'t.isLt).2 = false
  have hloss_le : Losses.card ≤ Gains.card + 1 := by
    by_cases hemp : Losses = ∅
    · rw [hemp, Finset.card_empty]; omega
    · have hne : Losses.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let tmax : Fin L := Losses.max' hne
      have htmax_mem : tmax ∈ Losses := Finset.max'_mem Losses hne
      have htmax_w : θ ≤ w (events[tmax.val]'tmax.isLt).1 := (Finset.mem_filter.mp htmax_mem).2.1
      have htmax_f : (events[tmax.val]'tmax.isLt).2 = false := (Finset.mem_filter.mp htmax_mem).2.2
      have hcard_er : (Losses.erase tmax).card ≤ Gains.card := by
        refine Finset.card_le_card_of_injOn (fun t : Fin L ↦
            if ht : t.val + 1 < L then ⟨t.val + 1, ht⟩ else t) ?_ ?_
        · intro t ht
          have ht_er := Finset.mem_erase.mp ht
          have ht_le : t ≤ tmax := Finset.le_max' Losses t ht_er.2
          have ht_lt : t < tmax := lt_of_le_of_ne ht_le ht_er.1
          have ht1_lt : t.val + 1 < L := by have := tmax.isLt; omega
          simp only [Finset.mem_coe, dite_eq_left ht1_lt]
          have ht_f : (events[t.val]'t.isLt).2 = false := (Finset.mem_filter.mp ht_er.2).2.2
          have ht1_t : (events[t.val + 1]'ht1_lt).2 = true := hno_consec t.val ht1_lt ht_f
          have ht1_lt_max : t.val + 1 < tmax.val := by
            by_contra hge
            have heq : t.val + 1 = tmax.val := by omega
            have h1 : (events[t.val + 1]'ht1_lt).2 = (events[tmax.val]'tmax.isLt).2 := by
              congr 1; simp [heq]
            rw [ht1_t, htmax_f] at h1
            exact Bool.noConfusion h1
          have hw_ge : θ ≤ w (events[t.val + 1]'ht1_lt).1 :=
            htmax_w.trans (hgreedy (t.val + 1) tmax.val ht1_lt_max tmax.isLt ht1_t)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ge, ht1_t⟩
        · intro a ha b hb hab
          have ha_lt : a < tmax :=
            lt_of_le_of_ne (Finset.le_max' Losses a (Finset.mem_erase.mp ha).2)
              (Finset.mem_erase.mp ha).1
          have hb_lt : b < tmax :=
            lt_of_le_of_ne (Finset.le_max' Losses b (Finset.mem_erase.mp hb).2)
              (Finset.mem_erase.mp hb).1
          have ha1 : a.val + 1 < L := by have := tmax.isLt; omega
          have hb1 : b.val + 1 < L := by have := tmax.isLt; omega
          simp only [dite_eq_left ha1, dite_eq_left hb1] at hab
          have hv' := congrArg Fin.val hab
          dsimp only at hv'
          exact Fin.ext (by omega)
      have hadd := Finset.card_erase_add_one htmax_mem
      omega
  have hidx_inj : ∀ a b : Fin L, (events[a.val]'a.isLt).1 = (events[b.val]'b.isLt).1 → a = b := by
    intro a b hab
    have hnodup' := List.nodup_iff_injective_getElem.mp hnodup
    have ha_lt : a.val < (events.map Prod.fst).length := by rw [List.length_map]; exact a.isLt
    have hb_lt : b.val < (events.map Prod.fst).length := by rw [List.length_map]; exact b.isLt
    have heq : (events.map Prod.fst)[a.val]'ha_lt = (events.map Prod.fst)[b.val]'hb_lt := by
      simpa using hab
    have hfin : (⟨a.val, ha_lt⟩ : Fin (events.map Prod.fst).length) = ⟨b.val, hb_lt⟩ :=
      hnodup' heq
    exact Fin.ext (congrArg (fun x : Fin (events.map Prod.fst).length ↦ x.val) hfin)
  have hQI_card : ((Q ∩ If).filter fun v ↦ θ ≤ w v).card = Gains.card + Losses.card := by
    have hdisj : Disjoint Gains Losses := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      simp_all
    rw [← Finset.card_union_of_disjoint hdisj]
    refine (Finset.card_bij (fun (t : Fin L) _ ↦ (events[t.val]'t.isLt).1) ?_ ?_ ?_).symm
    · intro t ht
      have hw_t : θ ≤ w (events[t.val]'t.isLt).1 := by
        rcases Finset.mem_union.mp ht with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      have hmem : (events[t.val]'t.isLt).1 ∈ events.map Prod.fst :=
        List.mem_map.mpr ⟨events[t.val]'t.isLt, List.getElem_mem t.isLt, rfl⟩
      exact Finset.mem_filter.mpr ⟨(hdom _).mpr hmem, hw_t⟩
    · intro a _ b _ hab; exact hidx_inj a b hab
    · intro v hv
      have hv_dom : v ∈ events.map Prod.fst := (hdom v).mp (Finset.mem_filter.mp hv).1
      have hv_w : θ ≤ w v := (Finset.mem_filter.mp hv).2
      obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hv_dom
      obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.mp he_mem
      refine ⟨⟨idx, hidx⟩, ?_, by rw [he_eq]⟩
      cases h2 : (events[idx]'hidx).2
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he_eq]; exact hv_w, h2⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he_eq]; exact hv_w, h2⟩)
  have hPI_card : Gains.card ≤ ((P ∩ If).filter fun v ↦ θ ≤ w v).card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin L ↦ (events[t.val]'t.isLt).1) ?_ ?_
    · intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      have hmem_fst : (events[t.val]'t.isLt).1 ∈ events.map Prod.fst :=
        List.mem_map.mpr ⟨events[t.val]'t.isLt, List.getElem_mem t.isLt, rfl⟩
      have hvQI : (events[t.val]'t.isLt).1 ∈ Q ∩ If := (hdom _).mpr hmem_fst
      have hpair : ((events[t.val]'t.isLt).1, true) ∈ events := by
        have : ((events[t.val]'t.isLt).1, true) = events[t.val]'t.isLt := by
          ext <;> simp [ht'.2]
        rw [this]
        exact List.getElem_mem t.isLt
      have hvP : (events[t.val]'t.isLt).1 ∈ P :=
        (hP_mem _ (Finset.mem_inter.mp hvQI).1).mpr (Or.inr hpair)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨hvP, (Finset.mem_inter.mp hvQI).2⟩, ht'.1⟩
    · intro a _ b _ hab; exact hidx_inj a b hab
  have hQ_split : (Q.filter fun v ↦ θ ≤ w v).card =
      ((Q \ If).filter fun v ↦ θ ≤ w v).card + ((Q ∩ If).filter fun v ↦ θ ≤ w v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_inter]; tauto
    · exact (Finset.disjoint_sdiff_inter Q If).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
  have hP_split : (P.filter fun v ↦ θ ≤ w v).card =
      ((P \ If).filter fun v ↦ θ ≤ w v).card + ((P ∩ If).filter fun v ↦ θ ≤ w v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_inter]; tauto
    · exact (Finset.disjoint_sdiff_inter P If).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
  have hQdiff_le : ((Q \ If).filter fun v ↦ θ ≤ w v).card ≤
      ((P \ If).filter fun v ↦ θ ≤ w v).card := by
    refine Finset.card_le_card fun v hv ↦ ?_
    have hv' := Finset.mem_filter.mp hv
    have hvQ := (Finset.mem_sdiff.mp hv'.1).1
    have hvnotI := (Finset.mem_sdiff.mp hv'.1).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(hP_mem v hvQ).mpr (Or.inl hvnotI), hvnotI⟩, hv'.2⟩
  omega

end SplitBundleAndEventBound

section ClaimsAndTheorems

variable {V : Type*}

/-- Alternating leaf-assignment merge step used in Claim 2: given `m ≥ 1` packings `R` where each
vertex of `I` appears in exactly two packings, resolves all overlaps in `I` while preserving
`K`-coverage and retaining `u_i(P) ≥ (u_i(Q) - M_i) / 2` on every bundle. -/
private lemma alternating_merge [Finite V] {G : SimpleGraph V} {K I : Set V}
    (hKI : G.IsSplitPartition K I) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : Fin m → V → ℝ) (hu : ∀ i v, 0 ≤ u i v)
    (M : Fin m → ℝ) (hM0 : ∀ i, 0 ≤ M i) (hM : ∀ i v, u i v ≤ M i)
    (R : Fin m → GraphPacking G n)
    (hcovK : ∀ i : Fin m, ∀ w ∈ K, ∃ r : Fin n, w ∈ (R i).bundle r)
    (htwo : ∀ v ∈ I, ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
      ∀ i : Fin m, (∃ r : Fin n, v ∈ (R i).bundle r) ↔ i = i₁ ∨ i = i₂) :
    ∃ S : Fin m → GraphPacking G n,
      (∀ i : Fin m, ∀ r : Fin n,
        (bundleUtility (u i) ((R i).bundle r) - M i) / 2 ≤
          bundleUtility (u i) ((S i).bundle r)) ∧
      (∀ v ∈ I, ∃! i : Fin m, ∃ r : Fin n, v ∈ (S i).bundle r) ∧
      (∀ i : Fin m, ∀ w ∈ K, ∃ r : Fin n, w ∈ (S i).bundle r) := by
  classical
  let _ := Fintype.ofFinite V
  let If : Finset V := I.toFinset
  have hIf : ∀ v, v ∈ If ↔ v ∈ I := fun v ↦ Set.mem_toFinset
  let Slot := Fin m × Fin n
  let s0 : Slot := (⟨0, hm⟩, ⟨0, hn⟩)
  let slotsOf : V → Finset Slot := fun v ↦
    Finset.univ.filter fun s : Slot ↦ v ∈ (R s.1).bundle s.2
  have hslots_card : ∀ v ∈ If, (slotsOf v).card = 2 := by
    intro v hv
    obtain ⟨i₁, i₂, hi12, hiff⟩ := htwo v ((hIf v).mp hv)
    obtain ⟨r₁, hr₁⟩ := (hiff i₁).mpr (Or.inl rfl)
    obtain ⟨r₂, hr₂⟩ := (hiff i₂).mpr (Or.inr rfl)
    have hs12 : ((i₁, r₁) : Slot) ≠ (i₂, r₂) := fun h ↦ hi12 (congrArg Prod.fst h)
    have hEq : slotsOf v = {(i₁, r₁), (i₂, r₂)} := by
      ext s
      simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hs
        rcases (hiff s.1).mp ⟨s.2, hs⟩ with h1 | h2
        · left
          have h2' : s.2 = r₁ := (R s.1).eq_of_mem_bundle hs (h1.symm ▸ hr₁)
          exact Prod.ext h1 h2'
        · right
          have h2' : s.2 = r₂ := (R s.1).eq_of_mem_bundle hs (h2.symm ▸ hr₂)
          exact Prod.ext h2 h2'
      · rintro (rfl | rfl)
        · exact hr₁
        · exact hr₂
    rw [hEq, Finset.card_pair hs12]
  let unass (assigned : Finset V) (s : Slot) : Finset V :=
    ((R s.1).bundle s.2 ∩ If) \ assigned
  -- Inductive step maintaining chronological event logs on all slots.
  have hrun : ∀ k : ℕ, k ≤ If.card →
      ∃ (assigned : Finset V) (owner : V → Slot) (logs : Slot → List (V × Bool))
        (focus : Option Slot),
        assigned ⊆ If ∧ assigned.card = k ∧
        (∀ v ∈ assigned, owner v ∈ slotsOf v) ∧
        (∀ s : Slot, ((logs s).map Prod.fst).Nodup) ∧
        (∀ s : Slot, ∀ v, v ∈ (R s.1).bundle s.2 ∩ assigned ↔ v ∈ (logs s).map Prod.fst) ∧
        (∀ s : Slot, ∀ v ∈ (R s.1).bundle s.2 ∩ assigned,
          (v, true) ∈ logs s ↔ owner v = s) ∧
        (∀ s : Slot, ∀ (t : ℕ) (ht : t + 1 < (logs s).length),
          ((logs s)[t]'(by omega)).2 = false → ((logs s)[t + 1]'ht).2 = true) ∧
        (∀ s : Slot, ∀ (t₁ t₂ : ℕ) (_ : t₁ < t₂) (h2 : t₂ < (logs s).length),
          ((logs s)[t₁]'(by omega)).2 = true →
            u s.1 ((logs s)[t₂]'h2).1 ≤ u s.1 ((logs s)[t₁]'(by omega)).1) ∧
        (∀ s : Slot, ∀ (t : ℕ) (ht : t < (logs s).length),
          ((logs s)[t]'ht).2 = true →
            ∀ w ∈ unass assigned s, u s.1 w ≤ u s.1 ((logs s)[t]'ht).1) ∧
        (∀ s : Slot, focus ≠ some s →
          ∀ (hne : 0 < (logs s).length),
            ((logs s)[(logs s).length - 1]'(by omega)).2 = false →
              unass assigned s = ∅) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, fun _ ↦ s0, fun _ ↦ [], none, Finset.empty_subset If, rfl,
        fun _ hv ↦ absurd hv (Finset.notMem_empty _),
        fun _ ↦ List.nodup_nil,
        fun _ _ ↦ by simp,
        fun _ _ hv ↦ by simp at hv,
        fun _ _ ht ↦ by simp at ht,
        fun _ _ _ _ h2 ↦ by simp at h2,
        fun _ _ ht ↦ by simp at ht,
        fun _ _ hne ↦ by simp at hne⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨assigned, owner, logs, focus, hass_sub, hass_card, hown_in, hnodup, hdom,
        htrue_iff, hno_consec, hgreedy_log, hgreedy_un, hlast_emp⟩ := ih (Nat.le_of_succ_le hk_le)
      -- Choose the active slot `s`: prefer `focus` if it has unassigned vertices.
      have hex_slot : ∃ s : Slot, (unass assigned s).Nonempty ∧
          ∀ t : Slot, t ≠ s → ∀ (hne : 0 < (logs t).length),
            ((logs t)[(logs t).length - 1]'(by omega)).2 = false → unass assigned t = ∅ := by
        cases hfc : focus with
        | none =>
          have hrem : (If \ assigned).Nonempty := by
            have hc := Finset.card_sdiff_of_subset hass_sub
            exact Finset.card_pos.mp (by omega)
          obtain ⟨w, hw⟩ := hrem
          have hwI : w ∈ If := (Finset.mem_sdiff.mp hw).1
          have hwnot : w ∉ assigned := (Finset.mem_sdiff.mp hw).2
          have hsl_ne : (slotsOf w).Nonempty :=
            Finset.card_pos.mp (by rw [hslots_card w hwI]; omega)
          obtain ⟨s, hs⟩ := hsl_ne
          have hws : w ∈ unass assigned s := Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hs).2, hwI⟩, hwnot⟩
          exact ⟨s, ⟨w, hws⟩, fun t _ hne hf ↦ hlast_emp t (by simp [hfc]) hne hf⟩
        | some s₀ =>
          by_cases hne0 : (unass assigned s₀).Nonempty
          · refine ⟨s₀, hne0, fun t ht hne hf ↦ ?_⟩
            exact hlast_emp t (by simp [hfc, ht.symm]) hne hf
          · have hemp0 : unass assigned s₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne0
            have hrem : (If \ assigned).Nonempty := by
              have hc := Finset.card_sdiff_of_subset hass_sub
              exact Finset.card_pos.mp (by omega)
            obtain ⟨w, hw⟩ := hrem
            have hwI : w ∈ If := (Finset.mem_sdiff.mp hw).1
            have hwnot : w ∉ assigned := (Finset.mem_sdiff.mp hw).2
            have hsl_ne : (slotsOf w).Nonempty :=
              Finset.card_pos.mp (by rw [hslots_card w hwI]; omega)
            obtain ⟨s, hs⟩ := hsl_ne
            have hws : w ∈ unass assigned s := Finset.mem_sdiff.mpr
              ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hs).2, hwI⟩, hwnot⟩
            refine ⟨s, ⟨w, hws⟩, fun t _ hne hf ↦ ?_⟩
            by_cases ht0 : t = s₀
            · exact ht0 ▸ hemp0
            · exact hlast_emp t (by simp [hfc, Ne.symm ht0]) hne hf
      obtain ⟨s, hs_ne, hother_emp⟩ := hex_slot
      -- Pick `v ∈ unass assigned s` maximizing `u s.1 v`.
      obtain ⟨v, hv_un, hv_max⟩ := Finset.exists_max_image (unass assigned s) (u s.1) hs_ne
      have hv_Rs : v ∈ (R s.1).bundle s.2 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv_un).1).1
      have hv_If : v ∈ If := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv_un).1).2
      have hv_not_ass : v ∉ assigned := (Finset.mem_sdiff.mp hv_un).2
      have hs_in : s ∈ slotsOf v := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hv_Rs⟩
      -- Find the unique other slot `s' ≠ s` containing `v`.
      have hcard_er : ((slotsOf v).erase s).card = 1 := by
        rw [Finset.card_erase_of_mem hs_in, hslots_card v hv_If]
      obtain ⟨s', hs'_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hs'_er : s' ∈ (slotsOf v).erase s := by rw [hs'_eq]; simp
      have hs'_ne : s' ≠ s := (Finset.mem_erase.mp hs'_er).1
      have hs'_in : s' ∈ slotsOf v := (Finset.mem_erase.mp hs'_er).2
      have hv_Rs' : v ∈ (R s'.1).bundle s'.2 := (Finset.mem_filter.mp hs'_in).2
      have hslots_pair : ∀ t : Slot, v ∈ (R t.1).bundle t.2 ↔ t = s ∨ t = s' := by
        intro t
        constructor
        · intro hvt
          have ht_in : t ∈ slotsOf v := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hvt⟩
          by_cases hts : t = s
          · exact Or.inl hts
          · right
            have : t ∈ (slotsOf v).erase s := Finset.mem_erase.mpr ⟨hts, ht_in⟩
            rw [hs'_eq, Finset.mem_singleton] at this
            exact this
        · rintro (rfl | rfl)
          · exact hv_Rs
          · exact hv_Rs'
      have hv_un_s' : v ∈ unass assigned s' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hv_Rs', hv_If⟩, hv_not_ass⟩
      -- Crucial: `logs s'` cannot end in `false` because `v ∈ unass assigned s'`.
      have hs'_last_not_false : ∀ (hne : 0 < (logs s').length),
          ((logs s')[(logs s').length - 1]'(by omega)).2 = true := by
        intro hne
        cases hval : ((logs s')[(logs s').length - 1]'(by omega)).2
        · exfalso
          have hemp := hother_emp s' hs'_ne hne hval
          rw [hemp] at hv_un_s'
          exact Finset.notMem_empty v hv_un_s'
        · rfl
      -- Update state.
      let assigned' : Finset V := insert v assigned
      let owner' : V → Slot := fun x ↦ if x = v then s else owner x
      let logs' : Slot → List (V × Bool) := fun t ↦
        if t = s then logs s ++ [(v, true)]
        else if t = s' then logs s' ++ [(v, false)]
        else logs t
      have hlogs'_s : logs' s = logs s ++ [(v, true)] := by simp [logs']
      have hlogs'_s' : logs' s' = logs s' ++ [(v, false)] := by simp [logs', hs'_ne]
      have hlogs'_other : ∀ t : Slot, t ≠ s → t ≠ s' → logs' t = logs t := fun t h1 h2 ↦ by
        simp [logs', h1, h2]
      have hunass_sub : ∀ t : Slot, unass assigned' t ⊆ unass assigned t := fun t ↦
        Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert v assigned)
      refine ⟨assigned', owner', logs', some s',
        Finset.insert_subset_iff.mpr ⟨hv_If, hass_sub⟩,
        by rw [Finset.card_insert_of_notMem hv_not_ass, hass_card],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- `owner' x ∈ slotsOf x`
        intro x hx
        dsimp only [owner']
        rcases Finset.mem_insert.mp hx with rfl | hxa
        · rw [ite_eq_left rfl]; exact hs_in
        · have hne : x ≠ v := fun h ↦ hv_not_ass (h ▸ hxa)
          rw [ite_eq_right hne]; exact hown_in x hxa
      · -- `((logs' t).map Prod.fst).Nodup`
        intro t
        by_cases hts : t = s
        · subst hts
          rw [hlogs'_s, List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnodup t, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
          have hy' : y = v := List.mem_singleton.mp hy
          rw [hy'] at hxy
          have : v ∈ (R t.1).bundle t.2 ∩ assigned := (hdom t v).mpr (hxy ▸ hx)
          exact hv_not_ass (Finset.mem_inter.mp this).2
        · by_cases hts' : t = s'
          · subst hts'
            rw [hlogs'_s', List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hnodup t, List.nodup_singleton v, fun x hx y hy hxy ↦ ?_⟩
            have hy' : y = v := List.mem_singleton.mp hy
            rw [hy'] at hxy
            have : v ∈ (R t.1).bundle t.2 ∩ assigned := (hdom t v).mpr (hxy ▸ hx)
            exact hv_not_ass (Finset.mem_inter.mp this).2
          · rw [hlogs'_other t hts hts']; exact hnodup t
      · -- Domain characterization `hdom`
        intro t x
        by_cases hts : t = s
        · subst hts
          rw [hlogs'_s, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
            ← hdom t x]
          simp only [assigned', Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxR, rfl | hxa⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨hxR, hxa⟩
          · rintro (⟨hxR, hxa⟩ | rfl)
            · exact ⟨hxR, Or.inr hxa⟩
            · exact ⟨hv_Rs, Or.inl rfl⟩
        · by_cases hts' : t = s'
          · subst hts'
            rw [hlogs'_s', List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
              ← hdom t x]
            simp only [assigned', Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxR, rfl | hxa⟩
              · exact Or.inr rfl
              · exact Or.inl ⟨hxR, hxa⟩
            · rintro (⟨hxR, hxa⟩ | rfl)
              · exact ⟨hxR, Or.inr hxa⟩
              · exact ⟨hv_Rs', Or.inl rfl⟩
          · rw [hlogs'_other t hts hts', ← hdom t x]
            simp only [assigned', Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxR, rfl | hxa⟩
              · rcases (hslots_pair t).mp hxR with rfl | rfl
                · exact absurd rfl hts
                · exact absurd rfl hts'
              · exact ⟨hxR, hxa⟩
            · rintro ⟨hxR, hxa⟩; exact ⟨hxR, Or.inr hxa⟩
      · -- `(x, true) ∈ logs' t ↔ owner' x = t`
        intro t x hx
        have hxR : x ∈ (R t.1).bundle t.2 := (Finset.mem_inter.mp hx).1
        have hxass : x ∈ insert v assigned := (Finset.mem_inter.mp hx).2
        by_cases hxv : x = v
        · subst hxv
          have hnot_old : (x, true) ∉ logs t := fun hmem ↦
            hv_not_ass (Finset.mem_inter.mp
              ((hdom t x).mpr (List.mem_map.mpr ⟨(x, true), hmem, rfl⟩))).2
          dsimp only [owner']
          rw [ite_eq_left rfl]
          rcases (hslots_pair t).mp hxR with rfl | rfl
          · rw [hlogs'_s, List.mem_append, List.mem_singleton]; simp
          · rw [hlogs'_s', List.mem_append, List.mem_singleton]; simp [hnot_old, hs'_ne.symm]
        · have hxa : x ∈ assigned := (Finset.mem_insert.mp hxass).resolve_left hxv
          dsimp only [owner']
          rw [ite_eq_right hxv]
          have hold := htrue_iff t x (Finset.mem_inter.mpr ⟨hxR, hxa⟩)
          by_cases hts : t = s
          · subst hts
            rw [hlogs'_s, List.mem_append, List.mem_singleton, ← hold]
            simp [hxv]
          · by_cases hts' : t = s'
            · subst hts'
              rw [hlogs'_s', List.mem_append, List.mem_singleton, ← hold]
              simp [hxv]
            · rw [hlogs'_other t hts hts']; exact hold
      · -- No two consecutive `false` entries
        intro t i hi hif
        by_cases hts : t = s
        · subst hts
          simp only [hlogs'_s, List.length_append, List.length_singleton] at hi hif ⊢
          by_cases hil : i + 1 < (logs t).length
          · rw [List.getElem_append_left (by omega)] at hif
            rw [List.getElem_append_left hil]
            exact hno_consec t i hil hif
          · have hi1 : i + 1 = (logs t).length := by omega
            rw [List.getElem_append_right (by omega)]
            simp [hi1]
        · by_cases hts' : t = s'
          · subst hts'
            simp only [hlogs'_s', List.length_append, List.length_singleton] at hi hif ⊢
            by_cases hil : i + 1 < (logs t).length
            · rw [List.getElem_append_left (by omega)] at hif
              rw [List.getElem_append_left hil]
              exact hno_consec t i hil hif
            · exfalso
              have hi_last : i = (logs t).length - 1 := by omega
              have hne : 0 < (logs t).length := by omega
              rw [List.getElem_append_left (by omega)] at hif
              have ht_true := hs'_last_not_false hne
              have heq : ((logs t)[i]'(by omega)).2 =
                  ((logs t)[(logs t).length - 1]'(by omega)).2 := by
                congr 1; simp [hi_last]
              rw [hif, ht_true] at heq
              exact Bool.noConfusion heq
          · simp only [hlogs'_other t hts hts'] at hi hif ⊢
            exact hno_consec t i hi hif
      · -- Greedy max within `logs' t`
        intro t t₁ t₂ h12 h2 ht1
        by_cases hts : t = s
        · subst hts
          simp only [hlogs'_s, List.length_append, List.length_singleton] at h2 ht1 ⊢
          have ht1_lt : t₁ < (logs t).length := by omega
          rw [List.getElem_append_left ht1_lt] at ht1 ⊢
          by_cases ht2_lt : t₂ < (logs t).length
          · rw [List.getElem_append_left ht2_lt]
            exact hgreedy_log t t₁ t₂ h12 ht2_lt ht1
          · have ht2_eq : t₂ = (logs t).length := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [ht2_eq, Nat.sub_self, List.getElem_singleton]
            exact hgreedy_un t t₁ ht1_lt ht1 v hv_un
        · by_cases hts' : t = s'
          · subst hts'
            simp only [hlogs'_s', List.length_append, List.length_singleton] at h2 ht1 ⊢
            have ht1_lt : t₁ < (logs t).length := by omega
            rw [List.getElem_append_left ht1_lt] at ht1 ⊢
            by_cases ht2_lt : t₂ < (logs t).length
            · rw [List.getElem_append_left ht2_lt]
              exact hgreedy_log t t₁ t₂ h12 ht2_lt ht1
            · have ht2_eq : t₂ = (logs t).length := by omega
              rw [List.getElem_append_right (by omega)]
              simp only [ht2_eq, Nat.sub_self, List.getElem_singleton]
              exact hgreedy_un t t₁ ht1_lt ht1 v hv_un_s'
          · simp only [hlogs'_other t hts hts'] at h2 ht1 ⊢
            exact hgreedy_log t t₁ t₂ h12 h2 ht1
      · -- Greedy max against remaining unassigned vertices
        intro t i hi hit w hw
        have hw_old : w ∈ unass assigned t := hunass_sub t hw
        by_cases hts : t = s
        · subst hts
          simp only [hlogs'_s, List.length_append, List.length_singleton] at hi hit ⊢
          by_cases hil : i < (logs t).length
          · rw [List.getElem_append_left hil] at hit ⊢
            exact hgreedy_un t i hil hit w hw_old
          · have hieq : i = (logs t).length := by omega
            rw [List.getElem_append_right (by omega)]
            simp only [hieq, Nat.sub_self, List.getElem_singleton]
            exact hv_max w hw_old
        · by_cases hts' : t = s'
          · subst hts'
            simp only [hlogs'_s', List.length_append, List.length_singleton] at hi hit ⊢
            by_cases hil : i < (logs t).length
            · rw [List.getElem_append_left hil] at hit ⊢
              exact hgreedy_un t i hil hit w hw_old
            · exfalso
              have hieq : i = (logs t).length := by omega
              rw [List.getElem_append_right (by omega)] at hit
              simp only [hieq, Nat.sub_self, List.getElem_singleton] at hit
              exact Bool.noConfusion hit
          · simp only [hlogs'_other t hts hts'] at hi hit ⊢
            exact hgreedy_un t i hi hit w hw_old
      · -- Last-event invariant for `focus' = some s'`
        intro t hne_fc hne hf
        have hts' : t ≠ s' := fun h ↦ hne_fc (by simp [h])
        by_cases hts : t = s
        · subst hts
          exfalso
          simp only [hlogs'_s, List.length_append, List.length_singleton] at hf
          rw [List.getElem_append_right (by omega)] at hf
          simp at hf
        · simp only [hlogs'_other t hts hts'] at hne hf
          have hemp := hother_emp t hts hne hf
          exact Finset.subset_empty.mp (hemp ▸ hunass_sub t)
  -- Run until `k = If.card`, so `assigned = If`.
  obtain ⟨assigned, owner, logs, _, hass_sub, hass_card, hown_in, hnodup, hdom,
    htrue_iff, hno_consec, hgreedy_log, _, _⟩ := hrun If.card (le_refl If.card)
  have hass_eq : assigned = If := Finset.eq_of_subset_of_card_le hass_sub hass_card.ge
  rw [hass_eq] at hown_in hdom htrue_iff
  -- Construct the output packings `S`.
  let S_b : Fin m → Fin n → Finset V := fun i r ↦
    (R i).bundle r \ ((R i).bundle r ∩ If).filter fun v ↦ owner v ≠ (i, r)
  let S : Fin m → GraphPacking G n := fun i ↦
    { bundle := S_b i
      isBundle := fun r ↦
        isBundle_sdiff_subset_indep hKI ((R i).isBundle r) fun v hv ↦
          (hIf v).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2
      pairwiseDisjoint := fun a b hab ↦
        ((R i).pairwiseDisjoint hab).mono Finset.sdiff_subset Finset.sdiff_subset }
  refine ⟨S, ?_, ?_, ?_⟩
  · -- Utility lower bound via threshold counting + layer-cake summation.
    intro i r
    have hP_sub : (S i).bundle r ⊆ (R i).bundle r := Finset.sdiff_subset
    have hP_mem : ∀ v ∈ (R i).bundle r, v ∈ (S i).bundle r ↔ v ∉ If ∨ (v, true) ∈ logs (i, r) := by
      intro v hvR
      change v ∈ S_b i r ↔ _
      simp only [S_b, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter, not_and]
      by_cases hvI : v ∈ If
      · have ht := htrue_iff (i, r) v (Finset.mem_inter.mpr ⟨hvR, hvI⟩)
        constructor
        · intro h
          right
          exact ht.mpr (not_not.mp (h.2 ⟨hvR, hvI⟩))
        · intro h
          have htr : (v, true) ∈ logs (i, r) := h.resolve_left (not_not.mpr hvI)
          exact ⟨hvR, fun _ hne ↦ hne (ht.mp htr)⟩
      · constructor
        · intro _; exact Or.inl hvI
        · intro _; exact ⟨hvR, fun h ↦ absurd h.2 hvI⟩
    have hthr : ∀ θ : ℝ,
        (((R i).bundle r).filter fun v ↦ θ ≤ u i v).card ≤
          2 * (((S i).bundle r).filter fun v ↦ θ ≤ u i v).card + 1 := fun θ ↦
      threshold_card_le_of_event_log (hnodup (i, r)) (hdom (i, r)) hP_mem
        (hno_consec (i, r)) (hgreedy_log (i, r)) θ
    have hbd := utility_le_two_mul_add_max_of_threshold hP_sub (hu i) (hM0 i)
      (fun v _ ↦ hM i v) hthr
    linarith
  · -- Every `v ∈ I` lies in a unique packing `S i`.
    intro v hvI
    have hvIf : v ∈ If := (hIf v).mpr hvI
    have hown : owner v ∈ slotsOf v := hown_in v hvIf
    have hv_own_R : v ∈ (R (owner v).1).bundle (owner v).2 := (Finset.mem_filter.mp hown).2
    refine ⟨(owner v).1, ⟨(owner v).2, ?_⟩, ?_⟩
    · change v ∈ S_b (owner v).1 (owner v).2
      simp [S_b, hv_own_R]
    · rintro j ⟨r, hvr⟩
      change v ∈ S_b j r at hvr
      have hvr' := Finset.mem_sdiff.mp hvr
      have hnot_neq : ¬ owner v ≠ (j, r) := fun hne ↦
        hvr'.2 (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hvr'.1, hvIf⟩, hne⟩)
      exact (congrArg Prod.fst (not_not.mp hnot_neq)).symm
  · -- Every `w ∈ K` remains covered in every `S i`.
    intro i w hwK
    obtain ⟨r, hwr⟩ := hcovK i w hwK
    refine ⟨r, ?_⟩
    change w ∈ S_b i r
    refine Finset.mem_sdiff.mpr ⟨hwr, fun hflt ↦ ?_⟩
    have hwI : w ∈ I := (hIf w).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hflt).1).2
    exact Set.disjoint_left.mp hKI.disjoint hwK hwI

/-- **Claim 2**: for every connected split graph `(K, I)`,
`n ≥ 1`, `k, ℓ : ℕ`, and `2^ℓ` `(3 / (7 * 2^k - 3))`-mms-bounded nonnegative utility functions,
there exist `2^ℓ` `(G, n)`-packings `S_i` such that:
- every bundle `P` of `S_i` has `u_i(P) ≥ β_{k, ℓ} * mms^{(n)}(G, u_i)`,
- every `v ∈ I` appears in a unique packing `S_i`, and
- every `w ∈ K` appears in every packing `S_i`. -/
theorem exists_split_packings_inductive [Finite V] {G : SimpleGraph V} {K I : Set V}
    (hKI : G.IsSplitPartition K I) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∀ ℓ : ℕ, ∀ {u : Fin (2 ^ ℓ) → V → ℝ},
      (∀ i v, 0 ≤ u i v) →
      (∀ i : Fin (2 ^ ℓ), IsMMSBounded G hn (u i) (3 / (7 * (2 : ℝ) ^ k - 3))) →
      ∃ S : Fin (2 ^ ℓ) → GraphPacking G n,
        (∀ i : Fin (2 ^ ℓ), ∀ r : Fin n,
          splitBeta k ℓ * mms G hn (u i) ≤ bundleUtility (u i) ((S i).bundle r)) ∧
        (∀ v ∈ I, ∃! i : Fin (2 ^ ℓ), ∃ r : Fin n, v ∈ (S i).bundle r) ∧
        (∀ i : Fin (2 ^ ℓ), ∀ w ∈ K, ∃ r : Fin n, w ∈ (S i).bundle r) := by
  classical
  let _ := Fintype.ofFinite V
  have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
  obtain ⟨v₀⟩ := hconn.nonempty
  intro ℓ
  induction ℓ with
  | zero =>
    intro u hu _
    obtain ⟨P, hP⟩ := exists_mmsPartition G hn (u ⟨0, by simp⟩) hP_ex
    refine ⟨fun _ ↦ P.toGraphPacking, ?_, ?_, ?_⟩
    · intro i r
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      subst hi
      rw [splitBeta_zero, one_mul, ← hP]
      exact minBundleUtility_le hn P.toGraphPacking (u _) r
    · intro v _
      refine ⟨⟨0, by simp⟩, P.covers v, fun j _ ↦ ?_⟩
      exact Fin.ext (by have := j.isLt; simp at this; omega)
    · intro _ w _; exact P.covers w
  | succ ℓ ih =>
    intro u hu hb
    have hpow_pos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    have hpow2 : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    let uL : Fin (2 ^ ℓ) → V → ℝ := fun j ↦ u ⟨j.val, by omega⟩
    let uR : Fin (2 ^ ℓ) → V → ℝ := fun j ↦ u ⟨j.val + 2 ^ ℓ, by omega⟩
    obtain ⟨SL, hSL_val, hSL_uniq, hSL_covK⟩ := ih (u := uL) (fun j v ↦ hu _ v) (fun j ↦ hb _)
    obtain ⟨SR, hSR_val, hSR_uniq, hSR_covK⟩ := ih (u := uR) (fun j v ↦ hu _ v) (fun j ↦ hb _)
    let R : Fin (2 ^ (ℓ + 1)) → GraphPacking G n := fun i ↦
      if hi : i.val < 2 ^ ℓ then SL ⟨i.val, hi⟩ else SR ⟨i.val - 2 ^ ℓ, by omega⟩
    have hR_val : ∀ i : Fin (2 ^ (ℓ + 1)), ∀ r : Fin n,
        splitBeta k ℓ * mms G hn (u i) ≤ bundleUtility (u i) ((R i).bundle r) := by
      intro i r
      dsimp only [R]
      by_cases hi : i.val < 2 ^ ℓ
      · rw [dite_eq_left hi]
        have heq : (⟨i.val, by omega⟩ : Fin (2 ^ (ℓ + 1))) = i := Fin.ext rfl
        have h1 := hSL_val ⟨i.val, hi⟩ r
        simpa [uL, heq] using h1
      · rw [dite_eq_right hi]
        have heq : (⟨i.val - 2 ^ ℓ + 2 ^ ℓ, by omega⟩ : Fin (2 ^ (ℓ + 1))) = i :=
          Fin.ext (by dsimp only; omega)
        have h1 := hSR_val ⟨i.val - 2 ^ ℓ, by omega⟩ r
        simpa [uR, heq] using h1
    have hR_covK : ∀ i : Fin (2 ^ (ℓ + 1)), ∀ w ∈ K, ∃ r : Fin n, w ∈ (R i).bundle r := by
      intro i w hwK
      dsimp only [R]
      by_cases hi : i.val < 2 ^ ℓ
      · rw [dite_eq_left hi]; exact hSL_covK ⟨i.val, hi⟩ w hwK
      · rw [dite_eq_right hi]; exact hSR_covK ⟨i.val - 2 ^ ℓ, by omega⟩ w hwK
    have hR_two : ∀ v ∈ I, ∃ i₁ i₂ : Fin (2 ^ (ℓ + 1)), i₁ ≠ i₂ ∧
        ∀ i : Fin (2 ^ (ℓ + 1)), (∃ r : Fin n, v ∈ (R i).bundle r) ↔ i = i₁ ∨ i = i₂ := by
      intro v hvI
      obtain ⟨jL, hjL_ex, hjL_uniq⟩ := hSL_uniq v hvI
      obtain ⟨jR, hjR_ex, hjR_uniq⟩ := hSR_uniq v hvI
      let iL : Fin (2 ^ (ℓ + 1)) := ⟨jL.val, by omega⟩
      let iR : Fin (2 ^ (ℓ + 1)) := ⟨jR.val + 2 ^ ℓ, by omega⟩
      have hi_ne : iL ≠ iR := by
        intro h; have hv' := congrArg Fin.val h; dsimp [iL, iR] at hv'; omega
      refine ⟨iL, iR, hi_ne, fun i ↦ ?_⟩
      constructor
      · intro ⟨r, hvr⟩
        dsimp only [R] at hvr
        by_cases hi : i.val < 2 ^ ℓ
        · rw [dite_eq_left hi] at hvr
          have hjeq := hjL_uniq ⟨i.val, hi⟩ ⟨r, hvr⟩
          left
          exact Fin.ext (by simpa [iL] using congrArg Fin.val hjeq)
        · rw [dite_eq_right hi] at hvr
          have hjeq := hjR_uniq ⟨i.val - 2 ^ ℓ, by omega⟩ ⟨r, hvr⟩
          right
          have hv' := congrArg Fin.val hjeq
          dsimp only at hv'
          exact Fin.ext (by dsimp [iR]; omega)
      · rintro (rfl | rfl)
        · dsimp only [R, iL]
          rw [dite_eq_left jL.isLt]
          exact hjL_ex
        · dsimp only [R, iR]
          rw [dite_eq_right (show ¬ jR.val + 2 ^ ℓ < 2 ^ ℓ by omega)]
          have hsub : (⟨jR.val + 2 ^ ℓ - 2 ^ ℓ, by omega⟩ : Fin (2 ^ ℓ)) = jR :=
            Fin.ext (by simp)
          rw [hsub]
          exact hjR_ex
    let M : Fin (2 ^ (ℓ + 1)) → ℝ := fun i ↦ (3 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i)
    have hM0 : ∀ i, 0 ≤ M i := fun i ↦
      mul_nonneg (div_nonneg (by norm_num) (splitDenom_pos k).le)
        (mms_nonneg G hn (hu i) hP_ex)
    have hM : ∀ i v, u i v ≤ M i := fun i v ↦ ((isMMSBounded_iff.mp (hb i)) v).le
    obtain ⟨S, hS_val, hS_uniq, hS_covK⟩ := alternating_merge hKI hn (Nat.two_pow_pos (ℓ + 1))
      u hu M hM0 hM R hR_covK hR_two
    refine ⟨S, fun i r ↦ ?_, hS_uniq, hS_covK⟩
    rw [splitBeta_succ]
    have h1 := hR_val i r
    have h2 := hS_val i r
    dsimp only [M] at h2
    linarith

/-- **Claim 1**: specialization of Claim 2 at `ℓ = k`. -/
theorem exists_split_packings [Finite V] {G : SimpleGraph V} {K I : Set V}
    (hKI : G.IsSplitPartition K I) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) (k : ℕ)
    {u : Fin (2 ^ k) → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (hb : ∀ i : Fin (2 ^ k), IsMMSBounded G hn (u i) (3 / (7 * (2 : ℝ) ^ k - 3))) :
    ∃ S : Fin (2 ^ k) → GraphPacking G n,
      (∀ i : Fin (2 ^ k), ∀ r : Fin n,
        (4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i) ≤ bundleUtility (u i) ((S i).bundle r)) ∧
      (∀ v ∈ I, ∃! i : Fin (2 ^ k), ∃ r : Fin n, v ∈ (S i).bundle r) ∧
      (∀ i : Fin (2 ^ k), ∀ w ∈ K, ∃ r : Fin n, w ∈ (S i).bundle r) := by
  obtain ⟨S, hval, huniq, hcov⟩ := exists_split_packings_inductive hKI hconn hn k k hu hb
  rw [splitBeta_self k] at hval
  exact ⟨S, hval, huniq, hcov⟩

/-- Core bounded case of **Theorem 4**: every connected split graph and every nonempty set of
`(3 / (7 * 2^k - 3))`-mms-bounded agents of at most `2^k` types admits a
`(3 / (7 * 2^k - 3))`-mms-allocation. -/
private theorem exists_mmsAllocation_of_isSplit_bounded [Finite V] {G : SimpleGraph V}
    (hSplit : G.IsSplit) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (ht : HasAtMostTypes u (2 ^ k))
    (hb : ∀ i : Fin n, IsMMSBounded G hn (u i) (3 / (7 * (2 : ℝ) ^ k - 3))) :
    ∃ A : GraphPartition G n,
      IsApproxMMSAllocation G hn u (3 / (7 * (2 : ℝ) ^ k - 3)) A := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨K, I, hKI⟩ := SimpleGraph.isSplit_iff.mp hSplit
  have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
  obtain ⟨v₀⟩ := hconn.nonempty
  have hd_pos : (0 : ℝ) < 7 * (2 : ℝ) ^ k - 3 := splitDenom_pos k
  have hmms_pos : ∀ i : Fin n, 0 < mms G hn (u i) := fun i ↦ by
    have h1 := hu i v₀
    have h2 := (isMMSBounded_iff.mp (hb i)) v₀
    have hα : (0 : ℝ) < 3 / (7 * (2 : ℝ) ^ k - 3) := div_pos (by norm_num) hd_pos
    nlinarith
  -- Index the distinct agent types inside `Fin (2 ^ k)`.
  let imgF : Finset (V → ℝ) := Finset.univ.image u
  have himg_card : imgF.card ≤ 2 ^ k := by
    have ht' := hasAtMostTypes_iff.mp ht
    have heq : (imgF : Set (V → ℝ)) = Set.range u := by
      ext f; simp [imgF]
    rw [← heq, Set.ncard_coe_finset] at ht'
    exact ht'
  let eImg : Fin imgF.card ≃ imgF := imgF.equivFin.symm
  let repOf : Fin (2 ^ k) → Fin n := fun t ↦
    if ht_lt : t.val < imgF.card then
      Classical.choose (Finset.mem_image.mp (eImg ⟨t.val, ht_lt⟩).2)
    else ⟨0, hn⟩
  let typeVal : Fin (2 ^ k) → V → ℝ := fun t ↦ u (repOf t)
  have htype_eq : ∀ t : Fin (2 ^ k), (ht_lt : t.val < imgF.card) →
      typeVal t = (eImg ⟨t.val, ht_lt⟩).1 := by
    intro t ht_lt
    dsimp only [typeVal, repOf]
    rw [dite_eq_left ht_lt]
    exact (Classical.choose_spec (Finset.mem_image.mp (eImg ⟨t.val, ht_lt⟩).2)).2
  let typeOf : Fin n → Fin (2 ^ k) := fun i ↦
    ⟨(eImg.symm ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).val,
      lt_of_lt_of_le (eImg.symm _).isLt himg_card⟩
  have htypeOf_eq : ∀ i : Fin n, typeVal (typeOf i) = u i := by
    intro i
    have hlt : (typeOf i).val < imgF.card := (eImg.symm _).isLt
    rw [htype_eq (typeOf i) hlt]
    have hfin : (⟨(typeOf i).val, hlt⟩ : Fin imgF.card) =
        eImg.symm ⟨u i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ := Fin.ext rfl
    rw [hfin]
    exact congrArg Subtype.val (eImg.apply_symm_apply _)
  -- Apply Claim 1 to `typeVal`.
  obtain ⟨S, hS_val, hS_uniq, hS_covK⟩ := exists_split_packings hKI hconn hn k
    (fun t v ↦ hu (repOf t) v) (fun t ↦ hb (repOf t))
  -- For every `v ∈ I`, pick a neighbor `n_v ∈ K` in the same bundle of its unique packing `S t_v`.
  have hex_nb : ∀ v ∈ I, ∃ w : K, G.Adj v w.1 ∧
      ∀ (t : Fin (2 ^ k)) (r : Fin n), v ∈ (S t).bundle r → w.1 ∈ (S t).bundle r := by
    intro v hvI
    obtain ⟨t₀, ⟨r₀, hvr₀⟩, ht₀_uniq⟩ := hS_uniq v hvI
    have hv_lt : typeVal t₀ v < bundleUtility (typeVal t₀) ((S t₀).bundle r₀) := by
      have hm0 := hmms_pos (repOf t₀)
      have h1 : typeVal t₀ v < (3 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (typeVal t₀) :=
        (isMMSBounded_iff.mp (hb (repOf t₀))) v
      have h2 : (4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (typeVal t₀) ≤
          bundleUtility (typeVal t₀) ((S t₀).bundle r₀) := hS_val t₀ r₀
      have h3 : (3 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (typeVal t₀) <
          (4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (typeVal t₀) := by
        have hlt34 : (3 : ℝ) / (7 * (2 : ℝ) ^ k - 3) < 4 / (7 * (2 : ℝ) ^ k - 3) :=
          div_lt_div_of_pos_right (by norm_num) hd_pos
        exact mul_lt_mul_of_pos_right hlt34 hm0
      linarith
    have hne_sing : (S t₀).bundle r₀ ≠ {v} := by
      intro heq
      rw [heq, bundleUtility_singleton] at hv_lt
      exact lt_irrefl _ hv_lt
    have hex_other : ∃ x ∈ (S t₀).bundle r₀, x ≠ v := by
      by_contra h
      push Not at h
      apply hne_sing
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ hvr₀⟩
    obtain ⟨x, hxr₀, hxv⟩ := hex_other
    obtain ⟨p⟩ := ((isBundle_iff _).mp ((S t₀).isBundle r₀)) ⟨v, hvr₀⟩ ⟨x, hxr₀⟩
    cases p with
    | nil => exact absurd rfl hxv.symm
    | @cons _ z _ hvz _ =>
      have hzI : z.1 ∉ I := fun hzI ↦ hKI.isIndepSet hvI hzI (G.ne_of_adj hvz) hvz
      have hzK : z.1 ∈ K := (hKI.mem_or_mem z.1).resolve_right hzI
      refine ⟨⟨z.1, hzK⟩, hvz, fun t r hvr ↦ ?_⟩
      have hteq : t = t₀ := ht₀_uniq t ⟨r, hvr⟩
      subst hteq
      have hreq : r = r₀ := (S t).eq_of_mem_bundle hvr hvr₀
      subst hreq
      exact z.2
  let nv : ∀ v, v ∈ I → K := fun v hvI ↦ Classical.choose (hex_nb v hvI)
  have hnv_adj : ∀ v (hvI : v ∈ I), G.Adj v (nv v hvI).1 := fun v hvI ↦
    (Classical.choose_spec (hex_nb v hvI)).1
  have hnv_mem : ∀ v (hvI : v ∈ I) (t : Fin (2 ^ k)) (r : Fin n),
      v ∈ (S t).bundle r → (nv v hvI).1 ∈ (S t).bundle r := fun v hvI ↦
    (Classical.choose_spec (hex_nb v hvI)).2
  let If : Finset V := I.toFinset
  let N : K → Finset V := fun w ↦ If.filter fun v ↦ ∃ hvI : v ∈ I, nv v hvI = w
  have hN_disj : ∀ w₁ w₂ : K, w₁ ≠ w₂ → Disjoint (N w₁) (N w₂) := by
    intro w₁ w₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨hvI, heq1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, heq2⟩ := (Finset.mem_filter.mp h2).2
    exact hne (heq1.symm.trans heq2)
  have hN_sub_I : ∀ w : K, ∀ v ∈ N w, v ∈ I := fun w v hv ↦
    Set.mem_toFinset.mp (Finset.mem_filter.mp hv).1
  have hN_adj : ∀ w : K, ∀ v ∈ N w, G.Adj v w.1 := by
    intro w v hv
    obtain ⟨hvI, rfl⟩ := (Finset.mem_filter.mp hv).2
    exact hnv_adj v hvI
  have : Finite K := inferInstance
  let _ := Fintype.ofFinite K
  -- Define compressed utilities `u' : Fin n → K → ℝ` on the complete graph `⊤ : SimpleGraph K`.
  let u' : Fin n → K → ℝ := fun i w ↦ u i w.1 + bundleUtility (u i) (N w)
  have hu' : ∀ i w, 0 ≤ u' i w := fun i w ↦
    add_nonneg (hu i w.1) (bundleUtility_nonneg (hu i) (N w))
  have hmms_K_ge : ∀ i : Fin n,
      (4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i) ≤
        mms (⊤ : SimpleGraph K) hn (u' i) := by
    intro i
    let t := typeOf i
    have hti : typeVal t = u i := htypeOf_eq i
    let S' : GraphPartition (⊤ : SimpleGraph K) n :=
      { bundle := fun r ↦ ((S t).bundle r).preimage Subtype.val Subtype.val_injective.injOn
        isBundle := fun _ ↦ isBundle_top _
        pairwiseDisjoint := fun a b hab ↦ by
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w hwa hwb
          exact Finset.disjoint_left.mp ((S t).pairwiseDisjoint hab)
            (Finset.mem_preimage.mp hwa) (Finset.mem_preimage.mp hwb)
        covers := fun w ↦ by
          obtain ⟨r, hwr⟩ := hS_covK t w.1 w.2
          exact ⟨r, Finset.mem_preimage.mpr hwr⟩ }
    have hS'_val : ∀ r : Fin n,
        (4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i) ≤ bundleUtility (u' i) (S'.bundle r) := by
      intro r
      have h1 : (4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i) ≤
          bundleUtility (u i) ((S t).bundle r) := by
        rw [← hti]; exact hS_val t r
      have hsplit_St : bundleUtility (u i) ((S t).bundle r) =
          bundleUtility (u i) ((S t).bundle r \ If) +
            bundleUtility (u i) ((S t).bundle r ∩ If) := by
        rw [← bundleUtility_union_of_disjoint (u i) (Finset.disjoint_sdiff_inter _ _),
          Finset.sdiff_union_inter]
      have hmemS' : ∀ (w : K), w ∈ S'.bundle r ↔ w.1 ∈ (S t).bundle r := fun w ↦ by
        change w ∈ ((S t).bundle r).preimage Subtype.val Subtype.val_injective.injOn ↔ _
        exact Finset.mem_preimage
      have hK_eq : bundleUtility (u i) ((S t).bundle r \ If) =
          ∑ w ∈ S'.bundle r, u i w.1 := by
        rw [bundleUtility_eq_sum]
        refine (Finset.sum_bij (fun (w : K) _ ↦ w.1) ?_ ?_ ?_ ?_).symm
        · intro w hw
          refine Finset.mem_sdiff.mpr ⟨(hmemS' w).mp hw, fun hwI ↦ ?_⟩
          exact Set.disjoint_left.mp hKI.disjoint w.2 (Set.mem_toFinset.mp hwI)
        · intro a _ b _ h; exact Subtype.ext h
        · intro x hx
          have hx' := Finset.mem_sdiff.mp hx
          have hxK : x ∈ K :=
            (hKI.mem_or_mem x).resolve_right fun hxI ↦ hx'.2 (Set.mem_toFinset.mpr hxI)
          exact ⟨⟨x, hxK⟩, (hmemS' ⟨x, hxK⟩).mpr hx'.1, rfl⟩
        · intro _ _; rfl
      have hI_sub : (S t).bundle r ∩ If ⊆ (S'.bundle r).biUnion N := by
        intro v hv
        have hvS := (Finset.mem_inter.mp hv).1
        have hvIf := (Finset.mem_inter.mp hv).2
        have hvI : v ∈ I := Set.mem_toFinset.mp hvIf
        refine Finset.mem_biUnion.mpr ⟨nv v hvI, ?_, ?_⟩
        · exact (hmemS' (nv v hvI)).mpr (hnv_mem v hvI t r hvS)
        · exact Finset.mem_filter.mpr ⟨hvIf, hvI, rfl⟩
      have hI_le : bundleUtility (u i) ((S t).bundle r ∩ If) ≤
          ∑ w ∈ S'.bundle r, bundleUtility (u i) (N w) := by
        calc bundleUtility (u i) ((S t).bundle r ∩ If)
            ≤ bundleUtility (u i) ((S'.bundle r).biUnion N) := bundleUtility_mono (hu i) hI_sub
          _ = ∑ w ∈ S'.bundle r, bundleUtility (u i) (N w) :=
              bundleUtility_biUnion (u i) (S'.bundle r) N (fun a _ b _ h ↦ hN_disj a b h)
      have hS'_sum : bundleUtility (u' i) (S'.bundle r) =
          (∑ w ∈ S'.bundle r, u i w.1) + ∑ w ∈ S'.bundle r, bundleUtility (u i) (N w) := by
        rw [bundleUtility_eq_sum, Finset.sum_add_distrib]
      linarith
    exact ((le_minBundleUtility_iff hn S'.toGraphPacking (u' i) _).mpr hS'_val).trans
      (le_mms_of_partition hn (u' i) S')
  -- Apply the unconditional `3/4`-MMS existence theorem on `⊤ : SimpleGraph K`.
  obtain ⟨A', hA'⟩ := exists_threeQuarters_mmsAllocation_top hn hu'
  -- Expand each `A'.bundle i` by attaching `N w` for every `w ∈ A'.bundle i`.
  let expB : Fin n → Finset V := fun i ↦
    (A'.bundle i).image Subtype.val ∪ (A'.bundle i).biUnion N
  have hexp_disj_parts : ∀ i : Fin n,
      Disjoint ((A'.bundle i).image Subtype.val) ((A'.bundle i).biUnion N) := by
    intro i
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨w₂, _, hxN⟩ := Finset.mem_biUnion.mp hx2
    exact Set.disjoint_left.mp hKI.disjoint w₁.2 (hN_sub_I w₂ w₁.1 hxN)
  let A : GraphPartition G n :=
    { bundle := expB
      isBundle := fun i ↦ by
        rw [isBundle_iff]
        have htoK : ∀ x : (expB i : Set V),
            ∃ w : K, ∃ (hw : w ∈ A'.bundle i),
              (G.induce (expB i : Set V)).Reachable x
                ⟨w.1, Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))⟩ := by
          rintro ⟨x, hx⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxK | hxN
          · obtain ⟨w, hwA, rfl⟩ := Finset.mem_image.mp hxK
            exact ⟨w, hwA, SimpleGraph.Reachable.refl _⟩
          · obtain ⟨w, hwA, hxw⟩ := Finset.mem_biUnion.mp hxN
            have hadj : (G.induce (expB i : Set V)).Adj ⟨x, hx⟩
                ⟨w.1, Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwA, rfl⟩))⟩ :=
              hN_adj w x hxw
            exact ⟨w, hwA, hadj.reachable⟩
        intro a b
        obtain ⟨wa, hwa, hra⟩ := htoK a
        obtain ⟨wb, hwb, hrb⟩ := htoK b
        have hrab : (G.induce (expB i : Set V)).Reachable
            ⟨wa.1, Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨wa, hwa, rfl⟩))⟩
            ⟨wb.1, Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨wb, hwb, rfl⟩))⟩ := by
          by_cases hweq : wa = wb
          · subst hweq; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable
              (hKI.isClique wa.2 wb.2 fun h ↦ hweq (Subtype.ext h))
        exact hra.trans (hrab.trans hrb.symm)
      pairwiseDisjoint := fun a b hab ↦ by
        change Disjoint (expB a) (expB b)
        rw [Finset.disjoint_left]
        intro x hxa hxb
        rcases Finset.mem_union.mp hxa with ha1 | ha2 <;>
          rcases Finset.mem_union.mp hxb with hb1 | hb2
        · obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨wb, hwb, hEq⟩ := Finset.mem_image.mp hb1
          exact Finset.disjoint_left.mp (A'.pairwiseDisjoint hab) hwa (Subtype.ext hEq.symm ▸ hwb)
        · obtain ⟨wa, _, rfl⟩ := Finset.mem_image.mp ha1
          obtain ⟨wb, _, hxw⟩ := Finset.mem_biUnion.mp hb2
          exact Set.disjoint_left.mp hKI.disjoint wa.2 (hN_sub_I wb wa.1 hxw)
        · obtain ⟨wa, _, hxw⟩ := Finset.mem_biUnion.mp ha2
          obtain ⟨wb, _, rfl⟩ := Finset.mem_image.mp hb1
          exact Set.disjoint_left.mp hKI.disjoint wb.2 (hN_sub_I wa wb.1 hxw)
        · obtain ⟨wa, hwa, hxwa⟩ := Finset.mem_biUnion.mp ha2
          obtain ⟨wb, hwb, hxwb⟩ := Finset.mem_biUnion.mp hb2
          have hweq : wa = wb := by
            by_contra hne
            exact Finset.disjoint_left.mp (hN_disj wa wb hne) hxwa hxwb
          exact Finset.disjoint_left.mp (A'.pairwiseDisjoint hab) hwa (hweq ▸ hwb)
      covers := fun x ↦ by
        rcases hKI.mem_or_mem x with hxK | hxI
        · obtain ⟨i, hi⟩ := A'.covers ⟨x, hxK⟩
          exact ⟨i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨x, hxK⟩, hi, rfl⟩)⟩
        · let w := nv x hxI
          obtain ⟨i, hi⟩ := A'.covers w
          refine ⟨i, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hi, ?_⟩)⟩
          exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hxI, hxI, rfl⟩ }
  refine ⟨A, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
  have hval_eq : bundleUtility (u i) (A.bundle i) = bundleUtility (u' i) (A'.bundle i) := by
    change bundleUtility (u i) (expB i) = bundleUtility (u' i) (A'.bundle i)
    rw [bundleUtility_union_of_disjoint (u i) (hexp_disj_parts i),
      bundleUtility_biUnion (u i) (A'.bundle i) N (fun a _ b _ h ↦ hN_disj a b h),
      bundleUtility_eq_sum, bundleUtility_eq_sum,
      Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h), ← Finset.sum_add_distrib]
  rw [hval_eq]
  have h1 := isApproxMMSAllocation_iff.mp hA' i
  have h2 := hmms_K_ge i
  have h3 : (3 / (7 * (2 : ℝ) ^ k - 3)) = (3 / 4) * (4 / (7 * (2 : ℝ) ^ k - 3)) := by
    field_simp
  calc (3 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i)
      = (3 / 4) * ((4 / (7 * (2 : ℝ) ^ k - 3)) * mms G hn (u i)) := by rw [h3]; ring
    _ ≤ (3 / 4) * mms (⊤ : SimpleGraph K) hn (u' i) := by linarith
    _ ≤ bundleUtility (u' i) (A'.bundle i) := h1

/-- **Theorem 4** (`\label{thm:splitintro}` & `main.tex:651-653`): for every connected split graph
and every nonempty set of agents of at most `2^k` types with nonnegative additive utilities, there
exists a `(3 / (7 * 2^k - 3))`-mms-allocation. -/
theorem exists_mmsAllocation_of_isSplit [Finite V] {G : SimpleGraph V}
    (hSplit : G.IsSplit) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (ht : HasAtMostTypes u (2 ^ k)) :
    ∃ A : GraphPartition G n,
      IsApproxMMSAllocation G hn u (3 / (7 * (2 : ℝ) ^ k - 3)) A :=
  exists_approxMMSAllocation_of_bounded_atMostTypes hconn
    (div_pos (by norm_num : (0 : ℝ) < 3) (splitDenom_pos k))
    (fun S hS {_m} hm _v hv hvt hvb ↦
      exists_mmsAllocation_of_isSplit_bounded (hSplit.induce S) hS hm k hv hvt hvb)
    hn hu ht

/-- **Corollary 1** (`main.tex:756-758`): for every connected split graph and every nonempty set of
agents of at most `p` types (`p > 1`) with nonnegative additive utilities, there exists a
`(3 / (14 * p - 17))`-mms-allocation. -/
theorem exists_mmsAllocation_of_isSplit_types [Finite V] {G : SimpleGraph V}
    (hSplit : G.IsSplit) (hconn : G.Connected)
    {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : 1 < p) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (ht : HasAtMostTypes u p) :
    ∃ A : GraphPartition G n,
      IsApproxMMSAllocation G hn u (3 / (14 * (p : ℝ) - 17)) A := by
  let k := Nat.clog 2 p
  have hk_pos : 0 < k := Nat.clog_pos (by omega) hp
  have hp_le : p ≤ 2 ^ k := Nat.le_pow_clog (by omega) p
  have hprev_lt : 2 ^ (k - 1) < p := by
    by_contra hge
    have hle : p ≤ 2 ^ (k - 1) := not_lt.mp hge
    have hk_le : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr hle
    omega
  have h2k_le : 2 ^ k ≤ 2 * p - 2 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ, mul_comm]
    omega
  have ht2k : HasAtMostTypes u (2 ^ k) :=
    hasAtMostTypes_iff.mpr ((hasAtMostTypes_iff.mp ht).trans hp_le)
  obtain ⟨A, hA⟩ := exists_mmsAllocation_of_isSplit hSplit hconn hn k hu ht2k
  refine ⟨A, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
  have hP_ex : Nonempty (GraphPartition G n) := nonempty_graphPartition_of_connected hconn hn
  have hmms0 : 0 ≤ mms G hn (u i) := mms_nonneg G hn (hu i) hP_ex
  have hdenom_le : 7 * (2 : ℝ) ^ k - 3 ≤ 14 * (p : ℝ) - 17 := by
    have h2k_r : ((2 ^ k : ℕ) : ℝ) ≤ (2 * p - 2 : ℕ) := by exact_mod_cast h2k_le
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega)] at h2k_r
    push_cast at h2k_r
    linarith
  have hα_le : (3 : ℝ) / (14 * (p : ℝ) - 17) ≤ 3 / (7 * (2 : ℝ) ^ k - 3) :=
    div_le_div_of_nonneg_left (by norm_num) (splitDenom_pos k) hdenom_le
  exact (mul_le_mul_of_nonneg_right hα_le hmms0).trans (isApproxMMSAllocation_iff.mp hA i)

end ClaimsAndTheorems

end Papers.arxiv_2508_06343
