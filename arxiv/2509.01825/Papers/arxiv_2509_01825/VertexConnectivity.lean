module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.CriticalAndConnectivity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Size of `κ`-Connected Bipartite Graphs

This module formalizes Section 4 (`Definition 3.2`, `Lemma 3.6`, `Theorem 3.7`, `Theorem 3.5`,
and `Corollary 3.8`) of Mafunda (`arXiv:2509.01825`), establishing sharp upper bounds on the
size of `κ`-connected bipartite graphs of order `n` and diameter `d`.

## Main declarations

- `Papers.arxiv_2509_01825.kappaExtremalSeq`: the extremal degree sequence `X_{n,d}^{\kappa}`
  (`Definition 3.2`).
- `Papers.arxiv_2509_01825.lemma3_6_not_beaten_eq_kappaExtremalSeq`: uniqueness of the maximal
  sequence under `(A1)`–`(A5)` for `d ≥ 5` (`Lemma 3.6`).
- `Papers.arxiv_2509_01825.theorem3_7_card_edgeFinset_le`: `m(G) \le m(G(X_{n,d}^{\kappa}))`
  for `d ≥ 5` (`Theorem 3.7`).
- `Papers.arxiv_2509_01825.theorem3_5_diam_three_le`: `m(G) \le m(G(X_{n,3}^{\kappa}))`
  for `d = 3` (`Theorem 3.5`).
- `Papers.arxiv_2509_01825.diam_four_vertex_connected_le`,
  `Papers.arxiv_2509_01825.diam_four_vertex_connected_sharpness`: repaired sharp bound
  `m(G) \le (n - 1)^2 / 4` at `d = 4` and its sharpness witness.
- `Papers.arxiv_2509_01825.corollary3_8_bounds`,
  `Papers.arxiv_2509_01825.corollary3_8_sharpness`: explicit closed-form sharp bounds for
  `d = 3` and `d ≥ 5` (`Corollary 3.8`) and sharpness witnesses `G(X_{n,d}^{\kappa})`.

## Source correspondence

- Section 4.

## Formalization Notes

- `Lemma 3.6` and `Theorem 3.7`: Claim 2 in the proof of
  `Lemma 3.6` requires `d - 4 ≥ 1`, i.e. `d ≥ 5`. At `d = 4`, `X_{n,4}^{\kappa}` is not maximal
  when `n` is large (see `ErrataCounterexamples.lean` for `G((1, 3, 6, 4, 1))` with `49 > 48`).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Extremal Sequence `X_{n,d}^{\kappa}` (`Definition 3.2`) -/

/-- **Definition 3.2**: The extremal sequence `X_{n,d}^{\kappa}` of length `d + 1` for
`κ`-connected bipartite graphs of order `n` and diameter `d ≥ 3`. -/
def kappaExtremalSeq (n d kappa : ℕ) : Fin (d + 1) → ℕ :=
  fun i ↦
    if d = 3 then
      if i.val = 0 then 1
      else if i.val = 1 then (n - 2) / 2
      else if i.val = 2 then (n - 1) / 2
      else 1
    else
      if i.val = 0 then 1
      else if i.val = d then 1
      else if i.val + 3 = d then (n - (d - 3) * kappa - 2) / 2
      else if i.val + 2 = d then (n - (d - 3) * kappa - 1) / 2
      else kappa

/-- Helper: sum of a sequence of length `m + 5` whose entries are `1` at `0` and `m + 4`,
`a` at `m + 1`, `b` at `m + 2`, and `kappa` elsewhere. -/
private lemma sum_seq_m_plus_four {m kappa a b : ℕ} (X : Fin (m + 5) → ℕ)
    (h0 : X 0 = 1) (hlast : X (Fin.last (m + 4)) = 1)
    (ha : X ⟨m + 1, by omega⟩ = a) (hb : X ⟨m + 2, by omega⟩ = b)
    (hk : ∀ i : Fin (m + 5), i.val ≠ 0 → i.val ≠ m + 4 →
      i.val ≠ m + 1 → i.val ≠ m + 2 → X i = kappa) :
    ∑ i : Fin (m + 5), X i = (m + 1) * kappa + a + b + 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_succ]
  have h0' : X (0 : Fin (m + 1)).castSucc.castSucc.castSucc.castSucc = 1 := h0
  have hl' : X (Fin.last (m + 4)) = 1 := hlast
  have h1' : X (Fin.last (m + 3)).castSucc = kappa :=
    hk _ (by simp) (by simp) (by simp) (by simp)
  have hb' : X (Fin.last (m + 2)).castSucc.castSucc = b := hb
  have ha' : X (Fin.last (m + 1)).castSucc.castSucc.castSucc = a := ha
  have hmid : ∑ i : Fin m, X i.succ.castSucc.castSucc.castSucc.castSucc = m * kappa := by
    calc
      ∑ i : Fin m, X i.succ.castSucc.castSucc.castSucc.castSucc =
          ∑ _i : Fin m, kappa := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact hk _ (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
      _ = m * kappa := by simp
  rw [h0', hl', h1', hb', ha', hmid]
  ring

/-- Helper: `seqF X` for a sequence `X : Fin (m + 5) → ℕ` (`m ≥ 1`) with `X 0 = X (m + 4) = 1`,
`X (m + 1) = a`, `X (m + 2) = b`, and `X i = kappa` elsewhere. -/
private lemma seqF_seq_m_plus_four {m kappa a b : ℕ} (hm : 1 ≤ m) (X : Fin (m + 5) → ℕ)
    (h0 : X 0 = 1) (hlast : X (Fin.last (m + 4)) = 1)
    (ha : X ⟨m + 1, by omega⟩ = a) (hb : X ⟨m + 2, by omega⟩ = b)
    (hk : ∀ i : Fin (m + 5), i.val ≠ 0 → i.val ≠ m + 4 →
      i.val ≠ m + 1 → i.val ≠ m + 2 → X i = kappa) :
    seqF X = ((m - 1) * kappa + a + b + 2) * kappa + a * b := by
  let k0 : Fin (m + 4) := ⟨0, by omega⟩
  let km : Fin (m + 4) := ⟨m, by omega⟩
  let km1 : Fin (m + 4) := ⟨m + 1, by omega⟩
  let km2 : Fin (m + 4) := ⟨m + 2, by omega⟩
  let km3 : Fin (m + 4) := ⟨m + 3, by omega⟩
  let S : Finset (Fin (m + 4)) := {k0, km, km1, km2, km3}
  have hS_card : S.card = 5 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [k0, km, km1, km2, km3, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [km, km1, km2, km3, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [km1, km2, km3, Fin.ext_iff]),
      Finset.card_pair (Fin.ne_of_val_ne (by simp [km2, km3]))]
  have hS_sum : ∑ k ∈ S, X k.castSucc * X k.succ =
      1 * kappa + kappa * a + a * b + b * kappa + kappa * 1 := by
    dsimp only [S]
    rw [Finset.sum_insert (by simp [k0, km, km1, km2, km3, Fin.ext_iff]; omega),
      Finset.sum_insert (by simp [km, km1, km2, km3, Fin.ext_iff]),
      Finset.sum_insert (by simp [km1, km2, km3, Fin.ext_iff]),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [km2, km3]))]
    have t0 : X k0.castSucc * X k0.succ = 1 * kappa := by
      have e1 : X k0.castSucc = 1 := h0
      have e2 : X k0.succ = kappa := hk _ (by simp [k0]) (by simp [k0])
        (by simp [k0]; omega) (by simp [k0])
      rw [e1, e2]
    have tm : X km.castSucc * X km.succ = kappa * a := by
      have e1 : X km.castSucc = kappa := hk _ (by simp [km]; omega) (by simp [km])
        (by simp [km]) (by simp [km])
      have e2 : X km.succ = a := ha
      rw [e1, e2]
    have tm1 : X km1.castSucc * X km1.succ = a * b := by
      have e1 : X km1.castSucc = a := ha
      have e2 : X km1.succ = b := hb
      rw [e1, e2]
    have tm2 : X km2.castSucc * X km2.succ = b * kappa := by
      have e1 : X km2.castSucc = b := hb
      have e2 : X km2.succ = kappa := hk _ (by simp [km2]) (by simp [km2])
        (by simp [km2]) (by simp [km2])
      rw [e1, e2]
    have tm3 : X km3.castSucc * X km3.succ = kappa * 1 := by
      have e1 : X km3.castSucc = kappa := hk _ (by simp [km3]) (by simp [km3])
        (by simp [km3]) (by simp [km3])
      have e2 : X km3.succ = 1 := by
        have : km3.succ = Fin.last (m + 4) := Fin.ext (by simp [km3])
        rw [this, hlast]
      rw [e1, e2]
    rw [t0, tm, tm1, tm2, tm3]
    ring
  have hrest_sum : ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ = (m - 1) * (kappa * kappa) := by
    calc
      ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ =
          ∑ _k ∈ Finset.univ \ S, kappa * kappa := by
        refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
        simp only [S, k0, km, km1, km2, km3, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk_mem
        have hk0 : k.val ≠ 0 := fun h ↦ hk_mem.1 (Fin.ext h)
        have hkm : k.val ≠ m := fun h ↦ hk_mem.2.1 (Fin.ext h)
        have hkm1 : k.val ≠ m + 1 := fun h ↦ hk_mem.2.2.1 (Fin.ext h)
        have hkm2 : k.val ≠ m + 2 := fun h ↦ hk_mem.2.2.2.1 (Fin.ext h)
        have hkm3 : k.val ≠ m + 3 := fun h ↦ hk_mem.2.2.2.2 (Fin.ext h)
        have e1 : X k.castSucc = kappa := hk _ (by simp [hk0])
          (by simp; omega) (by simp; omega) (by simp; omega)
        have e2 : X k.succ = kappa := hk _ (by simp) (by simp; omega)
          (by simp; omega) (by simp; omega)
        rw [e1, e2]
      _ = (Finset.univ \ S).card * (kappa * kappa) := by simp
      _ = (m - 1) * (kappa * kappa) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hS_card]
        congr 1
  rw [seqF_def, ← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hrest_sum]
  ring

/-- `kappaExtremalSeq n d kappa` satisfies `(A1)`–`(A5)` for `d = 3` (`n ≥ 2κ + 2`) and
for `d ≥ 4` (`n ≥ (d - 1)κ + 2`). -/
theorem vertexConnLayerSeq_kappaExtremalSeq {n d kappa : ℕ} (hκ : 2 ≤ kappa)
    (hdn : (d = 3 ∧ 2 * kappa + 2 ≤ n) ∨ (4 ≤ d ∧ (d - 1) * kappa + 2 ≤ n)) :
    VertexConnLayerSeq n d kappa (kappaExtremalSeq n d kappa) := by
  rcases hdn with ⟨rfl, hn⟩ | ⟨hd4, hn⟩
  · refine ⟨by simp [kappaExtremalSeq], ?_, ?_, ?_, by simp [kappaExtremalSeq]⟩
    · rw [Fin.sum_univ_four]
      simp only [kappaExtremalSeq, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        Nat.reduceEqDiff, ↓reduceIte]
      change 1 + (n - 2) / 2 + (n - 1) / 2 + 1 = n
      omega
    · intro i hi0 hipos j hj
      fin_cases i <;> fin_cases j <;> simp_all [kappaExtremalSeq] <;> omega
    · intro i hi0 hid
      fin_cases i <;> simp_all [kappaExtremalSeq] <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    have hm_sub : m + 4 - 3 = m + 1 := by omega
    have hm_sub' : m + 4 - 1 = m + 3 := by omega
    rw [hm_sub'] at hn
    have hmul : (m + 3) * kappa = (m + 1) * kappa + 2 * kappa := by ring
    have hsum : ∑ i : Fin (m + 5), kappaExtremalSeq n (m + 4) kappa i = n := by
      have htot := sum_seq_m_plus_four (kappaExtremalSeq n (m + 4) kappa)
        (a := (n - (m + 1) * kappa - 2) / 2) (b := (n - (m + 1) * kappa - 1) / 2)
        (by simp [kappaExtremalSeq])
        (by simp [kappaExtremalSeq])
        (by simp [kappaExtremalSeq, hm_sub])
        (by simp [kappaExtremalSeq, hm_sub])
        (fun i h0 hl ha hb ↦ by
          dsimp only [kappaExtremalSeq]
          rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right hl,
            ite_eq_right (by omega), ite_eq_right (by omega)])
      rw [htot]
      omega
    refine ⟨by simp [kappaExtremalSeq], hsum, ?_, ?_, by simp [kappaExtremalSeq]⟩
    · intro i hi0 hipos j hj
      simp only [kappaExtremalSeq, hm_sub]
      split_ifs <;> omega
    · intro i hi0 hid
      simp only [kappaExtremalSeq, hm_sub]
      split_ifs <;> omega

/-- Exact edge count of `G(X_{n,d}^{\kappa})` for `d = 3` and `d ≥ 5`. -/
theorem seqF_kappaExtremalSeq {n d kappa : ℕ} (hκ : 2 ≤ kappa)
    (hdn : (d = 3 ∧ 2 * kappa + 2 ≤ n) ∨ (5 ≤ d ∧ (d - 1) * kappa + 2 ≤ n)) :
    seqF (kappaExtremalSeq n d kappa) =
      if d = 3 then (n - 2) + ((n - 2) / 2) * ((n - 1) / 2)
      else (n - 2 * kappa) * kappa +
        ((n - (d - 3) * kappa - 2) / 2) * ((n - (d - 3) * kappa - 1) / 2) := by
  rcases hdn with ⟨rfl, hn⟩ | ⟨hd5, hn⟩
  · rw [ite_eq_left rfl, seqF_def]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue, kappaExtremalSeq, Fin.val_castSucc, Fin.val_succ, Nat.reduceEqDiff]
    change 1 * ((n - 2) / 2) + ((n - 2) / 2) * ((n - 1) / 2) + ((n - 1) / 2) * 1 = _
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hm_sub : m + 4 - 3 = m + 1 := by omega
    have hm_sub' : m + 4 - 1 = m + 3 := by omega
    rw [hm_sub'] at hn
    rw [ite_eq_right (by omega), hm_sub]
    have hmul : (m + 3) * kappa = (m + 1) * kappa + 2 * kappa := by ring
    have hval := seqF_seq_m_plus_four hm1 (kappaExtremalSeq n (m + 4) kappa)
      (a := (n - (m + 1) * kappa - 2) / 2) (b := (n - (m + 1) * kappa - 1) / 2)
      (by simp [kappaExtremalSeq])
      (by simp [kappaExtremalSeq])
      (by simp [kappaExtremalSeq, hm_sub])
      (by simp [kappaExtremalSeq, hm_sub])
      (fun i h0 hl ha hb ↦ by
        dsimp only [kappaExtremalSeq]
        rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right hl,
          ite_eq_right (by omega), ite_eq_right (by omega)])
    rw [hval]
    congr 1
    have hab : (n - (m + 1) * kappa - 2) / 2 + (n - (m + 1) * kappa - 1) / 2 =
        n - (m + 1) * kappa - 2 := by omega
    have hmult : (m - 1) * kappa + (n - (m + 1) * kappa - 2) / 2 +
        (n - (m + 1) * kappa - 1) / 2 + 2 = n - 2 * kappa := by
      have : (m + 1) * kappa = (m - 1) * kappa + 2 * kappa := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      omega
    rw [hmult]

/-! ### `Lemma 3.6`, `Theorem 3.7`, `Theorem 3.5`, and `Corollary 3.8` -/

private lemma odd_sum_adjacent_mul_eq {d : ℕ} (s : Fin (d + 1) → ℕ)
    (hd : s (Fin.last d) = 0) :
    ∑ k : Fin d, s k.castSucc * s k.succ =
      ∑ i : Fin (d + 1), if Odd i.val then s i * (seqPrev s i + seqNext s i) else 0 := by
  have hsplit : ∑ k : Fin d, s k.castSucc * s k.succ =
      (∑ k : Fin d, if Odd k.castSucc.val then s k.castSucc * s k.succ else 0) +
        (∑ k : Fin d, if Odd k.succ.val then s k.castSucc * s k.succ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.even_or_odd k.val with hev | hodd
    · have h1 : ¬ Odd k.castSucc.val := Nat.not_odd_iff_even.mpr hev
      have h2 : Odd k.succ.val := by simpa using hev.add_one
      rw [ite_eq_right (fun h ↦ absurd h h1), ite_eq_left h2, zero_add]
    · have h1 : Odd k.castSucc.val := hodd
      have h2 : ¬ Odd k.succ.val :=
        Nat.not_odd_iff_even.mpr (by simpa using hodd.add_one)
      rw [ite_eq_left h1, ite_eq_right (fun h ↦ absurd h h2), add_zero]
  have hfirst : ∑ k : Fin d, (if Odd k.castSucc.val then s k.castSucc * s k.succ else 0) =
      ∑ i : Fin (d + 1), if Odd i.val then s i * seqNext s i else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (if Odd (Fin.last d).val then s (Fin.last d) * seqNext s (Fin.last d) else 0) =
        0 := by simp [hd]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hodd : Odd k.castSucc.val
    · rw [ite_eq_left hodd, ite_eq_left hodd]
      congr 1
      rw [seqNext_of_lt _ (by simp)]
      congr 1
    · rw [ite_eq_right hodd, ite_eq_right hodd]
  have hsecond : ∑ k : Fin d, (if Odd k.succ.val then s k.castSucc * s k.succ else 0) =
      ∑ i : Fin (d + 1), if Odd i.val then s i * seqPrev s i else 0 := by
    rw [Fin.sum_univ_succ]
    have hzero : (if Odd (0 : Fin (d + 1)).val then s 0 * seqPrev s 0 else 0) = 0 := by simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hodd : Odd k.succ.val
    · rw [ite_eq_left hodd, ite_eq_left hodd, Nat.mul_comm]
      congr 1
    · rw [ite_eq_right hodd, ite_eq_right hodd]
  rw [hsplit, hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hodd : Odd i.val
  · rw [ite_eq_left hodd, ite_eq_left hodd, ite_eq_left hodd]
    ring
  · rw [ite_eq_right hodd, ite_eq_right hodd, ite_eq_right hodd]

private lemma odd_neighbor_sum_le_even_sum {d : ℕ} (s : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (hodd : Odd i.val) :
    seqPrev s i + seqNext s i ≤ ∑ j : Fin (d + 1), if Even j.val then s j else 0 := by
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (by rintro h; simp [h] at hodd)
  have hev_prev : Even (i.val - 1) := by
    obtain ⟨t, ht⟩ := hodd
    refine ⟨t, by omega⟩
  let j1 : Fin (d + 1) := ⟨i.val - 1, by omega⟩
  have hprev : seqPrev s i = s j1 := seqPrev_of_pos s hi0
  by_cases hilt : i.val + 1 < d + 1
  · let j2 : Fin (d + 1) := ⟨i.val + 1, hilt⟩
    have hnext : seqNext s i = s j2 := seqNext_of_lt s hilt
    have hj12 : j1 ≠ j2 := Fin.ne_of_val_ne (by simp [j1, j2])
    have hev2 : Even j2.val := by
      obtain ⟨t, ht⟩ := hodd
      refine ⟨t + 1, by simp [j2]; omega⟩
    let T : Finset (Fin (d + 1)) := {j1, j2}
    rw [hprev, hnext, ← Finset.sum_sdiff (Finset.subset_univ T)]
    have hT : ∑ j ∈ T, (if Even j.val then s j else 0) = s j1 + s j2 := by
      dsimp only [T]
      rw [Finset.sum_pair hj12, ite_eq_left hev_prev, ite_eq_left hev2]
    rw [hT]
    exact Nat.le_add_left _ _
  · have hnext : seqNext s i = 0 := by
      rw [seqNext_def, dite_eq_right hilt]
    rw [hprev, hnext, add_zero]
    have hle := Finset.single_le_sum
      (f := fun j : Fin (d + 1) ↦ if Even j.val then s j else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j1)
    rwa [ite_eq_left hev_prev] at hle

private lemma excess_seq_eq_zero_and_halves (m R : ℕ) (s : Fin (m + 6) → ℕ)
    (_hs0 : s 0 = 0) (hslast : s (Fin.last (m + 5)) = 0)
    (hsl : s ⟨m + 4, by omega⟩ = 0)
    (hs_sum : ∑ i : Fin (m + 6), s i = R)
    (hadj_eq_EO : ∑ k : Fin (m + 5), s k.castSucc * s k.succ =
      (∑ i : Fin (m + 6), if Odd i.val then s i else 0) *
        (∑ i : Fin (m + 6), if Even i.val then s i else 0))
    (hEO_eq : (∑ i : Fin (m + 6), if Odd i.val then s i else 0) *
        (∑ i : Fin (m + 6), if Even i.val then s i else 0) =
      (R / 2) * ((R + 1) / 2))
    (hg_s : (m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2) ≤
      ∑ i : Fin (m + 6), i.val * s i) :
    (∀ i : Fin (m + 6), i.val ≠ m + 2 → i.val ≠ m + 3 → s i = 0) ∧
      s ⟨m + 2, by omega⟩ = R / 2 ∧ s ⟨m + 3, by omega⟩ = (R + 1) / 2 := by
  let E : ℕ := ∑ i : Fin (m + 6), if Odd i.val then s i else 0
  let O : ℕ := ∑ i : Fin (m + 6), if Even i.val then s i else 0
  have hEO : E + O = R := by
    rw [← hs_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.even_or_odd i.val with hev | hodd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), ite_eq_left hev, zero_add]
    · rw [ite_eq_left hodd, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), add_zero]
  let ia : Fin (m + 6) := ⟨m + 2, by omega⟩
  let ib : Fin (m + 6) := ⟨m + 3, by omega⟩
  have hiab : ia ≠ ib := Fin.ne_of_val_ne (by simp [ia, ib])
  let T : Finset (Fin (m + 6)) := {ia, ib}
  have hs_rest_le : ∀ i ∈ Finset.univ \ T, i.val ≤ m + 1 ∨ s i = 0 := by
    intro i hi
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hi
    have hna : i.val ≠ m + 2 := fun h ↦ hi.1 (Fin.ext h)
    have hnb : i.val ≠ m + 3 := fun h ↦ hi.2 (Fin.ext h)
    by_cases hle : i.val ≤ m + 1
    · exact Or.inl hle
    · right
      by_cases h4 : i.val = m + 4
      · exact (Fin.ext h4 : i = ⟨m + 4, by omega⟩) ▸ hsl
      · have hl : i = Fin.last (m + 5) := Fin.ext (by simp only [Fin.val_last]; omega)
        exact hl ▸ hslast
  have hs_split : ∑ i : Fin (m + 6), s i =
      (∑ i ∈ Finset.univ \ T, s i) + s ia + s ib := by
    rw [← Finset.sum_sdiff (Finset.subset_univ T)]
    dsimp only [T]
    rw [Finset.sum_pair hiab]
    ring
  have hgs_split : ∑ i : Fin (m + 6), i.val * s i =
      (∑ i ∈ Finset.univ \ T, i.val * s i) + (m + 2) * s ia + (m + 3) * s ib := by
    rw [← Finset.sum_sdiff (Finset.subset_univ T)]
    dsimp only [T]
    rw [Finset.sum_pair hiab]
    have hia_v : ia.val = m + 2 := rfl
    have hib_v : ib.val = m + 3 := rfl
    rw [hia_v, hib_v]
    ring
  have hgs_rest_le : ∑ i ∈ Finset.univ \ T, i.val * s i ≤
      (m + 1) * ∑ i ∈ Finset.univ \ T, s i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases hs_rest_le i hi with hle | h0
    · exact Nat.mul_le_mul_right _ hle
    · simp [h0]
  have hs_all_zero_and_ia :
      (∀ i : Fin (m + 6), i.val ≠ m + 2 → i.val ≠ m + 3 → s i = 0) ∧ R / 2 ≤ s ia := by
    by_cases hR0 : R = 0
    · refine ⟨fun i _ _ ↦ ?_, by simp [hR0]⟩
      have hle := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    · have hib_pos : 1 ≤ s ib := by
        by_contra h0
        have hib0 : s ib = 0 := by omega
        have htot : (∑ i ∈ Finset.univ \ T, s i) + s ia + s ib = R := by rw [← hs_split, hs_sum]
        have hgs_le : ∑ i : Fin (m + 6), i.val * s i ≤ (m + 2) * R := by
          have h1 : (m + 1) * (∑ i ∈ Finset.univ \ T, s i) + (m + 2) * s ia + (m + 3) * 0 ≤
              (m + 2) * ((∑ i ∈ Finset.univ \ T, s i) + s ia + 0) := by ring_nf; omega
          have h2 : (m + 2) * ((∑ i ∈ Finset.univ \ T, s i) + s ia + 0) = (m + 2) * R := by
            rw [← hib0, htot]
          rw [hgs_split, hib0]
          omega
        have hhalf : R / 2 + (R + 1) / 2 = R := by omega
        have hpos_up : 1 ≤ (R + 1) / 2 := by omega
        have h_exp1 : (m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2) =
            (m + 2) * (R / 2 + (R + 1) / 2) + (R + 1) / 2 := by ring
        rw [hhalf] at h_exp1
        omega
      have hsame_par : ∀ i : Fin (m + 6), i.val ≤ m + 1 →
          (Even i.val ↔ Odd (m + 3)) → s i = 0 := by
        intro i hle hpar
        by_contra hne0
        have hsi_pos : 1 ≤ s i := by omega
        have hstrict : ∑ k : Fin (m + 5), s k.castSucc * s k.succ < E * O := by
          rw [odd_sum_adjacent_mul_eq s hslast]
          rcases Nat.even_or_odd (m + 3) with hev_b | hodd_b
          · have hodd_i : Odd i.val :=
              Nat.not_even_iff_odd.mp fun he ↦ Nat.not_odd_iff_even.mpr hev_b (hpar.mp he)
            have hlt_i : seqPrev s i + seqNext s i + 1 ≤ O := by
              have hne1 : ib.val ≠ i.val - 1 := by simp [ib]; omega
              have hne2 : ib.val ≠ i.val + 1 := by simp [ib]; omega
              have hi0 : 0 < i.val := Nat.pos_of_ne_zero (by rintro h; simp [h] at hodd_i)
              let j1 : Fin (m + 6) := ⟨i.val - 1, by omega⟩
              have hj1b : j1 ≠ ib := Fin.ne_of_val_ne (by simp [j1, ib]; omega)
              have hev1 : Even j1.val := by
                obtain ⟨t, ht⟩ := hodd_i; refine ⟨t, by simp [j1]; omega⟩
              by_cases hilt : i.val + 1 < m + 6
              · let j2 : Fin (m + 6) := ⟨i.val + 1, hilt⟩
                have hj12 : j1 ≠ j2 := Fin.ne_of_val_ne (by simp [j1, j2])
                have hj2b : j2 ≠ ib := Fin.ne_of_val_ne (by simp [j2, ib]; omega)
                have hev2 : Even j2.val := by
                  obtain ⟨t, ht⟩ := hodd_i; refine ⟨t + 1, by simp [j2]; omega⟩
                let U : Finset (Fin (m + 6)) := {j1, j2, ib}
                have hU_sub : ∑ j ∈ U, (if Even j.val then s j else 0) ≤ O :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
                    (fun _ _ _ ↦ Nat.zero_le _)
                have hU_val : ∑ j ∈ U, (if Even j.val then s j else 0) =
                    s j1 + s j2 + s ib := by
                  dsimp only [U]
                  rw [Finset.sum_insert (by simp [hj12, hj1b]), Finset.sum_pair hj2b]
                  rw [ite_eq_left hev1, ite_eq_left hev2, ite_eq_left hev_b]
                  ring
                have hp : seqPrev s i = s j1 := seqPrev_of_pos s hi0
                have hn' : seqNext s i = s j2 := seqNext_of_lt s hilt
                rw [hp, hn']; omega
              · let U : Finset (Fin (m + 6)) := {j1, ib}
                have hU_sub : ∑ j ∈ U, (if Even j.val then s j else 0) ≤ O :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
                    (fun _ _ _ ↦ Nat.zero_le _)
                have hU_val : ∑ j ∈ U, (if Even j.val then s j else 0) = s j1 + s ib := by
                  dsimp only [U]
                  rw [Finset.sum_pair hj1b]
                  rw [ite_eq_left hev1, ite_eq_left hev_b]
                have hp : seqPrev s i = s j1 := seqPrev_of_pos s hi0
                have hn' : seqNext s i = 0 := by rw [seqNext_def, dite_eq_right hilt]
                rw [hp, hn']; omega
            have hterm_lt :
                (if Odd i.val then s i * (seqPrev s i + seqNext s i) else 0) <
                  (if Odd i.val then s i else 0) * O := by
              rw [ite_eq_left hodd_i, ite_eq_left hodd_i]
              exact Nat.mul_lt_mul_of_pos_left (by omega) hsi_pos
            dsimp only [E]
            rw [Finset.sum_mul]
            exact Finset.sum_lt_sum
              (fun j _ ↦ by
                by_cases hj : Odd j.val
                · rw [ite_eq_left hj, ite_eq_left hj]
                  exact Nat.mul_le_mul_left _ (odd_neighbor_sum_le_even_sum s j hj)
                · rw [ite_eq_right hj, ite_eq_right hj, zero_mul])
              ⟨i, Finset.mem_univ i, hterm_lt⟩
          · have hev_i : Even i.val := hpar.mpr hodd_b
            have hlt_b : seqPrev s ib + seqNext s ib + 1 ≤ O := by
              have hne1 : i.val ≠ ib.val - 1 := by simp [ib]; omega
              have hne2 : i.val ≠ ib.val + 1 := by simp [ib]; omega
              let j1 : Fin (m + 6) := ⟨ib.val - 1, by omega⟩
              let j2 : Fin (m + 6) := ⟨ib.val + 1, by simp [ib]⟩
              have hj12 : j1 ≠ j2 := Fin.ne_of_val_ne (by simp [j1, j2])
              have hj1i : j1 ≠ i := Fin.ne_of_val_ne (by simp [j1]; omega)
              have hj2i : j2 ≠ i := Fin.ne_of_val_ne (by simp [j2]; omega)
              have hev1 : Even j1.val := by
                obtain ⟨t, ht⟩ := hodd_b; refine ⟨t, by simp [j1, ib]; omega⟩
              have hev2 : Even j2.val := by
                obtain ⟨t, ht⟩ := hodd_b; refine ⟨t + 1, by simp [j2, ib]; omega⟩
              let U : Finset (Fin (m + 6)) := {j1, j2, i}
              have hU_sub : ∑ j ∈ U, (if Even j.val then s j else 0) ≤ O :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
                  (fun _ _ _ ↦ Nat.zero_le _)
              have hU_val : ∑ j ∈ U, (if Even j.val then s j else 0) =
                  s j1 + s j2 + s i := by
                dsimp only [U]
                rw [Finset.sum_insert (by simp [hj12, hj1i]), Finset.sum_pair hj2i]
                rw [ite_eq_left hev1, ite_eq_left hev2, ite_eq_left hev_i]
                ring
              have hp : seqPrev s ib = s j1 := seqPrev_of_pos s (by simp [ib])
              have hn' : seqNext s ib = s j2 := seqNext_of_lt s (by simp [ib])
              rw [hp, hn']; omega
            have hterm_lt :
                (if Odd ib.val then s ib * (seqPrev s ib + seqNext s ib) else 0) <
                  (if Odd ib.val then s ib else 0) * O := by
              rw [ite_eq_left hodd_b, ite_eq_left hodd_b]
              exact Nat.mul_lt_mul_of_pos_left (by omega) hib_pos
            dsimp only [E]
            rw [Finset.sum_mul]
            exact Finset.sum_lt_sum
              (fun j _ ↦ by
                by_cases hj : Odd j.val
                · rw [ite_eq_left hj, ite_eq_left hj]
                  exact Nat.mul_le_mul_left _ (odd_neighbor_sum_le_even_sum s j hj)
                · rw [ite_eq_right hj, ite_eq_right hj, zero_mul])
              ⟨ib, Finset.mem_univ ib, hterm_lt⟩
        have hEO_eq' : E * O = (R / 2) * ((R + 1) / 2) := hEO_eq
        omega
      have hia_ge : R / 2 ≤ s ia := by
        rcases Nat.even_or_odd (m + 3) with hev_b | hodd_b
        · have hodd_a : Odd ia.val := by
            obtain ⟨t, ht⟩ := hev_b; refine ⟨t - 1, by simp [ia]; omega⟩
          have hE_eq : E = s ia := by
            have hE_split : E = (∑ j ∈ Finset.univ \ T, if Odd j.val then s j else 0) +
                (if Odd ia.val then s ia else 0) + (if Odd ib.val then s ib else 0) := by
              dsimp only [E]
              rw [← Finset.sum_sdiff (Finset.subset_univ T)]
              dsimp only [T]
              rw [Finset.sum_pair hiab]
              ring
            have hrest_zero : ∑ j ∈ Finset.univ \ T, (if Odd j.val then s j else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              by_cases hj_odd : Odd j.val
              · rw [ite_eq_left hj_odd]
                rcases hs_rest_le j hj with hle | h0
                · exact hsame_par j hle
                    ⟨fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hj_odd),
                     fun ho ↦ absurd hev_b (Nat.not_even_iff_odd.mpr ho)⟩
                · exact h0
              · exact ite_eq_right hj_odd
            rw [hE_split, hrest_zero, ite_eq_left hodd_a,
              ite_eq_right (Nat.not_odd_iff_even.mpr hev_b)]
            ring
          have hEO_min : R / 2 ≤ E := by
            have hhalf : R / 2 + (R + 1) / 2 = R := by omega
            have hxy : R / 2 ≤ (R + 1) / 2 := by omega
            have hEO_eq' : E * O = (R / 2) * ((R + 1) / 2) := hEO_eq
            have hsum_EO : E + O = R / 2 + (R + 1) / 2 := hEO.trans hhalf.symm
            set e := E
            set o := O
            by_contra hlt
            let d := R / 2 - e
            have hd1 : 1 ≤ d := by dsimp only [d]; omega
            have hr1 : R / 2 = e + d := by dsimp only [d]; omega
            have ho_eq : o = (R + 1) / 2 + d := by dsimp only [d]; omega
            have h_id1 : e * o = e * ((R + 1) / 2) + e * d := by rw [ho_eq]; ring
            have h_id2 : (R / 2) * ((R + 1) / 2) = e * ((R + 1) / 2) + ((R + 1) / 2) * d := by
              rw [hr1]; ring
            have h_lt_d : e * d < ((R + 1) / 2) * d :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            omega
          exact hE_eq ▸ hEO_min
        · have hev_a : Even ia.val := by
            obtain ⟨t, ht⟩ := hodd_b; refine ⟨t, by simp [ia]; omega⟩
          have hO_eq : O = s ia := by
            have hO_split : O = (∑ j ∈ Finset.univ \ T, if Even j.val then s j else 0) +
                (if Even ia.val then s ia else 0) + (if Even ib.val then s ib else 0) := by
              dsimp only [O]
              rw [← Finset.sum_sdiff (Finset.subset_univ T)]
              dsimp only [T]
              rw [Finset.sum_pair hiab]
              ring
            have hrest_zero : ∑ j ∈ Finset.univ \ T, (if Even j.val then s j else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              by_cases hj_ev : Even j.val
              · rw [ite_eq_left hj_ev]
                rcases hs_rest_le j hj with hle | h0
                · exact hsame_par j hle ⟨fun _ ↦ hodd_b, fun _ ↦ hj_ev⟩
                · exact h0
              · exact ite_eq_right hj_ev
            rw [hO_split, hrest_zero, ite_eq_left hev_a,
              ite_eq_right (Nat.not_even_iff_odd.mpr hodd_b)]
            ring
          have hEO_min : R / 2 ≤ O := by
            have hhalf : R / 2 + (R + 1) / 2 = R := by omega
            have hxy : R / 2 ≤ (R + 1) / 2 := by omega
            have hEO_eq' : E * O = (R / 2) * ((R + 1) / 2) := hEO_eq
            have hsum_EO : E + O = R / 2 + (R + 1) / 2 := hEO.trans hhalf.symm
            set e := E
            set o := O
            by_contra hlt
            let d := R / 2 - o
            have hd1 : 1 ≤ d := by dsimp only [d]; omega
            have hr1 : R / 2 = o + d := by dsimp only [d]; omega
            have he_eq : e = (R + 1) / 2 + d := by dsimp only [d]; omega
            have h_id1 : e * o = o * ((R + 1) / 2) + o * d := by rw [he_eq]; ring
            have h_id2 : (R / 2) * ((R + 1) / 2) = o * ((R + 1) / 2) + ((R + 1) / 2) * d := by
              rw [hr1]; ring
            have h_lt_d : o * d < ((R + 1) / 2) * d :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            omega
          exact hO_eq ▸ hEO_min
      have hrest_sum_zero : ∑ i ∈ Finset.univ \ T, s i = 0 := by
        have hhalf : R / 2 + (R + 1) / 2 = R := by omega
        have htot : (∑ i ∈ Finset.univ \ T, s i) + s ia + s ib = R := by rw [← hs_split, hs_sum]
        have hg_up : (∑ i ∈ Finset.univ \ T, i.val * s i) + (m + 2) * s ia + (m + 3) * s ib ≤
            (m + 1) * (∑ i ∈ Finset.univ \ T, s i) + (m + 2) * s ia + (m + 3) * s ib := by
          omega
        rw [← hgs_split] at hg_up
        have hg_comb : (m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2) ≤
            (m + 1) * (∑ i ∈ Finset.univ \ T, s i) + (m + 2) * s ia + (m + 3) * s ib :=
          hg_s.trans hg_up
        set sr := ∑ i ∈ Finset.univ \ T, s i
        set sa := s ia
        set sb := s ib
        set q1 := R / 2
        set q2 := (R + 1) / 2
        have hhalf' : q1 + q2 = R := hhalf
        have hg_comb' : (m + 2) * q1 + (m + 3) * q2 ≤ (m + 1) * sr + (m + 2) * sa + (m + 3) * sb :=
          hg_comb
        have hm2_id : (m + 2) * (sr + sa + sb) = (m + 2) * (q1 + q2) := by
          rw [htot, hhalf']
        have hm2_exp : (m + 2) * sr + (m + 2) * sa + (m + 2) * sb =
            (m + 2) * q1 + (m + 2) * q2 := by
          calc
            (m + 2) * sr + (m + 2) * sa + (m + 2) * sb = (m + 2) * (sr + sa + sb) := by ring
            _ = (m + 2) * (q1 + q2) := hm2_id
            _ = (m + 2) * q1 + (m + 2) * q2 := by ring
        have hm1_exp : (m + 2) * sr = (m + 1) * sr + sr := by ring
        have hm3_sb : (m + 3) * sb = (m + 2) * sb + sb := by ring
        have hm3_up : (m + 3) * q2 = (m + 2) * q2 + q2 := by ring
        omega
      refine ⟨fun i hna hnb ↦ ?_, hia_ge⟩
      have hiT : i ∈ Finset.univ \ T := by
        simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or]
        exact ⟨fun h ↦ hna (congrArg Fin.val h), fun h ↦ hnb (congrArg Fin.val h)⟩
      have hle := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) hiT
      omega
  obtain ⟨hs_all_zero, hia_ge⟩ := hs_all_zero_and_ia
  have hab_sum : s ia + s ib = R := by
    have hrest : ∑ i ∈ Finset.univ \ T, s i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hi
      exact hs_all_zero i (fun h ↦ hi.1 (Fin.ext h)) (fun h ↦ hi.2 (Fin.ext h))
    rw [← hs_sum, hs_split, hrest, zero_add]
  have ha_val : s ia = R / 2 := by
    have hhalf : R / 2 + (R + 1) / 2 = R := by omega
    have hgs_eq : ∑ i : Fin (m + 6), i.val * s i = (m + 2) * s ia + (m + 3) * s ib := by
      rw [hgs_split]
      have hrest : ∑ i ∈ Finset.univ \ T, i.val * s i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hi
        rw [hs_all_zero i (fun h ↦ hi.1 (Fin.ext h)) (fun h ↦ hi.2 (Fin.ext h)), mul_zero]
      rw [hrest, zero_add]
    have hg_s' : (m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2) ≤ (m + 2) * s ia + (m + 3) * s ib :=
      hgs_eq ▸ hg_s
    set sa := s ia
    set sb := s ib
    set q1 := R / 2
    set q2 := (R + 1) / 2
    have hhalf' : q1 + q2 = R := hhalf
    have hab_sum' : sa + sb = R := hab_sum
    have hg_s'' : (m + 2) * q1 + (m + 3) * q2 ≤ (m + 2) * sa + (m + 3) * sb := hg_s'
    have hm2_id : (m + 2) * (sa + sb) = (m + 2) * (q1 + q2) := by
      rw [hab_sum', hhalf']
    have hm2_exp : (m + 2) * sa + (m + 2) * sb =
        (m + 2) * q1 + (m + 2) * q2 := by
      calc
        (m + 2) * sa + (m + 2) * sb = (m + 2) * (sa + sb) := by ring
        _ = (m + 2) * (q1 + q2) := hm2_id
        _ = (m + 2) * q1 + (m + 2) * q2 := by ring
    have hm3_sb : (m + 3) * sb = (m + 2) * sb + sb := by ring
    have hm3_up : (m + 3) * q2 = (m + 2) * q2 + q2 := by ring
    have hsa_le : sa ≤ q1 := by linarith
    have hia_ge' : q1 ≤ sa := hia_ge
    omega
  have hb_val : s ib = (R + 1) / 2 := by omega
  exact ⟨hs_all_zero, ha_val, hb_val⟩

/-- **Lemma 3.6** (`d ≥ 5`): Any sequence `X` satisfying `(A1)`–`(A5)` that is not beaten by
any other sequence satisfying `(A1)`–`(A5)` equals `X_{n,d}^{\kappa}`. -/
theorem lemma3_6_not_beaten_eq_kappaExtremalSeq {n d kappa : ℕ}
    (hd : 5 ≤ d) (hκ : 2 ≤ kappa) (hn : (d - 1) * kappa + 2 ≤ n)
    {X : Fin (d + 1) → ℕ} (hA : VertexConnLayerSeq n d kappa X)
    (hmax : ∀ Y : Fin (d + 1) → ℕ, VertexConnLayerSeq n d kappa Y → ¬ SeqBeats Y X) :
    X = kappaExtremalSeq n d kappa := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 5 := ⟨d - 5, by omega⟩
  have hsub1 : m + 5 - 1 = m + 4 := by omega
  rw [hsub1] at hn
  let s : Fin (m + 6) → ℕ := fun i ↦ if i.val = 0 ∨ i.val = m + 5 then 0 else X i - kappa
  have hs0 : s 0 = 0 := by simp [s]
  have hslast : s (Fin.last (m + 5)) = 0 := by simp [s]
  have hX_decomp : ∀ i : Fin (m + 6),
      X i = (if i.val = 0 ∨ i.val = m + 5 then 1 else kappa) + s i := by
    intro i
    dsimp only [s]
    split_ifs with h
    · rcases h with h0 | hl
      · rw [(Fin.ext h0 : i = 0), hA.a1]
      · rw [(Fin.ext hl : i = Fin.last (m + 5)), hA.a5]
    · push Not at h
      have hge := hA.a4 i (by omega) (by omega)
      omega
  let base : Fin (m + 6) → ℕ := fun i ↦ if i.val = 0 ∨ i.val = m + 5 then 1 else kappa
  have hbase_sum : ∑ i : Fin (m + 6), base i = (m + 4) * kappa + 2 := by
    have htot := sum_seq_m_plus_four (m := m + 1) base
      (a := kappa) (b := kappa)
      (by simp [base]) (by simp [base])
      (by dsimp only [base]; exact ite_eq_right (by simp))
      (by dsimp only [base]; exact ite_eq_right (by simp))
      (fun i h0 hl _ _ ↦ by dsimp only [base]; exact ite_eq_right (by omega))
    rw [htot]; ring
  let R : ℕ := n - (m + 4) * kappa - 2
  have hs_sum : ∑ i : Fin (m + 6), s i = R := by
    have htot : ∑ i : Fin (m + 6), X i =
        (∑ i : Fin (m + 6), base i) + ∑ i : Fin (m + 6), s i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ hX_decomp i
    rw [hA.a2, hbase_sum] at htot
    omega
  let E : ℕ := ∑ i : Fin (m + 6), if Odd i.val then s i else 0
  let O : ℕ := ∑ i : Fin (m + 6), if Even i.val then s i else 0
  have hEO : E + O = R := by
    rw [← hs_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.even_or_odd i.val with hev | hodd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev), ite_eq_left hev, zero_add]
    · rw [ite_eq_left hodd, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), add_zero]
  have hadj_le_EO : ∑ k : Fin (m + 5), s k.castSucc * s k.succ ≤ E * O := by
    rw [odd_sum_adjacent_mul_eq s hslast]
    calc
      ∑ i : Fin (m + 6), (if Odd i.val then s i * (seqPrev s i + seqNext s i) else 0) ≤
          ∑ i : Fin (m + 6), (if Odd i.val then s i else 0) * O := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hodd : Odd i.val
        · rw [ite_eq_left hodd, ite_eq_left hodd]
          exact Nat.mul_le_mul_left _ (odd_neighbor_sum_le_even_sum s i hodd)
        · rw [ite_eq_right hodd, ite_eq_right hodd, zero_mul]
      _ = E * O := by rw [← Finset.sum_mul]
  have hEO_le : E * O ≤ (R / 2) * ((R + 1) / 2) := by
    rcases Nat.even_or_odd R with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : R / 2 = t := by omega
      have h2 : (R + 1) / 2 = t := by omega
      rw [h1, h2]
      zify at hEO ht ⊢
      nlinarith [sq_nonneg ((E : ℤ) - (O : ℤ))]
    · have h1 : R / 2 = t := by omega
      have h2 : (R + 1) / 2 = t + 1 := by omega
      rw [h1, h2]
      rcases (by omega : E + 1 ≤ O ∨ O + 1 ≤ E) with hlt | hlt
      · zify at hEO ht hlt ⊢
        nlinarith [sq_nonneg ((O : ℤ) - (E : ℤ) - 1)]
      · zify at hEO ht hlt ⊢
        nlinarith [sq_nonneg ((E : ℤ) - (O : ℤ) - 1)]
  have hf_formula :
      seqF X + (kappa - 1) * s ⟨1, by omega⟩ + (kappa - 1) * s ⟨m + 4, by omega⟩ =
        (m + 3) * kappa * kappa + 2 * kappa + 2 * kappa * R +
          ∑ k : Fin (m + 5), s k.castSucc * s k.succ := by
    have hsum_pair :
        ∑ k : Fin (m + 5), (s k.castSucc + s k.succ) = 2 * R := by
      have hc : ∑ k : Fin (m + 5), s k.castSucc = R := by
        have h1 : ∑ i : Fin (m + 6), s i =
            (∑ k : Fin (m + 5), s k.castSucc) + s (Fin.last (m + 5)) :=
          Fin.sum_univ_castSucc s
        rw [hslast, add_zero, hs_sum] at h1
        exact h1.symm
      have hs' : ∑ k : Fin (m + 5), s k.succ = R := by
        have h1 : ∑ i : Fin (m + 6), s i = s 0 + ∑ k : Fin (m + 5), s k.succ :=
          Fin.sum_univ_succ s
        rw [hs0, zero_add, hs_sum] at h1
        exact h1.symm
      rw [Finset.sum_add_distrib, hc, hs']
      ring
    have hexpand : ∀ k : Fin (m + 5),
        X k.castSucc * X k.succ +
          (if k.val = 0 then (kappa - 1) * s k.succ else 0) +
          (if k.val = m + 4 then (kappa - 1) * s k.castSucc else 0) =
        base k.castSucc * base k.succ +
          kappa * (s k.castSucc + s k.succ) + s k.castSucc * s k.succ := by
      intro k
      have hk_lt := k.isLt
      have hk1 := hX_decomp k.castSucc
      have hk2 := hX_decomp k.succ
      change X k.castSucc = base k.castSucc + s k.castSucc at hk1
      change X k.succ = base k.succ + s k.succ at hk2
      rw [hk1, hk2]
      by_cases hk0 : k.val = 0
      · have hb1 : base k.castSucc = 1 := by
          dsimp only [base]; exact ite_eq_left (Or.inl (by simp [hk0]))
        have hb2 : base k.succ = kappa := by
          dsimp only [base]; exact ite_eq_right (by simp [hk0])
        have hs1 : s k.castSucc = 0 := by
          dsimp only [s]; exact ite_eq_left (Or.inl (by simp [hk0]))
        rw [hb1, hb2, hs1, ite_eq_left hk0, ite_eq_right (by omega)]
        zify [show 1 ≤ kappa by omega]
        ring
      · by_cases hkl : k.val = m + 4
        · have hb1 : base k.castSucc = kappa := by
            dsimp only [base]; exact ite_eq_right (by simp [hkl])
          have hb2 : base k.succ = 1 := by
            dsimp only [base]; exact ite_eq_left (Or.inr (by simp [hkl]))
          have hs2 : s k.succ = 0 := by
            dsimp only [s]; exact ite_eq_left (Or.inr (by simp [hkl]))
          rw [hb1, hb2, hs2, ite_eq_right hk0, ite_eq_left hkl]
          zify [show 1 ≤ kappa by omega]
          ring
        · have hb1 : base k.castSucc = kappa := by
            dsimp only [base]; exact ite_eq_right (by dsimp only [Fin.val_castSucc]; omega)
          have hb2 : base k.succ = kappa := by
            dsimp only [base]; exact ite_eq_right (by dsimp only [Fin.val_succ]; omega)
          rw [hb1, hb2, ite_eq_right hk0, ite_eq_right hkl]
          ring
    have hbase_f : ∑ k : Fin (m + 5), base k.castSucc * base k.succ =
        (m + 3) * kappa * kappa + 2 * kappa := by
      have hv := seqF_seq_m_plus_four (m := m + 1) (by omega) base
        (a := kappa) (b := kappa)
        (by simp [base]) (by simp [base])
        (by dsimp only [base]; exact ite_eq_right (by simp))
        (by dsimp only [base]; exact ite_eq_right (by simp))
        (fun i h0 hl _ _ ↦ by dsimp only [base]; exact ite_eq_right (by omega))
      rw [seqF_def] at hv
      rw [hv]
      simp only [Nat.add_sub_cancel]
      ring
    have htot_k :
        (∑ k : Fin (m + 5), X k.castSucc * X k.succ) +
          (∑ k : Fin (m + 5), if k.val = 0 then (kappa - 1) * s k.succ else 0) +
          (∑ k : Fin (m + 5), if k.val = m + 4 then (kappa - 1) * s k.castSucc else 0) =
        (∑ k : Fin (m + 5), base k.castSucc * base k.succ) +
          kappa * (∑ k : Fin (m + 5), (s k.castSucc + s k.succ)) +
          ∑ k : Fin (m + 5), s k.castSucc * s k.succ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hexpand k
    have hk0_sum : (∑ k : Fin (m + 5), if k.val = 0 then (kappa - 1) * s k.succ else 0) =
        (kappa - 1) * s ⟨1, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      simp
    have hkl_sum : (∑ k : Fin (m + 5), if k.val = m + 4 then (kappa - 1) * s k.castSucc else 0) =
        (kappa - 1) * s ⟨m + 4, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]
      have hpre : ∑ k : Fin (m + 4),
          (if k.castSucc.val = m + 4 then (kappa - 1) * s k.castSucc.castSucc else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun h ↦ by simp at h; omega)
      rw [hpre, zero_add, ite_eq_left (by simp)]
      rfl
    rw [hk0_sum, hkl_sum, hbase_f, hsum_pair] at htot_k
    rw [seqF_def]
    linarith
  let X_ext := kappaExtremalSeq n (m + 5) kappa
  have hA_ext : VertexConnLayerSeq n (m + 5) kappa X_ext :=
    vertexConnLayerSeq_kappaExtremalSeq hκ (Or.inr ⟨by omega, hn⟩)
  have hR1 : (n - (m + 2) * kappa - 2) / 2 = R / 2 + kappa := by
    have : n - (m + 2) * kappa - 2 = R + 2 * kappa := by
      have : (m + 4) * kappa = (m + 2) * kappa + 2 * kappa := by ring
      omega
    omega
  have hR2 : (n - (m + 2) * kappa - 1) / 2 = (R + 1) / 2 + kappa := by
    have : n - (m + 2) * kappa - 1 = R + 2 * kappa + 1 := by
      have : (m + 4) * kappa = (m + 2) * kappa + 2 * kappa := by ring
      omega
    omega
  have hf_ext : seqF X_ext =
      (m + 3) * kappa * kappa + 2 * kappa + 2 * kappa * R + (R / 2) * ((R + 1) / 2) := by
    have hv := seqF_kappaExtremalSeq hκ (Or.inr ⟨by omega, hn⟩)
    rw [ite_eq_right (by omega)] at hv
    have hsub2 : m + 5 - 3 = m + 2 := by omega
    rw [hsub2, hR1, hR2] at hv
    have hR3 : n - 2 * kappa = (m + 2) * kappa + 2 + R := by
      have : (m + 4) * kappa = (m + 2) * kappa + 2 * kappa := by ring
      omega
    rw [hR3] at hv
    have hhalf : R / 2 + (R + 1) / 2 = R := by omega
    rw [hv]
    calc
      ((m + 2) * kappa + 2 + R) * kappa + (R / 2 + kappa) * ((R + 1) / 2 + kappa) =
          (m + 3) * kappa * kappa + 2 * kappa + kappa * R +
            kappa * (R / 2 + (R + 1) / 2) + (R / 2) * ((R + 1) / 2) := by ring
      _ = (m + 3) * kappa * kappa + 2 * kappa + 2 * kappa * R + (R / 2) * ((R + 1) / 2) := by
          rw [hhalf]; ring
  have hnot_beat := hmax X_ext hA_ext
  have hf_le : seqF X ≤ seqF X_ext := by
    rw [hf_ext]
    omega
  have hf_eq : seqF X = seqF X_ext := by
    by_contra hne
    exact hnot_beat (Or.inl (by omega))
  have hg_ge : seqG X_ext ≤ seqG X := by
    by_contra hlt
    exact hnot_beat (Or.inr ⟨hf_eq, by omega⟩)
  have hs1_zero : s ⟨1, by omega⟩ = 0 := by
    have : (kappa - 1) * s ⟨1, by omega⟩ = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
  have hsl_zero : s ⟨m + 4, by omega⟩ = 0 := by
    have : (kappa - 1) * s ⟨m + 4, by omega⟩ = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
  have hadj_eq_EO : ∑ k : Fin (m + 5), s k.castSucc * s k.succ = E * O := by omega
  have hEO_eq : E * O = (R / 2) * ((R + 1) / 2) := by omega
  let diff : Fin (m + 6) → ℕ := fun i ↦
    if i.val = m + 2 then R / 2 else if i.val = m + 3 then (R + 1) / 2 else 0
  have hXext_decomp : ∀ i : Fin (m + 6), X_ext i = base i + diff i := by
    intro i
    have hsub2 : m + 5 - 3 = m + 2 := by omega
    dsimp only [X_ext, kappaExtremalSeq, base, diff]
    rw [ite_eq_right (by omega), hsub2, hR1, hR2]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left (Or.inl h0), ite_eq_right (by omega),
        ite_eq_right (by omega), add_zero]
    · by_cases hl : i.val = m + 5
      · rw [ite_eq_right h0, ite_eq_left hl, ite_eq_left (Or.inr hl),
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · have h0l : ¬ (i.val = 0 ∨ i.val = m + 5) := by omega
        rw [ite_eq_right h0, ite_eq_right hl, ite_eq_right h0l]
        by_cases ha : i.val + 3 = m + 5
        · rw [ite_eq_left ha, ite_eq_left (show i.val = m + 2 by omega), Nat.add_comm]
        · by_cases hb : i.val + 2 = m + 5
          · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right (show i.val ≠ m + 2 by omega),
              ite_eq_left (show i.val = m + 3 by omega), Nat.add_comm]
          · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (show i.val ≠ m + 2 by omega),
              ite_eq_right (show i.val ≠ m + 3 by omega), add_zero]
  have hgX : seqG X = (∑ i : Fin (m + 6), i.val * base i) +
      ∑ i : Fin (m + 6), i.val * s i := by
    rw [seqG_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hX_decomp i]
    ring
  have hgExt : seqG X_ext = (∑ i : Fin (m + 6), i.val * base i) +
      ((m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2)) := by
    rw [seqG_def]
    have hdiff_sum : ∑ i : Fin (m + 6), i.val * diff i =
        (m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2) := by
      let T : Finset (Fin (m + 6)) := {⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩}
      have hne12 : (⟨m + 2, by omega⟩ : Fin (m + 6)) ≠ ⟨m + 3, by omega⟩ :=
        Fin.ne_of_val_ne (by simp)
      rw [← Finset.sum_sdiff (Finset.subset_univ T)]
      have hrest : ∑ i ∈ Finset.univ \ T, i.val * diff i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_or] at hi
        have h1 : i.val ≠ m + 2 := fun h ↦ hi.1 (Fin.ext h)
        have h2 : i.val ≠ m + 3 := fun h ↦ hi.2 (Fin.ext h)
        simp [diff, h1, h2]
      rw [hrest, zero_add]
      simp [T, hne12, diff]
    rw [← hdiff_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hXext_decomp i]
    ring
  have hg_s : (m + 2) * (R / 2) + (m + 3) * ((R + 1) / 2) ≤
      ∑ i : Fin (m + 6), i.val * s i := by omega
  obtain ⟨hs_all_zero, ha_val, hb_val⟩ :=
    excess_seq_eq_zero_and_halves m R s hs0 hslast hsl_zero hs_sum hadj_eq_EO hEO_eq hg_s
  let ia : Fin (m + 6) := ⟨m + 2, by omega⟩
  let ib : Fin (m + 6) := ⟨m + 3, by omega⟩
  ext i
  change X i = X_ext i
  rw [hX_decomp i, hXext_decomp i]
  dsimp only [base, diff]
  by_cases ha : i.val = m + 2
  · have ha' : i = ia := Fin.ext ha
    subst ha'
    rw [ite_eq_left ha, ha_val]
  · by_cases hb : i.val = m + 3
    · have hb' : i = ib := Fin.ext hb
      subst hb'
      rw [ite_eq_right ha, ite_eq_left hb, hb_val]
    · rw [ite_eq_right ha, ite_eq_right hb, hs_all_zero i ha hb]

/-- Well-foundedness reduction: every sequence `X` satisfying `(A1)`–`(A5)` has
`f(X) \le f(X_{n,d}^{\kappa})` when `d ≥ 5`. -/
theorem seqF_le_kappaExtremalSeq_of_vertexConnLayerSeq {n d kappa : ℕ}
    (hd : 5 ≤ d) (hκ : 2 ≤ kappa) (hn : (d - 1) * kappa + 2 ≤ n)
    {X : Fin (d + 1) → ℕ} (hA : VertexConnLayerSeq n d kappa X) :
    seqF X ≤ seqF (kappaExtremalSeq n d kappa) := by
  let M : ℕ := d * n * n * (d * n + 1) + d * n
  have hbound : ∀ Y : Fin (d + 1) → ℕ, ∑ i : Fin (d + 1), Y i = n → seqPotential n Y ≤ M := by
    intro Y hsum
    have hf : seqF Y ≤ d * n * n := by
      calc
        seqF Y = ∑ i : Fin d, Y i.castSucc * Y i.succ := rfl
        _ ≤ ∑ _i : Fin d, n * n := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul ?_ ?_
          · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq hsum
          · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq hsum
        _ = d * (n * n) := by simp
        _ = d * n * n := by ring
    have hg : seqG Y ≤ d * n := (seqG_le_mul_sum Y).trans_eq (by rw [hsum])
    rw [seqPotential_def]
    have hmul : seqF Y * (d * n + 1) ≤ d * n * n * (d * n + 1) := Nat.mul_le_mul_right _ hf
    omega
  have hwf : ∀ (p : ℕ) (Y : Fin (d + 1) → ℕ),
      M - seqPotential n Y = p → VertexConnLayerSeq n d kappa Y →
        seqF Y ≤ seqF (kappaExtremalSeq n d kappa) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro Y hp hAY
      by_cases hbeat : ∃ Z : Fin (d + 1) → ℕ, VertexConnLayerSeq n d kappa Z ∧ SeqBeats Z Y
      · obtain ⟨Z, hAZ, hZY⟩ := hbeat
        have hlt_pot : seqPotential n Y < seqPotential n Z :=
          seqPotential_lt_of_seqBeats hAY.a2 hZY
        have hle_M : seqPotential n Z ≤ M := hbound Z hAZ.a2
        have hlt : M - seqPotential n Z < p := by omega
        have hle1 : seqF Y ≤ seqF Z := by
          rcases hZY with h1 | ⟨h2, _⟩ <;> omega
        exact hle1.trans (ih (M - seqPotential n Z) hlt Z rfl hAZ)
      · push Not at hbeat
        have heq := lemma3_6_not_beaten_eq_kappaExtremalSeq hd hκ hn hAY hbeat
        rw [heq]
  exact hwf (M - seqPotential n X) X rfl hA

/-- **Theorem 3.7** (`d ≥ 5`): Any `κ`-connected bipartite graph `G` of order `n` and diameter
`d ≥ 5` (`κ ≥ 2`, `n ≥ (d - 1)κ + 2`) satisfies `m(G) \le m(G(X_{n,d}^{\kappa}))`. -/
theorem theorem3_7_card_edgeFinset_le {V : Type*} [Fintype V]
    {n d kappa : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hκ : G.IsVertexConnected kappa)
    (hd : 5 ≤ d) (hκ2 : 2 ≤ kappa) (hn_ge : (d - 1) * kappa + 2 ≤ n)
    (hn : Fintype.card V = n) (hdiam : G.diam = d) :
    #G.edgeFinset ≤ #(SeqGraph (kappaExtremalSeq n d kappa)).edgeFinset := by
  subst hdiam
  obtain ⟨X, hA, hle⟩ :=
    exists_seq_vertexConnLayerSeq_of_isVertexConnected G hBip hconn hκ (by omega) hn
  calc
    #G.edgeFinset ≤ seqF X := hle
    _ ≤ seqF (kappaExtremalSeq n G.diam kappa) :=
      seqF_le_kappaExtremalSeq_of_vertexConnLayerSeq hd hκ2 hn_ge hA
    _ = #(SeqGraph (kappaExtremalSeq n G.diam kappa)).edgeFinset :=
      (card_edgeFinset_seqGraph _).symm

/-- **Theorem 3.5** (`d = 3`): Any `κ`-connected bipartite graph `G` of order `n` and diameter `3`
(`κ ≥ 2`, `n ≥ 2κ + 2`) satisfies `m(G) \le m(G(X_{n,3}^{\kappa}))`. -/
theorem theorem3_5_diam_three_le {V : Type*} [Fintype V]
    {n kappa : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hκ : G.IsVertexConnected kappa)
    (hκ2 : 2 ≤ kappa) (hn_ge : 2 * kappa + 2 ≤ n)
    (hn : Fintype.card V = n) (hdiam : G.diam = 3) :
    #G.edgeFinset ≤ #(SeqGraph (kappaExtremalSeq n 3 kappa)).edgeFinset := by
  obtain ⟨X0, hA0, hle0⟩ :=
    exists_seq_vertexConnLayerSeq_of_isVertexConnected G hBip hconn hκ (by omega) hn
  have hcast : G.diam + 1 = 4 := by omega
  let X : Fin 4 → ℕ := fun i ↦ X0 ⟨i.val, by omega⟩
  have hsum : ∑ i : Fin 4, X i = n := (sum_fin_cast_eq hcast X0).trans hA0.a2
  have hf_eq : seqF X = seqF X0 := seqF_fin_cast_eq hdiam X0
  rw [Fin.sum_univ_four] at hsum
  have h0 : X 0 = 1 := hA0.a1
  have h3 : X 3 = 1 := by
    have : (⟨3, by omega⟩ : Fin (G.diam + 1)) = Fin.last G.diam := Fin.ext (by simp [hdiam])
    dsimp [X]; rw [this]; exact hA0.a5
  have hfX : seqF X = (n - 2) + X 1 * X 2 := by
    rw [seqF_def, Fin.sum_univ_three]
    change X 0 * X 1 + X 1 * X 2 + X 2 * X 3 = _
    rw [h0, h3]
    omega
  have hf_ext := seqF_kappaExtremalSeq hκ2 (Or.inl ⟨rfl, hn_ge⟩)
  simp only [↓reduceIte] at hf_ext
  have hprod : X 1 * X 2 ≤ ((n - 2) / 2) * ((n - 1) / 2) := by
    by_cases heven : Even n
    · obtain ⟨k, rfl⟩ := heven
      have hsub1 : (k + k - 2) / 2 = k - 1 := by omega
      have hsub2 : (k + k - 1) / 2 = k - 1 := by omega
      have h12 : X 1 + X 2 + 2 = k + k := by omega
      rw [hsub1, hsub2]
      zify [show 1 ≤ k by omega] at h12 ⊢
      nlinarith [sq_nonneg ((X 1 : ℤ) - (X 2 : ℤ))]
    · rw [Nat.not_even_iff_odd] at heven
      obtain ⟨k, rfl⟩ := heven
      have hsub1 : (2 * k + 1 - 2) / 2 = k - 1 := by omega
      have hsub2 : (2 * k + 1 - 1) / 2 = k := by omega
      have h12 : X 1 + X 2 + 1 = 2 * k := by omega
      rw [hsub1, hsub2]
      rcases (by omega : X 1 + 1 ≤ X 2 ∨ X 2 + 1 ≤ X 1) with hlt | hlt
      · zify [show 1 ≤ k by omega] at h12 hlt ⊢
        nlinarith [sq_nonneg ((X 2 : ℤ) - (X 1 : ℤ) - 1)]
      · zify [show 1 ≤ k by omega] at h12 hlt ⊢
        nlinarith [sq_nonneg ((X 1 : ℤ) - (X 2 : ℤ) - 1)]
  calc
    #G.edgeFinset ≤ seqF X0 := hle0
    _ = seqF X := hf_eq.symm
    _ = (n - 2) + X 1 * X 2 := hfX
    _ ≤ (n - 2) + ((n - 2) / 2) * ((n - 1) / 2) := by omega
    _ = seqF (kappaExtremalSeq n 3 kappa) := hf_ext.symm
    _ = #(SeqGraph (kappaExtremalSeq n 3 kappa)).edgeFinset := (card_edgeFinset_seqGraph _).symm

/-- **Repaired `d = 4` upper bound**: Any `κ`-connected bipartite graph `G` of order `n` and
diameter `4` satisfies `m(G) \le (n - 1)^2 / 4`. -/
theorem diam_four_vertex_connected_le {V : Type*} [Fintype V]
    {n kappa : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hκ : G.IsVertexConnected kappa)
    (hn : Fintype.card V = n) (hdiam : G.diam = 4) :
    #G.edgeFinset ≤ (n - 1) ^ 2 / 4 := by
  obtain ⟨X0, hA0, hle0⟩ :=
    exists_seq_vertexConnLayerSeq_of_isVertexConnected G hBip hconn hκ (by omega) hn
  have hcast : G.diam + 1 = 5 := by omega
  let X : Fin 5 → ℕ := fun i ↦ X0 ⟨i.val, by omega⟩
  have hsum : ∑ i : Fin 5, X i = n := (sum_fin_cast_eq hcast X0).trans hA0.a2
  have hf_eq : seqF X = seqF X0 := seqF_fin_cast_eq hdiam X0
  rw [Fin.sum_univ_five] at hsum
  have h0 : X 0 = 1 := hA0.a1
  have h4 : X 4 = 1 := by
    have : (⟨4, by omega⟩ : Fin (G.diam + 1)) = Fin.last G.diam := Fin.ext (by simp [hdiam])
    dsimp [X]; rw [this]; exact hA0.a5
  have hfX : seqF X = (X 1 + X 3) * (X 2 + 1) := by
    rw [seqF_def, Fin.sum_univ_four]
    change X 0 * X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 = _
    rw [h0, h4]
    ring
  have hprod : (X 1 + X 3) * (X 2 + 1) ≤ (n - 1) ^ 2 / 4 := by
    by_cases heven : Even (n - 1)
    · obtain ⟨k, hk⟩ := heven
      have hsq : (n - 1) ^ 2 / 4 = k * k := by
        rw [hk]
        have : (k + k) ^ 2 = 4 * (k * k) := by ring
        omega
      have hab : (X 1 + X 3) + (X 2 + 1) = k + k := by omega
      rw [hsq]
      zify at hab ⊢
      nlinarith [sq_nonneg ((X 1 : ℤ) + (X 3 : ℤ) - ((X 2 : ℤ) + 1))]
    · rw [Nat.not_even_iff_odd] at heven
      obtain ⟨k, hk⟩ := heven
      have hsq : (n - 1) ^ 2 / 4 = k * (k + 1) := by
        rw [hk]
        have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        omega
      have hab : (X 1 + X 3) + (X 2 + 1) = 2 * k + 1 := by omega
      rw [hsq]
      rcases (by omega : (X 1 + X 3) + 1 ≤ X 2 + 1 ∨ (X 2 + 1) + 1 ≤ X 1 + X 3) with hlt | hlt
      · zify at hab hlt ⊢
        nlinarith [sq_nonneg (((X 2 : ℤ) + 1) - ((X 1 : ℤ) + (X 3 : ℤ)) - 1)]
      · zify at hab hlt ⊢
        nlinarith [sq_nonneg (((X 1 : ℤ) + (X 3 : ℤ)) - ((X 2 : ℤ) + 1) - 1)]
  exact hle0.trans (hf_eq ▸ (hfX ▸ hprod))

/-- Sharpness witness for `diam_four_vertex_connected_le`: for `1 ≤ kappa` and `4 * kappa + 1 ≤ n`,
`G((1, kappa, n / 2 - 1, (n - 1) / 2 - kappa, 1))` is a `κ`-connected bipartite graph of order `n`
and diameter `4` achieving `(n - 1)^2 / 4` edges. -/
theorem diam_four_vertex_connected_sharpness {n kappa : ℕ}
    (hκ : 1 ≤ kappa) (hn : 4 * kappa + 1 ≤ n) :
    let X : Fin 5 → ℕ := ![1, kappa, n / 2 - 1, (n - 1) / 2 - kappa, 1]
    (SeqGraph X).IsBipartite ∧
      Fintype.card (SeqVert X) = n ∧
      (SeqGraph X).diam = 4 ∧
      (SeqGraph X).IsVertexConnected kappa ∧
      #(SeqGraph X).edgeFinset = (n - 1) ^ 2 / 4 := by
  intro X
  have hpos : ∀ i : Fin 5, 0 < X i := by
    intro i; fin_cases i <;> simp [X] <;> omega
  have hA4 : ∀ i : Fin 5, 0 < i.val → i.val < 4 → kappa ≤ X i := by
    intro i hi0 hi4; fin_cases i <;> simp [X] at hi0 hi4 ⊢ <;> omega
  refine ⟨isBipartite_seqGraph X, ?_, diam_seqGraph (by omega) hpos,
    isVertexConnected_seqGraph (by omega) hpos hA4, ?_⟩
  · rw [card_seqVert, Fin.sum_univ_five]
    simp [X]
    omega
  · rw [card_edgeFinset_seqGraph, seqF_def, Fin.sum_univ_four]
    simp only [X, Fin.isValue]
    change 1 * kappa + kappa * (n / 2 - 1) + (n / 2 - 1) * ((n - 1) / 2 - kappa) +
      ((n - 1) / 2 - kappa) * 1 = (n - 1) ^ 2 / 4
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = kappa + 1 + m := ⟨k - (kappa + 1), by omega⟩
      have h1 : (kappa + 1 + m + (kappa + 1 + m)) / 2 - 1 = kappa + m := by omega
      have h2 : (kappa + 1 + m + (kappa + 1 + m) - 1) / 2 - kappa = m := by omega
      have h3 : (kappa + 1 + m + (kappa + 1 + m) - 1) ^ 2 / 4 =
          (kappa + 1 + m) * (kappa + m) := by
        have hsub : kappa + 1 + m + (kappa + 1 + m) - 1 = 2 * (kappa + m) + 1 := by omega
        rw [hsub]
        have : (2 * (kappa + m) + 1) ^ 2 = 4 * ((kappa + 1 + m) * (kappa + m)) + 1 := by ring
        omega
      rw [h1, h2, h3]
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, k = kappa + m := ⟨k - kappa, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, kappa + m = r + 1 := ⟨kappa + m - 1, by omega⟩
      have h1 : (2 * (kappa + m) + 1) / 2 - 1 = r := by omega
      have h2 : (2 * (kappa + m) + 1 - 1) / 2 - kappa = m := by omega
      have h3 : (2 * (kappa + m) + 1 - 1) ^ 2 / 4 = (r + 1) * (r + 1) := by
        have hsub : 2 * (kappa + m) + 1 - 1 = 2 * (r + 1) := by omega
        rw [hsub]
        have : (2 * (r + 1)) ^ 2 = 4 * ((r + 1) * (r + 1)) := by ring
        omega
      rw [h1, h2, h3]
      nlinarith

/-- **Corollary 3.8**: Closed-form sharp upper bounds on the size of a `κ`-connected bipartite
graph of order `n` and diameter `d = 3` or `d ≥ 5`, together with sharpness witnesses
`G(X_{n,d}^{\kappa})`. -/
theorem corollary3_8_bounds {V : Type*} [Fintype V]
    {n d kappa : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hκ : G.IsVertexConnected kappa)
    (hκ2 : 2 ≤ kappa) (hn : Fintype.card V = n) (hdiam : G.diam = d)
    (hdn : (d = 3 ∧ 2 * kappa + 2 ≤ n) ∨ (5 ≤ d ∧ (d - 1) * kappa + 2 ≤ n)) :
    #G.edgeFinset ≤
      if d = 3 then
        if Even n then (n ^ 2 - 4) / 4 else (n ^ 2 - 5) / 4
      else
        (n - 2 * kappa) * kappa +
          ((n - (d - 3) * kappa - 1) / 2) * ((n - (d - 3) * kappa - 2) / 2) := by
  rcases hdn with ⟨rfl, hn3⟩ | ⟨hd5, hnd⟩
  · have h3 := theorem3_5_diam_three_le G hBip hconn hκ hκ2 hn3 hn hdiam
    rw [card_edgeFinset_seqGraph, seqF_kappaExtremalSeq hκ2 (Or.inl ⟨rfl, hn3⟩)] at h3
    simp only [↓reduceIte] at h3 ⊢
    by_cases heven : Even n
    · simp only [heven, ↓reduceIte]
      obtain ⟨k, rfl⟩ := heven
      have hsub1 : (k + k - 2) / 2 = k - 1 := by omega
      have hsub2 : (k + k - 1) / 2 = k - 1 := by omega
      have hsq : ((k + k) ^ 2 - 4) / 4 = k * k - 1 := by
        have : (k + k) ^ 2 = 4 * (k * k) := by ring
        omega
      rw [hsub1, hsub2] at h3
      rw [hsq]
      have h3' : #G.edgeFinset + 2 ≤ (k + k) + (k - 1) * (k - 1) := by omega
      zify [show 1 ≤ k by omega] at h3' ⊢
      rw [Nat.cast_sub (show 1 ≤ k * k by nlinarith)]
      push_cast
      nlinarith
    · simp only [heven, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at heven
      obtain ⟨k, rfl⟩ := heven
      have hsub1 : (2 * k + 1 - 2) / 2 = k - 1 := by omega
      have hsub2 : (2 * k + 1 - 1) / 2 = k := by omega
      have hsq : ((2 * k + 1) ^ 2 - 5) / 4 = k * k + k - 1 := by
        have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        omega
      rw [hsub1, hsub2] at h3
      rw [hsq]
      have h3' : #G.edgeFinset + 1 ≤ (2 * k) + (k - 1) * k := by omega
      zify [show 1 ≤ k by omega] at h3' ⊢
      rw [Nat.cast_sub (show 1 ≤ k * k + k by nlinarith)]
      push_cast
      ring_nf at h3' ⊢
      linarith
  · have h5 := theorem3_7_card_edgeFinset_le G hBip hconn hκ hd5 hκ2 hnd hn hdiam
    rw [card_edgeFinset_seqGraph, seqF_kappaExtremalSeq hκ2 (Or.inr ⟨by omega, hnd⟩)] at h5
    simp only [show d ≠ 3 by omega, ↓reduceIte] at h5 ⊢
    linarith

/-- Realization of `G(X_{n,d}^{\kappa})`: `G(X_{n,d}^{\kappa})` is a `κ`-connected bipartite
graph of order `n` and diameter `d`. -/
theorem seqGraph_kappaExtremalSeq_realizes {n d kappa : ℕ} (hκ : 2 ≤ kappa)
    (hdn : (d = 3 ∧ 2 * kappa + 2 ≤ n) ∨ (4 ≤ d ∧ (d - 1) * kappa + 2 ≤ n)) :
    (SeqGraph (kappaExtremalSeq n d kappa)).IsBipartite ∧
      Fintype.card (SeqVert (kappaExtremalSeq n d kappa)) = n ∧
      (SeqGraph (kappaExtremalSeq n d kappa)).diam = d ∧
      (SeqGraph (kappaExtremalSeq n d kappa)).IsVertexConnected kappa := by
  have hA := vertexConnLayerSeq_kappaExtremalSeq hκ hdn
  have hd3 : 3 ≤ d := by rcases hdn with ⟨rfl, _⟩ | ⟨hd4, _⟩ <;> omega
  have hpos : ∀ i : Fin (d + 1), 0 < kappaExtremalSeq n d kappa i := by
    intro i
    by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0; rw [this, hA.a1]; omega
    · by_cases hl : i.val = d
      · have : i = Fin.last d := Fin.ext hl; rw [this, hA.a5]; omega
      · have := hA.a4 i (by omega) (by omega); omega
  refine ⟨isBipartite_seqGraph _, (card_seqVert _).trans hA.a2,
    diam_seqGraph (by omega) hpos,
    isVertexConnected_seqGraph hd3 hpos hA.a4⟩

/-- Sharpness witness for `Corollary 3.8`: `G(X_{n,d}^{\kappa})` achieves the closed-form
upper bound of `Corollary 3.8` for `d = 3` and `d ≥ 5`. -/
theorem corollary3_8_sharpness {n d kappa : ℕ} (hκ : 2 ≤ kappa)
    (hdn : (d = 3 ∧ 2 * kappa + 2 ≤ n) ∨ (5 ≤ d ∧ (d - 1) * kappa + 2 ≤ n)) :
    (SeqGraph (kappaExtremalSeq n d kappa)).IsBipartite ∧
      Fintype.card (SeqVert (kappaExtremalSeq n d kappa)) = n ∧
      (SeqGraph (kappaExtremalSeq n d kappa)).diam = d ∧
      (SeqGraph (kappaExtremalSeq n d kappa)).IsVertexConnected kappa ∧
      #(SeqGraph (kappaExtremalSeq n d kappa)).edgeFinset =
        if d = 3 then
          if Even n then (n ^ 2 - 4) / 4 else (n ^ 2 - 5) / 4
        else
          (n - 2 * kappa) * kappa +
            ((n - (d - 3) * kappa - 1) / 2) * ((n - (d - 3) * kappa - 2) / 2) := by
  have hreal := seqGraph_kappaExtremalSeq_realizes hκ
    (hdn.imp_right fun ⟨hd5, hn⟩ ↦ ⟨by omega, hn⟩)
  refine ⟨hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2, ?_⟩
  rw [card_edgeFinset_seqGraph, seqF_kappaExtremalSeq hκ hdn]
  rcases hdn with ⟨rfl, hn3⟩ | ⟨hd5, _⟩
  · simp only [↓reduceIte]
    by_cases heven : Even n
    · simp only [heven, ↓reduceIte]
      obtain ⟨k, rfl⟩ := heven
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hsub1 : (k' + 1 + (k' + 1) - 2) / 2 = k' := by omega
      have hsub2 : (k' + 1 + (k' + 1) - 1) / 2 = k' := by omega
      have hsq : ((k' + 1 + (k' + 1)) ^ 2 - 4) / 4 = k' * (k' + 2) := by
        have : (k' + 1 + (k' + 1)) ^ 2 = 4 * (k' * (k' + 2)) + 4 := by ring
        omega
      have h11 : k' + 1 + (k' + 1) - 2 = 2 * k' := by omega
      rw [hsub1, hsub2, hsq, h11]
      ring
    · simp only [heven, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at heven
      obtain ⟨k, rfl⟩ := heven
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hsub1 : (2 * (k' + 1) + 1 - 2) / 2 = k' := by omega
      have hsub2 : (2 * (k' + 1) + 1 - 1) / 2 = k' + 1 := by omega
      have hsq : ((2 * (k' + 1) + 1) ^ 2 - 5) / 4 = k' * k' + 3 * k' + 1 := by
        have : (2 * (k' + 1) + 1) ^ 2 = 4 * (k' * k' + 3 * k' + 1) + 5 := by ring
        omega
      have h11 : 2 * (k' + 1) + 1 - 2 = 2 * k' + 1 := by omega
      rw [hsub1, hsub2, hsq, h11]
      ring
  · simp only [show d ≠ 3 by omega, ↓reduceIte]
    linarith

end Papers.arxiv_2509_01825
