module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2505_20652.PathTuranArith
public import Papers.arxiv_2505_20652.PathTuranBase
public import Papers.arxiv_2505_20652.PathTuranCycles
public import Papers.arxiv_2505_20652.PathTuranLongCycle

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Faudree–Schelp / Kopylov Extremal Number of Paths

This module completes under standard Lean axioms the proof of the Faudree–Schelp / Kopylov exact
formula for the Turán extremal number $\mathrm{ex}(n, P_k)$ cited in Section 2.1 of Mengya He and
Yaping Mao, *On the set-coloring Ramsey numbers of graphs* (`arXiv:2505.20652v1`), building on the
auxiliary graph lemmas in `Papers.arxiv_2505_20652.PathTuranBase`:

$$\mathrm{ex}(n, P_k) = \frac{1}{2}(k - 2)n - \frac{1}{2}p(k - 1 - p), \qquad
p = n \bmod (k - 1), \quad k \ge 2.$$

## Main declarations

- `Papers.arxiv_2505_20652.two_mul_extremalNumber_pathGraph`:
  $2\,\mathrm{ex}(n, P_k) = (k - 2)n - p(k - 1 - p)$ for all $k \ge 2$ and $n \ge 0$.
- `Papers.arxiv_2505_20652.extremalNumber_pathGraph_nat`: natural-number division form of
  $\mathrm{ex}(n, P_k)$.
- `Papers.arxiv_2505_20652.extremalNumber_pathGraph`: real-valued form of $\mathrm{ex}(n, P_k)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2505.20652v1`):

- Section 2.1, `\label{Kopylov 1977}` (lines 265–268): `two_mul_extremalNumber_pathGraph`,
  `extremalNumber_pathGraph_nat`, `extremalNumber_pathGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### 1. Base Cases (`n = k` and `k = 4`) and Pósa Low-Degree Vertex Lemma -/

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hc]; omega

private lemma two_mul_edgeFinset_le_of_eq_k {k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hfree : (SimpleGraph.pathGraph k).Free G) :
    2 * G.edgeFinset.card ≤ (k - 1) * (k - 2) := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self (k - 1)
  have hge : (k - 1) * (k - 2) + 2 ≤ 2 * G.edgeFinset.card := by
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at hc; omega
  have hore : ∀ u v : Fin k, u ≠ v → ¬ G.Adj u v → k - 1 ≤ G.degree u + G.degree v := by
    intro u v huv hnotadj
    by_contra hlt; push Not at hlt
    let R : Finset (Fin k) := (Finset.univ.erase u).erase v
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hsum : ∑ w : Fin k, G.degree w =
        G.degree u + G.degree v + ∑ w ∈ R, G.degree w := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _ hv_mem]
      dsimp [R]; ring
    have hR_card : R.card = k - 2 := by
      dsimp [R]; rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]; omega
    have hR_sum : ∑ w ∈ R, G.degree w ≤ (k - 2) * (k - 3) + (G.degree u + G.degree v) := by
      have hdeg_w : ∀ w ∈ R, G.degree w ≤ (k - 3) +
          (if G.Adj w u then 1 else 0) + (if G.Adj w v then 1 else 0) := by
        intro w hw
        have hsub_nb : G.neighborFinset w ⊆
            (R.erase w) ∪ (if G.Adj w u then {u} else ∅) ∪ (if G.Adj w v then {v} else ∅) := by
          intro z hz
          have hadj : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hz
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hzu : z = u
          · subst hzu; exact Or.inl (Or.inr (by simp [hadj]))
          · by_cases hzv : z = v
            · subst hzv; exact Or.inr (by simp [hadj])
            · exact Or.inl (Or.inl ⟨hadj.ne.symm, Finset.mem_erase.mpr
                ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩⟩)
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have herase : (R.erase w).card = k - 3 := by
          rw [Finset.card_erase_of_mem hw, hR_card]; omega
        calc (G.neighborFinset w).card
            ≤ ((R.erase w) ∪ (if G.Adj w u then {u} else ∅) ∪
                (if G.Adj w v then {v} else ∅)).card := Finset.card_le_card hsub_nb
          _ ≤ ((R.erase w) ∪ (if G.Adj w u then {u} else ∅)).card +
                (if G.Adj w v then {v} else (∅ : Finset (Fin k))).card := Finset.card_union_le _ _
          _ ≤ (R.erase w).card + (if G.Adj w u then {u} else (∅ : Finset (Fin k))).card +
                (if G.Adj w v then {v} else (∅ : Finset (Fin k))).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (k - 3) + (if G.Adj w u then 1 else 0) + (if G.Adj w v then 1 else 0) := by
              split_ifs <;> simp [herase]
      have hsum_u : ∑ w ∈ R, (if G.Adj w u then 1 else 0) = G.degree u := by
        rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, R, Finset.mem_erase,
          Finset.mem_univ, and_true]
        refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨⟨?_, ?_⟩, h.symm⟩⟩
        · rintro rfl; exact hnotadj h
        · rintro rfl; exact G.loopless.irrefl _ h
      have hsum_v : ∑ w ∈ R, (if G.Adj w v then 1 else 0) = G.degree v := by
        rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, R, Finset.mem_erase,
          Finset.mem_univ, and_true]
        refine ⟨fun h ↦ h.2.symm, fun h ↦ ⟨⟨?_, ?_⟩, h.symm⟩⟩
        · rintro rfl; exact G.loopless.irrefl _ h
        · rintro rfl; exact hnotadj h.symm
      calc ∑ w ∈ R, G.degree w
          ≤ ∑ w ∈ R, ((k - 3) + (if G.Adj w u then 1 else 0) + (if G.Adj w v then 1 else 0)) :=
            Finset.sum_le_sum hdeg_w
        _ = (∑ _w ∈ R, (k - 3)) + (∑ w ∈ R, (if G.Adj w u then 1 else 0)) +
              (∑ w ∈ R, (if G.Adj w v then 1 else 0)) := by simp only [Finset.sum_add_distrib]
        _ = (k - 2) * (k - 3) + (G.degree u + G.degree v) := by
            rw [Finset.sum_const, hR_card, smul_eq_mul, hsum_u, hsum_v]; ring
    have hquad_id : (k - 2) * (k - 3) + 2 * (k - 2) = (k - 1) * (k - 2) := by
      rw [show k - 1 = k - 3 + 2 by omega]; ring
    have htot := G.sum_degrees_eq_twice_card_edges; rw [hsum] at htot; omega
  obtain ⟨u, v, p, hp⟩ := SimpleGraph.exists_isHamiltonian_walk_of_ore (G := G)
    (by rw [Fintype.card_fin]; omega)
    (fun u v huv hnotadj ↦ by rw [Fintype.card_fin]; exact hore u v huv hnotadj)
  have hlen : p.length + 1 = k := by have := hp.length_eq; rw [Fintype.card_fin] at this; omega
  exact hfree (isPath_pathGraph_isContained_eq hp.isPath hlen)

private lemma exists_degree_le_half_sub_one_of_connected {k n : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G) :
    ∃ v : Fin n, G.degree v ≤ k / 2 - 1 := by
  by_contra hall; push Not at hall
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ := exists_longest_isPath G
  have hlen_le : p.length ≤ k - 2 := by
    by_contra hgt; push Not at hgt
    have hq_len : (p.take (k - 1)).length + 1 = k := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]; omega
    exact hfree (isPath_pathGraph_isContained_eq (hp.take (k - 1)) hq_len)
  have hposa := posa_crossover_degree_sum_le G hconn hp hmax (by rw [Fintype.card_fin]; omega)
  have := hall u; have := hall v; omega

private lemma two_mul_edgeFinset_le_of_connected_four {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph 4).Free G) :
    2 * G.edgeFinset.card ≤ pathTuranTwice 4 n := by
  classical
  have hmod_le : n % 3 * (3 - n % 3) ≤ 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3); interval_cases n % 3 <;> decide
  have hpt_ge : 2 * n - 2 ≤ pathTuranTwice 4 n := by
    rw [pathTuranTwice_def]; simp only [show 4 - 2 = 2 by decide, show 4 - 1 = 3 by decide]; omega
  by_cases hdeg1 : ∀ u : Fin n, G.degree u ≤ 1
  · have hsum : 2 * G.edgeFinset.card ≤ n := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact (Finset.sum_le_sum fun u _ ↦ hdeg1 u).trans (by simp)
    omega
  push Not at hdeg1
  obtain ⟨u, hu2⟩ := hdeg1
  have hno_tri : ∀ a b c : Fin n, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) := by
    rintro a b c ⟨hab, hbc, hca⟩
    let T : Finset (Fin n) := {a, b, c}
    have hT_le : T.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_pair hbc.ne).le)
    obtain ⟨w, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show T.card < (Finset.univ : Finset (Fin n)).card by
        rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨W, _⟩ := (hconn.preconnected w a).exists_isPath
    have hex_edge : ∀ {z₁ z₂ : Fin n} (_ : G.Walk z₁ z₂), z₁ ∉ T → z₂ ∈ T →
        ∃ (w' y : Fin n), w' ∉ T ∧ y ∈ T ∧ G.Adj w' y := by
      intro z₁ z₂ P
      induction P with
      | nil => intro hz₁ hz₂; exact (hz₁ hz₂).elim
      | @cons u₁ u₂ u₃ hadj P' ihP =>
        intro hu₁ hu₃
        by_cases hu₂ : u₂ ∈ T
        · exact ⟨u₁, u₂, hu₁, hu₂, hadj⟩
        · exact ihP hu₂ hu₃
    obtain ⟨w', y, hw'_not_T, hyT, hadj_w'y⟩ :=
      hex_edge W hwT.2 (Finset.mem_insert_self a _)
    have hpath4 : ∀ p₁ p₂ p₃ : Fin n, p₁ ∈ T → p₂ ∈ T → p₃ ∈ T →
        G.Adj w' p₁ → G.Adj p₁ p₂ → G.Adj p₂ p₃ →
        p₁ ≠ p₂ → p₂ ≠ p₃ → p₁ ≠ p₃ → False := by
      intro p₁ p₂ p₃ hp₁ hp₂ hp₃ hwp₁ hp₁₂ hp₂₃ h12 h23 h13
      have hw1 : w' ≠ p₁ := fun h ↦ hw'_not_T (h ▸ hp₁)
      have hw2 : w' ≠ p₂ := fun h ↦ hw'_not_T (h ▸ hp₂)
      have hw3 : w' ≠ p₃ := fun h ↦ hw'_not_T (h ▸ hp₃)
      let f : Fin 4 → Fin n := ![w', p₁, p₂, p₃]
      have hfinj : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
      exact hfree (pathGraph_isContained_of_fin_adj f hfinj fun k hk ↦ by
        have : k < 3 := by omega
        interval_cases k <;> simp [f, hwp₁, hp₁₂, hp₂₃])
    have hy_cases : y = a ∨ y = b ∨ y = c := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hyT
    rcases hy_cases with hya | hyb | hyc
    · exact hpath4 a b c (by simp [T]) (by simp [T]) (by simp [T])
        (by rw [← hya]; exact hadj_w'y) hab hbc hab.ne hbc.ne hca.ne.symm
    · exact hpath4 b c a (by simp [T]) (by simp [T]) (by simp [T])
        (by rw [← hyb]; exact hadj_w'y) hbc hca hbc.ne hca.ne hab.ne.symm
    · exact hpath4 c a b (by simp [T]) (by simp [T]) (by simp [T])
        (by rw [← hyc]; exact hadj_w'y) hca hab hca.ne hab.ne hbc.ne.symm
  have hindep : ∀ x ∈ G.neighborFinset u, ∀ y ∈ G.neighborFinset u, ¬ G.Adj x y := by
    intro x hx y hy hadj_xy
    exact hno_tri u x y ⟨(SimpleGraph.mem_neighborFinset G u x).mp hx, hadj_xy,
      ((SimpleGraph.mem_neighborFinset G u y).mp hy).symm⟩
  let S : Finset (Fin n) := insert u (G.neighborFinset u)
  have hS_univ : S = Finset.univ := by
    by_contra hneS
    obtain ⟨w, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hneS⟩))
    obtain ⟨W, hW⟩ := (hconn.preconnected w u).exists_isPath
    obtain ⟨y, W₁, _, hW₁_eq, hyS, hW₁_notMem, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support S W
        ⟨u, W.end_mem_support, Finset.mem_insert_self u _⟩
    have hW₁ : W₁.IsPath := (hW₁_eq ▸ hW).of_append_left
    match W₁, hW₁, hW₁_notMem with
    | .nil, _, _ => exact hwS.2 hyS
    | .cons (v := x) hadj_wx W_rest, hW₁, hW₁_notMem =>
      match W_rest, hW₁, hW₁_notMem with
      | .nil, _, _ =>
        have hxS : x ∈ S := hyS
        have hwx : G.Adj w x := hadj_wx
        have hxu : x ≠ u := fun h ↦ hwS.2 (Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset G u w).mpr (h ▸ hwx.symm)))
        have hx_nb : x ∈ G.neighborFinset u := (Finset.mem_insert.mp hxS).resolve_left hxu
        obtain ⟨z, hz_nb, hzx⟩ := Finset.exists_mem_ne
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
            1 < (G.neighborFinset u).card) x
        have hadj_ux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx_nb
        have hadj_uz : G.Adj u z := (SimpleGraph.mem_neighborFinset G u z).mp hz_nb
        have hwu : w ≠ u := fun h ↦ hwS.2 (h ▸ Finset.mem_insert_self u _)
        have hwz : w ≠ z := fun h ↦ hwS.2 (Finset.mem_insert_of_mem (h ▸ hz_nb))
        have hzu : z ≠ u := hadj_uz.ne.symm
        let f : Fin 4 → Fin n := ![w, x, u, z]
        have hfinj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [f]
        exact hfree (pathGraph_isContained_of_fin_adj f hfinj fun k hk ↦ by
          have : k < 3 := by omega
          interval_cases k <;> simp [f, hwx, hadj_ux.symm, hadj_uz])
      | .cons (v := z') hadj_xz' W'', hW₁, hW₁_notMem =>
        let P₁ : G.Walk w y := .cons hadj_wx (.cons hadj_xz' W'')
        have hP₁ : P₁.IsPath := hW₁
        have hP₁_len : 2 ≤ P₁.length := by simp [P₁]
        by_cases hyu : y = u
        · obtain ⟨z, hz_nb⟩ := Finset.card_pos.mp
            (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
              0 < (G.neighborFinset u).card)
          have hadj_yz : G.Adj y z := hyu ▸ (SimpleGraph.mem_neighborFinset G u z).mp hz_nb
          have hz_not : z ∉ P₁.support := fun hzP ↦
            hW₁_notMem z hzP hadj_yz.ne.symm (Finset.mem_insert_of_mem hz_nb)
          let P₂ : G.Walk w z := (P₁.reverse.cons hadj_yz.symm).reverse
          have hP₂ : P₂.IsPath := (hP₁.reverse.cons (by simpa using hz_not)).reverse
          have hP₂_len : 3 ≤ P₂.length := by simp [P₂]; omega
          let q₃ := P₂.take 3
          have hq₃_len : q₃.length + 1 = 4 := by
            rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hP₂_len]
          exact hfree (isPath_pathGraph_isContained_eq (hP₂.take 3) hq₃_len)
        · have hy_nb : y ∈ G.neighborFinset u := (Finset.mem_insert.mp hyS).resolve_left hyu
          have hadj_yu : G.Adj y u := ((SimpleGraph.mem_neighborFinset G u y).mp hy_nb).symm
          have hu_not : u ∉ P₁.support := fun huP ↦
            hW₁_notMem u huP (Ne.symm hyu) (Finset.mem_insert_self u _)
          let P₂ : G.Walk w u := (P₁.reverse.cons hadj_yu.symm).reverse
          have hP₂ : P₂.IsPath := (hP₁.reverse.cons (by simpa using hu_not)).reverse
          have hP₂_len : 3 ≤ P₂.length := by simp [P₂]; omega
          let q₃ := P₂.take 3
          have hq₃_len : q₃.length + 1 = 4 := by
            rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hP₂_len]
          exact hfree (isPath_pathGraph_isContained_eq (hP₂.take 3) hq₃_len)
  have hdeg_u : G.degree u = n - 1 := by
    have hcard := congrArg Finset.card hS_univ
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hdeg_other : ∀ v ∈ Finset.univ.erase u, G.degree v ≤ 1 := fun v hv ↦ by
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hv_nb : v ∈ G.neighborFinset u :=
      (Finset.mem_insert.mp (show v ∈ S from hS_univ ▸ Finset.mem_univ v)).resolve_left hvu
    have hsub : G.neighborFinset v ⊆ {u} := fun w hw ↦ by
      rw [Finset.mem_singleton]; by_contra hwu
      have hw_nb : w ∈ G.neighborFinset u :=
        (Finset.mem_insert.mp (show w ∈ S from hS_univ ▸ Finset.mem_univ w)).resolve_left hwu
      exact hindep v hv_nb w hw_nb ((SimpleGraph.mem_neighborFinset G v w).mp hw)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsum : 2 * G.edgeFinset.card ≤ 2 * (n - 1) := by
    calc 2 * G.edgeFinset.card = ∑ v : Fin n, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ = G.degree u + ∑ v ∈ Finset.univ.erase u, G.degree v :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)).symm
      _ ≤ (n - 1) + ∑ _v ∈ Finset.univ.erase u, 1 :=
          Nat.add_le_add (by omega) (Finset.sum_le_sum hdeg_other)
      _ = 2 * (n - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; ring
  omega

/-! ### 2. Connected Step for `k ≥ 5` and Exact Formula for `ex(n, P_k)` -/

private lemma pathTuranTwice_step_of_mod_zero {k n : ℕ} (hk : 5 ≤ k) (hn : k + 1 ≤ n)
    (hp : n % (k - 1) = 0) :
    pathTuranTwice k (n - 1) + (k - 2) ≤ pathTuranTwice k n := by
  rw [pathTuranTwice_eq_div_mod (by omega) (n - 1), pathTuranTwice_eq_div_mod (by omega) n]
  set q := n / (k - 1); set r := n % (k - 1)
  have hn_eq : (k - 1) * q + r = n := Nat.div_add_mod n (k - 1)
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hn1_eq : (n - 1) = (k - 1) * (q - 1) + (k - 2) := by
    have : (k - 1) * q = (k - 1) * (q - 1) + (k - 1) := by
      calc (k - 1) * q = (k - 1) * (q - 1 + 1) := by congr 1; omega
        _ = (k - 1) * (q - 1) + (k - 1) := by ring
    omega
  have hdiv1 : (n - 1) / (k - 1) = q - 1 := by
    rw [hn1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod1 : (n - 1) % (k - 1) = k - 2 := by
    rw [hn1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv1, hmod1, hp]; simp only [zero_mul, add_zero]
  have hlin : (k - 1) * q * (k - 2) = (k - 1) * (q - 1) * (k - 2) + (k - 1) * (k - 2) := by
    calc (k - 1) * q * (k - 2) = (k - 1) * (q - 1 + 1) * (k - 2) := by congr 2; omega
      _ = (k - 1) * (q - 1) * (k - 2) + (k - 1) * (k - 2) := by ring
  have hquad : (k - 2) * (k - 2 - 1) + (k - 2) ≤ (k - 1) * (k - 2) := by
    calc (k - 2) * (k - 2 - 1) + (k - 2) = (k - 2) * (k - 2 - 1 + 1) := by ring
      _ = (k - 2) * (k - 2) := by rw [show k - 2 - 1 + 1 = k - 2 by omega]
      _ ≤ (k - 1) * (k - 2) := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma pathTuranTwice_step_of_two_le_mod {k n : ℕ} (hk : 5 ≤ k) (_hn : k + 1 ≤ n)
    (hp : 2 ≤ n % (k - 1)) :
    pathTuranTwice k (n - 1) + 2 * (n % (k - 1) - 1) = pathTuranTwice k n := by
  rw [pathTuranTwice_eq_div_mod (by omega) (n - 1), pathTuranTwice_eq_div_mod (by omega) n]
  set q := n / (k - 1); set r := n % (k - 1)
  have hn_eq : (k - 1) * q + r = n := Nat.div_add_mod n (k - 1)
  have hr_lt : r < k - 1 := Nat.mod_lt n (by omega)
  have hn1_eq : (n - 1) = (k - 1) * q + (r - 1) := by omega
  have hdiv1 : (n - 1) / (k - 1) = q := by
    rw [hn1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod1 : (n - 1) % (k - 1) = r - 1 := by
    rw [hn1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv1, hmod1]; zify [hp, (show 1 ≤ r by omega), (show 1 ≤ r - 1 by omega)]; ring

private lemma two_mul_edgeFinset_le_of_erase_degree {k n : ℕ} (_hk : 2 ≤ k) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : (SimpleGraph.pathGraph k).Free G)
    (ih : ∀ m < n, ∀ H : SimpleGraph (Fin m), ∀ [DecidableRel H.Adj],
      (SimpleGraph.pathGraph k).Free H → 2 * H.edgeFinset.card ≤ pathTuranTwice k m)
    (v : Fin n) :
    2 * G.edgeFinset.card ≤ pathTuranTwice k (n - 1) + 2 * G.degree v := by
  classical
  have hedge := card_edgeFinset_induce_erase G Finset.univ v (Finset.mem_univ v)
  have hdeg_eq : (Finset.univ.filter (G.Adj v)).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have herase_card : (Finset.univ.erase v).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  let e : Fin (n - 1) ≃ (Finset.univ.erase v : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let G' : SimpleGraph (Fin (n - 1)) :=
    (G.induce ((Finset.univ.erase v : Finset (Fin n)) : Set (Fin n))).comap e
  have hfree' : (SimpleGraph.pathGraph k).Free G' := fun ⟨g⟩ ↦
    hfree ⟨⟨⟨fun a ↦ (e (g a)).1, fun h ↦ g.toHom.map_rel h⟩,
      Subtype.val_injective.comp (e.injective.comp g.injective)⟩⟩
  have hiso : G' ≃g G.induce ((Finset.univ.erase v : Finset (Fin n)) : Set (Fin n)) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have h1 := ih (n - 1) (by omega) G' hfree'
  rw [hiso.card_edgeFinset_eq] at h1
  have h2 : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card := by
    let iso0 : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g G :=
      { toEquiv :=
          { toFun := fun x ↦ x.1
            invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact iso0.card_edgeFinset_eq
  omega

private lemma not_exists_high_min_degree_core {k n : ℕ} (hk : 5 ≤ k) (_hn : k < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G)
    {S'' : Finset (Fin n)} (hS''_ge : k ≤ S''.card)
    (hmin : ∀ v ∈ S'', k / 2 ≤ (S''.filter (G.Adj v)).card) :
    False := by
  classical
  let H'' := G.induce (S'' : Set (Fin n))
  have hdegH'' : ∀ v : (S'' : Set (Fin n)), k / 2 ≤ H''.degree v := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H''.neighborFinset v).card = (S''.filter (G.Adj v.1)).card := by
      refine Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset H'' v w).mp hw⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset H'' v _).mpr hy.2, rfl⟩
    rw [hbij]; exact hmin v.1 v.2
  have hsubsing : Subsingleton H''.ConnectedComponent := by
    refine ⟨fun C₁ C₂ ↦ by_contra fun hneC ↦ ?_⟩
    obtain ⟨v₁⟩ := C₁.connected_toSimpleGraph.nonempty
    obtain ⟨v₂⟩ := C₂.connected_toSimpleGraph.nonempty
    let A : Finset (Fin n) := S''.filter fun z ↦
      ∃ hz : z ∈ S'', (⟨z, hz⟩ : (S'' : Set (Fin n))) ∈ C₁.supp
    let B : Finset (Fin n) := S''.filter fun z ↦
      ∃ hz : z ∈ S'', (⟨z, hz⟩ : (S'' : Set (Fin n))) ∈ C₂.supp
    have hv₁A : v₁.1.1 ∈ A := Finset.mem_filter.mpr ⟨v₁.1.2, v₁.1.2, v₁.2⟩
    have hv₂B : v₂.1.1 ∈ B := Finset.mem_filter.mpr ⟨v₂.1.2, v₂.1.2, v₂.2⟩
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      obtain ⟨_, _, hz₁⟩ := Finset.mem_filter.mp hzA
      obtain ⟨_, _, hz₂⟩ := Finset.mem_filter.mp hzB
      exact hneC (SimpleGraph.ConnectedComponent.eq_of_common_vertex hz₁ hz₂)
    obtain ⟨W, hW⟩ := (hconn.preconnected v₁.1.1 v₂.1.1).exists_isPath
    obtain ⟨y, W₁, _, hW₁_eq, hyB, hW₁B, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support B W
        ⟨v₂.1.1, W.end_mem_support, hv₂B⟩
    have hW₁ : W₁.IsPath := (hW₁_eq ▸ hW).of_append_left
    obtain ⟨x, R, _, hR_eq, hxA, hRA, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support A W₁.reverse
        ⟨v₁.1.1, by simp [W₁.start_mem_support], hv₁A⟩
    let Q : G.Walk x y := R.reverse
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
    have hQlen : 1 ≤ Q.length := by
      cases Q with
      | nil => exact (hxy rfl).elim
      | cons _ _ => simp
    have hQR_sub : ∀ z ∈ Q.support, z ∈ W₁.support := fun z hz ↦ by
      have hzrev : z ∈ W₁.reverse.support :=
        hR_eq ▸ SimpleGraph.Walk.support_subset_support_append_left _ _ (by simpa [Q] using hz)
      simpa using hzrev
    obtain ⟨hxS, _, hxC₁⟩ := Finset.mem_filter.mp hxA
    obtain ⟨hyS, _, hyC₂⟩ := Finset.mem_filter.mp hyB
    have hdegC : ∀ (C : H''.ConnectedComponent) (v : C.supp),
        k / 2 ≤ (H''.induce C.supp).degree v := fun C v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hbij : ((H''.induce C.supp).neighborFinset v).card = (H''.neighborFinset v.1).card := by
        refine Finset.card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ (SimpleGraph.mem_neighborFinset H'' v.1 w.1).mpr
            ((SimpleGraph.mem_neighborFinset (H''.induce C.supp) v w).mp hw))
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        intro z hz
        have hadj : H''.Adj v.1 z := (SimpleGraph.mem_neighborFinset H'' v.1 z).mp hz
        exact ⟨⟨z, C.mem_supp_of_adj_mem_supp v.2 hadj⟩,
          (SimpleGraph.mem_neighborFinset (H''.induce C.supp) v _).mpr hadj, rfl⟩
      rw [hbij]; exact hdegH'' v.1
    obtain ⟨z₁, q₁, hq₁, hq₁_len⟩ :=
      exists_isPath_of_min_degree (H''.induce C₁.supp) (hdegC C₁) ⟨⟨x, hxS⟩, hxC₁⟩
    obtain ⟨z₂, q₂, hq₂, hq₂_len⟩ :=
      exists_isPath_of_min_degree (H''.induce C₂.supp) (hdegC C₂) ⟨⟨y, hyS⟩, hyC₂⟩
    let emb₁ : (H''.induce C₁.supp) ↪g G :=
      (SimpleGraph.Embedding.induce C₁.supp).trans
        (SimpleGraph.Embedding.induce (S'' : Set (Fin n)))
    let emb₂ : (H''.induce C₂.supp) ↪g G :=
      (SimpleGraph.Embedding.induce C₂.supp).trans
        (SimpleGraph.Embedding.induce (S'' : Set (Fin n)))
    let Q₁ : G.Walk (emb₁ z₁) (emb₁ ⟨⟨x, hxS⟩, hxC₁⟩) := (q₁.map emb₁.toHom).reverse
    let Q₂ : G.Walk (emb₂ ⟨⟨y, hyS⟩, hyC₂⟩) (emb₂ z₂) := q₂.map emb₂.toHom
    have hQ₁ : Q₁.IsPath := (hq₁.map emb₁.injective).reverse
    have hQ₂ : Q₂.IsPath := hq₂.map emb₂.injective
    have hQ₁_supp : ∀ w ∈ Q₁.support, w ∈ A := fun w hw ↦ by
      dsimp [Q₁] at hw
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩
    have hQ₂_supp : ∀ w ∈ Q₂.support, w ∈ B := fun w hw ↦ by
      dsimp [Q₂] at hw
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩
    have hQ_isPath : Q.IsPath := (hR_eq ▸ hW₁.reverse).of_append_left.reverse
    have hPQ : (Q₁.append Q).IsPath := SimpleGraph.Walk.isPath_append .. |>.mpr
      ⟨hQ₁, hQ_isPath.tail, fun w hw₁ hwQ ↦ by
        have hwA : w ∈ A := hQ₁_supp w hw₁
        have hwR : w ∈ R.support := by
          have h1 : w ∈ Q.support := List.mem_of_mem_tail hwQ
          dsimp [Q] at h1
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact h1
        exact hQ_isPath.start_notMem_tail_support
          ((by_contra fun hwx ↦ hRA w hwR hwx hwA) ▸ hwQ)⟩
    have hfull : ((Q₁.append Q).append Q₂).IsPath :=
      SimpleGraph.Walk.isPath_append .. |>.mpr
        ⟨hPQ, hQ₂.tail, fun w hw₁ hw₂ ↦ by
          have hwB : w ∈ B := hQ₂_supp w (List.mem_of_mem_tail hw₂)
          rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hw₁ with hwQ₁ | hwQ
          · exact Finset.disjoint_left.mp hAB (hQ₁_supp w hwQ₁) hwB
          · exact hQ₂.start_notMem_tail_support
              ((by_contra fun hwy ↦ hW₁B w (hQR_sub w hwQ) hwy hwB) ▸ hw₂)⟩
    have hlen12 : ((Q₁.append Q).append Q₂).length = Q₁.length + Q.length + Q₂.length :=
      (SimpleGraph.Walk.length_append (Q₁.append Q) Q₂).trans
        (by rw [SimpleGraph.Walk.length_append Q₁ Q]; rfl)
    have hQ₁_len : Q₁.length = q₁.length := by simp [Q₁]
    have hQ₂_len : Q₂.length = q₂.length := by simp [Q₂]
    have hge_k : k - 1 ≤ ((Q₁.append Q).append Q₂).length := by omega
    let q_k := ((Q₁.append Q).append Q₂).take (k - 1)
    have hq_k_len : q_k.length + 1 = k := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge_k]; omega
    exact hfree (isPath_pathGraph_isContained_eq (hfull.take (k - 1)) hq_k_len)
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S''.card)
  let v₀' : (S'' : Set (Fin n)) := ⟨v₀, hv₀⟩
  have hneS'' : Nonempty (S'' : Set (Fin n)) := ⟨v₀'⟩
  have hH''conn : H''.Connected :=
    { preconnected := fun a b ↦ by
        have : H''.connectedComponentMk a = H''.connectedComponentMk b := Subsingleton.elim _ _
        exact SimpleGraph.ConnectedComponent.exact this
      nonempty := hneS'' }
  obtain ⟨u₀, w₀, p₀, hp₀, hmax₀⟩ := exists_longest_isPath H''
  let emb : H'' ↪g G := SimpleGraph.Embedding.induce (S'' : Set (Fin n))
  have hp₀_len : p₀.length ≤ k - 2 := by
    by_contra hgt; push Not at hgt
    let q_k := p₀.take (k - 1)
    have hq_k_len : q_k.length + 1 = k := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)]; omega
    have hq_k_map_len : ((p₀.take (k - 1)).map emb.toHom).length + 1 = k := by
      simpa [q_k] using hq_k_len
    exact hfree (isPath_pathGraph_isContained_eq
      ((hp₀.take (k - 1)).map (f := emb.toHom) emb.injective) hq_k_map_len)
  have hlt_card : p₀.length + 1 < Fintype.card (S'' : Set (Fin n)) := by
    simp; omega
  have hposa := posa_crossover_degree_sum_le H'' hH''conn hp₀ hmax₀ hlt_card
  have hu₀ := hdegH'' u₀
  have hw₀ := hdegH'' w₀
  omega

private lemma miss_sum_bound_of_filter {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {m d : ℕ}
    (hcard : Fintype.card V = m) (hm : 1 ≤ m) (_hd : d ≤ m - 1) :
    let T := Finset.univ.filter fun u : V ↦ H.degree u ≤ d
    T.card * (m - 1 - d) + ((m - T.card) * T.card - T.card * d) ≤
      m * (m - 1) - 2 * H.edgeFinset.card := by
  classical
  intro T
  have hdeg_le : ∀ u : V, H.degree u ≤ m - 1 := fun u ↦ by
    have := H.degree_lt_card_verts u; omega
  have hmiss_sum : ∑ u : V, (m - 1 - H.degree u) = m * (m - 1) - 2 * H.edgeFinset.card := by
    have h1 : ∑ u : V, ((m - 1 - H.degree u) + H.degree u) = ∑ _u : V, (m - 1) :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_le u)
    rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, hcard, smul_eq_mul] at h1
    omega
  have hcross_le : ∑ u ∈ Finset.univ \ T, ((Finset.univ.filter (H.Adj u)).filter (· ∈ T)).card ≤
      ∑ u ∈ T, H.degree u := by
    have hbij : (∑ u ∈ Finset.univ \ T, ((Finset.univ.filter (H.Adj u)).filter (· ∈ T)).card) =
        ∑ u ∈ T, ((Finset.univ.filter (H.Adj u)).filter (· ∈ Finset.univ \ T)).card := by
      have hcomm : ∀ (A : Finset V) (u : V),
          ((Finset.univ.filter (H.Adj u)).filter (· ∈ A)).card = (A.filter (H.Adj u)).card := by
        intro A u; congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hlhs : (∑ u ∈ Finset.univ \ T, ((Finset.univ.filter (H.Adj u)).filter (· ∈ T)).card) =
          ∑ u ∈ Finset.univ \ T, ∑ w ∈ T, if H.Adj u w then 1 else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hcomm, Finset.card_filter]
      have hrhs : (∑ u ∈ T, ((Finset.univ.filter (H.Adj u)).filter (· ∈ Finset.univ \ T)).card) =
          ∑ u ∈ T, ∑ w ∈ Finset.univ \ T, if H.Adj u w then 1 else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hcomm, Finset.card_filter]
      rw [hlhs, hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hadj : H.Adj u w
      · simp [hadj, hadj.symm]
      · have hadj' : ¬ H.Adj w u := fun h ↦ hadj h.symm
        simp [hadj, hadj']
    rw [hbij]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun w hw ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hw
    exact (SimpleGraph.mem_neighborFinset H u w).mpr hw.1.2
  have hcard_sdiff : (Finset.univ \ T).card = m - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hcard]
  have hTc_deg : ∀ w ∈ Finset.univ \ T,
      H.degree w ≤ (m - T.card - 1) + ((Finset.univ.filter (H.Adj w)).filter (· ∈ T)).card := by
    intro w hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsplit := Finset.card_filter_add_card_filter_not (s := H.neighborFinset w) (p := (· ∈ T))
    have hsub1 : (H.neighborFinset w).filter (· ∈ T) =
        (Finset.univ.filter (H.Adj w)).filter (· ∈ T) := by
      ext z; simp [SimpleGraph.mem_neighborFinset]
    rw [hsub1] at hsplit
    have hsub2 : (H.neighborFinset w).filter (fun z ↦ z ∉ T) ⊆ (Finset.univ \ T).erase w := by
      intro z hz
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨hz.1.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz.2⟩⟩
    have herase_le : ((Finset.univ \ T).erase w).card ≤ m - T.card - 1 := by
      rw [Finset.card_erase_of_mem hw, hcard_sdiff]
    have h2le := (Finset.card_le_card hsub2).trans herase_le
    omega
  have hTc_miss : ∑ w ∈ Finset.univ \ T, (m - 1 - H.degree w) ≥
      (m - T.card) * T.card - ∑ u ∈ T, H.degree u := by
    have h1 : ∑ w ∈ Finset.univ \ T, ((m - 1 - H.degree w) + H.degree w) =
        (m - T.card) * (m - 1) := by
      rw [Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (hdeg_le w),
        Finset.sum_const, hcard_sdiff, smul_eq_mul]
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ w ∈ Finset.univ \ T, H.degree w ≤
        (m - T.card) * (m - T.card - 1) + ∑ u ∈ T, H.degree u := by
      calc ∑ w ∈ Finset.univ \ T, H.degree w
          ≤ ∑ w ∈ Finset.univ \ T, ((m - T.card - 1) +
              ((Finset.univ.filter (H.Adj w)).filter (· ∈ T)).card) :=
            Finset.sum_le_sum hTc_deg
        _ = (m - T.card) * (m - T.card - 1) +
              ∑ w ∈ Finset.univ \ T, ((Finset.univ.filter (H.Adj w)).filter (· ∈ T)).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_sdiff, smul_eq_mul]
        _ ≤ (m - T.card) * (m - T.card - 1) + ∑ u ∈ T, H.degree u :=
            Nat.add_le_add_left hcross_le _
    by_cases hTc0 : m - T.card = 0
    · simp [hTc0]
    · have hsub_eq : (m - T.card) * (m - 1) =
          (m - T.card) * (m - T.card - 1) + (m - T.card) * T.card := by
        have : m - T.card - 1 + T.card = m - 1 := by omega
        calc (m - T.card) * (m - 1)
            = (m - T.card) * (m - T.card - 1 + T.card) := by rw [this]
          _ = (m - T.card) * (m - T.card - 1) + (m - T.card) * T.card := by ring
      omega
  have hT_miss : T.card * (m - 1 - d) ≤ ∑ u ∈ T, (m - 1 - H.degree u) := by
    calc T.card * (m - 1 - d) = ∑ _u ∈ T, (m - 1 - d) := by simp
      _ ≤ ∑ u ∈ T, (m - 1 - H.degree u) := Finset.sum_le_sum fun u hu ↦ by
            have := (Finset.mem_filter.mp hu).2; omega
  have hT_deg_sum : ∑ u ∈ T, H.degree u ≤ T.card * d := by
    calc ∑ u ∈ T, H.degree u ≤ ∑ _u ∈ T, d := Finset.sum_le_sum fun u hu ↦
          (Finset.mem_filter.mp hu).2
      _ = T.card * d := by simp
  have htotal_split : ∑ u : V, (m - 1 - H.degree u) =
      (∑ u ∈ T, (m - 1 - H.degree u)) + (∑ w ∈ Finset.univ \ T, (m - 1 - H.degree w)) :=
    (Finset.sum_sdiff (Finset.subset_univ T)).symm.trans (add_comm _ _)
  omega

private lemma quad_pos_of_b_le {k p b : ℕ} (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hb_le : b ≤ p - 1) :
    p * (k - 1 - p) + 2 * (b * (p - 1)) < (k - 1) * (k - 2) := by
  have hp_ub : 2 * p ≤ k - 2 := by omega
  zify [(show 1 ≤ p by omega), (show p ≤ k - 1 by omega),
    (show 1 ≤ k by omega), (show 2 ≤ k by omega)] at hp_ub hb_le hp2 ⊢
  nlinarith [sq_nonneg ((k : ℤ) - 2 - 2 * (p : ℤ)),
    mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (p : ℤ) by linarith)
      (show (0 : ℤ) ≤ 3 * (p : ℤ) + 1 by linarith),
    mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 1 - (b : ℤ) by linarith)
      (show (0 : ℤ) ≤ (p : ℤ) - 1 by linarith),
    sq_nonneg ((p : ℤ) - 2)]

private lemma isHamiltonian_of_Wrem_chvatal {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {k p b : ℕ} (hk : 5 ≤ k) (hp2 : 2 ≤ p) (hp_lt : p < k / 2)
    (hb1 : 1 ≤ b) (hb_le : b ≤ p - 1) (hcard : Fintype.card V = k - 1 - b)
    (hdeg_min : ∀ v : V, p - b ≤ H.degree v)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (b * (p - 1)) < 2 * H.edgeFinset.card) :
    H.IsHamiltonian := by
  rcases eq_or_ne b 1 with rfl | hb_ne1
  · exact isHamiltonian_of_WB_one H hk hp2 hp_lt (by omega) hdeg_min (by simpa using hgt)
  rcases eq_or_ne b 2 with rfl | hb_ne2
  · refine isHamiltonian_of_card_degree_le_lt H (by omega) fun j hj1 hj2 ↦ ?_
    by_contra hUj; push Not at hUj
    let Vj := Finset.univ.filter fun u : V ↦ H.degree u ≤ j
    have hUj' : j ≤ Vj.card := hUj
    have hjpb : p - 2 ≤ j := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (hj1.trans hUj')
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 := hdeg_min u
      omega
    have hdeg_le_m : ∀ u : V, H.degree u ≤ k - 4 := fun u ↦ by
      have := H.degree_lt_card_verts u; omega
    have hmiss : ∑ u : V, (k - 4 - H.degree u) =
        (k - 3) * (k - 4) - 2 * H.edgeFinset.card := by
      have h1 : ∑ u : V, ((k - 4 - H.degree u) + H.degree u) = ∑ _u : V, (k - 4) :=
        Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_le_m u)
      rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
        Finset.card_univ, hcard, smul_eq_mul] at h1
      have hk12 : k - 1 - 2 = k - 3 := by omega
      rw [hk12] at h1
      exact Nat.eq_sub_of_add_eq h1
    have hVj_sum : (j - 1) * (k - 4 - j) ≤ ∑ u : V, (k - 4 - H.degree u) := by
      calc (j - 1) * (k - 4 - j) ≤ j * (k - 4 - j) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ Vj.card * (k - 4 - j) := Nat.mul_le_mul_right _ hUj'
        _ = ∑ _u ∈ Vj, (k - 4 - j) := by simp
        _ ≤ ∑ u ∈ Vj, (k - 4 - H.degree u) :=
            Finset.sum_le_sum fun u hu ↦ by have := (Finset.mem_filter.mp hu).2; omega
        _ ≤ ∑ u : V, (k - 4 - H.degree u) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hub2 : 2 * H.edgeFinset.card ≤ (k - 3) * (k - 4) := by
      have := Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two
      rw [hcard, two_mul_choose_two, show k - 1 - 2 = k - 3 by omega,
        show k - 3 - 1 = k - 4 by omega] at this
      exact this
    have hgt2 : (k - 1) * (k - 2) - p * (k - 1 - p) - 4 * (p - 1) < 2 * H.edgeFinset.card := by
      have : 2 * (2 * (p - 1)) = 4 * (p - 1) := by ring
      rwa [this] at hgt
    exact chvatal_HB_two_contradiction hk hp2 hp_lt hj1 (by omega) hjpb hgt2 hub2
      (hmiss ▸ hVj_sum)
  · exact isHamiltonian_of_WB_ge3 H hk hp2 hp_lt (by omega) hb_le hcard hdeg_min hgt

private lemma isHamiltonian_of_k_sub_two_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {k p : ℕ} (hk : 5 ≤ k) (hp3 : p = 3) (hp_lt : p < k / 2)
    (hcard : Fintype.card V = k - 2)
    (hgt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (p - 1) < 2 * H.edgeFinset.card) :
    H.IsHamiltonian := by
  have hp2 : 2 ≤ p := by omega
  refine isHamiltonian_of_card_degree_le_lt H (by omega) ?_
  intro j hj1 hj2
  by_contra hUj; push Not at hUj
  let Vj := Finset.univ.filter fun u : V ↦ H.degree u ≤ j
  have hdeg_le_m : ∀ u : V, H.degree u ≤ k - 3 := fun u ↦ by
    have := H.degree_lt_card_verts u; omega
  have hmiss : ∑ u : V, (k - 3 - H.degree u) =
      (k - 2) * (k - 3) - 2 * H.edgeFinset.card := by
    have h1 : ∑ u : V, ((k - 3 - H.degree u) + H.degree u) = ∑ _u : V, (k - 3) :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_le_m u)
    rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
      Finset.card_univ, hcard, smul_eq_mul] at h1
    exact Nat.eq_sub_of_add_eq h1
  have hVj_sum : j * (k - 3 - j) ≤ ∑ u : V, (k - 3 - H.degree u) := by
    calc j * (k - 3 - j) ≤ Vj.card * (k - 3 - j) := Nat.mul_le_mul_right _ hUj
      _ = ∑ _u ∈ Vj, (k - 3 - j) := by simp
      _ ≤ ∑ u ∈ Vj, (k - 3 - H.degree u) :=
          Finset.sum_le_sum fun u hu ↦ by have := (Finset.mem_filter.mp hu).2; omega
      _ ≤ ∑ u : V, (k - 3 - H.degree u) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hub : 2 * H.edgeFinset.card ≤ (k - 2) * (k - 3) := by
    have := Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two
    rw [hcard, two_mul_choose_two, show k - 2 - 1 = k - 3 by omega] at this
    exact this
  by_cases hjp : p - 1 ≤ j
  · exact chvatal_HB_one_contradiction hk hp2 hp_lt (by omega) hjp hgt hub (hmiss ▸ hVj_sum)
  · have hj_eq1 : j = 1 := by omega
    subst hj_eq1; subst hp3
    have h1 : (k - 4) + 2 * H.edgeFinset.card ≤ (k - 2) * (k - 3) := by
      have h2 := hmiss ▸ hVj_sum
      omega
    have hid : (k - 2) * (k - 3) + 3 * (k - 4) + 4 = (k - 1) * (k - 2) + (k - 4) := by
      zify [(show 4 ≤ k by omega), (show 3 ≤ k by omega), (show 2 ≤ k by omega),
        (show 1 ≤ k by omega)]
      ring
    have hpos : 3 * (k - 1 - 3) + 2 * (3 - 1) ≤ (k - 1) * (k - 2) := by
      have := quad_pos_of_b_le hk (by omega : 2 ≤ 3) hp_lt (by omega : 1 ≤ 3 - 1)
      omega
    omega

private lemma induce_core_not_isHamiltonian {k n : ℕ} (hk : 5 ≤ k) (hn : k < n)
    (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G)
    {S'' : Finset (Fin n)} (hS''_eq : S''.card = k - 1) :
    ¬ (G.induce (S'' : Set (Fin n))).IsHamiltonian := by
  classical
  let H'' := G.induce (S'' : Set (Fin n))
  have hcardS'' : Fintype.card (S'' : Set (Fin n)) = k - 1 := by simp [hS''_eq]
  intro hHam
  obtain ⟨a₀, _, _⟩ := hHam (by omega)
  obtain ⟨w, hwS''⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S''.card < (Finset.univ : Finset (Fin n)).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨W, hW⟩ := (hconn.preconnected w a₀.1).exists_isPath
  obtain ⟨y, W₁, _, hW₁_eq, hyS'', hW₁_disj, _⟩ :=
    SimpleGraph.Walk.exists_eq_append_of_exists_mem_support S'' W
      ⟨a₀.1, W.end_mem_support, a₀.2⟩
  have hW₁ : W₁.IsPath := (hW₁_eq ▸ hW).of_append_left
  have hW₁_pos : 1 ≤ W₁.length := by
    cases W₁ with
    | nil => exact (hwS''.2 hyS'').elim
    | cons _ _ => simp
  obtain ⟨z, p_c, hp_c, hp_c_len⟩ :=
    exists_hamiltonian_path_from H'' hHam (by omega) ⟨y, hyS''⟩
  have hp_c_eq : p_c.length + 1 = k - 1 := hp_c_len.trans hcardS''
  let emb : H'' ↪g G := SimpleGraph.Embedding.induce (S'' : Set (Fin n))
  let W₁' : G.Walk w (emb.toHom ⟨y, hyS''⟩) := W₁
  let q_c : G.Walk (emb.toHom ⟨y, hyS''⟩) (emb.toHom z) := p_c.map emb.toHom
  have hq_c : q_c.IsPath := hp_c.map emb.injective
  have hq_c_supp : ∀ x ∈ q_c.support, x ∈ S'' := fun x hx ↦ by
    rw [show q_c = p_c.map emb.toHom from rfl, SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact u.2
  have hfull : (W₁'.append q_c).IsPath :=
    (SimpleGraph.Walk.isPath_append W₁' q_c).mpr
      ⟨hW₁, hq_c.tail, fun x hx₁ hx₂ ↦ by
        have hxS'' : x ∈ S'' := hq_c_supp x (List.mem_of_mem_tail hx₂)
        exact hq_c.start_notMem_tail_support
          ((by_contra fun hxy ↦ hW₁_disj x hx₁ hxy hxS'') ▸ hx₂)⟩
  have hge_k : k - 1 ≤ (W₁'.append q_c).length := by
    have hW₁'_len : W₁'.length = W₁.length := rfl
    rw [SimpleGraph.Walk.length_append, hW₁'_len, show q_c.length = p_c.length by simp [q_c]]
    omega
  let q_k := (W₁'.append q_c).take (k - 1)
  have hq_k_len : q_k.length + 1 = k := by
    rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge_k]; omega
  exact hfree (isPath_pathGraph_isContained_eq (hfull.take (k - 1)) hq_k_len)

private lemma two_mul_edgeFinset_le_of_not_isHamiltonian_sub_one {V : Type*}
    [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (hk : 5 ≤ k) (hcard : Fintype.card V = k - 1) (hnot : ¬ H.IsHamiltonian) :
    2 * H.edgeFinset.card + (k - 2) ≤ (k - 1) * (k - 2) := by
  have hchv : ∃ i : ℕ, 1 ≤ i ∧ 2 * i < k - 1 ∧
      i ≤ (Finset.univ.filter fun u : V ↦ H.degree u ≤ i).card := by
    by_contra hno; push Not at hno
    exact hnot (isHamiltonian_of_card_degree_le_lt H (by omega)
      (fun i hi1 hi2 ↦ hno i hi1 (by omega)))
  obtain ⟨i, hi1, hi2, hUi⟩ := hchv
  let U := Finset.univ.filter fun u : V ↦ H.degree u ≤ i
  have hU_le : U.card ≤ k - 1 := (Finset.card_le_univ U).trans_eq hcard
  have hmiss := miss_sum_bound_of_filter H hcard (by omega) (by omega : i ≤ k - 2)
  change U.card * (k - 2 - i) + ((k - 1 - U.card) * U.card - U.card * i) ≤
    (k - 1) * (k - 2) - 2 * H.edgeFinset.card at hmiss
  have hub : 2 * H.edgeFinset.card ≤ (k - 1) * (k - 2) := by
    have := Nat.mul_le_mul_left 2 H.card_edgeFinset_le_card_choose_two
    rwa [hcard, two_mul_choose_two, show k - 1 - 1 = k - 2 by omega] at this
  have hlow : k - 2 ≤ U.card * (k - 2 - i) + ((k - 1 - U.card) * U.card - U.card * i) := by
    change i ≤ U.card at hUi
    rcases eq_or_ne U.card 1 with hU1 | hU_ne1
    · have hi_eq1 : i = 1 := by omega
      rw [hU1, hi_eq1]; omega
    · have hU2 : 2 ≤ U.card := by omega
      rcases eq_or_ne i 1 with rfl | hi_ne1
      · have h2k : k - 2 ≤ 2 * (k - 3) := by omega
        have hmul : 2 * (k - 3) ≤ U.card * (k - 2 - 1) := Nat.mul_le_mul hU2 (by omega)
        omega
      · have hi_ge2 : 2 ≤ i := by omega
        have hge_i : i * (k - 2 - i) ≤ U.card * (k - 2 - i) := Nat.mul_le_mul_right _ hUi
        have hik : k - 2 ≤ i * (k - 2 - i) := by
          have hi_ub : 2 * i ≤ k - 2 := by omega
          zify [(show 2 ≤ k by omega), (show i ≤ k - 2 by omega)] at hi_ub hi_ge2 ⊢
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ (i : ℤ) - 2 by linarith)
            (show (0 : ℤ) ≤ (i : ℤ) by linarith),
            mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * (i : ℤ) by linarith)
            (show (0 : ℤ) ≤ (i : ℤ) - 1 by linarith)]
        omega
  omega

private lemma core_sub_one_edge_bound {k n : ℕ} (hk : 5 ≤ k) (hn : k < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G)
    (hp2 : 2 ≤ n % (k - 1)) (hp_lt : n % (k - 1) < k / 2)
    (hlow_p : ∀ v : Fin n, n % (k - 1) ≤ G.degree v)
    {S'' : Finset (Fin n)} (hS''_eq : S''.card = k - 1) :
    2 * (G.induce (S'' : Set (Fin n))).edgeFinset.card ≤
      (k - 1) * (k - 2) - (n % (k - 1)) * (k - 1 - n % (k - 1)) ∨
    (4 ≤ n % (k - 1) ∧
      ∃ (v₀ : Fin n) (c : G.Walk v₀ v₀), c.IsCycle ∧ k - n % (k - 1) ≤ c.length) := by
  classical
  set p := n % (k - 1)
  let H'' := G.induce (S'' : Set (Fin n))
  have hcardS'' : Fintype.card (S'' : Set (Fin n)) = k - 1 := by simp [hS''_eq]
  have hH''_not_ham : ¬ H''.IsHamiltonian :=
    induce_core_not_isHamiltonian hk hn G hconn hfree hS''_eq
  by_cases hgt_edges : (k - 1) * (k - 2) - p * (k - 1 - p) < 2 * H''.edgeFinset.card
  · right
    have hH''_edges_gt : (k - 1) * (k - 2) - p * (k - 1 - p) < 2 * H''.edgeFinset.card := hgt_edges
    have hchv_exists : ∃ i : ℕ, 1 ≤ i ∧ 2 * i < k - 1 ∧
        i ≤ (Finset.univ.filter fun u : (S'' : Set (Fin n)) ↦ H''.degree u ≤ i).card := by
      by_contra hno; push Not at hno
      exact hH''_not_ham (isHamiltonian_of_card_degree_le_lt H''
        (by omega) (fun i hi1 hi2 ↦ hno i hi1 (by omega)))
    let i := Nat.find hchv_exists
    obtain ⟨hi1, hi2, hUi_card⟩ := Nat.find_spec hchv_exists
    let U : Finset (S'' : Set (Fin n)) :=
      Finset.univ.filter fun u : (S'' : Set (Fin n)) ↦ H''.degree u ≤ i
    have hU_le_k1 : U.card ≤ k - 1 := by
      have := Finset.card_le_univ U; omega
    have hmiss_U := miss_sum_bound_of_filter H'' hcardS'' (by omega) (by omega : i ≤ k - 2)
    change U.card * (k - 2 - i) + ((k - 1 - U.card) * U.card - U.card * i) ≤
      (k - 1) * (k - 2) - 2 * H''.edgeFinset.card at hmiss_U
    have hi_lt_p : i < p := chvatal_i_lt_p hk hp2 hp_lt hi1 hi2 hUi_card hU_le_k1
      hH''_edges_gt hmiss_U
    let B : Finset (S'' : Set (Fin n)) :=
      Finset.univ.filter fun u : (S'' : Set (Fin n)) ↦ H''.degree u ≤ p - 1
    have hUB : U ⊆ B := fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hu).2; omega⟩
    have hB_pos : 1 ≤ B.card := hi1.trans (hUi_card.trans (Finset.card_le_card hUB))
    have hB_le_k1 : B.card ≤ k - 1 := by
      have := Finset.card_le_univ B; omega
    have hmiss_B := miss_sum_bound_of_filter H'' hcardS'' (by omega) (by omega : p - 1 ≤ k - 2)
    change B.card * (k - 2 - (p - 1)) + ((k - 1 - B.card) * B.card - B.card * (p - 1)) ≤
      (k - 1) * (k - 2) - 2 * H''.edgeFinset.card at hmiss_B
    have hB_le_p1 : B.card ≤ p - 1 := card_B_le_pred hk hp2 hp_lt hB_pos hB_le_k1
      hH''_edges_gt hmiss_B
    have hB_deg : ∀ u ∈ B, H''.degree u ≤ p - 1 := fun u hu ↦ (Finset.mem_filter.mp hu).2
    have hB_ext : ∀ u ∈ B, ∃ w : Fin n, w ∉ S'' ∧ G.Adj u.1 w := by
      intro u hu
      have hdu : H''.degree u ≤ p - 1 := hB_deg u hu
      have hGu : p ≤ G.degree u.1 := hlow_p u.1
      have hlt_card : (S''.filter (G.Adj u.1)).card < (G.neighborFinset u.1).card := by
        have hbij : (H''.neighborFinset u).card = (S''.filter (G.Adj u.1)).card := by
          refine Finset.card_bij (fun w _ ↦ w.1)
            (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset H'' u w).mp hw⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          intro y hy; rw [Finset.mem_filter] at hy
          exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset H'' u _).mpr hy.2, rfl⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hbij ⊢
        omega
      obtain ⟨w, hw_nb, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      have hadj : G.Adj u.1 w := (SimpleGraph.mem_neighborFinset G u.1 w).mp hw_nb
      exact ⟨w, fun hwS ↦ hw_not (Finset.mem_filter.mpr ⟨hwS, hadj⟩), hadj⟩
    have hrem : ∀ (m : ℕ) (A : Finset (S'' : Set (Fin n))), A.card = m →
        (∀ u ∈ A, H''.degree u ≤ p - 1) →
        H''.edgeFinset.card ≤
          (H''.induce ((Finset.univ \ A : Finset (S'' : Set (Fin n))) :
            Set (S'' : Set (Fin n)))).edgeFinset.card + (p - 1) * m := by
      intro m
      induction m with
      | zero =>
        intro A hA _
        have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
        rw [hA0]
        let e_emp : ((Finset.univ \ (∅ : Finset (S'' : Set (Fin n))) :
            Finset (S'' : Set (Fin n))) : Set (S'' : Set (Fin n))) ≃ (S'' : Set (Fin n)) :=
          { toFun := fun x ↦ x.1,
            invFun := fun x ↦ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _⟩⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        let hiso : (H''.induce ((Finset.univ \ (∅ : Finset (S'' : Set (Fin n))) :
            Finset (S'' : Set (Fin n))) : Set (S'' : Set (Fin n)))) ≃g H'' :=
          { toEquiv := e_emp, map_rel_iff' := Iff.rfl }
        rw [hiso.card_edgeFinset_eq]; simp
      | succ m ih_m =>
        intro A hA hdegA
        obtain ⟨u, huA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        let A' := A.erase u
        have hA'_card : A'.card = m := by rw [Finset.card_erase_of_mem huA, hA]; omega
        have h1 := ih_m A' hA'_card fun v hv ↦ hdegA v (Finset.mem_of_mem_erase hv)
        let C : Finset (S'' : Set (Fin n)) := Finset.univ \ A'
        have huC : u ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase u A⟩
        have hC_erase : C.erase u = Finset.univ \ A := by
          ext z; by_cases hzu : z = u <;> simp [C, A', hzu, huA]
        have h2 := card_edgeFinset_induce_erase H'' C u huC
        rw [hC_erase] at h2
        have hdeg_le : (C.filter (H''.Adj u)).card ≤ p - 1 := by
          have hsub : C.filter (H''.Adj u) ⊆ H''.neighborFinset u := fun z hz ↦
            (SimpleGraph.mem_neighborFinset H'' u z).mpr (Finset.mem_filter.mp hz).2
          exact (Finset.card_le_card hsub).trans
            ((SimpleGraph.card_neighborFinset_eq_degree H'' u).symm ▸ hdegA u huA)
        have hmul_s : (p - 1) * m + (p - 1) = (p - 1) * (m + 1) := by ring
        rw [h2] at h1; omega
    let b := B.card
    let W_rem : Finset (S'' : Set (Fin n)) := Finset.univ \ B
    have hW_card : W_rem.card = k - 1 - b := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hcardS'']
    have hcardW : Fintype.card (W_rem : Set (S'' : Set (Fin n))) = k - 1 - b := by
      simp [hW_card]
    let H''' := H''.induce (W_rem : Set (S'' : Set (Fin n)))
    have hH'''_edges_gt : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (b * (p - 1)) <
        2 * H'''.edgeFinset.card := by
      have hrem0 := hrem b B rfl hB_deg
      change H''.edgeFinset.card ≤ H'''.edgeFinset.card + (p - 1) * b at hrem0
      rw [mul_comm (p - 1) b] at hrem0
      have hpos : p * (k - 1 - p) + 2 * (b * (p - 1)) < (k - 1) * (k - 2) :=
        quad_pos_of_b_le hk hp2 hp_lt hB_le_p1
      omega
    have hH'''_deg_min : ∀ v : (W_rem : Set (S'' : Set (Fin n))), p - b ≤ H'''.degree v := by
      intro v
      have hvB : v.1 ∉ B := (Finset.mem_sdiff.mp v.2).2
      have hdeg_v1 : p ≤ H''.degree v.1 := by
        have hnot : ¬ (H''.degree v.1 ≤ p - 1) := fun h ↦
          hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hsub : H''.neighborFinset v.1 ⊆ (W_rem.filter (H''.Adj v.1)) ∪ B := by
        intro w hw
        have hadj : H''.Adj v.1 w := (SimpleGraph.mem_neighborFinset H'' v.1 w).mp hw
        by_cases hwB : w ∈ B
        · exact Finset.mem_union_right _ hwB
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwB⟩, hadj⟩)
      have hbij : (H'''.neighborFinset v).card = (W_rem.filter (H''.Adj v.1)).card := by
        refine Finset.card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset H''' v w).mp hw⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        intro y hy; rw [Finset.mem_filter] at hy
        exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset H''' v _).mpr hy.2, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg_v1 ⊢
      have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hH'''_ham : H'''.IsHamiltonian :=
      isHamiltonian_of_Wrem_chvatal H''' hk hp2 hp_lt hB_pos hB_le_p1 hcardW
        hH'''_deg_min hH'''_edges_gt
    have hH'''_ham_path_from : ∀ v₀ : (W_rem : Set (S'' : Set (Fin n))),
        ∃ (z₀ : (W_rem : Set (S'' : Set (Fin n)))) (p₃ : H'''.Walk v₀ z₀),
          p₃.IsPath ∧ p₃.length = k - 2 - b := fun v₀ ↦ by
      obtain ⟨z₀, p₃, hp₃, hp₃_len⟩ := exists_hamiltonian_path_from H''' hH'''_ham (by omega) v₀
      exact ⟨z₀, p₃, hp₃, by omega⟩
    have h_step_one : ∀ u₀ : (S'' : Set (Fin n)), H''.degree u₀ ≤ 1 →
        (∃ w_ext : Fin n, w_ext ∉ S'' ∧ G.Adj u₀.1 w_ext) →
        ∀ (W₁_rem : Finset (S'' : Set (Fin n))), W₁_rem = Finset.univ.erase u₀ →
        (H''.induce (W₁_rem : Set (S'' : Set (Fin n)))).IsHamiltonian → False := by
      intro u₀ hdeg_le1 ⟨w_ext, hw_notS'', hadj_uw⟩ W₁_rem hW₁_eq hH₁_ham
      have hW₁_card : Fintype.card (W₁_rem : Set (S'' : Set (Fin n))) = k - 2 := by
        simp [hW₁_eq]; omega
      let H₁ := H''.induce (W₁_rem : Set (S'' : Set (Fin n)))
      let embW : H₁ ↪g H'' := SimpleGraph.Embedding.induce (W₁_rem : Set (S'' : Set (Fin n)))
      let embS : H'' ↪g G := SimpleGraph.Embedding.induce (S'' : Set (Fin n))
      by_cases hdeg0 : H''.degree u₀ = 0
      · obtain ⟨y₀, hy₀W⟩ := Finset.card_pos.mp
          (by have : W₁_rem.card = Fintype.card (W₁_rem : Set (S'' : Set (Fin n))) :=
                (Fintype.card_coe _).symm
              omega : 0 < W₁_rem.card)
        let T : Finset (Fin n) := W₁_rem.map ⟨Subtype.val, Subtype.val_injective⟩
        have hy₀T : y₀.1 ∈ T := Finset.mem_map.mpr ⟨y₀, hy₀W, rfl⟩
        have hu₀_notT : u₀.1 ∉ T := fun h ↦ by
          obtain ⟨z, hzW, hzeq⟩ := Finset.mem_map.mp h
          have : z = u₀ := Subtype.ext hzeq
          subst this; rw [hW₁_eq] at hzW; exact Finset.notMem_erase _ _ hzW
        obtain ⟨W, hW⟩ := (hconn.preconnected u₀.1 y₀.1).exists_isPath
        obtain ⟨y_val, Q, _, hQ_eq, hyT, hQ_disj, _⟩ :=
          SimpleGraph.Walk.exists_eq_append_of_exists_mem_support T W
            ⟨y₀.1, W.end_mem_support, hy₀T⟩
        have hQ : Q.IsPath := (hQ_eq ▸ hW).of_append_left
        obtain ⟨y, hyW, hy_eq⟩ := Finset.mem_map.mp hyT
        have hQ_ge2 : 2 ≤ Q.length := by
          cases Q with
          | nil => exact (hu₀_notT hyT).elim
          | cons hadj_ux Q' =>
            cases Q' with
            | nil =>
              have hy_val : y.1 = y_val := hy_eq
              have hadj_H'' : H''.Adj u₀ y := by
                change G.Adj u₀.1 y.1; rw [hy_val]; exact hadj_ux
              have hmem_nb : y ∈ H''.neighborFinset u₀ :=
                (SimpleGraph.mem_neighborFinset H'' u₀ y).mpr hadj_H''
              have hpos : 0 < (H''.neighborFinset u₀).card := Finset.card_pos.mpr ⟨y, hmem_nb⟩
              rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos; omega
            | cons _ _ => simp
        obtain ⟨z₀, p₃, hp₃, hp₃_len⟩ := exists_hamiltonian_path_from H₁ hH₁_ham (by omega) ⟨y, hyW⟩
        let q_c_raw : G.Walk (embS.toHom (embW.toHom ⟨y, hyW⟩)) (embS.toHom (embW.toHom z₀)) :=
          (p₃.map embW.toHom).map embS.toHom
        let q_c : G.Walk y_val (embS.toHom (embW.toHom z₀)) := hy_eq ▸ q_c_raw
        have hq_c : q_c.IsPath := by
          have h1 : q_c_raw.IsPath := (hp₃.map embW.injective).map embS.injective
          cases hy_eq; exact h1
        have hq_c_len : q_c.length = p₃.length := by
          cases hy_eq; dsimp [q_c, q_c_raw]
          exact (SimpleGraph.Walk.length_map _ _).trans (SimpleGraph.Walk.length_map _ _)
        have hq_c_supp : ∀ x ∈ q_c.support, x ∈ T := fun x hx ↦ by
          have hx' : x ∈ q_c_raw.support := by cases hy_eq; exact hx
          dsimp [q_c_raw] at hx'
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
          obtain ⟨w, hw, rfl⟩ := hx'
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
          obtain ⟨v, _, rfl⟩ := hw
          exact Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩
        have hfull : (Q.append q_c).IsPath :=
          (SimpleGraph.Walk.isPath_append Q q_c).mpr
            ⟨hQ, hq_c.tail, fun x hx₁ hx₂ ↦ by
              have hxT : x ∈ T := hq_c_supp x (List.mem_of_mem_tail hx₂)
              exact hq_c.start_notMem_tail_support
                ((by_contra fun hxy ↦ hQ_disj x hx₁ hxy hxT) ▸ hx₂)⟩
        have hge_k : k - 1 ≤ (Q.append q_c).length := by
          rw [SimpleGraph.Walk.length_append]
          omega
        let q_k := (Q.append q_c).take (k - 1)
        have hq_k_len : q_k.length + 1 = k := by
          rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hge_k]; omega
        exact hfree (isPath_pathGraph_isContained_eq (hfull.take (k - 1)) hq_k_len)
      · obtain ⟨v₀, hv₀_nb⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
            0 < (H''.neighborFinset u₀).card)
        have hadj_u₀v₀ : H''.Adj u₀ v₀ := (SimpleGraph.mem_neighborFinset H'' u₀ v₀).mp hv₀_nb
        have hv₀W : v₀ ∈ W₁_rem := by
          rw [hW₁_eq]; exact Finset.mem_erase.mpr ⟨hadj_u₀v₀.ne.symm, Finset.mem_univ _⟩
        obtain ⟨z₀, p₃, hp₃, hp₃_len⟩ :=
          exists_hamiltonian_path_from H₁ hH₁_ham (by omega) ⟨v₀, hv₀W⟩
        have hadj_u₀v₀' : H''.Adj u₀ (embW.toHom ⟨v₀, hv₀W⟩) := hadj_u₀v₀
        let q_H'' : H''.Walk u₀ (embW.toHom z₀) := .cons hadj_u₀v₀' (p₃.map embW.toHom)
        have hq_H'' : q_H''.IsPath := (hp₃.map embW.injective).cons fun hmem ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
          obtain ⟨z, _, hz_eq⟩ := hmem
          have hz1 : z.1 = u₀ := hz_eq
          have hzW := hz1 ▸ z.2
          rw [hW₁_eq] at hzW; exact Finset.notMem_erase _ _ hzW
        have hadj_uw' : G.Adj w_ext (embS.toHom u₀) := hadj_uw.symm
        let q_G : G.Walk w_ext (embS.toHom (embW.toHom z₀)) := .cons hadj_uw' (q_H''.map embS.toHom)
        have hq_G : q_G.IsPath := (hq_H''.map embS.injective).cons fun hmem ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
          obtain ⟨z, _, hz_eq⟩ := hmem
          have hz1 : z.1 = w_ext := hz_eq
          exact hw_notS'' (hz1 ▸ z.2)
        have hq_G_len : q_G.length + 1 = k := by
          simp only [q_G, q_H'', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map,
            hp₃_len, hW₁_card]; omega
        exact hfree (isPath_pathGraph_isContained_eq hq_G hq_G_len)
    rcases eq_or_ne b 1 with hb1 | hb_ne1
    · obtain ⟨u₀, hu₀B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hB1 : B.card = 1 := hb1
      have hB_sing : B = {u₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₀B, fun z hz ↦ by
        by_contra hzne; have := Finset.one_lt_card.mpr ⟨z, hz, u₀, hu₀B, hzne⟩; omega⟩
      have hW_eq : W_rem = Finset.univ.erase u₀ := by
        ext z; simp [W_rem, hB_sing]
      have hdeg_le1 : H''.degree u₀ ≤ 1 := by
        have hU_le_B : U.card ≤ B.card := Finset.card_le_card hUB
        have hi1' : 1 ≤ i := hi1
        have hUi' : i ≤ U.card := hUi_card
        have hi_eq1 : i = 1 := by omega
        have hU_eq_B : U = B := Finset.eq_of_subset_of_card_le hUB (by omega)
        have hu₀U : u₀ ∈ U := hU_eq_B ▸ hu₀B
        have hdeg_i : H''.degree u₀ ≤ i := (Finset.mem_filter.mp hu₀U).2
        omega
      exact False.elim (h_step_one u₀ hdeg_le1 (hB_ext u₀ hu₀B) W_rem hW_eq hH'''_ham)
    by_cases hp4 : 4 ≤ p
    · have hb_le : b ≤ p - 1 := hB_le_p1
      obtain ⟨v₀''', c''', hc'''⟩ := hH'''_ham (by omega)
      let embW : H''' ↪g H'' := SimpleGraph.Embedding.induce (W_rem : Set (S'' : Set (Fin n)))
      let embS : H'' ↪g G := SimpleGraph.Embedding.induce (S'' : Set (Fin n))
      let c_G : G.Walk (embS.toHom (embW.toHom v₀''')) (embS.toHom (embW.toHom v₀''')) :=
        (c'''.map embW.toHom).map embS.toHom
      refine ⟨hp4, embS.toHom (embW.toHom v₀'''), c_G,
        (hc'''.isCycle.map embW.injective).map embS.injective, ?_⟩
      have hc'''_len : c'''.length = k - 1 - B.card := hc'''.length_eq.trans hcardW
      simp only [c_G, SimpleGraph.Walk.length_map, hc'''_len]
      omega
    rcases eq_or_ne b 2 with hb2 | hb_ne2
    · have hp3 : p = 3 := by change B.card = 2 at hb2; omega
      obtain ⟨u₁, hu₁B, u₂, hu₂B, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      have hB_pair : B = {u₁, u₂} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hu₁B (Finset.singleton_subset_iff.mpr hu₂B))
        (by rw [Finset.card_pair hu₁₂, show B.card = b from rfl, hb2])).symm
      by_cases hex_deg1 : ∃ u ∈ B, H''.degree u ≤ 1
      · obtain ⟨u₀, hu₀B, hdeg_le1⟩ := hex_deg1
        let W₁_rem : Finset (S'' : Set (Fin n)) := Finset.univ.erase u₀
        let H₁ := H''.induce (W₁_rem : Set (S'' : Set (Fin n)))
        have hW₁_card : Fintype.card (W₁_rem : Set (S'' : Set (Fin n))) = k - 2 := by
          simp [W₁_rem]; omega
        have hH₁_edges : (k - 1) * (k - 2) - p * (k - 1 - p) - 2 * (p - 1) <
            2 * H₁.edgeFinset.card := by
          have herase := card_edgeFinset_induce_erase H'' Finset.univ u₀ (Finset.mem_univ u₀)
          have hdeg_f : (Finset.univ.filter (H''.Adj u₀)).card ≤ 1 := by
            have hsub : Finset.univ.filter (H''.Adj u₀) ⊆ H''.neighborFinset u₀ := fun z hz ↦
              (SimpleGraph.mem_neighborFinset H'' u₀ z).mpr (Finset.mem_filter.mp hz).2
            exact (Finset.card_le_card hsub).trans
              ((SimpleGraph.card_neighborFinset_eq_degree H'' u₀).symm ▸ hdeg_le1)
          have hiso : (H''.induce ((Finset.univ : Finset (S'' : Set (Fin n))) :
              Set (S'' : Set (Fin n)))) ≃g H'' :=
            { toEquiv :=
                { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩,
                  left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
              map_rel_iff' := Iff.rfl }
          rw [hiso.card_edgeFinset_eq] at herase
          change H''.edgeFinset.card = H₁.edgeFinset.card + (Finset.univ.filter (H''.Adj u₀)).card
            at herase
          have hpos1 := quad_pos_of_b_le hk hp2 hp_lt (by omega : 1 ≤ p - 1)
          simp only [one_mul] at hpos1
          omega
        have hH₁_ham : H₁.IsHamiltonian :=
          isHamiltonian_of_k_sub_two_edges H₁ hk hp3 hp_lt hW₁_card hH₁_edges
        exact False.elim (h_step_one u₀ hdeg_le1 (hB_ext u₀ hu₀B) W₁_rem rfl hH₁_ham)
      push Not at hex_deg1
      let embW : H''' ↪g H'' := SimpleGraph.Embedding.induce (W_rem : Set (S'' : Set (Fin n)))
      let embS : H'' ↪g G := SimpleGraph.Embedding.induce (S'' : Set (Fin n))
      by_cases hadj_u12 : H''.Adj u₁ u₂
      · have hex_v1 : ∃ v₁ ∈ W_rem, H''.Adj u₁ v₁ := by
          have hlt_c : ({u₂} : Finset (S'' : Set (Fin n))).card < (H''.neighborFinset u₁).card := by
            rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
            have := hex_deg1 u₁ hu₁B; omega
          obtain ⟨v₁, hv₁_nb, hv₁_ne2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_c
          have hadj1 : H''.Adj u₁ v₁ := (SimpleGraph.mem_neighborFinset H'' u₁ v₁).mp hv₁_nb
          have hv₁W : v₁ ∈ W_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [hB_pair, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hadj1.ne.symm, by simpa using hv₁_ne2⟩⟩
          exact ⟨v₁, hv₁W, hadj1⟩
        obtain ⟨v₁, hv₁W, hadj_u1v1⟩ := hex_v1
        obtain ⟨z₀, p₃, hp₃, hp₃_len⟩ := hH'''_ham_path_from ⟨v₁, hv₁W⟩
        obtain ⟨w₂, hw₂_notS'', hadj_w2u2⟩ := hB_ext u₂ hu₂B
        have hadj_u1v1' : H''.Adj u₁ (embW.toHom ⟨v₁, hv₁W⟩) := hadj_u1v1
        let q_H'' : H''.Walk u₂ (embW.toHom z₀) :=
          .cons hadj_u12.symm (.cons hadj_u1v1' (p₃.map embW.toHom))
        have hq_H'' : q_H''.IsPath := by
          refine ((hp₃.map embW.injective).cons fun hmem ↦ ?_).cons fun hmem ↦ ?_
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
            obtain ⟨z, _, hz_eq⟩ := hmem
            have hz1 : z.1 = u₁ := hz_eq
            exact (Finset.mem_sdiff.mp (hz1 ▸ z.2)).2 hu₁B
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map,
              List.mem_cons, List.mem_map] at hmem
            rcases hmem with rfl | ⟨z, _, hz_eq⟩
            · exact hu₁₂ rfl
            · have hz1 : z.1 = u₂ := hz_eq
              exact (Finset.mem_sdiff.mp (hz1 ▸ z.2)).2 hu₂B
        have hadj_w2u2' : G.Adj w₂ (embS.toHom u₂) := hadj_w2u2.symm
        let q_G : G.Walk w₂ (embS.toHom (embW.toHom z₀)) := .cons hadj_w2u2' (q_H''.map embS.toHom)
        have hq_G : q_G.IsPath := (hq_H''.map embS.injective).cons fun hmem ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
          obtain ⟨z, _, hz_eq⟩ := hmem
          have hz1 : z.1 = w₂ := hz_eq
          exact hw₂_notS'' (hz1 ▸ z.2)
        have hq_G_len : q_G.length + 1 = k := by
          simp only [q_G, q_H'', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map,
            hp₃_len, hb2]; omega
        exact False.elim (hfree (isPath_pathGraph_isContained_eq hq_G hq_G_len))
      · have hnb_sub_W : ∀ u ∈ B, H''.neighborFinset u ⊆ W_rem := fun u hu v hv ↦ by
          have hadj : H''.Adj u v := (SimpleGraph.mem_neighborFinset H'' u v).mp hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvB ↦ ?_⟩
          rw [hB_pair] at hu hvB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hvB
          rcases hu with rfl | rfl <;> rcases hvB with rfl | rfl
          · exact H''.loopless.irrefl _ hadj
          · exact hadj_u12 hadj
          · exact hadj_u12 hadj.symm
          · exact H''.loopless.irrefl _ hadj
        obtain ⟨v₁, hv₁_nb⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hex_deg1 u₁ hu₁B; omega :
            0 < (H''.neighborFinset u₁).card)
        obtain ⟨v₂, hv₂_nb, hv₂₁⟩ := Finset.exists_mem_ne
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hex_deg1 u₂ hu₂B; omega :
            1 < (H''.neighborFinset u₂).card) v₁
        have hv₁W : v₁ ∈ W_rem := hnb_sub_W u₁ hu₁B hv₁_nb
        have hv₂W : v₂ ∈ W_rem := hnb_sub_W u₂ hu₂B hv₂_nb
        have hadj_u1v1 : H''.Adj u₁ v₁ := (SimpleGraph.mem_neighborFinset H'' u₁ v₁).mp hv₁_nb
        have hadj_u2v2 : H''.Adj u₂ v₂ := (SimpleGraph.mem_neighborFinset H'' u₂ v₂).mp hv₂_nb
        have hH'''_edges2 :
            (k - 1) * (k - 2) - p * (k - 1 - p) - 4 * (p - 1) < 2 * H'''.edgeFinset.card := by
          have : 2 * (b * (p - 1)) = 4 * (p - 1) := by rw [hb2]; ring
          rwa [this] at hH'''_edges_gt
        have hH'''_deg2 : ∀ v : (W_rem : Set (S'' : Set (Fin n))), p - 2 ≤ H'''.degree v := by
          simpa [b, hb2] using hH'''_deg_min
        obtain ⟨q_mid, hq_mid, hq_mid_len⟩ :=
          exists_hamiltonian_path_between_WB_two H''' hk hp2 hp_lt (by omega) hH'''_deg2
            hH'''_edges2 ⟨v₁, hv₁W⟩ ⟨v₂, hv₂W⟩ (fun h ↦ hv₂₁ (congrArg Subtype.val h).symm)
        obtain ⟨w₁, hw₁_notS'', hadj_w1u1⟩ := hB_ext u₁ hu₁B
        have hp_mid_H'' : (q_mid.map embW.toHom).IsPath := hq_mid.map embW.injective
        have hp_mid_supp : ∀ z ∈ (q_mid.map embW.toHom).support, z ∈ W_rem := fun z hz ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2
        have hadj_u1v1' : H''.Adj u₁ (embW.toHom ⟨v₁, hv₁W⟩) := hadj_u1v1
        have hadj_u2v2' : H''.Adj (embW.toHom ⟨v₂, hv₂W⟩) u₂ := hadj_u2v2.symm
        let q_H'' : H''.Walk u₁ u₂ :=
          .cons hadj_u1v1' ((q_mid.map embW.toHom).append (.cons hadj_u2v2' .nil))
        have hq_H'' : q_H''.IsPath := by
          have hstep1 : ((q_mid.map embW.toHom).append (.cons hadj_u2v2' .nil)).IsPath :=
            (SimpleGraph.Walk.isPath_append _ _).mpr ⟨hp_mid_H'', .nil, fun z hz₁ hz₂ ↦ by
              have hzu2 : z = u₂ := by simpa using hz₂
              subst hzu2; exact (Finset.mem_sdiff.mp (hp_mid_supp z hz₁)).2 hu₂B⟩
          refine hstep1.cons fun hmem ↦ ?_
          rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hmem with hz1 | hz2
          · exact (Finset.mem_sdiff.mp (hp_mid_supp u₁ hz1)).2 hu₁B
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hz2
            rcases hz2 with rfl | rfl
            · exact (Finset.mem_sdiff.mp hv₂W).2 hu₁B
            · exact hu₁₂ rfl
        have hadj_w1u1' : G.Adj w₁ (embS.toHom u₁) := hadj_w1u1.symm
        let q_G : G.Walk w₁ (embS.toHom u₂) := .cons hadj_w1u1' (q_H''.map embS.toHom)
        have hq_G : q_G.IsPath := (hq_H''.map embS.injective).cons fun hmem ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem; obtain ⟨z, _, hz_eq⟩ := hmem
          have hz1 : z.1 = w₁ := hz_eq; exact hw₁_notS'' (hz1 ▸ z.2)
        have hq_G_len : q_G.length + 1 = k := by
          simp only [q_G, q_H'', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_map,
            SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_nil]; omega
        exact False.elim (hfree (isPath_pathGraph_isContained_eq hq_G hq_G_len))
    · change B.card ≠ 1 at hb_ne1
      change B.card ≠ 2 at hb_ne2
      omega
  · left
    push Not at hgt_edges
    dsimp only [H'', p] at hgt_edges
    exact hgt_edges

private lemma exists_peeled_core_sub_one {k n : ℕ} (hk : 5 ≤ k) (hn : k < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G) :
    ∃ S'' : Finset (Fin n), S''.card = k - 1 ∧
      2 * G.edgeFinset.card ≤
        2 * (G.induce (S'' : Set (Fin n))).edgeFinset.card + (k - 2) * (n - (k - 1)) ∧
      ¬ (G.induce (S'' : Set (Fin n))).IsHamiltonian := by
  classical
  let d := k / 2 - 1
  obtain ⟨S'', _, hS''_ge, hS''_edges, hS''_prop⟩ :=
    peel_below_degree G d (k - 1) n (Finset.univ : Finset (Fin n)) (by simp) (by omega)
  have hS''_eq : S''.card = k - 1 := by
    by_cases heq : S''.card = k - 1
    · exact heq
    · exfalso
      have hmin := hS''_prop.resolve_left heq
      exact not_exists_high_min_degree_core hk hn G hconn hfree (by omega : k ≤ S''.card)
        (fun v hv ↦ by have := hmin v hv; dsimp [d] at this; omega)
  have hG_univ : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card := by
    let e0 : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃ Fin n :=
      { toFun := fun x ↦ x.1, invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let iso0 : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g G :=
      { toEquiv := e0, map_rel_iff' := Iff.rfl }
    exact iso0.card_edgeFinset_eq
  rw [Finset.card_univ, Fintype.card_fin, hS''_eq, hG_univ] at hS''_edges
  have hd2 : 2 * d ≤ k - 2 := by dsimp [d]; omega
  have h2d_mul : 2 * (d * (n - (k - 1))) ≤ (k - 2) * (n - (k - 1)) := by
    calc 2 * (d * (n - (k - 1))) = (2 * d) * (n - (k - 1)) := by ring
      _ ≤ (k - 2) * (n - (k - 1)) := Nat.mul_le_mul_right _ hd2
  exact ⟨S'', hS''_eq, by omega, induce_core_not_isHamiltonian hk hn G hconn hfree hS''_eq⟩

private lemma two_mul_edgeFinset_le_of_connected_ge_five {k n : ℕ} (hk : 5 ≤ k) (hn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hfree : (SimpleGraph.pathGraph k).Free G)
    (ih : ∀ m < n, ∀ H : SimpleGraph (Fin m), ∀ [DecidableRel H.Adj],
      (SimpleGraph.pathGraph k).Free H → 2 * H.edgeFinset.card ≤ pathTuranTwice k m) :
    2 * G.edgeFinset.card ≤ pathTuranTwice k n := by
  classical
  rcases hn.eq_or_lt with rfl | hgt_k
  · rw [pathTuranTwice_eq_div_mod (by omega) k]
    have hdiv : k / (k - 1) = 1 := by
      have : k = (k - 1) * 1 + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : k % (k - 1) = 1 := by
      have : k = (k - 1) * 1 + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    simp only [mul_one, tsub_self, mul_zero, add_zero]
    exact two_mul_edgeFinset_le_of_eq_k (by omega) G hfree
  set p := n % (k - 1)
  rcases eq_or_ne p 0 with hp0 | hp_ne0
  · obtain ⟨v, hv⟩ := exists_degree_le_half_sub_one_of_connected (by omega) (by omega) G hconn hfree
    have h1 := two_mul_edgeFinset_le_of_erase_degree (by omega) (by omega) G hfree ih v
    have h2 := pathTuranTwice_step_of_mod_zero hk hgt_k hp0
    omega
  rcases eq_or_ne p 1 with hp1 | hp_ne1
  · obtain ⟨S'', hS''_eq, hG_le, hnot_ham⟩ :=
      exists_peeled_core_sub_one hk hgt_k G hconn hfree
    have hcore1 := two_mul_edgeFinset_le_of_not_isHamiltonian_sub_one
      (G.induce (S'' : Set (Fin n))) hk (by simp [hS''_eq]) hnot_ham
    rw [pathTuranTwice_eq_div_mod (by omega) n]
    have hn_div : (k - 1) * (n / (k - 1)) + 1 = n := by
      have := Nat.div_add_mod n (k - 1); dsimp [p] at hp1; omega
    have hq_pos : 1 ≤ n / (k - 1) := Nat.div_pos (by omega) (by omega)
    have hrhs : (k - 1) * (n / (k - 1)) * (k - 2) =
        (k - 1) * (k - 2) + (k - 2) * (n - (k - 1)) - (k - 2) := by
      have hn_sub : n - (k - 1) = (k - 1) * (n / (k - 1) - 1) + 1 := by
        have : (k - 1) * (n / (k - 1)) = (k - 1) * (n / (k - 1) - 1) + (k - 1) := by
          calc (k - 1) * (n / (k - 1)) = (k - 1) * (n / (k - 1) - 1 + 1) := by congr 1; omega
            _ = (k - 1) * (n / (k - 1) - 1) + (k - 1) := by ring
        omega
      rw [hn_sub]
      have hmul : (k - 1) * (n / (k - 1)) * (k - 2) =
          (k - 1) * (k - 2) + (k - 2) * ((k - 1) * (n / (k - 1) - 1)) := by
        calc (k - 1) * (n / (k - 1)) * (k - 2)
            = (k - 1) * (n / (k - 1) - 1 + 1) * (k - 2) := by congr 2; omega
          _ = (k - 1) * (k - 2) + (k - 2) * ((k - 1) * (n / (k - 1) - 1)) := by ring
      have hadd : (k - 2) * ((k - 1) * (n / (k - 1) - 1) + 1) =
          (k - 2) * ((k - 1) * (n / (k - 1) - 1)) + (k - 2) := by ring
      omega
    dsimp [p] at hp1; rw [hp1]; simp only [tsub_self, mul_zero, add_zero]; omega
  have hp2 : 2 ≤ p := by omega
  by_cases hlow_p : ∃ v : Fin n, G.degree v ≤ p - 1
  · obtain ⟨v, hv⟩ := hlow_p
    have h1 := two_mul_edgeFinset_le_of_erase_degree (by omega) (by omega) G hfree ih v
    have h2 := pathTuranTwice_step_of_two_le_mod hk hgt_k hp2
    omega
  push Not at hlow_p
  by_cases hp_big : k / 2 ≤ p
  · obtain ⟨v, hv⟩ := exists_degree_le_half_sub_one_of_connected (by omega) (by omega) G hconn hfree
    have := hlow_p v; omega
  have hp_lt : p < k / 2 := not_le.mp hp_big
  obtain ⟨S'', hS''_eq, hS''_edges, _⟩ := exists_peeled_core_sub_one hk hgt_k G hconn hfree
  rcases core_sub_one_edge_bound hk hgt_k G hconn hfree hp2 hp_lt
      (fun v ↦ by have := hlow_p v; omega) hS''_eq with
      hcore | ⟨hp4, v₀_c, c₀, hc₀, hc₀_ge⟩
  · have hpt_def : pathTuranTwice k n + p * (k - 1 - p) = (k - 2) * n := by
      rw [pathTuranTwice_def]
      have hp_lt' : p < k - 1 := Nat.mod_lt n (by omega)
      have hle : p * (k - 1 - p) ≤ (k - 2) * n :=
        (Nat.mul_le_mul_left p (by omega)).trans
          ((Nat.mul_le_mul_right _ (Nat.mod_le n (k - 1))).trans (mul_comm _ _).le)
      dsimp only [p] at hle ⊢; omega
    have hlin_split : (k - 2) * n = (k - 1) * (k - 2) + (k - 2) * (n - (k - 1)) := by
      have hn_sp : n = (k - 1) + (n - (k - 1)) := by omega
      nth_rw 1 [hn_sp]; ring
    have hquad_le : (n % (k - 1)) * (k - 1 - n % (k - 1)) ≤ (k - 1) * (k - 2) := by
      have h1 : n % (k - 1) ≤ k - 1 := (Nat.mod_lt n (by omega)).le
      have h2 : 2 ≤ k := by omega
      have h3 : 2 * (n % (k - 1)) ≤ k - 2 := by dsimp only [p] at hp_lt; omega
      zify [h1, h2, (show 1 ≤ k by omega)] at h3 ⊢
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 - 2 * ((n % (k - 1) : ℕ) : ℤ) by omega)
        (show (0 : ℤ) ≤ ((n % (k - 1) : ℕ) : ℤ) by positivity)]
    dsimp only [p] at hcore hpt_def; omega
  · obtain ⟨v_max, c_max, hc_max, hmax_c⟩ := exists_longest_isCycle G ⟨v₀_c, c₀, hc₀⟩
    have hc_max_ge : k - n % (k - 1) ≤ c_max.length := hc₀_ge.trans (hmax_c v₀_c c₀ hc₀)
    exact two_mul_edgeFinset_le_of_longest_cycle_ge (by omega) hgt_k G hconn hfree
      hp4 hp_lt (fun v ↦ by have := hlow_p v; omega) c_max hc_max hmax_c hc_max_ge

/-- **Faudree–Schelp / Kopylov path Turán formula** (twice-edge bound): for `2 ≤ k` and all `n`,
$2\,\mathrm{ex}(n, P_k) = (k - 2)n - p(k - 1 - p)$ where $p = n \bmod (k - 1)$. -/
theorem two_mul_extremalNumber_pathGraph (k n : ℕ) (hk : 2 ≤ k) :
    2 * SimpleGraph.extremalNumber n (SimpleGraph.pathGraph k) = pathTuranTwice k n := by
  apply le_antisymm _ (pathTuranTwice_le_two_mul_extremalNumber hk n)
  have hle : SimpleGraph.extremalNumber (Fintype.card (Fin n)) (SimpleGraph.pathGraph k) ≤
      pathTuranTwice k n / 2 := by
    rw [SimpleGraph.extremalNumber_le_iff]
    intro G _ hfree
    suffices h2 : 2 * G.edgeFinset.card ≤ pathTuranTwice k n by omega
    revert G
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro G _ hfree
      by_cases hsmall : n ≤ k - 1
      · calc 2 * G.edgeFinset.card ≤ 2 * (Fintype.card (Fin n)).choose 2 :=
              Nat.mul_le_mul_left 2 G.card_edgeFinset_le_card_choose_two
          _ = n * (n - 1) := by rw [Fintype.card_fin, two_mul_choose_two]
          _ = pathTuranTwice k n := (pathTuranTwice_of_le hk hsmall).symm
      have hn_ge : k ≤ n := by omega
      rcases Nat.eq_or_lt_of_le hk with rfl | hk3
      · have hpf : G.IsPathGraphFree 1 := isPathGraphFree_of_free_pathGraph le_rfl hfree
        have hle1 := hpf.two_mul_card_edgeFinset_le le_rfl
        rw [Fintype.card_fin] at hle1; rw [pathTuranTwice_def]; simpa using hle1
      rcases Nat.eq_or_lt_of_le hk3 with rfl | hk4
      · classical
        have hpf : G.IsPathGraphFree 2 := isPathGraphFree_of_free_pathGraph (by omega) hfree
        have hdeg_le : ∀ u : Fin n, G.degree u ≤ 1 := fun u ↦ by
          by_contra hgt; push Not at hgt
          have h1lt : 1 < (G.neighborFinset u).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
          obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp h1lt
          rw [SimpleGraph.mem_neighborFinset] at hv hw
          let p : G.Walk v w := .cons hv.symm (.cons hw .nil)
          have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p, hv.ne.symm, hw.ne, hvw])
          have hlt := hpf p hp; simp [p] at hlt
        have hsum : 2 * G.edgeFinset.card ≤ n := by
          rw [← G.sum_degrees_eq_twice_card_edges]
          exact (Finset.sum_le_sum fun u _ ↦ hdeg_le u).trans (by simp)
        have hmod_le : n % 2 * (2 - n % 2) = n % 2 := by
          have := Nat.mod_lt n (by decide : 0 < 2); interval_cases n % 2 <;> simp
        rw [pathTuranTwice_def]
        simp only [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, one_mul, hmod_le]; omega
      · by_cases hconn : G.Connected
        · rcases Nat.eq_or_lt_of_le hk4 with rfl | hk5
          · exact two_mul_edgeFinset_le_of_connected_four hn_ge G hconn hfree
          · exact two_mul_edgeFinset_le_of_connected_ge_five hk5 hn_ge G hconn hfree ih
        · exact two_mul_edgeFinset_le_of_not_connected (by omega) (by omega) G hfree hconn ih
  rw [Fintype.card_fin] at hle; omega

/-- **Faudree–Schelp / Kopylov path Turán formula** (natural-number form): for `2 ≤ k`,
$\mathrm{ex}(n, P_k) = \bigl((k - 2)n - p(k - 1 - p)\bigr) / 2$ where $p = n \bmod (k - 1)$. -/
theorem extremalNumber_pathGraph_nat (k n : ℕ) (hk : 2 ≤ k) :
    SimpleGraph.extremalNumber n (SimpleGraph.pathGraph k) =
      ((k - 2) * n - (n % (k - 1)) * (k - 1 - n % (k - 1))) / 2 := by
  have h := two_mul_extremalNumber_pathGraph k n hk; rw [pathTuranTwice_def] at h; omega

/-- **Faudree–Schelp / Kopylov path Turán formula** (real form): for `2 ≤ k` and
$p = n \bmod (k - 1)$, $\mathrm{ex}(n, P_k) = \frac{1}{2}(k - 2)n - \frac{1}{2}p(k - 1 - p)$. -/
theorem extremalNumber_pathGraph (k n : ℕ) (hk : 2 ≤ k) :
    (SimpleGraph.extremalNumber n (SimpleGraph.pathGraph k) : ℝ) =
      (1 / 2 : ℝ) * ((k : ℝ) - 2) * (n : ℝ) -
        (1 / 2 : ℝ) * ((n % (k - 1) : ℕ) : ℝ) * (((k : ℝ) - 1) - ((n % (k - 1) : ℕ) : ℝ)) := by
  set p := n % (k - 1)
  have hp_lt : p < k - 1 := Nat.mod_lt n (by omega)
  have hsub1 : p * (k - 1 - p) ≤ (k - 2) * n := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0]
    · exact (Nat.mul_le_mul_left p (by omega)).trans
        ((Nat.mul_le_mul_right _ (Nat.mod_le n (k - 1))).trans (mul_comm _ _).le)
  have h2 := two_mul_extremalNumber_pathGraph k n hk; rw [pathTuranTwice_def] at h2
  have hreal : (2 : ℝ) * (SimpleGraph.extremalNumber n (SimpleGraph.pathGraph k) : ℝ) =
      (((k - 2) * n - p * (k - 1 - p) : ℕ) : ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk,
    Nat.cast_sub (by omega : p ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_ofNat, Nat.cast_one] at hreal
  linarith

end Papers.arxiv_2505_20652
