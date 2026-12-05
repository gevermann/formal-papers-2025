/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2025_36.Defs
public import Papers.lipics_ccc_2025_36.Expanders
public import Papers.lipics_ccc_2025_36.Lifting
public import Papers.lipics_ccc_2025_36.OnlineMatching
public import Papers.lipics_ccc_2025_36.Reductions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — Circuit and Proof Complexity Applications

Formalizes the main circuit-complexity and proof-complexity lower bounds of Section 4 of
*Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc Vinyals (LIPIcs CCC 2025,
`doi:10.4230/LIPIcs.CCC.2025.36`), strictly under standard Lean axioms:

* Theorem 3 (`theorem_3_clique_coloring_part1`, `theorem_3_clique_coloring_part2`, plus
  triangle-DAG and monotone real circuit forms): monotone circuit lower bounds for
  `(clique_k - col_c)_n`.
* Theorem 29 (`theorem_29_col_cocol_general`): monotone real circuit lower bound for
  `(col_c - cocol_{n/c - 1})_n`.
* Theorem 6 (`theorem_6_col_cocol_poly`): `n ^ Ω(c)` monotone real circuit lower bound when
  `c ≤ n ^ (1 / 3 - ε)`.
* Theorem 5 (`theorem_5_col_cocol_balanced`): `2 ^ Ω((q / log q)^{1/2})` monotone real circuit
  lower bound for `(col_q - cocol_q)_{q^2 + 1}`.
* Theorem 8 (`theorem_8_bitphp_cutting_planes`, `theorem_8_bitphp_cutting_planes_syntactic`):
  `2 ^ Ω((N / log N)^{1/3})` lower bound for semantic and syntactic cutting planes refutations of
  `bitPHP_N^{N+1}`.
-/

public section

namespace Papers.lipics_ccc_2025_36

open Cslib.BitString.Graph Cslib.Circuits Cslib.Communication Cslib.Logic.PL

/-! ### 1. Elementary Real-Analysis and Small-Parameter Helpers -/

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private lemma log_nat_ge_half {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
  log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private lemma exp_three_le_21 : Real.exp 3 ≤ 21 := by
  have h1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc (Real.exp 1) ^ 3 ≤ (272 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
    _ ≤ 21 := by norm_num

private lemma neZero_edgeCount {n : ℕ} (hn : 2 ≤ n) : NeZero (edgeCount n) :=
  ⟨by rw [edgeCount_eq_choose]; exact Nat.ne_of_gt (Nat.choose_pos hn)⟩

private lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  have hlt : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
  have hge1 : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by
    have : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
    exact_mod_cast this
  linarith

/-- Any `TriangleDAG` separating `hasCliqueSet n k` from `colorableSet n 1` (with `2 ≤ k` and
`2 * k ≤ n`) has size at least `n / (4 * k)`. -/
private lemma clique_col_one_size_ge {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k ≤ n)
    (D : TriangleDAG (Fin (edgeCount n) → Bool) (Fin (edgeCount n) → Bool) (Fin (edgeCount n)))
    (hD : D.SolvesOn ExceedsAt (hasCliqueSet n k) (colorableSet n 1)) :
    (n : ℝ) / (4 * (k : ℝ)) ≤ (D.size : ℝ) := by
  classical
  have hsz : n < 2 * D.size + k := by
    by_contra hle
    push Not at hle
    let touched : Finset (Fin n) :=
      Finset.univ.biUnion fun v : Fin D.size ↦
        {(edgeEndpoints (D.label v)).1, (edgeEndpoints (D.label v)).2}
    have htouch_card : touched.card ≤ 2 * D.size := by
      calc touched.card
          ≤ ∑ v : Fin D.size,
              ({(edgeEndpoints (D.label v)).1, (edgeEndpoints (D.label v)).2} :
                Finset (Fin n)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v : Fin D.size, 2 := Finset.sum_le_sum fun _ _ ↦
              (Finset.card_insert_le _ _).trans (by simp)
        _ = 2 * D.size := by simp [mul_comm]
    have hrem : k ≤ (Finset.univ \ touched).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem
    let Gx : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ u ≠ v ∧ u ∈ S ∧ v ∈ S
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let x : Fin (edgeCount n) → Bool := ofGraph Gx
    let y : Fin (edgeCount n) → Bool := fun _ ↦ false
    have hx : x ∈ hasCliqueSet n k := by
      rw [mem_hasCliqueSet, graph_ofGraph]
      exact ⟨S, fun u hu v hv huv ↦ ⟨huv, hu, hv⟩, hScard⟩
    have hy : y ∈ colorableSet n 1 := by
      rw [mem_colorableSet]
      refine ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, Nat.one_pos⟩) ?_⟩
      intro u v hadj
      have hbit := (graph_adj hadj.ne).mp hadj
      simp [y] at hbit
    -- Walk from `D.root` to a leaf containing `(x, y)`.
    have hreach : ∀ (t : ℕ) (ht : t < D.size), (x, y) ∈ D.region ⟨t, ht⟩ →
        ∃ v : Fin D.size, D.isLeaf v = true ∧ (x, y) ∈ D.region v := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht hreg
        let v : Fin D.size := ⟨t, ht⟩
        by_cases hl : D.isLeaf v = true
        · exact ⟨v, hl, hreg⟩
        · have hlf : D.isLeaf v = false := Bool.eq_false_iff.mpr hl
          rcases hD.2.1 v hlf ⟨hreg, hx, hy⟩ with hL | hR
          · exact ih (D.leftChild v).val (D.leftChild_lt v hlf) (D.leftChild v).isLt hL
          · exact ih (D.rightChild v).val (D.rightChild_lt v hlf) (D.rightChild v).isLt hR
    have hroot : (x, y) ∈ D.region D.root := hD.1 ⟨hx, hy⟩
    obtain ⟨v, hv_leaf, hv_reg⟩ := hreach (D.size - 1) (Nat.sub_lt D.size_pos Nat.one_pos) hroot
    have hEx := hD.2.2 v hv_leaf (x, y) ⟨hv_reg, hx, hy⟩
    have hadj : Gx.Adj (edgeEndpoints (D.label v)).1 (edgeEndpoints (D.label v)).2 := by
      rw [← graph_ofGraph Gx]
      exact (adj_iff_bit_of_edgeEndpoints x (D.label v)).mpr hEx.1
    have huS : (edgeEndpoints (D.label v)).1 ∈ S := hadj.2.1
    have hu_touch : (edgeEndpoints (D.label v)).1 ∈ touched :=
      Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_insert_self _ _⟩
    exact (Finset.mem_sdiff.mp (hSsub huS)).2 hu_touch
  have hn_le : (n : ℝ) ≤ 4 * (D.size : ℝ) := by
    have h1 : n ≤ 4 * D.size := by omega
    exact_mod_cast h1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  rw [div_le_iff₀ (by positivity)]
  calc (n : ℝ) ≤ 4 * (D.size : ℝ) := hn_le
    _ = 4 * 1 * (D.size : ℝ) := by ring
    _ ≤ 4 * (k : ℝ) * (D.size : ℝ) := by gcongr
    _ = (D.size : ℝ) * (4 * (k : ℝ)) := by ring

private lemma rpow_le_nat_of_base_le_one {base exp : ℝ} {sz : ℕ}
    (hbase_nn : 0 ≤ base) (hbase_le1 : base ≤ 1) (hexp : 0 ≤ exp) (hsz : 0 < sz) :
    base ^ exp ≤ (sz : ℝ) := by
  calc base ^ exp ≤ 1 ^ exp := Real.rpow_le_rpow hbase_nn hbase_le1 hexp
    _ = 1 := Real.one_rpow _
    _ ≤ (sz : ℝ) := by exact_mod_cast hsz

/-! ### 2. Theorem 3: Clique-Colouring Lower Bounds -/

/-- **Theorem 3 (Part 1, Triangle-DAG form)**: There exist universal constants `A > 0` and `α > 0`
such that for all `1 ≤ c < k ≤ n`, every `TriangleDAG` solving `mKW_{(clique_k - col_c)_n}` has
size at least `(n / (A · k · c · log k · log n)) ^ (α · c)`. -/
theorem theorem_3_clique_coloring_part1_dag :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c k n : ℕ}, 1 ≤ c → c < k → k ≤ n →
        ∀ D : TriangleDAG (Fin (edgeCount n) → Bool) (Fin (edgeCount n) → Bool)
          (Fin (edgeCount n)),
          D.SolvesOn ExceedsAt (hasCliqueSet n k) (colorableSet n c) →
          ((n : ℝ) / (A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ))) ^
            (α * (c : ℝ)) ≤ (D.size : ℝ) := by
  obtain ⟨A₁₁, hA11_pos, hLift⟩ := theorem_11_lifting
  let A : ℝ := max 32 (2048 * A₁₁)
  let α : ℝ := 1 / 252
  refine ⟨A, α, by positivity, by positivity, ?_⟩
  intro c k n hc hck hkn D hD
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  have hlogk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := log_nat_ge_half hk2
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_half hn2
  have hA32 : 32 ≤ A := le_max_left _ _
  have hA2048 : 2048 * A₁₁ ≤ A := le_max_right _ _
  set base : ℝ := (n : ℝ) / (A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ))
  have hden_pos : 0 < A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    positivity
  have hbase_nn : 0 ≤ base := div_nonneg (Nat.cast_nonneg n) hden_pos.le
  by_cases hbase_le1 : base ≤ 1
  · exact rpow_le_nat_of_base_le_one hbase_nn hbase_le1 (by positivity) D.size_pos
  push Not at hbase_le1
  -- Since `base > 1`, `n > A * k * c * log k * log n ≥ 8 * k * c`.
  have hn_gt : A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) < (n : ℝ) :=
    (one_lt_div hden_pos).mp hbase_le1
  have h2k_le_n : 2 * k ≤ n := by
    have h1 : (8 : ℝ) * (k : ℝ) < (n : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hprod : (8 : ℝ) * (k : ℝ) ≤
          A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by
        have : (32 : ℝ) * (k : ℝ) * 1 * (1 / 2) * (1 / 2) ≤
            A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by gcongr
        linarith
      linarith
    have h1n : 8 * k < n := by exact_mod_cast h1
    omega
  -- Case 1: `c = 1`.
  by_cases hc1 : c = 1
  · subst hc1
    have hD1 := clique_col_one_size_ge hk2 h2k_le_n D hD
    have hexp_le1 : α * ((1 : ℕ) : ℝ) ≤ 1 := by norm_num [α]
    have hpow_le : base ^ (α * ((1 : ℕ) : ℝ)) ≤ base := by
      calc base ^ (α * ((1 : ℕ) : ℝ)) ≤ base ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_le1.le hexp_le1
        _ = base := Real.rpow_one _
    have hbase_le_nk : base ≤ (n : ℝ) / (4 * (k : ℝ)) := by
      dsimp only [base]
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) ?_
      have : (32 : ℝ) * (k : ℝ) * 1 * (1 / 2) * (1 / 2) ≤
          A * (k : ℝ) * ((1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by
        rw [Nat.cast_one]; gcongr
      rw [Nat.cast_one] at this ⊢; linarith
    exact hpow_le.trans (hbase_le_nk.trans hD1)
  -- Now `2 ≤ c`. Let `m := n / k`.
  have hc2 : 2 ≤ c := by omega
  let m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hkn (by omega)
  have hmk_le_n : m * k ≤ n := Nat.div_mul_le_self n k
  have hmk_ge2 : 2 ≤ m * k := by nlinarith
  have hn_le_2mk : (n : ℝ) ≤ 2 * ((m : ℝ) * (k : ℝ)) := by
    have hdiv : n < (m + 1) * k := by
      have := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
      dsimp only [m]; nlinarith
    have hle : n ≤ 2 * (m * k) := by nlinarith
    exact_mod_cast hle
  have hm_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlog_mk_le : Real.log ((m * k : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < m * k)) (by exact_mod_cast hmk_le_n)
  -- Helper: from any `(k, c, d)` bipartite graph `G` with `1 ≤ d`, `α * c ≤ relWidth (cPHPSearch
  -- G)`,
  -- and `2 * A₁₁ * d * (c + 1) ≤ A * c * Real.log k`, deduce `base ^ (α * c) ≤ D.size`.
  have hfrom_graph : ∀ {d : ℕ} (G : BipartiteAdjGraph k c d),
      1 ≤ d → α * (c : ℝ) ≤ (relWidth (cPHPSearch G) : ℝ) →
      relWidth (cPHPSearch G) ≤ c + 1 →
      2 * A₁₁ * (d : ℝ) * ((c : ℝ) + 1) ≤ A * (c : ℝ) * Real.log (k : ℝ) →
      base ^ (α * (c : ℝ)) ≤ (D.size : ℝ) := by
    intro d G hd hw_lo hw_hi hd_bound
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let R := (lemma_19_cphp_to_clique_col (m := m) G).trans
      (clique_col_embed_vertices hmk_ge2 hmk_le_n hc)
    let D' := R.pullbackTriangleDAG D
    have hD'sol : D'.Solves (composeInd (m := m) (cPHPSearch G)) :=
      R.solvesOn_pullbackTriangleDAG hD
    have hD'sz : D'.size = D.size := R.size_pullbackTriangleDAG D
    have hL := hLift (cPHPSearch G) D' hD'sol
    rw [hD'sz] at hL
    set w : ℕ := relWidth (cPHPSearch G)
    have hw_pos : 0 < (w : ℝ) := lt_of_lt_of_le (by positivity) hw_lo
    have hlog_mk_pos : 0 < Real.log ((m * k : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m * k))
    have hden'_pos : 0 < A₁₁ * (Fintype.card (Fin d) : ℝ) * (w : ℝ) *
        Real.log ((m * k : ℕ) : ℝ) := by
      simp only [Fintype.card_fin]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hbase_le_lift : base ≤ (m : ℝ) /
        (A₁₁ * (Fintype.card (Fin d) : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) := by
      simp only [Fintype.card_fin]
      have hden'_le : 2 * (k : ℝ) * (A₁₁ * (d : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) ≤
          A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by
        have hw_c1 : (w : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast hw_hi
        calc 2 * (k : ℝ) * (A₁₁ * (d : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ))
            = (k : ℝ) * (2 * A₁₁ * (d : ℝ) * (w : ℝ)) * Real.log ((m * k : ℕ) : ℝ) := by ring
          _ ≤ (k : ℝ) * (2 * A₁₁ * (d : ℝ) * ((c : ℝ) + 1)) * Real.log (n : ℝ) := by gcongr
          _ ≤ (k : ℝ) * (A * (c : ℝ) * Real.log (k : ℝ)) * Real.log (n : ℝ) := by gcongr
          _ = A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by ring
      calc base = (n : ℝ) / (A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ)) := rfl
        _ ≤ (n : ℝ) / (2 * (k : ℝ) * (A₁₁ * (d : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hden'_le
        _ = ((n : ℝ) / (2 * (k : ℝ))) /
              (A₁₁ * (d : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) := by
            rw [div_div]
        _ ≤ (m : ℝ) / (A₁₁ * (d : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hm_ge (by positivity)
    calc base ^ (α * (c : ℝ))
        ≤ base ^ (w : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_le1.le hw_lo
      _ = base ^ w := Real.rpow_natCast base w
      _ ≤ ((m : ℝ) / (A₁₁ * (Fintype.card (Fin d) : ℝ) * (w : ℝ) *
            Real.log ((m * k : ℕ) : ℝ))) ^ w := pow_le_pow_left₀ hbase_nn hbase_le_lift w
      _ ≤ (D.size : ℝ) := hL
  -- Compare `c` with `d_log * exp 3` from Lemma 26.
  let h : ℕ := max 3 (Nat.ceil (3 * Real.log (k : ℝ)))
  let d_log : ℕ := 2 * h
  have hh_le : (h : ℝ) ≤ 6 * Real.log (k : ℝ) := by
    have h1 : (3 : ℝ) ≤ 6 * Real.log (k : ℝ) := by linarith
    have h2 : (Nat.ceil (3 * Real.log (k : ℝ)) : ℝ) ≤ 6 * Real.log (k : ℝ) := by
      have hlt : (Nat.ceil (3 * Real.log (k : ℝ)) : ℝ) < 3 * Real.log (k : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have : h ≤ max 3 (Nat.ceil (3 * Real.log (k : ℝ))) := le_rfl
    dsimp only [h]
    rcases max_cases 3 (Nat.ceil (3 * Real.log (k : ℝ))) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · rw [hm_eq]; exact_mod_cast h1
    · rw [hm_eq]; exact h2
  have hd_log_le : (d_log : ℝ) ≤ 12 * Real.log (k : ℝ) := by
    dsimp only [d_log]; push_cast; linarith
  have hc1_le : (c : ℝ) + 1 ≤ 2 * (c : ℝ) := by
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  by_cases hsmall : (c : ℝ) < (d_log : ℝ) * Real.exp 3
  · -- Small-`c` regime: use complete bipartite graph `K_{k, c}` with `d = c`, `r = 1`, `e = c`.
    let K : BipartiteAdjGraph k c c := ⟨fun _ i ↦ i⟩
    have hK_exp : K.IsExpander 1 (c : ℝ) := by
      intro S hS1
      by_cases hS0 : S = ∅
      · subst hS0; simp
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        have hScard : S.card = 1 := by
          have := Finset.card_pos.mpr ⟨p, hp⟩; omega
        have hN : K.neighborhood S = Finset.univ := by
          ext j
          simp only [BipartiteAdjGraph.mem_neighborhood, Finset.mem_univ, iff_true]
          exact ⟨p, hp, j, rfl⟩
        rw [hN, Finset.card_univ, Fintype.card_fin, hScard]
        simp
    obtain ⟨hw_lo, hw_hi⟩ := theorem_28_cphp_width_bounds K hc hck hK_exp
    have hw_lo' : α * (c : ℝ) ≤ (relWidth (cPHPSearch K) : ℝ) := by
      have hc2r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
      have : α * (c : ℝ) ≤ ((c : ℝ) - 1) * ((1 : ℕ) : ℝ) / 2 := by
        simp only [Nat.cast_one, mul_one, α]; linarith
      exact this.trans hw_lo
    have hc_le_log : (c : ℝ) ≤ 252 * Real.log (k : ℝ) := by
      have h1 : (d_log : ℝ) * Real.exp 3 ≤ 12 * Real.log (k : ℝ) * 21 := by
        gcongr; exact exp_three_le_21
      linarith
    have hd_bound : 2 * A₁₁ * (c : ℝ) * ((c : ℝ) + 1) ≤ A * (c : ℝ) * Real.log (k : ℝ) := by
      calc 2 * A₁₁ * (c : ℝ) * ((c : ℝ) + 1)
          ≤ 2 * A₁₁ * (252 * Real.log (k : ℝ)) * (2 * (c : ℝ)) := by gcongr
        _ = 1008 * A₁₁ * (c : ℝ) * Real.log (k : ℝ) := by ring
        _ ≤ A * (c : ℝ) * Real.log (k : ℝ) := by
            have : 1008 * A₁₁ ≤ A := by linarith
            gcongr
    exact hfrom_graph K hc hw_lo' hw_hi hd_bound
  · -- Large-`c` regime: use Lemma 26's logarithmic-degree expander.
    push Not at hsmall
    obtain ⟨_, G, hG_exp⟩ := lemma_26_log_degree_expander hk2 hc
    have hd_pos : 1 ≤ d_log := by
      have : 3 ≤ h := le_max_left _ _
      dsimp only [d_log]; omega
    obtain ⟨hw_lo, hw_hi⟩ := theorem_28_cphp_width_bounds G hd_pos hck hG_exp
    let r : ℕ := Nat.floor ((c : ℝ) / ((d_log : ℝ) * Real.exp 3))
    have hdiv_ge1 : (1 : ℝ) ≤ (c : ℝ) / ((d_log : ℝ) * Real.exp 3) := by
      rw [one_le_div (by positivity)]; exact hsmall
    have hr_ge : (c : ℝ) / (2 * (d_log : ℝ) * Real.exp 3) ≤ (r : ℝ) := by
      have := half_le_floor_of_one_le hdiv_ge1
      have heq : (c : ℝ) / ((d_log : ℝ) * Real.exp 3) / 2 =
          (c : ℝ) / (2 * (d_log : ℝ) * Real.exp 3) := by ring
      rwa [heq] at this
    have hd_half_sub : (d_log : ℝ) / 3 ≤ (d_log : ℝ) / 2 - 1 := by
      have hh3 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_max_left 3 _
      have hd_eq : (d_log : ℝ) = 2 * (h : ℝ) := by dsimp only [d_log]; push_cast; ring
      linarith
    have hw_lo' : α * (c : ℝ) ≤ (relWidth (cPHPSearch G) : ℝ) := by
      have h1 : α * (c : ℝ) ≤ ((d_log : ℝ) / 2 - 1) * (r : ℝ) / 2 := by
        have hd_pos_r : (0 : ℝ) < (d_log : ℝ) := by exact_mod_cast hd_pos
        calc α * (c : ℝ) = (c : ℝ) / (12 * 21) := by norm_num [α]; ring
          _ ≤ (c : ℝ) / (12 * Real.exp 3) := by gcongr; exact exp_three_le_21
          _ = ((d_log : ℝ) / 3) * ((c : ℝ) / (2 * (d_log : ℝ) * Real.exp 3)) / 2 := by
              field_simp [hd_pos_r.ne', (Real.exp_pos 3).ne']
              ring
          _ ≤ ((d_log : ℝ) / 2 - 1) * (r : ℝ) / 2 := by
              have : 0 ≤ (d_log : ℝ) / 2 - 1 := by linarith
              gcongr
      exact h1.trans hw_lo
    have hd_bound : 2 * A₁₁ * (d_log : ℝ) * ((c : ℝ) + 1) ≤ A * (c : ℝ) * Real.log (k : ℝ) := by
      calc 2 * A₁₁ * (d_log : ℝ) * ((c : ℝ) + 1)
          ≤ 2 * A₁₁ * (12 * Real.log (k : ℝ)) * (2 * (c : ℝ)) := by gcongr
        _ = 48 * A₁₁ * (c : ℝ) * Real.log (k : ℝ) := by ring
        _ ≤ A * (c : ℝ) * Real.log (k : ℝ) := by
            have : 48 * A₁₁ ≤ A := by linarith
            gcongr
    exact hfrom_graph G hd_pos hw_lo' hw_hi hd_bound

/-- **Theorem 3 (Part 1, Monotone Real Circuit form)**. -/
theorem theorem_3_clique_coloring_part1_real_circuit :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c k n : ℕ}, 1 ≤ c → c < k → k ≤ n →
        ∀ C : MonotoneRealCircuit (edgeCount n),
          C.Separates (hasCliqueSet n k) (colorableSet n c) →
          ((n : ℝ) / (A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ))) ^
            (α * (c : ℝ)) ≤ (C.size : ℝ) := by
  obtain ⟨A, α, hA, hα, hdag⟩ := theorem_3_clique_coloring_part1_dag
  refine ⟨A, α, hA, hα, fun {c k n} hc hck hkn C hC ↦ ?_⟩
  have : NeZero (edgeCount n) := neZero_edgeCount (by omega)
  simpa using hdag hc hck hkn C.toTriangleDAG hC.toTriangleDAG

/-- **Theorem 3 (Part 1, `Cslib` Monotone Boolean Circuit form)** (using total circuit size
`C.size + 1`, since `Cslib.Circuits.Circuit.size` counts only internal gates and a single-wire
circuit has `C.size = 0`). -/
theorem theorem_3_clique_coloring_part1 :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c k n : ℕ}, 1 ≤ c → c < k → k ≤ n →
        ∀ C : Circuit Monotone.signature (edgeCount n) 1,
          Clique.Separates k c (fun x ↦ C.eval Monotone.interpretation x 0) →
          ((n : ℝ) / (A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ))) ^
            (α * (c : ℝ)) ≤ (C.size : ℝ) + 1 := by
  obtain ⟨A, α, hA, hα, hreal⟩ := theorem_3_clique_coloring_part1_real_circuit
  let A' : ℝ := (4 : ℝ) ^ (1 / α) * A
  have hA'_pos : 0 < A' := by positivity
  refine ⟨A', α, hA'_pos, hα, fun {c k n} hc hck hkn C hC ↦ ?_⟩
  have hbound := hreal hc hck hkn (monotoneCircuitToReal C)
    (separates_monotoneCircuitToReal_of_clique_separates hC)
  rw [size_monotoneCircuitToReal] at hbound
  set base' : ℝ := (n : ℝ) / (A' * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ))
  have hden'_pos : 0 < A' * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hlogk : 0 < Real.log (k : ℝ) := lt_of_lt_of_le (by norm_num) (log_nat_ge_half (by omega))
    have hlogn : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (log_nat_ge_half (by omega))
    positivity
  have hbase'_nn : 0 ≤ base' := div_nonneg (Nat.cast_nonneg n) hden'_pos.le
  have hscale : (n : ℝ) / (A * (k : ℝ) * (c : ℝ) * Real.log (k : ℝ) * Real.log (n : ℝ)) =
      (4 : ℝ) ^ (1 / α) * base' := by
    dsimp only [base', A']
    have h4ne : (4 : ℝ) ^ (1 / α) ≠ 0 := by positivity
    field_simp [h4ne]
  rw [hscale, Real.mul_rpow (by positivity) hbase'_nn, ← Real.rpow_mul (by norm_num)] at hbound
  have hexp_eq : 1 / α * (α * (c : ℝ)) = (c : ℝ) := by field_simp [hα.ne']
  rw [hexp_eq] at hbound
  have h4c : (4 : ℝ) ≤ (4 : ℝ) ^ (c : ℝ) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
  have h4mul : 4 * base' ^ (α * (c : ℝ)) ≤ ((3 * C.size + 1 : ℕ) : ℝ) := by
    have h1 : 4 * base' ^ (α * (c : ℝ)) ≤ (4 : ℝ) ^ (c : ℝ) * base' ^ (α * (c : ℝ)) :=
      mul_le_mul_of_nonneg_right h4c (Real.rpow_nonneg hbase'_nn _)
    exact h1.trans hbound
  have hcast : ((3 * C.size + 1 : ℕ) : ℝ) ≤ 4 * ((C.size : ℝ) + 1) := by push_cast; linarith
  linarith

/-- **Theorem 3 (Part 2, Triangle-DAG form)**: For any `ε > 0`, there exist constants `A > 0` and
`α > 0` (depending only on `ε`) such that for all `1 ≤ c < k ≤ n` with `ε * k ≤ c`, every
`TriangleDAG` solving `mKW_{(clique_k - col_c)_n}` has size at least
`(n / (A · k² · log n)) ^ (α · k)`. -/
theorem theorem_3_clique_coloring_part2_dag {ε : ℝ} (hε : 0 < ε) :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c k n : ℕ}, 1 ≤ c → c < k → k ≤ n → ε * (k : ℝ) ≤ (c : ℝ) →
        ∀ D : TriangleDAG (Fin (edgeCount n) → Bool) (Fin (edgeCount n) → Bool)
          (Fin (edgeCount n)),
          D.SolvesOn ExceedsAt (hasCliqueSet n k) (colorableSet n c) →
          ((n : ℝ) / (A * (k : ℝ) ^ 2 * Real.log (n : ℝ))) ^ (α * (k : ℝ)) ≤ (D.size : ℝ) := by
  obtain ⟨A₁₁, hA11_pos, hLift⟩ := theorem_11_lifting
  let C : ℕ := max 1 (Nat.ceil (1 / ε))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_ge : 1 / ε ≤ (C : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  let A : ℝ := max 32 (24 * A₁₁)
  let α : ℝ := min (ε / (200 * (C : ℝ))) (1 / (100 * (C : ℝ) ^ 2))
  have hA_pos : 0 < A := by positivity
  have hα_pos : 0 < α := by
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
    exact lt_min (by positivity) (by positivity)
  refine ⟨A, α, hA_pos, hα_pos, ?_⟩
  intro c k n hc hck hkn hεk D hD
  have hk2 : 2 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_half hn2
  have hA32 : 32 ≤ A := le_max_left _ _
  have hA24 : 24 * A₁₁ ≤ A := le_max_right _ _
  set base : ℝ := (n : ℝ) / (A * (k : ℝ) ^ 2 * Real.log (n : ℝ))
  have hden_pos : 0 < A * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hbase_nn : 0 ≤ base := div_nonneg (Nat.cast_nonneg n) hden_pos.le
  by_cases hbase_le1 : base ≤ 1
  · exact rpow_le_nat_of_base_le_one hbase_nn hbase_le1 (by positivity) D.size_pos
  push Not at hbase_le1
  have hn_gt : A * (k : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) :=
    (one_lt_div hden_pos).mp hbase_le1
  have h2k_le_n : 2 * k ≤ n := by
    have h1 : (16 : ℝ) * (k : ℝ) ^ 2 < (n : ℝ) := by
      have : (32 : ℝ) * (k : ℝ) ^ 2 * (1 / 2) ≤ A * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by gcongr
      linarith
    have hk_ge1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
    have h2 : (2 : ℝ) * (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h2.le
  have hk_le_Cc : k ≤ C * c := by
    have h1 : (k : ℝ) ≤ (C : ℝ) * (c : ℝ) := by
      have hmul : (1 / ε) * (ε * (k : ℝ)) ≤ (C : ℝ) * (c : ℝ) :=
        mul_le_mul hC_ge hεk (by positivity) (by positivity)
      have hcancel : (1 / ε) * (ε * (k : ℝ)) = (k : ℝ) := by field_simp [hε.ne']
      linarith
    exact_mod_cast h1
  -- Case 1: `c < 100 * C` (bounded `k < 100 * C²`).
  by_cases hc_small : c < 100 * C
  · have hk_bound : (k : ℝ) ≤ 100 * (C : ℝ) ^ 2 := by
      have h1 : k ≤ C * (100 * C) := hk_le_Cc.trans (Nat.mul_le_mul_left C hc_small.le)
      have h2 : (k : ℝ) ≤ (C : ℝ) * (100 * (C : ℝ)) := by exact_mod_cast h1
      linarith
    have hexp_le1 : α * (k : ℝ) ≤ 1 := by
      have hα2 : α ≤ 1 / (100 * (C : ℝ) ^ 2) := min_le_right _ _
      have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
      calc α * (k : ℝ) ≤ (1 / (100 * (C : ℝ) ^ 2)) * (100 * (C : ℝ) ^ 2) := by gcongr
        _ = 1 := by field_simp [hC_pos.ne']
    -- Restrict Bob from `colorableSet n c` to `colorableSet n 1 ⊆ colorableSet n c`.
    have hD1 : D.SolvesOn ExceedsAt (hasCliqueSet n k) (colorableSet n 1) := by
      refine ⟨fun p hp ↦ hD.1 ⟨hp.1, hp.2.mono hc⟩,
        fun v hv p hp ↦ hD.2.1 v hv ⟨hp.1, hp.2.1, hp.2.2.mono hc⟩,
        fun v hv p hp ↦ hD.2.2 v hv p ⟨hp.1, hp.2.1, hp.2.2.mono hc⟩⟩
    have hsz1 := clique_col_one_size_ge hk2 h2k_le_n D hD1
    have hpow_le : base ^ (α * (k : ℝ)) ≤ base := by
      calc base ^ (α * (k : ℝ)) ≤ base ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_le1.le hexp_le1
        _ = base := Real.rpow_one _
    have hbase_le : base ≤ (n : ℝ) / (4 * (k : ℝ)) := by
      dsimp only [base]
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : (32 : ℝ) * ((k : ℝ) * 1) * (1 / 2) ≤ A * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
        rw [sq]; gcongr
      linarith
    exact hpow_le.trans (hbase_le.trans hsz1)
  -- Case 2: `100 * C ≤ c`, so `lemma_25_constant_degree_expander` yields `r ≥ 1`.
  push Not at hc_small
  obtain ⟨_, _, G, hG_exp⟩ := lemma_25_constant_degree_expander hC1 hc hk_le_Cc
  let r : ℕ := c / (100 * C)
  have hr1 : 1 ≤ r := Nat.div_pos hc_small (by omega)
  have hr_ge : (c : ℝ) / (200 * (C : ℝ)) ≤ (r : ℝ) := by
    have h1 : 100 * C * (r + 1) > c := by
      have := Nat.lt_div_mul_add (a := c) (b := 100 * C) (by omega)
      dsimp only [r]; nlinarith
    have h2 : c ≤ 200 * C * r := by nlinarith
    have h2r : (c : ℝ) ≤ 200 * (C : ℝ) * (r : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hw_lo, hw_hi⟩ := theorem_28_cphp_width_bounds G (by omega : 1 ≤ 6) hck hG_exp
  have hw_lo' : α * (k : ℝ) ≤ (relWidth (cPHPSearch G) : ℝ) := by
    have hα1 : α ≤ ε / (200 * (C : ℝ)) := min_le_left _ _
    have h1 : α * (k : ℝ) ≤ (r : ℝ) := by
      calc α * (k : ℝ) ≤ (ε / (200 * (C : ℝ))) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg k)
        _ = (ε * (k : ℝ)) / (200 * (C : ℝ)) := by ring
        _ ≤ (c : ℝ) / (200 * (C : ℝ)) := div_le_div_of_nonneg_right hεk (by positivity)
        _ ≤ (r : ℝ) := hr_ge
    have h2 : (r : ℝ) = ((3 : ℝ) - 1) * (r : ℝ) / 2 := by ring
    linarith
  let m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hkn (by omega)
  have hmk_le_n : m * k ≤ n := Nat.div_mul_le_self n k
  have hmk_ge2 : 2 ≤ m * k := by nlinarith
  have hm_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (m : ℝ) := by
    have hdiv : n < (m + 1) * k := by
      have := Nat.lt_div_mul_add (a := n) (b := k) (by omega); dsimp only [m]; nlinarith
    have hle : (n : ℝ) ≤ 2 * ((m : ℝ) * (k : ℝ)) := by
      exact_mod_cast (by nlinarith : n ≤ 2 * (m * k))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_mk_le : Real.log ((m * k : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < m * k)) (by exact_mod_cast hmk_le_n)
  let R := (lemma_19_cphp_to_clique_col (m := m) G).trans
    (clique_col_embed_vertices hmk_ge2 hmk_le_n hc)
  let D' := R.pullbackTriangleDAG D
  have hL := hLift (cPHPSearch G) D' (R.solvesOn_pullbackTriangleDAG hD)
  rw [R.size_pullbackTriangleDAG D] at hL
  set w : ℕ := relWidth (cPHPSearch G)
  have hw_le_k : w ≤ k := hw_hi.trans hck
  have hw_pos : 0 < (w : ℝ) := lt_of_lt_of_le (by positivity) hw_lo'
  have hlog_mk_pos : 0 < Real.log ((m * k : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m * k))
  have hbase_le_lift : base ≤ (m : ℝ) /
      (A₁₁ * (Fintype.card (Fin 6) : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hden_le : 2 * (k : ℝ) * (A₁₁ * 6 * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) ≤
        A * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
      have hw_k : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hw_le_k
      calc 2 * (k : ℝ) * (A₁₁ * 6 * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ))
          = (12 * A₁₁) * (k : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ) := by ring
        _ ≤ A * (k : ℝ) * (k : ℝ) * Real.log (n : ℝ) := by
            have : 12 * A₁₁ ≤ A := by linarith
            gcongr
        _ = A * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by ring
    calc base = (n : ℝ) / (A * (k : ℝ) ^ 2 * Real.log (n : ℝ)) := rfl
      _ ≤ (n : ℝ) / (2 * (k : ℝ) * (A₁₁ * 6 * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hden_le
      _ = ((n : ℝ) / (2 * (k : ℝ))) / (A₁₁ * 6 * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) := by
          rw [div_div]
      _ ≤ (m : ℝ) / (A₁₁ * 6 * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hm_ge (by positivity)
  calc base ^ (α * (k : ℝ))
      ≤ base ^ (w : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_le1.le hw_lo'
    _ = base ^ w := Real.rpow_natCast base w
    _ ≤ ((m : ℝ) / (A₁₁ * (Fintype.card (Fin 6) : ℝ) * (w : ℝ) *
          Real.log ((m * k : ℕ) : ℝ))) ^ w := pow_le_pow_left₀ hbase_nn hbase_le_lift w
    _ ≤ (D.size : ℝ) := hL

/-- **Theorem 3 (Part 2, Monotone Real Circuit form)**. -/
theorem theorem_3_clique_coloring_part2_real_circuit {ε : ℝ} (hε : 0 < ε) :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c k n : ℕ}, 1 ≤ c → c < k → k ≤ n → ε * (k : ℝ) ≤ (c : ℝ) →
        ∀ C : MonotoneRealCircuit (edgeCount n),
          C.Separates (hasCliqueSet n k) (colorableSet n c) →
          ((n : ℝ) / (A * (k : ℝ) ^ 2 * Real.log (n : ℝ))) ^ (α * (k : ℝ)) ≤ (C.size : ℝ) := by
  obtain ⟨A, α, hA, hα, hdag⟩ := theorem_3_clique_coloring_part2_dag hε
  refine ⟨A, α, hA, hα, fun {c k n} hc hck hkn hεk C hC ↦ ?_⟩
  have : NeZero (edgeCount n) := neZero_edgeCount (by omega)
  simpa using hdag hc hck hkn hεk C.toTriangleDAG hC.toTriangleDAG

/-- **Theorem 3 (Part 2, `Cslib` Monotone Boolean Circuit form)** (with total circuit size
`C.size + 1`). -/
theorem theorem_3_clique_coloring_part2 {ε : ℝ} (hε : 0 < ε) :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c k n : ℕ}, 1 ≤ c → c < k → k ≤ n → ε * (k : ℝ) ≤ (c : ℝ) →
        ∀ C : Circuit Monotone.signature (edgeCount n) 1,
          Clique.Separates k c (fun x ↦ C.eval Monotone.interpretation x 0) →
          ((n : ℝ) / (A * (k : ℝ) ^ 2 * Real.log (n : ℝ))) ^ (α * (k : ℝ)) ≤
            (C.size : ℝ) + 1 := by
  obtain ⟨A, α, hA, hα, hreal⟩ := theorem_3_clique_coloring_part2_real_circuit hε
  let A' : ℝ := (4 : ℝ) ^ (1 / α) * A
  have hA'_pos : 0 < A' := by positivity
  refine ⟨A', α, hA'_pos, hα, fun {c k n} hc hck hkn hεk C hC ↦ ?_⟩
  have hbound := hreal hc hck hkn hεk (monotoneCircuitToReal C)
    (separates_monotoneCircuitToReal_of_clique_separates hC)
  rw [size_monotoneCircuitToReal] at hbound
  set base' : ℝ := (n : ℝ) / (A' * (k : ℝ) ^ 2 * Real.log (n : ℝ))
  have hden'_pos : 0 < A' * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogn : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (log_nat_ge_half (by omega))
    positivity
  have hbase'_nn : 0 ≤ base' := div_nonneg (Nat.cast_nonneg n) hden'_pos.le
  have hscale : (n : ℝ) / (A * (k : ℝ) ^ 2 * Real.log (n : ℝ)) = (4 : ℝ) ^ (1 / α) * base' := by
    dsimp only [base', A']
    have h4ne : (4 : ℝ) ^ (1 / α) ≠ 0 := by positivity
    field_simp [h4ne]
  rw [hscale, Real.mul_rpow (by positivity) hbase'_nn, ← Real.rpow_mul (by norm_num)] at hbound
  have hexp_eq : 1 / α * (α * (k : ℝ)) = (k : ℝ) := by field_simp [hα.ne']
  rw [hexp_eq] at hbound
  have h4k : (4 : ℝ) ≤ (4 : ℝ) ^ (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1
  have h4mul : 4 * base' ^ (α * (k : ℝ)) ≤ ((3 * C.size + 1 : ℕ) : ℝ) := by
    have h1 : 4 * base' ^ (α * (k : ℝ)) ≤ (4 : ℝ) ^ (k : ℝ) * base' ^ (α * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right h4k (Real.rpow_nonneg hbase'_nn _)
    exact h1.trans hbound
  have hcast : ((3 * C.size + 1 : ℕ) : ℝ) ≤ 4 * ((C.size : ℝ) + 1) := by push_cast; linarith
  linarith

/-! ### 3. Theorems 29, 6, and 5: Colouring-Cocolouring Lower Bounds -/

/-- **Theorem 29 (Triangle-DAG form)**: There exist universal constants `A > 0` and `α > 0` such
that for all `1 ≤ c` and `2 ≤ n`, every `TriangleDAG` solving `mKW_{(col_c - cocol_{n/c - 1})_n}`
has size at least `(n / (A · c³ · log n)) ^ (α · c)`. -/
theorem theorem_29_col_cocol_general_dag :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c n : ℕ}, 1 ≤ c → 2 ≤ n →
        ∀ D : TriangleDAG (Fin (edgeCount n) → Bool) (Fin (edgeCount n) → Bool)
          (Fin (edgeCount n)),
          D.SolvesOn ExceedsAt (cocolorableSet n (n / c - 1)) (colorableSet n c) →
          ((n : ℝ) / (A * (c : ℝ) ^ 3 * Real.log (n : ℝ))) ^ (α * (c : ℝ)) ≤ (D.size : ℝ) := by
  obtain ⟨A₂, α₂, hA2_pos, hα2_pos, hT3⟩ :=
    theorem_3_clique_coloring_part2_dag (ε := 1 / 3) (by norm_num)
  let A : ℝ := max 32 (18 * A₂)
  refine ⟨A, α₂, by positivity, hα2_pos, ?_⟩
  intro c n hc hn D hD
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := log_nat_ge_half hn
  have hA32 : 32 ≤ A := le_max_left _ _
  have hA18 : 18 * A₂ ≤ A := le_max_right _ _
  set base : ℝ := (n : ℝ) / (A * (c : ℝ) ^ 3 * Real.log (n : ℝ))
  have hden_pos : 0 < A * (c : ℝ) ^ 3 * Real.log (n : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    positivity
  have hbase_nn : 0 ≤ base := div_nonneg (Nat.cast_nonneg n) hden_pos.le
  by_cases hbase_le1 : base ≤ 1
  · exact rpow_le_nat_of_base_le_one hbase_nn hbase_le1 (by positivity) D.size_pos
  push Not at hbase_le1
  have hn_gt : A * (c : ℝ) ^ 3 * Real.log (n : ℝ) < (n : ℝ) :=
    (one_lt_div hden_pos).mp hbase_le1
  have h16c3 : 16 * c ^ 3 < n := by
    have h1 : (16 : ℝ) * (c : ℝ) ^ 3 < (n : ℝ) := by
      have : (32 : ℝ) * (c : ℝ) ^ 3 * (1 / 2) ≤ A * (c : ℝ) ^ 3 * Real.log (n : ℝ) := by gcongr
      linarith
    exact_mod_cast h1
  -- Set `n' = n / c + 1`, `k = c + 2`, `r = c` in Lemma 22, then restrict `n' * c ≥ n` vertices.
  let n' : ℕ := n / c + 1
  let k : ℕ := c + 2
  have hn_le_n'c : n ≤ n' * c := by
    have := Nat.lt_div_mul_add (a := n) (b := c) (by omega)
    dsimp only [n']; nlinarith
  have hk_le_n' : k ≤ n' := by
    have hdiv : c + 1 ≤ n / c := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hc2 : c * c ≤ c ^ 3 := by nlinarith
      nlinarith
    dsimp only [k, n']; omega
  have hc_sub : n' - k + c = n / c - 1 := by dsimp only [n', k]; omega
  have hεk : (1 / 3 : ℝ) * (k : ℝ) ≤ (c : ℝ) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    dsimp only [k]; push_cast; linarith
  let R1 := lemma_22_clique_col_to_col_cocol (c := c) (r := c) (k := k) (n := n')
    le_rfl (by dsimp [k]; omega) hk_le_n' hc
  let R2 := col_cocol_restrict_vertices (c₁ := c) (c₂ := n' - k + c) hn_le_n'c
  let D_eq : TriangleDAG (Fin (edgeCount n) → Bool) (Fin (edgeCount n) → Bool)
      (Fin (edgeCount n)) := D
  have hD_eq : D_eq.SolvesOn ExceedsAt (cocolorableSet n (n' - k + c)) (colorableSet n c) := by
    rwa [hc_sub]
  let D' := (R1.trans R2).pullbackTriangleDAG D_eq
  have hD'sol := (R1.trans R2).solvesOn_pullbackTriangleDAG hD_eq
  have hL := hT3 hc (by dsimp [k]; omega) hk_le_n' hεk D' hD'sol
  rw [(R1.trans R2).size_pullbackTriangleDAG] at hL
  -- Compare bases: `n' ≥ n / c`, `k = c + 2 ≤ 3 * c`, `n' ≤ n + 1 ≤ n²`, so `log n' ≤ 2 log n`.
  have hn'_le_n2 : (n' : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hdiv_le : n / c ≤ n := Nat.div_le_self n c
    have h1 : n' ≤ n * n := by dsimp only [n']; nlinarith
    have hcast : (n' : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
    linarith [sq (n : ℝ)]
  have hlog_n'_le : Real.log (n' : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log (n' : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast (by dsimp [n']; omega : 0 < n')) hn'_le_n2
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_n'_pos : 0 < Real.log (n' : ℝ) :=
    Real.log_pos (by exact_mod_cast (by dsimp [n']; omega : 1 < n'))
  have hn'_ge : (n : ℝ) / (c : ℝ) ≤ (n' : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hc)]
    exact_mod_cast hn_le_n'c
  have hk_le_3c : (k : ℝ) ≤ 3 * (c : ℝ) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    dsimp only [k]; push_cast; linarith
  have hbase_le : base ≤ (n' : ℝ) / (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ)) := by
    have hden_le : (c : ℝ) * (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ)) ≤
        A * (c : ℝ) ^ 3 * Real.log (n : ℝ) := by
      calc (c : ℝ) * (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ))
          ≤ (c : ℝ) * (A₂ * (3 * (c : ℝ)) ^ 2 * (2 * Real.log (n : ℝ))) := by gcongr
        _ = (18 * A₂) * (c : ℝ) ^ 3 * Real.log (n : ℝ) := by ring
        _ ≤ A * (c : ℝ) ^ 3 * Real.log (n : ℝ) := by gcongr
    calc base = (n : ℝ) / (A * (c : ℝ) ^ 3 * Real.log (n : ℝ)) := rfl
      _ ≤ (n : ℝ) / ((c : ℝ) * (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ))) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hden_le
      _ = ((n : ℝ) / (c : ℝ)) / (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ)) := by rw [div_div]
      _ ≤ (n' : ℝ) / (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ)) :=
          div_le_div_of_nonneg_right hn'_ge (by positivity)
  have hexp_le : α₂ * (c : ℝ) ≤ α₂ * (k : ℝ) := by
    have : (c : ℝ) ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith
    gcongr
  calc base ^ (α₂ * (c : ℝ))
      ≤ base ^ (α₂ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hbase_le1.le hexp_le
    _ ≤ ((n' : ℝ) / (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ))) ^ (α₂ * (k : ℝ)) :=
        Real.rpow_le_rpow hbase_nn hbase_le (by positivity)
    _ ≤ (D.size : ℝ) := hL

/-- **Theorem 29 (Monotone Real Circuit form)**: Any monotone real circuit separating
`cocolorableSet n (n / c - 1)` from `colorableSet n c` has size at least
`(n / (A · c³ · log n)) ^ (α · c)`. -/
theorem theorem_29_col_cocol_general :
    ∃ (A α : ℝ), 0 < A ∧ 0 < α ∧
      ∀ {c n : ℕ}, 1 ≤ c → 2 ≤ n →
        ∀ C : MonotoneRealCircuit (edgeCount n),
          C.Separates (cocolorableSet n (n / c - 1)) (colorableSet n c) →
          ((n : ℝ) / (A * (c : ℝ) ^ 3 * Real.log (n : ℝ))) ^ (α * (c : ℝ)) ≤ (C.size : ℝ) := by
  obtain ⟨A, α, hA, hα, hdag⟩ := theorem_29_col_cocol_general_dag
  refine ⟨A, α, hA, hα, fun {c n} hc hn C hC ↦ ?_⟩
  have : NeZero (edgeCount n) := neZero_edgeCount hn
  simpa using hdag hc hn C.toTriangleDAG hC.toTriangleDAG

/-- **Theorem 6**: For any `ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`
and `1 ≤ c` with `c ≤ n ^ (1 / 3 - ε)`, every monotone real circuit separating
`cocolorableSet n (n / c - 1)` from `colorableSet n c` has size at least `n ^ (δ · c)`. -/
theorem theorem_6_col_cocol_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧
      ∀ {c n : ℕ}, N₀ ≤ n → 1 ≤ c → (c : ℝ) ≤ (n : ℝ) ^ ((1 / 3 : ℝ) - ε) →
        ∀ C : MonotoneRealCircuit (edgeCount n),
          C.Separates (cocolorableSet n (n / c - 1)) (colorableSet n c) →
          (n : ℝ) ^ (δ * (c : ℝ)) ≤ (C.size : ℝ) := by
  obtain ⟨A, α, hA_pos, hα_pos, hT29⟩ := theorem_29_col_cocol_general
  let t : ℝ := 3 * ε / 4
  have ht_pos : 0 < t := by positivity
  let δ : ℝ := α * (3 * ε / 2)
  have hδ_pos : 0 < δ := by positivity
  let N₀ : ℕ := max 2 (Nat.ceil ((A / t) ^ (1 / t)))
  refine ⟨δ, N₀, hδ_pos, ?_⟩
  intro c n hn hc hc_le C hC
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ t / t := by
    have h1 : Real.log ((n : ℝ) ^ t) ≤ (n : ℝ) ^ t := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos t)]
    rw [Real.log_rpow hn_pos] at h1
    exact (le_div_iff₀ ht_pos).mpr (by linarith)
  have hAt_le : A / t ≤ (n : ℝ) ^ t := by
    have hceil : (A / t) ^ (1 / t) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
    have h1 := Real.rpow_le_rpow (by positivity) hceil ht_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht_pos.ne', Real.rpow_one] at h1
    exact h1
  have hc3_le : (c : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - 3 * ε) := by
    have h1 : (c : ℝ) ^ (3 : ℕ) ≤ ((n : ℝ) ^ ((1 / 3 : ℝ) - ε)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg c) hc_le 3
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le] at h1
    convert h1 using 2; push_cast; ring
  have hden_le : A * (c : ℝ) ^ 3 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - 3 * ε / 2) := by
    calc A * (c : ℝ) ^ 3 * Real.log (n : ℝ)
        ≤ A * (n : ℝ) ^ (1 - 3 * ε) * ((n : ℝ) ^ t / t) := by gcongr
      _ = (A / t) * (n : ℝ) ^ t * (n : ℝ) ^ (1 - 3 * ε) := by ring
      _ ≤ (n : ℝ) ^ t * (n : ℝ) ^ t * (n : ℝ) ^ (1 - 3 * ε) := by gcongr
      _ = (n : ℝ) ^ (t + t + (1 - 3 * ε)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) ^ (1 - 3 * ε / 2) := by congr 1; dsimp [t]; ring
  have hden_pos : 0 < A * (c : ℝ) ^ 3 * Real.log (n : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (log_nat_ge_half hn2)
    positivity
  have hbase_ge : (n : ℝ) ^ (3 * ε / 2) ≤ (n : ℝ) / (A * (c : ℝ) ^ 3 * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hden_pos]
    calc (n : ℝ) ^ (3 * ε / 2) * (A * (c : ℝ) ^ 3 * Real.log (n : ℝ))
        ≤ (n : ℝ) ^ (3 * ε / 2) * (n : ℝ) ^ (1 - 3 * ε / 2) :=
          mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (3 * ε / 2 + (1 - 3 * ε / 2)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) := by ring_nf; exact Real.rpow_one _
  calc (n : ℝ) ^ (δ * (c : ℝ))
      = ((n : ℝ) ^ (3 * ε / 2)) ^ (α * (c : ℝ)) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; dsimp [δ]; ring
    _ ≤ ((n : ℝ) / (A * (c : ℝ) ^ 3 * Real.log (n : ℝ))) ^ (α * (c : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hbase_ge (by positivity)
    _ ≤ (C.size : ℝ) := hT29 hc hn2 C hC

/-- **Theorem 5 (Colouring-Cocolouring)**: There exists a universal constant `α > 0` such that
for every `q ≥ 2`, every monotone real circuit distinguishing `(q² + 1)`-vertex `q`-cocolourable
graphs from `q`-colourable graphs has size at least `2 ^ (α · (q / log q) ^ (1 / 2))`. -/
theorem theorem_5_col_cocol_balanced :
    ∃ α : ℝ, 0 < α ∧
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ C : MonotoneRealCircuit (edgeCount (q ^ 2 + 1)),
          C.Separates (cocolorableSet (q ^ 2 + 1) q) (colorableSet (q ^ 2 + 1) q) →
          (2 : ℝ) ^ (α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ)) ≤ (C.size : ℝ) := by
  obtain ⟨A₂, α₂, hA2_pos, hα2_pos, hT3⟩ :=
    theorem_3_clique_coloring_part2_dag (ε := 1 / 2) (by norm_num)
  let A₂' : ℝ := max 1 A₂
  have hA2'_ge1 : 1 ≤ A₂' := le_max_left _ _
  have hA2'_ge : A₂ ≤ A₂' := le_max_right _ _
  let η : ℝ := 1 / Real.sqrt (16 * A₂')
  have hη_pos : 0 < η := by positivity
  let Q₀ : ℕ := max 4 (Nat.ceil ((4 / η) ^ 4))
  let α : ℝ := min (α₂ * η) (1 / Real.sqrt (2 * (Q₀ : ℝ)))
  have hα_pos : 0 < α := by
    have hQ0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
    exact lt_min (by positivity) (by positivity)
  refine ⟨α, hα_pos, ?_⟩
  intro q hq C hC
  have : NeZero (edgeCount (q ^ 2 + 1)) := neZero_edgeCount (by nlinarith)
  have hlogq : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := log_nat_ge_half hq
  by_cases hq_small : q < Q₀
  · have hsz2 : 2 ≤ C.size := by
      by_contra hlt
      have hsz1 : C.size = 1 := by have := C.size_pos; omega
      let D := C.toTriangleDAG
      have hD : D.SolvesOn ExceedsAt (cocolorableSet (q ^ 2 + 1) q)
          (colorableSet (q ^ 2 + 1) q) := hC.toTriangleDAG
      let v₀ : Fin D.size := ⟨0, D.size_pos⟩
      have hv₀_leaf : D.isLeaf v₀ = true := by
        cases hl : D.isLeaf v₀ with
        | true => rfl
        | false =>
          have hlt0 := D.leftChild_lt v₀ hl
          dsimp only [v₀] at hlt0
          omega
      let e₀ := D.label v₀
      let x : Fin (edgeCount (q ^ 2 + 1)) → Bool := fun _ ↦ true
      let y : Fin (edgeCount (q ^ 2 + 1)) → Bool := fun i ↦ decide (i = e₀)
      have hx : x ∈ cocolorableSet (q ^ 2 + 1) q := by
        rw [mem_cocolorableSet]
        refine (SimpleGraph.Colorable.mono (show 1 ≤ q by omega))
          ⟨SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, Nat.one_pos⟩) fun {u v} hadj ↦ ?_⟩
        exact absurd ((graph_adj hadj.1).mpr rfl) hadj.2
      have hy : y ∈ colorableSet (q ^ 2 + 1) q := by
        rw [mem_colorableSet]
        refine (SimpleGraph.Colorable.mono hq)
          ⟨SimpleGraph.Coloring.mk (fun u ↦ if u = (edgeEndpoints e₀).1 then ⟨0, by omega⟩
            else ⟨1, by omega⟩) ?_⟩
        intro u v hadj
        have hbit : y (edgeEquiv (q ^ 2 + 1) (edge hadj.ne)) = true := (graph_adj hadj.ne).mp hadj
        have heq_idx : edgeEquiv (q ^ 2 + 1) (edge hadj.ne) = e₀ := of_decide_eq_true hbit
        have hsym : s(u, v) = s((edgeEndpoints e₀).1, (edgeEndpoints e₀).2) := by
          have h1 : edge hadj.ne = (edgeEquiv (q ^ 2 + 1)).symm e₀ := by
            rw [← heq_idx, Equiv.symm_apply_apply]
          exact (congrArg Subtype.val h1).trans (edgeEndpoints_spec e₀).1.symm
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [(edgeEndpoints_spec e₀).2.symm]
        · simp [(edgeEndpoints_spec e₀).2.symm]
      have hroot_eq : D.root = v₀ :=
        Fin.ext (by rw [TriangleDAG.val_root]; dsimp [D, v₀]; rw [C.size_toTriangleDAG]; omega)
      have hreg : (x, y) ∈ D.region v₀ := hroot_eq ▸ hD.1 ⟨hx, hy⟩
      have hEx := hD.2.2 v₀ hv₀_leaf (x, y) ⟨hreg, hx, hy⟩
      have hye₀ : y e₀ = false := hEx.2
      have : y e₀ = true := by simp [y]
      rw [hye₀] at this; cases this
    have hexp_le1 : α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 := by
      have h1 : (q : ℝ) / Real.log (q : ℝ) ≤ 2 * (Q₀ : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        have hqQ : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq_small.le
        nlinarith
      have hsqrt_le : ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * (Q₀ : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt h1
      have hα2 : α ≤ 1 / Real.sqrt (2 * (Q₀ : ℝ)) := min_le_right _ _
      have hQ0_pos : 0 < Real.sqrt (2 * (Q₀ : ℝ)) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * Q₀))
      calc α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (1 / Real.sqrt (2 * (Q₀ : ℝ))) * Real.sqrt (2 * (Q₀ : ℝ)) := by gcongr
        _ = 1 := by field_simp [hQ0_pos.ne']
    calc (2 : ℝ) ^ (α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
      _ = 2 := Real.rpow_one 2
      _ ≤ (C.size : ℝ) := by exact_mod_cast hsz2
  push Not at hq_small
  have hq4 : 4 ≤ q := le_trans (le_max_left _ _) hq_small
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hle : Real.log 4 ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq4)
    linarith [log_two_ge_half]
  have hlogq_le_2sqrt : Real.log (q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq_pos)
    rw [Real.log_sqrt hq_pos.le] at h1
    linarith
  set x : ℝ := η * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ)
  have hx_ge2 : 2 ≤ x := by
    have hq_ge : (4 / η) ^ 4 ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hq_small))
    have hq14 : 4 / η ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hdiv_ge : Real.sqrt (q : ℝ) / 2 ≤ (q : ℝ) / Real.log (q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
      nlinarith
    have hsqrt_div : (q : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 ≤
        ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc (q : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
          = Real.sqrt (Real.sqrt (q : ℝ)) / Real.sqrt 2 := by
              congr 1
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]
              norm_num
        _ = Real.sqrt (Real.sqrt (q : ℝ) / 2) := (Real.sqrt_div (Real.sqrt_nonneg _) 2).symm
        _ ≤ Real.sqrt ((q : ℝ) / Real.log (q : ℝ)) := Real.sqrt_le_sqrt hdiv_ge
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : (4 / η) / 2 ≤ ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) := by
      calc (4 / η) / 2 ≤ (q : ℝ) ^ (1 / 4 : ℝ) / 2 := by gcongr
        _ ≤ (q : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by gcongr
        _ ≤ ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) := hsqrt_div
    dsimp only [x]
    have := mul_le_mul_of_nonneg_left h2 hη_pos.le
    have hcancel : η * ((4 / η) / 2) = 2 := by field_simp [hη_pos.ne']; ring
    linarith
  let c : ℕ := Nat.floor x
  have hc_ge : x / 2 ≤ (c : ℝ) := half_le_floor_of_one_le (by linarith)
  have hc_le : (c : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hc1 : 1 ≤ c := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
  have h16A2_c2 : 16 * A₂' * (c : ℝ) ^ 2 * Real.log (q : ℝ) ≤ (q : ℝ) := by
    have h1 : (c : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg c) hc_le 2
    have hx2 : x ^ 2 = (1 / (16 * A₂')) * ((q : ℝ) / Real.log (q : ℝ)) := by
      dsimp only [x, η]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hx2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 16 * A₂' * Real.log (q : ℝ) by positivity)
    have hcancel : 16 * A₂' * Real.log (q : ℝ) * (1 / (16 * A₂') * ((q : ℝ) / Real.log (q : ℝ))) =
        (q : ℝ) := by
      field_simp [(show (0 : ℝ) < A₂' by positivity).ne', (show Real.log (q : ℝ) ≠ 0 by linarith)]
    linarith
  have hc2_le_q : c ^ 2 ≤ q := by
    have h1 : (c : ℝ) ^ 2 ≤ (q : ℝ) := by
      have : (1 : ℝ) * (c : ℝ) ^ 2 * 1 ≤ 16 * A₂' * (c : ℝ) ^ 2 * Real.log (q : ℝ) := by
        have h16 : (1 : ℝ) ≤ 16 * A₂' := by linarith
        gcongr
      linarith
    exact_mod_cast h1
  have hc_le_q : c ≤ q := le_trans (by nlinarith : c ≤ c ^ 2) hc2_le_q
  -- Chain: Lemma 22 (`k = 2c, r = c, n' = q + c`) → Lemma 23 (`ℓ₁ = q / c, ℓ₂ = 1`) →
  -- `col_cocol_mono` → `col_cocol_restrict_vertices` (`q² + 1 ≤ ℓ₁ * ((q + c) * c)`).
  let n' : ℕ := q + c
  let k : ℕ := 2 * c
  let ℓ₁ : ℕ := q / c
  have hℓ₁_ge1 : 1 ≤ ℓ₁ := Nat.div_pos hc_le_q hc1
  have hℓ₁c_le : ℓ₁ * c ≤ q := Nat.div_mul_le_self q c
  have hverts_ge : q ^ 2 + 1 ≤ ℓ₁ * 1 * (n' * c) := by
    have hmod : q < ℓ₁ * c + c := by
      have := Nat.lt_div_mul_add (a := q) (b := c) hc1; dsimp only [ℓ₁]; nlinarith
    have hlb : q - c + 1 ≤ ℓ₁ * c := by omega
    have hmul : (q - c + 1) * (q + c) ≤ (ℓ₁ * c) * (q + c) := Nat.mul_le_mul_right _ hlb
    have hident : q ^ 2 + 1 ≤ (q - c + 1) * (q + c) := by
      have hz : ((q : ℤ) - (c : ℤ) + 1) * ((q : ℤ) + (c : ℤ)) =
          (q : ℤ) ^ 2 + (q : ℤ) - (c : ℤ) ^ 2 + (c : ℤ) := by ring
      have hc2z : (c : ℤ) ^ 2 ≤ (q : ℤ) := by exact_mod_cast hc2_le_q
      have hcz : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc1
      have hsubz : ((q - c + 1 : ℕ) : ℤ) = (q : ℤ) - (c : ℤ) + 1 := by omega
      have hge_z : ((q ^ 2 + 1 : ℕ) : ℤ) ≤ ((q - c + 1 : ℕ) : ℤ) * ((q + c : ℕ) : ℤ) := by
        rw [hsubz]; push_cast; nlinarith
      exact_mod_cast hge_z
    calc q ^ 2 + 1 ≤ (q - c + 1) * (q + c) := hident
      _ ≤ (ℓ₁ * c) * (q + c) := hmul
      _ = ℓ₁ * 1 * (n' * c) := by dsimp only [n']; ring
  have hsub_eq : n' - k + c = q := by dsimp only [n', k]; omega
  let R1 := lemma_22_clique_col_to_col_cocol (c := c) (r := c) (k := k) (n := n')
    le_rfl (by dsimp [k]; omega) (by dsimp [k, n']; omega) hc1
  let R2 := lemma_23_col_cocol_scaling (c₁ := c) (c₂ := n' - k + c) (ℓ₁ := ℓ₁) (ℓ₂ := 1)
    (n := n' * c) hℓ₁_ge1 le_rfl (by dsimp [n']; nlinarith)
  let R3 := col_cocol_mono (c₁ := ℓ₁ * c) (c₁' := q)
    (c₂ := 1 * (n' - k + c)) (c₂' := q) (n := ℓ₁ * 1 * (n' * c)) hℓ₁c_le (by omega)
  let R4 := col_cocol_restrict_vertices (c₁ := q) (c₂ := q) hverts_ge
  let R := ((R1.trans R2).trans R3).trans R4
  let D' := R.pullbackTriangleDAG C.toTriangleDAG
  have hD'sol := R.solvesOn_pullbackTriangleDAG hC.toTriangleDAG
  have hεk : (1 / 2 : ℝ) * (k : ℝ) ≤ (c : ℝ) := by dsimp [k]; push_cast; linarith
  have hL := hT3 hc1 (by dsimp [k]; omega) (by dsimp [k, n']; omega) hεk D' hD'sol
  rw [R.size_pullbackTriangleDAG, C.size_toTriangleDAG] at hL
  -- Show base `n' / (A₂ * k² * log n') ≥ 2`.
  have hlog_n'_le : Real.log (n' : ℝ) ≤ 2 * Real.log (q : ℝ) := by
    have hn'_le_q2 : (n' : ℝ) ≤ (q : ℝ) ^ 2 := by
      have : q + c ≤ q * q := by nlinarith
      have hcast : ((q + c : ℕ) : ℝ) ≤ (q : ℝ) * (q : ℝ) := by exact_mod_cast this
      dsimp only [n']; linarith [sq (q : ℝ)]
    calc Real.log (n' : ℝ) ≤ Real.log ((q : ℝ) ^ 2) :=
          Real.log_le_log (by exact_mod_cast (by dsimp [n']; omega : 0 < n')) hn'_le_q2
      _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have hbase_ge2 : (2 : ℝ) ≤ (n' : ℝ) / (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ)) := by
    have hlog_n'_pos : 0 < Real.log (n' : ℝ) :=
      lt_of_lt_of_le (by norm_num) (log_nat_ge_half (by dsimp [n']; omega))
    rw [le_div_iff₀ (by positivity)]
    have hk_eq : (k : ℝ) = 2 * (c : ℝ) := by dsimp [k]; push_cast; ring
    have hq_le_n' : (q : ℝ) ≤ (n' : ℝ) := by
      dsimp [n']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) c]
    calc 2 * (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ))
        = 8 * A₂ * (c : ℝ) ^ 2 * Real.log (n' : ℝ) := by rw [hk_eq]; ring
      _ ≤ 8 * A₂' * (c : ℝ) ^ 2 * (2 * Real.log (q : ℝ)) := by gcongr
      _ = 16 * A₂' * (c : ℝ) ^ 2 * Real.log (q : ℝ) := by ring
      _ ≤ (q : ℝ) := h16A2_c2
      _ ≤ (n' : ℝ) := hq_le_n'
  have hexp_ge : α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) ≤ α₂ * (k : ℝ) := by
    have hα1 : α ≤ α₂ * η := min_le_left _ _
    have hk_eq : (k : ℝ) = 2 * (c : ℝ) := by dsimp [k]; push_cast; ring
    calc α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (α₂ * η) * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = α₂ * x := by dsimp only [x]; ring
      _ ≤ α₂ * (2 * (c : ℝ)) := by nlinarith
      _ = α₂ * (k : ℝ) := by rw [hk_eq]
  calc (2 : ℝ) ^ (α * ((q : ℝ) / Real.log (q : ℝ)) ^ (1 / 2 : ℝ))
      ≤ (2 : ℝ) ^ (α₂ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    _ ≤ ((n' : ℝ) / (A₂ * (k : ℝ) ^ 2 * Real.log (n' : ℝ))) ^ (α₂ * (k : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) hbase_ge2 (by positivity)
    _ ≤ (C.size : ℝ) := hL

/-! ### 4. Theorem 8: Cutting Planes Lower Bound for `bitPHP_N^{N+1}` -/

/-- Relabel a `SemanticCPRefutation Γ` along a variable equivalence `e : V ≃ W`, preserving size. -/
private noncomputable def SemanticCPRefutation.relabel {V W : Type*} {Γ : Set (Ineq V)}
    (R : SemanticCPRefutation Γ) (e : V ≃ W) :
    SemanticCPRefutation (Ineq.relabel e '' Γ) where
  size := R.size
  size_pos := R.size_pos
  line j := (R.line j).relabel e
  last_contra := by rw [R.last_contra, Ineq.relabel_contra]
  valid j := by
    rcases R.valid j with h1 | h2 | ⟨i₁, i₂, hi1, hi2, hsem⟩
    · exact Or.inl ⟨R.line j, h1, rfl⟩
    · right; left; intro σ
      exact (Ineq.holds_relabel _ _ _).mpr (h2 (σ ∘ e))
    · right; right; refine ⟨i₁, i₂, hi1, hi2, fun σ h1 h2 ↦ ?_⟩
      exact (Ineq.holds_relabel _ _ _).mpr
        (hsem (σ ∘ e) ((Ineq.holds_relabel _ _ _).mp h1)
          ((Ineq.holds_relabel _ _ _).mp h2))

private lemma SemanticCPRefutation.size_cast_b {n b b' : ℕ} (h : b = b')
    (R : SemanticCPRefutation (bitPHPCNF n b).toIneqs) :
    (h ▸ R : SemanticCPRefutation (bitPHPCNF n b').toIneqs).size = R.size := by
  subst h; rfl

/-- **Theorem 8 (Semantic Cutting Planes)**: There exists a universal constant `α > 0` such that
for every `b ≥ 1` (writing `N = 2 ^ b`), every `SemanticCPRefutation` of
`(bitPHPCNF (N + 1) b).toIneqs` has size at least `2 ^ (α · (N / log N) ^ (1 / 3))`. -/
theorem theorem_8_bitphp_cutting_planes :
    ∃ α : ℝ, 0 < α ∧
      ∀ {b : ℕ}, 1 ≤ b →
        ∀ R : SemanticCPRefutation (bitPHPCNF (2 ^ b + 1) b).toIneqs,
          (2 : ℝ) ^ (α * (((2 ^ b : ℕ) : ℝ) / Real.log ((2 ^ b : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) ≤
            (R.size : ℝ) := by
  obtain ⟨A₂₉, α₂₉, hA29_pos, hα29_pos, hT29⟩ := theorem_29_col_cocol_general_dag
  let A : ℝ := max 1 A₂₉
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_ge : A₂₉ ≤ A := le_max_right _ _
  let α : ℝ := min (α₂₉ / (4 * (16 * A) ^ (1 / 3 : ℝ))) (1 / (1024 * A) ^ (1 / 3 : ℝ))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  refine ⟨α, hα_pos, ?_⟩
  intro b hb R
  let N : ℕ := 2 ^ b
  change (2 : ℝ) ^ (α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ)) ≤ (R.size : ℝ)
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    simpa [N] using this
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := log_nat_ge_half hN2
  have hlog_ratio : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : N + 1 ≤ N * N := by nlinarith
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast this
      linarith [sq (N : ℝ)]
    calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hN1_le
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hR_ge2 : 2 ≤ R.size := by
    by_contra hlt
    have hsz1 : R.size = 1 := by have := R.size_pos; omega
    let j₀ : Fin R.size := ⟨0, R.size_pos⟩
    have hj₀ : R.line j₀ = Ineq.contra := by
      have := R.last_contra
      have heq : (⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩ : Fin R.size) = j₀ :=
        Fin.ext (by dsimp [j₀]; omega)
      rwa [heq] at this
    rcases R.valid j₀ with hmem | htaut | ⟨i₁, _, hi1, _, _⟩
    · obtain ⟨c, hcCNF, hceq⟩ := hmem
      obtain ⟨i, i', h, _, rfl⟩ := mem_bitPHPCNF_iff.mp hcCNF
      let σ : Fin (N + 1) × Fin b → Bool := fun p ↦ !h p.2
      have hsat : (bitPHPClause i i' h).eval σ = true := by
        by_contra hf
        have hfalse : (bitPHPClause i i' h).eval σ = false := Bool.eq_false_iff.mpr hf
        have hrow := ((eval_bitPHPClause_eq_false_iff σ i i' h).mp hfalse).1 ⟨0, hb⟩
        simp [σ] at hrow
      have hholds := (Clause.holds_toIneq_iff _ _).mpr hsat
      rw [hceq] at hholds
      exact Ineq.not_holds_contra σ (hj₀ ▸ hholds)
    · exact Ineq.not_holds_contra (fun _ ↦ false) (hj₀ ▸ htaut _)
    · simp [j₀] at hi1
  set t : ℝ := ((N : ℝ) / (8 * A * Real.log ((N + 1 : ℕ) : ℝ))) ^ (1 / 3 : ℝ)
  have hlogN1_pos : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num) (log_nat_ge_half (by omega))
  have ht_ge_scaled : ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ) / (16 * A) ^ (1 / 3 : ℝ) ≤ t := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_div]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) ?_
    calc 8 * A * Real.log ((N + 1 : ℕ) : ℝ)
        ≤ 8 * A * (2 * Real.log (N : ℝ)) := by gcongr
      _ = Real.log (N : ℝ) * (16 * A) := by ring
  by_cases ht_small : t < 4
  · have hbound : ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (1024 * A) ^ (1 / 3 : ℝ) := by
      have h1 : ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤ 4 * (16 * A) ^ (1 / 3 : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (16 * A) ^ (1 / 3 : ℝ))).mp
          (ht_ge_scaled.trans ht_small.le)
        linarith
      have h4eq : (4 : ℝ) * (16 * A) ^ (1 / 3 : ℝ) = (1024 * A) ^ (1 / 3 : ℝ) := by
        have h4 : (4 : ℝ) = (64 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h4, ← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1; ring
      linarith
    have hexp_le1 : α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 := by
      have hα2 : α ≤ 1 / (1024 * A) ^ (1 / 3 : ℝ) := min_le_right _ _
      calc α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ)
          ≤ (1 / (1024 * A) ^ (1 / 3 : ℝ)) * (1024 * A) ^ (1 / 3 : ℝ) := by gcongr
        _ = 1 := by field_simp [(show (0 : ℝ) < (1024 * A) ^ (1 / 3 : ℝ) by positivity).ne']
    calc (2 : ℝ) ^ (α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ))
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1
      _ = 2 := Real.rpow_one 2
      _ ≤ (R.size : ℝ) := by exact_mod_cast hR_ge2
  · push Not at ht_small
    let m : ℕ := Nat.floor t
    have hm4 : 4 ≤ m := Nat.le_floor (by exact_mod_cast ht_small)
    let b₂ : ℕ := Nat.log 2 m
    have hb₂_ge1 : 1 ≤ b₂ := by
      have : 2 ≤ m := by omega
      exact Nat.log_pos (by omega) this
    have hc_le_m : 2 ^ b₂ ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hm_lt_2c : m < 2 ^ (b₂ + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have hb₂_lt_b : b₂ < b := by
      have h1 : ((2 ^ b₂ : ℕ) : ℝ) ≤ t :=
        (Nat.cast_le.mpr hc_le_m).trans (Nat.floor_le (by positivity))
      have h3 : ((2 ^ b₂ : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) / (8 * A * Real.log ((N + 1 : ℕ) : ℝ)) := by
        have hpow := pow_le_pow_left₀ (by positivity) h1 3
        have ht3 : t ^ 3 = (N : ℝ) / (8 * A * Real.log ((N + 1 : ℕ) : ℝ)) := by
          dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        exact hpow.trans_eq ht3
      have hlogN1 : (1 / 2 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := log_nat_ge_half (by omega)
      have hden_ge4 : (4 : ℝ) ≤ 8 * A * Real.log ((N + 1 : ℕ) : ℝ) := by nlinarith
      have hltN : ((2 ^ b₂ : ℕ) : ℝ) < (N : ℝ) := by
        have h2b2_ge1 : (1 : ℝ) ≤ ((2 ^ b₂ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have h1' : ((2 ^ b₂ : ℕ) : ℝ) ≤ ((2 ^ b₂ : ℕ) : ℝ) ^ 3 := by
          calc ((2 ^ b₂ : ℕ) : ℝ) = ((2 ^ b₂ : ℕ) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ ((2 ^ b₂ : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ h2b2_ge1 (by omega)
        have hdiv : (N : ℝ) / (8 * A * Real.log ((N + 1 : ℕ) : ℝ)) < (N : ℝ) :=
          div_lt_self (by exact_mod_cast (by omega : 0 < N)) (by linarith)
        linarith
      have hlt_nat : 2 ^ b₂ < 2 ^ b := by exact_mod_cast hltN
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_nat
    let b₁ : ℕ := b - b₂
    have hb_eq : b₁ + b₂ = b := Nat.sub_add_cancel hb₂_lt_b.le
    let R' : SemanticCPRefutation (bitPHPCNF (N + 1) (b₁ + b₂)).toIneqs := hb_eq ▸ R
    let R_rel := R'.relabel (bitPHPVarEquiv (N + 1) b₁ b₂)
    let D_cp := R_rel.toTriangleDAG
    have hD_cp_sol := R_rel.solves_toTriangleDAG
    let red1 := col_cocol_to_bitphp_ineqs (n := N + 1) (b₁ := b₁) (b₂ := b₂) (by omega)
    have hdiv_le : (N + 1) / 2 ^ b₂ - 1 ≤ 2 ^ b₁ := by
      have hN_eq : N = 2 ^ b₁ * 2 ^ b₂ := by
        dsimp only [N]; rw [← hb_eq, pow_add]
      have hdiv_eq : (N + 1) / 2 ^ b₂ = 2 ^ b₁ := by
        rw [hN_eq, Nat.mul_comm (2 ^ b₁) (2 ^ b₂), Nat.mul_add_div (by positivity : 0 < 2 ^ b₂)]
        have h2ge2 : 2 ≤ 2 ^ b₂ := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hb₂_ge1; simpa using this
        have : 1 / 2 ^ b₂ = 0 := Nat.div_eq_of_lt (by omega)
        omega
      rw [hdiv_eq]
      exact Nat.sub_le _ _
    let red0 := col_cocol_mono (c₁ := 2 ^ b₂) (c₁' := 2 ^ b₂)
      (c₂ := (N + 1) / 2 ^ b₂ - 1) (c₂' := 2 ^ b₁) (n := N + 1) le_rfl hdiv_le
    let D_col := (red0.trans red1).pullbackTriangleDAG D_cp
    have hD_col_sol := (red0.trans red1).solvesOn_pullbackTriangleDAG hD_cp_sol
    have hD_col_sz : D_col.size = R.size := by
      rw [(red0.trans red1).size_pullbackTriangleDAG]
      change R_rel.size = R.size
      exact SemanticCPRefutation.size_cast_b hb_eq.symm R
    have hL := hT29 (c := 2 ^ b₂) (n := N + 1) Nat.one_le_two_pow (by omega) D_col hD_col_sol
    rw [hD_col_sz] at hL
    have hc_le_t : ((2 ^ b₂ : ℕ) : ℝ) ≤ t :=
      (Nat.cast_le.mpr hc_le_m).trans (Nat.floor_le (by positivity))
    have ht_le_4c : t ≤ 4 * ((2 ^ b₂ : ℕ) : ℝ) := by
      have hm_ge : t / 2 ≤ (m : ℝ) := half_le_floor_of_one_le (by linarith)
      have hm_le : (m : ℝ) ≤ 2 * ((2 ^ b₂ : ℕ) : ℝ) := by
        have : m ≤ 2 * 2 ^ b₂ := by rw [pow_succ'] at hm_lt_2c; omega
        exact_mod_cast this
      linarith
    have hbase_ge2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) /
        (A₂₉ * ((2 ^ b₂ : ℕ) : ℝ) ^ 3 * Real.log ((N + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hc3 : ((2 ^ b₂ : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) / (8 * A * Real.log ((N + 1 : ℕ) : ℝ)) := by
        have hpow := pow_le_pow_left₀ (by positivity) hc_le_t 3
        have ht3 : t ^ 3 = (N : ℝ) / (8 * A * Real.log ((N + 1 : ℕ) : ℝ)) := by
          dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        exact hpow.trans_eq ht3
      have hmul : 8 * A * Real.log ((N + 1 : ℕ) : ℝ) * ((2 ^ b₂ : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) := by
        have := (le_div_iff₀ (by positivity : 0 < 8 * A * Real.log ((N + 1 : ℕ) : ℝ))).mp hc3
        linarith
      have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      have hA_mul : 2 * (A₂₉ * ((2 ^ b₂ : ℕ) : ℝ) ^ 3 * Real.log ((N + 1 : ℕ) : ℝ)) ≤
          8 * A * Real.log ((N + 1 : ℕ) : ℝ) * ((2 ^ b₂ : ℕ) : ℝ) ^ 3 := by
        have : 2 * A₂₉ ≤ 8 * A := by linarith
        nlinarith [mul_nonneg hlogN1_pos.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ b₂)) 3)]
      linarith
    have hexp_ge : α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤
        α₂₉ * ((2 ^ b₂ : ℕ) : ℝ) := by
      have hα1 : α ≤ α₂₉ / (4 * (16 * A) ^ (1 / 3 : ℝ)) := min_le_left _ _
      have h16_pos : (0 : ℝ) < (16 * A) ^ (1 / 3 : ℝ) := by positivity
      have hN_le : ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤
          4 * (16 * A) ^ (1 / 3 : ℝ) * ((2 ^ b₂ : ℕ) : ℝ) := by
        have h1 := (div_le_iff₀ h16_pos).mp (ht_ge_scaled.trans ht_le_4c)
        linarith
      calc α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ)
          ≤ (α₂₉ / (4 * (16 * A) ^ (1 / 3 : ℝ))) *
              (4 * (16 * A) ^ (1 / 3 : ℝ) * ((2 ^ b₂ : ℕ) : ℝ)) := by gcongr
        _ = α₂₉ * ((2 ^ b₂ : ℕ) : ℝ) := by field_simp [h16_pos.ne']
    calc (2 : ℝ) ^ (α * ((N : ℝ) / Real.log (N : ℝ)) ^ (1 / 3 : ℝ))
        ≤ (2 : ℝ) ^ (α₂₉ * ((2 ^ b₂ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      _ ≤ (((N + 1 : ℕ) : ℝ) /
            (A₂₉ * ((2 ^ b₂ : ℕ) : ℝ) ^ 3 * Real.log ((N + 1 : ℕ) : ℝ))) ^
            (α₂₉ * ((2 ^ b₂ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hbase_ge2 (by positivity)
      _ ≤ (R.size : ℝ) := hL

/-- **Theorem 8 (Syntactic Cutting Planes)**: Every syntactic `Cslib.Logic.PL.CuttingPlanes`
refutation of `bitPHPCNF (2 ^ b + 1) b` (`b ≥ 1`) has size at least
`2 ^ (α · (2 ^ b / log (2 ^ b)) ^ (1 / 3))`. -/
theorem theorem_8_bitphp_cutting_planes_syntactic :
    ∃ α : ℝ, 0 < α ∧
      ∀ {b s : ℕ}, 1 ≤ b →
        CuttingPlanes.RefutableInSize (bitPHPCNF (2 ^ b + 1) b).toIneqs s →
        (2 : ℝ) ^ (α * (((2 ^ b : ℕ) : ℝ) / Real.log ((2 ^ b : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) ≤
          (s : ℝ) := by
  obtain ⟨α, hα, hsem⟩ := theorem_8_bitphp_cutting_planes
  refine ⟨α, hα, fun hb ⟨ls, hproof, hcontra, hlen⟩ ↦ ?_⟩
  obtain ⟨R, hRle⟩ := cuttingPlanesIsProofToSemantic hproof hcontra
  exact (hsem hb R).trans (by exact_mod_cast hRle.trans hlen)

/-! ### 5. Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-vacuity witness: there exists a non-degenerate `(3, 2, 2, 1, 2)`-bipartite expander whose
`cPHPSearch` width is strictly positive (`≥ 1`), together with a non-trivial `MonotoneRealCircuit`
separating `hasCliqueSet 4 4` from `colorableSet 4 2`. -/
theorem nonvacuity_witness_expander_and_circuit :
    (∃ G : BipartiteAdjGraph 3 2 2, G.IsExpander 1 2 ∧ 1 ≤ relWidth (cPHPSearch G)) ∧
    (∃ C : MonotoneRealCircuit (edgeCount 4),
      C.Separates (hasCliqueSet 4 4) (colorableSet 4 2)) := by
  constructor
  · let G : BipartiteAdjGraph 3 2 2 := ⟨fun _ i ↦ i⟩
    have hExp : G.IsExpander 1 2 := by
      intro S hS
      by_cases hS0 : S = ∅
      · subst hS0; simp
      · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        have hScard : S.card = 1 := by have := Finset.card_pos.mpr ⟨p, hp⟩; omega
        have hN : G.neighborhood S = Finset.univ := by
          ext j
          simp only [BipartiteAdjGraph.mem_neighborhood, Finset.mem_univ, iff_true]
          exact ⟨p, hp, j, rfl⟩
        rw [hN, Finset.card_univ, Fintype.card_fin, hScard]
        norm_num
    obtain ⟨hw_lo, _⟩ := theorem_28_cphp_width_bounds G (by omega) (by omega) hExp
    have hw1 : 1 ≤ relWidth (cPHPSearch G) := by
      have : (0 : ℝ) < (relWidth (cPHPSearch G) : ℝ) := by linarith
      have : 0 < relWidth (cPHPSearch G) := by exact_mod_cast this
      omega
    exact ⟨G, hExp, hw1⟩
  · have hec : edgeCount 4 = 6 := by rw [edgeCount_eq_choose]; decide
    let e0 : Fin (edgeCount 4) := ⟨0, by omega⟩
    let e1 : Fin (edgeCount 4) := ⟨1, by omega⟩
    let e2 : Fin (edgeCount 4) := ⟨2, by omega⟩
    let e3 : Fin (edgeCount 4) := ⟨3, by omega⟩
    let e4 : Fin (edgeCount 4) := ⟨4, by omega⟩
    let e5 : Fin (edgeCount 4) := ⟨5, by omega⟩
    let C : MonotoneRealCircuit (edgeCount 4) :=
      { size := 11
        size_pos := by omega
        gate := fun v ↦
          match v with
          | ⟨0, _⟩ => .input e0
          | ⟨1, _⟩ => .input e1
          | ⟨2, _⟩ => .input e2
          | ⟨3, _⟩ => .input e3
          | ⟨4, _⟩ => .input e4
          | ⟨5, _⟩ => .input e5
          | ⟨6, _⟩ => .bin ⟨0, show 0 < 6 by decide⟩ ⟨1, show 1 < 6 by decide⟩ min
              (fun _ _ _ _ h1 h2 ↦ min_le_min h1 h2)
          | ⟨7, _⟩ => .bin ⟨2, show 2 < 7 by decide⟩ ⟨3, show 3 < 7 by decide⟩ min
              (fun _ _ _ _ h1 h2 ↦ min_le_min h1 h2)
          | ⟨8, _⟩ => .bin ⟨4, show 4 < 8 by decide⟩ ⟨5, show 5 < 8 by decide⟩ min
              (fun _ _ _ _ h1 h2 ↦ min_le_min h1 h2)
          | ⟨9, _⟩ => .bin ⟨6, show 6 < 9 by decide⟩ ⟨7, show 7 < 9 by decide⟩ min
              (fun _ _ _ _ h1 h2 ↦ min_le_min h1 h2)
          | ⟨10, _⟩ => .bin ⟨9, show 9 < 10 by decide⟩ ⟨8, show 8 < 10 by decide⟩ min
              (fun _ _ _ _ h1 h2 ↦ min_le_min h1 h2) }
    have hEval : ∀ x : Fin (edgeCount 4) → Bool,
        C.eval x = min (min (min (if x e0 then 1 else 0) (if x e1 then 1 else 0))
          (min (if x e2 then 1 else 0) (if x e3 then 1 else 0)))
          (min (if x e4 then 1 else 0) (if x e5 then 1 else 0)) := by
      intro x
      change C.evalNode ⟨10, show 10 < 11 by decide⟩ x = _
      have he0 : C.evalNode ⟨0, show 0 < 11 by decide⟩ x = if x e0 then 1 else 0 :=
        C.evalNode_of_input rfl x
      have he1 : C.evalNode ⟨1, show 1 < 11 by decide⟩ x = if x e1 then 1 else 0 :=
        C.evalNode_of_input rfl x
      have he2 : C.evalNode ⟨2, show 2 < 11 by decide⟩ x = if x e2 then 1 else 0 :=
        C.evalNode_of_input rfl x
      have he3 : C.evalNode ⟨3, show 3 < 11 by decide⟩ x = if x e3 then 1 else 0 :=
        C.evalNode_of_input rfl x
      have he4 : C.evalNode ⟨4, show 4 < 11 by decide⟩ x = if x e4 then 1 else 0 :=
        C.evalNode_of_input rfl x
      have he5 : C.evalNode ⟨5, show 5 < 11 by decide⟩ x = if x e5 then 1 else 0 :=
        C.evalNode_of_input rfl x
      have he6 : C.evalNode ⟨6, show 6 < 11 by decide⟩ x =
          min (C.evalNode ⟨0, show 0 < 11 by decide⟩ x)
            (C.evalNode ⟨1, show 1 < 11 by decide⟩ x) :=
        C.evalNode_of_bin (l := ⟨0, show 0 < 6 by decide⟩) (r := ⟨1, show 1 < 6 by decide⟩)
          (op := min) rfl x
      have he7 : C.evalNode ⟨7, show 7 < 11 by decide⟩ x =
          min (C.evalNode ⟨2, show 2 < 11 by decide⟩ x)
            (C.evalNode ⟨3, show 3 < 11 by decide⟩ x) :=
        C.evalNode_of_bin (l := ⟨2, show 2 < 7 by decide⟩) (r := ⟨3, show 3 < 7 by decide⟩)
          (op := min) rfl x
      have he8 : C.evalNode ⟨8, show 8 < 11 by decide⟩ x =
          min (C.evalNode ⟨4, show 4 < 11 by decide⟩ x)
            (C.evalNode ⟨5, show 5 < 11 by decide⟩ x) :=
        C.evalNode_of_bin (l := ⟨4, show 4 < 8 by decide⟩) (r := ⟨5, show 5 < 8 by decide⟩)
          (op := min) rfl x
      have he9 : C.evalNode ⟨9, show 9 < 11 by decide⟩ x =
          min (C.evalNode ⟨6, show 6 < 11 by decide⟩ x)
            (C.evalNode ⟨7, show 7 < 11 by decide⟩ x) :=
        C.evalNode_of_bin (l := ⟨6, show 6 < 9 by decide⟩) (r := ⟨7, show 7 < 9 by decide⟩)
          (op := min) rfl x
      have he10 : C.evalNode ⟨10, show 10 < 11 by decide⟩ x =
          min (C.evalNode ⟨9, show 9 < 11 by decide⟩ x)
            (C.evalNode ⟨8, show 8 < 11 by decide⟩ x) :=
        C.evalNode_of_bin (l := ⟨9, show 9 < 10 by decide⟩) (r := ⟨8, show 8 < 10 by decide⟩)
          (op := min) rfl x
      rw [he10, he9, he8, he7, he6, he5, he4, he3, he2, he1, he0]
    refine ⟨C, ?_, ?_⟩
    · intro x ⟨S, hScliq, hScard⟩
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
      have hall : ∀ i : Fin (edgeCount 4), x i = true := by
        intro i
        have hspec := edgeEndpoints_spec i
        exact (adj_iff_bit_of_edgeEndpoints x i).mp
          (hScliq (hS_univ ▸ Finset.mem_univ _) (hS_univ ▸ Finset.mem_univ _) hspec.2)
      rw [hEval, hall e0, hall e1, hall e2, hall e3, hall e4, hall e5]
      norm_num
    · intro y ⟨χ⟩
      have hlt : Fintype.card (Fin 2) < Fintype.card (Fin 4) := by simp
      obtain ⟨u, v, huv, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt χ hlt
      have hnadj : ¬ (graph y).Adj u v := fun h ↦ χ.valid h hcol
      have hfalse : y (edgeEquiv 4 (edge huv)) = false := by
        cases hyb : y (edgeEquiv 4 (edge huv)) with
        | false => rfl
        | true => exact absurd ((graph_adj huv).mpr hyb) hnadj
      set i₀ := edgeEquiv 4 (edge huv)
      have hi₀_mem : i₀ = e0 ∨ i₀ = e1 ∨ i₀ = e2 ∨ i₀ = e3 ∨ i₀ = e4 ∨ i₀ = e5 := by
        have hlt6 : i₀.val < 6 := by omega
        have : i₀.val = 0 ∨ i₀.val = 1 ∨ i₀.val = 2 ∨ i₀.val = 3 ∨ i₀.val = 4 ∨ i₀.val = 5 := by
          omega
        rcases this with h | h | h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; left; exact Fin.ext h
        · right; right; right; right; left; exact Fin.ext h
        · right; right; right; right; right; exact Fin.ext h
      have h01 : ∀ i : Fin (edgeCount 4), (0 : ℝ) ≤ if y i then 1 else 0 := fun i ↦ by
        cases y i <;> norm_num
      have hmin_le0 : ∀ a b c d e f : ℝ,
          (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0) →
          min (min (min a b) (min c d)) (min e f) ≤ 0 := by
        intro a b c d e f h0
        simp only [min_le_iff]
        rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl
        · left; left; left; exact le_rfl
        · left; left; right; exact le_rfl
        · left; right; left; exact le_rfl
        · left; right; right; exact le_rfl
        · right; left; exact le_rfl
        · right; right; exact le_rfl
      rw [hEval]
      refine le_antisymm (hmin_le0 _ _ _ _ _ _ ?_)
        (le_min (le_min (le_min (h01 e0) (h01 e1)) (le_min (h01 e2) (h01 e3)))
          (le_min (h01 e4) (h01 e5)))
      rcases hi₀_mem with h | h | h | h | h | h
      · left; rw [← h, hfalse]; rfl
      · right; left; rw [← h, hfalse]; rfl
      · right; right; left; rw [← h, hfalse]; rfl
      · right; right; right; left; rw [← h, hfalse]; rfl
      · right; right; right; right; left; rw [← h, hfalse]; rfl
      · right; right; right; right; right; rw [← h, hfalse]; rfl

end Papers.lipics_ccc_2025_36
