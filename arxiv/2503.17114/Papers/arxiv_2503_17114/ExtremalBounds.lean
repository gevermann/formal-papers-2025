module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_17114.CrownBound3
public import Papers.arxiv_2503_17114.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_17114.HypergraphColorings

/-!
# Extremal Hypergraph Bounds, Crown Colorings, and Steiner Vacuity

This module formalizes the generalized crown bound, Warm-up 2 coloring obstructions, and Steiner
pair-packing vacuity observations from Sections 1, 2, 4, and 5 of the paper under standard Lean
axioms:

* **Generalized crown bound (`Proposition \ref{prop:crown-bound}`, `[ZBW24]`)**:
  `prop_crown_bound` and `prop_crown_bound_nat` prove that for every `k ≥ 3`, every linear
  `k`-uniform hypergraph with `#H.edges > k * (k - 2) * (n - s) / (k - 1)` (where `s` counts
  vertices of degree at least `(k - 1)^2 + 2`) contains a `k`-crown (`KCrown H ∨ CrownStar H`),
  paired with the `k = 2` counterexample `disproof_prop_crown_bound_k2`.
* **Warm-up 2 coloring obstruction (`{And_k, Or_k}`)**: `andOr_kCrown_not_phi_colorable` and
  `andOr_crownStar_not_phi_colorable` prove non-`φ`-colorability on both `KCrown` and `CrownStar`
  with the corrected `Γ(e₀)` rule handling both `And_k` and `Or_k` on the base edge `e₀`, plus
  `disproof_warmup2_or_coloring_formula` witnessing that the printed base-edge rule fails when
  `φ(e₀) = Or_k` with mixed petals.
* **Steiner pair-packing vacuity**: `prop_ks04_linear_vacuous`, `prop_grid_turan_linear_vacuous`,
  `thm_oneinter_k_vacuous`, and `thm_oneinter_k_n_sq_vacuous` show that the linear-hypergraph
  edge thresholds printed in `[KS04]` (L369), `Proposition \ref{thm-grid-turan}` (L373),
  `Theorem \ref{thmoneinter}` (L913), and Section 1 (L243) exceed the Steiner upper bound
  `n(n - 1) / (k(k - 1))`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib.Circuits Finset Function TauCeti TauCeti.UniformHypergraph Turing.MultiTapeTM

/-! ### 1. Generalized Crown Bound (`Proposition \ref{prop:crown-bound}`) -/

/-- Every edge of a `KCrown`-free linear `k`-uniform hypergraph (`k ≥ 1`) contains a nonempty subset
`A ⊆ e` whose vertices all have degree at most `(#A - 1) * (k - 1) + 1`. -/
private theorem exists_low_deg_subset_of_isEmpty_kCrown {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) (hnocrown : IsEmpty (KCrown H))
    {e : Finset V} (he : e ∈ H.edges) :
    ∃ A : Finset V, A ⊆ e ∧ 1 ≤ #A ∧ ∀ u ∈ A, H.degree u ≤ (#A - 1) * (k - 1) + 1 := by
  classical
  let l : List V := e.toList.mergeSort (fun x y => decide (H.degree x ≤ H.degree y))
  have hl_perm : l.Perm e.toList := List.mergeSort_perm _ _
  have hl_len : l.length = k := by
    rw [hl_perm.length_eq, Finset.length_toList, H.edge_card e he]
  have hl_nodup : l.Nodup := hl_perm.nodup_iff.mpr e.nodup_toList
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ e := fun x => by rw [hl_perm.mem_iff, Finset.mem_toList]
  have hl_sorted : l.Pairwise (fun x y => H.degree x ≤ H.degree y) := by
    have hp := List.pairwise_mergeSort (l := e.toList)
      (le := fun x y => decide (H.degree x ≤ H.degree y))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
      (fun a b => by simp [le_total])
    exact hp.imp fun h => of_decide_eq_true h
  let vfun : Fin k → e := fun i => ⟨l[i.val]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩
  have hv_inj : Injective vfun := fun i j h => by
    have hval : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Subtype.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).mp hval)
  have hv_bij : Bijective vfun :=
    (Fintype.bijective_iff_injective_and_card vfun).mpr ⟨hv_inj, by
      rw [Fintype.card_fin, Fintype.card_coe, H.edge_card e he]⟩
  let v : Fin k ≃ e := Equiv.ofBijective vfun hv_bij
  have hv_mono : ∀ i j : Fin k, i ≤ j → H.degree (v i).1 ≤ H.degree (v j).1 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hl_sorted i.val j.val (by omega) (by omega) hlt
  have hfail : ∃ j : Fin k, H.degree (v j).1 ≤ j.val * (k - 1) + 1 := by
    by_contra hall
    push Not at hall
    exact hnocrown.false (Classical.choice (exists_kCrown_of_degree_sequence hlin he v
      (fun i => hall i)))
  obtain ⟨j, hj⟩ := hfail
  let A : Finset V := (univ.filter fun i : Fin k => i.val ≤ j.val).image fun i => (v i).1
  have hA_card : #A = j.val + 1 := by
    rw [card_image_of_injective _ (fun a b h => v.injective (Subtype.ext h))]
    have hfilt : (univ.filter fun i : Fin k => i.val ≤ j.val) =
        (range (j.val + 1)).attach.image
          fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        mem_range]
      exact ⟨fun h => ⟨i.val, by omega, Fin.ext rfl⟩, fun ⟨m, hm, heq⟩ => by
        have : i.val = m := congrArg Fin.val heq.symm; omega⟩
    rw [hfilt, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      card_attach, card_range]
  refine ⟨A, ?_, by omega, ?_⟩
  · intro u hu
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    exact (v i).2
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hij : i ≤ j := (mem_filter.mp hi).2
    rw [hA_card, Nat.add_sub_cancel]
    exact (hv_mono i j hij).trans hj

/-- Case `k ≥ 4` of `prop_crown_bound`: in any `KCrown`-free linear `k`-uniform hypergraph,
`(k - 1) * #H.edges ≤ k * (k - 2) * (Fintype.card V - #(crownHighDegVertices H))`. -/
private theorem crown_bound_ge_four {k : ℕ} (hk : 4 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} (hlin : H.IsLinear) (hnocrown : IsEmpty (KCrown H)) :
    (k - 1) * #H.edges ≤ k * (k - 2) * (Fintype.card V - #(crownHighDegVertices H)) := by
  classical
  let L : Finset V := univ \ crownHighDegVertices H
  have hL_card : #L = Fintype.card V - #(crownHighDegVertices H) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  choose A hA_sub hA_pos hA_deg using fun e (he : e ∈ H.edges) =>
    exists_low_deg_subset_of_isEmpty_kCrown hlin hnocrown he
  have hA_L : ∀ (e : Finset V) (he : e ∈ H.edges), A e he ⊆ L := by
    intro e he u hu
    have hcard_le : #(A e he) ≤ k := (card_le_card (hA_sub e he)).trans_eq (H.edge_card e he)
    have hdeg := hA_deg e he u hu
    have hlt : H.degree u < (k - 1) ^ 2 + 2 := by
      have : (#(A e he) - 1) * (k - 1) ≤ (k - 1) * (k - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcard_le 1)
      rw [sq]
      omega
    exact mem_sdiff.mpr ⟨mem_univ _, fun hmem => by
      have := mem_crownHighDegVertices_iff.mp hmem; omega⟩
  have hweight_real :
      (#H.edges : ℝ) ≤ ((k * (k - 2) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) * (#L : ℝ) := by
    have hsum_e : (#H.edges : ℝ) =
        ∑ e ∈ H.edges.attach, ∑ _u ∈ A e.1 e.2, (1 : ℝ) / (#(A e.1 e.2) : ℝ) := by
      have hterm : ∀ e ∈ H.edges.attach,
          ∑ _u ∈ A e.1 e.2, (1 : ℝ) / (#(A e.1 e.2) : ℝ) = 1 := by
        intro e _
        have hpos : (#(A e.1 e.2) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := hA_pos e.1 e.2; omega)
        rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hpos]
      rw [sum_congr rfl hterm, sum_const, card_attach, nsmul_one]
    rw [hsum_e]
    have hswap : (∑ e ∈ H.edges.attach, ∑ _u ∈ A e.1 e.2, (1 : ℝ) / (#(A e.1 e.2) : ℝ)) =
        ∑ v ∈ L, ∑ e ∈ H.edges.attach,
          if v ∈ A e.1 e.2 then (1 : ℝ) / (#(A e.1 e.2) : ℝ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [mem_filter]
      exact ⟨fun hv => ⟨hA_L e.1 e.2 hv, hv⟩, fun hv => hv.2⟩
    rw [hswap]
    have hv_bound : ∀ v ∈ L,
        (∑ e ∈ H.edges.attach, if v ∈ A e.1 e.2 then (1 : ℝ) / (#(A e.1 e.2) : ℝ) else 0) ≤
          ((k * (k - 2) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) := by
      intro v hv
      by_cases hd0 : H.degree v = 0
      · have hzero : ∀ e ∈ H.edges.attach, v ∉ A e.1 e.2 := by
          intro e _ hmem
          have hve : v ∈ e.1 := hA_sub e.1 e.2 hmem
          have hpos : 0 < H.degree v := by
            rw [degree_def]; exact card_pos.mpr ⟨e.1, mem_incEdges_iff.mpr ⟨e.2, hve⟩⟩
          omega
        have hsum0 : (∑ e ∈ H.edges.attach,
            if v ∈ A e.1 e.2 then (1 : ℝ) / (#(A e.1 e.2) : ℝ) else 0) = 0 :=
          sum_eq_zero fun e he => by simp [hzero e he]
        rw [hsum0]
        positivity
      · let d := H.degree v
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hd_le : d ≤ (k - 1) ^ 2 + 1 := by
          have hn : ¬((k - 1) ^ 2 + 2 ≤ d) := fun h =>
            (mem_sdiff.mp hv).2 (mem_crownHighDegVertices_iff.mpr h)
          omega
        let t : ℕ := (d - 1 + (k - 2)) / (k - 1)
        have ht_le : t ≤ k - 1 := by
          dsimp only [t]
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
          rw [sq] at hd_le
          omega
        have hd_le_t : d ≤ t * (k - 1) + 1 := by
          dsimp only [t]
          have hdiv := Nat.div_add_mod (d - 1 + (k - 2)) (k - 1)
          have hmod : (d - 1 + (k - 2)) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
          have hcomm : (k - 1) * ((d - 1 + (k - 2)) / (k - 1)) =
              ((d - 1 + (k - 2)) / (k - 1)) * (k - 1) := mul_comm _ _
          omega
        have hstep_A : ∀ e ∈ H.edges.attach, v ∈ A e.1 e.2 → t + 1 ≤ #(A e.1 e.2) := by
          intro e _ hvA
          have hdeg := hA_deg e.1 e.2 v hvA
          have h1 : d - 1 ≤ (#(A e.1 e.2) - 1) * (k - 1) := by omega
          have ht_le' : t ≤ #(A e.1 e.2) - 1 := by
            dsimp only [t]
            rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
            have hcomm : (k - 1) * (#(A e.1 e.2) - 1) = (#(A e.1 e.2) - 1) * (k - 1) :=
              mul_comm _ _
            omega
          have hpos := hA_pos e.1 e.2
          omega
        have hinc_count :
            #(H.edges.attach.filter fun e => v ∈ A e.1 e.2) ≤ d := by
          rw [show d = #(H.incEdges v) from degree_def H v]
          refine card_le_card_of_injOn (fun e => e.1) ?_ ?_
          · intro e he
            rw [mem_coe] at he ⊢
            exact mem_incEdges_iff.mpr ⟨e.2, hA_sub e.1 e.2 (mem_filter.mp he).2⟩
          · intro e₁ _ e₂ _ h; exact Subtype.ext h
        have hsum_v : (∑ e ∈ H.edges.attach,
              if v ∈ A e.1 e.2 then (1 : ℝ) / (#(A e.1 e.2) : ℝ) else 0) ≤
            (d : ℝ) / ((t + 1 : ℕ) : ℝ) := by
          rw [← sum_filter]
          calc ∑ e ∈ H.edges.attach.filter (fun e => v ∈ A e.1 e.2),
                  (1 : ℝ) / (#(A e.1 e.2) : ℝ)
              ≤ ∑ _e ∈ H.edges.attach.filter (fun e => v ∈ A e.1 e.2),
                  (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
                refine sum_le_sum fun e he => ?_
                have hle : ((t + 1 : ℕ) : ℝ) ≤ (#(A e.1 e.2) : ℝ) := by
                  exact_mod_cast hstep_A e (mem_filter.mp he).1 (mem_filter.mp he).2
                exact one_div_le_one_div_of_le (by positivity) hle
            _ = (#(H.edges.attach.filter fun e => v ∈ A e.1 e.2) : ℝ) /
                  ((t + 1 : ℕ) : ℝ) := by
                rw [sum_const, nsmul_eq_mul, mul_one_div]
            _ ≤ (d : ℝ) / ((t + 1 : ℕ) : ℝ) := by
                gcongr
        have hbound_nat : d * (k - 1) ≤ k * (k - 2) * (t + 1) := by
          have hk1 : (t * (k - 1) + 1) * k ≤ ((k - 1) ^ 2 + 1) * (t + 1) := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
            simp only [show m + 4 - 1 = m + 3 by omega, sq]
            have ht' : t ≤ m + 3 := by omega
            nlinarith
          have hk2 : ((k - 1) ^ 2 + 1) * (k - 1) ≤ k * (k - 2) * k := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
            simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, sq]
            nlinarith
          have h1 : d * (k - 1) * k ≤ (t * (k - 1) + 1) * k * (k - 1) := by
            have := Nat.mul_le_mul_right ((k - 1) * k) hd_le_t
            linarith [show d * ((k - 1) * k) = d * (k - 1) * k by ring,
              show (t * (k - 1) + 1) * ((k - 1) * k) = (t * (k - 1) + 1) * k * (k - 1) by ring]
          have h2 : (t * (k - 1) + 1) * k * (k - 1) ≤ ((k - 1) ^ 2 + 1) * (t + 1) * (k - 1) :=
            Nat.mul_le_mul_right (k - 1) hk1
          have h3 : ((k - 1) ^ 2 + 1) * (t + 1) * (k - 1) ≤ k * (k - 2) * k * (t + 1) := by
            have := Nat.mul_le_mul_right (t + 1) hk2
            linarith [show ((k - 1) ^ 2 + 1) * (k - 1) * (t + 1) =
                ((k - 1) ^ 2 + 1) * (t + 1) * (k - 1) by ring]
          have hcomb : d * (k - 1) * k ≤ k * (k - 2) * (t + 1) * k := by
            linarith [show k * (k - 2) * k * (t + 1) = k * (k - 2) * (t + 1) * k by ring]
          exact Nat.le_of_mul_le_mul_right hcomb (by omega)
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          have : 0 < k - 1 := by omega
          exact_mod_cast this
        have hfrac : (d : ℝ) / ((t + 1 : ℕ) : ℝ) ≤
            ((k * (k - 2) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk1_pos]
          exact_mod_cast hbound_nat
        exact hsum_v.trans hfrac
    calc (∑ v ∈ L, ∑ e ∈ H.edges.attach,
            if v ∈ A e.1 e.2 then (1 : ℝ) / (#(A e.1 e.2) : ℝ) else 0)
        ≤ ∑ _v ∈ L, ((k * (k - 2) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) := sum_le_sum hv_bound
      _ = ((k * (k - 2) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) * (#L : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [← hL_card]
  have hreal : ((k - 1 : ℕ) : ℝ) * (#H.edges : ℝ) ≤ ((k * (k - 2) : ℕ) : ℝ) * (#L : ℝ) := by
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 0 < k - 1 := by omega
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left hweight_real hk1_pos.le
    have hcancel : ((k - 1 : ℕ) : ℝ) *
        (((k * (k - 2) : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) * (#L : ℝ)) =
        ((k * (k - 2) : ℕ) : ℝ) * (#L : ℝ) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hk1_pos.ne']
    linarith
  exact_mod_cast hreal

/-- **Proposition (`prop:crown-bound`, `[ZBW24]`)**: For every `k ≥ 3`, every linear `k`-uniform
hypergraph `H` on a finite vertex type `V` with
`#H.edges > k * (k - 2) * (n - s) / (k - 1)` (where `s = #(crownHighDegVertices H)`) contains a
`k`-crown (and hence a `k`-crown or `C*`). -/
theorem prop_crown_bound {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (hlin : H.IsLinear)
    (hm : ((k * (k - 2) : ℕ) : ℝ) *
        ((Fintype.card V : ℝ) - (#(crownHighDegVertices H) : ℝ)) / ((k - 1 : ℕ) : ℝ) <
      (#H.edges : ℝ)) :
    Nonempty (KCrown H) ∨ Nonempty (CrownStar H) := by
  left
  by_contra hne
  have hno : IsEmpty (KCrown H) := not_nonempty_iff.mp hne
  have hnat : (k - 1) * #H.edges ≤ k * (k - 2) * (Fintype.card V - #(crownHighDegVertices H)) := by
    by_cases hk3 : k = 3
    · subst hk3; exact crown_bound_three hlin hno
    · exact crown_bound_ge_four (by omega) hlin hno
  have hle_card : #(crownHighDegVertices H) ≤ Fintype.card V := card_le_univ _
  have hreal : ((k - 1 : ℕ) : ℝ) * (#H.edges : ℝ) ≤
      ((k * (k - 2) : ℕ) : ℝ) * ((Fintype.card V : ℝ) - (#(crownHighDegVertices H) : ℝ)) := by
    have hcast : (((k - 1) * #H.edges : ℕ) : ℝ) ≤
        ((k * (k - 2) * (Fintype.card V - #(crownHighDegVertices H)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_card] at hcast
    exact hcast
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  rw [div_lt_iff₀ hk1_pos] at hm
  linarith

/-- Integer form of `prop_crown_bound` directly yielding `Nonempty (KCrown H)` for `k ≥ 3`. -/
theorem prop_crown_bound_nat {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (hlin : H.IsLinear)
    (hm : k * (k - 2) * (Fintype.card V - #(crownHighDegVertices H)) < (k - 1) * #H.edges) :
    Nonempty (KCrown H) := by
  by_contra hne
  have hno : IsEmpty (KCrown H) := not_nonempty_iff.mp hne
  have hnat : (k - 1) * #H.edges ≤ k * (k - 2) * (Fintype.card V - #(crownHighDegVertices H)) := by
    by_cases hk3 : k = 3
    · subst hk3; exact crown_bound_three hlin hno
    · exact crown_bound_ge_four (by omega) hlin hno
  omega

/-- **Public `k = 2` Counterexample for `Proposition \ref{prop:crown-bound}`**: for `k = 2`, the
single-edge linear `2`-uniform hypergraph on `Fin 2` has `m = 1 > 0 = 2 * (2 - 2) * (2 - 0) / 1`
edges and `s = 0`, yet contains neither a `2`-crown nor `C*`. -/
theorem disproof_prop_crown_bound_k2 :
    ∃ (H : UniformHypergraph 2 (Fin 2)),
      H.IsLinear ∧
      ((2 * (2 - 2) : ℕ) : ℝ) *
        ((Fintype.card (Fin 2) : ℝ) - (#(crownHighDegVertices H) : ℝ)) / ((2 - 1 : ℕ) : ℝ) <
        (#H.edges : ℝ) ∧
      IsEmpty (KCrown H) ∧ IsEmpty (CrownStar H) := by
  let H : UniformHypergraph 2 (Fin 2) :=
    { edges := {({0, 1} : Finset (Fin 2))}
      edge_card e he := by simp only [mem_singleton] at he; subst he; decide }
  refine ⟨H, ?_, ?_, ⟨fun C => ?_⟩, ⟨fun C => by have := C.hk; omega⟩⟩
  · rw [isLinear_iff_card_inter_le_one]
    intro e₁ he₁ e₂ he₂ hne
    simp only [H, mem_singleton] at he₁ he₂
    exact (hne (he₁.trans he₂.symm)).elim
  · simp [H]
  · have h1 := C.he0_mem
    have h2 := C.hpetals_mem 0
    have hne := C.hpetals_ne_e0 0
    simp only [H, mem_singleton] at h1 h2
    exact hne (h2.trans h1.symm)

/-! ### 2. Warm-up 2 (`{And_k, Or_k}` Coloring Obstructions and Counterexample) -/

/-- The `And_k` / `Or_k` function associated to an edge label `isAnd : Finset V → Bool`:
`true` denotes `And_k`, `false` denotes `Or_k`. -/
@[expose]
def andOrEval {V : Type*} (isAnd : Finset V → Bool) (e : Finset V) (π : V → Bool) : Bool :=
  if isAnd e then decide (∀ v ∈ e, π v = true) else decide (∃ v ∈ e, π v = true)

/-- Evaluating `andOrEval` on an `And` edge (`isAnd e = true`). -/
theorem andOrEval_true {V : Type*} {isAnd : Finset V → Bool} {e : Finset V}
    (h : isAnd e = true) (π : V → Bool) :
    andOrEval isAnd e π = decide (∀ v ∈ e, π v = true) := by
  simp [andOrEval, h]

/-- Evaluating `andOrEval` on an `Or` edge (`isAnd e = false`). -/
theorem andOrEval_false {V : Type*} {isAnd : Finset V → Bool} {e : Finset V}
    (h : isAnd e = false) (π : V → Bool) :
    andOrEval isAnd e π = decide (∃ v ∈ e, π v = true) := by
  simp [andOrEval, h]

/-- **Warm-up 2 (`KCrown` case, corrected `Γ(e₀)`)**: on any `k`-crown (`k ≥ 1`) labeled by
`And_k` / `Or_k`, setting `Γ(petals i) = isAnd (petals i)` forces `π (attach i) = isAnd (petals i)`,
so setting `Γ(e₀)` to the negation of `andOrEval isAnd e₀` on those forced values is never a
`φ`-coloring. -/
theorem andOr_kCrown_not_phi_colorable {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (C : KCrown H) (isAnd : Finset V → Bool) :
    let Γ : Finset V → Bool := fun e =>
      if e = C.e0 then
        !(if isAnd C.e0 then decide (∀ i : Fin k, isAnd (C.petals i) = true)
          else decide (∃ i : Fin k, isAnd (C.petals i) = true))
      else isAnd e
    ¬ ∃ π : V → Bool, ∀ e ∈ insert C.e0 (univ.image C.petals), andOrEval isAnd e π = Γ e := by
  intro Γ
  rintro ⟨π, hπ⟩
  have hforce : ∀ i : Fin k, π (C.attach i) = isAnd (C.petals i) := by
    intro i
    have hmem : C.petals i ∈ insert C.e0 (univ.image C.petals) :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    have hev := hπ (C.petals i) hmem
    have hΓ : Γ (C.petals i) = isAnd (C.petals i) := by
      simp only [Γ, C.hpetals_ne_e0 i, ↓reduceIte]
    rw [hΓ] at hev
    dsimp only [andOrEval] at hev
    cases ha : isAnd (C.petals i)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_exists,
        not_and] at hev
      exact Bool.eq_false_of_not_eq_true (hev (C.attach i) (C.hattach_mem_petal i))
    · simp only [ha, ↓reduceIte, decide_eq_true_eq] at hev
      exact hev (C.attach i) (C.hattach_mem_petal i)
  have he0_eq : C.e0 = univ.image C.attach := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv; obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact C.hattach_mem_e0 i
    · rw [card_image_of_injective _ C.hattach_inj, card_univ, Fintype.card_fin,
        H.edge_card _ C.he0_mem]
  have he0 := hπ C.e0 (mem_insert_self _ _)
  simp only [Γ, ↓reduceIte, andOrEval] at he0
  cases ha0 : isAnd C.e0
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at he0
    have heqv : (∃ v ∈ C.e0, π v = true) ↔ (∃ i : Fin k, isAnd (C.petals i) = true) := by
      rw [he0_eq]
      constructor
      · rintro ⟨v, hv, hπv⟩
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv
        exact ⟨i, (hforce i).symm.trans hπv⟩
      · rintro ⟨i, hi⟩
        exact ⟨C.attach i, mem_image_of_mem _ (mem_univ i), (hforce i).trans hi⟩
    have hdec : decide (∃ v ∈ C.e0, π v = true) =
        decide (∃ i : Fin k, isAnd (C.petals i) = true) := by
      simp only [heqv]
    rw [hdec] at he0
    cases h : decide (∃ i : Fin k, isAnd (C.petals i) = true) <;> simp [h] at he0
  · simp only [ha0, ↓reduceIte] at he0
    have heqv : (∀ v ∈ C.e0, π v = true) ↔ (∀ i : Fin k, isAnd (C.petals i) = true) := by
      rw [he0_eq]
      constructor
      · intro hall i; rw [← hforce i]; exact hall _ (mem_image_of_mem _ (mem_univ i))
      · intro hall v hv
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv
        exact (hforce i).trans (hall i)
    have hdec : decide (∀ v ∈ C.e0, π v = true) =
        decide (∀ i : Fin k, isAnd (C.petals i) = true) := by
      simp only [heqv]
    rw [hdec] at he0
    cases h : decide (∀ i : Fin k, isAnd (C.petals i) = true) <;> simp [h] at he0

/-- **Warm-up 2 (`CrownStar` case, corrected `Γ(e₀)`)**: identical non-`φ`-colorability proof on
`CrownStar H` (the same forcing argument uses only distinct attachment vertices on `e₀`). -/
theorem andOr_crownStar_not_phi_colorable {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} (C : CrownStar H) (isAnd : Finset V → Bool) :
    let Γ : Finset V → Bool := fun e =>
      if e = C.e0 then
        !(if isAnd C.e0 then decide (∀ i : Fin k, isAnd (C.petals i) = true)
          else decide (∃ i : Fin k, isAnd (C.petals i) = true))
      else isAnd e
    ¬ ∃ π : V → Bool, ∀ e ∈ insert C.e0 (univ.image C.petals), andOrEval isAnd e π = Γ e := by
  intro Γ
  rintro ⟨π, hπ⟩
  have hforce : ∀ i : Fin k, π (C.attach i) = isAnd (C.petals i) := by
    intro i
    have hmem : C.petals i ∈ insert C.e0 (univ.image C.petals) :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    have hev := hπ (C.petals i) hmem
    have hΓ : Γ (C.petals i) = isAnd (C.petals i) := by
      simp only [Γ, C.hpetals_ne_e0 i, ↓reduceIte]
    rw [hΓ] at hev
    dsimp only [andOrEval] at hev
    cases ha : isAnd (C.petals i)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_exists,
        not_and] at hev
      exact Bool.eq_false_of_not_eq_true (hev (C.attach i) (C.hattach_mem_petal i))
    · simp only [ha, ↓reduceIte, decide_eq_true_eq] at hev
      exact hev (C.attach i) (C.hattach_mem_petal i)
  have he0_eq : C.e0 = univ.image C.attach := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv; obtain ⟨i, -, rfl⟩ := mem_image.mp hv; exact C.hattach_mem_e0 i
    · rw [card_image_of_injective _ C.hattach_inj, card_univ, Fintype.card_fin,
        H.edge_card _ C.he0_mem]
  have he0 := hπ C.e0 (mem_insert_self _ _)
  simp only [Γ, ↓reduceIte, andOrEval] at he0
  cases ha0 : isAnd C.e0
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at he0
    have heqv : (∃ v ∈ C.e0, π v = true) ↔ (∃ i : Fin k, isAnd (C.petals i) = true) := by
      rw [he0_eq]
      constructor
      · rintro ⟨v, hv, hπv⟩
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv
        exact ⟨i, (hforce i).symm.trans hπv⟩
      · rintro ⟨i, hi⟩
        exact ⟨C.attach i, mem_image_of_mem _ (mem_univ i), (hforce i).trans hi⟩
    have hdec : decide (∃ v ∈ C.e0, π v = true) =
        decide (∃ i : Fin k, isAnd (C.petals i) = true) := by
      simp only [heqv]
    rw [hdec] at he0
    cases h : decide (∃ i : Fin k, isAnd (C.petals i) = true) <;> simp [h] at he0
  · simp only [ha0, ↓reduceIte] at he0
    have heqv : (∀ v ∈ C.e0, π v = true) ↔ (∀ i : Fin k, isAnd (C.petals i) = true) := by
      rw [he0_eq]
      constructor
      · intro hall i; rw [← hforce i]; exact hall _ (mem_image_of_mem _ (mem_univ i))
      · intro hall v hv
        obtain ⟨i, -, rfl⟩ := mem_image.mp hv
        exact (hforce i).trans (hall i)
    have hdec : decide (∀ v ∈ C.e0, π v = true) =
        decide (∀ i : Fin k, isAnd (C.petals i) = true) := by
      simp only [heqv]
    rw [hdec] at he0
    cases h : decide (∀ i : Fin k, isAnd (C.petals i) = true) <;> simp [h] at he0

/-- **Public Counterexample for the printed Warm-up 2 coloring formula (L565–570)**: on a `3`-crown
with `e₀ = {0, 1, 2}` labeled `Or`, petals `{0, 3, 4}` (`Or`), `{1, 5, 6}` (`And`), `{2, 7, 8}`
(`And`), the printed rule assigns `Γ(e₀) = true` (since some petal is `Or`), which IS realized by
a vertex coloring. -/
theorem disproof_warmup2_or_coloring_formula :
    let H : UniformHypergraph 3 (Fin 9) :=
      { edges := {({0, 1, 2} : Finset (Fin 9)), {0, 3, 4}, {1, 5, 6}, {2, 7, 8}}
        edge_card e he := by
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> decide }
    let isAnd : Finset (Fin 9) → Bool := fun e => decide (e = {1, 5, 6} ∨ e = {2, 7, 8})
    let Γ_printed : Finset (Fin 9) → Bool := fun e =>
      if e = {0, 1, 2} then true else isAnd e
    H.IsLinear ∧ ∃ π : Fin 9 → Bool, ∀ e ∈ H.edges, andOrEval isAnd e π = Γ_printed e := by
  intro H isAnd Γ_printed
  refine ⟨?_, ![false, true, true, false, false, true, true, true, true], ?_⟩
  · rw [isLinear_iff_card_inter_le_one]
    intro e₁ he₁ e₂ he₂ hne
    simp only [H, mem_insert, mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · intro e he
    simp only [H, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

/-! ### 3. Steiner Pair-Packing Vacuity (`[KS04]`, `thm-grid-turan`, `thmoneinter`, L243) -/

/-- **Vacuity of the linear-hypergraph Fano threshold (`Proposition [KS04]`, L369)**: every linear
`3`-uniform hypergraph on `Fin n` has at most
`n.choose 3 - (n / 2).choose 3 - ((n + 1) / 2).choose 3` edges, so the strict-inequality hypothesis
at L369 is never inhabited for any `n : ℕ`. -/
theorem prop_ks04_linear_vacuous (n : ℕ) (H : UniformHypergraph 3 (Fin n)) (hlin : H.IsLinear) :
    #H.edges ≤ n.choose 3 - (n / 2).choose 3 - ((n + 1) / 2).choose 3 := by
  have hst := hlin.mul_card_edges_le_card_mul_pred
  rw [Fintype.card_fin] at hst
  have h6 : #H.edges ≤ n * (n - 1) / 6 := by
    rw [Nat.le_div_iff_mul_le (by decide)]; linarith
  have hch3 : ∀ m : ℕ, 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
    intro m
    by_cases hm : m < 3
    · interval_cases m <;> decide
    · have := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ m by omega)
      have hfac : m.factorial = m * (m - 1) * (m - 2) * (m - 3).factorial := by
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
        simp only [show r + 3 - 1 = r + 2 by omega, show r + 3 - 2 = r + 1 by omega,
          Nat.add_sub_cancel, Nat.factorial_succ]
        ring
      rw [hfac] at this
      have hpos : 0 < (m - 3).factorial := Nat.factorial_pos _
      have h6f : Nat.factorial 3 = 6 := by decide
      rw [h6f] at this
      have hmul : m.choose 3 * 6 * (m - 3).factorial =
          m * (m - 1) * (m - 2) * (m - 3).factorial := by linarith
      have := Nat.eq_of_mul_eq_mul_right hpos hmul
      linarith
  have hchoose : n * (n - 1) / 6 ≤ n.choose 3 - (n / 2).choose 3 - ((n + 1) / 2).choose 3 := by
    by_cases hn4 : n < 4
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hq : 2 ≤ q := by omega
        have hd1 : (q + q) / 2 = q := by omega
        have hd2 : (q + q + 1) / 2 = q := by omega
        rw [hd1, hd2]
        have hch2q := hch3 (q + q)
        have hchq := hch3 q
        have hdiv_le : 6 * ((q + q) * (q + q - 1) / 6) ≤ (q + q) * (q + q - 1) :=
          Nat.mul_div_le _ _
        obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
        simp only [show r + 2 + (r + 2) - 1 = 2 * r + 3 by omega,
          show r + 2 + (r + 2) - 2 = 2 * r + 2 by omega,
          show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega] at hch2q hchq hdiv_le ⊢
        have hineq : 6 * ((r + 2 + (r + 2)) * (2 * r + 3) / 6) + 6 * (r + 2).choose 3 +
            6 * (r + 2).choose 3 ≤ 6 * (r + 2 + (r + 2)).choose 3 := by nlinarith
        omega
      · have hq : 2 ≤ q := by omega
        have hd1 : (2 * q + 1) / 2 = q := by omega
        have hd2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        rw [hd1, hd2]
        have h1 := hch3 (2 * q + 1)
        have h2 := hch3 q
        have h3 := hch3 (q + 1)
        have hdiv_le :
            6 * ((2 * q + 1) * (2 * q + 1 - 1) / 6) ≤ (2 * q + 1) * (2 * q + 1 - 1) :=
          Nat.mul_div_le _ _
        obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
        simp only [show 2 * (r + 2) + 1 - 1 = 2 * r + 4 by omega,
          show 2 * (r + 2) + 1 - 2 = 2 * r + 3 by omega,
          show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
          show r + 2 + 1 - 1 = r + 2 by omega,
          show r + 2 + 1 - 2 = r + 1 by omega] at h1 h2 h3 hdiv_le ⊢
        have hineq : 6 * ((2 * (r + 2) + 1) * (2 * r + 4) / 6) + 6 * (r + 2).choose 3 +
            6 * (r + 2 + 1).choose 3 ≤ 6 * (2 * (r + 2) + 1).choose 3 := by nlinarith
        omega
  exact h6.trans hchoose

/-- **Vacuity of `Proposition \ref{thm-grid-turan}` (L373)**: by the Steiner pair-packing bound,
every linear `k`-uniform hypergraph on `Fin n` (`k ≥ 2`) satisfies
`k * (k - 1) * #H.edges ≤ n * (n - 1)`, so the strict inequality `m > n(n - 1) / (k(k - 1))` is
never satisfied. -/
theorem prop_grid_turan_linear_vacuous {k n : ℕ} (hk : 2 ≤ k) (H : UniformHypergraph k (Fin n))
    (hlin : H.IsLinear) :
    (#H.edges : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / ((k * (k - 1) : ℕ) : ℝ) := by
  have hst := hlin.mul_card_edges_le_card_mul_pred
  rw [Fintype.card_fin] at hst
  have hk_pos : (0 : ℝ) < ((k * (k - 1) : ℕ) : ℝ) := by
    have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  rw [le_div_iff₀ hk_pos]
  have hreal : ((k * (k - 1) : ℕ) : ℝ) * (#H.edges : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hst
  linarith

/-- **Vacuity of `Theorem \ref{thmoneinter}` (L913)**: no `1-Inter_k` circuit (`k ≥ 2`) satisfies
`m > n(n - 1) / (k(k - 1))`, so `SolvesAvoidOn` holds vacuously on that hypothesis. -/
theorem thm_oneinter_k_vacuous {k : ℕ} (hk : 2 ≤ k) :
    SolvesAvoidOn
      (fun c : MultiMonotoneCircuit =>
        IsOneIntersectMaj k c.2.2 ∧
        ((c.1 * (c.1 - 1) : ℕ) : ℝ) / ((k * (k - 1) : ℕ) : ℝ) < (c.2.1 : ℝ))
      Monotone.interpretation Monotone.encOp := by
  refine ⟨fun _ => [], ComputableInPolyTime.const [], fun c hc => ?_⟩
  exfalso
  obtain ⟨⟨hmaj, hlin⟩, hgt⟩ := hc
  have ⟨hHlin, hHcard⟩ :=
    circuitHypergraph_isLinear_and_card c.2.2 (fun j => (hmaj j).1) hk hlin
  have hle :=
    prop_grid_turan_linear_vacuous hk (circuitHypergraph c.2.2 (fun j => (hmaj j).1)) hHlin
  rw [hHcard] at hle
  linarith

/-- **Vacuity of the Section 1 `m > n^2` theorem (L243)**: for `k ≥ 2`, no `1-Inter_k` circuit
satisfies `m > n^2`. -/
theorem thm_oneinter_k_n_sq_vacuous {k : ℕ} (hk : 2 ≤ k) :
    SolvesAvoidOn
      (fun c : MultiMonotoneCircuit => IsOneIntersectMaj k c.2.2 ∧ c.1 ^ 2 < c.2.1)
      Monotone.interpretation Monotone.encOp := by
  refine ⟨fun _ => [], ComputableInPolyTime.const [], fun c hc => ?_⟩
  exfalso
  obtain ⟨⟨hmaj, hlin⟩, hgt⟩ := hc
  have ⟨hHlin, hHcard⟩ :=
    circuitHypergraph_isLinear_and_card c.2.2 (fun j => (hmaj j).1) hk hlin
  have hst := hHlin.mul_card_edges_le_card_mul_pred
  rw [Fintype.card_fin, hHcard] at hst
  have h2 : 2 ≤ k * (k - 1) := by
    have : 1 ≤ k - 1 := by omega
    nlinarith
  have hsq : c.1 * (c.1 - 1) ≤ c.1 ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

end Papers.arxiv_2503_17114
