module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.MilnorThom
public import Papers.arxiv_2504_05861.SolymosiTao
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_05861.CADFiberPartition
import Papers.arxiv_2504_05861.OpenBallPartition
import Papers.arxiv_2504_05861.PolyPartitionCaseI
import Papers.arxiv_2504_05861.PolyPartitionCaseII

/-!
# Section 2: Connected Polynomial Partitioning (**Corollary 2.3**, `cor:polypartition`)

This module proves **Corollary 2.3** (`cor:polypartition`, `main.tex:388-395`) of
`arXiv:2504.05861` unconditionally under standard Lean axioms, assembling the `d = 1` base case
(`PolyPartitionCaseI`), universal parameterized CAD (`CADFiberPartition`), Case I
(`PolyPartitionCaseI.caseI_step`), and Case II (`PolyPartitionCaseII.caseII_step`) into the
open-domain induction `cor_polypartition_open_cap` and instantiating it on `U = Set.univ`.

## Main results

* `cor_polypartition_open_cap`: inductive connected polynomial partitioning theorem on any open
  connected semialgebraic domain `U ⊆ ℝ^d` of bounded description complexity `(s_U, Δ_U)`.
* `cor_polypartition`: **Corollary 2.3** (`main.tex:388-395`) — connected polynomial partitioning
  in `ℝ^D` with `q ≤ C_q * k` connected cells of fiber size `≤ m / k` and `O(k^{1 - 1/D})`
  crossings for every bounded-degree polynomial zero set and every bounded-complexity
  semialgebraic set.
-/

namespace Papers.arxiv_2504_05861

public section

section MainTheorem

/-- Inductive connected polynomial partitioning theorem on any open connected semialgebraic domain
`U ⊆ ℝ^d` of bounded description complexity `(s_U, Δ_U)`, parameterized by explicit fiber cap
`M ≥ 1`. -/
theorem cor_polypartition_open_cap :
    ∀ (d : ℕ), 1 ≤ d → ∀ (s_U Δ_U s_0 Δ_0 : ℕ),
      ∃ C_q C_cross : ℝ, 0 < C_q ∧ 0 < C_cross ∧
        ∀ (U : Set (Fin d → ℝ)), IsOpen U → IsConnected U →
          HasBoundedDescriptionComplexity s_U Δ_U U →
          ∀ {m M : ℕ} (P : Fin m → (Fin d → ℝ)) (Q : Finset (Fin m)),
            (∀ i ∈ Q, P i ∈ U) → 1 ≤ M →
            let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
            ∃ (q : ℕ) (partOf : Q → Fin q) (cells : Fin q → Set (Fin d → ℝ)),
              (q : ℝ) ≤ C_q * κ ∧
              (∀ c : Fin q, ({i : Q | partOf i = c}).ncard ≤ M) ∧
              (∀ c : Fin q, IsConnected (cells c)) ∧
              (∀ c : Fin q, cells c ⊆ U) ∧
              (∀ i : Q, P i.1 ∈ cells (partOf i)) ∧
              (∀ (S : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_0 Δ_0 S →
                (({c : Fin q | Crosses S (cells c)}).ncard : ℝ) ≤
                  C_cross * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd s_U Δ_U s_0 Δ_0
    rcases Nat.eq_or_lt_of_le hd with rfl | hd_gt1
    · obtain ⟨C_q, C_cross, hCq, hCc, h1⟩ := cor_polypartition_open_one s_0 Δ_0
      exact ⟨C_q, C_cross, hCq, hCc, fun U _ hU_conn _ m M P Q hQU hM ↦
        h1 U hU_conn P Q hQU hM⟩
    have hd2 : 2 ≤ d := hd_gt1
    obtain ⟨M_cells, s_W, Δ_W, s_Z, Δ_Z, hCAD⟩ := exists_universal_cut_cad d s_U Δ_U Δ_0
    have hIH_sub : ∀ e : Fin d,
        ∃ Cq_e Cc_e : ℝ, 1 ≤ Cq_e ∧ 1 ≤ Cc_e ∧
          (1 ≤ e.1 →
            ∀ (W : Set (Fin e.1 → ℝ)), IsOpen W → IsConnected W →
              HasBoundedDescriptionComplexity s_W Δ_W W →
              ∀ {m M : ℕ} (P : Fin m → (Fin e.1 → ℝ)) (Q : Finset (Fin m)),
                (∀ i ∈ Q, P i ∈ W) → 1 ≤ M →
                let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
                ∃ (q : ℕ) (partOf : Q → Fin q) (cells : Fin q → Set (Fin e.1 → ℝ)),
                  (q : ℝ) ≤ Cq_e * κ ∧
                  (∀ c : Fin q, ({i : Q | partOf i = c}).ncard ≤ M) ∧
                  (∀ c : Fin q, IsConnected (cells c)) ∧
                  (∀ c : Fin q, cells c ⊆ W) ∧
                  (∀ i : Q, P i.1 ∈ cells (partOf i)) ∧
                  (∀ (Z : Set (Fin e.1 → ℝ)), HasBoundedDescriptionComplexity s_Z Δ_Z Z →
                    (({c : Fin q | Crosses Z (cells c)}).ncard : ℝ) ≤
                      Cc_e * κ ^ ((1 : ℝ) - (1 : ℝ) / (e.1 : ℝ)))) := by
      intro e
      by_cases he : 1 ≤ e.1
      · obtain ⟨Cq_e, Cc_e, _, _, hres⟩ := ih e.1 e.2 he s_W Δ_W s_Z Δ_Z
        refine ⟨max 1 Cq_e, max 1 Cc_e, le_max_left _ _, le_max_left _ _,
          fun _ W hWo hWc hWcp m M P Q hQW hM ↦ ?_⟩
        obtain ⟨q, partOf, cells, hq, hf, hc, hs, hm, hcr⟩ := hres W hWo hWc hWcp P Q hQW hM
        refine ⟨q, partOf, cells,
          hq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
          hf, hc, hs, hm, fun Z hZ ↦
            (hcr Z hZ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
      · exact ⟨1, 1, le_rfl, le_rfl, fun h ↦ (he h).elim⟩
    choose Cq_e Cc_e hCq_e1 hCc_e1 hIH_e using hIH_sub
    have hFinD_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let C_q_sub : ℝ := (Finset.univ : Finset (Fin d)).sup' hFinD_ne Cq_e
    let C_c_sub : ℝ := (Finset.univ : Finset (Fin d)).sup' hFinD_ne Cc_e
    have hCq_sub1 : 1 ≤ C_q_sub :=
      (hCq_e1 ⟨0, by omega⟩).trans (Finset.le_sup' Cq_e (Finset.mem_univ _))
    have hCc_sub1 : 1 ≤ C_c_sub :=
      (hCc_e1 ⟨0, by omega⟩).trans (Finset.le_sup' Cc_e (Finset.mem_univ _))
    have hIH_unif : ∀ e : ℕ, 1 ≤ e → e < d →
        ∀ (W : Set (Fin e → ℝ)), IsOpen W → IsConnected W →
          HasBoundedDescriptionComplexity s_W Δ_W W →
          ∀ {m M : ℕ} (P : Fin m → (Fin e → ℝ)) (Q : Finset (Fin m)),
            (∀ i ∈ Q, P i ∈ W) → 1 ≤ M →
            let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
            ∃ (q : ℕ) (partOf : Q → Fin q) (cells : Fin q → Set (Fin e → ℝ)),
              (q : ℝ) ≤ C_q_sub * κ ∧
              (∀ c : Fin q, ({i : Q | partOf i = c}).ncard ≤ M) ∧
              (∀ c : Fin q, IsConnected (cells c)) ∧
              (∀ c : Fin q, cells c ⊆ W) ∧
              (∀ i : Q, P i.1 ∈ cells (partOf i)) ∧
              (∀ (Z : Set (Fin e → ℝ)), HasBoundedDescriptionComplexity s_Z Δ_Z Z →
                (({c : Fin q | Crosses Z (cells c)}).ncard : ℝ) ≤
                  C_c_sub * κ ^ ((1 : ℝ) - (1 : ℝ) / (e : ℝ))) := by
      intro e he1 hed W hWo hWc hWcp m M P Q hQW hM
      obtain ⟨q, partOf, cells, hq, hf, hc, hs, hm, hcr⟩ :=
        hIH_e ⟨e, hed⟩ he1 W hWo hWc hWcp P Q hQW hM
      refine ⟨q, partOf, cells,
        hq.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' Cq_e (Finset.mem_univ ⟨e, hed⟩))
          (by positivity)),
        hf, hc, hs, hm, fun Z hZ ↦
          (hcr Z hZ).trans (mul_le_mul_of_nonneg_right
            (Finset.le_sup' Cc_e (Finset.mem_univ ⟨e, hed⟩)) (by positivity))⟩
    obtain ⟨A_deg, hA_pos, hBallPart⟩ := exists_open_ball_poly_partition d s_U Δ_U hd
    let C_MT : ℝ := (2 * A_deg + 1) ^ d
    let C_ST : ℝ := 6 * (d : ℝ) * (Δ_0 : ℝ) *
      (2 * (Δ_0 : ℝ) * A_deg + 2 * (Δ_0 : ℝ) ^ 2 + 1) ^ (d - 1)
    let C_step_q : ℝ := max (C_q_sub * (1 + 2 * (M_cells : ℝ))) (2 * C_MT)
    let C_step_c : ℝ := (s_0 : ℝ) *
      max (C_c_sub * (2 * (M_cells : ℝ) + 1) * (2 + 4 * (M_cells : ℝ))) (2 * (C_ST + 4 * C_MT))
    let ρ : ℝ := (3 / 4 : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))
    have hexp_pos : 0 < (1 : ℝ) - (1 : ℝ) / (d : ℝ) := by
      have : (1 : ℝ) / (d : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (d : ℝ))).mpr
          (by exact_mod_cast hd_gt1)
      linarith
    have hρ_lt1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
    have h1mρ_pos : 0 < 1 - ρ := by linarith
    let C_q : ℝ := max 1 (4 * (C_step_q + 1))
    let C_cross : ℝ := max 1 ((C_step_c + 1) / (1 - ρ))
    have hCq_ge1 : 1 ≤ C_q := le_max_left _ _
    have hCc_ge1 : 1 ≤ C_cross := le_max_left _ _
    refine ⟨C_q, C_cross, by linarith, by linarith,
      fun U hU_open hU_conn hU_comp m M P Q hQU hM ↦ ?_⟩
    induction hQcard : Q.card using Nat.strong_induction_on generalizing Q with
    | ind sz ihQ =>
      dsimp only
      rw [← hQcard]
      let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
      have hκ_ge1 : (1 : ℝ) ≤ κ := le_max_left _ _
      have hκ_pow_ge1 : (1 : ℝ) ≤ κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) :=
        Real.one_le_rpow hκ_ge1 hexp_pos.le
      by_cases hleM : Q.card ≤ M
      · refine ⟨1, fun _ ↦ 0, fun _ ↦ U, (by push_cast; nlinarith),
          fun c ↦ by
            rw [Fin.eq_zero c]
            have hnc : ({i : Q | (0 : Fin 1) = 0}).ncard = Q.card := by
              have : ({i : Q | (0 : Fin 1) = 0} : Set Q) = (Finset.univ : Finset Q) := by
                ext i; simp
              rw [this, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_coe]
            simpa [hnc] using hleM,
          fun _ ↦ hU_conn, fun _ ↦ Set.Subset.rfl, fun i ↦ hQU i.1 i.2, fun S _ ↦ ?_⟩
        have hnc : ({c : Fin 1 | Crosses S U}).ncard ≤ 1 := by
          calc ({c : Fin 1 | Crosses S U}).ncard
              ≤ (Set.univ : Set (Fin 1)).ncard :=
                Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
            _ = 1 := by simp
        have hncR : (({c : Fin 1 | Crosses S U}).ncard : ℝ) ≤ 1 := by exact_mod_cast hnc
        nlinarith
      push Not at hleM
      let T : ℕ := Nat.floor ((Q.card : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      obtain ⟨t, A, g, hA_sub, hA_disj, hg, hA_big, hrem_bound⟩ :=
        heavy_hypersurface_extraction (Δ_0 := Δ_0) P Q T
      let Q_rem : Finset (Fin m) := Q \ Finset.univ.biUnion A
      have hstep : ∃ (Qstar : Finset (Fin m)) (_ : Qstar ⊆ Q)
          (_ : 4 * (Q \ Qstar).card ≤ 3 * Q.card)
          (q₁ : ℕ) (part₁ : Qstar → Fin q₁) (cells₁ : Fin q₁ → Set (Fin d → ℝ)),
          (q₁ : ℝ) ≤ C_step_q * κ ∧
          (∀ c : Fin q₁, ({i : Qstar | part₁ i = c}).ncard ≤ M) ∧
          (∀ c : Fin q₁, IsConnected (cells₁ c)) ∧
          (∀ c : Fin q₁, cells₁ c ⊆ U) ∧
          (∀ i : Qstar, P i.1 ∈ cells₁ (part₁ i)) ∧
          (∀ (S : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_0 Δ_0 S →
            (({c : Fin q₁ | Crosses S (cells₁ c)}).ncard : ℝ) ≤
              C_step_c * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) := by
        by_cases hcase1 : 2 * Q_rem.card ≤ Q.card
        · have ht_le : (t : ℝ) ≤ ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
            have hdisj_A : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t)) A :=
              fun α _ β _ hne ↦ hA_disj α β hne
            have hsum_nat : t * (T + 1) ≤ Q.card := by
              calc t * (T + 1) = ∑ _α : Fin t, (T + 1) := by simp
                _ ≤ ∑ α : Fin t, (A α).card := Finset.sum_le_sum fun α _ ↦ hA_big α
                _ = (Finset.univ.biUnion A).card := (Finset.card_biUnion hdisj_A).symm
                _ ≤ Q.card := Finset.card_le_card fun i hi ↦ by
                    obtain ⟨α, _, hiα⟩ := Finset.mem_biUnion.mp hi; exact hA_sub α hiα
            have hT1 : (Q.card : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
                ((T + 1 : ℕ) : ℝ) := by
              conv_rhs => rw [Nat.cast_add, Nat.cast_one]
              exact (Nat.lt_floor_add_one
                ((Q.card : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)))).le
            have hQposR : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast (by omega : 0 < Q.card)
            have hmul : (t : ℝ) *
                ((Q.card : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ≤
                (Q.card : ℝ) := by
              calc (t : ℝ) * ((Q.card : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
                  ≤ (t : ℝ) * ((T + 1 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hT1 (Nat.cast_nonneg _)
                _ ≤ (Q.card : ℝ) := by exact_mod_cast hsum_nat
            have hdiv_le : (t : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 := by
              have h1 : ((t : ℝ) / ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
                  (Q.card : ℝ) ≤ 1 * (Q.card : ℝ) := by
                rw [one_mul, div_mul_eq_mul_div, mul_div_assoc]; exact hmul
              exact le_of_mul_le_mul_right h1 hQposR
            exact (div_le_one (by positivity)).mp hdiv_le
          obtain ⟨q₁, part₁, cells₁, hq₁, hfib₁, hconn₁, hsub₁, hmem₁, hpoly₁⟩ :=
            caseI_step hd2 hCq_sub1 hCc_sub1 hIH_unif hCAD hU_comp hM P Q hQU hleM A g
              hA_sub hA_disj hg ht_le
          let Qstar := Finset.univ.biUnion A
          have hQstar_sub : Qstar ⊆ Q := fun i hi ↦ by
            obtain ⟨α, _, hiα⟩ := Finset.mem_biUnion.mp hi; exact hA_sub α hiα
          refine ⟨Qstar, hQstar_sub, by change 4 * Q_rem.card ≤ 3 * Q.card; omega,
            q₁, part₁, cells₁,
            hq₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)),
            hfib₁, hconn₁, hsub₁, hmem₁, fun S hS ↦ ?_⟩
          have hS_bound := card_crossed_semialg_le_of_poly hconn₁ hpoly₁ hS
          refine hS_bound.trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)) (by positivity)
        · push Not at hcase1
          obtain ⟨Qstar, hQstar_sub, h34, q₁, part₁, cells₁, hq₁, hfib₁, hconn₁, hsub₁, hmem₁,
              hpoly₁⟩ :=
            caseII_step hd2 hA_pos hBallPart hU_open hU_comp hM P Q Q_rem Finset.sdiff_subset
              hQU hleM hcase1 hrem_bound
          refine ⟨Qstar, hQstar_sub, h34, q₁, part₁, cells₁,
            hq₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)),
            hfib₁, hconn₁, hsub₁, hmem₁, fun S hS ↦ ?_⟩
          have hS_bound := card_crossed_semialg_le_of_poly hconn₁ hpoly₁ hS
          refine hS_bound.trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)) (by positivity)
      obtain ⟨Qstar, hQstar_sub, h34, q₁, part₁, cells₁, hq₁, hfib₁, hconn₁, hsub₁, hmem₁, hcr₁⟩ :=
        hstep
      let Q_next : Finset (Fin m) := Q \ Qstar
      have htail : ∃ (q₂ : ℕ) (part₂ : Q_next → Fin q₂) (cells₂ : Fin q₂ → Set (Fin d → ℝ)),
          (q₁ : ℝ) + (q₂ : ℝ) ≤ C_q * κ ∧
          (∀ c : Fin q₂, ({i : Q_next | part₂ i = c}).ncard ≤ M) ∧
          (∀ c : Fin q₂, IsConnected (cells₂ c)) ∧
          (∀ c : Fin q₂, cells₂ c ⊆ U) ∧
          (∀ i : Q_next, P i.1 ∈ cells₂ (part₂ i)) ∧
          (∀ (S : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_0 Δ_0 S →
            (({c : Fin q₁ | Crosses S (cells₁ c)}).ncard : ℝ) +
              (({c : Fin q₂ | Crosses S (cells₂ c)}).ncard : ℝ) ≤
              C_cross * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) := by
        by_cases hnext_le : Q_next.card ≤ M
        · refine ⟨1, fun _ ↦ 0, fun _ ↦ U, ?_,
            fun c ↦ by
              rw [Fin.eq_zero c]
              have hnc : ({i : Q_next | (0 : Fin 1) = 0}).ncard = Q_next.card := by
                have : ({i : Q_next | (0 : Fin 1) = 0} : Set Q_next) =
                    (Finset.univ : Finset Q_next) := by ext i; simp
                rw [this, Set.ncard_coe_finset, Finset.card_univ, Fintype.card_coe]
              simpa [hnc] using hnext_le,
            fun _ ↦ hU_conn, fun _ ↦ Set.Subset.rfl,
            fun i ↦ hQU i.1 (Finset.sdiff_subset i.2), fun S hS ↦ ?_⟩
          · have hCq_big : 4 * (C_step_q + 1) ≤ C_q := le_max_right _ _
            have hCsq_nn : 0 ≤ C_step_q := le_trans (by positivity) (le_max_right _ _)
            push_cast
            nlinarith
          · have hnc2 : (({c : Fin 1 | Crosses S U}).ncard : ℝ) ≤ 1 := by
              have h1 : ({c : Fin 1 | Crosses S U}).ncard ≤ 1 :=
                (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
              exact_mod_cast h1
            have hCc_big : (C_step_c + 1) / (1 - ρ) ≤ C_cross := le_max_right _ _
            have hCsc_nn : 0 ≤ C_step_c :=
              mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) (le_max_right _ _))
            have h1mρ_le1 : 1 - ρ ≤ 1 := by linarith [show (0 : ℝ) ≤ ρ by positivity]
            have hCc_ge_sum : C_step_c + 1 ≤ C_cross := by
              have h1 : C_step_c + 1 ≤ (C_step_c + 1) / (1 - ρ) :=
                (le_div_iff₀ h1mρ_pos).mpr (by nlinarith)
              linarith
            have hcrS := hcr₁ S hS
            nlinarith
        · push Not at hnext_le
          have h34' : 4 * Q_next.card ≤ 3 * Q.card := h34
          have hQnext_lt : Q_next.card < sz := by omega
          obtain ⟨q₂, part₂, cells₂, hq₂, hfib₂, hconn₂, hsub₂, hmem₂, hcr₂⟩ :=
            ihQ Q_next.card hQnext_lt Q_next (fun i hi ↦ hQU i (Finset.sdiff_subset hi)) rfl
          have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
          have hκ_eq : κ = (Q.card : ℝ) / (M : ℝ) :=
            max_eq_right ((one_le_div hM_posR).mpr (by exact_mod_cast hleM.le))
          have hκ2_eq : max 1 ((Q_next.card : ℝ) / (M : ℝ)) = (Q_next.card : ℝ) / (M : ℝ) :=
            max_eq_right ((one_le_div hM_posR).mpr (by exact_mod_cast hnext_le.le))
          have hκ2_le : max 1 ((Q_next.card : ℝ) / (M : ℝ)) ≤ (3 / 4 : ℝ) * κ := by
            rw [hκ2_eq, hκ_eq]
            have h34R : 4 * (Q_next.card : ℝ) ≤ 3 * (Q.card : ℝ) := by exact_mod_cast h34
            have : (Q_next.card : ℝ) ≤ (3 / 4 : ℝ) * (Q.card : ℝ) := by linarith
            calc (Q_next.card : ℝ) / (M : ℝ)
                ≤ ((3 / 4 : ℝ) * (Q.card : ℝ)) / (M : ℝ) :=
                  div_le_div_of_nonneg_right this hM_posR.le
              _ = (3 / 4 : ℝ) * ((Q.card : ℝ) / (M : ℝ)) := by ring
          refine ⟨q₂, part₂, cells₂, ?_, hfib₂, hconn₂, hsub₂, hmem₂, fun S hS ↦ ?_⟩
          · have hCq_big : 4 * (C_step_q + 1) ≤ C_q := le_max_right _ _
            have hq2' : (q₂ : ℝ) ≤ C_q * ((3 / 4 : ℝ) * κ) :=
              hq₂.trans (mul_le_mul_of_nonneg_left hκ2_le (by linarith))
            nlinarith
          · have hCc_big : (C_step_c + 1) / (1 - ρ) ≤ C_cross := le_max_right _ _
            have hCsc_le : C_step_c ≤ (1 - ρ) * C_cross := by
              have h1 : C_step_c + 1 ≤ C_cross * (1 - ρ) := (div_le_iff₀ h1mρ_pos).mp hCc_big
              linarith
            have hpow2 : (max 1 ((Q_next.card : ℝ) / (M : ℝ))) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) ≤
                ρ * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
              calc (max 1 ((Q_next.card : ℝ) / (M : ℝ))) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))
                  ≤ ((3 / 4 : ℝ) * κ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) :=
                    Real.rpow_le_rpow (by positivity) hκ2_le hexp_pos.le
                _ = ρ * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) :=
                    Real.mul_rpow (by norm_num) (by linarith)
            have hcr2' : (({c : Fin q₂ | Crosses S (cells₂ c)}).ncard : ℝ) ≤
                C_cross * (ρ * κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) :=
              (hcr₂ S hS).trans (mul_le_mul_of_nonneg_left hpow2 (by linarith))
            have hcr1' := hcr₁ S hS
            nlinarith
      obtain ⟨q₂, part₂, cells₂, hq_sum, hfib₂, hconn₂, hsub₂, hmem₂, hcr_sum⟩ := htail
      let partAll : Q → Fin (q₁ + q₂) := fun i ↦
        if hi : i.1 ∈ Qstar then Fin.castAdd q₂ (part₁ ⟨i.1, hi⟩)
        else Fin.natAdd q₁ (part₂ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩)
      let cellsAll : Fin (q₁ + q₂) → Set (Fin d → ℝ) := Fin.addCases cells₁ cells₂
      refine ⟨q₁ + q₂, partAll, cellsAll, by push_cast; exact hq_sum, ?_, ?_, ?_, ?_,
        fun S hS ↦ ?_⟩
      · intro c
        induction c using Fin.addCases with
        | left c₁ =>
          have hsub_f : {i : Q | partAll i = Fin.castAdd q₂ c₁} ⊆
              (fun j : Qstar ↦ (⟨j.1, hQstar_sub j.2⟩ : Q)) '' {j : Qstar | part₁ j = c₁} := by
            intro i hi
            change partAll i = Fin.castAdd q₂ c₁ at hi
            dsimp only [partAll] at hi
            split_ifs at hi with hmem
            · exact ⟨⟨i.1, hmem⟩, Fin.castAdd_injective q₁ q₂ hi, Subtype.ext rfl⟩
            · exfalso
              have hval := congrArg Fin.val hi
              simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
              omega
          exact ((Set.ncard_le_ncard hsub_f (Set.toFinite _)).trans
            (Set.ncard_image_le (Set.toFinite _))).trans (hfib₁ c₁)
        | right c₂ =>
          have hsub_f : {i : Q | partAll i = Fin.natAdd q₁ c₂} ⊆
              (fun j : Q_next ↦ (⟨j.1, Finset.sdiff_subset j.2⟩ : Q)) ''
                {j : Q_next | part₂ j = c₂} := by
            intro i hi
            change partAll i = Fin.natAdd q₁ c₂ at hi
            dsimp only [partAll] at hi
            split_ifs at hi with hmem
            · exfalso
              have hval := congrArg Fin.val hi
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
              omega
            · exact ⟨⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hmem⟩⟩, Fin.natAdd_injective q₂ q₁ hi,
                Subtype.ext rfl⟩
          exact ((Set.ncard_le_ncard hsub_f (Set.toFinite _)).trans
            (Set.ncard_image_le (Set.toFinite _))).trans (hfib₂ c₂)
      · intro c
        induction c using Fin.addCases with
        | left c₁ => simpa [cellsAll] using hconn₁ c₁
        | right c₂ => simpa [cellsAll] using hconn₂ c₂
      · intro c
        induction c using Fin.addCases with
        | left c₁ => simpa [cellsAll] using hsub₁ c₁
        | right c₂ => simpa [cellsAll] using hsub₂ c₂
      · intro i
        dsimp only [partAll, cellsAll]
        split_ifs with hmem
        · simpa using hmem₁ ⟨i.1, hmem⟩
        · simpa using hmem₂ ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hmem⟩⟩
      · have hsub_cr : {c : Fin (q₁ + q₂) | Crosses S (cellsAll c)} ⊆
            (Fin.castAdd q₂ '' {c : Fin q₁ | Crosses S (cells₁ c)}) ∪
            (Fin.natAdd q₁ '' {c : Fin q₂ | Crosses S (cells₂ c)}) := by
          intro c hc
          induction c using Fin.addCases with
          | left c₁ => exact Or.inl ⟨c₁, by simpa [cellsAll] using hc, rfl⟩
          | right c₂ => exact Or.inr ⟨c₂, by simpa [cellsAll] using hc, rfl⟩
        have hnc_add : ({c : Fin (q₁ + q₂) | Crosses S (cellsAll c)}).ncard ≤
            ({c : Fin q₁ | Crosses S (cells₁ c)}).ncard +
            ({c : Fin q₂ | Crosses S (cells₂ c)}).ncard := by
          calc ({c : Fin (q₁ + q₂) | Crosses S (cellsAll c)}).ncard
              ≤ ((Fin.castAdd q₂ '' {c : Fin q₁ | Crosses S (cells₁ c)}) ∪
                  (Fin.natAdd q₁ '' {c : Fin q₂ | Crosses S (cells₂ c)})).ncard :=
                Set.ncard_le_ncard hsub_cr (Set.toFinite _)
            _ ≤ (Fin.castAdd q₂ '' {c : Fin q₁ | Crosses S (cells₁ c)}).ncard +
                  (Fin.natAdd q₁ '' {c : Fin q₂ | Crosses S (cells₂ c)}).ncard :=
                Set.ncard_union_le _ _
            _ ≤ ({c : Fin q₁ | Crosses S (cells₁ c)}).ncard +
                  ({c : Fin q₂ | Crosses S (cells₂ c)}).ncard :=
                Nat.add_le_add (Set.ncard_image_le (Set.toFinite _))
                  (Set.ncard_image_le (Set.toFinite _))
        exact (Nat.cast_le.mpr hnc_add).trans (by push_cast; exact hcr_sum S hS)

/-- **Corollary 2.3 (`cor:polypartition`, `main.tex:388-395`)**:
For constant dimension `D ≥ 1` and polynomial degree bound `Δ`, there exist constants `C_q > 0`
and `C_cross > 0` such that for any `m` points `P : Fin m → (Fin D → ℝ)` and any parameter
`1 < k < m`, there exists a partition of `Fin m` into `q` parts (`partOf : Fin m → Fin q`)
with `q ≤ C_q * k` and fiber sizes `≤ m / k`, together with connected cells
`cells : Fin q → Set (Fin D → ℝ)` such that `P i ∈ cells (partOf i)` for all `i`, every
polynomial `h : MvPolynomial (Fin D) ℝ` of total degree `≤ Δ` has its zero set `polyZeroSet h`
crossing at most `C_cross * k ^ (1 - 1 / D)` cells, and consequently every semialgebraic set
`S ⊆ ℝ^D` of description complexity `(s, Δ)` crosses at most `s * C_cross * k ^ (1 - 1 / D)`
cells. -/
theorem cor_polypartition (D : ℕ) (hD : 1 ≤ D) (Δ : ℕ) :
    ∃ C_q C_cross : ℝ, 0 < C_q ∧ 0 < C_cross ∧
      ∀ (m k : ℕ) (P : Fin m → (Fin D → ℝ)), 1 < k → k < m →
        ∃ (q : ℕ) (partOf : Fin m → Fin q) (cells : Fin q → Set (Fin D → ℝ)),
          (q : ℝ) ≤ C_q * (k : ℝ) ∧
          (∀ c : Fin q, ({i : Fin m | partOf i = c}).ncard ≤ m / k) ∧
          (∀ c : Fin q, IsConnected (cells c)) ∧
          (∀ i : Fin m, P i ∈ cells (partOf i)) ∧
          (∀ h : MvPolynomial (Fin D) ℝ, h.totalDegree ≤ Δ →
            (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤
              C_cross * (k : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ))) ∧
          (∀ (s : ℕ) (S : Set (Fin D → ℝ)), HasBoundedDescriptionComplexity s Δ S →
            (({c : Fin q | Crosses S (cells c)}).ncard : ℝ) ≤
              (s : ℝ) * C_cross * (k : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ))) := by
  classical
  obtain ⟨C_q₀, C_cross₀, hCq₀, hCc₀, hopen⟩ := cor_polypartition_open_cap D hD 0 0 1 Δ
  let C_q : ℝ := 2 * C_q₀
  let C_cross : ℝ := (2 : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) * C_cross₀
  refine ⟨C_q, C_cross, by positivity, by positivity, fun m k P hk1 hkm ↦ ?_⟩
  have hM : 1 ≤ m / k := Nat.div_pos hkm.le (by omega)
  have huniv_comp : HasBoundedDescriptionComplexity 0 0 (Set.univ : Set (Fin D → ℝ)) :=
    ⟨Fin.elim0, fun _ ↦ True, fun j ↦ Fin.elim0 j, by ext x; simp⟩
  obtain ⟨q, partOf₀, cells, hq₀, hfib₀, hconn, _, hmem₀, hcr₀⟩ :=
    hopen Set.univ isOpen_univ isConnected_univ huniv_comp P Finset.univ
      (fun _ _ ↦ Set.mem_univ _) hM
  let partOf : Fin m → Fin q := fun i ↦ partOf₀ ⟨i, Finset.mem_univ i⟩
  have hκ_le : max 1 (((Finset.univ : Finset (Fin m)).card : ℝ) / ((m / k : ℕ) : ℝ)) ≤
      2 * (k : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine max_le (by exact_mod_cast (show 1 ≤ 2 * k by omega)) ?_
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m / k : ℕ) : ℝ))]
    have hnat : m ≤ 2 * k * (m / k) := by
      have h1 := Nat.div_add_mod m k
      have h2 := Nat.mod_lt m (by omega : 0 < k)
      nlinarith
    have hR : (m : ℝ) ≤ 2 * (k : ℝ) * ((m / k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_nn : 0 ≤ (1 : ℝ) - (1 : ℝ) / (D : ℝ) := by
    have : (1 : ℝ) / (D : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (D : ℝ))).mpr (by exact_mod_cast hD)
    linarith
  have hpoly : ∀ h : MvPolynomial (Fin D) ℝ, h.totalDegree ≤ Δ →
      (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤
        C_cross * (k : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) := by
    intro h hh_deg
    have hcomp : HasBoundedDescriptionComplexity 1 Δ (polyZeroSet h) := by
      refine ⟨fun _ ↦ h, fun sig ↦ sig 0 = SignType.zero, fun _ ↦ hh_deg, ?_⟩
      ext x; simp only [mem_polyZeroSet_iff, Set.mem_ofPred_eq]; exact sign_eq_zero_iff.symm
    have h1 := hcr₀ (polyZeroSet h) hcomp
    have h2 : (max 1 (((Finset.univ : Finset (Fin m)).card : ℝ) / ((m / k : ℕ) : ℝ))) ^
        ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) ≤
        (2 : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) * (k : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) := by
      rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg k)]
      exact Real.rpow_le_rpow (by positivity) hκ_le hexp_nn
    calc (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ)
        ≤ C_cross₀ * (max 1 (((Finset.univ : Finset (Fin m)).card : ℝ) / ((m / k : ℕ) : ℝ))) ^
            ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) := h1
      _ ≤ C_cross₀ * ((2 : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) *
            (k : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hCc₀.le
      _ = C_cross * (k : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (D : ℝ)) := by dsimp only [C_cross]; ring
  refine ⟨q, partOf, cells, ?_, ?_, hconn, fun i ↦ hmem₀ ⟨i, Finset.mem_univ i⟩, hpoly,
    fun s S hS ↦ by
      have := card_crossed_semialg_le_of_poly hconn hpoly hS
      simpa [mul_assoc] using this⟩
  · calc (q : ℝ) ≤ C_q₀ * max 1 (((Finset.univ : Finset (Fin m)).card : ℝ) / ((m / k : ℕ) : ℝ)) :=
          hq₀
      _ ≤ C_q₀ * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hκ_le hCq₀.le
      _ = C_q * (k : ℝ) := by dsimp only [C_q]; ring
  · intro c
    have hsub : {i : Fin m | partOf i = c} ⊆
        Subtype.val '' {j : (Finset.univ : Finset (Fin m)) | partOf₀ j = c} := fun i hi ↦
      ⟨⟨i, Finset.mem_univ i⟩, hi, rfl⟩
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans (hfib₀ c)

end MainTheorem

end

end Papers.arxiv_2504_05861
