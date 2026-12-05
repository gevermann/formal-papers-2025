module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Erin Meger, "Cops and
   Robbers on Graphs with Path Constraints", arXiv:2509.10941v1,
   https://arxiv.org/abs/2509.10941v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10941.CliqueSub
public import Papers.arxiv_2509_10941.EFree
public import Papers.arxiv_2509_10941.PathClawButterfly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Main Results and Non-Vacuity Witnesses for `arXiv:2509.10941`

This module combines `theorem_1_3_path_to_claw_reduction` (`CliqueSub.lean`) and
`theorem_1_2_path_claw_butterfly_free` (`PathClawButterfly.lean`) to prove **Theorem 1.4**
(`\label{Thm: main longest path}`) of Alexander Clow and Erin Meger, *Cops and Robbers on Graphs
with Path Constraints* (`arXiv:2509.10941`), together with an infinite-graph strengthening and
concrete non-degenerate joint-hypothesis witnesses on `cycleGraph 6` and
`cliqueSubstitution (cycleGraph 4)`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

/-! ### 1. Theorem 1.4: Cop Number Bounded by Longest Path Order -/

section Theorem1_4

/-- **Theorem 1.4** (`\label{Thm: main longest path}`): if `G` is a finite connected graph whose
longest path has order `p`, then `c(G) ≤ ⌈2p / 3⌉ + 3`. -/
theorem theorem_1_4_main_longest_path {V : Type*} [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hconn : G.Connected) (hp : G.longestPathOrder = p) :
    G.copNumber ≤ (⌈(2 * (p : ℚ)) / 3⌉₊ + 3 : ℕ) := by
  have hfin_cop : G.copNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.copNumber_le_natCard)
  set t : ℕ := G.copNumber.toNat
  have ht_eq : (t : ℕ∞) = G.copNumber := ENat.natCast_toNat hfin_cop
  obtain ⟨W, _, H, hHconn, hHP, hHclaw, hHbfly, hHC4, hHC5, htH⟩ :=
    theorem_1_3_path_to_claw_reduction hconn hp (le_of_eq ht_eq)
  have hHbound :=
    theorem_1_2_path_claw_butterfly_free hHconn hHP hHclaw hHbfly hHC4 hHC5
  have hq : (((2 * p + 1 : ℕ) : ℚ) - 1) / 3 = (2 * (p : ℚ)) / 3 := by
    push_cast
    ring
  rw [hq] at hHbound
  exact ht_eq ▸ htH.trans hHbound

/-- General (possibly infinite) form of **Theorem 1.4**: if `G` is any connected graph containing
no path of order exceeding `p`, then `c(G) ≤ ⌈2p / 3⌉ + 3`. -/
theorem theorem_1_4_main_longest_path_of_forall {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (hconn : G.Connected) (hp : ∀ m : ℕ, G.HasPathOfOrder m → m ≤ p) :
    G.copNumber ≤ (⌈(2 * (p : ℚ)) / 3⌉₊ + 3 : ℕ) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨v₀⟩ := hconn.nonempty
    have hcop1 : G.copNumber ≤ 1 :=
      le_of_eq (G.copNumber_eq_one_of_universal (u := v₀) fun v hv ↦
        (hv (Subsingleton.elim v v₀)).elim)
    exact hcop1.trans (by exact_mod_cast (by omega : 1 ≤ ⌈(2 * (p : ℚ)) / 3⌉₊ + 3))
  · have hHconn : (cliqueSubstitution G).Connected := cliqueSubstitution_connected hconn
    have hHP := lemma_4_3_cliqueSub_induced_paths_of_forall hp
    have hHbound := theorem_1_2_path_claw_butterfly_free hHconn hHP
      (cliqueSubstitution_clawFree G) (cliqueSubstitution_butterflyFree G)
      (lemma_4_2_cliqueSub_c4_free G) (lemma_4_2_cliqueSub_c5_free G)
    have hq : (((2 * p + 1 : ℕ) : ℚ) - 1) / 3 = (2 * (p : ℚ)) / 3 := by
      push_cast
      ring
    rw [hq] at hHbound
    exact (lemma_4_4_cliqueSub_copNumber_of_connected hconn).trans hHbound

end Theorem1_4

/-! ### 2. Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

private lemma cycleGraph_four_connected : (cycleGraph 4).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have h0 : ∀ x : Fin 4, (cycleGraph 4).Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact .refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (h0 u).symm.trans (h0 v)

private lemma cycleGraph_four_longestPathOrder : (cycleGraph 4).longestPathOrder = 4 := by
  apply le_antisymm
  · exact (cycleGraph 4).longestPathOrder_le_natCard.trans (by simp)
  · have h4 : (cycleGraph 4).HasPathOfOrder 4 := by
      rw [SimpleGraph.hasPathOfOrder_iff]
      have h01 : (cycleGraph 4).Adj 0 1 := by decide
      have h12 : (cycleGraph 4).Adj 1 2 := by decide
      have h23 : (cycleGraph 4).Adj 2 3 := by decide
      let w : (cycleGraph 4).Walk 0 3 := .cons h01 (.cons h12 (.cons h23 .nil))
      refine ⟨0, 3, w, ?_, rfl⟩
      rw [Walk.isPath_def]
      simp [w]
    exact h4.le_longestPathOrder

/-- Non-degenerate joint-hypothesis witness for **Theorems 1.2, 1.3, 1.4, and 1.5**:
`cliqueSubstitution (cycleGraph 4)` is a finite connected `(P_9, claw, butterfly, C_4, C_5)`-free
(and hence `E`-free) graph with cop number at least `2` (so not 1-cop-win), demonstrating that
every theorem's hypotheses are jointly inhabited on genuine nontrivial graphs with `c(H) ≥ 2`. -/
theorem witness_cliqueSub_cycleGraph_four :
    let H := cliqueSubstitution (cycleGraph 4)
    H.Connected ∧
    H.IsInducedSubgraphFree (pathGraph 9) ∧
    H.IsInducedSubgraphFree clawGraph ∧
    H.IsInducedSubgraphFree butterflyGraph ∧
    H.IsInducedSubgraphFree eGraph ∧
    H.IsInducedSubgraphFree (cycleGraph 4) ∧
    H.IsInducedSubgraphFree (cycleGraph 5) ∧
    (2 : ℕ∞) ≤ H.copNumber ∧
    H.copNumber ≤ 6 := by
  have hconn4 : (cycleGraph 4).Connected := cycleGraph_four_connected
  have hlp4 : (cycleGraph 4).longestPathOrder = 4 := cycleGraph_four_longestPathOrder
  have hHconn : (cliqueSubstitution (cycleGraph 4)).Connected :=
    cliqueSubstitution_connected hconn4
  have hHP : (cliqueSubstitution (cycleGraph 4)).IsInducedSubgraphFree (pathGraph 9) :=
    lemma_4_3_cliqueSub_induced_paths hlp4
  have hHclaw := cliqueSubstitution_clawFree (cycleGraph 4)
  have hHbfly := cliqueSubstitution_butterflyFree (cycleGraph 4)
  have hHE := isInducedSubgraphFree_eGraph_of_clawFree hHclaw
  have hHC4 := lemma_4_2_cliqueSub_c4_free (cycleGraph 4)
  have hHC5 := lemma_4_2_cliqueSub_c5_free (cycleGraph 4)
  have hcop_lo : (2 : ℕ∞) ≤ (cliqueSubstitution (cycleGraph 4)).copNumber := by
    rw [← SimpleGraph.copNumber_cycleGraph_four]
    exact lemma_4_4_cliqueSub_copNumber_of_connected hconn4
  have hcop_hi : (cliqueSubstitution (cycleGraph 4)).copNumber ≤ 6 := by
    have hb := theorem_1_2_path_claw_butterfly_free hHconn hHP hHclaw hHbfly hHC4 hHC5
    have hval : ⌈((9 : ℚ) - 1) / 3⌉₊ + 3 = 6 := by
      have h := ceil_sub_one_div_three 9 (by omega)
      norm_num at h ⊢
      omega
    simpa [hval] using hb
  exact ⟨hHconn, hHP, hHclaw, hHbfly, hHE, hHC4, hHC5, hcop_lo, hcop_hi⟩

/-- Concrete non-vacuity witness for `IsOneThirdSaturating` on a 6-vertex path (`{0, 2, 5}`). -/
theorem witness_isOneThirdSaturating_six :
    IsOneThirdSaturating ({(0 : Fin 6), 2, 5} : Set (Fin 6)) := by
  rw [isOneThirdSaturating_iff]
  intro i hi
  have hi5 : i < 5 := by omega
  interval_cases i
  · exact .inl (by simp)
  · exact .inr (.inl (by simp))
  · exact .inl (by simp)
  · exact .inr (.inr ⟨by omega, by omega, by simp, by simp⟩)
  · exact .inr (.inl (by simp))

end NonVacuityWitnesses

end Papers.arxiv_2509_10941
