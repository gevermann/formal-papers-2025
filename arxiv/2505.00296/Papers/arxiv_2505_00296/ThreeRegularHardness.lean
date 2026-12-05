module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.MinBisection3Reg
public import Papers.arxiv_2505_00296.VcBipHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of OHAAN on 3-Regular Graphs with Identical Preferences (`thm:3reg-hard`)

This module formalizes **Theorem 4 (`thm:3reg-hard`, `aspects-graphs.tex:197`)** together with its
two supporting claims:
- **Claim `clm:half-vs-equiv` (`aspects-graphs.tex:214`)**: `clm_half_vs_equiv`.
- **Claim `clm:half-exact` (`aspects-graphs.tex:223`)**: `clm_half_exact`.
- **Theorem 4 (`thm:3reg-hard`, `aspects-graphs.tex:197`)**: `thm_3reg_hard` — **OHAAN** is
  `NP`-hard even when the agent graph `G_A` is 3-regular, `|A| = |H|`, and all agents have
  identical preferences (`P_a = P_{a'}`).

The proof is completely unconditional under standard Lean axioms, composing the paper's reduction
from `1/2`-Vertex Separator on 3-regular graphs with the unconditional polynomial-time reduction
from `SimpleMaxCut` (`Cslib.Complexity.SimpleMaxCut_npHard`) established in `MinBisection3Reg.lean`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

private theorem range_eq_map_finRange' (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-! ## Claims `clm:half-vs-equiv` and `clm:half-exact` (`aspects-graphs.tex:214,223`) -/

/-- Any 3-regular finite graph has an even number of vertices (by the handshaking lemma). -/
theorem even_of_three_regular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin n, G.degree v = 3) : 2 ∣ n := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3n : ∑ v : Fin n, G.degree v = 3 * n := by
    simp [hreg, Nat.mul_comm]
  rw [h3n] at hsum
  exact ⟨G.edgeFinset.card - n, by omega⟩

/-- **Claim `clm:half-vs-equiv` (`aspects-graphs.tex:214`)**: For a 3-regular graph `G`, `(G, k)`
and `(G, 2 * (k / 2))` are equivalent instances of the `1/2`-Vertex Separator problem. -/
theorem clm_half_vs_equiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin n, G.degree v = 3) (k : ℕ) :
    HasHalfVertexSeparator G k ↔ HasHalfVertexSeparator G (2 * (k / 2)) := by
  constructor
  · rintro ⟨S, S₁, S₂, h1, h2, h3, huniv, hSc, h12, hno⟩
    obtain ⟨m, hm⟩ := even_of_three_regular G hreg
    have htot : S.card + S₁.card + S₂.card = n := by
      have ha := Finset.card_union_of_disjoint h1
      have hdisj : Disjoint (S ∪ S₁) S₂ := Finset.disjoint_union_left.mpr ⟨h2, h3⟩
      have hb := Finset.card_union_of_disjoint hdisj
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hb
      omega
    exact ⟨S, S₁, S₂, h1, h2, h3, huniv, by omega, h12, hno⟩
  · rintro ⟨S, S₁, S₂, h1, h2, h3, huniv, hSc, h12, hno⟩
    exact ⟨S, S₁, S₂, h1, h2, h3, huniv, by omega, h12, hno⟩

/-- **Claim `clm:half-exact` (`aspects-graphs.tex:223`)**: If a 3-regular graph `G` on `n` vertices
admits a `1/2`-vertex separator of size at most `2 * (k / 2)` (with `2 * (k / 2) ≤ n`), then it
admits one of size *exact* `2 * (k / 2)`. -/
theorem clm_half_exact {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin n, G.degree v = 3) (k : ℕ) (hkn : 2 * (k / 2) ≤ n)
    (hsep : HasHalfVertexSeparator G (2 * (k / 2))) :
    ∃ S S₁ S₂ : Finset (Fin n),
      Disjoint S S₁ ∧ Disjoint S S₂ ∧ Disjoint S₁ S₂ ∧
      S ∪ S₁ ∪ S₂ = Finset.univ ∧
      S.card = 2 * (k / 2) ∧ S₁.card = S₂.card ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
  obtain ⟨S', S₁', S₂', h1, h2, h3, huniv, hSc, h12, hno⟩ := hsep
  obtain ⟨m, hm⟩ := even_of_three_regular G hreg
  have htot : S'.card + S₁'.card + S₂'.card = n := by
    have ha := Finset.card_union_of_disjoint h1
    have hdisj : Disjoint (S' ∪ S₁') S₂' := Finset.disjoint_union_left.mpr ⟨h2, h3⟩
    have hb := Finset.card_union_of_disjoint hdisj
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hb
    omega
  let γ := S₁'.card - (n / 2 - k / 2)
  have hγ_le1 : γ ≤ S₁'.card := Nat.sub_le _ _
  have hγ_le2 : γ ≤ S₂'.card := by omega
  obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hγ_le1
  obtain ⟨X₂, hX₂_sub, hX₂_card⟩ := Finset.exists_subset_card_eq hγ_le2
  let S := S' ∪ X₁ ∪ X₂
  let S₁ := S₁' \ X₁
  let S₂ := S₂' \ X₂
  have hSX1 : Disjoint S' X₁ := h1.mono_right hX₁_sub
  have hSX2 : Disjoint S' X₂ := h2.mono_right hX₂_sub
  have hX1X2 : Disjoint X₁ X₂ := h3.mono hX₁_sub hX₂_sub
  refine ⟨S, S₁, S₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨h1.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩,
      (h3.symm.mono hX₂_sub Finset.sdiff_subset)⟩
  · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨h2.mono_right Finset.sdiff_subset, h3.mono hX₁_sub Finset.sdiff_subset⟩,
      Finset.disjoint_sdiff⟩
  · exact h3.mono Finset.sdiff_subset Finset.sdiff_subset
  · ext u
    have hu : u ∈ S' ∪ S₁' ∪ S₂' := huniv ▸ Finset.mem_univ u
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true, S, S₁, S₂] at hu ⊢
    by_cases hA : u ∈ X₁ <;> by_cases hB : u ∈ X₂ <;> tauto
  · have hdisj12 : Disjoint (S' ∪ X₁) X₂ := Finset.disjoint_union_left.mpr ⟨hSX2, hX1X2⟩
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hSX1,
      hX₁_card, hX₂_card]
    omega
  · rw [Finset.card_sdiff_of_subset hX₁_sub, Finset.card_sdiff_of_subset hX₂_sub,
      hX₁_card, hX₂_card, h12]
  · intro u hu v hv
    exact hno u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv)

/-! ## Paper's Reduction: 1/2-Vertex Separator on 3-Regular Graphs → OHAAN -/

/-- The GHA instance built from a graph `G` on `Fin n` and target `k` in Theorem 4
(`aspects-graphs.tex:203-212`): `A = H = Fin n`, agent graph `G`, and every agent prefers the
same `t = n / 2 - k / 2` houses `{0, ..., t - 1}`. -/
@[expose] def halfVSToOHAANInstance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : GHAInstance where
  numAgents := n
  numHouses := n
  adj u v := decide (G.Adj u v)
  adj_symm u v := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact G.adj_comm u v
  adj_loopless u := by simp
  pref _ h := decide (h.val < n / 2 - k / 2)

private theorem halfVSToOHAANInstance_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (v : Fin (halfVSToOHAANInstance G k).numAgents) :
    (halfVSToOHAANInstance G k).graph.degree v = G.degree ⟨v.val, v.isLt⟩ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => (⟨u.val, u.isLt⟩ : Fin n)) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact decide_eq_true_eq.mp hu
  · intro u₁ _ u₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    refine ⟨⟨u.val, u.isLt⟩, ?_, Fin.ext rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    change decide (G.Adj ⟨v.val, v.isLt⟩ ⟨u.val, u.isLt⟩) = true
    exact decide_eq_true_eq.mpr hu

/-- Correctness of the paper's reduction (`aspects-graphs.tex:248-261`): for any 3-regular graph
`G` on `Fin n` and any `k : ℕ`, `⟨halfVSToOHAANInstance G k, 2 * (k / 2)⟩ ∈ OHAAN ↔
HasHalfVertexSeparator G k`. -/
theorem halfVSToOHAAN_mem_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin n, G.degree v = 3) (k : ℕ) :
    (⟨halfVSToOHAANInstance G k, 2 * (k / 2)⟩ : OHAANDecisionInstance) ∈ OHAAN ↔
      HasHalfVertexSeparator G k := by
  let t := n / 2 - k / 2
  let Hstar : Finset (Fin n) := Finset.univ.filter fun h : Fin n => h.val < t
  obtain ⟨m, hm⟩ := even_of_three_regular G hreg
  have hHstar_card : Hstar.card = t := by
    have ht_le : t ≤ n := by dsimp only [t]; omega
    trans (Finset.univ : Finset (Fin t)).card
    · refine Finset.card_bij (fun (h : Fin n) hh =>
        (⟨h.val, (Finset.mem_filter.mp hh).2⟩ : Fin t)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    · simp
  have hOHAAN_iff :
      (⟨halfVSToOHAANInstance G k, 2 * (k / 2)⟩ : OHAANDecisionInstance) ∈ OHAAN ↔
        ∃ φ : Fin n → Fin n, IsAllocation φ ∧ envy G (fun _ => Hstar) φ ≤ 2 * (k / 2) := by
    constructor
    · rintro ⟨φ, hφ_inj, hφ_envy⟩
      let φ' : Fin n → Fin n := fun a => ⟨(φ ⟨a.val, a.isLt⟩).val, (φ ⟨a.val, a.isLt⟩).isLt⟩
      refine ⟨φ', fun a₁ a₂ heq => ?_, ?_⟩
      · have h1 := hφ_inj (Fin.ext (Fin.mk.inj heq))
        exact Fin.ext (Fin.mk.inj h1)
      · have heq : envy (halfVSToOHAANInstance G k).graph
            (halfVSToOHAANInstance G k).prefs φ = envy G (fun _ => Hstar) φ' := by
          rw [envy_eq_card]
          refine Finset.card_bij (fun a _ => (⟨a.val, a.isLt⟩ : Fin n)) ?_ ?_ ?_
          · intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            rw [isEnvious_iff] at ha'
            obtain ⟨h1, a', h2, h3⟩ := ha'
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [isEnvious_iff]
            refine ⟨?_, ⟨a'.val, a'.isLt⟩, decide_eq_true_eq.mp h2, ?_⟩
            · intro hmem; apply h1
              rw [GHAInstance.mem_prefs_iff]
              exact decide_eq_true_eq.mpr (Finset.mem_filter.mp hmem).2
            · rw [GHAInstance.mem_prefs_iff] at h3
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true_eq.mp h3⟩
          · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            rw [isEnvious_iff] at ha'
            obtain ⟨h1, a', h2, h3⟩ := ha'
            refine ⟨⟨a.val, a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
            rw [isEnvious_iff]
            refine ⟨?_, ⟨a'.val, a'.isLt⟩, ?_, ?_⟩
            · intro hmem; apply h1
              rw [GHAInstance.mem_prefs_iff] at hmem
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true_eq.mp hmem⟩
            · change decide (G.Adj a a') = true
              exact decide_eq_true_eq.mpr h2
            · rw [GHAInstance.mem_prefs_iff]
              exact decide_eq_true_eq.mpr (Finset.mem_filter.mp h3).2
        dsimp only at hφ_envy
        omega
    · rintro ⟨φ', hφ'_inj, hφ'_envy⟩
      let φ : Fin (halfVSToOHAANInstance G k).numAgents →
          Fin (halfVSToOHAANInstance G k).numHouses :=
        fun a => ⟨(φ' ⟨a.val, a.isLt⟩).val, (φ' ⟨a.val, a.isLt⟩).isLt⟩
      refine ⟨φ, fun a₁ a₂ heq => ?_, ?_⟩
      · have h1 := hφ'_inj (Fin.ext (Fin.mk.inj heq))
        exact Fin.ext (Fin.mk.inj h1)
      · have heq : envy (halfVSToOHAANInstance G k).graph
            (halfVSToOHAANInstance G k).prefs φ = envy G (fun _ => Hstar) φ' := by
          rw [envy_eq_card]
          refine Finset.card_bij (fun a _ => (⟨a.val, a.isLt⟩ : Fin n)) ?_ ?_ ?_
          · intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            rw [isEnvious_iff] at ha'
            obtain ⟨h1, a', h2, h3⟩ := ha'
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [isEnvious_iff]
            refine ⟨?_, ⟨a'.val, a'.isLt⟩, decide_eq_true_eq.mp h2, ?_⟩
            · intro hmem; apply h1
              rw [GHAInstance.mem_prefs_iff]
              exact decide_eq_true_eq.mpr (Finset.mem_filter.mp hmem).2
            · rw [GHAInstance.mem_prefs_iff] at h3
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true_eq.mp h3⟩
          · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            rw [isEnvious_iff] at ha'
            obtain ⟨h1, a', h2, h3⟩ := ha'
            refine ⟨⟨a.val, a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
            rw [isEnvious_iff]
            refine ⟨?_, ⟨a'.val, a'.isLt⟩, ?_, ?_⟩
            · intro hmem; apply h1
              rw [GHAInstance.mem_prefs_iff] at hmem
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true_eq.mp hmem⟩
            · change decide (G.Adj a a') = true
              exact decide_eq_true_eq.mpr h2
            · rw [GHAInstance.mem_prefs_iff]
              exact decide_eq_true_eq.mpr (Finset.mem_filter.mp h3).2
        dsimp only
        omega
  rw [hOHAAN_iff]
  clear hOHAAN_iff
  constructor
  · -- Reverse direction (`aspects-graphs.tex:248-252`)
    rintro ⟨φ, hφ_inj, hφ_envy⟩
    by_cases hkn : n ≤ 2 * (k / 2)
    · exact (clm_half_vs_equiv G hreg k).mpr
        ⟨Finset.univ, ∅, ∅, by simp, by simp, by simp, by simp, by simpa using hkn, rfl, by simp⟩
    · have hkn_lt : 2 * (k / 2) ≤ n := by omega
      have ht_eq : 2 * t + 2 * (k / 2) = n := by dsimp only [t]; omega
      have hφ_bij : Function.Bijective φ :=
        ⟨hφ_inj, Finite.surjective_of_injective hφ_inj⟩
      let X : Finset (Fin n) := Finset.univ.filter fun a => φ a ∈ Hstar
      let J : Finset (Fin n) := Finset.univ.filter fun a => IsEnvious G (fun _ => Hstar) φ a
      have hX_card : X.card = t := by
        rw [← hHstar_card]
        refine Finset.card_bij (fun a _ => φ a)
          (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ heq => hφ_inj heq) ?_
        intro h hh
        obtain ⟨a, rfl⟩ := hφ_bij.2 h
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
      have hdisj_XJ : Disjoint X J := by
        rw [Finset.disjoint_filter]
        intro a _ haX haJ
        rw [isEnvious_iff] at haJ
        exact haJ.1 haX
      let Y : Finset (Fin n) := Finset.univ \ (X ∪ J)
      have hJ_le : J.card ≤ 2 * (k / 2) := hφ_envy
      have hY_card : Y.card = n - (t + J.card) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj_XJ, hX_card]
      have hpad_le : 2 * (k / 2) - J.card ≤ Y.card := by
        rw [hY_card]
        have h1 : t + J.card ≤ n := by linarith
        have h2 : (2 * (k / 2) - J.card) + (t + J.card) ≤ n := by
          have : 2 * (k / 2) - J.card + J.card = 2 * (k / 2) := Nat.sub_add_cancel hJ_le
          linarith
        exact Nat.le_sub_of_add_le h2
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hpad_le
      let J' := J ∪ P
      let Y' := Y \ P
      have hdisj_JP : Disjoint J P := by
        rw [Finset.disjoint_left]; intro a ha hp
        exact (Finset.mem_sdiff.mp (hP_sub hp)).2 (Finset.mem_union_right _ ha)
      have hdisj_J'X : Disjoint J' X := by
        rw [Finset.disjoint_union_left]
        refine ⟨hdisj_XJ.symm, ?_⟩
        rw [Finset.disjoint_left]; intro a hp ha
        exact (Finset.mem_sdiff.mp (hP_sub hp)).2 (Finset.mem_union_left _ ha)
      have hdisj_J'Y' : Disjoint J' Y' := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, Finset.disjoint_sdiff⟩
        rw [Finset.disjoint_left]; intro a ha hy
        exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hy)).2 (Finset.mem_union_right _ ha)
      have hdisj_XY' : Disjoint X Y' := by
        rw [Finset.disjoint_left]; intro a ha hy
        exact (Finset.mem_sdiff.mp (Finset.sdiff_subset hy)).2 (Finset.mem_union_left _ ha)
      rw [clm_half_vs_equiv G hreg k]
      refine ⟨J', X, Y', hdisj_J'X, hdisj_J'Y', hdisj_XY', ?_, ?_, ?_, ?_⟩
      · ext a
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true, J', Y', Y]
        by_cases h1 : a ∈ X <;> by_cases h2 : a ∈ J <;> by_cases h3 : a ∈ P <;> tauto
      · rw [Finset.card_union_of_disjoint hdisj_JP, hP_card, Nat.add_sub_of_le hJ_le]
      · rw [Finset.card_sdiff_of_subset hP_sub, hY_card, hP_card, hX_card, Nat.sub_sub]
        have hsum : t + J.card + (2 * (k / 2) - J.card) = t + 2 * (k / 2) := by
          have : J.card + (2 * (k / 2) - J.card) = 2 * (k / 2) := Nat.add_sub_of_le hJ_le
          linarith
        rw [hsum]
        exact Nat.eq_sub_of_add_eq (by linarith : t + (t + 2 * (k / 2)) = n)
      · intro u hu v hv hadj
        have huX : φ u ∈ Hstar := (Finset.mem_filter.mp hu).2
        have hvY : v ∈ Y := Finset.sdiff_subset hv
        have hv_not_XJ := (Finset.mem_sdiff.mp hvY).2
        have hv_not_X : φ v ∉ Hstar := fun h =>
          hv_not_XJ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hv_not_J : ¬ IsEnvious G (fun _ => Hstar) φ v := fun h =>
          hv_not_XJ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        apply hv_not_J
        rw [isEnvious_iff]
        exact ⟨hv_not_X, u, (G.adj_comm u v).mp hadj, huX⟩
  · -- Forward direction (`aspects-graphs.tex:253-260`)
    intro hsep
    by_cases hkn : n ≤ 2 * (k / 2)
    · refine ⟨id, Function.injective_id, ?_⟩
      have hle : envy G (fun _ => Hstar) id ≤ n := by
        calc envy G (fun _ => Hstar) id
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
          _ = n := by simp
      omega
    · have hkn_le : 2 * (k / 2) ≤ n := by omega
      have ht_eq : 2 * t + 2 * (k / 2) = n := by dsimp only [t]; omega
      have hsep2 := (clm_half_vs_equiv G hreg k).mp hsep
      obtain ⟨S, X, Y, hSX, hSY, hXY, huniv, hSc, hXYc, hno⟩ := clm_half_exact G hreg k hkn_le hsep2
      have htot : S.card + X.card + Y.card = n := by
        have ha := Finset.card_union_of_disjoint hSX
        have hdisj : Disjoint (S ∪ X) Y := Finset.disjoint_union_left.mpr ⟨hSY, hXY⟩
        have hb := Finset.card_union_of_disjoint hdisj
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hb
        linarith
      have hX_card : X.card = t := by linarith
      let Hrem : Finset (Fin n) := Finset.univ \ Hstar
      let Arem : Finset (Fin n) := Finset.univ \ X
      have hArem_card : Arem.card = Hrem.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), hX_card, hHstar_card]
      let e1 : X ≃ Hstar := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, hX_card, hHstar_card])
      let e2 : Arem ≃ Hrem := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, hArem_card])
      let φ : Fin n → Fin n := fun a =>
        if ha : a ∈ X then (e1 ⟨a, ha⟩).val
        else (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).val
      have hφ_inj : IsAllocation φ := by
        intro a₁ a₂ heq
        by_cases h1 : a₁ ∈ X <;> by_cases h2 : a₂ ∈ X
        · simp only [φ, h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
        · simp only [φ, h1, h2, ↓reduceDIte] at heq
          have hm1 : (e1 ⟨a₁, h1⟩).val ∈ Hstar := (e1 ⟨a₁, h1⟩).property
          have ha2 : a₂ ∈ Arem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩
          have hm2 : (e2 ⟨a₂, ha2⟩).val ∉ Hstar := (Finset.mem_sdiff.mp (e2 ⟨a₂, ha2⟩).property).2
          exact absurd (heq ▸ hm1) hm2
        · simp only [φ, h1, h2, ↓reduceDIte] at heq
          have ha1 : a₁ ∈ Arem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
          have hm1 : (e2 ⟨a₁, ha1⟩).val ∉ Hstar := (Finset.mem_sdiff.mp (e2 ⟨a₁, ha1⟩).property).2
          have hm2 : (e1 ⟨a₂, h2⟩).val ∈ Hstar := (e1 ⟨a₂, h2⟩).property
          exact absurd (heq.symm ▸ hm2) hm1
        · simp only [φ, h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
      refine ⟨φ, hφ_inj, ?_⟩
      have hsub : (Finset.univ.filter fun a : Fin n => IsEnvious G (fun _ => Hstar) φ a) ⊆ S := by
        intro a ha
        have hmem : a ∈ S ∪ X ∪ Y := huniv ▸ Finset.mem_univ a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at ha
        obtain ⟨ha_not_pref, a', hadj, ha'_pref⟩ := ha
        have ha_not_X : a ∉ X := by
          intro hX
          apply ha_not_pref
          have hφa : φ a = (e1 ⟨a, hX⟩).val := by simp only [φ, hX, ↓reduceDIte]
          rw [hφa]
          exact (e1 ⟨a, hX⟩).property
        have ha'_in_X : a' ∈ X := by
          by_contra hnot
          have ha' : a' ∈ Arem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          have hφa' : φ a' = (e2 ⟨a', ha'⟩).val := by
            simp only [φ, hnot, ↓reduceDIte]
          rw [hφa'] at ha'_pref
          exact (Finset.mem_sdiff.mp (e2 ⟨a', ha'⟩).property).2 ha'_pref
        have ha_not_Y : a ∉ Y := fun hY =>
          hno a' ha'_in_X a hY ((G.adj_comm a a').mp hadj)
        simp only [Finset.mem_union] at hmem
        tauto
      calc envy G (fun _ => Hstar) φ ≤ S.card := Finset.card_le_card hsub
        _ = 2 * (k / 2) := hSc

private theorem halfVSToOHAAN_mem_iff_two_mul {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : ∀ v : Fin n, G.degree v = 3) (b : ℕ) :
    (⟨halfVSToOHAANInstance G (2 * b), 2 * b⟩ : OHAANDecisionInstance) ∈ OHAAN ↔
      HasHalfVertexSeparator G (2 * b) := by
  have h := halfVSToOHAAN_mem_iff G hreg (2 * b)
  have h2b : 2 * (2 * b / 2) = 2 * b := by omega
  rwa [h2b] at h

/-! ## Trivial 3-Regular YES/NO Instances & Unconditional Polynomial-Time Reduction -/

/-- Fixed 3-regular YES-instance (`K_4`, `n = m = 4`, empty preferences, target `0`). -/
@[expose] def trivialYes3Reg : OHAANDecisionInstance :=
  ⟨{ numAgents := 4
     numHouses := 4
     adj u v := decide (u ≠ v)
     adj_symm u v := by rw [Bool.eq_iff_iff]; simp [ne_comm]
     adj_loopless u := by simp
     pref _ _ := false }, 0⟩

/-- Fixed 3-regular NO-instance (`K_4`, `n = m = 4`, house `0` preferred by all agents,
target `2`). -/
@[expose] def trivialNo3Reg : OHAANDecisionInstance :=
  ⟨{ numAgents := 4
     numHouses := 4
     adj u v := decide (u ≠ v)
     adj_symm u v := by rw [Bool.eq_iff_iff]; simp [ne_comm]
     adj_loopless u := by simp
     pref _ h := decide (h.val = 0) }, 2⟩

private theorem k4_degree_three (x : GHAInstance) (hn : x.numAgents = 4)
    (hadj : ∀ u v : Fin x.numAgents, x.adj u v = decide (u ≠ v)) :
    ∀ v : Fin x.numAgents, x.graph.degree v = 3 := by
  intro v
  have hnb : x.graph.neighborFinset v = Finset.univ.erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    change x.adj v u = true ↔ u ≠ v ∧ u ∈ Finset.univ
    rw [hadj v u, decide_eq_true_eq]
    simp [ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hn]

private theorem trivialYes3Reg_spec :
    trivialYes3Reg ∈ OHAANRestricted (fun x =>
      (∀ v : Fin x.numAgents, x.graph.degree v = 3) ∧
      x.numAgents = x.numHouses ∧
      ∀ a a' : Fin x.numAgents, x.prefs a = x.prefs a') := by
  refine ⟨⟨k4_degree_three _ rfl (fun _ _ => rfl), rfl, fun _ _ => rfl⟩,
    ⟨fun a => ⟨a.val, a.isLt⟩, fun _ _ h => Fin.ext (Fin.mk.inj h), ?_⟩⟩
  have h0 : envy trivialYes3Reg.inst.graph trivialYes3Reg.inst.prefs
      (fun a => ⟨a.val, a.isLt⟩) = 0 := by
    rw [envy_eq_card]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _ h
    rw [isEnvious_iff] at h
    obtain ⟨_, _, _, hp⟩ := h
    rw [GHAInstance.mem_prefs_iff] at hp
    exact Bool.false_ne_true hp
  omega

private theorem trivialNo3Reg_not_mem : trivialNo3Reg ∉ OHAAN := by
  rintro ⟨φ, hφ_inj, hφ_envy⟩
  have hsurj : Function.Surjective φ := Finite.surjective_of_injective hφ_inj
  obtain ⟨u, hu⟩ := hsurj ⟨0, by decide⟩
  have hsub : (Finset.univ.erase u) ⊆ Finset.univ.filter fun a =>
      IsEnvious trivialNo3Reg.inst.graph trivialNo3Reg.inst.prefs φ a := by
    intro a ha
    have hau : a ≠ u := (Finset.mem_erase.mp ha).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isEnvious_iff ..).mpr ⟨?_, u, ?_, ?_⟩⟩
    · intro hp
      rw [GHAInstance.mem_prefs_iff] at hp
      have h0 : (φ a).val = 0 := decide_eq_true_eq.mp hp
      exact hau (hφ_inj (by rw [hu]; exact Fin.ext h0))
    · change decide (a ≠ u) = true; simp [hau]
    · rw [hu, GHAInstance.mem_prefs_iff]; rfl
  have h3 : 3 ≤ envy trivialNo3Reg.inst.graph trivialNo3Reg.inst.prefs φ := by
    have hcard : (Finset.univ.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
    exact hcard ▸ Finset.card_le_card hsub
  change envy _ _ _ ≤ 2 at hφ_envy
  omega

/-- Total polynomial-time reduction `SimpleMaxCutInstance → OHAANDecisionInstance` for Theorem 4. -/
@[expose] def maxCutTo3RegOHAAN (x : SimpleMaxCutInstance) : OHAANDecisionInstance :=
  let n := x.graph.distinctVertices.length
  if x.bound = 0 then trivialYes3Reg
  else if n = 0 then trivialNo3Reg
  else if x.bound ≤ n * n then
    let b := n * n - x.bound
    let R := cub3Graph (minBisGraph (graphOnFin x.graph)) b
    ⟨halfVSToOHAANInstance R (2 * b), 2 * b⟩
  else trivialNo3Reg

private def maxCutTo3RegOHAANRaw (x : SimpleMaxCutInstance) : GHAInstance.RawGHA × ℕ :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  if decide (x.bound = 0) then (trivialYes3Reg.inst.toRaw, 0)
  else if decide (n = 0) then (trivialNo3Reg.inst.toRaw, 2)
  else if decide (x.bound ≤ n * n) then
    let b := n * n - min x.bound (n * n)
    let Ntot := cub3NumVerts (2 * n) b
    let adjH : ℕ → ℕ → Bool := fun a c =>
      decide (a ≠ c) &&
        !(decide (a < n) && decide (c < n) &&
          x.graph.adjBool (vs.getD a 0) (vs.getD c 0))
    let adjB : List Bool :=
      (List.range Ntot).flatMap fun u =>
        (List.range Ntot).map fun v => cub3AdjNat (2 * n) adjH b u v
    let t := Ntot / 2 - b
    let prefB : List Bool :=
      (List.range Ntot).flatMap fun _ =>
        (List.range Ntot).map fun h => decide (h < t)
    (((Ntot, Ntot), (adjB, prefB)), 2 * b)
  else (trivialNo3Reg.inst.toRaw, 2)

private theorem maxCutTo3RegOHAANRaw_eq (x : SimpleMaxCutInstance) :
    maxCutTo3RegOHAANRaw x =
      ((maxCutTo3RegOHAAN x).inst.toRaw, (maxCutTo3RegOHAAN x).target) := by
  unfold maxCutTo3RegOHAANRaw maxCutTo3RegOHAAN
  dsimp only
  simp only [decide_eq_true_eq]
  split_ifs with h0 hn hle
  · rfl
  · rfl
  · have hmin : min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length) =
        x.bound := Nat.min_eq_left hle
    rw [hmin]
    set n := x.graph.distinctVertices.length
    set b := n * n - x.bound
    set Ntot := cub3NumVerts (2 * n) b
    have hcongr : ∀ a c, a < 2 * n → c < 2 * n →
        (decide (a ≠ c) &&
          !(decide (a < n) && decide (c < n) &&
            x.graph.adjBool (x.graph.distinctVertices.getD a 0)
              (x.graph.distinctVertices.getD c 0))) =
        (if ha : a < 2 * n then
          if hc : c < 2 * n then
            decide ((minBisGraph (graphOnFin x.graph)).Adj ⟨a, ha⟩ ⟨c, hc⟩)
          else false
        else false) := by
      intro a c ha hc
      simp only [ha, hc, ↓reduceDIte]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_true_eq, decide_eq_false_iff_not]
      change (a ≠ c ∧ ((¬ a < n ∨ ¬ c < n) ∨
          x.graph.adjBool (x.graph.distinctVertices.getD a 0)
            (x.graph.distinctVertices.getD c 0) = false)) ↔
        (⟨a, ha⟩ : Fin (2 * n)) ≠ ⟨c, hc⟩ ∧
          ¬ ∃ ha' : a < n, ∃ hc' : c < n, (graphOnFin x.graph).Adj ⟨a, ha'⟩ ⟨c, hc'⟩
      constructor
      · rintro ⟨hne, hna⟩
        refine ⟨fun h => hne (Fin.mk.inj h), ?_⟩
        rintro ⟨ha', hc', hadj⟩
        rcases hna with (h1 | h2) | hf
        · exact h1 ha'
        · exact h2 hc'
        · rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hc'] at hf
          change x.graph.adjBool (x.graph.distinctVertices[a]'ha')
            (x.graph.distinctVertices[c]'hc') = true at hadj
          rw [hf] at hadj; exact Bool.false_ne_true hadj
      · rintro ⟨hne, hna⟩
        refine ⟨fun h => hne (Fin.ext h), ?_⟩
        by_cases ha' : a < n
        · by_cases hc' : c < n
          · right
            rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hc', Bool.eq_false_iff]
            intro hadj; exact hna ⟨ha', hc', hadj⟩
          · left; right; exact hc'
        · left; left; exact ha'
    have hdiv2 : 2 * b / 2 = b := by omega
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
    · change (List.range Ntot).flatMap (fun u => (List.range Ntot).map fun v =>
          cub3AdjNat (2 * n) _ b u v) =
        (List.finRange Ntot).flatMap fun u => (List.finRange Ntot).map fun v =>
          decide ((cub3Graph (minBisGraph (graphOnFin x.graph)) b).Adj u v)
      rw [range_eq_map_finRange' Ntot, List.flatMap_map]
      refine List.flatMap_congr fun u _ => ?_
      rw [List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_apply]
      rw [cub3AdjNat_congr hcongr b u.val v.val]
      change cub3AdjNat _ _ b u.val v.val = decide (cub3AdjNat _ _ b u.val v.val = true)
      cases cub3AdjNat (2 * n) (fun a c =>
        if ha : a < 2 * n then
          if hc : c < 2 * n then
            decide ((minBisGraph (graphOnFin x.graph)).Adj ⟨a, ha⟩ ⟨c, hc⟩)
          else false
        else false) b u.val v.val <;> rfl
    · change (List.range Ntot).flatMap (fun _ => (List.range Ntot).map fun h =>
          decide (h < Ntot / 2 - b)) =
        (List.finRange Ntot).flatMap fun _ => (List.finRange Ntot).map fun h =>
          decide (h.val < Ntot / 2 - 2 * b / 2)
      rw [hdiv2, range_eq_map_finRange' Ntot, List.flatMap_map]
      refine List.flatMap_congr fun _ _ => ?_
      rw [List.map_map]
      rfl
  · rfl

private theorem computableInPolyTime_maxCutTo3RegOHAANRaw :
    ComputableInPolyTime maxCutTo3RegOHAANRaw encSimpleMaxCut
      (encPair GHAInstance.encRawGHA encNat) := by
  have hx_vs : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := by fun_prop
  have hx_n : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (ComputableInPolyTime.length_list encNat).comp hx_vs
  have hx_n2 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        x.graph.distinctVertices.length * x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := ComputableInPolyTime.unary_mul.comp (hx_n.prod hx_n)
  have hx_N : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => 2 * x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const 2).prod hx_n)
  have hx_K : ComputableInPolyTime (fun x : SimpleMaxCutInstance => x.bound)
      encSimpleMaxCut encNat := by fun_prop
  have hx_b := computableInPolyTime_maxCutBisBound
  have hx_L : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        cub3RingLen (2 * x.graph.distinctVertices.length)
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length -
            min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
      encSimpleMaxCut encUnary := by
    simp_rw [cub3RingLen_eq]
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hx_N)).prod
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 4).prod hx_b)))).prod
        (ComputableInPolyTime.const 6))
  have hx_Ntot : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        cub3NumVerts (2 * x.graph.distinctVertices.length)
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length -
            min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
      encSimpleMaxCut encUnary := by
    simp_rw [cub3NumVerts_eq]
    exact ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.unary_mul.comp (hx_N.prod hx_L)).prod hx_L)
  have hx_range : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        List.range (cub3NumVerts (2 * x.graph.distinctVertices.length)
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length -
            min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length))))
      encSimpleMaxCut (encList encUnary) := ComputableInPolyTime.range.comp hx_Ntot
  have hx_t : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        cub3NumVerts (2 * x.graph.distinctVertices.length)
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length -
            min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length)) / 2 -
          (x.graph.distinctVertices.length * x.graph.distinctVertices.length -
            min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
      encSimpleMaxCut encUnary :=
    ComputableInPolyTime.unary_sub.comp
      ((computableInPolyTime_unary_div.comp
        (hx_Ntot.prod (ComputableInPolyTime.const 2))).prod hx_b)
  have hadjB : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let vs := x.graph.distinctVertices
        let n := vs.length
        let b := n * n - min x.bound (n * n)
        let adjH : ℕ → ℕ → Bool := fun a c =>
          decide (a ≠ c) &&
            !(decide (a < n) && decide (c < n) &&
              x.graph.adjBool (vs.getD a 0) (vs.getD c 0))
        (List.range (cub3NumVerts (2 * n) b)).flatMap fun u =>
          (List.range (cub3NumVerts (2 * n) b)).map fun v => cub3AdjNat (2 * n) adjH b u v)
      encSimpleMaxCut encBits := by
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWithInput hx_range ?_)
    let encP := encPair encSimpleMaxCut encUnary
    have hp_rng := hx_range.comp (ComputableInPolyTime.fst encSimpleMaxCut encUnary)
    refine ComputableInPolyTime.mapWithInput hp_rng ?_
    exact computableInPolyTime_cub3AdjNat_maxCut.comp
      (((ComputableInPolyTime.fst encSimpleMaxCut encUnary).comp
          (ComputableInPolyTime.fst encP encUnary)).prod
        (((ComputableInPolyTime.snd encSimpleMaxCut encUnary).comp
            (ComputableInPolyTime.fst encP encUnary)).prod
          (ComputableInPolyTime.snd encP encUnary)))
  have hprefB : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let n := x.graph.distinctVertices.length
        let b := n * n - min x.bound (n * n)
        let Ntot := cub3NumVerts (2 * n) b
        (List.range Ntot).flatMap fun _ => (List.range Ntot).map fun h => decide (h < Ntot / 2 - b))
      encSimpleMaxCut encBits := by
    refine (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.flatMapWithInput hx_range ?_)
    let encP := encPair encSimpleMaxCut encUnary
    have hp_rng := hx_range.comp (ComputableInPolyTime.fst encSimpleMaxCut encUnary)
    have hp_t := hx_t.comp (ComputableInPolyTime.fst encSimpleMaxCut encUnary)
    refine ComputableInPolyTime.mapWithInput hp_rng ?_
    exact ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.snd encP encUnary).prod
        (hp_t.comp (ComputableInPolyTime.fst encP encUnary)))
  have h2b : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        2 * (x.graph.distinctVertices.length * x.graph.distinctVertices.length -
          min x.bound (x.graph.distinctVertices.length * x.graph.distinctVertices.length)))
      encSimpleMaxCut encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hx_b))
  have hmain : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        let vs := x.graph.distinctVertices
        let n := vs.length
        let b := n * n - min x.bound (n * n)
        let Ntot := cub3NumVerts (2 * n) b
        let adjH : ℕ → ℕ → Bool := fun a c =>
          decide (a ≠ c) &&
            !(decide (a < n) && decide (c < n) &&
              x.graph.adjBool (vs.getD a 0) (vs.getD c 0))
        let adjB := (List.range Ntot).flatMap fun u =>
          (List.range Ntot).map fun v => cub3AdjNat (2 * n) adjH b u v
        let prefB := (List.range Ntot).flatMap fun _ =>
          (List.range Ntot).map fun h => decide (h < Ntot / 2 - b)
        (((Ntot, Ntot), (adjB, prefB)), 2 * b))
      encSimpleMaxCut (encPair GHAInstance.encRawGHA encNat) :=
    ((hx_Ntot.prod hx_Ntot).prod (hadjB.prod hprefB)).prod h2b
  have hc0 : ComputableInPolyTime (fun x : SimpleMaxCutInstance => decide (x.bound = 0))
      encSimpleMaxCut encBool := by fun_prop
  have hcn : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance => decide (x.graph.distinctVertices.length = 0))
      encSimpleMaxCut encBool :=
    ComputableInPolyTime.unary_beq hx_n (ComputableInPolyTime.const 0)
  have hcle : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance =>
        decide (x.bound ≤ x.graph.distinctVertices.length * x.graph.distinctVertices.length))
      encSimpleMaxCut encBool :=
    ComputableInPolyTime.binary_le.comp
      (hx_K.prod (ComputableInPolyTime.unary_to_binary.comp hx_n2))
  unfold maxCutTo3RegOHAANRaw
  exact hc0.ite
    (ComputableInPolyTime.const (trivialYes3Reg.inst.toRaw, 0))
    (hcn.ite
      (ComputableInPolyTime.const (trivialNo3Reg.inst.toRaw, 2))
      (hcle.ite hmain (ComputableInPolyTime.const (trivialNo3Reg.inst.toRaw, 2))))

private theorem computableInPolyTime_maxCutTo3RegOHAAN :
    ComputableInPolyTime maxCutTo3RegOHAAN encSimpleMaxCut encOHAANDecision :=
  computableInPolyTime_of_enc_eq computableInPolyTime_maxCutTo3RegOHAANRaw fun x => by
    rw [maxCutTo3RegOHAANRaw_eq x]; rfl

/-- **Theorem 4 (`thm:3reg-hard`, `aspects-graphs.tex:197`)**:
**OHAAN** is `NP`-hard even when the agent graph `G_A` is 3-regular, `|A| = |H|`, and all agents
have identical preferences (`P_a = P_{a'}`). -/
theorem thm_3reg_hard :
    NPHard encOHAANDecision
      (OHAANRestricted fun x =>
        (∀ v : Fin x.numAgents, x.graph.degree v = 3) ∧
        x.numAgents = x.numHouses ∧
        ∀ a a' : Fin x.numAgents, x.prefs a = x.prefs a') := by
  refine SimpleMaxCut_npHard.trans ⟨maxCutTo3RegOHAAN, computableInPolyTime_maxCutTo3RegOHAAN, ?_⟩
  intro x
  rw [mem_SimpleMaxCut_iff_graphOnFin]
  unfold maxCutTo3RegOHAAN
  dsimp only
  split_ifs with h0 hn hle
  · constructor
    · intro _; exact trivialYes3Reg_spec
    · intro _; exact ⟨∅, by omega⟩
  · constructor
    · rintro ⟨S, hS⟩
      have hcard : ((graphOnFin x.graph).interedges S Sᶜ).card = 0 := by
        have hempty : (graphOnFin x.graph).interedges S Sᶜ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p _; exact absurd p.1.isLt (by omega)
        rw [hempty]; rfl
      omega
    · intro hmem; exact absurd hmem.2 trivialNo3Reg_not_mem
  · have hn1 : 1 ≤ x.graph.distinctVertices.length := by omega
    let b := x.graph.distinctVertices.length * x.graph.distinctVertices.length - x.bound
    have hreg : ∀ v, (cub3Graph (minBisGraph (graphOnFin x.graph)) b).degree v = 3 :=
      cub3Graph_degree (minBisGraph (graphOnFin x.graph)) b
    have hprop :
        (∀ v, (halfVSToOHAANInstance (cub3Graph (minBisGraph (graphOnFin x.graph)) b)
            (2 * b)).graph.degree v = 3) ∧
        (halfVSToOHAANInstance (cub3Graph (minBisGraph (graphOnFin x.graph)) b) (2 * b)).numAgents =
          (halfVSToOHAANInstance (cub3Graph (minBisGraph (graphOnFin x.graph)) b)
            (2 * b)).numHouses ∧
        ∀ a a', (halfVSToOHAANInstance (cub3Graph (minBisGraph (graphOnFin x.graph)) b)
            (2 * b)).prefs a =
          (halfVSToOHAANInstance (cub3Graph (minBisGraph (graphOnFin x.graph)) b)
            (2 * b)).prefs a' := by
      refine ⟨fun v => ?_, rfl, fun _ _ => rfl⟩
      rw [halfVSToOHAANInstance_degree]
      exact hreg v
    have hiff := halfVSToOHAAN_mem_iff_two_mul
      (cub3Graph (minBisGraph (graphOnFin x.graph)) b) hreg b
    rw [mem_OHAANRestricted_iff, and_iff_right hprop, hiff,
      cub3Graph_halfVS_iff hn1 (minBisGraph (graphOnFin x.graph)) b]
    exact exists_maxCut_iff_minBisection (graphOnFin x.graph) x.bound hle
  · constructor
    · rintro ⟨S, hS⟩
      have hle_n2 : ((graphOnFin x.graph).interedges S Sᶜ).card ≤
          x.graph.distinctVertices.length * x.graph.distinctVertices.length := by
        have hsub : (graphOnFin x.graph).interedges S Sᶜ ⊆ Finset.univ := Finset.subset_univ _
        calc ((graphOnFin x.graph).interedges S Sᶜ).card
            ≤ (Finset.univ : Finset (Fin x.graph.distinctVertices.length ×
                Fin x.graph.distinctVertices.length)).card := Finset.card_le_card hsub
          _ = x.graph.distinctVertices.length * x.graph.distinctVertices.length := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      omega
    · intro hmem; exact absurd hmem.2 trivialNo3Reg_not_mem

end Papers.arxiv_2505_00296
