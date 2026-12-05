module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.ApplicationsGP2P
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 5 Non-Symmetric Decomposition Counterexamples

Formal disproofs on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
general non-symmetric Section 5 subset-DP claim (`main.tex:1070-1089`, Theorem `t:fpt` Part 2 and
Theorem `t:fpt-ptp` Part (i) at `main.tex:1139, 1146`) on valid G-P2P instances with `b(V) = 1 > 0`:

1. **Infeasibility counterexample (`section5_nonsymmetric_infeasible_counterexample`)**: a 5-vertex
   G-P2P forest with `b(V) = 1 > 0` and terminals `T = {0, 1}` where `{s(0, 2)}` and `{s(1, 2)}`
   are the unique optimal restricted halo covers of `{0}` and `{1}` respectively, yet their union
   `{s(0, 2), s(1, 2)}` is infeasible (leaving `{0, 1, 2} ∈ ℱ` uncovered).
2. **Approximation-ratio counterexample (`section5_nonsymmetric_dp_ratio_counterexample`)**: a
   9-vertex, 4-terminal G-P2P forest with `b(V) = 1 > 0` and optimal cost `14` where, even with
   exact (`α = 1`) Steiner-tree and restricted halo-cover oracles AND feasibility filtering over
   all partitions of `T`, every feasible partition union of Section 5 block covers has cost
   `35 > 28 = (1 + 1) * 14`.

The sharp repair under `IsTerminalSeparable ℱ` (which holds for Multiroot Quota Tree, Multiroot
Covering Steiner, Multi-Instance Quota Tree, and `{-1, 0, n}`-G-P2P) is proved in
`Parameterized.lean`.

## Main definitions

* `ce1Instance`: 5-vertex G-P2P instance (`b(V) = 1 > 0`).
* `ce2Instance`: 9-vertex, 4-terminal G-P2P instance (`b(V) = 1 > 0`, `opt = 14`).
* `IsSection5BlockCover`: exact specification of a Section 5 per-block cover (`main.tex:1079-1083`).

## Main results

* `ce1_nonvacuous`, `section5_nonsymmetric_infeasible_counterexample`: Case-2 disproof #1
  (infeasibility of the Section 5 union of uniquely optimal restricted covers).
* `ce2_nonvacuous`, `section5_nonsymmetric_dp_ratio_counterexample`: Case-2 disproof #2
  (strict failure of the `α + 1` ratio even with `α = 1` and feasibility filtering).
-/

namespace Papers.arxiv_2512_20180

public section

section Counterexample1

private def ce1Adj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)

private def ce1Graph : SimpleGraph (Fin 5) where
  Adj := ce1Adj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ce1Adj]⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp [ce1Adj] at h⟩

private def ce1Cost (e : Sym2 (Fin 5)) : ℝ :=
  if e = s(0, 2) ∨ e = s(1, 2) then 1 else 10

private def ce1Charge (v : Fin 5) : ℤ :=
  if v.1 < 2 then -1 else 1

/-- 5-vertex G-P2P counterexample instance (`b(V) = 1 > 0`) for Section 5 infeasibility. -/
def ce1Instance : GP2PInstance (Fin 5) where
  graph := ce1Graph
  cost := ce1Cost
  charge := ce1Charge

theorem ce1_props :
    ce1Instance.totalCharge = 1 ∧
    (∀ e, 0 ≤ ce1Instance.cost e) ∧
    IsDisjointnessCompliable ce1Instance.family ∧
    (∅ : Finset (Fin 5)) ∉ ce1Instance.family ∧
    terminals ce1Instance.family = {0, 1} := by
  refine ⟨?_, ?_, (gp2p_isDisjointnessCompliable ce1Instance).1,
    (gp2p_isDisjointnessCompliable ce1Instance).2, ?_⟩
  · rw [GP2PInstance.totalCharge_eq]
    decide
  · intro e
    change 0 ≤ ce1Cost e
    unfold ce1Cost
    split_ifs <;> norm_num
  · rw [gp2p_terminals]
    decide

/-- Non-vacuity witness for `ce1Instance`: `{s(0, 2), s(1, 4)}` is a feasible G-P2P cover. -/
theorem ce1_nonvacuous :
    ce1Instance.IsFeasible {s((0 : Fin 5), 2), s(1, 4)} := by
  rw [gp2p_isFeasible_iff_isFeasibleCover, isFeasibleCover_iff]
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [ce1Instance, ce1Graph, ce1Adj]
  · rw [coversFamily_iff]
    intro A hA
    rw [GP2PInstance.mem_family_iff] at hA
    by_contra hnot
    have h02 : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A := by
      constructor <;> intro h <;> by_contra hn
      · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(0, 2), Finset.mem_insert_self _ _,
          edgeCoversSet_mk_iff.mpr (Or.inl ⟨h, hn⟩)⟩)
      · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(0, 2), Finset.mem_insert_self _ _,
          edgeCoversSet_mk_iff.mpr (Or.inr ⟨h, hn⟩)⟩)
    have h14 : (1 : Fin 5) ∈ A ↔ (4 : Fin 5) ∈ A := by
      constructor <;> intro h <;> by_contra hn
      · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(1, 4), Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _), edgeCoversSet_mk_iff.mpr (Or.inl ⟨h, hn⟩)⟩)
      · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(1, 4), Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _), edgeCoversSet_mk_iff.mpr (Or.inr ⟨h, hn⟩)⟩)
    have hsum : ∑ v ∈ A, ce1Instance.charge v =
        (if (0 : Fin 5) ∈ A then -1 else 0) + (if (1 : Fin 5) ∈ A then -1 else 0) +
        (if (2 : Fin 5) ∈ A then 1 else 0) + (if (3 : Fin 5) ∈ A then 1 else 0) +
        (if (4 : Fin 5) ∈ A then 1 else 0) := by
      change ∑ v ∈ A, ce1Charge v = _
      have hsub : Finset.univ ∩ A = A := Finset.univ_inter A
      rw [← hsub, ← Finset.sum_ite_mem Finset.univ A ce1Charge, Fin.sum_univ_five]
      simp [ce1Charge]
    rw [hsum] at hA
    by_cases h0 : (0 : Fin 5) ∈ A <;> by_cases h1 : (1 : Fin 5) ∈ A <;>
      by_cases h3 : (3 : Fin 5) ∈ A <;>
      simp [h0, h1, h3, h02.mp, h14.mp, (mt h02.mpr), (mt h14.mpr)] at hA

/-- **Case-2 Disproof #1 (`main.tex:1070-1089`, infeasibility of Section 5 non-symmetric union)**:
On the valid `b(V) = 1 > 0` G-P2P instance `ce1Instance` (with terminals `T = {0, 1}`):
- `{s(0, 2)}` is the unique optimal restricted `ℱ({0})`-cover (cost `1`, every other restricted
  cover has cost `≥ 10`);
- `{s(1, 2)}` is the unique optimal restricted `ℱ({1})`-cover (cost `1`, every other restricted
  cover has cost `≥ 10`);
- yet their union `{s(0, 2)} ∪ {s(1, 2)}` is NOT a feasible `ℱ`-cover (leaving `{0, 1, 2} ∈ ℱ`
  uncovered). -/
theorem section5_nonsymmetric_infeasible_counterexample :
    IsRestrictedCover ce1Instance.graph ce1Instance.family {0} {s((0 : Fin 5), 2)} ∧
    (∀ R, IsRestrictedCover ce1Instance.graph ce1Instance.family {0} R →
      edgeSetCost ce1Instance.cost {s((0 : Fin 5), 2)} ≤ edgeSetCost ce1Instance.cost R ∧
      (edgeSetCost ce1Instance.cost R = edgeSetCost ce1Instance.cost {s((0 : Fin 5), 2)} →
        R = {s((0 : Fin 5), 2)})) ∧
    IsRestrictedCover ce1Instance.graph ce1Instance.family {1} {s((1 : Fin 5), 2)} ∧
    (∀ R, IsRestrictedCover ce1Instance.graph ce1Instance.family {1} R →
      edgeSetCost ce1Instance.cost {s((1 : Fin 5), 2)} ≤ edgeSetCost ce1Instance.cost R ∧
      (edgeSetCost ce1Instance.cost R = edgeSetCost ce1Instance.cost {s((1 : Fin 5), 2)} →
        R = {s((1 : Fin 5), 2)})) ∧
    ¬ IsFeasibleCover ce1Instance.graph ce1Instance.family
      ({s((0 : Fin 5), 2)} ∪ {s((1 : Fin 5), 2)}) := by
  have ⟨_, hc_nn, hdc, hemp, hT⟩ := ce1_props
  have hcost02 : edgeSetCost ce1Instance.cost {s((0 : Fin 5), 2)} = 1 := by
    rw [edgeSetCost_eq_sum, Finset.sum_singleton]; simp [ce1Instance, ce1Cost]
  have hcost12 : edgeSetCost ce1Instance.cost {s((1 : Fin 5), 2)} = 1 := by
    rw [edgeSetCost_eq_sum, Finset.sum_singleton]; simp [ce1Instance, ce1Cost]
  have hcost03 : ce1Instance.cost s((0 : Fin 5), 3) = 10 := by simp [ce1Instance, ce1Cost]
  have hcost14 : ce1Instance.cost s((1 : Fin 5), 4) = 10 := by simp [ce1Instance, ce1Cost]
  have hsum5 : ∀ A : Finset (Fin 5), ∑ v ∈ A, ce1Instance.charge v =
      (if (0 : Fin 5) ∈ A then -1 else 0) + (if (1 : Fin 5) ∈ A then -1 else 0) +
      (if (2 : Fin 5) ∈ A then 1 else 0) + (if (3 : Fin 5) ∈ A then 1 else 0) +
      (if (4 : Fin 5) ∈ A then 1 else 0) := by
    intro A
    change ∑ v ∈ A, ce1Charge v = _
    have hsub : Finset.univ ∩ A = A := Finset.univ_inter A
    rw [← hsub, ← Finset.sum_ite_mem Finset.univ A ce1Charge, Fin.sum_univ_five]
    simp [ce1Charge]
  have hrest0 : IsRestrictedCover ce1Instance.graph ce1Instance.family {0} {s((0 : Fin 5), 2)} := by
    rw [isRestrictedCover_iff_deleteVerts hdc hemp, isFeasibleCover_iff]
    refine ⟨fun e he => ?_, ?_⟩
    · rw [Finset.mem_singleton] at he; subst he
      rw [mem_deleteVertsGraph_edgeSet_iff, hT]
      refine ⟨by simp [ce1Instance, ce1Graph, ce1Adj], fun v hv => ?_⟩
      have hv1 : v = 1 := by fin_cases v <;> simp at hv ⊢
      subst hv1; decide
    · rw [coversFamily_iff]
      intro A hA
      obtain ⟨hAF, hno⟩ := mem_haloFamily_iff.mp hA
      rw [GP2PInstance.mem_family_iff] at hAF
      have h1not : (1 : Fin 5) ∉ A := fun h1 =>
        hno {1} ((isCore_singleton_iff hemp).mpr (by rw [hT]; decide))
          (by decide) (Finset.singleton_subset_iff.mpr h1)
      by_contra hnot
      have h02 : (0 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A := by
        constructor <;> intro h <;> by_contra hn
        · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(0, 2), Finset.mem_singleton_self _,
            edgeCoversSet_mk_iff.mpr (Or.inl ⟨h, hn⟩)⟩)
        · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(0, 2), Finset.mem_singleton_self _,
            edgeCoversSet_mk_iff.mpr (Or.inr ⟨h, hn⟩)⟩)
      rw [hsum5 A] at hAF
      by_cases h0 : (0 : Fin 5) ∈ A <;> by_cases h3 : (3 : Fin 5) ∈ A <;>
        by_cases h4 : (4 : Fin 5) ∈ A <;>
        simp [h0, h1not, h3, h4, h02.mp, mt h02.mpr] at hAF
  have hrest1 : IsRestrictedCover ce1Instance.graph ce1Instance.family {1} {s((1 : Fin 5), 2)} := by
    rw [isRestrictedCover_iff_deleteVerts hdc hemp, isFeasibleCover_iff]
    refine ⟨fun e he => ?_, ?_⟩
    · rw [Finset.mem_singleton] at he; subst he
      rw [mem_deleteVertsGraph_edgeSet_iff, hT]
      refine ⟨by simp [ce1Instance, ce1Graph, ce1Adj], fun v hv => ?_⟩
      have hv0 : v = 0 := by fin_cases v <;> simp at hv ⊢
      subst hv0; decide
    · rw [coversFamily_iff]
      intro A hA
      obtain ⟨hAF, hno⟩ := mem_haloFamily_iff.mp hA
      rw [GP2PInstance.mem_family_iff] at hAF
      have h0not : (0 : Fin 5) ∉ A := fun h0 =>
        hno {0} ((isCore_singleton_iff hemp).mpr (by rw [hT]; decide))
          (by decide) (Finset.singleton_subset_iff.mpr h0)
      by_contra hnot
      have h12 : (1 : Fin 5) ∈ A ↔ (2 : Fin 5) ∈ A := by
        constructor <;> intro h <;> by_contra hn
        · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(1, 2), Finset.mem_singleton_self _,
            edgeCoversSet_mk_iff.mpr (Or.inl ⟨h, hn⟩)⟩)
        · exact hnot (edgeSetCoversSet_iff.mpr ⟨s(1, 2), Finset.mem_singleton_self _,
            edgeCoversSet_mk_iff.mpr (Or.inr ⟨h, hn⟩)⟩)
      rw [hsum5 A] at hAF
      by_cases h1 : (1 : Fin 5) ∈ A <;> by_cases h3 : (3 : Fin 5) ∈ A <;>
        by_cases h4 : (4 : Fin 5) ∈ A <;>
        simp [h0not, h1, h3, h4, h12.mp, mt h12.mpr] at hAF
  have huniq0 : ∀ R, IsRestrictedCover ce1Instance.graph ce1Instance.family {0} R →
      edgeSetCost ce1Instance.cost {s((0 : Fin 5), 2)} ≤ edgeSetCost ce1Instance.cost R ∧
      (edgeSetCost ce1Instance.cost R = edgeSetCost ce1Instance.cost {s((0 : Fin 5), 2)} →
        R = {s((0 : Fin 5), 2)}) := by
    intro R hR
    have hRdel : ∀ e ∈ R,
        e ∈ (deleteVertsGraph ce1Graph ((terminals ce1Instance.family).erase 0)).edgeSet :=
      (isFeasibleCover_iff.mp ((isRestrictedCover_iff_deleteVerts hdc hemp).mp hR)).1
    have hRcov := (isFeasibleCover_iff.mp ((isRestrictedCover_iff_deleteVerts hdc hemp).mp hR)).2
    have h0_halo : ({0} : Finset (Fin 5)) ∈ haloFamily ce1Instance.family {0} := by
      refine mem_haloFamily_iff.mpr ⟨by rw [GP2PInstance.mem_family_iff]; decide,
        fun C' hC' hne hsub => ?_⟩
      obtain ⟨u, rfl, _⟩ := core_eq_singleton hdc hemp hC'
      exact hne (by rw [Finset.singleton_subset_iff, Finset.mem_singleton] at hsub; rw [hsub])
    obtain ⟨e, heR, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hRcov) {0} h0_halo)
    have h0e : (0 : Fin 5) ∈ e := by
      obtain ⟨a, b, rfl, ha, _⟩ := edgeCoversSet_iff.mp hecov
      rw [Finset.mem_singleton] at ha; subst ha; exact Sym2.mem_mk_left _ _
    have hR_edge_cases : ∀ f ∈ R, f = s((0 : Fin 5), 2) ∨ f = s((0 : Fin 5), 3) := by
      intro f hf
      have hf' := mem_deleteVertsGraph_edgeSet_iff.mp (hRdel f hf)
      induction f using Sym2.ind with
      | _ a b =>
        have hadj : ce1Adj a b := hf'.1
        have h1nf : (1 : Fin 5) ∉ s(a, b) := hf'.2 1 (by rw [hT]; decide)
        fin_cases a <;> fin_cases b <;> simp [ce1Adj] at hadj h1nf ⊢
    have hpos_f : ∀ f ∈ R, 1 ≤ ce1Instance.cost f := by
      intro f hf
      rcases hR_edge_cases f hf with rfl | rfl
      · simp [ce1Instance, ce1Cost]
      · rw [hcost03]; norm_num
    have hge1 : 1 ≤ edgeSetCost ce1Instance.cost R := by
      rw [edgeSetCost_eq_sum]
      exact (hpos_f e heR).trans (Finset.single_le_sum (fun f _ => hc_nn f) heR)
    refine ⟨by linarith, fun hEq => ?_⟩
    rw [hcost02] at hEq
    have he_eq : e = s((0 : Fin 5), 2) := by
      rcases hR_edge_cases e heR with rfl | rfl
      · rfl
      · have h10 : 10 ≤ edgeSetCost ce1Instance.cost R := by
          rw [edgeSetCost_eq_sum, ← hcost03]
          exact Finset.single_le_sum (fun f _ => hc_nn f) heR
        linarith
    subst he_eq
    ext f
    simp only [Finset.mem_singleton]
    constructor
    · intro hfR
      by_contra hne
      have hpair : ({s((0 : Fin 5), 2), f} : Finset (Sym2 (Fin 5))) ⊆ R :=
        Finset.insert_subset heR (Finset.singleton_subset_iff.mpr hfR)
      have h2 : (2 : ℝ) ≤ edgeSetCost ce1Instance.cost R := by
        have hle := edgeSetCost_mono hc_nn hpair
        rw [edgeSetCost_eq_sum, Finset.sum_pair (Ne.symm hne)] at hle
        have := hpos_f f hfR
        have : ce1Instance.cost s((0 : Fin 5), 2) = 1 := by simp [ce1Instance, ce1Cost]
        linarith
      linarith
    · rintro rfl; exact heR
  have huniq1 : ∀ R, IsRestrictedCover ce1Instance.graph ce1Instance.family {1} R →
      edgeSetCost ce1Instance.cost {s((1 : Fin 5), 2)} ≤ edgeSetCost ce1Instance.cost R ∧
      (edgeSetCost ce1Instance.cost R = edgeSetCost ce1Instance.cost {s((1 : Fin 5), 2)} →
        R = {s((1 : Fin 5), 2)}) := by
    intro R hR
    have hRdel : ∀ e ∈ R,
        e ∈ (deleteVertsGraph ce1Graph ((terminals ce1Instance.family).erase 1)).edgeSet :=
      (isFeasibleCover_iff.mp ((isRestrictedCover_iff_deleteVerts hdc hemp).mp hR)).1
    have hRcov := (isFeasibleCover_iff.mp ((isRestrictedCover_iff_deleteVerts hdc hemp).mp hR)).2
    have h1_halo : ({1} : Finset (Fin 5)) ∈ haloFamily ce1Instance.family {1} := by
      refine mem_haloFamily_iff.mpr ⟨by rw [GP2PInstance.mem_family_iff]; decide,
        fun C' hC' hne hsub => ?_⟩
      obtain ⟨u, rfl, _⟩ := core_eq_singleton hdc hemp hC'
      exact hne (by rw [Finset.singleton_subset_iff, Finset.mem_singleton] at hsub; rw [hsub])
    obtain ⟨e, heR, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hRcov) {1} h1_halo)
    have hR_edge_cases : ∀ f ∈ R, f = s((1 : Fin 5), 2) ∨ f = s((1 : Fin 5), 4) := by
      intro f hf
      have hf' := mem_deleteVertsGraph_edgeSet_iff.mp (hRdel f hf)
      induction f using Sym2.ind with
      | _ a b =>
        have hadj : ce1Adj a b := hf'.1
        have h0nf : (0 : Fin 5) ∉ s(a, b) := hf'.2 0 (by rw [hT]; decide)
        fin_cases a <;> fin_cases b <;> simp [ce1Adj] at hadj h0nf ⊢
    have hpos_f : ∀ f ∈ R, 1 ≤ ce1Instance.cost f := by
      intro f hf
      rcases hR_edge_cases f hf with rfl | rfl
      · simp [ce1Instance, ce1Cost]
      · rw [hcost14]; norm_num
    have hge1 : 1 ≤ edgeSetCost ce1Instance.cost R := by
      rw [edgeSetCost_eq_sum]
      exact (hpos_f e heR).trans (Finset.single_le_sum (fun f _ => hc_nn f) heR)
    refine ⟨by linarith, fun hEq => ?_⟩
    rw [hcost12] at hEq
    have he_eq : e = s((1 : Fin 5), 2) := by
      rcases hR_edge_cases e heR with rfl | rfl
      · rfl
      · have h10 : 10 ≤ edgeSetCost ce1Instance.cost R := by
          rw [edgeSetCost_eq_sum, ← hcost14]
          exact Finset.single_le_sum (fun f _ => hc_nn f) heR
        linarith
    subst he_eq
    ext f
    simp only [Finset.mem_singleton]
    constructor
    · intro hfR
      by_contra hne
      have hpair : ({s((1 : Fin 5), 2), f} : Finset (Sym2 (Fin 5))) ⊆ R :=
        Finset.insert_subset heR (Finset.singleton_subset_iff.mpr hfR)
      have h2 : (2 : ℝ) ≤ edgeSetCost ce1Instance.cost R := by
        have hle := edgeSetCost_mono hc_nn hpair
        rw [edgeSetCost_eq_sum, Finset.sum_pair (Ne.symm hne)] at hle
        have := hpos_f f hfR
        have : ce1Instance.cost s((1 : Fin 5), 2) = 1 := by simp [ce1Instance, ce1Cost]
        linarith
      linarith
    · rintro rfl; exact heR
  refine ⟨hrest0, huniq0, hrest1, huniq1, fun hfeas => ?_⟩
  have hmem : ({0, 1, 2} : Finset (Fin 5)) ∈ ce1Instance.family := by
    rw [GP2PInstance.mem_family_iff]; decide
  obtain ⟨e, heU, hecov⟩ := edgeSetCoversSet_iff.mp
    ((coversFamily_iff.mp hfeas.coversFamily) {0, 1, 2} hmem)
  simp only [Finset.mem_union, Finset.mem_singleton] at heU
  rcases heU with rfl | rfl
  · rw [edgeCoversSet_mk_iff] at hecov; revert hecov; decide
  · rw [edgeCoversSet_mk_iff] at hecov; revert hecov; decide

end Counterexample1

section Counterexample2

private def ce2Edges : Finset (Sym2 (Fin 9)) :=
  {s(0, 4), s(1, 4), s(1, 5), s(2, 5), s(2, 6), s(3, 6), s(1, 7)}

private def ce2Graph : SimpleGraph (Fin 9) := edgeGraph ce2Edges

private def ce2Cost (e : Sym2 (Fin 9)) : ℝ :=
  if e = s(0, 4) ∨ e = s(1, 4) ∨ e = s(2, 5) ∨ e = s(3, 6) then 1
  else if e = s(1, 5) ∨ e = s(2, 6) then 10
  else if e = s(1, 7) then 11
  else 0

private def ce2Charge (v : Fin 9) : ℤ :=
  if v.1 < 4 then -1 else 1

/-- 9-vertex, 4-terminal G-P2P forest instance (`b(V) = 1 > 0`, `opt = 14`) refuting the `α + 1`
Section 5 non-symmetric approximation bound even with `α = 1` and feasibility filtering. -/
def ce2Instance : GP2PInstance (Fin 9) where
  graph := ce2Graph
  cost := ce2Cost
  charge := ce2Charge

/-- Exact specification of a Section 5 per-block cover (`main.tex:1079-1083`) for a nonempty
terminal subset `S ⊆ T` using exact (`α = 1`) Steiner tree and restricted halo-cover oracles:
- if `S = {t}` (`|S| = 1`), `B` is an optimal restricted `ℱ({t})`-cover;
- if `|S| ≥ 2`, `B = H_S ∪ R_S` where `H_S ⊆ E(G \ (T \ S))` is a minimum-cost Steiner tree
  spanning `S` in `G \ (T \ S)`, and `R_S` is a minimum-cost cover in `G \ (T \ S)` of the
  residual halo family of the contracted component `v_S` of `H_S` (i.e., `R_S` lifts an optimal
  restricted `ℱ^{H_S}({v_S})`-cover in `G \ (T \ S)`). -/
def IsSection5ExactBlockCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (ℱ : Set (Finset V)) (S : Finset V) (B : Finset (Sym2 V)) : Prop :=
  let G_S := deleteVertsGraph G (terminals ℱ \ S)
  if S.card = 1 then
    IsRestrictedCover G ℱ S B ∧
    ∀ B', IsRestrictedCover G ℱ S B' → edgeSetCost c B ≤ edgeSetCost c B'
  else
    ∃ H_S R_S : Finset (Sym2 V),
      B = H_S ∪ R_S ∧
      (∀ e ∈ H_S, e ∈ G_S.edgeSet) ∧
      (∀ u ∈ S, ∀ v ∈ S, (edgeGraph H_S).Reachable u v) ∧
      (∀ H', (∀ e ∈ H', e ∈ G_S.edgeSet) → (∀ u ∈ S, ∀ v ∈ S, (edgeGraph H').Reachable u v) →
        edgeSetCost c H_S ≤ edgeSetCost c H') ∧
      (∀ e ∈ R_S, e ∈ G_S.edgeSet) ∧
      (CoversFamily (restrictedFamily ℱ S) (H_S ∪ R_S)) ∧
      (∀ R', (∀ e ∈ R', e ∈ G_S.edgeSet) → CoversFamily (restrictedFamily ℱ S) (H_S ∪ R') →
        edgeSetCost c R_S ≤ edgeSetCost c R')

theorem ce2_props :
    ce2Instance.totalCharge = 1 ∧
    (∀ e, 0 ≤ ce2Instance.cost e) ∧
    IsDisjointnessCompliable ce2Instance.family ∧
    (∅ : Finset (Fin 9)) ∉ ce2Instance.family ∧
    terminals ce2Instance.family = {0, 1, 2, 3} := by
  refine ⟨?_, ?_, (gp2p_isDisjointnessCompliable ce2Instance).1,
    (gp2p_isDisjointnessCompliable ce2Instance).2, ?_⟩
  · rw [GP2PInstance.totalCharge_eq]; decide
  · intro e
    change 0 ≤ ce2Cost e
    unfold ce2Cost
    split_ifs <;> norm_num
  · rw [gp2p_terminals]; decide

/-- Non-vacuity and `opt ≤ 14` witness for `ce2Instance`:
`J* = {s(0, 4), s(1, 7), s(2, 5), s(3, 6)}` is feasible with cost `1 + 11 + 1 + 1 = 14`. -/
theorem ce2_nonvacuous :
    let J_opt : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 7), s(2, 5), s(3, 6)}
    ce2Instance.IsFeasible J_opt ∧ edgeSetCost ce2Instance.cost J_opt = 14 := by
  dsimp only
  constructor
  · rw [gp2p_isFeasible_iff_isFeasibleCover, isFeasibleCover_iff]
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        exact (edgeGraph_adj_iff.mpr ⟨by decide, by decide⟩)
    · rw [coversFamily_iff]
      intro A hA
      rw [GP2PInstance.mem_family_iff] at hA
      by_contra hnot
      have hpair : ∀ u v : Fin 9,
          s(u, v) ∈ ({s(0, 4), s(1, 7), s(2, 5), s(3, 6)} : Finset (Sym2 (Fin 9))) →
          (u ∈ A ↔ v ∈ A) := by
        intro u v huv
        constructor <;> intro h <;> by_contra hn
        · exact hnot (edgeSetCoversSet_iff.mpr
            ⟨s(u, v), huv, edgeCoversSet_mk_iff.mpr (Or.inl ⟨h, hn⟩)⟩)
        · exact hnot (edgeSetCoversSet_iff.mpr
            ⟨s(u, v), huv, edgeCoversSet_mk_iff.mpr (Or.inr ⟨h, hn⟩)⟩)
      have h04 : (0 : Fin 9) ∈ A ↔ (4 : Fin 9) ∈ A := hpair 0 4 (by decide)
      have h17 : (1 : Fin 9) ∈ A ↔ (7 : Fin 9) ∈ A := hpair 1 7 (by decide)
      have h25 : (2 : Fin 9) ∈ A ↔ (5 : Fin 9) ∈ A := hpair 2 5 (by decide)
      have h36 : (3 : Fin 9) ∈ A ↔ (6 : Fin 9) ∈ A := hpair 3 6 (by decide)
      have hsum : ∑ v ∈ A, ce2Instance.charge v =
          (if (0 : Fin 9) ∈ A then -1 else 0) + (if (4 : Fin 9) ∈ A then 1 else 0) +
          ((if (1 : Fin 9) ∈ A then -1 else 0) + (if (7 : Fin 9) ∈ A then 1 else 0)) +
          ((if (2 : Fin 9) ∈ A then -1 else 0) + (if (5 : Fin 9) ∈ A then 1 else 0)) +
          ((if (3 : Fin 9) ∈ A then -1 else 0) + (if (6 : Fin 9) ∈ A then 1 else 0)) +
          (if (8 : Fin 9) ∈ A then 1 else 0) := by
        change ∑ v ∈ A, ce2Charge v = _
        have huniv : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
        have hsub : Finset.univ ∩ A = A := Finset.univ_inter A
        conv_lhs => rw [← hsub, ← Finset.sum_ite_mem Finset.univ A ce2Charge, huniv]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        have c0 : ce2Charge 0 = -1 := by decide
        have c1 : ce2Charge 1 = -1 := by decide
        have c2 : ce2Charge 2 = -1 := by decide
        have c3 : ce2Charge 3 = -1 := by decide
        have c4 : ce2Charge 4 = 1 := by decide
        have c5 : ce2Charge 5 = 1 := by decide
        have c6 : ce2Charge 6 = 1 := by decide
        have c7 : ce2Charge 7 = 1 := by decide
        have c8 : ce2Charge 8 = 1 := by decide
        rw [c0, c1, c2, c3, c4, c5, c6, c7, c8]
        linarith
      rw [hsum] at hA
      have h0 : (if (0 : Fin 9) ∈ A then (-1 : ℤ) else 0) +
          (if (4 : Fin 9) ∈ A then 1 else 0) = 0 := by
        by_cases h : (0 : Fin 9) ∈ A <;> simp [h, h04.mp, mt h04.mpr]
      have h1 : (if (1 : Fin 9) ∈ A then (-1 : ℤ) else 0) +
          (if (7 : Fin 9) ∈ A then 1 else 0) = 0 := by
        by_cases h : (1 : Fin 9) ∈ A <;> simp [h, h17.mp, mt h17.mpr]
      have h2 : (if (2 : Fin 9) ∈ A then (-1 : ℤ) else 0) +
          (if (5 : Fin 9) ∈ A then 1 else 0) = 0 := by
        by_cases h : (2 : Fin 9) ∈ A <;> simp [h, h25.mp, mt h25.mpr]
      have h3 : (if (3 : Fin 9) ∈ A then (-1 : ℤ) else 0) +
          (if (6 : Fin 9) ∈ A then 1 else 0) = 0 := by
        by_cases h : (3 : Fin 9) ∈ A <;> simp [h, h36.mp, mt h36.mpr]
      have h8 : (0 : ℤ) ≤ if (8 : Fin 9) ∈ A then 1 else 0 := by split_ifs <;> omega
      omega
  · rw [edgeSetCost_eq_sum]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have c1 : ce2Instance.cost s((0 : Fin 9), 4) = 1 := by simp [ce2Instance, ce2Cost]
    have c2 : ce2Instance.cost s((1 : Fin 9), 7) = 11 := by simp [ce2Instance, ce2Cost]
    have c3 : ce2Instance.cost s((2 : Fin 9), 5) = 1 := by simp [ce2Instance, ce2Cost]
    have c4 : ce2Instance.cost s((3 : Fin 9), 6) = 1 := by simp [ce2Instance, ce2Cost]
    linarith

/-- Helper: every edge of `ce2Graph` belongs to `ce2Edges`. -/
private theorem ce2_mem_edgeSet_iff {e : Sym2 (Fin 9)} :
    e ∈ ce2Instance.graph.edgeSet ↔ e ∈ ce2Edges := by
  induction e using Sym2.ind with
  | _ u v =>
    change (edgeGraph ce2Edges).Adj u v ↔ s(u, v) ∈ ce2Edges
    rw [edgeGraph_adj_iff]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    fin_cases u <;> fin_cases v <;> simp [ce2Edges] at h ⊢

/-- Helper: exact edge cost of any subset `E ⊆ ce2Edges`, computed via decidable `ℕ` weight. -/
private def ce2NatCost (e : Sym2 (Fin 9)) : ℕ :=
  if e = s(0, 4) ∨ e = s(1, 4) ∨ e = s(2, 5) ∨ e = s(3, 6) then 1
  else if e = s(1, 5) ∨ e = s(2, 6) then 10
  else if e = s(1, 7) then 11
  else 0

private theorem ce2Cost_eq_cast (e : Sym2 (Fin 9)) :
    ce2Instance.cost e = (ce2NatCost e : ℝ) := by
  change ce2Cost e = (ce2NatCost e : ℝ)
  unfold ce2Cost ce2NatCost
  split_ifs <;> norm_num

private theorem ce2_edgeSetCost_eq_cast (E : Finset (Sym2 (Fin 9))) :
    edgeSetCost ce2Instance.cost E = ((∑ e ∈ E, ce2NatCost e : ℕ) : ℝ) := by
  rw [edgeSetCost_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => ce2Cost_eq_cast e

/-- Decidable Boolean check for `EdgeCoversSet e A` on `Fin 9`. -/
private def ce2CoversDec (e : Sym2 (Fin 9)) (A : Finset (Fin 9)) : Bool :=
  e.lift ⟨fun a b => (a ∈ A && b ∉ A) || (b ∈ A && a ∉ A),
    fun a b => by simp only [Bool.or_comm]⟩

private theorem edgeCoversSet_iff_ce2CoversDec (e : Sym2 (Fin 9)) (A : Finset (Fin 9)) :
    EdgeCoversSet e A ↔ ce2CoversDec e A = true := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [edgeCoversSet_mk_iff]
    simp [ce2CoversDec]

/-- Exact characterization of the unique `IsSection5ExactBlockCover` for EVERY nonempty subset
`S ⊆ T = {0, 1, 2, 3}` on `ce2Instance`:
- Non-contiguous subsets (`{0,2}`, `{0,3}`, `{1,3}`, `{0,1,3}`, `{0,2,3}`) admit NO block cover.
- Every contiguous subset `S` has a UNIQUE exact block cover `ce2BlockCover S`, and for `S ≠ T`
  every `ce2BlockCover S` is forced to use a shared bottleneck positive vertex (`4`, `5`, or `6`),
  whereas `ce2BlockCover {0, 1, 2, 3} = ce2Edges` has cost `35`. -/
private def ce2ExpectedBlock (S : Finset (Fin 9)) : Option (Finset (Sym2 (Fin 9))) :=
  if S = {0} then some {s(0, 4)}
  else if S = {1} then some {s(1, 4)}
  else if S = {2} then some {s(2, 5)}
  else if S = {3} then some {s(3, 6)}
  else if S = {0, 1} then some {s(0, 4), s(1, 4), s(1, 5)}
  else if S = {1, 2} then some {s(1, 5), s(2, 5), s(1, 4)}
  else if S = {2, 3} then some {s(2, 6), s(3, 6), s(2, 5)}
  else if S = {0, 1, 2} then some {s(0, 4), s(1, 4), s(1, 5), s(2, 5), s(2, 6)}
  else if S = {1, 2, 3} then some {s(1, 5), s(2, 5), s(2, 6), s(3, 6), s(1, 4)}
  else if S = {0, 1, 2, 3} then some ce2Edges
  else none

/-- Bit-vector decoding of subsets of `{0, 1, 2, 3} : Finset (Fin 9)`. -/
private def ce2FromBits (b0 b1 b2 b3 : Bool) : Finset (Fin 9) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
  (if b2 then {2} else ∅) ∪ (if b3 then {3} else ∅)

private theorem ce2_eq_fromBits {S : Finset (Fin 9)} (hS : S ⊆ {0, 1, 2, 3}) :
    S = ce2FromBits (decide ((0 : Fin 9) ∈ S)) (decide ((1 : Fin 9) ∈ S))
      (decide ((2 : Fin 9) ∈ S)) (decide ((3 : Fin 9) ∈ S)) := by
  have hmem_ite : ∀ (P : Prop) [Decidable P] (a x : Fin 9),
      x ∈ (if P then ({a} : Finset (Fin 9)) else ∅) ↔ P ∧ x = a := fun P _ a x => by
    by_cases h : P <;> simp [h]
  ext x
  simp only [ce2FromBits, Finset.mem_union, decide_eq_true_eq, hmem_ite]
  constructor
  · intro hx
    have h4 := hS hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4
    rcases h4 with rfl | rfl | rfl | rfl <;> simp [hx]
  · rintro (((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩) <;> exact h

/-- Every subset `B ⊆ ce2Edges` satisfying `IsSection5ExactBlockCover` for nonempty `S ⊆ {0,1,2,3}`
must equal the unique `ce2ExpectedBlock S` (and non-contiguous `S` have no block cover). -/
private theorem ce2_block_cover_unique {S : Finset (Fin 9)} (hS_sub : S ⊆ {0, 1, 2, 3})
    (hS_ne : S.Nonempty) {B : Finset (Sym2 (Fin 9))}
    (hB : IsSection5ExactBlockCover ce2Instance.graph ce2Instance.cost ce2Instance.family S B) :
    ce2ExpectedBlock S = some B := by
  have ⟨_, _, hdc, hemp, hT⟩ := ce2_props
  -- Helper: check if `E ⊆ ce2Edges` covers a set `A`
  have hB_sub_edges : B ⊆ ce2Edges := by
    unfold IsSection5ExactBlockCover at hB
    split_ifs at hB with h1
    · intro e he
      exact ce2_mem_edgeSet_iff.mp ((isRestrictedCover_iff.mp hB.1).1.subset_edgeSet e he)
    · obtain ⟨H_S, R_S, rfl, hH, _, _, hR, _, _⟩ := hB
      intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact ce2_mem_edgeSet_iff.mp (mem_deleteVertsGraph_edgeSet_iff.mp (hH e h)).1
      · exact ce2_mem_edgeSet_iff.mp (mem_deleteVertsGraph_edgeSet_iff.mp (hR e h)).1
  -- Decidable reachability helper inside `ce2Edges`
  have hreach_dec : ∀ (E : Finset (Sym2 (Fin 9))) (u v : Fin 9),
      (edgeGraph E).Reachable u v →
      ∀ A : Finset (Fin 9), u ∈ A → v ∉ A → ∃ e ∈ E, EdgeCoversSet e A := by
    intro E u v ⟨p⟩ A hu hv
    obtain ⟨e, he, hcov⟩ := exists_edge_covers_of_walk p hu hv
    exact ⟨e, mem_of_mem_walk_edges he, hcov⟩
  -- Helper: a `B ⊆ ce2Edges` covering `restrictedFamily ce2Instance.family S` must cover every
  -- `A` with `Disjoint A ({0,1,2,3} \ S)` and `b(A) < 0`.
  have hcov_test : ∀ {E : Finset (Sym2 (Fin 9))},
      CoversFamily (restrictedFamily ce2Instance.family S) E →
      ∀ A : Finset (Fin 9), Disjoint A ({0, 1, 2, 3} \ S) →
        (∑ v ∈ A, ce2Charge v) < 0 → ∃ e ∈ E, EdgeCoversSet e A := by
    intro E hcov A hdisj hneg
    have hmem : A ∈ restrictedFamily ce2Instance.family S := by
      refine mem_restrictedFamily_iff.mpr ⟨(GP2PInstance.mem_family_iff ce2Instance).mpr hneg, ?_⟩
      rwa [hT]
    exact edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) A hmem)
  -- Enumerate all 15 nonempty subsets `S ⊆ {0, 1, 2, 3}`!
  have hS_cases : S ∈ (({0, 1, 2, 3} : Finset (Fin 9)).powerset.erase ∅) :=
    Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hS_ne, Finset.mem_powerset.mpr hS_sub⟩
  -- Every `e ∈ B` avoids `{0, 1, 2, 3} \ S`
  have hB_avoid : ∀ e ∈ B, ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 9)) \ S, v ∉ e := by
    unfold IsSection5ExactBlockCover at hB
    split_ifs at hB with h1
    · intro e he v hv
      obtain ⟨t, htS⟩ := Finset.card_eq_one.mp h1
      subst htS
      have hdel := (isFeasibleCover_iff.mp
        ((isRestrictedCover_iff_deleteVerts hdc hemp).mp hB.1)).1 e he
      have hv' : v ∈ (terminals ce2Instance.family).erase t := by
        rw [hT]; rw [Finset.mem_sdiff, Finset.mem_singleton] at hv
        exact Finset.mem_erase.mpr ⟨hv.2, hv.1⟩
      exact (mem_deleteVertsGraph_edgeSet_iff.mp hdel).2 v hv'
    · obtain ⟨H_S, R_S, rfl, hH, _, _, hR, _, _⟩ := hB
      intro e he v hv
      have hv' : v ∈ terminals ce2Instance.family \ S := by rwa [hT]
      rcases Finset.mem_union.mp he with h | h
      · exact (mem_deleteVertsGraph_edgeSet_iff.mp (hH e h)).2 v hv'
      · exact (mem_deleteVertsGraph_edgeSet_iff.mp (hR e h)).2 v hv'
  -- Helper: check restricted coverage for a candidate edge set `E ⊆ ce2Edges` avoiding `T \ S`
  -- by checking component charges of `E` on `S`-components!
  have hgp2p_rest_cov : ∀ (E : Finset (Sym2 (Fin 9))),
      (∀ e ∈ E, ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 9)) \ S, v ∉ e) →
      (∀ s ∈ S, 0 ≤ ∑ v ∈ compVerts E ((edgeGraph E).connectedComponentMk s), ce2Charge v) →
      CoversFamily (restrictedFamily ce2Instance.family S) E := by
    intro E hE_av hcomp_nn
    rw [coversFamily_iff]
    intro A hA
    obtain ⟨hAF, hAdisj⟩ := mem_restrictedFamily_iff.mp hA
    rw [hT] at hAdisj
    rw [GP2PInstance.mem_family_iff] at hAF
    by_contra hnot
    -- `A` must contain some negative vertex, which lies in `{0,1,2,3}`, hence in `S` (by `hAdisj`)
    have hA_neg_in_S : ∀ v ∈ A, ce2Charge v < 0 → v ∈ S := by
      intro v hvA hvneg
      have hvT : v ∈ ({0, 1, 2, 3} : Finset (Fin 9)) := by
        fin_cases v <;> simp [ce2Charge] at hvneg ⊢
      by_contra hvS
      exact Finset.disjoint_left.mp hAdisj hvA (Finset.mem_sdiff.mpr ⟨hvT, hvS⟩)
    -- Every `s ∈ S ∩ A` has its whole `E`-component inside `A`, and `E`-components partition `A`
    classical
    let _ : Fintype (edgeGraph E).ConnectedComponent :=
      Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph E))
    let compsA : Finset (edgeGraph E).ConnectedComponent :=
      Finset.univ.filter (fun c => ∃ v ∈ compVerts E c, v ∈ A)
    have hA_eq : A = uncontract E compsA := by
      ext v
      rw [mem_uncontract_iff]
      simp only [compsA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; exact ⟨v, mem_compVerts_iff.mpr rfl, hv⟩
      · rintro ⟨w, hw, hwA⟩
        exact (mem_iff_of_reachable_of_not_covers hnot
          (SimpleGraph.ConnectedComponent.exact (mem_compVerts_iff.mp hw))).mp hwA
    have hcomp_ge0 : ∀ c ∈ compsA, 0 ≤ ∑ v ∈ compVerts E c, ce2Charge v := by
      intro c hc
      by_cases hexS : ∃ s ∈ S, s ∈ compVerts E c
      · obtain ⟨s, hsS, hsc⟩ := hexS
        rw [← mem_compVerts_iff.mp hsc]
        exact hcomp_nn s hsS
      · push Not at hexS
        refine Finset.sum_nonneg fun v hv => ?_
        by_contra hlt; push Not at hlt
        have hvA : v ∈ A := by
          rw [hA_eq, mem_uncontract_iff, mem_compVerts_iff.mp hv]; exact hc
        exact hexS v (hA_neg_in_S v hvA hlt) hv
    have hsum_ge0 : 0 ≤ ∑ v ∈ A, ce2Charge v := by
      rw [hA_eq]
      have hbi : uncontract E compsA = compsA.biUnion (compVerts E) := by
        ext v; simp only [mem_uncontract_iff, Finset.mem_biUnion, mem_compVerts_iff]
        exact ⟨fun hv => ⟨_, hv, rfl⟩, fun ⟨_, hc, h⟩ => h ▸ hc⟩
      rw [hbi, Finset.sum_biUnion]
      · exact Finset.sum_nonneg hcomp_ge0
      · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro v h1 h2; exact hne ((mem_compVerts_iff.mp h1).symm.trans (mem_compVerts_iff.mp h2))
    change (∑ v ∈ A, ce2Charge v) < 0 at hAF
    omega
  -- Also note: any feasible edge set in `G_S` on a disconnected `S` is impossible!
  have hdisc : ∀ {S₀ : Finset (Fin 9)} (u v : Fin 9), u ∈ S₀ → v ∈ S₀ →
      (∃ A : Finset (Fin 9), u ∈ A ∧ v ∉ A ∧
        ∀ e ∈ ce2Edges, (∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 9)) \ S₀, x ∉ e) → ¬ EdgeCoversSet e A) →
      ¬ (∃ H : Finset (Sym2 (Fin 9)),
        (∀ e ∈ H,
          e ∈ (deleteVertsGraph ce2Instance.graph (terminals ce2Instance.family \ S₀)).edgeSet) ∧
        ∀ a ∈ S₀, ∀ b ∈ S₀, (edgeGraph H).Reachable a b) := by
    rintro S₀ u v hu hv ⟨A, huA, hvA, hno⟩ ⟨H, hHG, hHconn⟩
    obtain ⟨e, heH, hcov⟩ := hreach_dec H u v (hHconn u hu v hv) A huA hvA
    have hdel := mem_deleteVertsGraph_edgeSet_iff.mp (hHG e heH)
    exact hno e (ce2_mem_edgeSet_iff.mp hdel.1) (fun x hx => hdel.2 x (hT ▸ hx)) hcov
  -- Now handle each of the 15 nonempty subsets `S ⊆ {0, 1, 2, 3}`!
  -- First rule out the 5 disconnected subsets cleanly via `hdisc`:
  have hnot_disc : S ≠ {0, 2} ∧ S ≠ {0, 3} ∧ S ≠ {1, 3} ∧ S ≠ {0, 1, 3} ∧ S ≠ {0, 2, 3} := by
    have hcard_ge2 : ∀ S₀ : Finset (Fin 9), 2 ≤ S₀.card → S = S₀ →
        ∃ H : Finset (Sym2 (Fin 9)),
          (∀ e ∈ H,
            e ∈ (deleteVertsGraph ce2Instance.graph (terminals ce2Instance.family \ S₀)).edgeSet) ∧
          ∀ a ∈ S₀, ∀ b ∈ S₀, (edgeGraph H).Reachable a b := by
      intro S₀ hc2 hEq; subst hEq
      unfold IsSection5ExactBlockCover at hB
      have hne1 : S.card ≠ 1 := by omega
      simp only [hne1, ↓reduceIte] at hB
      obtain ⟨H_S, _, _, hH, hHconn, _⟩ := hB
      exact ⟨H_S, hH, hHconn⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hEq
      refine hdisc (S₀ := {0, 2}) 0 2 (by decide) (by decide) ⟨{0, 4}, by decide, by decide, ?_⟩
        (hcard_ge2 {0, 2} (by decide) hEq)
      intro e he hav hcov
      simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 1 (by decide) (by decide)
      · exact hav 1 (by decide) (by decide)
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 3 (by decide) (by decide)
      · exact hav 1 (by decide) (by decide)
    · intro hEq
      refine hdisc (S₀ := {0, 3}) 0 3 (by decide) (by decide) ⟨{0, 4}, by decide, by decide, ?_⟩
        (hcard_ge2 {0, 3} (by decide) hEq)
      intro e he hav hcov
      simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 1 (by decide) (by decide)
      · exact hav 1 (by decide) (by decide)
      · exact hav 2 (by decide) (by decide)
      · exact hav 2 (by decide) (by decide)
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 1 (by decide) (by decide)
    · intro hEq
      refine hdisc (S₀ := {1, 3}) 1 3 (by decide) (by decide)
        ⟨{1, 4, 5, 7}, by decide, by decide, ?_⟩
        (hcard_ge2 {1, 3} (by decide) hEq)
      intro e he hav hcov
      simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hav 0 (by decide) (by decide)
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 2 (by decide) (by decide)
      · exact hav 2 (by decide) (by decide)
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
    · intro hEq
      refine hdisc (S₀ := {0, 1, 3}) 0 3 (by decide) (by decide)
        ⟨{0, 1, 4, 5, 7}, by decide, by decide, ?_⟩
        (hcard_ge2 {0, 1, 3} (by decide) hEq)
      intro e he hav hcov
      simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 2 (by decide) (by decide)
      · exact hav 2 (by decide) (by decide)
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
    · intro hEq
      refine hdisc (S₀ := {0, 2, 3}) 0 3 (by decide) (by decide) ⟨{0, 4}, by decide, by decide, ?_⟩
        (hcard_ge2 {0, 2, 3} (by decide) hEq)
      intro e he hav hcov
      simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 1 (by decide) (by decide)
      · exact hav 1 (by decide) (by decide)
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · rw [edgeCoversSet_mk_iff] at hcov; revert hcov; decide
      · exact hav 1 (by decide) (by decide)
  -- Helper for singletons: if `E₀` is a restricted cover of `{t}` with `∑ ce2NatCost = c₀` and
  -- every edge in `B` is in `allowed`, and any `B` covering `{t}` has `cost ≥ c₀` with equality
  -- forcing `B = E₀`, conclude!
  have hsing_unique : ∀ (t : Fin 9) (e₀ : Sym2 (Fin 9)) (allowed : Finset (Sym2 (Fin 9))),
      S = {t} → e₀ ∈ allowed →
      (∀ e ∈ allowed, e ∈ ce2Edges ∧ ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 9)) \ {t}, v ∉ e) →
      (∀ e ∈ B, e ∈ allowed) →
      (∀ e ∈ allowed, e ≠ e₀ → ce2NatCost e₀ < ce2NatCost e) →
      (0 < ce2NatCost e₀) →
      IsRestrictedCover ce2Instance.graph ce2Instance.family {t} {e₀} →
      B = {e₀} := by
    intro t e₀ allowed hSt he₀_all hall_ok hB_all hstrict hpos0 hrest_e₀
    subst hSt
    unfold IsSection5ExactBlockCover at hB
    simp only [Finset.card_singleton, ↓reduceIte] at hB
    have hcost_le : ∑ e ∈ B, ce2NatCost e ≤ ce2NatCost e₀ := by
      have h := hB.2 {e₀} hrest_e₀
      rw [ce2_edgeSetCost_eq_cast, ce2_edgeSetCost_eq_cast, Finset.sum_singleton] at h
      exact_mod_cast h
    have ht_halo : ({t} : Finset (Fin 9)) ∈ haloFamily ce2Instance.family {t} := by
      have htT : t ∈ ({0, 1, 2, 3} : Finset (Fin 9)) := hS_sub (Finset.mem_singleton_self t)
      have htneg : ce2Charge t < 0 := by
        fin_cases t <;> simp [ce2Charge] at htT ⊢
      refine mem_haloFamily_iff.mpr ⟨by rw [GP2PInstance.mem_family_iff]; simpa,
        fun C' hC' hne hsub => ?_⟩
      obtain ⟨u, rfl, _⟩ := core_eq_singleton hdc hemp hC'
      exact hne (by rw [Finset.singleton_subset_iff, Finset.mem_singleton] at hsub; rw [hsub])
    obtain ⟨e, heB, _⟩ := edgeSetCoversSet_iff.mp
      ((coversFamily_iff.mp (isRestrictedCover_iff.mp hB.1).1.coversFamily) {t} ht_halo)
    have he_eq : e = e₀ := by
      by_contra hne
      have hlt := hstrict e (hB_all e heB) hne
      have hle := Finset.single_le_sum (f := ce2NatCost) (fun _ _ => Nat.zero_le _) heB
      omega
    rw [he_eq] at heB
    ext f
    simp only [Finset.mem_singleton]
    constructor
    · intro hfB
      by_contra hne
      have hpair : ({e₀, f} : Finset (Sym2 (Fin 9))) ⊆ B :=
        Finset.insert_subset heB (Finset.singleton_subset_iff.mpr hfB)
      have hsum_le := Finset.sum_le_sum_of_subset (f := ce2NatCost) hpair
      rw [Finset.sum_pair (Ne.symm hne)] at hsum_le
      have hflt := hstrict f (hB_all f hfB) hne
      omega
    · rintro rfl; exact heB
  -- Helper for `|S| ≥ 2`: given the unique tree `H₀` spanning `S` (forced by cut sets!) and the
  -- unique cheapest residual edge `r₀` (forced by `A_H`!), conclude `B = insert r₀ H₀`!
  have hblock_unique : ∀ (H₀ : Finset (Sym2 (Fin 9))) (r₀ : Sym2 (Fin 9))
      (allowed : Finset (Sym2 (Fin 9))) (A_H : Finset (Fin 9)),
      2 ≤ S.card →
      H₀ ⊆ allowed → r₀ ∈ allowed → r₀ ∉ H₀ →
      (∀ e ∈ allowed, e ∈ ce2Edges ∧ ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 9)) \ S, v ∉ e) →
      (∀ e ∈ ce2Edges, (∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 9)) \ S, v ∉ e) → e ∈ allowed) →
      (∀ H : Finset (Sym2 (Fin 9)), H ⊆ allowed →
        (∀ u ∈ S, ∀ v ∈ S, (edgeGraph H).Reachable u v) → H₀ ⊆ H) →
      (∀ u ∈ S, ∀ v ∈ S, (edgeGraph H₀).Reachable u v) →
      (∀ e ∈ allowed, 0 < ce2NatCost e) →
      (Disjoint A_H ({0, 1, 2, 3} \ S) ∧ (∑ v ∈ A_H, ce2Charge v) < 0 ∧
        ∀ e ∈ H₀, ce2CoversDec e A_H = false) →
      (∀ e ∈ allowed \ H₀, e ≠ r₀ → ce2NatCost r₀ < ce2NatCost e) →
      CoversFamily (restrictedFamily ce2Instance.family S) (H₀ ∪ {r₀}) →
      B = H₀ ∪ {r₀} := by
    intro H₀ r₀ allowed A_H hcard2 hH₀_all hr₀_all hr₀_nH₀ hall_ok hall_comp hH₀_forced hH₀_conn
      hpos_all ⟨hAH_disj, hAH_neg, hAH_nocov_dec⟩ hstrict_r hcov_cand
    have hAH_nocov : ∀ e ∈ H₀, ¬ EdgeCoversSet e A_H := fun e he hcov => by
      have h1 := (edgeCoversSet_iff_ce2CoversDec e A_H).mp hcov
      rw [hAH_nocov_dec e he] at h1; exact Bool.false_ne_true h1
    unfold IsSection5ExactBlockCover at hB
    have hne1 : S.card ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at hB
    obtain ⟨H_S, R_S, rfl, hHG, hHconn, hHopt, hRG, hcov_HR, hRopt⟩ := hB
    have hH_sub_all : H_S ⊆ allowed := fun e he => by
      have hd := mem_deleteVertsGraph_edgeSet_iff.mp (hHG e he)
      exact hall_comp e (ce2_mem_edgeSet_iff.mp hd.1) (fun v hv => hd.2 v (hT ▸ hv))
    have hR_sub_all : R_S ⊆ allowed := fun e he => by
      have hd := mem_deleteVertsGraph_edgeSet_iff.mp (hRG e he)
      exact hall_comp e (ce2_mem_edgeSet_iff.mp hd.1) (fun v hv => hd.2 v (hT ▸ hv))
    have hH₀_sub_HS : H₀ ⊆ H_S := hH₀_forced H_S hH_sub_all hHconn
    have hH₀_G : ∀ e ∈ H₀, e ∈ (deleteVertsGraph ce2Instance.graph
        (terminals ce2Instance.family \ S)).edgeSet := fun e he => by
      rw [mem_deleteVertsGraph_edgeSet_iff]
      exact ⟨ce2_mem_edgeSet_iff.mpr (hall_ok e (hH₀_all he)).1,
        fun v hv => (hall_ok e (hH₀_all he)).2 v (hT ▸ hv)⟩
    have hHS_eq : H_S = H₀ := by
      have hle := hHopt H₀ hH₀_G hH₀_conn
      rw [ce2_edgeSetCost_eq_cast, ce2_edgeSetCost_eq_cast] at hle
      have hleN : ∑ e ∈ H_S, ce2NatCost e ≤ ∑ e ∈ H₀, ce2NatCost e := by exact_mod_cast hle
      ext e
      refine ⟨fun he => ?_, fun he => hH₀_sub_HS he⟩
      by_contra hne
      have h1 : ∑ f ∈ insert e H₀, ce2NatCost f ≤ ∑ f ∈ H_S, ce2NatCost f :=
        Finset.sum_le_sum_of_subset (Finset.insert_subset he hH₀_sub_HS)
      rw [Finset.sum_insert hne] at h1
      have hpos := hpos_all e (hH_sub_all he)
      omega
    rw [hHS_eq] at hcov_HR hRopt ⊢
    have hr₀_G : ∀ e ∈ ({r₀} : Finset (Sym2 (Fin 9))), e ∈ (deleteVertsGraph ce2Instance.graph
        (terminals ce2Instance.family \ S)).edgeSet := fun e he => by
      rw [Finset.mem_singleton.mp he, mem_deleteVertsGraph_edgeSet_iff]
      exact ⟨ce2_mem_edgeSet_iff.mpr (hall_ok r₀ hr₀_all).1,
        fun v hv => (hall_ok r₀ hr₀_all).2 v (hT ▸ hv)⟩
    have hR_le : ∑ e ∈ R_S, ce2NatCost e ≤ ce2NatCost r₀ := by
      have h := hRopt {r₀} hr₀_G hcov_cand
      rw [ce2_edgeSetCost_eq_cast, ce2_edgeSetCost_eq_cast, Finset.sum_singleton] at h
      exact_mod_cast h
    obtain ⟨e, heUR, hecov⟩ := hcov_test hcov_HR A_H hAH_disj hAH_neg
    have heR : e ∈ R_S := by
      rcases Finset.mem_union.mp heUR with h1 | h2
      · exact (hAH_nocov e h1 hecov).elim
      · exact h2
    have he_notH₀ : e ∉ H₀ := fun h => hAH_nocov e h hecov
    have he_eq : e = r₀ := by
      by_contra hne
      have hlt := hstrict_r e (Finset.mem_sdiff.mpr ⟨hR_sub_all heR, he_notH₀⟩) hne
      have hle := Finset.single_le_sum (f := ce2NatCost) (fun _ _ => Nat.zero_le _) heR
      omega
    rw [he_eq] at heR
    have hRS_eq : R_S = {r₀} := by
      ext f
      simp only [Finset.mem_singleton]
      constructor
      · intro hfR
        by_contra hne
        have hpair : ({r₀, f} : Finset (Sym2 (Fin 9))) ⊆ R_S :=
          Finset.insert_subset heR (Finset.singleton_subset_iff.mpr hfR)
        have hsum := Finset.sum_le_sum_of_subset (f := ce2NatCost) hpair
        rw [Finset.sum_pair (Ne.symm hne)] at hsum
        have hfpos := hpos_all f (hR_sub_all hfR)
        omega
      · rintro rfl; exact heR
    rw [hRS_eq]
  -- Now dispatch the 10 connected subsets of `{0, 1, 2, 3}`!
  have hS_ten : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨
      S = {0, 1} ∨ S = {1, 2} ∨ S = {2, 3} ∨
      S = {0, 1, 2} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2, 3} := by
    have hall : ∀ b0 b1 b2 b3 : Bool,
        ce2FromBits b0 b1 b2 b3 ∈
          ([∅, {0, 2}, {0, 3}, {1, 3}, {0, 1, 3}, {0, 2, 3},
            {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3},
            {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}] : List (Finset (Fin 9))) := by decide
    have hmem : S ∈ ([∅, {0, 2}, {0, 3}, {1, 3}, {0, 1, 3}, {0, 2, 3},
        {0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3},
        {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}] : List (Finset (Fin 9))) := by
      rw [ce2_eq_fromBits hS_sub]; exact hall _ _ _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hSne' : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS_ne
    rcases hmem with h | h | h | h | h | h | h
    · exact (hSne' h).elim
    · exact (hnot_disc.1 h).elim
    · exact (hnot_disc.2.1 h).elim
    · exact (hnot_disc.2.2.1 h).elim
    · exact (hnot_disc.2.2.2.1 h).elim
    · exact (hnot_disc.2.2.2.2 h).elim
    · exact h
  -- Reusable helper for showing `{s(t, w)}` is a restricted cover for singleton `{t}`
  have hsing_rest : ∀ (t w : Fin 9), S = {t} → t ∈ ({0, 1, 2, 3} : Finset (Fin 9)) →
      w ∉ ({0, 1, 2, 3} : Finset (Fin 9)) → s(t, w) ∈ ce2Edges →
      IsRestrictedCover ce2Instance.graph ce2Instance.family {t} {s(t, w)} := by
    intro t w hSt htT hwT htw
    subst hSt
    rw [isRestrictedCover_iff_deleteVerts hdc hemp, isFeasibleCover_iff]
    refine ⟨fun e he => ?_, ?_⟩
    · rw [Finset.mem_singleton] at he; subst he
      rw [mem_deleteVertsGraph_edgeSet_iff, hT]
      refine ⟨ce2_mem_edgeSet_iff.mpr htw, fun v hv hve => ?_⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact (Finset.mem_erase.mp hv).1 rfl
      · exact hwT (Finset.mem_of_mem_erase hv)
    · have hcov_r : CoversFamily (restrictedFamily ce2Instance.family {t}) {s(t, w)} := by
        refine hgp2p_rest_cov {s(t, w)} (fun e he v hv hve => ?_) (fun s hs => ?_)
        · rw [Finset.mem_singleton] at he; subst he
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hv
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact hv.2 rfl
          · exact hwT hv.1
        · rw [Finset.mem_singleton.mp hs]
          have hne : t ≠ w := fun h => hwT (h ▸ htT)
          have hcomp : compVerts {s(t, w)} ((edgeGraph {s(t, w)}).connectedComponentMk t) =
              {t, w} := by
            ext x; rw [mem_compVerts_iff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hEq
              by_cases hxt : x = t
              · exact Or.inl hxt
              · obtain ⟨e, he, hxe⟩ := exists_edge_inc_of_reachable_ne
                  (SimpleGraph.ConnectedComponent.exact hEq).symm hxt
                rw [Finset.mem_singleton] at he; subst he
                exact Sym2.mem_iff.mp hxe
            · rintro (rfl | rfl)
              · rfl
              · exact SimpleGraph.ConnectedComponent.eq.mpr
                  (edgeGraph_adj_iff.mpr ⟨Finset.mem_singleton_self _, hne⟩).symm.reachable
          rw [hcomp, Finset.sum_pair hne]
          fin_cases t <;> fin_cases w <;> simp [ce2Charge] at htT hwT ⊢
      rw [coversFamily_iff]
      intro A hA
      have hA_rest : A ∈ restrictedFamily ce2Instance.family {t} := by
        obtain ⟨hAF, hno⟩ := mem_haloFamily_iff.mp hA
        refine mem_restrictedFamily_iff.mpr ⟨hAF, Finset.disjoint_left.mpr fun v hvA hv => ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hv
        have hcore_v : IsCore ce2Instance.family {v} := (isCore_singleton_iff hemp).mpr hv.1
        exact hno {v} hcore_v (fun h => hv.2 (Finset.singleton_injective h))
          (Finset.singleton_subset_iff.mpr hvA)
      exact (coversFamily_iff.mp hcov_r) A hA_rest
  -- Reusable helper: edge `e₀` is forced in any spanning subgraph of `S` if deleting `e₀` separates
  -- `u ∈ S` from `v ∈ S` across cut `A`!
  have hforce_edge : ∀ {H allowed : Finset (Sym2 (Fin 9))} {e₀ : Sym2 (Fin 9)}
      (u v : Fin 9) (A : Finset (Fin 9)),
      H ⊆ allowed → u ∈ S → v ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, (edgeGraph H).Reachable a b) →
      u ∈ A → v ∉ A →
      (∀ e ∈ allowed, e ≠ e₀ → ce2CoversDec e A = false) → e₀ ∈ H := by
    intro H allowed e₀ u v A hH_all hu hv hHconn huA hvA honly
    obtain ⟨e, heH, hcov⟩ := hreach_dec H u v (hHconn u hu v hv) A huA hvA
    by_contra hne
    have h1 := (edgeCoversSet_iff_ce2CoversDec e A).mp hcov
    rw [honly e (hH_all heH) (fun h => hne (h ▸ heH))] at h1
    exact Bool.false_ne_true h1
  -- Helper: adjacent reachability in `edgeGraph E`
  have hadj_reach : ∀ {E : Finset (Sym2 (Fin 9))} (a b : Fin 9),
      s(a, b) ∈ E → a ≠ b → (edgeGraph E).Reachable a b := fun a b h hne =>
    (edgeGraph_adj_iff.mpr ⟨h, hne⟩).reachable
  -- Helper: check `∀ s ∈ S, 0 ≤ comp charge` when `V_blk` is a single component of `E`
  have hcomp_one : ∀ (E : Finset (Sym2 (Fin 9))) (V_blk : Finset (Fin 9)),
      S ⊆ V_blk → (∀ u ∈ V_blk, ∀ v ∈ V_blk, (edgeGraph E).Reachable u v) →
      (∀ e ∈ E, ∀ x ∈ e, x ∈ V_blk) →
      (0 ≤ ∑ v ∈ V_blk, ce2Charge v) →
      ∀ s ∈ S, 0 ≤ ∑ v ∈ compVerts E ((edgeGraph E).connectedComponentMk s), ce2Charge v := by
    intro E V_blk hSV hVconn hEin hnn s hsS
    have hcomp_eq : compVerts E ((edgeGraph E).connectedComponentMk s) = V_blk := by
      ext x
      rw [mem_compVerts_iff]
      constructor
      · intro hEq
        by_cases hxs : x = s
        · exact hxs ▸ hSV hsS
        · obtain ⟨e, heE, hxe⟩ := exists_edge_inc_of_reachable_ne
            (SimpleGraph.ConnectedComponent.exact hEq).symm hxs
          exact hEin e heE x hxe
      · intro hxV
        exact SimpleGraph.ConnectedComponent.eq.mpr (hVconn x hxV s (hSV hsS))
    rw [hcomp_eq]; exact hnn
  -- Dispatch all 10 connected subsets `S`!
  rcases hS_ten with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- S = {0}
    have hEq := hsing_unique 0 s(0, 4) {s(0, 4)} rfl (by decide) (by decide)
      (fun e he => by
        have h1 := hB_sub_edges he; have h2 := hB_avoid e he
        simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact (h2 1 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim
        · exact (h2 2 (by decide) (by decide)).elim
        · exact (h2 2 (by decide) (by decide)).elim
        · exact (h2 3 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim)
      (by decide) (by decide) (hsing_rest 0 4 rfl (by decide) (by decide) (by decide))
    rw [hEq]; rfl
  · -- S = {1}
    have hEq := hsing_unique 1 s(1, 4) {s(1, 4), s(1, 5), s(1, 7)} rfl (by decide) (by decide)
      (fun e he => by
        have h1 := hB_sub_edges he; have h2 := hB_avoid e he
        simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h2 0 (by decide) (by decide)).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact (h2 2 (by decide) (by decide)).elim
        · exact (h2 2 (by decide) (by decide)).elim
        · exact (h2 3 (by decide) (by decide)).elim
        · exact Or.inr (Or.inr rfl))
      (by decide) (by decide) (hsing_rest 1 4 rfl (by decide) (by decide) (by decide))
    rw [hEq]; rfl
  · -- S = {2}
    have hEq := hsing_unique 2 s(2, 5) {s(2, 5), s(2, 6)} rfl (by decide) (by decide)
      (fun e he => by
        have h1 := hB_sub_edges he; have h2 := hB_avoid e he
        simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h2 0 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (h2 3 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim)
      (by decide) (by decide) (hsing_rest 2 5 rfl (by decide) (by decide) (by decide))
    rw [hEq]; rfl
  · -- S = {3}
    have hEq := hsing_unique 3 s(3, 6) {s(3, 6)} rfl (by decide) (by decide)
      (fun e he => by
        have h1 := hB_sub_edges he; have h2 := hB_avoid e he
        simp only [ce2Edges, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h2 0 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim
        · exact (h2 1 (by decide) (by decide)).elim
        · exact (h2 2 (by decide) (by decide)).elim
        · exact (h2 2 (by decide) (by decide)).elim
        · rfl
        · exact (h2 1 (by decide) (by decide)).elim)
      (by decide) (by decide) (hsing_rest 3 6 rfl (by decide) (by decide) (by decide))
    rw [hEq]; rfl
  · -- S = {0, 1}
    let H₀ : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 4)}
    let all : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 4), s(1, 5), s(1, 7)}
    have hEq := hblock_unique H₀ s(1, 5) all {0, 1, 4} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun H hH hconn => by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hforce_edge 0 1 {0} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 0 1 {0, 4} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide))
      (fun u hu v hv => by
        have r04 : (edgeGraph H₀).Reachable 0 4 := hadj_reach 0 4 (by decide) (by decide)
        have r14 : (edgeGraph H₀).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
        have r01 : (edgeGraph H₀).Reachable 0 1 := r04.trans r14.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact .refl _
        · exact r01
        · exact r01.symm
        · exact .refl _)
      (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      (hgp2p_rest_cov (H₀ ∪ {s(1, 5)}) (by decide)
        (hcomp_one (H₀ ∪ {s(1, 5)}) {0, 1, 4, 5} (by decide)
          (fun u hu v hv => by
            let E := H₀ ∪ {s(1, 5)}
            have r04 : (edgeGraph E).Reachable 0 4 := hadj_reach 0 4 (by decide) (by decide)
            have r14 : (edgeGraph E).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
            have r15 : (edgeGraph E).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
            have h4 : ∀ x ∈ ({0, 1, 4, 5} : Finset (Fin 9)), (edgeGraph E).Reachable 4 x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact r04.symm
              · exact r14.symm
              · exact .refl _
              · exact r14.symm.trans r15
            exact (h4 u hu).symm.trans (h4 v hv))
          (by decide) (by decide)))
    rw [hEq]; decide
  · -- S = {1, 2}
    let H₀ : Finset (Sym2 (Fin 9)) := {s(1, 5), s(2, 5)}
    let all : Finset (Sym2 (Fin 9)) := {s(1, 4), s(1, 5), s(2, 5), s(2, 6), s(1, 7)}
    have hEq := hblock_unique H₀ s(1, 4) all {1, 2, 5} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun H hH hconn => by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hforce_edge 1 2 {1, 4, 7} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 1 2 {1, 4, 5, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide))
      (fun u hu v hv => by
        have r15 : (edgeGraph H₀).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
        have r25 : (edgeGraph H₀).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
        have r12 : (edgeGraph H₀).Reachable 1 2 := r15.trans r25.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact .refl _
        · exact r12
        · exact r12.symm
        · exact .refl _)
      (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      (hgp2p_rest_cov (H₀ ∪ {s(1, 4)}) (by decide)
        (hcomp_one (H₀ ∪ {s(1, 4)}) {1, 2, 4, 5} (by decide)
          (fun u hu v hv => by
            let E := H₀ ∪ {s(1, 4)}
            have r14 : (edgeGraph E).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
            have r15 : (edgeGraph E).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
            have r25 : (edgeGraph E).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
            have h1 : ∀ x ∈ ({1, 2, 4, 5} : Finset (Fin 9)), (edgeGraph E).Reachable 1 x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact .refl _
              · exact r15.trans r25.symm
              · exact r14
              · exact r15
            exact (h1 u hu).symm.trans (h1 v hv))
          (by decide) (by decide)))
    rw [hEq]; decide
  · -- S = {2, 3}
    let H₀ : Finset (Sym2 (Fin 9)) := {s(2, 6), s(3, 6)}
    let all : Finset (Sym2 (Fin 9)) := {s(2, 5), s(2, 6), s(3, 6)}
    have hEq := hblock_unique H₀ s(2, 5) all {2, 3, 6} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun H hH hconn => by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hforce_edge 2 3 {2, 5} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 2 3 {2, 5, 6} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide))
      (fun u hu v hv => by
        have r26 : (edgeGraph H₀).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
        have r36 : (edgeGraph H₀).Reachable 3 6 := hadj_reach 3 6 (by decide) (by decide)
        have r23 : (edgeGraph H₀).Reachable 2 3 := r26.trans r36.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact .refl _
        · exact r23
        · exact r23.symm
        · exact .refl _)
      (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      (hgp2p_rest_cov (H₀ ∪ {s(2, 5)}) (by decide)
        (hcomp_one (H₀ ∪ {s(2, 5)}) {2, 3, 5, 6} (by decide)
          (fun u hu v hv => by
            let E := H₀ ∪ {s(2, 5)}
            have r25 : (edgeGraph E).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
            have r26 : (edgeGraph E).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
            have r36 : (edgeGraph E).Reachable 3 6 := hadj_reach 3 6 (by decide) (by decide)
            have h2 : ∀ x ∈ ({2, 3, 5, 6} : Finset (Fin 9)), (edgeGraph E).Reachable 2 x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact .refl _
              · exact r26.trans r36.symm
              · exact r25
              · exact r26
            exact (h2 u hu).symm.trans (h2 v hv))
          (by decide) (by decide)))
    rw [hEq]; decide
  · -- S = {0, 1, 2}
    let H₀ : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 4), s(1, 5), s(2, 5)}
    let all : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 4), s(1, 5), s(2, 5), s(2, 6), s(1, 7)}
    have hEq := hblock_unique H₀ s(2, 6) all {0, 1, 2, 4, 5} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun H hH hconn => by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hforce_edge 0 2 {0} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 0 2 {0, 4} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 0 2 {0, 1, 4, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide)
        · exact hforce_edge 0 2 {0, 1, 4, 5, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide))
      (fun u hu v hv => by
        have r04 : (edgeGraph H₀).Reachable 0 4 := hadj_reach 0 4 (by decide) (by decide)
        have r14 : (edgeGraph H₀).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
        have r15 : (edgeGraph H₀).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
        have r25 : (edgeGraph H₀).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
        have h1 : ∀ x ∈ ({0, 1, 2} : Finset (Fin 9)), (edgeGraph H₀).Reachable 1 x := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact r14.trans r04.symm
          · exact .refl _
          · exact r15.trans r25.symm
        exact (h1 u hu).symm.trans (h1 v hv))
      (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      (hgp2p_rest_cov (H₀ ∪ {s(2, 6)}) (by decide)
        (hcomp_one (H₀ ∪ {s(2, 6)}) {0, 1, 2, 4, 5, 6} (by decide)
          (fun u hu v hv => by
            let E := H₀ ∪ {s(2, 6)}
            have r04 : (edgeGraph E).Reachable 0 4 := hadj_reach 0 4 (by decide) (by decide)
            have r14 : (edgeGraph E).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
            have r15 : (edgeGraph E).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
            have r25 : (edgeGraph E).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
            have r26 : (edgeGraph E).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
            have h1 : ∀ x ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 9)), (edgeGraph E).Reachable 1 x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
              · exact r14.trans r04.symm
              · exact .refl _
              · exact r15.trans r25.symm
              · exact r14
              · exact r15
              · exact (r15.trans r25.symm).trans r26
            exact (h1 u hu).symm.trans (h1 v hv))
          (by decide) (by decide)))
    rw [hEq]; decide
  · -- S = {1, 2, 3}
    let H₀ : Finset (Sym2 (Fin 9)) := {s(1, 5), s(2, 5), s(2, 6), s(3, 6)}
    let all : Finset (Sym2 (Fin 9)) := {s(1, 4), s(1, 5), s(2, 5), s(2, 6), s(3, 6), s(1, 7)}
    have hEq := hblock_unique H₀ s(1, 4) all {1, 2, 3, 5, 6} (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun H hH hconn => by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact hforce_edge 1 3 {1, 4, 7} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 1 3 {1, 4, 5, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide)
        · exact hforce_edge 1 3 {1, 2, 4, 5, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide)
        · exact hforce_edge 1 3 {1, 2, 4, 5, 6, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide))
      (fun u hu v hv => by
        have r15 : (edgeGraph H₀).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
        have r25 : (edgeGraph H₀).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
        have r26 : (edgeGraph H₀).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
        have r36 : (edgeGraph H₀).Reachable 3 6 := hadj_reach 3 6 (by decide) (by decide)
        have h2 : ∀ x ∈ ({1, 2, 3} : Finset (Fin 9)), (edgeGraph H₀).Reachable 2 x := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact r25.trans r15.symm
          · exact .refl _
          · exact r26.trans r36.symm
        exact (h2 u hu).symm.trans (h2 v hv))
      (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      (hgp2p_rest_cov (H₀ ∪ {s(1, 4)}) (by decide)
        (hcomp_one (H₀ ∪ {s(1, 4)}) {1, 2, 3, 4, 5, 6} (by decide)
          (fun u hu v hv => by
            let E := H₀ ∪ {s(1, 4)}
            have r14 : (edgeGraph E).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
            have r15 : (edgeGraph E).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
            have r25 : (edgeGraph E).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
            have r26 : (edgeGraph E).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
            have r36 : (edgeGraph E).Reachable 3 6 := hadj_reach 3 6 (by decide) (by decide)
            have h2 : ∀ x ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 9)), (edgeGraph E).Reachable 2 x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
              · exact r25.trans r15.symm
              · exact .refl _
              · exact r26.trans r36.symm
              · exact (r25.trans r15.symm).trans r14
              · exact r25
              · exact r26
            exact (h2 u hu).symm.trans (h2 v hv))
          (by decide) (by decide)))
    rw [hEq]; decide
  · -- S = {0, 1, 2, 3}
    let H₀ : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 4), s(1, 5), s(2, 5), s(2, 6), s(3, 6)}
    have hEq := hblock_unique H₀ s(1, 7) ce2Edges {0, 1, 2, 3, 4, 5, 6} (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun e he _ => he)
      (fun H hH hconn => by
        intro e he
        simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hforce_edge 0 3 {0} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 0 3 {0, 4} hH (by decide) (by decide) hconn (by decide) (by decide)
            (by decide)
        · exact hforce_edge 0 3 {0, 1, 4, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide)
        · exact hforce_edge 0 3 {0, 1, 4, 5, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide)
        · exact hforce_edge 0 3 {0, 1, 2, 4, 5, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide)
        · exact hforce_edge 0 3 {0, 1, 2, 4, 5, 6, 7} hH (by decide) (by decide) hconn (by decide)
            (by decide) (by decide))
      (fun u hu v hv => by
        have r04 : (edgeGraph H₀).Reachable 0 4 := hadj_reach 0 4 (by decide) (by decide)
        have r14 : (edgeGraph H₀).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
        have r15 : (edgeGraph H₀).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
        have r25 : (edgeGraph H₀).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
        have r26 : (edgeGraph H₀).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
        have r36 : (edgeGraph H₀).Reachable 3 6 := hadj_reach 3 6 (by decide) (by decide)
        have h1 : ∀ x ∈ ({0, 1, 2, 3} : Finset (Fin 9)), (edgeGraph H₀).Reachable 1 x := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact r14.trans r04.symm
          · exact .refl _
          · exact r15.trans r25.symm
          · exact ((r15.trans r25.symm).trans r26).trans r36.symm
        exact (h1 u hu).symm.trans (h1 v hv))
      (by decide) ⟨by decide, by decide, by decide⟩ (by decide)
      (hgp2p_rest_cov (H₀ ∪ {s(1, 7)}) (by decide)
        (hcomp_one (H₀ ∪ {s(1, 7)}) {0, 1, 2, 3, 4, 5, 6, 7} (by decide)
          (fun u hu v hv => by
            let E := H₀ ∪ {s(1, 7)}
            have r04 : (edgeGraph E).Reachable 0 4 := hadj_reach 0 4 (by decide) (by decide)
            have r14 : (edgeGraph E).Reachable 1 4 := hadj_reach 1 4 (by decide) (by decide)
            have r15 : (edgeGraph E).Reachable 1 5 := hadj_reach 1 5 (by decide) (by decide)
            have r25 : (edgeGraph E).Reachable 2 5 := hadj_reach 2 5 (by decide) (by decide)
            have r26 : (edgeGraph E).Reachable 2 6 := hadj_reach 2 6 (by decide) (by decide)
            have r36 : (edgeGraph E).Reachable 3 6 := hadj_reach 3 6 (by decide) (by decide)
            have r17 : (edgeGraph E).Reachable 1 7 := hadj_reach 1 7 (by decide) (by decide)
            have h1 : ∀ x ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)),
                (edgeGraph E).Reachable 1 x := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact r14.trans r04.symm
              · exact .refl _
              · exact r15.trans r25.symm
              · exact ((r15.trans r25.symm).trans r26).trans r36.symm
              · exact r14
              · exact r15
              · exact (r15.trans r25.symm).trans r26
              · exact r17
            exact (h1 u hu).symm.trans (h1 v hv))
          (by decide) (by decide)))
    rw [hEq]; decide

/-- **Case-2 Disproof #2 (`main.tex:1070-1089`, `main.tex:1139, 1146`, ratio `> α + 1` even with
`α = 1` and feasibility filtering)**:
On the valid 9-vertex, 4-terminal `b(V) = 1 > 0` G-P2P forest `ce2Instance`:
- `opt ≤ 14` (witnessed by `J_opt = {s(0, 4), s(1, 7), s(2, 5), s(3, 6)}`);
- for ANY exact (`α = 1`) Section 5 block-cover oracle `blockSol` and ANY collection `P` of
  nonempty subsets covering `T = {0, 1, 2, 3}` whose union `J = P.biUnion blockSol` is feasible for
  `ce2Instance`, necessarily `{0, 1, 2, 3} ∈ P`, `ce2Edges ⊆ J`, and
  `edgeSetCost ce2Instance.cost J ≥ 35 > 28 = (1 + 1) * 14`. -/
theorem section5_nonsymmetric_dp_ratio_counterexample
    (blockSol : Finset (Fin 9) → Finset (Sym2 (Fin 9)))
    (P : Finset (Finset (Fin 9)))
    (hpart_ne : ∀ S ∈ P, S.Nonempty)
    (hpart_cov : P.biUnion id = terminals ce2Instance.family)
    (hblock : ∀ S ∈ P, IsSection5ExactBlockCover ce2Instance.graph ce2Instance.cost
      ce2Instance.family S (blockSol S))
    (hfeas : ce2Instance.IsFeasible (P.biUnion blockSol)) :
    let J_opt : Finset (Sym2 (Fin 9)) := {s(0, 4), s(1, 7), s(2, 5), s(3, 6)}
    ce2Instance.IsFeasible J_opt ∧
    (1 + 1) * edgeSetCost ce2Instance.cost J_opt <
      edgeSetCost ce2Instance.cost (P.biUnion blockSol) := by
  have ⟨_, hc_nn, _, _, hT⟩ := ce2_props
  obtain ⟨hopt_feas, hopt_cost⟩ := ce2_nonvacuous
  refine ⟨hopt_feas, ?_⟩
  rw [hopt_cost]
  -- Every feasible cover of `ce2Instance` must cover `A_all = {0, 1, 2, 3, 4, 5, 6}` (`b = -1 < 0`)
  have hcov := ((gp2p_isFeasible_iff_isFeasibleCover ce2Instance).mp hfeas).coversFamily
  have hA_mem : ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)) ∈ ce2Instance.family := by
    rw [GP2PInstance.mem_family_iff]; decide
  obtain ⟨e, heJ, hecov⟩ := edgeSetCoversSet_iff.mp ((coversFamily_iff.mp hcov) _ hA_mem)
  have he_ce2 : e ∈ ce2Edges := ce2_mem_edgeSet_iff.mp
    (((gp2p_isFeasible_iff_isFeasibleCover ce2Instance).mp hfeas).subset_edgeSet e heJ)
  have he_eq : e = s((1 : Fin 9), 7) := by
    have hdec := (edgeCoversSet_iff_ce2CoversDec e {0, 1, 2, 3, 4, 5, 6}).mp hecov
    have honly : ∀ f ∈ ce2Edges, ce2CoversDec f {0, 1, 2, 3, 4, 5, 6} = true →
        f = s((1 : Fin 9), 7) := by decide
    exact honly e he_ce2 hdec
  subst he_eq
  obtain ⟨S, hSP, h17_in_S⟩ := Finset.mem_biUnion.mp heJ
  have hS_sub : S ⊆ {0, 1, 2, 3} := by
    intro v hv
    have : v ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨S, hSP, hv⟩
    rwa [hpart_cov, hT] at this
  have hS_exp := ce2_block_cover_unique hS_sub (hpart_ne S hSP) (hblock S hSP)
  -- The only nonempty `S ⊆ {0, 1, 2, 3}` with `s(1, 7) ∈ ce2ExpectedBlock S` is `{0, 1, 2, 3}`.
  have hS_full : S = {0, 1, 2, 3} := by
    have hall : ∀ b0 b1 b2 b3 : Bool,
        (match ce2ExpectedBlock (ce2FromBits b0 b1 b2 b3) with
          | some E => decide (s((1 : Fin 9), 7) ∈ E) | none => false) = true →
        ce2FromBits b0 b1 b2 b3 = {0, 1, 2, 3} := by decide
    have hbits := ce2_eq_fromBits hS_sub
    rw [hbits] at hS_exp h17_in_S ⊢
    refine hall _ _ _ _ ?_
    rw [hS_exp]
    exact decide_eq_true h17_in_S
  subst hS_full
  have hB_eq : blockSol {0, 1, 2, 3} = ce2Edges := by
    have hval : ce2ExpectedBlock {0, 1, 2, 3} = some ce2Edges := by decide
    rw [hval] at hS_exp
    exact (Option.some.inj hS_exp).symm
  have hsub_J : ce2Edges ⊆ P.biUnion blockSol := by
    rw [← hB_eq]
    intro f hf
    exact Finset.mem_biUnion.mpr ⟨{0, 1, 2, 3}, hSP, hf⟩
  have hcost_35 : edgeSetCost ce2Instance.cost ce2Edges = 35 := by
    rw [ce2_edgeSetCost_eq_cast]
    have : ∑ e ∈ ce2Edges, ce2NatCost e = 35 := by decide
    rw [this]; norm_num
  have hle := edgeSetCost_mono hc_nn hsub_J
  linarith

end Counterexample2

end

end Papers.arxiv_2512_20180
