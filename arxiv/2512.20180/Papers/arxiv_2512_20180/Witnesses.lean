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

public import Papers.arxiv_2512_20180.ParameterizedApps
public import Papers.arxiv_2512_20180.Section5Counterexamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Joint Non-Vacuity Witnesses for Headline Theorems

Unconditional non-degenerate finite-graph witnesses (`|V| ≥ 3`, strictly positive edge costs,
nontrivial covers and families) demonstrating that the joint hypotheses of every main theorem and
corollary in `Papers.arxiv_2512_20180` are simultaneously satisfiable on intended-domain
instances:

* `witness_theorem_main`: instantiates `spiderCoveringAlg_approx` (Theorem `t:main`).
* `witness_degreeBounded_proper_cover`: instantiates `exists_degreeBounded_proper_cover`.
* `witness_theorem_P2P`: instantiates `theorem_P2P_approx` (Theorem `t:P2P`).
* `witness_mqt_approx_and_fpt`: instantiates `lemma_MQT_approx` (Lemma `l:MQT`) and
  `corollary_mqt_fpt_four` (Corollary 1).
* `witness_mcs_approx_and_fpt`: instantiates `theorem_MGS_approx` (Theorem `t:MGS`) and
  `corollary_mcs_fpt` (Corollary 2).
* `witness_steinerForest_proper_and_fpt`: instantiates `theorem_fpt_proper` (Theorem `t:fpt`
  Part 1) and `corollary_steinerForest_fpt` (Corollary 3).
* `witness_gp2p_zero_and_red_blue`: instantiates `theorem_fpt_gp2p_zero` and
  `theorem_fpt_gp2p_red_blue` (Theorem `t:fpt-ptp` Parts (ii)–(iii)).

Non-vacuity witnesses for the two Section 5 non-symmetric counterexamples (`ce1_nonvacuous` on
`Fin 5` and `ce2_nonvacuous` on `Fin 9`) live in `Section5Counterexamples.lean`.
-/

namespace Papers.arxiv_2512_20180

public section

section ExactFiniteOracles

universe u

/-- Exact finite-domain Quota Tree oracle (achieving `α = 1`, hence also `α = 3`) by choosing a
minimum-cost feasible subgraph over the finite powerset of `Sym2 W`. -/
private noncomputable def exactQuotaTreeAlg {W : Type u} [Fintype W]
    (Q : QuotaTreeInstance W) : Finset (Sym2 W) := by
  classical
  let feas := (Finset.univ : Finset (Sym2 W)).powerset.filter (fun R => Q.IsFeasible R)
  exact if hne : feas.Nonempty then
    (Finset.exists_min_image feas (edgeSetCost Q.cost) hne).choose
  else ∅

private theorem exactQuotaTreeAlg_spec {W : Type u} [Fintype W]
    (Q : QuotaTreeInstance W) (hc : ∀ e, 0 ≤ Q.cost e) (hfeas : ∃ R, Q.IsFeasible R) :
    Q.IsFeasible (exactQuotaTreeAlg Q) ∧
    ∀ R, Q.IsFeasible R → edgeSetCost Q.cost (exactQuotaTreeAlg Q) ≤ 3 * edgeSetCost Q.cost R := by
  classical
  let feas := (Finset.univ : Finset (Sym2 W)).powerset.filter (fun R => Q.IsFeasible R)
  have hne : feas.Nonempty := by
    obtain ⟨R, hR⟩ := hfeas
    exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), hR⟩⟩
  have hdef : exactQuotaTreeAlg Q =
      (Finset.exists_min_image feas (edgeSetCost Q.cost) hne).choose := by
    unfold exactQuotaTreeAlg
    simp only [feas, hne, ↓reduceDIte]
  rw [hdef]
  have hspec := (Finset.exists_min_image feas (edgeSetCost Q.cost) hne).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun R hR => ?_⟩
  have hRmem : R ∈ feas :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), hR⟩
  have hle := hspec.2 R hRmem
  have hnn := edgeSetCost_nonneg hc R
  linarith

/-- Exact finite-domain single-root Covering Steiner oracle (`α = 1`). -/
private noncomputable def exactCoveringSteinerAlg {W : Type u} [Fintype W] [DecidableEq W]
    (Q : CoveringSteinerInstance W) : Finset (Sym2 W) := by
  classical
  let feas := (Finset.univ : Finset (Sym2 W)).powerset.filter (fun R => Q.IsFeasible R)
  exact if hne : feas.Nonempty then
    (Finset.exists_min_image feas (edgeSetCost Q.cost) hne).choose
  else ∅

private theorem exactCoveringSteinerAlg_spec {W : Type u} [Fintype W] [DecidableEq W]
    (Q : CoveringSteinerInstance W) (hfeas : ∃ R, Q.IsFeasible R) :
    Q.IsFeasible (exactCoveringSteinerAlg Q) ∧
    ∀ R, Q.IsFeasible R →
      edgeSetCost Q.cost (exactCoveringSteinerAlg Q) ≤ 1 * edgeSetCost Q.cost R := by
  classical
  let feas := (Finset.univ : Finset (Sym2 W)).powerset.filter (fun R => Q.IsFeasible R)
  have hne : feas.Nonempty := by
    obtain ⟨R, hR⟩ := hfeas
    exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), hR⟩⟩
  have hdef : exactCoveringSteinerAlg Q =
      (Finset.exists_min_image feas (edgeSetCost Q.cost) hne).choose := by
    unfold exactCoveringSteinerAlg
    simp only [feas, hne, ↓reduceDIte]
  rw [hdef]
  have hspec := (Finset.exists_min_image feas (edgeSetCost Q.cost) hne).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun R hR => ?_⟩
  have hRmem : R ∈ feas :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), hR⟩
  have hle := hspec.2 R hRmem
  linarith

/-- Exact finite-domain restricted halo-cover oracle (`α = 1`) for arbitrary finite families. -/
private noncomputable def exactHaloAlg {W : Type u} [Fintype W]
    (G : SimpleGraph W) (c : Sym2 W → ℝ) (ℱ : Set (Finset W))
    (J : Finset (Sym2 W)) (c₀ : (edgeGraph J).ConnectedComponent)
    (_hc₀ : IsCore (residualFamily ℱ J) {c₀}) : Finset (Sym2 (edgeGraph J).ConnectedComponent) := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  let feas := (Finset.univ : Finset (Sym2 (edgeGraph J).ConnectedComponent)).powerset.filter
    (fun R => IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R)
  exact if hne : feas.Nonempty then
    (Finset.exists_min_image feas (edgeSetCost (contractCost G c J)) hne).choose
  else ∅

private theorem exactHaloAlg_spec {W : Type u} [Fintype W]
    (G : SimpleGraph W) (c : Sym2 W → ℝ) (ℱ : Set (Finset W)) :
    ∀ (J : Finset (Sym2 W)), (∀ e ∈ J, e ∈ G.edgeSet) →
      ∀ (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
        (∃ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀}
          (exactHaloAlg G c ℱ J c₀ hc₀) ∧
        ∀ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
          edgeSetCost (contractCost G c J) (exactHaloAlg G c ℱ J c₀ hc₀) ≤
            1 * edgeSetCost (contractCost G c J) R := by
  classical
  intro J _ c₀ hc₀ hex
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  let feas := (Finset.univ : Finset (Sym2 (edgeGraph J).ConnectedComponent)).powerset.filter
    (fun R => IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R)
  have hne : feas.Nonempty := by
    obtain ⟨R, hR⟩ := hex
    exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), hR⟩⟩
  have hdef : exactHaloAlg G c ℱ J c₀ hc₀ =
      (Finset.exists_min_image feas (edgeSetCost (contractCost G c J)) hne).choose := by
    unfold exactHaloAlg
    simp only [feas, hne, ↓reduceDIte]
  rw [hdef]
  have hspec := (Finset.exists_min_image feas (edgeSetCost (contractCost G c J)) hne).choose_spec
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun R hR => ?_⟩
  have hRmem : R ∈ feas :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), hR⟩
  have hle := hspec.2 R hRmem
  linarith

end ExactFiniteOracles

section ConcreteGraphs

/-- 3-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- 4-vertex path graph `0 — 1 — 2 — 3` on `Fin 4`. -/
def path4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩

/-- Edge set `{s(0, 1), s(1, 2)}` of `path3`. -/
def path3Edges : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}

/-- Two disjoint edges `{s(0, 1), s(2, 3)}` in `path4`. -/
def path4TwoEdges : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}

private theorem path3Edges_sub : ∀ e ∈ path3Edges, e ∈ path3.edgeSet := by
  intro e he
  simp only [path3Edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> simp [path3, SimpleGraph.mem_edgeSet]

private theorem path4TwoEdges_sub : ∀ e ∈ path4TwoEdges, e ∈ path4.edgeSet := by
  intro e he
  simp only [path4TwoEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> simp [path4, SimpleGraph.mem_edgeSet]

private theorem path3_reach_0_2 : (edgeGraph path3Edges).Reachable (0 : Fin 3) 2 := by
  have h01 : (edgeGraph path3Edges).Adj 0 1 :=
    edgeGraph_adj_iff.mpr ⟨by simp [path3Edges], by decide⟩
  have h12 : (edgeGraph path3Edges).Adj 1 2 :=
    edgeGraph_adj_iff.mpr ⟨by simp [path3Edges], by decide⟩
  exact h01.reachable.trans h12.reachable

private theorem path4_reach_0_1 : (edgeGraph path4TwoEdges).Reachable (0 : Fin 4) 1 :=
  (edgeGraph_adj_iff.mpr ⟨by simp [path4TwoEdges], by decide⟩).reachable

private theorem path4_reach_2_3 : (edgeGraph path4TwoEdges).Reachable (2 : Fin 4) 3 :=
  (edgeGraph_adj_iff.mpr ⟨by simp [path4TwoEdges], by decide⟩).reachable

/-- Concrete 4-vertex, 2-group Steiner Forest instance on `path4` with groups `{0, 1}` and
`{2, 3}`. -/
def sfWitnessInst : SteinerForestInstance (Fin 4) (Fin 2) where
  graph := path4
  cost := fun _ => 1
  group := fun i => if i = 0 then {0, 1} else {2, 3}
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · decide
    · decide
    · exact (hij rfl).elim
  two_le_card := by
    intro i; fin_cases i <;> decide

private theorem sfWitness_feasible :
    IsFeasibleCover sfWitnessInst.graph sfWitnessInst.family path4TwoEdges := by
  rw [steinerForest_feasible_iff]
  refine ⟨path4TwoEdges_sub, fun i u hu v hv => ?_⟩
  fin_cases i
  · have hu' : u ∈ ({0, 1} : Finset (Fin 4)) := hu
    have hv' : v ∈ ({0, 1} : Finset (Fin 4)) := hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact .refl _
    · exact path4_reach_0_1
    · exact path4_reach_0_1.symm
    · exact .refl _
  · have hu' : u ∈ ({2, 3} : Finset (Fin 4)) := hu
    have hv' : v ∈ ({2, 3} : Finset (Fin 4)) := hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact .refl _
    · exact path4_reach_2_3
    · exact path4_reach_2_3.symm
    · exact .refl _

end ConcreteGraphs

section HeadlineWitnesses

/-- **Joint non-vacuity witness for Theorem `t:main` (`spiderCoveringAlg_approx`)**:
instantiates `spiderCoveringAlg_approx` on the 4-vertex Steiner Forest instance `sfWitnessInst`
with unit edge costs (`4` cores, feasible cover `path4TwoEdges` of cost `2`). -/
theorem witness_theorem_main :
    ∃ J_out : Finset (Sym2 (Fin 4)),
      IsFeasibleCover sfWitnessInst.graph sfWitnessInst.family J_out ∧
      edgeSetCost (fun _ => (1 : ℝ)) J_out ≤
        (1 + max (1 : ℝ) 2 * Real.log (numCores sfWitnessInst.family ∅ : ℝ)) *
          edgeSetCost (fun _ => (1 : ℝ)) path4TwoEdges := by
  have ⟨hprop, hemp⟩ := steinerForest_isProper sfWitnessInst
  have hspec := spiderCoveringAlg_approx (c := fun _ => (1 : ℝ)) (fun _ => by norm_num)
    hprop.isDisjointnessCompliable hemp le_rfl
    (exactHaloAlg sfWitnessInst.graph (fun _ => 1) sfWitnessInst.family)
    (exactHaloAlg_spec sfWitnessInst.graph (fun _ => 1) sfWitnessInst.family)
    ⟨path4TwoEdges, sfWitness_feasible⟩
  exact ⟨_, hspec.1, hspec.2 path4TwoEdges sfWitness_feasible⟩

/-- **Joint non-vacuity witness for `exists_degreeBounded_proper_cover`**:
instantiates the `(2, +2)` degree-bounded proper cover theorem on `sfWitnessInst` (`Fin 4`,
`s = 0`, `d_s = 1`, unit edge costs). -/
theorem witness_degreeBounded_proper_cover :
    ∃ J' : Finset (Sym2 (Fin 4)),
      IsFeasibleCover sfWitnessInst.graph sfWitnessInst.family J' ∧
      edgeDeg J' 0 ≤ 3 ∧
      edgeSetCost (fun _ => (1 : ℝ)) J' ≤ 2 * edgeSetCost (fun _ => (1 : ℝ)) path4TwoEdges := by
  have ⟨hprop, hemp⟩ := steinerForest_isProper sfWitnessInst
  have hdeg : edgeDeg path4TwoEdges 0 ≤ 1 := by
    rw [edgeDeg_eq_card]
    have hcard : (path4TwoEdges.filter (fun e => (0 : Fin 4) ∈ e)).card = 1 := by decide
    omega
  obtain ⟨J', hJ'cov, hJ'deg, hJ'cost⟩ := exists_degreeBounded_proper_cover
    (c := fun _ => (1 : ℝ)) (fun _ => by norm_num) hprop hemp (0 : Fin 4) 1
    ⟨path4TwoEdges, sfWitness_feasible, hdeg⟩
  exact ⟨J', hJ'cov, hJ'deg, hJ'cost path4TwoEdges sfWitness_feasible hdeg⟩

/-- **Joint non-vacuity witness for Theorem `t:P2P` (`theorem_P2P_approx`)**:
instantiates both parts of `theorem_P2P_approx` on `path3` (`Fin 3`, charges `(-1, 0, 2)`,
`b(V) = 1 > 0`, unit edge costs, feasible cover `path3Edges`). -/
theorem witness_theorem_P2P :
    let I : GP2PInstance (Fin 3) :=
      { graph := path3, cost := fun _ => 1,
        charge := fun v => if v = 0 then -1 else if v = 2 then 2 else 0 }
    0 < I.totalCharge ∧
    (∃ J₁, I.IsFeasible J₁ ∧
      edgeSetCost I.cost J₁ ≤ 3 * (Real.log 1 + 1) * edgeSetCost I.cost path3Edges) ∧
    (∃ J₂, I.IsFeasible J₂ ∧
      edgeSetCost I.cost J₂ ≤ (2 + 3 * (Real.log 3 + 1)) * edgeSetCost I.cost path3Edges) := by
  dsimp only
  let I : GP2PInstance (Fin 3) :=
    { graph := path3, cost := fun _ => 1,
      charge := fun v => if v = 0 then -1 else if v = 2 then 2 else 0 }
  change 0 < I.totalCharge ∧
    (∃ J₁, I.IsFeasible J₁ ∧
      edgeSetCost I.cost J₁ ≤ 3 * (Real.log 1 + 1) * edgeSetCost I.cost path3Edges) ∧
    (∃ J₂, I.IsFeasible J₂ ∧
      edgeSetCost I.cost J₂ ≤ (2 + 3 * (Real.log 3 + 1)) * edgeSetCost I.cost path3Edges)
  have htot : I.totalCharge = 1 := by
    rw [GP2PInstance.totalCharge_eq, Fin.sum_univ_three]
    simp [I]
  have hfeas : I.IsFeasible path3Edges := by
    rw [GP2PInstance.isFeasible_iff]
    refine ⟨path3Edges_sub, fun c => ?_⟩
    have h01 : (edgeGraph path3Edges).Reachable (0 : Fin 3) 1 :=
      (edgeGraph_adj_iff.mpr ⟨by simp [path3Edges], by decide⟩).reachable
    have h02 := path3_reach_0_2
    have hcomp_eq : compVerts path3Edges c = Finset.univ := by
      obtain ⟨v, hv⟩ := c.exists_rep
      have hv' : (edgeGraph path3Edges).connectedComponentMk v = c := hv
      ext x
      rw [mem_compVerts_iff, ← hv']
      simp only [Finset.mem_univ, iff_true]
      apply SimpleGraph.ConnectedComponent.eq.mpr
      have hv0 : (edgeGraph path3Edges).Reachable 0 v := by
        fin_cases v
        · exact .refl _
        · exact h01
        · exact h02
      have hx0 : (edgeGraph path3Edges).Reachable 0 x := by
        fin_cases x
        · exact .refl _
        · exact h01
        · exact h02
      exact hx0.symm.trans hv0
    rw [hcomp_eq, ← GP2PInstance.totalCharge_eq, htot]
    omega
  have ⟨h1, h2⟩ := theorem_P2P_approx (fun Q => exactQuotaTreeAlg Q)
    (fun Q hc hf => exactQuotaTreeAlg_spec Q hc hf) I (fun _ => by norm_num) ⟨path3Edges, hfeas⟩
  obtain ⟨J₁, hJ₁f, hJ₁c⟩ := h1
  obtain ⟨J₂, hJ₂f, hJ₂c⟩ := h2 (by omega) path3Edges hfeas
  have hneg1 : (Finset.univ.filter (fun v : Fin 3 => I.charge v < 0)).card = 1 := by decide
  have hle1 := hJ₁c path3Edges hfeas
  rw [hneg1, Nat.cast_one] at hle1
  have hle2 := hJ₂c
  rw [htot] at hle2
  refine ⟨by omega, ⟨J₁, hJ₁f, hle1⟩, ⟨J₂, hJ₂f, ?_⟩⟩
  simpa using hle2

/-- **Joint non-vacuity witness for Lemma `l:MQT` and Corollary 1 (`lemma_MQT_approx` and
`corollary_mqt_fpt_four`)**: instantiates both on `path4` (`Fin 4`, two roots `{0, 3}`, charges
`1`, demands `2`, unit edge costs, feasible cover `path4TwoEdges`). -/
theorem witness_mqt_approx_and_fpt :
    let I : MultirootQuotaTreeInstance (Fin 4) :=
      { graph := path4, cost := fun _ => 1, charge := fun _ => 1,
        roots := {0, 3}, demand := fun _ => 2 }
    (∃ J₁, IsFeasibleCover I.graph I.family J₁ ∧
      edgeSetCost I.cost J₁ ≤ (3 + 3 * Real.log 2) * edgeSetCost I.cost path4TwoEdges) ∧
    (∃ J₂, IsFeasibleCover I.graph I.family J₂ ∧
      edgeSetCost I.cost J₂ ≤ 4 * edgeSetCost I.cost path4TwoEdges) := by
  let I : MultirootQuotaTreeInstance (Fin 4) :=
    { graph := path4, cost := fun _ => 1, charge := fun _ => 1,
      roots := {0, 3}, demand := fun _ => 2 }
  have hfeas : IsFeasibleCover I.graph I.family path4TwoEdges := by
    rw [isFeasibleCover_iff, coversFamily_iff]
    refine ⟨path4TwoEdges_sub, fun A hA => ?_⟩
    obtain ⟨r, hrR, hrA, hsum⟩ := (MultirootQuotaTreeInstance.mem_family_iff I).mp hA
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hrR hsum
    have hcard1 : A.card < 2 := by simpa [Finset.sum_const] using hsum
    have hA_eq : A = {r} := by
      have hsub : {r} ⊆ A := Finset.singleton_subset_iff.mpr hrA
      exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
    subst hA_eq
    rcases hrR with rfl | rfl
    · exact edgeSetCoversSet_iff.mpr ⟨s(0, 1), by simp [path4TwoEdges],
        edgeCoversSet_mk_iff.mpr (Or.inl ⟨by simp, by decide⟩)⟩
    · exact edgeSetCoversSet_iff.mpr ⟨s(2, 3), by simp [path4TwoEdges],
        edgeCoversSet_mk_iff.mpr (Or.inr ⟨by simp, by decide⟩)⟩
  have hR2 : I.roots.card = 2 := by decide
  obtain ⟨J₁, hJ₁f, hJ₁c⟩ := lemma_MQT_approx (by norm_num : (1 : ℝ) ≤ 3)
    (fun Q => exactQuotaTreeAlg Q) (fun Q hc hf => exactQuotaTreeAlg_spec Q hc hf)
    I (fun _ => by norm_num) (by omega) ⟨path4TwoEdges, hfeas⟩
  obtain ⟨⟨J₂, hJ₂f, hJ₂c⟩, _, _⟩ := corollary_mqt_fpt_four
    (fun Q => exactQuotaTreeAlg Q) (fun Q hc hf => exactQuotaTreeAlg_spec Q hc hf)
    I (fun _ => by norm_num) ⟨path4TwoEdges, hfeas⟩
  have hle1 := hJ₁c path4TwoEdges hfeas
  rw [hR2, show max (3 : ℝ) 2 = 3 by norm_num, Nat.cast_ofNat] at hle1
  exact ⟨⟨J₁, hJ₁f, hle1⟩, ⟨J₂, hJ₂f, hJ₂c path4TwoEdges hfeas⟩⟩

/-- **Joint non-vacuity witness for Theorem `t:MGS` and Corollary 2 (`theorem_MGS_approx` and
`corollary_mcs_fpt`)**: instantiates both on `path4` (`Fin 4`, two roots `{0, 3}`, groups
`𝒳^0 = {{1}}` and `𝒳^3 = {{2}}`, demands `1`, unit edge costs). -/
theorem witness_mcs_approx_and_fpt :
    let I : MultirootCoveringSteinerInstance (Fin 4) :=
      { graph := path4, cost := fun _ => 1, roots := {0, 3},
        groups := fun r => if r = 0 then {{1}} else {{2}}, demand := fun _ _ => 1 }
    (∃ J₁, IsFeasibleCover I.graph I.family J₁ ∧
      edgeSetCost I.cost J₁ ≤ (1 + 2 * Real.log 2) * edgeSetCost I.cost path4TwoEdges) ∧
    (∃ J₂, IsFeasibleCover I.graph I.family J₂ ∧
      edgeSetCost I.cost J₂ ≤ 2 * edgeSetCost I.cost path4TwoEdges) := by
  let I : MultirootCoveringSteinerInstance (Fin 4) :=
    { graph := path4, cost := fun _ => 1, roots := {0, 3},
      groups := fun r => if r = 0 then {{1}} else {{2}}, demand := fun _ _ => 1 }
  have hfeas : IsFeasibleCover I.graph I.family path4TwoEdges := by
    rw [isFeasibleCover_iff, coversFamily_iff]
    refine ⟨path4TwoEdges_sub, fun A hA => ?_⟩
    obtain ⟨r, hrR, hrA, X, hXg, hlt⟩ := (MultirootCoveringSteinerInstance.mem_family_iff I).mp hA
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hrR hXg hlt
    rcases hrR with rfl | rfl
    · simp only [↓reduceIte, Finset.mem_singleton] at hXg
      subst hXg
      have h1 : (1 : Fin 4) ∉ A := by
        intro h1A
        have hpos : 0 < (A ∩ {1}).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨h1A, Finset.mem_singleton_self 1⟩⟩
        omega
      exact edgeSetCoversSet_iff.mpr ⟨s(0, 1), by simp [path4TwoEdges],
        edgeCoversSet_mk_iff.mpr (Or.inl ⟨hrA, h1⟩)⟩
    · simp only [Fin.isValue, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, Finset.mem_singleton]
        at hXg
      subst hXg
      have h2 : (2 : Fin 4) ∉ A := by
        intro h2A
        have hpos : 0 < (A ∩ {2}).card :=
          Finset.card_pos.mpr ⟨2, Finset.mem_inter.mpr ⟨h2A, Finset.mem_singleton_self 2⟩⟩
        omega
      exact edgeSetCoversSet_iff.mpr ⟨s(2, 3), by simp [path4TwoEdges],
        edgeCoversSet_mk_iff.mpr (Or.inr ⟨hrA, h2⟩)⟩
  have hR2 : I.roots.card = 2 := by decide
  obtain ⟨J₁, hJ₁f, hJ₁c⟩ := theorem_MGS_approx (α := 1) le_rfl I (fun _ => by norm_num)
    (by omega) exactCoveringSteinerAlg (fun Q _ _ _ _ hf => exactCoveringSteinerAlg_spec Q hf)
    ⟨path4TwoEdges, hfeas⟩
  obtain ⟨⟨J₂, hJ₂f, hJ₂c⟩, _, _⟩ := corollary_mcs_fpt (α := 1) le_rfl I (fun _ => by norm_num)
    exactCoveringSteinerAlg (fun Q _ _ _ _ hf => exactCoveringSteinerAlg_spec Q hf)
    ⟨path4TwoEdges, hfeas⟩
  have hle1 := hJ₁c path4TwoEdges hfeas
  rw [hR2, show max (1 : ℝ) 2 = 2 by norm_num, Nat.cast_ofNat] at hle1
  have hle2 := hJ₂c path4TwoEdges hfeas
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hle2
  exact ⟨⟨J₁, hJ₁f, hle1⟩, ⟨J₂, hJ₂f, hle2⟩⟩

/-- **Joint non-vacuity witness for Theorem `t:fpt` Part 1 (`theorem_fpt_proper`) and Corollary 3
(`corollary_steinerForest_fpt`)**: instantiates both on `sfWitnessInst` (`Fin 4`, 2 disjoint
terminal groups, unit weights, budget `W = 3`). -/
theorem witness_steinerForest_proper_and_fpt :
    (∃ d : ℝ, properDP sfWitnessInst.graph (fun _ => 1) sfWitnessInst.family
        (terminals sfWitnessInst.family) = some d ∧
      ∃ J₁, IsOptimalCover sfWitnessInst.graph (fun _ => 1) sfWitnessInst.family J₁ ∧
        edgeSetCost (fun _ => (1 : ℝ)) J₁ = d) ∧
    (∃ d : ℝ, sfDP sfWitnessInst (fun _ => 1) 3 Finset.univ = some d ∧
      ∃ J₂, IsFeasibleCover sfWitnessInst.graph sfWitnessInst.family J₂ ∧
        ((∑ _e ∈ J₂, (1 : ℕ) : ℕ) : ℝ) = d ∧
        ∑ _e ∈ J₂, (1 : ℕ) ≤ 2) := by
  have ⟨hprop, hemp⟩ := steinerForest_isProper sfWitnessInst
  have h1 := theorem_fpt_proper (c := fun _ => (1 : ℝ)) (fun _ => by norm_num) hprop hemp
    ⟨path4TwoEdges, sfWitness_feasible⟩
  have hW : ∑ _e ∈ path4TwoEdges, (1 : ℕ) ≤ 3 := by decide
  obtain ⟨d, hd, J₂, hJ₂f, hJ₂d, hJ₂min⟩ := corollary_steinerForest_fpt sfWitnessInst (fun _ => 1) 3
    ⟨path4TwoEdges, sfWitness_feasible, hW⟩
  have h2card : ∑ _e ∈ path4TwoEdges, (1 : ℕ) = 2 := by decide
  exact ⟨h1, d, hd, J₂, hJ₂f, hJ₂d, (hJ₂min path4TwoEdges sfWitness_feasible).trans_eq h2card⟩

/-- **Joint non-vacuity witness for Theorem `t:fpt-ptp` Parts (ii)–(iii) (`theorem_fpt_gp2p_zero`
and `theorem_fpt_gp2p_red_blue`)**: instantiates both on `path3` (`Fin 3`, unit edge costs),
using charges `(-1, 0, 1)` for Part (ii) and `(-1, 0, 3)` for Part (iii). -/
theorem witness_gp2p_zero_and_red_blue :
    let I0 : GP2PInstance (Fin 3) :=
      { graph := path3, cost := fun _ => 1,
        charge := fun v => if v = 0 then -1 else if v = 2 then 1 else 0 }
    let Irb : GP2PInstance (Fin 3) :=
      { graph := path3, cost := fun _ => 1,
        charge := fun v => if v = 0 then -1 else if v = 2 then 3 else 0 }
    (∃ d : ℝ, properDP I0.graph I0.cost I0.zeroFamily (terminals I0.zeroFamily) = some d ∧
      ∃ J₀, I0.IsFeasible J₀ ∧ edgeSetCost I0.cost J₀ = d) ∧
    (∃ d : ℝ,
      let Red := Finset.univ.filter (fun v : Fin 3 => Irb.charge v = -1)
      let Blue := Finset.univ.filter (fun v : Fin 3 => Irb.charge v = (Fintype.card (Fin 3) : ℤ))
      rbDP Irb.graph Irb.cost Red Blue Red = some d ∧
      ∃ J₁, Irb.IsFeasible J₁ ∧ edgeSetCost Irb.cost J₁ = d) := by
  let I0 : GP2PInstance (Fin 3) :=
    { graph := path3, cost := fun _ => 1,
      charge := fun v => if v = 0 then -1 else if v = 2 then 1 else 0 }
  let Irb : GP2PInstance (Fin 3) :=
    { graph := path3, cost := fun _ => 1,
      charge := fun v => if v = 0 then -1 else if v = 2 then 3 else 0 }
  have htot0 : I0.totalCharge = 0 := by
    rw [GP2PInstance.totalCharge_eq, Fin.sum_univ_three]; simp [I0]
  have hcomp_all : ∀ c : (edgeGraph path3Edges).ConnectedComponent,
      compVerts path3Edges c = Finset.univ := by
    intro c
    obtain ⟨v, hv⟩ := c.exists_rep
    have hv' : (edgeGraph path3Edges).connectedComponentMk v = c := hv
    have h01 : (edgeGraph path3Edges).Reachable (0 : Fin 3) 1 :=
      (edgeGraph_adj_iff.mpr ⟨by simp [path3Edges], by decide⟩).reachable
    ext x
    rw [mem_compVerts_iff, ← hv']
    simp only [Finset.mem_univ, iff_true]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    have hv0 : (edgeGraph path3Edges).Reachable 0 v := by
      fin_cases v
      · exact .refl _
      · exact h01
      · exact path3_reach_0_2
    have hx0 : (edgeGraph path3Edges).Reachable 0 x := by
      fin_cases x
      · exact .refl _
      · exact h01
      · exact path3_reach_0_2
    exact hx0.symm.trans hv0
  have hfeas0 : I0.IsFeasible path3Edges := by
    rw [GP2PInstance.isFeasible_iff]
    refine ⟨path3Edges_sub, fun c => ?_⟩
    rw [hcomp_all c, ← GP2PInstance.totalCharge_eq, htot0]
  have hch_rb : ∀ v : Fin 3, Irb.charge v = -1 ∨ Irb.charge v = 0 ∨
      Irb.charge v = (Fintype.card (Fin 3) : ℤ) := by
    intro v; fin_cases v <;> simp [Irb]
  have hfeas_rb : Irb.IsFeasible path3Edges := by
    rw [gp2p_red_blue_feasible_iff Irb hch_rb]
    refine ⟨path3Edges_sub, fun r hr => ?_⟩
    have hr0 : r = 0 := by
      have h := (Finset.mem_filter.mp hr).2
      fin_cases r <;> simp [Irb] at h ⊢
    subst hr0
    exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by simp [Irb]⟩, path3_reach_0_2⟩
  obtain ⟨⟨d₀, hd₀, J₀, hJ₀f, hJ₀c, _⟩, _⟩ :=
    theorem_fpt_gp2p_zero I0 (fun _ => by norm_num) htot0 ⟨path3Edges, hfeas0⟩
  obtain ⟨_, ⟨d₁, hd₁, J₁, hJ₁f, hJ₁c, _⟩, _⟩ :=
    theorem_fpt_gp2p_red_blue Irb (fun _ => by norm_num) hch_rb ⟨path3Edges, hfeas_rb⟩
  exact ⟨⟨d₀, hd₀, J₀, hJ₀f, hJ₀c⟩, ⟨d₁, hd₁, J₁, hJ₁f, hJ₁c⟩⟩

end HeadlineWitnesses

end

end Papers.arxiv_2512_20180
