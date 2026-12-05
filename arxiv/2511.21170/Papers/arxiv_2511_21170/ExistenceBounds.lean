module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "Secure coalitions in graphs", arXiv:2511.21170, https://arxiv.org/abs/2511.21170.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2511_21170.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Existence and General Bounds for Secure Coalition Partitions

Existence of secure coalition partitions (`sec`-partitions) for every finite simple graph and
sharp lower and upper bounds on the secure coalition number $\mathrm{SEC}(G)$ in Lean with
standard axioms.

We formalize the comparison between ordinary coalition partitions and `sec`-partitions (including
explicit separating partitions on $P_6$, a connected six-vertex counterexample to the unrestricted
inequality $\mathrm{SEC}(G) \le C(G)$, and the sharp repaired comparison under non-dominating
parts), the minimum-degree neighborhood partition construction establishing existence of
`sec`-partitions and the lower bounds $\mathrm{SEC}(G) \ge \delta(G) + 2$ (without isolated
vertices) and $\mathrm{SEC}(G) \ge \delta(G[V \setminus I]) + 2$ (with isolated vertices), the
consequent bound $\mathrm{SEC}(G) \ge 3$ for $G \notin \{K_n, \overline{K_n}\}$, the exact
characterizations of $\mathrm{SEC}(G) = 1$ and $\mathrm{SEC}(G) = 2$, the upper bound
$\max\{\Delta(G) + 1, n - \gamma(G)\}$ on the number of secure coalition partners of a part in a
`sec`-partition, and the sharp Nordhaus–Gaddum-type bound $\mathrm{SEC}(G) \le n - \gamma_s(G) + 2$
attained by $P_3$.

## Main declarations

- **Comparison with ordinary coalition partitions**:
  `Papers.arxiv_2511_21170.isCoalitionPartition_of_isSecPartition`,
  `Papers.arxiv_2511_21170.card_parts_le_coalitionNumber_of_isSecPartition`,
  `Papers.arxiv_2511_21170.p6Pi1`,
  `Papers.arxiv_2511_21170.isCoalitionPartition_p6Pi1_and_not_isSecPartition`,
  `Papers.arxiv_2511_21170.isDominatingSet_p6_one_four_and_not_secure`,
  `Papers.arxiv_2511_21170.p6Pi2`,
  `Papers.arxiv_2511_21170.isSecPartition_p6Pi2_and_not_isCoalitionPartition`,
  `Papers.arxiv_2511_21170.remark21Counterexample`,
  `Papers.arxiv_2511_21170.decidableRelRemark21CounterexampleAdj`,
  `Papers.arxiv_2511_21170.remark21Counterexample_connected`,
  `Papers.arxiv_2511_21170.coalitionNumber_remark21Counterexample`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_remark21Counterexample`,
  `Papers.arxiv_2511_21170.not_forall_secCoalitionNumber_le_coalitionNumber`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_le_coalitionNumber_of_exists_max_nonDominating`.
- **Existence and minimum-degree lower bounds**:
  `Papers.arxiv_2511_21170.minDegree_add_two_le_secCoalitionNumber`,
  `Papers.arxiv_2511_21170.induce_nonIsolated_minDegree_add_two_le_secCoalitionNumber`,
  `Papers.arxiv_2511_21170.exists_isSecPartition`,
  `Papers.arxiv_2511_21170.exists_isSecPartition_card_eq_secCoalitionNumber`,
  `Papers.arxiv_2511_21170.one_le_secCoalitionNumber`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_bounds`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_fin_one_top`.
- **Characterization of small values $\mathrm{SEC}(G) \in \{1, 2\}$**:
  `Papers.arxiv_2511_21170.three_le_secCoalitionNumber`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_one_iff_card_eq_one`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_one_iff`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_two_iff`.
- **Partner-multiplicity and $\gamma_s(G)$ upper bounds**:
  `Papers.arxiv_2511_21170.card_secCoalitionPartners_le_max`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_le_card_sub_secureDominationNumber_add_two`,
  `Papers.arxiv_2511_21170.secureDominationNumber_pathGraph_three`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_three`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_three_sharp`.

## Source correspondence

Corresponds to Section 2 of `securecoalitioningraphsupdated.tex`
(`arXiv:2511.21170`, lines 147–264):
- Remark 2.1 (lines 147–152): `isCoalitionPartition_of_isSecPartition`,
  `card_parts_le_coalitionNumber_of_isSecPartition`, `p6Pi1`,
  `isCoalitionPartition_p6Pi1_and_not_isSecPartition`, `p6Pi2`,
  `isSecPartition_p6Pi2_and_not_isCoalitionPartition`, `remark21Counterexample`,
  `not_forall_secCoalitionNumber_le_coalitionNumber`,
  `secCoalitionNumber_le_coalitionNumber_of_exists_max_nonDominating`.
- Theorem 2.2 (`\label{mindelta2}`, lines 154–192): `exists_isSecPartition`,
  `exists_isSecPartition_card_eq_secCoalitionNumber`.
- Corollary 2.3 (lines 194–198): `one_le_secCoalitionNumber`, `secCoalitionNumber_bounds`,
  `secCoalitionNumber_fin_one_top`, `secCoalitionNumber_top`.
- Theorem 2.4 (`\label{theodelta}`, lines 199–214): `minDegree_add_two_le_secCoalitionNumber`,
  `induce_nonIsolated_minDegree_add_two_le_secCoalitionNumber`.
- Proposition 2.5 (`\label{knoverline}`, lines 215–225): `three_le_secCoalitionNumber`.
- Theorem 2.6 (`\label{12cor}`, lines 226–240): `secCoalitionNumber_eq_one_iff`,
  `secCoalitionNumber_eq_one_iff_card_eq_one`, `secCoalitionNumber_eq_two_iff`.
- Theorem 2.7 (lines 241–250): `card_secCoalitionPartners_le_max`.
- Theorem 2.8 and sharpness on $P_3$ (lines 251–264):
  `secCoalitionNumber_le_card_sub_secureDominationNumber_add_two`,
  `secureDominationNumber_pathGraph_three`, `secCoalitionNumber_pathGraph_three`,
  `secCoalitionNumber_pathGraph_three_sharp`.

## Formalization Notes

- Section 2, Remark 2.1 (line 150, `arXiv:2511.21170`): After noting correctly that a
  `sec`-partition is a coalition partition whenever no part in the partition is a dominating set,
  the concluding sentence states that $\mathrm{SEC}(G) \le C(G)$ holds for every graph $G$.
  Because a maximum `sec`-partition can include a multi-vertex dominating set that is not a secure
  dominating set, $\mathrm{SEC}(G)$ can exceed $C(G)$ on connected graphs: on the six-vertex
  connected graph `remark21Counterexample` (universal vertex `0`, independent edges `{1, 4}` and
  `{2, 3}`, and pendant vertex `5`), $C(G) = 4$ (`coalitionNumber_remark21Counterexample`) while
  $\mathrm{SEC}(G) = 5$ via `{{0, 5}, {1}, {2}, {3}, {4}}`
  (`secCoalitionNumber_remark21Counterexample`), giving
  `not_forall_secCoalitionNumber_le_coalitionNumber`. The sharp hypothesis-explicit inequality is
  proved in `secCoalitionNumber_le_coalitionNumber_of_exists_max_nonDominating`.
-/

@[expose] public section

namespace Papers.arxiv_2511_21170

/-! ### 1. Partition Sum Helpers -/

section PartitionHelpers

variable {V : Type*}

private lemma sum_card_parts_eq_card [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) :
    ∑ A ∈ π.parts, A.card = Fintype.card V := by
  have hbi : π.parts.biUnion id = Finset.univ := by
    rw [← Finset.sup_eq_biUnion]
    exact π.sup_parts
  have hdisj : (π.parts : Set (Finset V)).PairwiseDisjoint id :=
    Finset.supIndep_iff_pairwiseDisjoint.mp π.supIndep
  have hcard_bi : (π.parts.biUnion id).card = ∑ A ∈ π.parts, A.card :=
    Finset.card_biUnion hdisj
  rw [← hcard_bi, hbi, Finset.card_univ]

private lemma card_le_sum_card_of_subset_parts [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} {S : Finset (Finset V)} (hS : S ⊆ π.parts) :
    S.card ≤ ∑ A ∈ S, A.card := by
  calc S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ A ∈ S, A.card :=
      Finset.sum_le_sum fun A hA ↦ Finset.one_le_card.mpr (π.nonempty_of_mem_parts (hS hA))

private lemma supIndep_of_forall_disjoint [DecidableEq V] {s : Finset (Finset V)}
    (h : ∀ X ∈ s, ∀ Y ∈ s, X ≠ Y → Disjoint X Y) : s.SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]
  intro X hX Y hY hXY
  exact h X (Finset.mem_coe.mp hX) Y (Finset.mem_coe.mp hY) hXY

private instance decidableIsCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    Decidable (G.IsCoalitionPartition π) :=
  decidable_of_iff'
    ((∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V) →
        ∃ B ∈ π.parts, G.IsCoalition (A : Set V) (B : Set V)) ∧
      (∀ A ∈ π.parts, G.IsDominatingSet (A : Set V) → A.card = 1))
    (G.isCoalitionPartition_iff π)

end PartitionHelpers

/-! ### 2. Comparison with Ordinary Coalition Partitions and Separating Examples -/

section CoalitionComparison

variable {V : Type*}

/-- Every `sec`-partition `π` of `G` in which no part is a dominating set of `G` is also an
ordinary coalition partition of `G`. -/
theorem isCoalitionPartition_of_isSecPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : IsSecPartition G π) (hndom : ∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V)) :
    G.IsCoalitionPartition π := by
  rw [SimpleGraph.isCoalitionPartition_iff]
  refine ⟨fun A hA _ ↦ ?_, fun A hA hdomA ↦ absurd hdomA (hndom A hA)⟩
  rcases (isSecPartition_iff G π).mp hπ A hA with ⟨v, rfl, hsv, _⟩ | ⟨_, B, hB, hcoal⟩
  · exact absurd (by simpa using hsv.isDominatingSet) (hndom {v} hA)
  · exact ⟨B, hB, hcoal.isCoalition_of_not_isDominatingSet (hndom A hA) (hndom B hB)⟩

/-- If `π` is a `sec`-partition of `G` whose parts are all non-dominating, then
`π.parts.card ≤ G.coalitionNumber`. -/
theorem card_parts_le_coalitionNumber_of_isSecPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : IsSecPartition G π) (hndom : ∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V)) :
    π.parts.card ≤ G.coalitionNumber :=
  SimpleGraph.card_le_coalitionNumber_of_isCoalitionPartition
    (isCoalitionPartition_of_isSecPartition hπ hndom)

/-- The five-part vertex partition `{{0, 5}, {1}, {2}, {3}, {4}}` of `Fin 6` on the path $P_6$. -/
def p6Pi1 : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0, 5}, {1}, {2}, {3}, {4}}
  supIndep := by exact supIndep_of_forall_disjoint (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- On the six-vertex path $P_6$, `p6Pi1 = {{0, 5}, {1}, {2}, {3}, {4}}` is a coalition partition
but not a `sec`-partition. -/
theorem isCoalitionPartition_p6Pi1_and_not_isSecPartition :
    (SimpleGraph.pathGraph 6).IsCoalitionPartition p6Pi1 ∧
      ¬ IsSecPartition (SimpleGraph.pathGraph 6) p6Pi1 := by
  decide

/-- On $P_6$, the union `{1} ∪ {4}` dominates $P_6$ without securely dominating $P_6$. -/
theorem isDominatingSet_p6_one_four_and_not_secure :
    (SimpleGraph.pathGraph 6).IsDominatingSet (({1, 4} : Finset (Fin 6)) : Set (Fin 6)) ∧
      ¬ IsSecureDominatingSet (SimpleGraph.pathGraph 6)
          (({1, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
  decide

/-- The four-part vertex partition `{{1, 4}, {0, 5}, {3}, {2}}` of `Fin 6` on the path $P_6$. -/
def p6Pi2 : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{1, 4}, {0, 5}, {3}, {2}}
  supIndep := by exact supIndep_of_forall_disjoint (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- On the six-vertex path $P_6$, `p6Pi2 = {{1, 4}, {0, 5}, {3}, {2}}` is a `sec`-partition but
not an ordinary coalition partition (since `{1, 4}` dominates $P_6$). -/
theorem isSecPartition_p6Pi2_and_not_isCoalitionPartition :
    IsSecPartition (SimpleGraph.pathGraph 6) p6Pi2 ∧
      ¬ (SimpleGraph.pathGraph 6).IsCoalitionPartition p6Pi2 := by
  decide

/-- Connected six-vertex simple graph with universal vertex `0`, edges `{1, 4}` and `{2, 3}`, and
pendant vertex `5`, satisfying $C(G) = 4 < 5 = \mathrm{SEC}(G)$. -/
def remark21Counterexample : SimpleGraph (Fin 6) where
  Adj u v :=
    u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `remark21Counterexample`. -/
instance decidableRelRemark21CounterexampleAdj : DecidableRel remark21Counterexample.Adj :=
  fun u v ↦
    inferInstanceAs <| Decidable
      (u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- The graph `remark21Counterexample` is connected. -/
theorem remark21Counterexample_connected : remark21Counterexample.Connected := by
  have h0 : ∀ v : Fin 6, remark21Counterexample.Reachable 0 v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv
      exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private def remark21CoalitionWitness : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0}, {5}, {1, 2}, {3, 4}}
  supIndep := supIndep_of_forall_disjoint (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private lemma three_le_card_of_dominating_remark21 {S : Finset (Fin 6)} (h0 : (0 : Fin 6) ∉ S)
    (hdom : remark21Counterexample.IsDominatingSet (S : Set (Fin 6))) :
    3 ≤ S.card := by
  revert S
  decide

private lemma not_exists_hub_remark21 :
    ¬ ∃ B : Finset (Fin 6), B.card = 2 ∧ (0 : Fin 6) ∉ B ∧
      ∀ z : Fin 6, z ≠ 0 → z ∉ B →
        remark21Counterexample.IsDominatingSet (({z} ∪ B : Finset (Fin 6)) : Set (Fin 6)) := by
  decide

private lemma card_parts_le_four_of_isCoalitionPartition_remark21
    {π : Finpartition (Finset.univ : Finset (Fin 6))}
    (hπ : remark21Counterexample.IsCoalitionPartition π) :
    π.parts.card ≤ 4 := by
  by_contra hlt
  have hge5 : 5 ≤ π.parts.card := by omega
  have hdom0 : remark21Counterexample.IsDominatingSet (({0} : Finset (Fin 6)) : Set (Fin 6)) := by
    decide
  let A₀ : Finset (Fin 6) := π.part 0
  have hA₀_mem : A₀ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ 0)
  have h0_mem : (0 : Fin 6) ∈ A₀ := π.mem_part (Finset.mem_univ 0)
  have hA₀_dom : remark21Counterexample.IsDominatingSet (A₀ : Set (Fin 6)) :=
    hdom0.mono (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr h0_mem))
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp
    (((SimpleGraph.isCoalitionPartition_iff _ _).mp hπ).2 A₀ hA₀_mem hA₀_dom)
  have hsing0_mem : ({0} : Finset (Fin 6)) ∈ π.parts := by
    have : (0 : Fin 6) = u₀ := Finset.mem_singleton.mp (hu₀ ▸ h0_mem)
    exact (this ▸ hu₀) ▸ hA₀_mem
  let R : Finset (Finset (Fin 6)) := π.parts.erase {0}
  have hR_sub : R ⊆ π.parts := Finset.erase_subset _ _
  have hR_card_add : R.card + 1 = π.parts.card := Finset.card_erase_add_one hsing0_mem
  have hR_ge4 : 4 ≤ R.card := by omega
  have hR_zero_notMem : ∀ X ∈ R, (0 : Fin 6) ∉ X := fun X hX h0X ↦
    Finset.disjoint_left.mp (π.disjoint (hR_sub hX) hsing0_mem (Finset.mem_erase.mp hX).1) h0X
      (Finset.mem_singleton_self 0)
  have hR_sum : ∑ X ∈ R, X.card = 5 := by
    have htot := sum_card_parts_eq_card π
    rw [Fintype.card_fin, ← Finset.add_sum_erase _ _ hsing0_mem, Finset.card_singleton] at htot
    change 1 + ∑ X ∈ R, X.card = 6 at htot
    omega
  have hR_card_le2 : ∀ X ∈ R, X.card ≤ 2 := fun X hX ↦ by
    have hsplit := Finset.add_sum_erase R Finset.card hX
    have herase_ge := card_le_sum_card_of_subset_parts ((Finset.erase_subset X R).trans hR_sub)
    have herase_card := Finset.card_erase_add_one hX
    omega
  have hR_nondom : ∀ X ∈ R, ¬ remark21Counterexample.IsDominatingSet (X : Set (Fin 6)) :=
    fun X hX hdomX ↦ by
      have := three_le_card_of_dominating_remark21 (hR_zero_notMem X hX) hdomX
      have := hR_card_le2 X hX
      omega
  have hpartner_in_R : ∀ X ∈ R, X.card = 1 →
      ∃ B ∈ R, B.card = 2 ∧
        remark21Counterexample.IsDominatingSet ((X ∪ B : Finset (Fin 6)) : Set (Fin 6)) := by
    intro X hX hX1
    obtain ⟨B, hB, hcoal⟩ := ((SimpleGraph.isCoalitionPartition_iff _ _).mp hπ).1 X (hR_sub hX)
      (hR_nondom X hX)
    rw [SimpleGraph.isCoalition_iff] at hcoal
    have hBR : B ∈ R := Finset.mem_erase.mpr ⟨fun heq ↦ hcoal.2.2.1 (heq ▸ hdom0), hB⟩
    have hdomXB : remark21Counterexample.IsDominatingSet
        ((X ∪ B : Finset (Fin 6)) : Set (Fin 6)) := by
      simpa [Finset.coe_union] using hcoal.2.2.2
    have h0XB : (0 : Fin 6) ∉ X ∪ B := by simp [hR_zero_notMem X hX, hR_zero_notMem B hBR]
    have := three_le_card_of_dominating_remark21 h0XB hdomXB
    have := Finset.card_union_le X B
    have := hR_card_le2 B hBR
    exact ⟨B, hBR, by omega, hdomXB⟩
  have hex_sing : ∃ X ∈ R, X.card = 1 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ X ∈ R, 2 ≤ X.card := fun X hX ↦ by
      have := Finset.one_le_card.mpr (π.nonempty_of_mem_parts (hR_sub hX))
      have := hall X hX
      omega
    have hsum_ge : 2 * R.card ≤ ∑ X ∈ R, X.card := by
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hge2
    omega
  obtain ⟨X₀, hX₀R, hX₀1⟩ := hex_sing
  obtain ⟨B, hBR, hB2, _⟩ := hpartner_in_R X₀ hX₀R hX₀1
  have heraseB_sum : ∑ Y ∈ R.erase B, Y.card = 3 := by
    have := Finset.add_sum_erase R Finset.card hBR
    omega
  have heraseB_one : ∀ Y ∈ R.erase B, Y.card = 1 := fun Y hY ↦ by
    have hone : ∀ Z ∈ R.erase B, 1 ≤ Z.card := fun Z hZ ↦
      Finset.one_le_card.mpr (π.nonempty_of_mem_parts (hR_sub (Finset.erase_subset _ _ hZ)))
    have hle3 : (R.erase B).card ≤ 3 :=
      (card_le_sum_card_of_subset_parts ((Finset.erase_subset B R).trans hR_sub)).trans_eq
        heraseB_sum
    have hc := Finset.card_erase_add_one hBR
    have hsum_eq : ∑ Z ∈ R.erase B, 1 = ∑ Z ∈ R.erase B, Z.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, show (R.erase B).card = 3 by omega, heraseB_sum]
    exact ((Finset.sum_eq_sum_iff_of_le hone).mp hsum_eq Y hY).symm
  have h_part_singleton : ∀ z : Fin 6, z ≠ 0 → z ∉ B →
      remark21Counterexample.IsDominatingSet (({z} ∪ B : Finset (Fin 6)) : Set (Fin 6)) := by
    intro z hz0 hzB
    let Pz := π.part z
    have hPz_mem : Pz ∈ π.parts := π.part_mem.mpr (Finset.mem_univ z)
    have hz_in : z ∈ Pz := π.mem_part (Finset.mem_univ z)
    have hPz_erase : Pz ∈ R.erase B := Finset.mem_erase.mpr
      ⟨fun heq ↦ hzB (heq ▸ hz_in),
        Finset.mem_erase.mpr ⟨fun heq ↦ hz0 (Finset.mem_singleton.mp (heq ▸ hz_in)), hPz_mem⟩⟩
    have hPz1 : Pz.card = 1 := heraseB_one Pz hPz_erase
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hPz1
    have hPz_eq : Pz = {z} := (Finset.mem_singleton.mp (hw ▸ hz_in)) ▸ hw
    obtain ⟨B', hB'R, hB'2, hdom'⟩ := hpartner_in_R Pz (Finset.erase_subset _ _ hPz_erase) hPz1
    have hB'eq : B' = B := by
      by_contra hne
      have := heraseB_one B' (Finset.mem_erase.mpr ⟨hne, hB'R⟩)
      omega
    rwa [← hPz_eq, ← hB'eq]
  exact not_exists_hub_remark21 ⟨B, hB2, hR_zero_notMem B hBR, h_part_singleton⟩

/-- The coalition number of `remark21Counterexample` is `4`. -/
theorem coalitionNumber_remark21Counterexample :
    remark21Counterexample.coalitionNumber = 4 := by
  have hwit : remark21Counterexample.IsCoalitionPartition remark21CoalitionWitness := by decide
  have hge : 4 ≤ remark21Counterexample.coalitionNumber := by
    have hcard : remark21CoalitionWitness.parts.card = 4 := by decide
    exact hcard ▸ SimpleGraph.card_le_coalitionNumber_of_isCoalitionPartition hwit
  obtain ⟨π, hπ, hcard⟩ :=
    remark21Counterexample.exists_isCoalitionPartition_card_eq_coalitionNumber
  exact le_antisymm (hcard ▸ card_parts_le_four_of_isCoalitionPartition_remark21 hπ) hge

/-- The secure coalition number of `remark21Counterexample` is `5`. -/
theorem secCoalitionNumber_remark21Counterexample :
    secCoalitionNumber remark21Counterexample = 5 := by
  have hp6 : IsSecPartition remark21Counterexample p6Pi1 := by decide
  have hge : 5 ≤ secCoalitionNumber remark21Counterexample := by
    have hcard : p6Pi1.parts.card = 5 := by decide
    exact hcard ▸ card_le_secCoalitionNumber_of_isSecPartition hp6
  have hle6 : secCoalitionNumber remark21Counterexample ≤ 6 := by
    simpa using secCoalitionNumber_le_card remark21Counterexample
  have hnbot : ¬ IsSecPartition remark21Counterexample ⊥ := by decide
  have hne6 : secCoalitionNumber remark21Counterexample ≠ 6 := fun h6 ↦
    hnbot ((secCoalitionNumber_eq_card_iff_isSecPartition_bot remark21Counterexample).mp
      (by simpa using h6))
  omega

/-- Not every finite connected simple graph satisfies $\mathrm{SEC}(G) \le C(G)$. -/
theorem not_forall_secCoalitionNumber_le_coalitionNumber :
    ¬ ∀ G : SimpleGraph (Fin 6), G.Connected → secCoalitionNumber G ≤ G.coalitionNumber := by
  intro hall
  have hle := hall remark21Counterexample remark21Counterexample_connected
  rw [secCoalitionNumber_remark21Counterexample, coalitionNumber_remark21Counterexample] at hle
  omega

/-- Sharp comparison $\mathrm{SEC}(G) \le C(G)$ when either `G = ⊤` or `G` admits a maximum
`sec`-partition containing no dominating part. -/
theorem secCoalitionNumber_le_coalitionNumber_of_exists_max_nonDominating [Fintype V]
    [DecidableEq V] {G : SimpleGraph V}
    (h : G = ⊤ ∨ ∃ π : Finpartition (Finset.univ : Finset V),
      IsSecPartition G π ∧ π.parts.card = secCoalitionNumber G ∧
        ∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V)) :
    secCoalitionNumber G ≤ G.coalitionNumber := by
  rcases h with rfl | ⟨π, hπ, hcard, hndom⟩
  · rw [secCoalitionNumber_top, SimpleGraph.coalitionNumber_top]
  · exact hcard ▸ card_parts_le_coalitionNumber_of_isSecPartition hπ hndom

end CoalitionComparison

/-! ### 3. Minimum-Degree Partition Construction, Existence, and Bounds -/

section MinDegreeConstruction

variable {V : Type*}

private lemma isDominatingSet_singleton_union_compl_closedNeighbor [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ : V}
    (hdeg : ∀ z ∈ G.neighborFinset v₁, G.degree v₁ ≤ G.degree z)
    {u : V} (hu : u ∈ G.closedNeighborFinset v₁) :
    G.IsDominatingSet
      ((({u} ∪ (Finset.univ \ G.closedNeighborFinset v₁) : Finset V) : Set V)) := by
  let N₁ := G.closedNeighborFinset v₁
  let W := Finset.univ \ N₁
  rw [SimpleGraph.isDominatingSet_iff]
  intro z hz
  have hz_not : z ≠ u ∧ z ∉ W := by
    change z ∉ (({u} ∪ W : Finset V) : Set V) at hz
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton, not_or] at hz
    exact hz
  have hzN₁ : z ∈ N₁ := by
    by_contra hzN
    exact hz_not.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩)
  by_cases hzv₁ : z = v₁
  · subst hzv₁
    have huv₁ : u ≠ z := hz_not.1.symm
    have hadj : G.Adj z u := ((G.mem_closedNeighborFinset z u).mp hu).resolve_left huv₁
    exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_singleton_self u)), hadj⟩
  · by_cases huv₁ : u = v₁
    · subst huv₁
      have hadj : G.Adj u z := ((G.mem_closedNeighborFinset u z).mp hzN₁).resolve_left hzv₁
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_singleton_self u)),
        hadj.symm⟩
    · have hz_nb : z ∈ G.neighborFinset v₁ :=
        (G.mem_neighborFinset v₁ z).mpr (((G.mem_closedNeighborFinset v₁ z).mp hzN₁).resolve_left
          hzv₁)
      by_cases hexW : ∃ w ∈ W, G.Adj z w
      · obtain ⟨w, hwW, hadj⟩ := hexW
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ hwW), hadj⟩
      · push Not at hexW
        have hsub : G.neighborFinset z ⊆ N₁.erase z := fun y hy ↦ by
          have hadj : G.Adj z y := (G.mem_neighborFinset z y).mp hy
          refine Finset.mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
          by_contra hyN₁
          exact hexW y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyN₁⟩) hadj
        have hN₁_card : N₁.card = G.degree v₁ + 1 := by
          rw [show N₁ = insert v₁ (G.neighborFinset v₁) from G.closedNeighborFinset_def v₁,
            Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₁),
            G.card_neighborFinset_eq_degree]
        have herase_card : (N₁.erase z).card = G.degree v₁ := by
          have hc : (N₁.erase z).card + 1 = N₁.card := Finset.card_erase_add_one hzN₁
          omega
        have hle_card : (N₁.erase z).card ≤ (G.neighborFinset z).card := by
          rw [herase_card, G.card_neighborFinset_eq_degree]
          exact hdeg z hz_nb
        have heq_nb : G.neighborFinset z = N₁.erase z :=
          Finset.eq_of_subset_of_card_le hsub hle_card
        have hu_mem : u ∈ G.neighborFinset z := by
          rw [heq_nb]
          exact Finset.mem_erase.mpr ⟨hz_not.1.symm, hu⟩
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_singleton_self u)),
          (G.mem_neighborFinset z u).mp hu_mem⟩

private lemma isSecureDominatingSet_singleton_union_compl_closedNeighbor [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {v₁ : V}
    (hv₁ : ∃ w : V, G.Adj v₁ w)
    (hdeg : ∀ z ∈ G.neighborFinset v₁, G.degree v₁ ≤ G.degree z)
    {u : V} (hu : u ∈ G.closedNeighborFinset v₁) :
    IsSecureDominatingSet G
      ((({u} ∪ (Finset.univ \ G.closedNeighborFinset v₁) : Finset V) : Set V)) := by
  let N₁ := G.closedNeighborFinset v₁
  let W := Finset.univ \ N₁
  have hdeg_pos : 1 ≤ G.degree v₁ :=
    Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj v₁).mpr hv₁)
  have hN₁_card : N₁.card = G.degree v₁ + 1 := by
    rw [show N₁ = insert v₁ (G.neighborFinset v₁) from G.closedNeighborFinset_def v₁,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₁),
      G.card_neighborFinset_eq_degree]
  rw [isSecureDominatingSet_iff_forall]
  intro x hx
  have hx_not : x ≠ u ∧ x ∉ W := by
    change x ∉ (({u} ∪ W : Finset V) : Set V) at hx
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton, not_or] at hx
    exact hx
  have hxN₁ : x ∈ N₁ := by
    by_contra hxN
    exact hx_not.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN⟩)
  by_cases hxu : G.Adj x u
  · refine ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_singleton_self u)),
      hxu, ?_⟩
    have huW : u ∉ W := fun huW ↦ (Finset.mem_sdiff.mp huW).2 hu
    have hswap : (((({u} ∪ W : Finset V) : Set V) \ {u}) ∪ {x}) =
        ((({x} ∪ W : Finset V) : Set V)) := by
      ext y
      simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Finset.mem_union,
        Finset.mem_singleton, Set.mem_singleton_iff]
      grind
    rw [hswap]
    exact isDominatingSet_singleton_union_compl_closedNeighbor G hdeg hxN₁
  · have hxv₁ : x ≠ v₁ := fun h ↦
      hxu (((G.mem_closedNeighborFinset v₁ u).mp hu).resolve_left (h ▸ hx_not.1.symm) |> (h ▸ ·))
    have hx_nb : x ∈ G.neighborFinset v₁ :=
      (G.mem_neighborFinset v₁ x).mpr (((G.mem_closedNeighborFinset v₁ x).mp hxN₁).resolve_left
        hxv₁)
    have hexW : ∃ w ∈ W, G.Adj x w := by
      by_contra hnoW
      push Not at hnoW
      have hsub : G.neighborFinset x ⊆ (N₁.erase x).erase u := fun y hy ↦ by
        have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
        have hyN₁ : y ∈ N₁ := by
          by_contra hyN
          exact hnoW y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyN⟩) hadj
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hxu (heq ▸ hadj),
          Finset.mem_erase.mpr ⟨hadj.ne.symm, hyN₁⟩⟩
      have hc1 : (N₁.erase x).card + 1 = N₁.card := Finset.card_erase_add_one hxN₁
      have hc2 : ((N₁.erase x).erase u).card + 1 = (N₁.erase x).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hx_not.1.symm, hu⟩)
      have hcard_le := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hcard_le
      have hdx := hdeg x hx_nb
      omega
    obtain ⟨w, hwW, hxw⟩ := hexW
    have hwu : w ≠ u := fun heq ↦ (Finset.mem_sdiff.mp hwW).2 (heq ▸ hu)
    refine ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ hwW), hxw, ?_⟩
    let S' : Finset V := {u, x} ∪ W.erase w
    have hswap : (((({u} ∪ W : Finset V) : Set V) \ {w}) ∪ {x}) = (S' : Set V) := by
      ext y
      simp only [S', Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Set.mem_singleton_iff]
      grind
    rw [hswap, SimpleGraph.isDominatingSet_iff]
    intro z hzS'
    have hz_not : z ≠ u ∧ z ≠ x ∧ (z = w ∨ z ∉ W) := by
      simp only [S', Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase, not_or, not_and] at hzS'
      exact ⟨hzS'.1.1, hzS'.1.2, (em (z = w)).imp id hzS'.2⟩
    rcases hz_not.2.2 with rfl | hzW
    · exact ⟨x, by simp [S'], hxw.symm⟩
    · have hzN₁ : z ∈ N₁ := by
        by_contra hzN
        exact hzW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzN⟩)
      by_cases hzv₁ : z = v₁
      · subst hzv₁
        exact ⟨x, by simp [S'], (G.mem_neighborFinset z x).mp hx_nb⟩
      · by_cases hzu : G.Adj z u
        · exact ⟨u, by simp [S'], hzu⟩
        · by_cases hzx : G.Adj z x
          · exact ⟨x, by simp [S'], hzx⟩
          · have hz_nb : z ∈ G.neighborFinset v₁ :=
              (G.mem_neighborFinset v₁ z).mpr
                (((G.mem_closedNeighborFinset v₁ z).mp hzN₁).resolve_left hzv₁)
            let A : Finset V := G.neighborFinset z ∩ N₁
            let B : Finset V := G.neighborFinset z \ N₁
            have hAB_sum : A.card + B.card = G.degree z := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_inter_add_card_sdiff (G.neighborFinset z) N₁
            have hA_sub : A ⊆ ((N₁.erase z).erase u).erase x := fun y hy ↦ by
              obtain ⟨hyz, hyN₁⟩ := Finset.mem_inter.mp hy
              have hadj : G.Adj z y := (G.mem_neighborFinset z y).mp hyz
              exact Finset.mem_erase.mpr ⟨fun heq ↦ hzx (heq ▸ hadj),
                Finset.mem_erase.mpr ⟨fun heq ↦ hzu (heq ▸ hadj),
                  Finset.mem_erase.mpr ⟨hadj.ne.symm, hyN₁⟩⟩⟩
            have hc1 : (N₁.erase z).card + 1 = N₁.card := Finset.card_erase_add_one hzN₁
            have hc2 : ((N₁.erase z).erase u).card + 1 = (N₁.erase z).card :=
              Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hz_not.1.symm, hu⟩)
            have hc3 : (((N₁.erase z).erase u).erase x).card + 1 =
                ((N₁.erase z).erase u).card :=
              Finset.card_erase_add_one
                (Finset.mem_erase.mpr ⟨hx_not.1, Finset.mem_erase.mpr ⟨hz_not.2.1.symm, hxN₁⟩⟩)
            have hA_le := Finset.card_le_card hA_sub
            have hdz := hdeg z hz_nb
            have hdeg_pos' := hdeg_pos
            have hB_ge2 : 2 ≤ B.card := by omega
            have hBerase_pos : 0 < (B.erase w).card := by
              by_cases hwB : w ∈ B
              · have := Finset.card_erase_add_one hwB
                omega
              · rw [Finset.erase_eq_of_notMem hwB]
                omega
            obtain ⟨w', hw'⟩ := Finset.card_pos.mp hBerase_pos
            obtain ⟨hw'w, hw'B⟩ := Finset.mem_erase.mp hw'
            obtain ⟨hw'nb, hw'N₁⟩ := Finset.mem_sdiff.mp hw'B
            exact ⟨w', Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨hw'w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w', hw'N₁⟩⟩)),
              (G.mem_neighborFinset z w').mp hw'nb⟩

private lemma exists_isSecPartition_card_eq_degree_add_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊤) {v₁ : V}
    (hv₁ : ∃ w : V, G.Adj v₁ w)
    (hW : (Finset.univ \ G.closedNeighborFinset v₁).Nonempty)
    (hdeg : ∀ z ∈ G.neighborFinset v₁, G.degree v₁ ≤ G.degree z) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      IsSecPartition G π ∧ π.parts.card = G.degree v₁ + 2 := by
  let N₁ := G.closedNeighborFinset v₁
  let W := Finset.univ \ N₁
  have hW_notMem : W ∉ N₁.image (fun u : V ↦ ({u} : Finset V)) := by
    intro hmem
    obtain ⟨u, huN₁, heq⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_singleton_self u)).2 huN₁
  let π : Finpartition (Finset.univ : Finset V) :=
    { parts := insert W (N₁.image fun u : V ↦ ({u} : Finset V))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hXY
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hX hY
        rcases hX with rfl | ⟨u₁, hu₁, rfl⟩ <;> rcases hY with rfl | ⟨u₂, hu₂, rfl⟩
        · exact absurd rfl hXY
        · exact Finset.disjoint_singleton_right.mpr fun huW ↦ (Finset.mem_sdiff.mp huW).2 hu₂
        · exact Finset.disjoint_singleton_left.mpr fun huW ↦ (Finset.mem_sdiff.mp huW).2 hu₁
        · exact Finset.disjoint_singleton.mpr fun heq ↦ hXY (heq ▸ rfl)
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, id_eq,
          Finset.mem_univ, iff_true]
        by_cases hxN₁ : x ∈ N₁
        · exact ⟨{x}, Or.inr ⟨x, hxN₁, rfl⟩, Finset.mem_singleton_self x⟩
        · exact ⟨W, Or.inl rfl, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxN₁⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or]
        exact ⟨hW.ne_empty.symm, fun ⟨u, _, heq⟩ ↦ Finset.singleton_ne_empty u heq⟩ }
  have hW_nondom : ¬ IsSecureDominatingSet G (W : Set V) := fun hsW ↦ by
    have hv₁W : v₁ ∉ (W : Set V) := fun hm ↦
      (Finset.mem_sdiff.mp (Finset.mem_coe.mp hm)).2 (G.self_mem_closedNeighborFinset v₁)
    obtain ⟨w, hwW, hadj⟩ := (G.isDominatingSet_iff _).mp hsW.isDominatingSet v₁ hv₁W
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hwW)).2
      ((G.mem_closedNeighborFinset v₁ w).mpr (Or.inr hadj))
  have hcoal : ∀ u ∈ N₁, IsSecureCoalition G (({u} : Finset V) : Set V) (W : Set V) :=
    fun u huN₁ ↦ by
      rw [isSecureCoalition_iff]
      refine ⟨Finset.disjoint_coe.mpr (Finset.disjoint_singleton_left.mpr fun huW ↦
          (Finset.mem_sdiff.mp huW).2 huN₁),
        fun hsu ↦ hG ((isSecureDominatingSet_singleton_iff G u).mp (by simpa using hsu)),
        hW_nondom, ?_⟩
      have hsd := isSecureDominatingSet_singleton_union_compl_closedNeighbor G hv₁ hdeg huN₁
      rwa [Finset.coe_union] at hsd
  have hπ_sec : IsSecPartition G π := by
    refine IsSecPartition.of_forall_partner fun A hA ↦ ?_
    simp only [π, Finset.mem_insert, Finset.mem_image] at hA
    rcases hA with rfl | ⟨u, huN₁, rfl⟩
    · obtain ⟨w₀, hw₀⟩ := hv₁
      have hw₀N₁ : w₀ ∈ N₁ := (G.mem_closedNeighborFinset v₁ w₀).mpr (Or.inr hw₀)
      exact ⟨{w₀}, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw₀N₁),
        (hcoal w₀ hw₀N₁).symm⟩
    · exact ⟨W, Finset.mem_insert_self _ _, hcoal u huN₁⟩
  have hcard : π.parts.card = G.degree v₁ + 2 := by
    change (insert W (N₁.image fun u : V ↦ ({u} : Finset V))).card = G.degree v₁ + 2
    rw [Finset.card_insert_of_notMem hW_notMem,
      Finset.card_image_of_injective N₁ Finset.singleton_injective,
      show N₁ = insert v₁ (G.neighborFinset v₁) from G.closedNeighborFinset_def v₁,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₁),
      G.card_neighborFinset_eq_degree]
  exact ⟨π, hπ_sec, hcard⟩

private lemma nonempty_of_ne_top {G : SimpleGraph V} (hG : G ≠ ⊤) : Nonempty V := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  refine hG ?_
  ext x
  exact isEmptyElim x

private lemma exists_adj_of_ne_bot {G : SimpleGraph V} (hBot : G ≠ ⊥) : ∃ x y : V, G.Adj x y := by
  by_contra hno
  push Not at hno
  refine hBot ?_
  ext x y
  exact ⟨fun h ↦ absurd h (hno x y), False.elim⟩

private lemma compl_closedNeighbor_nonempty_of_ne_top [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊤) {v₁ : V}
    (hv₁ : G.minDegree = G.degree v₁) :
    (Finset.univ \ G.closedNeighborFinset v₁).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
  have heq : G.closedNeighborFinset v₁ = Finset.univ :=
    Finset.eq_univ_of_forall fun x ↦ hEmpty (Finset.mem_univ x)
  have hdeg_v₁ : G.degree v₁ + 1 = Fintype.card V := by
    have hc := congrArg Finset.card heq
    rwa [G.closedNeighborFinset_def v₁,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₁),
      G.card_neighborFinset_eq_degree, Finset.card_univ] at hc
  refine hG ?_
  ext x y
  simp only [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun hxy ↦ ?_⟩
  have hle_min := G.minDegree_le_degree x
  have hlt := G.degree_lt_card_verts x
  by_contra hnadj
  have hsub : G.neighborFinset x ⊆ (Finset.univ.erase x).erase y := fun z hz ↦ by
    have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
    exact Finset.mem_erase.mpr ⟨fun hzy ↦ hnadj (hzy ▸ hadj),
      Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ z⟩⟩
  have hcard_le := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at hcard_le
  have hc1 := Finset.card_erase_add_one (Finset.mem_univ x)
  have hc2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
  rw [Finset.card_univ] at hc1
  omega

/-- If `G ≠ ⊤` has no isolated vertices, then $\mathrm{SEC}(G) \ge \delta(G) + 2$. -/
theorem minDegree_add_two_le_secCoalitionNumber [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G ≠ ⊤) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    G.minDegree + 2 ≤ secCoalitionNumber G := by
  classical
  have : Nonempty V := nonempty_of_ne_top hG
  obtain ⟨v₁, hv₁⟩ := G.exists_minimal_degree_vertex
  have hW := compl_closedNeighbor_nonempty_of_ne_top G hG hv₁
  obtain ⟨π, hπ, hcard⟩ := exists_isSecPartition_card_eq_degree_add_two G hG (hiso v₁) hW
    (fun z _ ↦ hv₁ ▸ G.minDegree_le_degree z)
  rw [hv₁, ← hcard]
  exact card_le_secCoalitionNumber_of_isSecPartition hπ

private lemma degree_induce_nonIsolated [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : {v : V | ∃ w : V, G.Adj v w}) :
    (G.induce {v : V | ∃ w : V, G.Adj v w}).degree u = G.degree u.1 := by
  classical
  let U : Set V := {v : V | ∃ w : V, G.Adj v w}
  let G' := G.induce U
  rw [← G'.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree u.1]
  have hmap : (G'.neighborFinset u).map (Function.Embedding.subtype _) = G.neighborFinset u.1 := by
    ext w
    simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨x, _, hadj, hxw⟩ ↦ hxw ▸ hadj, fun hadj ↦ ⟨w, ⟨u.1, hadj.symm⟩, hadj, rfl⟩⟩
  simpa using congrArg Finset.card hmap

/-- If `G ≠ ⊥` has at least one isolated vertex and `G'` is the subgraph induced by the
non-isolated vertices `{v | ∃ w, G.Adj v w}`, then $\mathrm{SEC}(G) \ge \delta(G') + 2$. -/
theorem induce_nonIsolated_minDegree_add_two_le_secCoalitionNumber [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥)
    (hI : ∃ v : V, ∀ w : V, ¬ G.Adj v w) :
    (G.induce {v : V | ∃ w : V, G.Adj v w}).minDegree + 2 ≤ secCoalitionNumber G := by
  classical
  let U : Set V := {v : V | ∃ w : V, G.Adj v w}
  let G' := G.induce U
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_adj_of_ne_bot hG
  have : Nonempty U := ⟨⟨x₀, y₀, hxy₀⟩⟩
  obtain ⟨y, hy⟩ := G'.exists_minimal_degree_vertex
  obtain ⟨v₀, hv₀⟩ := hI
  have hv₀_ne_y : v₀ ≠ y.1 := fun heq ↦ by obtain ⟨w, hadj⟩ := y.2; exact hv₀ w (heq ▸ hadj)
  have hG_ne_top : G ≠ ⊤ := fun htop ↦ hv₀ y.1 (htop ▸ hv₀_ne_y)
  have hv₀_notN : v₀ ∉ G.closedNeighborFinset y.1 := fun hmem ↦
    ((G.mem_closedNeighborFinset y.1 v₀).mp hmem).elim hv₀_ne_y fun hadj ↦ hv₀ y.1 hadj.symm
  have hW : (Finset.univ \ G.closedNeighborFinset y.1).Nonempty :=
    ⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀_notN⟩⟩
  have hdeg : ∀ z ∈ G.neighborFinset y.1, G.degree y.1 ≤ G.degree z := fun z hz ↦ by
    let zU : U := ⟨z, y.1, ((G.mem_neighborFinset y.1 z).mp hz).symm⟩
    rw [← degree_induce_nonIsolated G y, ← degree_induce_nonIsolated G zU, ← hy]
    exact G'.minDegree_le_degree zU
  obtain ⟨π, hπ, hcard⟩ := exists_isSecPartition_card_eq_degree_add_two G hG_ne_top y.2 hW hdeg
  rw [hy, degree_induce_nonIsolated G y, ← hcard]
  exact card_le_secCoalitionNumber_of_isSecPartition hπ

private lemma exists_isSecPartition_of_pos_secCoalitionNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hpos : 0 < secCoalitionNumber G) :
    ∃ π : Finpartition (Finset.univ : Finset V), IsSecPartition G π := by
  rw [secCoalitionNumber_def] at hpos
  set S : Set ℕ := {k | ∃ π : Finpartition (Finset.univ : Finset V),
    IsSecPartition G π ∧ π.parts.card = k}
  have hSne : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty] at hpos
    simp at hpos
  obtain ⟨_, π, hπ, _⟩ := hSne
  exact ⟨π, hπ⟩

/-- Every finite simple graph admits a secure coalition partition. -/
theorem exists_isSecPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V), IsSecPartition G π := by
  classical
  by_cases hTop : G = ⊤
  · exact ⟨⊥, hTop ▸ isSecPartition_top_bot⟩
  · by_cases hBot : G = ⊥
    · subst hBot
      have hcard : 2 ≤ Fintype.card V := by
        by_contra hlt
        have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        refine hTop ?_
        ext x y
        simp [Subsingleton.elim x y]
      have hsec2 := secCoalitionNumber_bot_of_two_le (V := V) hcard
      exact exists_isSecPartition_of_pos_secCoalitionNumber (by omega)
    · by_cases hI : ∃ v : V, ∀ w : V, ¬ G.Adj v w
      · have hge := induce_nonIsolated_minDegree_add_two_le_secCoalitionNumber G hBot hI
        exact exists_isSecPartition_of_pos_secCoalitionNumber (by omega)
      · push Not at hI
        have hge := minDegree_add_two_le_secCoalitionNumber G hTop hI
        exact exists_isSecPartition_of_pos_secCoalitionNumber (by omega)

/-- Every finite simple graph admits a `sec`-partition achieving `secCoalitionNumber G`. -/
theorem exists_isSecPartition_card_eq_secCoalitionNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      IsSecPartition G π ∧ π.parts.card = secCoalitionNumber G :=
  exists_isSecPartition_card_eq_of_exists (exists_isSecPartition G)

/-- For every finite nonempty graph `G`, $1 \le \mathrm{SEC}(G)$. -/
theorem one_le_secCoalitionNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ secCoalitionNumber G := by
  classical
  obtain ⟨π, hπ⟩ := exists_isSecPartition G
  have hne : π.parts.Nonempty := π.parts_nonempty Finset.univ_nonempty.ne_empty
  exact (Finset.one_le_card.mpr hne).trans (card_le_secCoalitionNumber_of_isSecPartition hπ)

/-- For every finite graph `G` of order $n \ge 1$, $1 \le \mathrm{SEC}(G) \le n$. -/
theorem secCoalitionNumber_bounds [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ secCoalitionNumber G ∧ secCoalitionNumber G ≤ Fintype.card V :=
  ⟨one_le_secCoalitionNumber G, secCoalitionNumber_le_card G⟩

/-- The lower bound $\mathrm{SEC}(G) \ge 1$ is attained by $K_1$. -/
theorem secCoalitionNumber_fin_one_top : secCoalitionNumber (⊤ : SimpleGraph (Fin 1)) = 1 := by
  simp

end MinDegreeConstruction

/-! ### 4. Graphs with Small Secure Coalition Number -/

section SmallSecCoalitionNumber

variable {V : Type*}

/-- If $G \ne K_n$ (`G ≠ ⊤`) and $G \ne \overline{K_n}$ (`G ≠ ⊥`), then
$\mathrm{SEC}(G) \ge 3$. -/
theorem three_le_secCoalitionNumber [Fintype V] {G : SimpleGraph V}
    (hTop : G ≠ ⊤) (hBot : G ≠ ⊥) :
    3 ≤ secCoalitionNumber G := by
  classical
  have hex_edge := exists_adj_of_ne_bot hBot
  by_cases hI : ∃ v : V, ∀ w : V, ¬ G.Adj v w
  · let U : Set V := {v : V | ∃ w : V, G.Adj v w}
    let G' := G.induce U
    obtain ⟨x₀, y₀, hxy₀⟩ := hex_edge
    have : Nonempty U := ⟨⟨x₀, y₀, hxy₀⟩⟩
    have hmin1 : 1 ≤ G'.minDegree :=
      G'.le_minDegree_of_forall_le_degree 1 fun u ↦ by
        obtain ⟨w, hadj⟩ := u.2
        exact Nat.succ_le_of_lt ((G'.degree_pos_iff_exists_adj u).mpr ⟨⟨w, u.1, hadj.symm⟩, hadj⟩)
    have hge := induce_nonIsolated_minDegree_add_two_le_secCoalitionNumber G hBot hI
    change G'.minDegree + 2 ≤ secCoalitionNumber G at hge
    omega
  · push Not at hI
    obtain ⟨x₀, _, _⟩ := hex_edge
    have : Nonempty V := ⟨x₀⟩
    have hmin1 : 1 ≤ G.minDegree :=
      G.le_minDegree_of_forall_le_degree 1 fun v ↦
        Nat.succ_le_of_lt ((G.degree_pos_iff_exists_adj v).mpr (hI v))
    have hge := minDegree_add_two_le_secCoalitionNumber G hTop hI
    omega

/-- For a finite nonempty graph `G`, $\mathrm{SEC}(G) = 1$ if and only if $|V| = 1$. -/
theorem secCoalitionNumber_eq_one_iff_card_eq_one [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    secCoalitionNumber G = 1 ↔ Fintype.card V = 1 := by
  refine ⟨fun h1 ↦ ?_, fun hcard ↦ ?_⟩
  · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    by_cases hTop : G = ⊤
    · subst hTop
      rwa [secCoalitionNumber_top] at h1
    · by_cases hBot : G = ⊥
      · subst hBot
        by_contra hne1
        have hge2 : 2 ≤ Fintype.card V := by omega
        have h2 := secCoalitionNumber_bot_of_two_le (V := V) hge2
        omega
      · have hge3 := three_le_secCoalitionNumber hTop hBot
        omega
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [secCoalitionNumber_of_subsingleton, hcard]

/-- For a finite nonempty graph `G`, $\mathrm{SEC}(G) = 1$ if and only if $G \cong K_1$. -/
theorem secCoalitionNumber_eq_one_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    secCoalitionNumber G = 1 ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1))) := by
  rw [secCoalitionNumber_eq_one_iff_card_eq_one]
  refine ⟨fun hcard ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    let e : V ≃ Fin 1 := Fintype.equivOfCardEq (by simp [hcard])
    exact ⟨{ e with map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }⟩
  · simpa using Fintype.card_congr e.toEquiv

/-- For a finite graph `G`, $\mathrm{SEC}(G) = 2$ if and only if $G \cong K_2$ or `G` is edgeless
on at least `2` vertices ($G \cong \overline{K_n}$ with $n \ge 2$). -/
theorem secCoalitionNumber_eq_two_iff [Fintype V] (G : SimpleGraph V) :
    secCoalitionNumber G = 2 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∨ (2 ≤ Fintype.card V ∧ G = ⊥) := by
  refine ⟨fun h2 ↦ ?_, ?_⟩
  · by_cases hTop : G = ⊤
    · subst hTop
      rw [secCoalitionNumber_top] at h2
      let e : V ≃ Fin 2 := Fintype.equivOfCardEq (by simp [h2])
      exact Or.inl ⟨{ e with map_rel_iff' := by simp }⟩
    · by_cases hBot : G = ⊥
      · refine Or.inr ⟨?_, hBot⟩
        by_contra hlt
        have hle1 : Fintype.card V ≤ 1 := by omega
        have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
        rw [secCoalitionNumber_of_subsingleton] at h2
        omega
      · have hge3 := three_le_secCoalitionNumber hTop hBot
        omega
  · rintro (hiso | ⟨hV, rfl⟩)
    · obtain ⟨e⟩ := hiso
      rw [secCoalitionNumber_eq_of_iso e, secCoalitionNumber_top, Fintype.card_fin]
    · exact secCoalitionNumber_bot_of_two_le hV

end SmallSecCoalitionNumber

/-! ### 5. Partner-Multiplicity Bound and $\gamma_s(G)$ Upper Bound -/

section UpperBounds

variable {V : Type*}

/-- In any `sec`-partition `π` of a finite graph `G` of order $n$, every part `Z ∈ π.parts` forms
a secure coalition with at most $\max\{\Delta(G) + 1, n - \gamma(G)\}$ parts of `π`. -/
theorem card_secCoalitionPartners_le_max [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)} (hπ : IsSecPartition G π)
    {Z : Finset V} (hZ : Z ∈ π.parts) :
    (π.parts.filter fun Y : Finset V ↦ IsSecureCoalition G (Y : Set V) (Z : Set V)).card ≤
      max (G.maxDegree + 1) (Fintype.card V - G.dominationNumber) := by
  let P := π.parts.filter fun Y : Finset V ↦ IsSecureCoalition G (Y : Set V) (Z : Set V)
  change P.card ≤ max (G.maxDegree + 1) (Fintype.card V - G.dominationNumber)
  rcases (isSecPartition_iff G π).mp hπ Z hZ with ⟨v, rfl, hsv, _⟩ | ⟨hnZ, _⟩
  · have hP_empty : P = ∅ := Finset.eq_empty_of_forall_notMem fun Y hY ↦
      ((isSecureCoalition_iff G _ _).mp (Finset.mem_filter.mp hY).2).2.2.1 (by simpa using hsv)
    rw [hP_empty]
    simp
  · by_cases hdomZ : G.IsDominatingSet (Z : Set V)
    · have hγ_le : G.dominationNumber ≤ Z.card := G.dominationNumber_le_of_isDominatingSet hdomZ
      have hP_sub : P ⊆ π.parts.erase Z := fun Y hY ↦ by
        refine Finset.mem_erase.mpr ⟨fun hYZ ↦ ?_, (Finset.mem_filter.mp hY).1⟩
        subst hYZ
        exact hnZ (by simpa using
          ((isSecureCoalition_iff G _ _).mp (Finset.mem_filter.mp hY).2).2.2.2)
      have hsum_tot := sum_card_parts_eq_card π
      rw [← Finset.add_sum_erase _ _ hZ] at hsum_tot
      have herase_le : (π.parts.erase Z).card ≤ ∑ Y ∈ π.parts.erase Z, Y.card :=
        card_le_sum_card_of_subset_parts (Finset.erase_subset Z π.parts)
      have hP_le : P.card ≤ Fintype.card V - G.dominationNumber := by
        have hc := Finset.card_le_card hP_sub
        omega
      exact hP_le.trans (le_max_right _ _)
    · rw [SimpleGraph.isDominatingSet_iff] at hdomZ
      push Not at hdomZ
      obtain ⟨x, hxZ, hx_nadj⟩ := hdomZ
      let Nx := G.closedNeighborFinset x
      let f : V → Finset V := π.part
      have hP_sub : P ⊆ Nx.image f := fun Y hY ↦ by
        obtain ⟨hYπ, hcoal⟩ := Finset.mem_filter.mp hY
        have hdomYZ : G.IsDominatingSet ((Y : Set V) ∪ (Z : Set V)) :=
          ((isSecureCoalition_iff G _ _).mp hcoal).2.2.2.isDominatingSet
        rw [SimpleGraph.isDominatingSet_iff] at hdomYZ
        by_cases hxY : x ∈ Y
        · refine Finset.mem_image.mpr ⟨x, G.self_mem_closedNeighborFinset x, ?_⟩
          exact π.part_eq_of_mem hYπ hxY
        · have hxYZ : x ∉ (Y : Set V) ∪ (Z : Set V) := by simp [hxY, hxZ]
          obtain ⟨w, hwYZ, hadj⟩ := hdomYZ x hxYZ
          rcases hwYZ with hwY | hwZ
          · refine Finset.mem_image.mpr ⟨w, (G.mem_closedNeighborFinset x w).mpr (Or.inr hadj), ?_⟩
            exact π.part_eq_of_mem hYπ hwY
          · exact absurd hadj (hx_nadj w hwZ)
      have hNx_card : Nx.card ≤ G.maxDegree + 1 := by
        rw [show Nx = insert x (G.neighborFinset x) from G.closedNeighborFinset_def x,
          Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
          G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (G.degree_le_maxDegree x) 1
      have hP_le : P.card ≤ G.maxDegree + 1 :=
        ((Finset.card_le_card hP_sub).trans Finset.card_image_le).trans hNx_card
      exact hP_le.trans (le_max_left _ _)

/-- For every finite nonempty graph `G` of order $n$,
$\mathrm{SEC}(G) \le n - \gamma_s(G) + 2$. -/
theorem secCoalitionNumber_le_card_sub_secureDominationNumber_add_two [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    secCoalitionNumber G ≤ Fintype.card V - secureDominationNumber G + 2 := by
  classical
  by_cases hγ : secureDominationNumber G ≤ 2
  · have hle := secCoalitionNumber_le_card G
    omega
  · have hG : G ≠ ⊤ := fun htop ↦ by
      subst htop
      have h1 := secureDominationNumber_top (V := V)
      omega
    obtain ⟨π, hπ, hcard⟩ := exists_isSecPartition_card_eq_secCoalitionNumber G
    obtain ⟨V₁, hV₁⟩ := π.parts_nonempty Finset.univ_nonempty.ne_empty
    obtain ⟨V₂, hV₂, hcoal⟩ := (isSecPartition_iff_of_ne_top hG π).mp hπ V₁ hV₁
    have hne12 : V₂ ≠ V₁ := fun heq ↦ hcoal.ne (congrArg _ heq.symm)
    have hγ_le : secureDominationNumber G ≤ V₁.card + V₂.card :=
      hcoal.secureDominationNumber_le_card_add_card
    let R : Finset (Finset V) := (π.parts.erase V₁).erase V₂
    have hV₂_erase : V₂ ∈ π.parts.erase V₁ := Finset.mem_erase.mpr ⟨hne12, hV₂⟩
    have hR_card : R.card + 2 = secCoalitionNumber G := by
      have hc1 := Finset.card_erase_add_one hV₁
      have hc2 : R.card + 1 = (π.parts.erase V₁).card := Finset.card_erase_add_one hV₂_erase
      omega
    have hsum_tot := sum_card_parts_eq_card π
    rw [← Finset.add_sum_erase _ _ hV₁, ← Finset.add_sum_erase _ _ hV₂_erase] at hsum_tot
    change V₁.card + (V₂.card + ∑ X ∈ R, X.card) = Fintype.card V at hsum_tot
    have hR_le : R.card ≤ ∑ X ∈ R, X.card :=
      card_le_sum_card_of_subset_parts
        ((Finset.erase_subset V₂ _).trans (Finset.erase_subset V₁ _))
    omega

/-- The secure domination number of the three-vertex path $P_3$ is `2`. -/
theorem secureDominationNumber_pathGraph_three :
    secureDominationNumber (SimpleGraph.pathGraph 3) = 2 := by
  have hsd : IsSecureDominatingSet (SimpleGraph.pathGraph 3)
      (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by decide
  have hle2 : secureDominationNumber (SimpleGraph.pathGraph 3) ≤ 2 :=
    secureDominationNumber_le_of_isSecureDominatingSet hsd
  have hge1 : 1 ≤ secureDominationNumber (SimpleGraph.pathGraph 3) :=
    one_le_secureDominationNumber (SimpleGraph.pathGraph 3)
  have hne1 : secureDominationNumber (SimpleGraph.pathGraph 3) ≠ 1 := by
    intro h1
    rw [secureDominationNumber_eq_one_iff] at h1
    have hadj : (SimpleGraph.pathGraph 3).Adj 0 2 := by
      rw [h1]
      decide
    exact absurd hadj (by decide)
  omega

/-- The secure coalition number of the three-vertex path $P_3$ is `3`. -/
theorem secCoalitionNumber_pathGraph_three :
    secCoalitionNumber (SimpleGraph.pathGraph 3) = 3 := by
  have hbot : IsSecPartition (SimpleGraph.pathGraph 3) ⊥ := by decide
  simpa using (secCoalitionNumber_eq_card_iff_isSecPartition_bot (SimpleGraph.pathGraph 3)).mpr hbot

/-- Sharpness of $\mathrm{SEC}(G) \le n - \gamma_s(G) + 2$ on the three-vertex path $P_3$. -/
theorem secCoalitionNumber_pathGraph_three_sharp :
    secCoalitionNumber (SimpleGraph.pathGraph 3) =
      Fintype.card (Fin 3) - secureDominationNumber (SimpleGraph.pathGraph 3) + 2 := by
  rw [secCoalitionNumber_pathGraph_three, secureDominationNumber_pathGraph_three, Fintype.card_fin]

end UpperBounds

end Papers.arxiv_2511_21170
