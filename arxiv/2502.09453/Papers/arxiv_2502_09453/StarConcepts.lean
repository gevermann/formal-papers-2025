module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.TeachingModels
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Abel

/-!
# Star Concept Classes Induced by Graphs

Formalizes Section 3.1 of `arXiv:2502.09453`:
- Theorem `th:star-vcd-bounds`: $\Delta(G) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G)) \le
  \Delta(G) + 1$,
- Theorem `th:star-rtd`: $\Delta(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{star}}(G)) \le
  \Delta(G) + 1$,
- Equivalence classes of maximum-degree vertices and the neighborhood observations of
  `main.tex:557-586`,
- Theorem `th:star-vcd-exact`: exact characterization of
  $\mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G)) = \Delta(G) + 1$,
- Theorem `th:star-rtd-vcd` and Eq. (`eq:star`): $\Delta(G) \le
  \mathrm{RTD}(\mathcal{C}_{\mathrm{star}}(G)) \le
  \mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G)) \le \Delta(G) + 1$,
- Examples `ex:star`: $K_n$, $P_n$ (for $n \ge 3$ plus counterexample at $n = 2$), $C_4$,
  $C_n$ ($n \ge 5$), public disproof of the claimed RTD value `3` for the 5-vertex right-hand
  graph of Fig. 1 (whose actual triple is `(3, 4, 4)`), and valid middle-strict examples
  $K_4 \sqcup K_1$ with triple `(3, 3, 4)` and a connected 6-vertex graph with triple `(4, 4, 5)`.
-/

public section

namespace Papers.arxiv_2502_09453

section StarBounds

variable {V : Type*} [Fintype V]

/-- For every vertex `x` of `G`, the open neighborhood $N_G^o(x)$ is shattered by
$\mathcal{C}_{\mathrm{star}}(G)$ (`main.tex:519-520`). -/
theorem openNeighborhood_shatters_starConcepts [DecidableEq V] (G : SimpleGraph V) (x : V) :
    (starConcepts G).Shatters (openNeighborhood G x) := by
  intro t ht
  refine ⟨insert x t, ?_, ?_⟩
  · refine mem_starConcepts.2 ⟨x, Finset.mem_insert_self x t, ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hyt
    · exact self_mem_closedNeighborhood G y
    · exact mem_closedNeighborhood.2 (Or.inr (mem_openNeighborhood.1 (ht hyt)))
  · ext y
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hyN, rfl | hyt⟩
      · exact (notMem_openNeighborhood_self G y hyN).elim
      · exact hyt
    · intro hyt
      exact ⟨ht hyt, Or.inr hyt⟩

/-- Lower bound of Theorem `th:star-vcd-bounds` (`main.tex:526-528`):
$\Delta(G) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G))$. -/
theorem maxDegree_le_vcDim_starConcepts [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree ≤ (starConcepts G).vcDim := by
  by_cases hV : Nonempty V
  · obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
    have hshat := openNeighborhood_shatters_starConcepts G x
    have hcard : (openNeighborhood G x).card = G.maxDegree := by
      rw [card_openNeighborhood, hx]
    simpa [hcard] using hshat.card_le_vcDim
  · let _ : IsEmpty V := not_nonempty_iff.1 hV
    have hdeg : G.maxDegree = 0 := by
      unfold SimpleGraph.maxDegree
      simp
    rw [hdeg]
    exact Nat.zero_le _

/-- Upper bound of Theorem `th:star-vcd-bounds` (`main.tex:526-528`):
$\mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G)) \le \Delta(G) + 1$. -/
theorem vcDim_starConcepts_le_maxDegree_add_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (starConcepts G).vcDim ≤ G.maxDegree + 1 := by
  rw [vcDim_le_iff]
  intro S hS
  obtain ⟨C, hC, hSC⟩ := hS.exists_superset
  obtain ⟨x, _, hCx⟩ := mem_starConcepts.1 hC
  have h1 : S.card ≤ (closedNeighborhood G x).card := Finset.card_le_card (hSC.trans hCx)
  have h2 : (closedNeighborhood G x).card = G.degree x + 1 := card_closedNeighborhood G x
  have h3 : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
  omega

/-- Lower bound of Theorem `th:star-rtd` (`main.tex:533-555`):
$\Delta(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{star}}(G))$. -/
theorem maxDegree_le_rtd_starConcepts (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ rtd (starConcepts G) := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨x₀, hx₀⟩ := G.exists_maximal_degree_vertex
    let C₀ : Finset (Finset V) := (openNeighborhood G x₀).powerset.image (fun S ↦ {x₀} ∪ S)
    have hsub : C₀ ⊆ starConcepts G := by
      intro C hC
      rcases Finset.mem_image.1 hC with ⟨S, hS, rfl⟩
      refine mem_starConcepts.2 ⟨x₀, Finset.mem_union_left _ (Finset.mem_singleton_self x₀), ?_⟩
      intro y hy
      rcases Finset.mem_union.1 hy with hy0 | hyS
      · rw [Finset.mem_singleton.1 hy0]
        exact self_mem_closedNeighborhood G x₀
      · exact mem_closedNeighborhood.2 (Or.inr (mem_openNeighborhood.1
          (Finset.mem_powerset.1 hS hyS)))
    have hdisj : Disjoint ({x₀} : Finset V) (openNeighborhood G x₀) :=
      Finset.disjoint_singleton_left.2 (notMem_openNeighborhood_self G x₀)
    have htd : tdMin C₀ = G.maxDegree := by
      rw [tdMin_shifted_powerset hdisj, card_openNeighborhood, hx₀]
    rw [← htd]
    exact tdMin_le_rtd_of_subset hsub
  · let _ : IsEmpty V := not_nonempty_iff.1 hV
    have hdeg : G.maxDegree = 0 := by
      unfold SimpleGraph.maxDegree
      simp
    rw [hdeg]
    exact Nat.zero_le _

/-- Upper bound of Theorem `th:star-rtd` (`main.tex:533-555`):
$\mathrm{RTD}(\mathcal{C}_{\mathrm{star}}(G)) \le \Delta(G) + 1$. -/
theorem rtd_starConcepts_le_maxDegree_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    rtd (starConcepts G) ≤ G.maxDegree + 1 := by
  let r : Finset V → Finset V → Prop := fun a b ↦ b ⊂ a
  have hr : IsPreferenceRel (starConcepts G) r :=
    ⟨fun c _ h ↦ h.ne rfl, fun _ _ _ _ _ _ hab hbc ↦ hbc.trans hab⟩
  have hpb : IsPBTeacher (starConcepts G) (fun C ↦ C) r := by
    refine ⟨hr, fun c _ c' _ hne hnr ↦ ?_⟩
    have hnsub : ¬ c ⊆ c' := fun hsub ↦ hnr (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩)
    obtain ⟨x, hxc, hxc'⟩ := Finset.not_subset.1 hnsub
    exact ⟨x, hxc, by simp [hxc, hxc']⟩
  refine rtd_le_of_isPBTeacher hpb fun C hC ↦ ?_
  obtain ⟨x, _, hCx⟩ := mem_starConcepts.1 hC
  have h1 : C.card ≤ (closedNeighborhood G x).card := Finset.card_le_card hCx
  have h2 : (closedNeighborhood G x).card = G.degree x + 1 := card_closedNeighborhood G x
  have h3 : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
  omega

end StarBounds

section StarExactAndRTD

variable {V : Type*} [Fintype V]

/-- The set $V_{\max} = \{x \in V : \deg_G(x) = \Delta(G)\}$ of maximum-degree vertices of `G`
(`main.tex:557`). -/
def maxDegreeVerts (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun x ↦ G.degree x = G.maxDegree

theorem mem_maxDegreeVerts {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} :
    x ∈ maxDegreeVerts G ↔ G.degree x = G.maxDegree := by
  simp [maxDegreeVerts]

/-- The closed-neighborhood equivalence class $V_i$ of a maximum-degree vertex `x`
(`main.tex:558-566`). -/
noncomputable def maxDegreeClass (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V := by
  classical
  exact (maxDegreeVerts G).filter fun y ↦ closedNeighborhood G y = closedNeighborhood G x

theorem mem_maxDegreeClass {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} :
    y ∈ maxDegreeClass G x ↔
      G.degree y = G.maxDegree ∧ closedNeighborhood G y = closedNeighborhood G x := by
  classical
  simp [maxDegreeClass, mem_maxDegreeVerts]

/-- The complement $V'_i = N_i \setminus V_i$ of the equivalence class of `x` inside its closed
neighborhood (`main.tex:568`). -/
noncomputable def maxDegreeComplement (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Finset V := by
  classical
  exact closedNeighborhood G x \ maxDegreeClass G x

theorem mem_maxDegreeComplement {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} :
    y ∈ maxDegreeComplement G x ↔ y ∈ closedNeighborhood G x ∧ y ∉ maxDegreeClass G x := by
  classical
  simp [maxDegreeComplement]

theorem maxDegreeClass_subset_closedNeighborhood {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} :
    maxDegreeClass G x ⊆ closedNeighborhood G x := by
  intro y hy
  rw [← (mem_maxDegreeClass.1 hy).2]
  exact self_mem_closedNeighborhood G y

/-- Observation (`main.tex:575`): the vertices in each equivalence class $V_i$ form a clique in
`G`. -/
theorem isClique_maxDegreeClass {G : SimpleGraph V} [DecidableRel G.Adj] (x : V) :
    G.IsClique (maxDegreeClass G x : Set V) := by
  intro y hy z hz hyz
  have hNy : closedNeighborhood G y = closedNeighborhood G x :=
    (mem_maxDegreeClass.1 (Finset.mem_coe.1 hy)).2
  have hNz : closedNeighborhood G z = closedNeighborhood G x :=
    (mem_maxDegreeClass.1 (Finset.mem_coe.1 hz)).2
  have hzmem : z ∈ closedNeighborhood G y := by
    rw [hNy, ← hNz]
    exact self_mem_closedNeighborhood G z
  rcases mem_closedNeighborhood.1 hzmem with rfl | hadj
  · exact (hyz rfl).elim
  · exact hadj

/-- Footnote observation (`main.tex:577-585`): for `x ∈ maxDegreeVerts G`, Condition (`eq:big-vcd`)
$V'_i \subseteq N_G(v)$ holds for every $v \in V_i$ and fails for every $v \in V'_i$. -/
theorem maxDegreeComplement_subset_closedNeighborhood_of_mem_class {G : SimpleGraph V}
    [DecidableRel G.Adj] {x v : V} (hv : v ∈ maxDegreeClass G x) :
    maxDegreeComplement G x ⊆ closedNeighborhood G v := by
  rw [(mem_maxDegreeClass.1 hv).2]
  intro y hy
  exact (mem_maxDegreeComplement.1 hy).1

/-- Footnote observation (`main.tex:581-585`): if `v ∈ closedNeighborhood G x` satisfies
$V'_i \subseteq N_G(v)$, then `v ∈ maxDegreeClass G x` (hence $v \notin V'_i$). -/
theorem mem_maxDegreeClass_of_mem_closedNeighborhood_of_complement_subset {G : SimpleGraph V}
    [DecidableRel G.Adj] {x v : V} (hx : x ∈ maxDegreeVerts G)
    (hv : v ∈ closedNeighborhood G x) (hsub : maxDegreeComplement G x ⊆ closedNeighborhood G v) :
    v ∈ maxDegreeClass G x := by
  have hNsub : closedNeighborhood G x ⊆ closedNeighborhood G v := by
    intro w hw
    by_cases hwc : w ∈ maxDegreeClass G x
    · have hvNw : v ∈ closedNeighborhood G w := by
        rw [(mem_maxDegreeClass.1 hwc).2]
        exact hv
      rcases mem_closedNeighborhood.1 hvNw with rfl | hadj
      · exact self_mem_closedNeighborhood G v
      · exact mem_closedNeighborhood.2 (Or.inr hadj.symm)
    · exact hsub (mem_maxDegreeComplement.2 ⟨hw, hwc⟩)
  have hcard_x : (closedNeighborhood G x).card = G.maxDegree + 1 := by
    rw [card_closedNeighborhood, mem_maxDegreeVerts.1 hx]
  have hcard_v : (closedNeighborhood G v).card = G.degree v + 1 := card_closedNeighborhood G v
  have hle : (closedNeighborhood G v).card ≤ (closedNeighborhood G x).card := by
    have := G.degree_le_maxDegree v
    omega
  have hEq : closedNeighborhood G x = closedNeighborhood G v :=
    Finset.eq_of_subset_of_card_le hNsub hle
  have hdeg : G.degree v = G.maxDegree := by
    have := congrArg Finset.card hEq
    omega
  exact mem_maxDegreeClass.2 ⟨hdeg, hEq.symm⟩

/-- Theorem `th:star-vcd-exact` (`main.tex:588-622`):
$\mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G)) = \Delta(G) + 1$ iff there exists a maximum-degree
vertex `x` and a vertex $v \notin N_G(x)$ satisfying $V'_i \subseteq N_G(v)$ (`eq:big-vcd`). -/
theorem vcDim_starConcepts_eq_maxDegree_add_one_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (starConcepts G).vcDim = G.maxDegree + 1 ↔
      ∃ x ∈ maxDegreeVerts G, ∃ v : V,
        v ∉ closedNeighborhood G x ∧ maxDegreeComplement G x ⊆ closedNeighborhood G v := by
  constructor
  · intro hvcd
    have hne : (starConcepts G).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hvcd
      have h0 : (∅ : Finset (Finset V)).vcDim = 0 := by
        refine Nat.eq_zero_of_le_zero ((vcDim_le_iff).2 fun s hs ↦ ?_)
        obtain ⟨c, hc, _⟩ := hs.exists_superset
        exact (Finset.notMem_empty c hc).elim
      omega
    obtain ⟨S, hS, hScard⟩ := exists_shatters_card_eq_vcDim hne
    rw [hvcd] at hScard
    obtain ⟨C, hC, hSC⟩ := hS.exists_superset
    obtain ⟨x, _, hCx⟩ := mem_starConcepts.1 hC
    have hSN : S ⊆ closedNeighborhood G x := hSC.trans hCx
    have hNcard : (closedNeighborhood G x).card = G.degree x + 1 := card_closedNeighborhood G x
    have hdeg_le : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
    have hle_card : (closedNeighborhood G x).card ≤ S.card := by omega
    have hSeqN : S = closedNeighborhood G x := Finset.eq_of_subset_of_card_le hSN hle_card
    have hx_max : x ∈ maxDegreeVerts G := by
      rw [mem_maxDegreeVerts]
      have := congrArg Finset.card hSeqN
      omega
    have hcomp_sub : maxDegreeComplement G x ⊆ S := by
      rw [hSeqN]
      intro y hy
      exact (mem_maxDegreeComplement.1 hy).1
    obtain ⟨C', hC', hSC'⟩ := hS hcomp_sub
    obtain ⟨v, hvC', hC'v⟩ := mem_starConcepts.1 hC'
    have hcomp_sub_v : maxDegreeComplement G x ⊆ closedNeighborhood G v := by
      intro y hy
      have hySC' : y ∈ S ∩ C' := hSC'.symm ▸ hy
      exact hC'v (Finset.mem_inter.1 hySC').2
    have hv_not_N : v ∉ closedNeighborhood G x := by
      intro hvN
      have hv_class : v ∈ maxDegreeClass G x :=
        mem_maxDegreeClass_of_mem_closedNeighborhood_of_complement_subset hx_max hvN hcomp_sub_v
      have hv_inter : v ∈ S ∩ C' := Finset.mem_inter.2 ⟨hSeqN.symm ▸ hvN, hvC'⟩
      rw [hSC'] at hv_inter
      exact (mem_maxDegreeComplement.1 hv_inter).2 hv_class
    exact ⟨x, hx_max, v, hv_not_N, hcomp_sub_v⟩
  · rintro ⟨x, hx, v, hvN, hsub⟩
    apply le_antisymm (vcDim_starConcepts_le_maxDegree_add_one G)
    have hshat : (starConcepts G).Shatters (closedNeighborhood G x) := by
      intro S hS
      by_cases hex : ∃ y ∈ S, y ∈ maxDegreeClass G x
      · obtain ⟨y, hyS, hyc⟩ := hex
        refine ⟨S, mem_starConcepts.2 ⟨y, hyS, ?_⟩, Finset.inter_eq_right.2 hS⟩
        rw [(mem_maxDegreeClass.1 hyc).2]
        exact hS
      · push Not at hex
        have hScomp : S ⊆ maxDegreeComplement G x := fun y hyS ↦
          mem_maxDegreeComplement.2 ⟨hS hyS, hex y hyS⟩
        have hSv : S ⊆ closedNeighborhood G v := hScomp.trans hsub
        refine ⟨insert v S, mem_starConcepts.2 ⟨v, Finset.mem_insert_self v S, ?_⟩, ?_⟩
        · exact Finset.insert_subset (self_mem_closedNeighborhood G v) hSv
        · ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hyN, rfl | hyS⟩
            · exact (hvN hyN).elim
            · exact hyS
          · intro hyS
            exact ⟨hS hyS, Or.inr hyS⟩
    have hcard : (closedNeighborhood G x).card = G.maxDegree + 1 := by
      rw [card_closedNeighborhood, mem_maxDegreeVerts.1 hx]
    simpa [hcard] using hshat.card_le_vcDim

/-- Theorem `th:star-rtd-vcd` (`main.tex:624-666`): for every finite graph `G`,
$\mathrm{RTD}(\mathcal{C}_{\mathrm{star}}(G)) \le
\mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G))$. -/
theorem rtd_starConcepts_le_vcDim_starConcepts [DecidableEq V] (G : SimpleGraph V) :
    rtd (starConcepts G) ≤ (starConcepts G).vcDim := by
  classical
  have hvc_le := vcDim_starConcepts_le_maxDegree_add_one G
  have hvc_ge := maxDegree_le_vcDim_starConcepts G
  have hrtd_le := rtd_starConcepts_le_maxDegree_add_one G
  by_cases hvcd : (starConcepts G).vcDim = G.maxDegree + 1
  · omega
  · have hvcd_eq : (starConcepts G).vcDim = G.maxDegree := by omega
    rw [hvcd_eq]
    have hno : ∀ x ∈ maxDegreeVerts G, ∀ v : V,
        maxDegreeComplement G x ⊆ closedNeighborhood G v → v ∈ closedNeighborhood G x := by
      intro x hx v hsub
      by_contra hvN
      exact hvcd ((vcDim_starConcepts_eq_maxDegree_add_one_iff G).2 ⟨x, hx, v, hvN, hsub⟩)
    have honly : ∀ x ∈ maxDegreeVerts G, ∀ v : V,
        maxDegreeComplement G x ⊆ closedNeighborhood G v → v ∈ maxDegreeClass G x :=
      fun x hx v hsub ↦
        mem_maxDegreeClass_of_mem_closedNeighborhood_of_complement_subset hx (hno x hx v hsub) hsub
    let IsSpecial : Finset V → Prop := fun C ↦
      ∃ x ∈ maxDegreeVerts G, maxDegreeComplement G x ⊆ C
    have hspec_prop : ∀ {C x}, C ∈ starConcepts G → x ∈ maxDegreeVerts G →
        maxDegreeComplement G x ⊆ C →
        C ⊆ closedNeighborhood G x ∧ (C ∩ maxDegreeClass G x).Nonempty := by
      intro C x hC hx hcomp
      obtain ⟨v, hvC, hCv⟩ := mem_starConcepts.1 hC
      have hv_class : v ∈ maxDegreeClass G x := honly x hx v (hcomp.trans hCv)
      refine ⟨?_, ⟨v, Finset.mem_inter.2 ⟨hvC, hv_class⟩⟩⟩
      rw [← (mem_maxDegreeClass.1 hv_class).2]
      exact hCv
    let r : Finset V → Finset V → Prop := fun a b ↦
      (IsSpecial a ∧ ¬ IsSpecial b) ∨
      (¬ IsSpecial a ∧ ¬ IsSpecial b ∧ b ⊂ a) ∨
      (IsSpecial a ∧ IsSpecial b ∧ a ⊂ b)
    have hr : IsPreferenceRel (starConcepts G) r := by
      refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
      · rcases hrc with ⟨hs, hns⟩ | ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
        · exact hns hs
        · exact hlt.ne rfl
        · exact hlt.ne rfl
      · rcases hab with ⟨ha, hnb⟩ | ⟨hna, hnb, hba⟩ | ⟨ha, hb, hab'⟩
        · rcases hbc with ⟨hb, _⟩ | ⟨_, hnc, _⟩ | ⟨hb, _, _⟩
          · exact (hnb hb).elim
          · exact Or.inl ⟨ha, hnc⟩
          · exact (hnb hb).elim
        · rcases hbc with ⟨hb, _⟩ | ⟨_, hnc, hcb⟩ | ⟨hb, _, _⟩
          · exact (hnb hb).elim
          · exact Or.inr (Or.inl ⟨hna, hnc, hcb.trans hba⟩)
          · exact (hnb hb).elim
        · rcases hbc with ⟨_, hnc⟩ | ⟨hnb, _, _⟩ | ⟨_, hc, hbc'⟩
          · exact Or.inl ⟨ha, hnc⟩
          · exact (hnb hb).elim
          · exact Or.inr (Or.inr ⟨ha, hc, hab'.trans hbc'⟩)
    let T : Finset V → Finset V := fun C ↦
      if h : IsSpecial C then
        let x := h.choose
        closedNeighborhood G x \ (C ∩ maxDegreeClass G x)
      else C
    have hpb : IsPBTeacher (starConcepts G) T r := by
      refine ⟨hr, fun C hC C' hC' hne hnr ↦ ?_⟩
      by_cases hsp : IsSpecial C
      · set x := hsp.choose
        have hx : x ∈ maxDegreeVerts G := hsp.choose_spec.1
        have hcomp : maxDegreeComplement G x ⊆ C := hsp.choose_spec.2
        have hTC : T C = closedNeighborhood G x \ (C ∩ maxDegreeClass G x) := by
          simp only [T, hsp]
          rfl
        rw [hTC]
        by_contra hno_diff
        push Not at hno_diff
        have hcomp' : maxDegreeComplement G x ⊆ C' := by
          intro y hy
          have hyT : y ∈ closedNeighborhood G x \ (C ∩ maxDegreeClass G x) := by
            rw [Finset.mem_sdiff]
            exact ⟨(mem_maxDegreeComplement.1 hy).1,
              fun hmem ↦ (mem_maxDegreeComplement.1 hy).2 (Finset.mem_inter.1 hmem).2⟩
          exact (hno_diff y hyT).to_iff.mp (hcomp hy)
        have hsp' : IsSpecial C' := ⟨x, hx, hcomp'⟩
        have hC'subN : C' ⊆ closedNeighborhood G x := (hspec_prop hC' hx hcomp').1
        have hC'subC : C' ⊆ C := by
          intro y hyC'
          by_contra hyC
          have hyT : y ∈ closedNeighborhood G x \ (C ∩ maxDegreeClass G x) := by
            rw [Finset.mem_sdiff]
            exact ⟨hC'subN hyC', fun hmem ↦ hyC (Finset.mem_inter.1 hmem).1⟩
          exact hyC ((hno_diff y hyT).to_iff.mpr hyC')
        exact hnr (Or.inr (Or.inr ⟨hsp', hsp, Finset.ssubset_iff_subset_ne.2 ⟨hC'subC, hne⟩⟩))
      · have hTC : T C = C := by simp only [T, hsp, ↓reduceDIte]
        rw [hTC]
        by_contra hno_diff
        push Not at hno_diff
        have hCsubC' : C ⊆ C' := fun y hyC ↦ (hno_diff y hyC).to_iff.mp hyC
        by_cases hsp' : IsSpecial C'
        · exact hnr (Or.inl ⟨hsp', hsp⟩)
        · exact hnr (Or.inr (Or.inl ⟨hsp', hsp,
            Finset.ssubset_iff_subset_ne.2 ⟨hCsubC', hne.symm⟩⟩))
    refine rtd_le_of_isPBTeacher hpb fun C hC ↦ ?_
    by_cases hsp : IsSpecial C
    · set x := hsp.choose
      have hx : x ∈ maxDegreeVerts G := hsp.choose_spec.1
      have hcomp : maxDegreeComplement G x ⊆ C := hsp.choose_spec.2
      have hTC : T C = closedNeighborhood G x \ (C ∩ maxDegreeClass G x) := by
        simp only [T, hsp]
        rfl
      rw [hTC]
      obtain ⟨v, hv⟩ := (hspec_prop hC hx hcomp).2
      have hvN : v ∈ closedNeighborhood G x :=
        maxDegreeClass_subset_closedNeighborhood (Finset.mem_inter.1 hv).2
      have hssub : closedNeighborhood G x \ (C ∩ maxDegreeClass G x) ⊂ closedNeighborhood G x :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun heq ↦
          (Finset.mem_sdiff.1 (heq.symm ▸ hvN)).2 hv⟩
      have hlt := Finset.card_lt_card hssub
      have hNcard : (closedNeighborhood G x).card = G.maxDegree + 1 := by
        rw [card_closedNeighborhood, mem_maxDegreeVerts.1 hx]
      omega
    · have hTC : T C = C := by simp only [T, hsp, ↓reduceDIte]
      rw [hTC]
      obtain ⟨x, _, hCx⟩ := mem_starConcepts.1 hC
      by_cases hx : x ∈ maxDegreeVerts G
      · have hnot_comp : ¬ maxDegreeComplement G x ⊆ C := fun hsub ↦ hsp ⟨x, hx, hsub⟩
        obtain ⟨y, hycomp, hyC⟩ := Finset.not_subset.1 hnot_comp
        have hssub : C ⊂ closedNeighborhood G x :=
          Finset.ssubset_iff_subset_ne.2 ⟨hCx, fun heq ↦
            hyC (heq.symm ▸ (mem_maxDegreeComplement.1 hycomp).1)⟩
        have hlt := Finset.card_lt_card hssub
        have hNcard : (closedNeighborhood G x).card = G.maxDegree + 1 := by
          rw [card_closedNeighborhood, mem_maxDegreeVerts.1 hx]
        omega
      · have hdeg_lt : G.degree x < G.maxDegree :=
          lt_of_le_of_ne (G.degree_le_maxDegree x) (by simpa [mem_maxDegreeVerts] using hx)
        have h1 : C.card ≤ (closedNeighborhood G x).card := Finset.card_le_card hCx
        have h2 : (closedNeighborhood G x).card = G.degree x + 1 := card_closedNeighborhood G x
        omega

/-- Combined inequality chain Eq. (`eq:star`, `main.tex:670-673`):
$\Delta(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{star}}(G)) \le
\mathrm{VCD}(\mathcal{C}_{\mathrm{star}}(G)) \le \Delta(G) + 1$. -/
theorem starConcepts_chain [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ rtd (starConcepts G) ∧
    rtd (starConcepts G) ≤ (starConcepts G).vcDim ∧
    (starConcepts G).vcDim ≤ G.maxDegree + 1 :=
  ⟨maxDegree_le_rtd_starConcepts G, rtd_starConcepts_le_vcDim_starConcepts G,
    vcDim_starConcepts_le_maxDegree_add_one G⟩

end StarExactAndRTD

section StarExamples

/-- Example `ex:star` (`main.tex:685-689`): for the complete graph $K_n$,
$\mathcal{C}_{\mathrm{star}}(K_n) = 2^{[n]} \setminus \{\emptyset\}$. -/
theorem starConcepts_top (n : ℕ) :
    starConcepts (⊤ : SimpleGraph (Fin n)) = (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
  ext C
  rw [mem_starConcepts, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]
  constructor
  · rintro ⟨x, hxC, _⟩
    exact Finset.Nonempty.ne_empty ⟨x, hxC⟩
  · intro hne
    obtain ⟨x, hxC⟩ := Finset.nonempty_iff_ne_empty.2 hne
    refine ⟨x, hxC, fun y _ ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx
      exact self_mem_closedNeighborhood _ y
    · exact mem_closedNeighborhood.2 (Or.inr (by simp [Ne.symm hyx]))

/-- Example `ex:star` (`main.tex:685-689`): the $(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple
of $K_n$ equals $(n - 1, n - 1, n - 1)$. -/
theorem starTriple_completeGraph (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 ∧
    rtd (starConcepts (⊤ : SimpleGraph (Fin n))) = n - 1 ∧
    (starConcepts (⊤ : SimpleGraph (Fin n))).vcDim = n - 1 := by
  have hmax : (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 := by
    simp
  have hvcd_ne : (starConcepts (⊤ : SimpleGraph (Fin n))).vcDim ≠
      (⊤ : SimpleGraph (Fin n)).maxDegree + 1 := by
    intro h
    rw [vcDim_starConcepts_eq_maxDegree_add_one_iff] at h
    rcases h with ⟨x, _, v, hvN, _⟩
    apply hvN
    by_cases hvx : v = x
    · subst hvx
      exact self_mem_closedNeighborhood _ v
    · exact mem_closedNeighborhood.2 (Or.inr (by simp [Ne.symm hvx]))
  have hchain := starConcepts_chain (⊤ : SimpleGraph (Fin n))
  omega

/-- Disproof of the $n = 2$ boundary case of Example `ex:star` (`main.tex:690-695`): the path
graph $P_2$ on $2$ vertices has $(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple $(1, 1, 1)$ rather
than $(2, 2, 2)$. -/
theorem starTriple_pathGraph_two :
    (SimpleGraph.pathGraph 2).maxDegree = 1 ∧
    rtd (starConcepts (SimpleGraph.pathGraph 2)) = 1 ∧
    (starConcepts (SimpleGraph.pathGraph 2)).vcDim = 1 := by
  have hEq : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := SimpleGraph.pathGraph_two_eq_top
  simpa [hEq] using starTriple_completeGraph 2

/-- Repaired Example `ex:star` (`main.tex:690-695`): for every $n \ge 3$, the path graph $P_n$ on
$n$ vertices has $(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 2, 2)$. -/
theorem starTriple_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).maxDegree = 2 ∧
    rtd (starConcepts (SimpleGraph.pathGraph n)) = 2 ∧
    (starConcepts (SimpleGraph.pathGraph n)).vcDim = 2 := by
  have hdeg_le : ∀ v : Fin n, (SimpleGraph.pathGraph n).degree v ≤ 2 := by
    intro v
    rw [← card_openNeighborhood]
    have hsub : openNeighborhood (SimpleGraph.pathGraph n) v ⊆
        (Finset.univ : Finset (Fin n)).filter
          (fun w ↦ w.val = v.val + 1 ∨ v.val = w.val + 1) := by
      intro w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hadj := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 hw)
      omega
    have hcard_le : ((Finset.univ : Finset (Fin n)).filter
        (fun w ↦ w.val = v.val + 1 ∨ v.val = w.val + 1)).card ≤ 2 := by
      have hsub2 : (Finset.univ : Finset (Fin n)).filter
          (fun w ↦ w.val = v.val + 1 ∨ v.val = w.val + 1) ⊆
          ((Finset.univ : Finset (Fin n)).filter (fun w ↦ w.val = v.val + 1)) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun w ↦ v.val = w.val + 1)) := by
        intro w hw
        rcases (Finset.mem_filter.1 hw).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
      have hc1 : ((Finset.univ : Finset (Fin n)).filter (fun w ↦ w.val = v.val + 1)).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb ↦
          Fin.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
      have hc2 : ((Finset.univ : Finset (Fin n)).filter (fun w ↦ v.val = w.val + 1)).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb ↦ by
          have ha' := (Finset.mem_filter.1 ha).2
          have hb' := (Finset.mem_filter.1 hb).2
          exact Fin.ext (by omega)
      exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
    exact (Finset.card_le_card hsub).trans hcard_le
  have hdeg1 : (SimpleGraph.pathGraph n).degree ⟨1, by omega⟩ = 2 := by
    apply le_antisymm (hdeg_le ⟨1, by omega⟩)
    rw [← card_openNeighborhood]
    have hpair : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ⊆
        openNeighborhood (SimpleGraph.pathGraph n) ⟨1, by omega⟩ := by
      intro w hw
      rw [mem_openNeighborhood, SimpleGraph.pathGraph_adj]
      rcases Finset.mem_insert.1 hw with rfl | hw2
      · right; rfl
      · rw [Finset.mem_singleton.1 hw2]; left; rfl
    have hcard2 : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)
    exact hcard2 ▸ Finset.card_le_card hpair
  have hmax : (SimpleGraph.pathGraph n).maxDegree = 2 := by
    apply le_antisymm
    · exact (SimpleGraph.pathGraph n).maxDegree_le_of_forall_degree_le 2 hdeg_le
    · exact hdeg1 ▸ (SimpleGraph.pathGraph n).degree_le_maxDegree ⟨1, by omega⟩
  have hvcd_ne : (starConcepts (SimpleGraph.pathGraph n)).vcDim ≠
      (SimpleGraph.pathGraph n).maxDegree + 1 := by
    intro h
    rw [vcDim_starConcepts_eq_maxDegree_add_one_iff] at h
    rcases h with ⟨x, hx, v, hvN, hsub⟩
    have hxdeg : (SimpleGraph.pathGraph n).degree x = 2 := by
      rw [mem_maxDegreeVerts.1 hx, hmax]
    have hx_pos : 0 < x.val := by
      by_contra h0
      have hx0 : x.val = 0 := by omega
      have hle1 : (openNeighborhood (SimpleGraph.pathGraph n) x).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
        have ha' := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 ha)
        have hb' := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 hb)
        exact Fin.ext (by omega)
      rw [card_openNeighborhood] at hle1
      omega
    have hx_lt : x.val + 1 < n := by
      by_contra hlt
      have hxe : x.val = n - 1 := by omega
      have hle1 : (openNeighborhood (SimpleGraph.pathGraph n) x).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
        have ha' := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 ha)
        have hb' := SimpleGraph.pathGraph_adj.1 (mem_openNeighborhood.1 hb)
        exact Fin.ext (by omega)
      rw [card_openNeighborhood] at hle1
      omega
    let xL : Fin n := ⟨x.val - 1, by omega⟩
    let xR : Fin n := ⟨x.val + 1, hx_lt⟩
    have hxL_adj : (SimpleGraph.pathGraph n).Adj x xL :=
      SimpleGraph.pathGraph_adj.2 (Or.inr (by dsimp [xL]; omega))
    have hxR_adj : (SimpleGraph.pathGraph n).Adj x xR :=
      SimpleGraph.pathGraph_adj.2 (Or.inl rfl)
    have hxL_not_class : xL ∉ maxDegreeClass (SimpleGraph.pathGraph n) x := by
      intro hcl
      have hxR_in : xR ∈ closedNeighborhood (SimpleGraph.pathGraph n) xL := by
        rw [(mem_maxDegreeClass.1 hcl).2]
        exact mem_closedNeighborhood.2 (Or.inr hxR_adj)
      rcases mem_closedNeighborhood.1 hxR_in with hEq | hadj
      · have := congrArg Fin.val hEq; dsimp [xL, xR] at this; omega
      · have := SimpleGraph.pathGraph_adj.1 hadj; dsimp [xL, xR] at this; omega
    have hxR_not_class : xR ∉ maxDegreeClass (SimpleGraph.pathGraph n) x := by
      intro hcl
      have hxL_in : xL ∈ closedNeighborhood (SimpleGraph.pathGraph n) xR := by
        rw [(mem_maxDegreeClass.1 hcl).2]
        exact mem_closedNeighborhood.2 (Or.inr hxL_adj)
      rcases mem_closedNeighborhood.1 hxL_in with hEq | hadj
      · have := congrArg Fin.val hEq; dsimp [xL, xR] at this; omega
      · have := SimpleGraph.pathGraph_adj.1 hadj; dsimp [xL, xR] at this; omega
    have hv_xL : xL ∈ closedNeighborhood (SimpleGraph.pathGraph n) v :=
      hsub (mem_maxDegreeComplement.2 ⟨mem_closedNeighborhood.2 (Or.inr hxL_adj), hxL_not_class⟩)
    have hv_xR : xR ∈ closedNeighborhood (SimpleGraph.pathGraph n) v :=
      hsub (mem_maxDegreeComplement.2 ⟨mem_closedNeighborhood.2 (Or.inr hxR_adj), hxR_not_class⟩)
    have hvxL_ne : xL ≠ v := fun h ↦
      hvN (h ▸ mem_closedNeighborhood.2 (Or.inr hxL_adj))
    have hvxR_ne : xR ≠ v := fun h ↦
      hvN (h ▸ mem_closedNeighborhood.2 (Or.inr hxR_adj))
    have hadjL := (mem_closedNeighborhood.1 hv_xL).resolve_left hvxL_ne
    have hadjR := (mem_closedNeighborhood.1 hv_xR).resolve_left hvxR_ne
    have hL := SimpleGraph.pathGraph_adj.1 hadjL
    have hR := SimpleGraph.pathGraph_adj.1 hadjR
    have hvx : v = x := Fin.ext (by dsimp [xL, xR] at hL hR; omega)
    rw [hvx] at hvN
    exact hvN (self_mem_closedNeighborhood _ x)
  have hchain := starConcepts_chain (SimpleGraph.pathGraph n)
  omega

/-- Helper: every vertex of `SimpleGraph.cycleGraph n` (`3 ≤ n`) has degree `2`. -/
private theorem degree_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).degree v = 2 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [← card_openNeighborhood]
  have hEq : openNeighborhood (SimpleGraph.cycleGraph n) v = {v + 1, v - 1} := by
    ext w
    rw [mem_openNeighborhood, Finset.mem_insert, Finset.mem_singleton]
    have hn2 : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rcases hn2 with ⟨k, rfl⟩
    rw [SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · right
        calc w = v - (v - w) := by abel
          _ = v - 1 := by rw [h]
      · left
        calc w = v + (w - v) := by abel
          _ = v + 1 := by rw [h]
    · rintro (rfl | rfl)
      · right; abel
      · left; abel
  rw [hEq]
  refine Finset.card_pair ?_
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have hsub : (v + 1) - (v - 1) = 0 := sub_eq_zero.2 h
    have habel : (v + 1) - (v - 1) = (1 : Fin n) + 1 := by abel
    exact habel.symm.trans hsub
  have hval : ((1 : Fin n) + 1).val = (0 : Fin n).val := congrArg Fin.val h2
  have h1val : (1 : Fin n).val = 1 := by
    have : (1 : Fin n).val = 1 % n := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have h0val : (0 : Fin n).val = 0 := rfl
  rw [Fin.val_add, h1val, h0val, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Example `ex:star` (`main.tex:696-703`): the 4-cycle $C_4$ has
$\mathcal{C}_{\mathrm{star}}(C_4) = 2^{\mathrm{Fin}\, 4} \setminus
\{\emptyset, \{0, 2\}, \{1, 3\}, \mathrm{univ}\}$, cardinality $12$, and
$(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 3, 3)$. -/
theorem starTriple_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).maxDegree = 2 ∧
    rtd (starConcepts (SimpleGraph.cycleGraph 4)) = 3 ∧
    (starConcepts (SimpleGraph.cycleGraph 4)).vcDim = 3 := by
  have hmax : (SimpleGraph.cycleGraph 4).maxDegree = 2 := by
    apply le_antisymm
    · exact (SimpleGraph.cycleGraph 4).maxDegree_le_of_forall_degree_le 2
        fun v ↦ (degree_cycleGraph (by omega) v).le
    · exact (degree_cycleGraph (n := 4) (by omega) 0) ▸
        (SimpleGraph.cycleGraph 4).degree_le_maxDegree 0
  have hstar_eq : starConcepts (SimpleGraph.cycleGraph 4) =
      (Finset.univ : Finset (Finset (Fin 4))) \
        ({∅, ({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4)), Finset.univ} :
          Finset (Finset (Fin 4))) := by
    ext C
    rw [mem_starConcepts, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hN : ∀ x : Fin 4, closedNeighborhood (SimpleGraph.cycleGraph 4) x =
        (Finset.univ : Finset (Fin 4)).erase (x + 2) := by
      intro x
      ext y
      rw [mem_closedNeighborhood, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true, SimpleGraph.cycleGraph_adj]
      fin_cases x <;> fin_cases y <;> decide
    constructor
    · rintro ⟨x, hxC, hCx⟩
      rw [hN x] at hCx
      have hnot : x + 2 ∉ C := fun h ↦ (Finset.mem_erase.1 (hCx h)).1 rfl
      refine ⟨Finset.Nonempty.ne_empty ⟨x, hxC⟩, ?_, ?_, ?_⟩
      · intro hEq
        subst hEq
        fin_cases x <;> simp at hxC hnot
      · intro hEq
        subst hEq
        fin_cases x <;> simp at hxC hnot
      · intro hEq
        subst hEq
        exact hnot (Finset.mem_univ _)
    · rintro ⟨hne, hne02, hne13, hneU⟩
      have hnotU : ∃ z : Fin 4, z ∉ C := by
        by_contra hall
        push Not at hall
        exact hneU (Finset.eq_univ_iff_forall.2 hall)
      obtain ⟨z, hzC⟩ := hnotU
      by_cases hmem : z + 2 ∈ C
      · refine ⟨z + 2, hmem, ?_⟩
        rw [hN (z + 2)]
        have hz22 : z + 2 + 2 = z := by fin_cases z <;> decide
        rw [hz22]
        intro y hy
        exact Finset.mem_erase.2 ⟨fun hyz ↦ hzC (hyz ▸ hy), Finset.mem_univ y⟩
      · have hother : ∃ w : Fin 4, w ∈ C ∧ w + 2 ∉ C := by
          obtain ⟨w, hwC⟩ := Finset.nonempty_iff_ne_empty.2 hne
          by_cases hw2 : w + 2 ∈ C
          · exfalso
            have hsub : C ⊆ {w, w + 2} := by
              intro y hy
              fin_cases z <;> fin_cases w <;> fin_cases y <;> simp_all
            have hsup : {w, w + 2} ⊆ C :=
              Finset.insert_subset hwC (Finset.singleton_subset_iff.2 hw2)
            have hCeq : C = {w, w + 2} := Finset.Subset.antisymm hsub hsup
            fin_cases w
            · exact hne02 hCeq
            · exact hne13 hCeq
            · apply hne02; rw [hCeq]; ext y; fin_cases y <;> decide
            · apply hne13; rw [hCeq]; ext y; fin_cases y <;> decide
          · exact ⟨w, hwC, hw2⟩
        obtain ⟨w, hwC, hw2⟩ := hother
        refine ⟨w, hwC, ?_⟩
        rw [hN w]
        intro y hy
        exact Finset.mem_erase.2 ⟨fun hyw ↦ hw2 (hyw ▸ hy), Finset.mem_univ y⟩
  have hcard : (starConcepts (SimpleGraph.cycleGraph 4)).card = 12 := by
    rw [hstar_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have h4 : ({∅, ({0, 2} : Finset (Fin 4)), ({1, 3} : Finset (Fin 4)), Finset.univ} :
        Finset (Finset (Fin 4))).card = 4 := by decide
    rw [h4]
    simp
  have hsum : ∑ i ∈ Finset.Iic 2, (Fintype.card (Fin 4)).choose i = 11 := by decide
  have hgt : 2 < rtd (starConcepts (SimpleGraph.cycleGraph 4)) :=
    lt_rtd_of_sum_choose_lt_card (by omega)
  have hchain := starConcepts_chain (SimpleGraph.cycleGraph 4)
  omega

/-- Example `ex:star` (`main.tex:704-708`): for every $n \ge 5$, the cycle $C_n$ has
$(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple $(2, 2, 2)$. -/
theorem starTriple_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    (SimpleGraph.cycleGraph n).maxDegree = 2 ∧
    rtd (starConcepts (SimpleGraph.cycleGraph n)) = 2 ∧
    (starConcepts (SimpleGraph.cycleGraph n)).vcDim = 2 := by
  let _ : NeZero n := ⟨by omega⟩
  have hmax : (SimpleGraph.cycleGraph n).maxDegree = 2 := by
    apply le_antisymm
    · exact (SimpleGraph.cycleGraph n).maxDegree_le_of_forall_degree_le 2
        fun v ↦ (degree_cycleGraph (by omega) v).le
    · exact (degree_cycleGraph (n := n) (by omega) 0) ▸
        (SimpleGraph.cycleGraph n).degree_le_maxDegree 0
  have hn2 : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rcases hn2 with ⟨k, rfl⟩
  have hvcd_ne : (starConcepts (SimpleGraph.cycleGraph (k + 2))).vcDim ≠
      (SimpleGraph.cycleGraph (k + 2)).maxDegree + 1 := by
    intro h
    rw [vcDim_starConcepts_eq_maxDegree_add_one_iff] at h
    rcases h with ⟨x, _, v, hvN, hsub⟩
    have hadj_add : (SimpleGraph.cycleGraph (k + 2)).Adj x (x + 1) := by
      rw [SimpleGraph.cycleGraph_adj]; right; abel
    have hadj_sub : (SimpleGraph.cycleGraph (k + 2)).Adj x (x - 1) := by
      rw [SimpleGraph.cycleGraph_adj]; left; abel
    have h1val : (1 : Fin (k + 2)).val = 1 := by
      have : (1 : Fin (k + 2)).val = 1 % (k + 2) := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h0val : (0 : Fin (k + 2)).val = 0 := rfl
    have h2val : ((1 : Fin (k + 2)) + 1).val = 2 := by
      rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
    have h3val : ((1 : Fin (k + 2)) + 1 + 1).val = 3 := by
      rw [Fin.val_add, h2val, h1val]; exact Nat.mod_eq_of_lt (by omega)
    have h4val : ((1 : Fin (k + 2)) + 1 + 1 + 1).val = 4 := by
      rw [Fin.val_add, h3val, h1val]; exact Nat.mod_eq_of_lt (by omega)
    have hneq_1 : (1 : Fin (k + 2)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; omega
    have hneq_2 : (1 : Fin (k + 2)) + 1 ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; omega
    have hneq_3 : (1 : Fin (k + 2)) + 1 + 1 ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; omega
    have hneq_4 : (1 : Fin (k + 2)) + 1 + 1 + 1 ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; omega
    have hadd_not_cl : x + 1 ∉ maxDegreeClass (SimpleGraph.cycleGraph (k + 2)) x := by
      intro hcl
      have hmem : x - 1 ∈ closedNeighborhood (SimpleGraph.cycleGraph (k + 2)) (x + 1) := by
        rw [(mem_maxDegreeClass.1 hcl).2]
        exact mem_closedNeighborhood.2 (Or.inr hadj_sub)
      rcases mem_closedNeighborhood.1 hmem with hEq | hadj
      · apply hneq_2
        have h0 : (x + 1) - (x - 1) = 0 := sub_eq_zero.2 hEq.symm
        calc (1 : Fin (k + 2)) + 1 = (x + 1) - (x - 1) := by abel
          _ = 0 := h0
      · rw [SimpleGraph.cycleGraph_adj] at hadj
        rcases hadj with h1 | h1
        · apply hneq_1
          calc (1 : Fin (k + 2)) = ((x + 1) - (x - 1)) - 1 := by abel
            _ = 1 - 1 := by rw [h1]
            _ = 0 := sub_self 1
        · apply hneq_3
          have hsum : ((x + 1) - (x - 1)) + ((x - 1) - (x + 1)) = 0 := by abel
          rw [h1] at hsum
          calc (1 : Fin (k + 2)) + 1 + 1 = ((x + 1) - (x - 1)) + 1 := by abel
            _ = 0 := hsum
    have hsub_not_cl : x - 1 ∉ maxDegreeClass (SimpleGraph.cycleGraph (k + 2)) x := by
      intro hcl
      have hmem : x + 1 ∈ closedNeighborhood (SimpleGraph.cycleGraph (k + 2)) (x - 1) := by
        rw [(mem_maxDegreeClass.1 hcl).2]
        exact mem_closedNeighborhood.2 (Or.inr hadj_add)
      rcases mem_closedNeighborhood.1 hmem with hEq | hadj
      · apply hneq_2
        have h0 : (x + 1) - (x - 1) = 0 := sub_eq_zero.2 hEq
        calc (1 : Fin (k + 2)) + 1 = (x + 1) - (x - 1) := by abel
          _ = 0 := h0
      · rw [SimpleGraph.cycleGraph_adj] at hadj
        rcases hadj with h1 | h1
        · apply hneq_3
          have hsum : ((x + 1) - (x - 1)) + ((x - 1) - (x + 1)) = 0 := by abel
          rw [h1] at hsum
          calc (1 : Fin (k + 2)) + 1 + 1 = ((x + 1) - (x - 1)) + 1 := by abel
            _ = 0 := hsum
        · apply hneq_1
          calc (1 : Fin (k + 2)) = ((x + 1) - (x - 1)) - 1 := by abel
            _ = 1 - 1 := by rw [h1]
            _ = 0 := sub_self 1
    have hv_add : x + 1 ∈ closedNeighborhood (SimpleGraph.cycleGraph (k + 2)) v :=
      hsub (mem_maxDegreeComplement.2 ⟨mem_closedNeighborhood.2 (Or.inr hadj_add), hadd_not_cl⟩)
    have hv_sub : x - 1 ∈ closedNeighborhood (SimpleGraph.cycleGraph (k + 2)) v :=
      hsub (mem_maxDegreeComplement.2 ⟨mem_closedNeighborhood.2 (Or.inr hadj_sub), hsub_not_cl⟩)
    have hne_add : x + 1 ≠ v := fun h ↦
      hvN (h ▸ mem_closedNeighborhood.2 (Or.inr hadj_add))
    have hne_sub : x - 1 ≠ v := fun h ↦
      hvN (h ▸ mem_closedNeighborhood.2 (Or.inr hadj_sub))
    have hadj1 :=
      SimpleGraph.cycleGraph_adj.1 ((mem_closedNeighborhood.1 hv_add).resolve_left hne_add)
    have hadj2 :=
      SimpleGraph.cycleGraph_adj.1 ((mem_closedNeighborhood.1 hv_sub).resolve_left hne_sub)
    rcases hadj1 with h1 | h1 <;> rcases hadj2 with h2 | h2
    · apply hneq_2
      calc (1 : Fin (k + 2)) + 1 = (v - (x - 1)) - (v - (x + 1)) := by abel
        _ = 1 - 1 := by rw [h2, h1]
        _ = 0 := sub_self 1
    · apply hneq_4
      calc (1 : Fin (k + 2)) + 1 + 1 + 1 =
            (v - (x + 1)) + ((x - 1) - v) + ((x + 1) - (x - 1)) := by rw [h1, h2]; abel
        _ = 0 := by abel
    · have hvx : v = x := by
        calc v = (x + 1) - (x + 1 - v) := by abel
          _ = (x + 1) - 1 := by rw [h1]
          _ = x := by abel
      rw [hvx] at hvN
      exact hvN (self_mem_closedNeighborhood _ x)
    · apply hneq_2
      calc (1 : Fin (k + 2)) + 1 = (x + 1 - v) - (x - 1 - v) := by abel
        _ = 1 - 1 := by rw [h1, h2]
        _ = 0 := sub_self 1
  have hchain := starConcepts_chain (SimpleGraph.cycleGraph (k + 2))
  omega

/-- Adjacency predicate for the 5-vertex right-hand graph of Fig. 1 (`fig:star`,
`main.tex:757-771`), with vertices `0 = a, 1 = b, 2 = c, 3 = d, 4 = v` and edges
`ab, ac, ad, bc, bd, cv, dv`. -/
@[expose]
def figStarRight : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
    (u = 4 ∧ (v = 2 ∨ v = 3))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

instance instDecidableRelFigStarRight : DecidableRel figStarRight.Adj := fun u v ↦ by
  change Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
     (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
     (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
     (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
     (u = 4 ∧ (v = 2 ∨ v = 3)))
  infer_instance

private theorem degree_figStarRight (v : Fin 5) :
    figStarRight.degree v = if v = 4 then 2 else 3 := by
  rw [← card_openNeighborhood]
  fin_cases v
  · have h : openNeighborhood figStarRight 0 = {1, 2, 3} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figStarRight]
    change (openNeighborhood figStarRight 0).card = if (0 : Fin 5) = 4 then 2 else 3
    rw [h]; decide
  · have h : openNeighborhood figStarRight 1 = {0, 2, 3} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figStarRight]
    change (openNeighborhood figStarRight 1).card = if (1 : Fin 5) = 4 then 2 else 3
    rw [h]; decide
  · have h : openNeighborhood figStarRight 2 = {0, 1, 4} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figStarRight]
    change (openNeighborhood figStarRight 2).card = if (2 : Fin 5) = 4 then 2 else 3
    rw [h]; decide
  · have h : openNeighborhood figStarRight 3 = {0, 1, 4} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figStarRight]
    change (openNeighborhood figStarRight 3).card = if (3 : Fin 5) = 4 then 2 else 3
    rw [h]; decide
  · have h : openNeighborhood figStarRight 4 = {2, 3} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [figStarRight]
    change (openNeighborhood figStarRight 4).card = if (4 : Fin 5) = 4 then 2 else 3
    rw [h]; decide

/-- Public disproof of the claimed RTD value `3` for the right-hand graph of Fig. 1 (`fig:star`,
`main.tex:709-731, 757-771`): its actual $(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple is
$(3, 4, 4)$, not $(3, 3, 4)$. The subclass $\mathcal{C}_0 = \{S \cup \{c\}, S \cup \{d\} :
S \subseteq \{a, b, v\}\}$ (16 star concepts) satisfies $\mathrm{TD}_{\min}(\mathcal{C}_0) \ge 4$.
-/
theorem starTriple_figStarRight_refutation :
    figStarRight.maxDegree = 3 ∧
    rtd (starConcepts figStarRight) = 4 ∧
    (starConcepts figStarRight).vcDim = 4 := by
  have hmax : figStarRight.maxDegree = 3 := by
    apply le_antisymm
    · refine figStarRight.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_
      rw [degree_figStarRight]; split_ifs <;> omega
    · have h0 : figStarRight.degree 0 = 3 := by rw [degree_figStarRight]; simp
      exact h0 ▸ figStarRight.degree_le_maxDegree 0
  let B : Finset (Fin 5) := {0, 1, 4}
  let C₀ : Finset (Finset (Fin 5)) :=
    B.powerset.image (insert (2 : Fin 5)) ∪ B.powerset.image (insert (3 : Fin 5))
  have hsub : C₀ ⊆ starConcepts figStarRight := by
    intro C hC
    rcases Finset.mem_union.1 hC with h2 | h3
    · rcases Finset.mem_image.1 h2 with ⟨S, hS, rfl⟩
      refine mem_starConcepts.2 ⟨2, Finset.mem_insert_self 2 S, ?_⟩
      intro y hy
      rw [mem_closedNeighborhood]
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact Or.inl rfl
      · have hyB : y ∈ B := Finset.mem_powerset.1 hS hyS
        fin_cases y <;> simp [B, figStarRight] at hyB ⊢
    · rcases Finset.mem_image.1 h3 with ⟨S, hS, rfl⟩
      refine mem_starConcepts.2 ⟨3, Finset.mem_insert_self 3 S, ?_⟩
      intro y hy
      rw [mem_closedNeighborhood]
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact Or.inl rfl
      · have hyB : y ∈ B := Finset.mem_powerset.1 hS hyS
        fin_cases y <;> simp [B, figStarRight] at hyB ⊢
  have hC₀_ne : C₀.Nonempty :=
    ⟨{2}, Finset.mem_union_left _ (Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset _, by simp⟩)⟩
  have htd_ge : 4 ≤ tdMin C₀ := by
    rw [le_tdMin_iff hC₀_ne]
    intro C hC
    rw [le_tdConcept_iff]
    intro D hD
    have hcase : ∀ (p q : Fin 5) (S : Finset (Fin 5)),
        (p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2) → S ⊆ B → C = insert p S → 4 ≤ D.card := by
      intro p q S hpq hSB hCeq
      have hp_notB : p ∉ B := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hq_notB : q ∉ B := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hpq_ne : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hmem_p : ∀ S' ⊆ B, insert p S' ∈ C₀ := by
        intro S' hS'
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨S', Finset.mem_powerset.2 hS', rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S', Finset.mem_powerset.2 hS', rfl⟩)
      have hmem_q : insert q S ∈ C₀ := by
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S, Finset.mem_powerset.2 hSB, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨S, Finset.mem_powerset.2 hSB, rfl⟩)
      have hBD : B ⊆ D := by
        intro x hxB
        have hxp : x ≠ p := fun h ↦ hp_notB (h ▸ hxB)
        let S' : Finset (Fin 5) := if x ∈ S then S.erase x else insert x S
        have hS'B : S' ⊆ B := by
          by_cases hxS : x ∈ S
          · simp only [S', hxS, ↓reduceIte]
            exact (Finset.erase_subset x S).trans hSB
          · simp only [S', hxS, ↓reduceIte]
            exact Finset.insert_subset hxB hSB
        have hne' : insert p S' ≠ C := by
          rw [hCeq]
          intro hEq
          have hiff : x ∈ insert p S' ↔ x ∈ insert p S := by rw [hEq]
          by_cases hxS : x ∈ S <;> simp [S', hxS, hxp] at hiff
        obtain ⟨y, hyD, hdiff⟩ := hD (insert p S') (hmem_p S' hS'B) hne'
        have hyx : y = x := by
          by_contra hyne
          apply hdiff
          rw [hCeq]
          apply propext
          by_cases hxS : x ∈ S
          · simp [S', hxS, Finset.mem_erase, hyne]
          · simp [S', hxS, Finset.mem_insert, hyne]
        exact hyx ▸ hyD
      have hne_q : insert q S ≠ C := by
        rw [hCeq]
        intro hEq
        have hqC : q ∈ insert p S := hEq ▸ Finset.mem_insert_self q S
        rcases Finset.mem_insert.1 hqC with hqp | hqS
        · exact hpq_ne hqp.symm
        · exact hq_notB (hSB hqS)
      obtain ⟨y, hyD, hdiff⟩ := hD (insert q S) hmem_q hne_q
      have hy_notB : y ∉ B := by
        intro hyB
        apply hdiff
        rw [hCeq]
        have hyp : y ≠ p := fun h ↦ hp_notB (h ▸ hyB)
        have hyq : y ≠ q := fun h ↦ hq_notB (h ▸ hyB)
        simp [hyp, hyq]
      have hsubD : insert y B ⊆ D := Finset.insert_subset hyD hBD
      have hcard_ins : (insert y B).card = 4 := by
        rw [Finset.card_insert_of_notMem hy_notB]
        decide
      exact hcard_ins ▸ Finset.card_le_card hsubD
    rcases Finset.mem_union.1 hC with h2 | h3
    · rcases Finset.mem_image.1 h2 with ⟨S, hS, rfl⟩
      exact hcase 2 3 S (Or.inl ⟨rfl, rfl⟩) (Finset.mem_powerset.1 hS) rfl
    · rcases Finset.mem_image.1 h3 with ⟨S, hS, rfl⟩
      exact hcase 3 2 S (Or.inr ⟨rfl, rfl⟩) (Finset.mem_powerset.1 hS) rfl
  have hrtd_ge : 4 ≤ rtd (starConcepts figStarRight) := htd_ge.trans (tdMin_le_rtd_of_subset hsub)
  have hchain := starConcepts_chain figStarRight
  omega

/-- Disconnected 5-vertex graph $K_4 \sqcup K_1$, providing a genuine example with
$(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple $(3, 3, 4)$ in place of the refuted right-hand
graph of Fig. 1. -/
@[expose]
def starGraphK4PlusK1 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ u ≠ 4 ∧ v ≠ 4
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelStarGraphK4PlusK1 : DecidableRel starGraphK4PlusK1.Adj := fun u v ↦ by
  change Decidable (u ≠ v ∧ u ≠ 4 ∧ v ≠ 4)
  infer_instance

private theorem degree_k4PlusK1 (v : Fin 5) :
    starGraphK4PlusK1.degree v = if v = 4 then 0 else 3 := by
  rw [← card_openNeighborhood]
  fin_cases v
  · have h : openNeighborhood starGraphK4PlusK1 0 = {1, 2, 3} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphK4PlusK1]
    change (openNeighborhood starGraphK4PlusK1 0).card = if (0 : Fin 5) = 4 then 0 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphK4PlusK1 1 = {0, 2, 3} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphK4PlusK1]
    change (openNeighborhood starGraphK4PlusK1 1).card = if (1 : Fin 5) = 4 then 0 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphK4PlusK1 2 = {0, 1, 3} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphK4PlusK1]
    change (openNeighborhood starGraphK4PlusK1 2).card = if (2 : Fin 5) = 4 then 0 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphK4PlusK1 3 = {0, 1, 2} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphK4PlusK1]
    change (openNeighborhood starGraphK4PlusK1 3).card = if (3 : Fin 5) = 4 then 0 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphK4PlusK1 4 = ∅ := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphK4PlusK1]
    change (openNeighborhood starGraphK4PlusK1 4).card = if (4 : Fin 5) = 4 then 0 else 3
    rw [h]; decide

/-- $K_4 \sqcup K_1$ achieves the middle-strict $(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple
$(3, 3, 4)$. -/
theorem starTriple_k4PlusK1 :
    starGraphK4PlusK1.maxDegree = 3 ∧
    rtd (starConcepts starGraphK4PlusK1) = 3 ∧
    (starConcepts starGraphK4PlusK1).vcDim = 4 := by
  have hmax : starGraphK4PlusK1.maxDegree = 3 := by
    apply le_antisymm
    · refine starGraphK4PlusK1.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_
      rw [degree_k4PlusK1]; split_ifs <;> omega
    · have h0 : starGraphK4PlusK1.degree 0 = 3 := by rw [degree_k4PlusK1]; simp
      exact h0 ▸ starGraphK4PlusK1.degree_le_maxDegree 0
  have hvcd : (starConcepts starGraphK4PlusK1).vcDim = 4 := by
    rw [show (4 : ℕ) = starGraphK4PlusK1.maxDegree + 1 by omega,
      vcDim_starConcepts_eq_maxDegree_add_one_iff]
    refine ⟨0, ?_, 4, ?_, ?_⟩
    · rw [mem_maxDegreeVerts, degree_k4PlusK1, hmax]; simp
    · rw [mem_closedNeighborhood]; simp [starGraphK4PlusK1]
    · intro y hy
      exfalso
      rcases mem_maxDegreeComplement.1 hy with ⟨hyN, hyncl⟩
      apply hyncl
      rw [mem_maxDegreeClass]
      have hy4 : y ≠ 4 := by
        rcases mem_closedNeighborhood.1 hyN with rfl | hadj
        · decide
        · exact hadj.2.2
      refine ⟨by rw [degree_k4PlusK1, hmax]; simp [hy4], ?_⟩
      ext z
      rw [mem_closedNeighborhood, mem_closedNeighborhood]
      fin_cases y <;> fin_cases z <;> simp_all [starGraphK4PlusK1]
  have hrtd_le : rtd (starConcepts starGraphK4PlusK1) ≤ 3 := by
    let Q : Finset (Fin 5) := {0, 1, 2, 3}
    let r : Finset (Fin 5) → Finset (Fin 5) → Prop := fun a b ↦
      ((4 : Fin 5) ∈ a ∧ (4 : Fin 5) ∉ b) ∨ ((4 : Fin 5) ∉ a ∧ (4 : Fin 5) ∉ b ∧ a ⊂ b)
    have hr : IsPreferenceRel (starConcepts starGraphK4PlusK1) r := by
      refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
      · rcases hrc with ⟨h1, h2⟩ | ⟨_, _, hlt⟩
        · exact h2 h1
        · exact hlt.ne rfl
      · rcases hab with ⟨ha, hnb⟩ | ⟨hna, hnb, hab'⟩
        · rcases hbc with ⟨hb, _⟩ | ⟨_, hnc, _⟩
          · exact (hnb hb).elim
          · exact Or.inl ⟨ha, hnc⟩
        · rcases hbc with ⟨hb, _⟩ | ⟨_, hnc, hbc'⟩
          · exact (hnb hb).elim
          · exact Or.inr ⟨hna, hnc, hab'.trans hbc'⟩
    let T : Finset (Fin 5) → Finset (Fin 5) := fun C ↦
      if (4 : Fin 5) ∈ C then {(4 : Fin 5)} else Q \ C
    have h4_only : ∀ C ∈ starConcepts starGraphK4PlusK1, (4 : Fin 5) ∈ C → C = {4} := by
      intro C hC h4C
      obtain ⟨x, hxC, hCx⟩ := mem_starConcepts.1 hC
      have h4N := hCx h4C
      rcases mem_closedNeighborhood.1 h4N with h4x | hadj
      · subst h4x
        ext y
        simp only [Finset.mem_singleton]
        constructor
        · intro hyC
          rcases mem_closedNeighborhood.1 (hCx hyC) with rfl | hbad
          · rfl
          · exact (hbad.2.1 rfl).elim
        · rintro rfl; exact h4C
      · exact (hadj.2.2 rfl).elim
    have hpb : IsPBTeacher (starConcepts starGraphK4PlusK1) T r := by
      refine ⟨hr, fun C hC C' hC' hne hnr ↦ ?_⟩
      by_cases h4C : (4 : Fin 5) ∈ C
      · have hCeq : C = {4} := h4_only C hC h4C
        have h4C' : (4 : Fin 5) ∉ C' := fun h4' ↦ hne ((h4_only C' hC' h4').trans hCeq.symm)
        refine ⟨4, by simp [T, h4C], by simp [h4C, h4C']⟩
      · simp only [T, h4C, ↓reduceIte]
        by_contra hno
        push Not at hno
        by_cases h4C' : (4 : Fin 5) ∈ C'
        · exact hnr (Or.inl ⟨h4C', h4C⟩)
        · have hC'subC : C' ⊆ C := by
            intro y hyC'
            have hyQ : y ∈ Q := by
              have hy4 : y ≠ 4 := fun h ↦ h4C' (h ▸ hyC')
              fin_cases y <;> simp_all [Q]
            by_contra hyC
            exact hyC ((hno y (Finset.mem_sdiff.2 ⟨hyQ, hyC⟩)).to_iff.mpr hyC')
          exact hnr (Or.inr ⟨h4C', h4C, Finset.ssubset_iff_subset_ne.2 ⟨hC'subC, hne⟩⟩)
    refine rtd_le_of_isPBTeacher hpb fun C hC ↦ ?_
    by_cases h4C : (4 : Fin 5) ∈ C
    · simp [T, h4C]
    · simp only [T, h4C, ↓reduceIte]
      obtain ⟨x, hxC, _⟩ := mem_starConcepts.1 hC
      have hxQ : x ∈ Q := by
        have hx4 : x ≠ 4 := fun h ↦ h4C (h ▸ hxC)
        fin_cases x <;> simp_all [Q]
      have hssub : Q \ C ⊂ Q := Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun heq ↦
        (Finset.mem_sdiff.1 (heq.symm ▸ hxQ)).2 hxC⟩
      have hQcard : Q.card = 4 := by decide
      have hlt := Finset.card_lt_card hssub
      omega
  have hchain := starConcepts_chain starGraphK4PlusK1
  omega

/-- Connected 6-vertex graph on `{0, 1, 2, 3, 4, 5}` with edges `0-1`, `{0, 1} × {2, 3, 4}`, and
`{5} × {2, 3, 4}`, repairing the right-hand graph of Fig. 1 by adding a third shared neighbor `4`
so that every neighbor of `v = 5` has degree `3 < 4 = Δ`. -/
@[expose]
def starGraphConnected445 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
    (u = 5 ∧ (v = 2 ∨ v = 3 ∨ v = 4))
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

instance instDecidableRelStarGraphConnected445 : DecidableRel starGraphConnected445.Adj :=
  fun u v ↦ by
    change Decidable
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
       (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
       (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
       (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
       (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
       (u = 5 ∧ (v = 2 ∨ v = 3 ∨ v = 4)))
    infer_instance

private theorem degree_connected445 (v : Fin 6) :
    starGraphConnected445.degree v = if v = 0 ∨ v = 1 then 4 else 3 := by
  rw [← card_openNeighborhood]
  fin_cases v
  · have h : openNeighborhood starGraphConnected445 0 = {1, 2, 3, 4} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphConnected445]
    change (openNeighborhood starGraphConnected445 0).card =
      if (0 : Fin 6) = 0 ∨ (0 : Fin 6) = 1 then 4 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphConnected445 1 = {0, 2, 3, 4} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphConnected445]
    change (openNeighborhood starGraphConnected445 1).card =
      if (1 : Fin 6) = 0 ∨ (1 : Fin 6) = 1 then 4 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphConnected445 2 = {0, 1, 5} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphConnected445]
    change (openNeighborhood starGraphConnected445 2).card =
      if (2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1 then 4 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphConnected445 3 = {0, 1, 5} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphConnected445]
    change (openNeighborhood starGraphConnected445 3).card =
      if (3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1 then 4 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphConnected445 4 = {0, 1, 5} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphConnected445]
    change (openNeighborhood starGraphConnected445 4).card =
      if (4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1 then 4 else 3
    rw [h]; decide
  · have h : openNeighborhood starGraphConnected445 5 = {2, 3, 4} := by
      ext w; rw [mem_openNeighborhood]; fin_cases w <;> simp [starGraphConnected445]
    change (openNeighborhood starGraphConnected445 5).card =
      if (5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1 then 4 else 3
    rw [h]; decide

/-- The connected 6-vertex graph `starGraphConnected445` is connected and achieves the middle-strict
$(\Delta, \mathrm{RTD}, \mathrm{VCD})$-triple $(4, 4, 5)$. -/
theorem starTriple_connected445 :
    starGraphConnected445.Connected ∧
    starGraphConnected445.maxDegree = 4 ∧
    rtd (starConcepts starGraphConnected445) = 4 ∧
    (starConcepts starGraphConnected445).vcDim = 5 := by
  have hconn : starGraphConnected445.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 6, starGraphConnected445.Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [starGraphConnected445])
      · exact SimpleGraph.Adj.reachable (by simp [starGraphConnected445])
      · exact SimpleGraph.Adj.reachable (by simp [starGraphConnected445])
      · exact SimpleGraph.Adj.reachable (by simp [starGraphConnected445])
      · exact (SimpleGraph.Adj.reachable (v := (2 : Fin 6)) (by simp [starGraphConnected445])).trans
          (SimpleGraph.Adj.reachable (by simp [starGraphConnected445]))
    exact (h0 u).symm.trans (h0 v)
  have hmax : starGraphConnected445.maxDegree = 4 := by
    apply le_antisymm
    · refine starGraphConnected445.maxDegree_le_of_forall_degree_le 4 fun v ↦ ?_
      rw [degree_connected445]; split_ifs <;> omega
    · have h0 : starGraphConnected445.degree 0 = 4 := by rw [degree_connected445]; simp
      exact h0 ▸ starGraphConnected445.degree_le_maxDegree 0
  have hvcd : (starConcepts starGraphConnected445).vcDim = 5 := by
    rw [show (5 : ℕ) = starGraphConnected445.maxDegree + 1 by omega,
      vcDim_starConcepts_eq_maxDegree_add_one_iff]
    refine ⟨0, ?_, 5, ?_, ?_⟩
    · rw [mem_maxDegreeVerts, degree_connected445, hmax]; simp
    · rw [mem_closedNeighborhood]; simp [starGraphConnected445]
    · intro y hy
      rcases mem_maxDegreeComplement.1 hy with ⟨hyN, hyncl⟩
      have hy234 : y = 2 ∨ y = 3 ∨ y = 4 := by
        fin_cases y
        · exfalso; apply hyncl; rw [mem_maxDegreeClass, degree_connected445, hmax]; simp
        · exfalso; apply hyncl; rw [mem_maxDegreeClass, degree_connected445, hmax]
          refine ⟨by simp, ?_⟩
          ext z; rw [mem_closedNeighborhood, mem_closedNeighborhood]
          fin_cases z <;> simp [starGraphConnected445]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exfalso; rw [mem_closedNeighborhood] at hyN; simp [starGraphConnected445] at hyN
      rw [mem_closedNeighborhood]
      rcases hy234 with rfl | rfl | rfl <;> simp [starGraphConnected445]
  have hrtd_le : rtd (starConcepts starGraphConnected445) ≤ 4 := by
    let Q : Finset (Fin 6) := {0, 1, 2, 3, 4}
    let r : Finset (Fin 6) → Finset (Fin 6) → Prop := fun a b ↦
      ((5 : Fin 6) ∈ a ∧ (5 : Fin 6) ∉ b) ∨
      ((5 : Fin 6) ∈ a ∧ (5 : Fin 6) ∈ b ∧ b ⊂ a) ∨
      ((5 : Fin 6) ∉ a ∧ (5 : Fin 6) ∉ b ∧ a ⊂ b)
    have hr : IsPreferenceRel (starConcepts starGraphConnected445) r := by
      refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
      · rcases hrc with ⟨h1, h2⟩ | ⟨_, _, hlt⟩ | ⟨_, _, hlt⟩
        · exact h2 h1
        · exact hlt.ne rfl
        · exact hlt.ne rfl
      · rcases hab with ⟨ha, hnb⟩ | ⟨ha, hb, hba⟩ | ⟨hna, hnb, hab'⟩
        · rcases hbc with ⟨hb, _⟩ | ⟨hb, _, _⟩ | ⟨_, hnc, _⟩
          · exact (hnb hb).elim
          · exact (hnb hb).elim
          · exact Or.inl ⟨ha, hnc⟩
        · rcases hbc with ⟨_, hnc⟩ | ⟨_, hc, hcb⟩ | ⟨hnb, _, _⟩
          · exact Or.inl ⟨ha, hnc⟩
          · exact Or.inr (Or.inl ⟨ha, hc, hcb.trans hba⟩)
          · exact (hnb hb).elim
        · rcases hbc with ⟨hb, _⟩ | ⟨hb, _, _⟩ | ⟨_, hnc, hbc'⟩
          · exact (hnb hb).elim
          · exact (hnb hb).elim
          · exact Or.inr (Or.inr ⟨hna, hnc, hab'.trans hbc'⟩)
    let T : Finset (Fin 6) → Finset (Fin 6) := fun C ↦
      if (5 : Fin 6) ∈ C then C else Q \ C
    have hpb : IsPBTeacher (starConcepts starGraphConnected445) T r := by
      refine ⟨hr, fun C hC C' hC' hne hnr ↦ ?_⟩
      by_cases h5C : (5 : Fin 6) ∈ C
      · simp only [T, h5C, ↓reduceIte]
        by_contra hno
        push Not at hno
        have hsub : C ⊆ C' := fun y hyC ↦ (hno y hyC).to_iff.mp hyC
        have h5C' : (5 : Fin 6) ∈ C' := hsub h5C
        exact hnr (Or.inr (Or.inl ⟨h5C', h5C, Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne.symm⟩⟩))
      · simp only [T, h5C, ↓reduceIte]
        by_contra hno
        push Not at hno
        by_cases h5C' : (5 : Fin 6) ∈ C'
        · exact hnr (Or.inl ⟨h5C', h5C⟩)
        · have hC'subC : C' ⊆ C := by
            intro y hyC'
            have hyQ : y ∈ Q := by
              have hy5 : y ≠ 5 := fun h ↦ h5C' (h ▸ hyC')
              fin_cases y <;> simp_all [Q]
            by_contra hyC
            exact hyC ((hno y (Finset.mem_sdiff.2 ⟨hyQ, hyC⟩)).to_iff.mpr hyC')
          exact hnr (Or.inr (Or.inr ⟨h5C', h5C, Finset.ssubset_iff_subset_ne.2 ⟨hC'subC, hne⟩⟩))
    refine rtd_le_of_isPBTeacher hpb fun C hC ↦ ?_
    by_cases h5C : (5 : Fin 6) ∈ C
    · simp only [T, h5C, ↓reduceIte]
      obtain ⟨x, _, hCx⟩ := mem_starConcepts.1 hC
      have h5N : (5 : Fin 6) ∈ closedNeighborhood starGraphConnected445 x := hCx h5C
      have hdeg3 : starGraphConnected445.degree x = 3 := by
        rw [mem_closedNeighborhood] at h5N
        rw [degree_connected445]
        fin_cases x <;> simp [starGraphConnected445] at h5N ⊢
      have h1 : C.card ≤ (closedNeighborhood starGraphConnected445 x).card :=
        Finset.card_le_card hCx
      have h2 : (closedNeighborhood starGraphConnected445 x).card =
          starGraphConnected445.degree x + 1 := card_closedNeighborhood _ x
      omega
    · simp only [T, h5C, ↓reduceIte]
      obtain ⟨x, hxC, _⟩ := mem_starConcepts.1 hC
      have hxQ : x ∈ Q := by
        have hx5 : x ≠ 5 := fun h ↦ h5C (h ▸ hxC)
        fin_cases x <;> simp_all [Q]
      have hssub : Q \ C ⊂ Q := Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun heq ↦
        (Finset.mem_sdiff.1 (heq.symm ▸ hxQ)).2 hxC⟩
      have hQcard : Q.card = 5 := by decide
      have hlt := Finset.card_lt_card hssub
      omega
  have hchain := starConcepts_chain starGraphConnected445
  exact ⟨hconn, hmax, by omega, hvcd⟩

end StarExamples

end Papers.arxiv_2502_09453
