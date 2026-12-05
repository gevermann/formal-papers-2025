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

public import Papers.arxiv_2512_20180.SpiderDecomp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Spider-Covering Approximation Algorithm and Theorem `t:main`

Formalization of Section 3 (`main.tex:562-665`) and Theorem `t:main` (`main.tex:319-323`) of
`arXiv:2512.20180`: graph contraction and edge lifting for residual instances, Lemma `l:density`,
Algorithm `alg:a` (`spiderCoveringAlg`), the logarithmic potential analysis (Lemma at
`main.tex:631`), and Theorem `t:main` achieving approximation ratio `α + max α 2 * Real.log τ`
under Assumptions 1 and 2.

## Main definitions

* `contractGraph`, `contractCost`, `liftEdgeSet`, `projectEdgeSet`: contracted residual graph,
  minimum crossing edge cost, lifted edge set, and edge projection.
* `krSpiderCandidate`, `densityCandidatePool`: explicit Klein–Ravi shortest-path spider
  candidates and candidate pool for Lemma `l:density` (`main.tex:562-610`).
* `spiderCoveringAlg`: Algorithm `alg:a` (`main.tex:618-627`).

## Main results

* `min_density_tradeoff_le`: algebraic density tradeoff (`main.tex:589`).
* `exists_density_step`: Lemma `l:density` (`main.tex:562-610`), giving density at most
  `max α 2 * (opt / ν₀)` and cost at most `α * opt` when `ν₀ = 1`.
* `spiderCoveringAlg_approx`: Lemma (`main.tex:631-663`) and Theorem `t:main` (`main.tex:319-323`),
  showing Algorithm `alg:a` terminates in at most `τ` iterations with a feasible cover of cost at
  most `(α + max α 2 * Real.log τ) * opt`.
-/

namespace Papers.arxiv_2512_20180

public section

section GraphContraction

variable {V : Type*}

/-- Project an original edge set `H` onto non-loop contracted edges in `G^J`. -/
noncomputable def projectEdgeSet (J : Finset (Sym2 V)) (H : Finset (Sym2 V)) :
    Finset (Sym2 (edgeGraph J).ConnectedComponent) := by
  classical
  exact (H.image (Sym2.map (edgeGraph J).connectedComponentMk)).filter (fun e' => ¬ e'.IsDiag)

theorem mem_projectEdgeSet_iff {J H : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} :
    e' ∈ projectEdgeSet J H ↔
      (∃ e ∈ H, Sym2.map (edgeGraph J).connectedComponentMk e = e') ∧ ¬ e'.IsDiag := by
  classical
  simp [projectEdgeSet]

variable [Fintype V]

/-- The contracted graph `G^J` on the connected components `V^J` of `(V, J)` (`main.tex:140-143`):
two distinct components are adjacent if some edge of `G` connects them. -/
def contractGraph (G : SimpleGraph V) (J : Finset (Sym2 V)) :
    SimpleGraph (edgeGraph J).ConnectedComponent where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u ∈ compVerts J c₁, ∃ v ∈ compVerts J c₂, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ => ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem contractGraph_adj_iff {G : SimpleGraph V} {J : Finset (Sym2 V)}
    {c₁ c₂ : (edgeGraph J).ConnectedComponent} :
    (contractGraph G J).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ u ∈ compVerts J c₁, ∃ v ∈ compVerts J c₂, G.Adj u v := Iff.rfl

/-- Edges of `G` whose endpoints contract to the unordered component pair `e'`. -/
noncomputable def crossingEdges (G : SimpleGraph V) (J : Finset (Sym2 V))
    (e' : Sym2 (edgeGraph J).ConnectedComponent) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => Sym2.map (edgeGraph J).connectedComponentMk e = e')

theorem mem_crossingEdges_iff {G : SimpleGraph V} {J : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} {e : Sym2 V} :
    e ∈ crossingEdges G J e' ↔
      e ∈ G.edgeSet ∧ Sym2.map (edgeGraph J).connectedComponentMk e = e' := by
  classical
  simp [crossingEdges]

theorem crossingEdges_nonempty_of_mem_edgeSet {G : SimpleGraph V} {J : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} (he' : e' ∈ (contractGraph G J).edgeSet) :
    (crossingEdges G J e').Nonempty := by
  induction e' using Sym2.ind with
  | _ c₁ c₂ =>
    have hadj : (contractGraph G J).Adj c₁ c₂ := he'
    obtain ⟨_, u, hu, v, hv, huv⟩ := hadj
    refine ⟨s(u, v), mem_crossingEdges_iff.mpr ⟨huv, ?_⟩⟩
    change s((edgeGraph J).connectedComponentMk u, (edgeGraph J).connectedComponentMk v) = s(c₁, c₂)
    rw [mem_compVerts_iff.mp hu, mem_compVerts_iff.mp hv]

/-- Choose a minimum-cost edge of `G` lifting a contracted edge `e'`. -/
noncomputable def liftEdge (G : SimpleGraph V) (c : Sym2 V → ℝ) (J : Finset (Sym2 V))
    (e' : Sym2 (edgeGraph J).ConnectedComponent) : Sym2 V := by
  classical
  exact if h : (crossingEdges G J e').Nonempty then
    (Finset.exists_min_image (crossingEdges G J e') c h).choose
  else
    let v : V := e'.out.1.exists_rep.choose
    s(v, v)

/-- Edge cost on the contracted graph `G^J`: minimum cost among crossing edges of `G`. -/
noncomputable def contractCost (G : SimpleGraph V) (c : Sym2 V → ℝ) (J : Finset (Sym2 V))
    (e' : Sym2 (edgeGraph J).ConnectedComponent) : ℝ := by
  classical
  exact if (crossingEdges G J e').Nonempty then c (liftEdge G c J e') else 0

theorem contractCost_nonneg {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    (J : Finset (Sym2 V)) (e' : Sym2 (edgeGraph J).ConnectedComponent) :
    0 ≤ contractCost G c J e' := by
  classical
  unfold contractCost
  split_ifs
  · exact hc _
  · exact le_rfl

theorem liftEdge_mem_crossingEdges {G : SimpleGraph V} {c : Sym2 V → ℝ} {J : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} (h : (crossingEdges G J e').Nonempty) :
    liftEdge G c J e' ∈ crossingEdges G J e' := by
  classical
  unfold liftEdge
  split_ifs
  exact (Finset.exists_min_image (crossingEdges G J e') c h).choose_spec.1

theorem contractCost_le_of_mem_crossingEdges {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {J : Finset (Sym2 V)} {e' : Sym2 (edgeGraph J).ConnectedComponent} {e : Sym2 V}
    (he : e ∈ crossingEdges G J e') :
    contractCost G c J e' ≤ c e := by
  classical
  have hne : (crossingEdges G J e').Nonempty := ⟨e, he⟩
  unfold contractCost liftEdge
  split_ifs
  exact (Finset.exists_min_image (crossingEdges G J e') c hne).choose_spec.2 e he

theorem contractCost_eq_c_liftEdge {G : SimpleGraph V} {c : Sym2 V → ℝ} {J : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} (he' : e' ∈ (contractGraph G J).edgeSet) :
    contractCost G c J e' = c (liftEdge G c J e') := by
  classical
  have hne := crossingEdges_nonempty_of_mem_edgeSet he'
  unfold contractCost
  split_ifs
  rfl

theorem liftEdge_mem_edgeSet {G : SimpleGraph V} {c : Sym2 V → ℝ} {J : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} (he' : e' ∈ (contractGraph G J).edgeSet) :
    liftEdge G c J e' ∈ G.edgeSet :=
  (mem_crossingEdges_iff.mp (liftEdge_mem_crossingEdges
    (crossingEdges_nonempty_of_mem_edgeSet he'))).1

theorem map_liftEdge {G : SimpleGraph V} {c : Sym2 V → ℝ} {J : Finset (Sym2 V)}
    {e' : Sym2 (edgeGraph J).ConnectedComponent} (he' : e' ∈ (contractGraph G J).edgeSet) :
    Sym2.map (edgeGraph J).connectedComponentMk (liftEdge G c J e') = e' :=
  (mem_crossingEdges_iff.mp (liftEdge_mem_crossingEdges
    (crossingEdges_nonempty_of_mem_edgeSet he'))).2

/-- Lift a contracted edge set `S'` in `G^J` back to a set of original edges in `G`. -/
noncomputable def liftEdgeSet [DecidableEq V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (J : Finset (Sym2 V)) (S' : Finset (Sym2 (edgeGraph J).ConnectedComponent)) :
    Finset (Sym2 V) :=
  S'.image (liftEdge G c J)

theorem liftEdgeSet_subset_edgeSet [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {J : Finset (Sym2 V)} {S' : Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    (hS' : ∀ e' ∈ S', e' ∈ (contractGraph G J).edgeSet) :
    ∀ e ∈ liftEdgeSet G c J S', e ∈ G.edgeSet := by
  intro e he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  exact liftEdge_mem_edgeSet (hS' e' he')

theorem edgeSetCost_liftEdgeSet_eq [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {J : Finset (Sym2 V)} {S' : Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    (hS' : ∀ e' ∈ S', e' ∈ (contractGraph G J).edgeSet) :
    edgeSetCost c (liftEdgeSet G c J S') = edgeSetCost (contractCost G c J) S' := by
  rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum, liftEdgeSet, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e' he' => ?_
    exact (contractCost_eq_c_liftEdge (hS' e' he')).symm
  · intro e₁ he₁ e₂ he₂ hEq
    have h1 := map_liftEdge (c := c) (hS' e₁ he₁)
    have h2 := map_liftEdge (c := c) (hS' e₂ he₂)
    rw [← h1, hEq, h2]

theorem projectEdgeSet_subset_edgeSet {G : SimpleGraph V} {J H : Finset (Sym2 V)}
    (hHG : ∀ e ∈ H, e ∈ G.edgeSet) :
    ∀ e' ∈ projectEdgeSet J H, e' ∈ (contractGraph G J).edgeSet := by
  intro e' he'
  obtain ⟨⟨e, heH, rfl⟩, hnd⟩ := mem_projectEdgeSet_iff.mp he'
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := hHG s(u, v) heH
    change ¬ (s((edgeGraph J).connectedComponentMk u,
      (edgeGraph J).connectedComponentMk v)).IsDiag at hnd
    have hne : (edgeGraph J).connectedComponentMk u ≠ (edgeGraph J).connectedComponentMk v := by
      intro hEq
      exact hnd (by rw [hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
    exact ⟨hne, u, mem_compVerts_iff.mpr rfl, v, mem_compVerts_iff.mpr rfl, hadj⟩

theorem edgeSetCost_projectEdgeSet_le {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {J H : Finset (Sym2 V)} (hHG : ∀ e ∈ H, e ∈ G.edgeSet) :
    edgeSetCost (contractCost G c J) (projectEdgeSet J H) ≤ edgeSetCost c H := by
  classical
  rw [edgeSetCost_eq_sum, edgeSetCost_eq_sum]
  have hpick : ∀ e' ∈ projectEdgeSet J H,
      ∃ e ∈ H, Sym2.map (edgeGraph J).connectedComponentMk e = e' ∧
        contractCost G c J e' ≤ c e := by
    intro e' he'
    obtain ⟨⟨e, heH, hmap⟩, _⟩ := mem_projectEdgeSet_iff.mp he'
    refine ⟨e, heH, hmap, contractCost_le_of_mem_crossingEdges ?_⟩
    exact mem_crossingEdges_iff.mpr ⟨hHG e heH, hmap⟩
  let f : (e' : Sym2 (edgeGraph J).ConnectedComponent) → e' ∈ projectEdgeSet J H → Sym2 V :=
    fun e' he' => (hpick e' he').choose
  have hf_mem : ∀ e' (he' : e' ∈ projectEdgeSet J H), f e' he' ∈ H :=
    fun e' he' => (hpick e' he').choose_spec.1
  have hf_inj : ∀ e₁ (h₁ : e₁ ∈ projectEdgeSet J H) e₂ (h₂ : e₂ ∈ projectEdgeSet J H),
      f e₁ h₁ = f e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ hEq
    have m₁ := (hpick e₁ h₁).choose_spec.2.1
    have m₂ := (hpick e₂ h₂).choose_spec.2.1
    rw [← m₁, ← m₂]; exact congrArg _ hEq
  calc ∑ e' ∈ projectEdgeSet J H, contractCost G c J e'
      ≤ ∑ e' ∈ (projectEdgeSet J H).attach, c (f e'.1 e'.2) := by
        rw [← Finset.sum_attach (projectEdgeSet J H)]
        exact Finset.sum_le_sum fun e' _ => (hpick e'.1 e'.2).choose_spec.2.2
    _ = ∑ e ∈ (projectEdgeSet J H).attach.image (fun e' => f e'.1 e'.2), c e := by
        symm
        refine Finset.sum_image fun a _ b _ hEq => Subtype.ext (hf_inj a.1 a.2 b.1 b.2 hEq)
    _ ≤ ∑ e ∈ H, c e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hc e)
        intro e he
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
        exact hf_mem a.1 a.2

theorem coversFamily_projectEdgeSet {ℱ : Set (Finset V)} {J H : Finset (Sym2 V)}
    (hcov : CoversFamily ℱ H) :
    CoversFamily (residualFamily ℱ J) (projectEdgeSet J H) := by
  rw [coversFamily_iff] at hcov ⊢
  intro B hB
  obtain ⟨e, heH, hcov_e⟩ := edgeSetCoversSet_iff.mp (hcov (uncontract J B)
    (mem_residualFamily_iff.mp hB))
  obtain ⟨u, v, rfl, hu, hv⟩ := edgeCoversSet_iff.mp hcov_e
  rw [edgeSetCoversSet_iff]
  have hne : (edgeGraph J).connectedComponentMk u ≠ (edgeGraph J).connectedComponentMk v := by
    intro hEq
    exact hv (mem_uncontract_iff.mpr (hEq ▸ mem_uncontract_iff.mp hu))
  refine ⟨s((edgeGraph J).connectedComponentMk u, (edgeGraph J).connectedComponentMk v), ?_, ?_⟩
  · refine mem_projectEdgeSet_iff.mpr ⟨⟨s(u, v), heH, rfl⟩, ?_⟩
    simpa [Sym2.mk_isDiag_iff] using hne
  · exact edgeCoversSet_iff.mpr ⟨(edgeGraph J).connectedComponentMk u,
      (edgeGraph J).connectedComponentMk v, rfl, mem_uncontract_iff.mp hu,
      fun h => hv (mem_uncontract_iff.mpr h)⟩

/-- Connectedness in `(V, J ∪ liftEdgeSet G c J S')` matches connectedness in `(V^J, S')`. -/
theorem reachable_union_liftEdgeSet_iff [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {J : Finset (Sym2 V)} {S' : Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    (hS' : ∀ e' ∈ S', e' ∈ (contractGraph G J).edgeSet) (u v : V) :
    (edgeGraph (J ∪ liftEdgeSet G c J S')).Reachable u v ↔
      (edgeGraph S').Reachable
        ((edgeGraph J).connectedComponentMk u) ((edgeGraph J).connectedComponentMk v) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      rw [edgeGraph_adj_iff, Finset.mem_union] at hxy
      rcases hxy.1 with hJ | hL
      · have hEq : (edgeGraph J).connectedComponentMk x = (edgeGraph J).connectedComponentMk y :=
          SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable (edgeGraph_adj_iff.mpr ⟨hJ, hxy.2⟩))
        rwa [hEq]
      · obtain ⟨e', he'S', hEqLift⟩ := Finset.mem_image.mp hL
        have hmap := map_liftEdge (c := c) (hS' e' he'S')
        rw [hEqLift] at hmap
        change s((edgeGraph J).connectedComponentMk x,
          (edgeGraph J).connectedComponentMk y) = e' at hmap
        have hadj_c : (contractGraph G J).Adj
            ((edgeGraph J).connectedComponentMk x) ((edgeGraph J).connectedComponentMk y) := by
          have he' := hS' e' he'S'
          rw [← hmap] at he'
          exact he'
        have hadjS' : (edgeGraph S').Adj
            ((edgeGraph J).connectedComponentMk x) ((edgeGraph J).connectedComponentMk y) :=
          edgeGraph_adj_iff.mpr ⟨hmap ▸ he'S', hadj_c.ne⟩
        exact hadjS'.reachable.trans ih
  · intro hreach
    have hJ_sub : edgeGraph J ≤ edgeGraph (J ∪ liftEdgeSet G c J S') :=
      fun _ _ hadj => edgeGraph_adj_iff.mpr
        ⟨Finset.subset_union_left (edgeGraph_adj_iff.mp hadj).1, (edgeGraph_adj_iff.mp hadj).2⟩
    have hstep : ∀ {c₁ c₂ : (edgeGraph J).ConnectedComponent}, (edgeGraph S').Adj c₁ c₂ →
        ∀ a ∈ compVerts J c₁, ∀ b ∈ compVerts J c₂,
          (edgeGraph (J ∪ liftEdgeSet G c J S')).Reachable a b := by
      intro c₁ c₂ hadj a ha b hb
      have he'S' : s(c₁, c₂) ∈ S' := (edgeGraph_adj_iff.mp hadj).1
      have he'G := hS' s(c₁, c₂) he'S'
      have hmap := map_liftEdge (c := c) he'G
      have hmemL : liftEdge G c J s(c₁, c₂) ∈ liftEdgeSet G c J S' :=
        Finset.mem_image_of_mem _ he'S'
      have hmemG : liftEdge G c J s(c₁, c₂) ∈ G.edgeSet := liftEdge_mem_edgeSet he'G
      generalize hL : liftEdge G c J s(c₁, c₂) = e at hmap hmemL hmemG
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_ne : x ≠ y := G.ne_of_adj hmemG
        have hxy_adj : (edgeGraph (J ∪ liftEdgeSet G c J S')).Adj x y :=
          edgeGraph_adj_iff.mpr ⟨Finset.mem_union_right _ hmemL, hxy_ne⟩
        change s((edgeGraph J).connectedComponentMk x,
          (edgeGraph J).connectedComponentMk y) = s(c₁, c₂) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hax : (edgeGraph J).Reachable a x :=
            SimpleGraph.ConnectedComponent.exact ((mem_compVerts_iff.mp ha).trans hx.symm)
          have hyb : (edgeGraph J).Reachable y b :=
            SimpleGraph.ConnectedComponent.exact (hy.trans (mem_compVerts_iff.mp hb).symm)
          exact (hax.mono hJ_sub).trans (hxy_adj.reachable.trans (hyb.mono hJ_sub))
        · have hay : (edgeGraph J).Reachable a y :=
            SimpleGraph.ConnectedComponent.exact ((mem_compVerts_iff.mp ha).trans hy.symm)
          have hxb : (edgeGraph J).Reachable x b :=
            SimpleGraph.ConnectedComponent.exact (hx.trans (mem_compVerts_iff.mp hb).symm)
          exact (hay.mono hJ_sub).trans (hxy_adj.symm.reachable.trans (hxb.mono hJ_sub))
    obtain ⟨q⟩ := hreach
    generalize hc₁ : (edgeGraph J).connectedComponentMk u = c₁ at q
    generalize hc₂ : (edgeGraph J).connectedComponentMk v = c₂ at q
    induction q generalizing u v with
    | nil =>
      exact (SimpleGraph.ConnectedComponent.exact (hc₁.trans hc₂.symm)).mono hJ_sub
    | @cons c₁ c₂ c₃ h₁₂ q' ih =>
      obtain ⟨w, hw⟩ := c₂.exists_rep
      have h1 := hstep h₁₂ u (mem_compVerts_iff.mpr hc₁) w (mem_compVerts_iff.mpr hw)
      have h2 := ih w v hw hc₂
      exact h1.trans h2

/-- Contracting `J` and adding `S'` in `G^J` leaves the exact same number of cores as adding
`liftEdgeSet G c J S'` to `J` in `G`. -/
theorem numCores_union_liftEdgeSet [DecidableEq V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {J : Finset (Sym2 V)} [Fintype (edgeGraph J).ConnectedComponent]
    {S' : Finset (Sym2 (edgeGraph J).ConnectedComponent)}
    (hS' : ∀ e' ∈ S', e' ∈ (contractGraph G J).edgeSet) :
    numCores ℱ (J ∪ liftEdgeSet G c J S') = numCores (residualFamily ℱ J) S' := by
  classical
  have hres_dc := residualFamily_isDisjointnessCompliable hℱ J
  have hres_empty : (∅ : Finset (edgeGraph J).ConnectedComponent) ∉ residualFamily ℱ J := by
    rw [mem_residualFamily_iff]
    have hEq : uncontract J (∅ : Finset (edgeGraph J).ConnectedComponent) = ∅ := by
      ext v; simp [mem_uncontract_iff]
    rw [hEq]; exact hempty
  rw [numCores_eq_ncard_comp_mem hℱ hempty (J ∪ liftEdgeSet G c J S'),
    numCores_eq_ncard_comp_mem hres_dc hres_empty S']
  let J' := J ∪ liftEdgeSet G c J S'
  let Φ : (edgeGraph J').ConnectedComponent → (edgeGraph S').ConnectedComponent :=
    Quotient.lift (s := (edgeGraph J').reachableSetoid)
      (fun v => (edgeGraph S').connectedComponentMk ((edgeGraph J).connectedComponentMk v))
      (fun u v (huv : (edgeGraph J').Reachable u v) => SimpleGraph.ConnectedComponent.eq.mpr
        ((reachable_union_liftEdgeSet_iff (c := c) hS' u v).mp huv))
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro a b hab
      induction a using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        induction b using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          have hEq : (edgeGraph S').connectedComponentMk ((edgeGraph J).connectedComponentMk u) =
              (edgeGraph S').connectedComponentMk ((edgeGraph J).connectedComponentMk v) := hab
          exact SimpleGraph.ConnectedComponent.eq.mpr
            ((reachable_union_liftEdgeSet_iff hS' u v).mpr
              (SimpleGraph.ConnectedComponent.exact hEq))
    · intro b
      induction b using SimpleGraph.ConnectedComponent.ind with
      | _ comp =>
        obtain ⟨u, rfl⟩ := comp.exists_rep
        exact ⟨(edgeGraph J').connectedComponentMk u, rfl⟩
  have hΦ_mem : ∀ a : (edgeGraph J').ConnectedComponent,
      compVerts J' a ∈ ℱ ↔ compVerts S' (Φ a) ∈ residualFamily ℱ J := by
    intro a
    rw [mem_residualFamily_iff]
    suffices hEq : compVerts J' a = uncontract J (compVerts S' (Φ a)) by rw [hEq]
    induction a using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      ext v
      rw [mem_compVerts_iff, mem_uncontract_iff, mem_compVerts_iff]
      change (edgeGraph J').connectedComponentMk v = (edgeGraph J').connectedComponentMk u ↔
        (edgeGraph S').connectedComponentMk ((edgeGraph J).connectedComponentMk v) =
          (edgeGraph S').connectedComponentMk ((edgeGraph J).connectedComponentMk u)
      rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
      exact reachable_union_liftEdgeSet_iff hS' v u
  let _ : Fintype (edgeGraph J').ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J'))
  let _ : Fintype (edgeGraph S').ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph S'))
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Finset.card_bij (fun a _ => Φ a) ?_ ?_ ?_
  · intro a ha
    rw [Set.mem_toFinset] at ha ⊢
    exact (hΦ_mem a).mp ha
  · intro a _ b _ hEq
    exact hΦ_bij.1 hEq
  · intro b hb
    obtain ⟨a, rfl⟩ := hΦ_bij.2 b
    rw [Set.mem_toFinset] at hb
    exact ⟨a, Set.mem_toFinset.mpr ((hΦ_mem a).mpr hb), rfl⟩

theorem numCores_residualFamily_empty [DecidableEq V] {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    (J : Finset (Sym2 V)) [Fintype (edgeGraph J).ConnectedComponent] :
    numCores (residualFamily ℱ J) ∅ = numCores ℱ J := by
  have h := numCores_union_liftEdgeSet (G := ⊤) (c := fun _ => 0) hℱ hempty (J := J) (S' := ∅)
    (fun _ h => by simp at h)
  have hEq : liftEdgeSet (⊤ : SimpleGraph V) (fun _ => 0) J ∅ = ∅ := by simp [liftEdgeSet]
  rw [hEq, Finset.union_empty] at h
  exact h.symm

end GraphContraction

section DensityLemma

variable {V : Type*}

/-- **Algebraic density tradeoff** (`main.tex:589`): for `θ ∈ [0, 1]`, `ν₀ > 0`, and
`0 < q < ν₀`, `min (α * θ / q) (2 * (1 - θ) / (ν₀ - q)) ≤ max α 2 / ν₀`. -/
theorem min_density_tradeoff_le {α θ q ν₀ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hq0 : 0 < q) (hqν : q < ν₀) :
    min (α * θ / q) (2 * (1 - θ) / (ν₀ - q)) ≤ max α 2 / ν₀ := by
  have hν0 : 0 < ν₀ := lt_trans hq0 hqν
  have hνq : 0 < ν₀ - q := sub_pos.mpr hqν
  by_contra hlt
  push Not at hlt
  rw [lt_min_iff] at hlt
  obtain ⟨h1, h2⟩ := hlt
  have h1' : max α 2 * q < α * θ * ν₀ := by
    have := (div_lt_div_iff₀ hν0 hq0).mp h1
    linarith
  have h2' : max α 2 * (ν₀ - q) < 2 * (1 - θ) * ν₀ := by
    have := (div_lt_div_iff₀ hν0 hνq).mp h2
    linarith
  have hsum : max α 2 * ν₀ < (α * θ + 2 * (1 - θ)) * ν₀ := by linarith
  have hconv : α * θ + 2 * (1 - θ) ≤ max α 2 := by
    have hαm : α ≤ max α 2 := le_max_left α 2
    have h2m : 2 ≤ max α 2 := le_max_right α 2
    nlinarith
  nlinarith

private theorem reachable_of_walk_edges {G : SimpleGraph V} {S : Finset (Sym2 V)}
    {u v : V} (p : G.Walk u v) (hsub : ∀ e ∈ p.edges, e ∈ S) :
    (edgeGraph S).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih =>
    have hab_S : s(a, b) ∈ S := hsub s(a, b) (by simp)
    have hadj : (edgeGraph S).Adj a b := edgeGraph_adj_iff.mpr ⟨hab_S, hab.ne⟩
    exact hadj.reachable.trans (ih fun e he => hsub e (by simp [he]))

variable [Fintype V] [DecidableEq V]

private theorem sum_le_of_prefix_le {α : Type*} [DecidableEq α] {S A B : Finset α}
    {d : α → ℝ} (hBS : B ⊆ S) (hcard : A.card = B.card)
    (hle : ∀ a ∈ A, ∀ b ∈ S \ A, d a ≤ d b) :
    ∑ a ∈ A, d a ≤ ∑ b ∈ B, d b := by
  have hcard_diff : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  have hA : ∑ a ∈ A, d a = ∑ a ∈ A \ B, d a + ∑ x ∈ A ∩ B, d x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ b ∈ B, d b = ∑ b ∈ B \ A, d b + ∑ x ∈ A ∩ B, d x := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hA, hB]
  suffices hdiff : ∑ a ∈ A \ B, d a ≤ ∑ b ∈ B \ A, d b by linarith
  by_cases hne : (A \ B).Nonempty
  · obtain ⟨a₀, ha₀, ha₀_max⟩ := Finset.exists_max_image (A \ B) d hne
    have h1 : ∑ a ∈ A \ B, d a ≤ (A \ B).card • d a₀ :=
      Finset.sum_le_card_nsmul (A \ B) d (d a₀) ha₀_max
    have h2 : (B \ A).card • d a₀ ≤ ∑ b ∈ B \ A, d b := by
      refine Finset.card_nsmul_le_sum (B \ A) d (d a₀) fun b hb => ?_
      rw [Finset.mem_sdiff] at ha₀ hb
      exact hle a₀ ha₀.1 b (Finset.mem_sdiff.mpr ⟨hBS hb.1, hb.2⟩)
    rw [hcard_diff] at h1
    exact h1.trans h2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hne' : B \ A = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_diff, hne, Finset.card_empty])
    rw [hne, hne']

/-- Shortest-path Klein–Ravi spider candidate rooted at `r` connecting `m` closest reachable
terminals in `T = terminals ℱ`. -/
noncomputable def krSpiderCandidate (G : SimpleGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e)
    (ℱ : Set (Finset V)) (r : V) (m : ℕ) : Finset (Sym2 V) := by
  classical
  let reachT : Finset V := (terminals ℱ).filter (fun t => G.Reachable r t)
  let sp (t : V) (ht : G.Reachable r t) : G.Walk r t := (exists_shortest_path hc ht).choose
  let dist (t : V) : ℝ :=
    if ht : G.Reachable r t then walkRealCost c (sp t ht) else 0
  let sorted : List V := reachT.toList.mergeSort (fun a b => decide (dist a ≤ dist b))
  let chosen : Finset V := (sorted.take m).toFinset
  exact chosen.biUnion (fun t =>
    if ht : G.Reachable r t then (sp t ht).edges.toFinset else ∅)

private theorem krSpiderCandidate_props {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {S_star : Finset (Sym2 V)} {r : V} (hsp : IsTSpider G (terminals ℱ) S_star r) :
    let m := (edgeVerts S_star ∩ terminals ℱ).card
    let S_cand := krSpiderCandidate G c hc ℱ r m
    (∀ e ∈ S_cand, e ∈ G.edgeSet) ∧
    1 ≤ coreReduction ℱ S_cand ∧
    (m : ℝ) / 2 ≤ (coreReduction ℱ S_cand : ℝ) ∧
    edgeSetCost c S_cand ≤ edgeSetCost c S_star := by
  classical
  intro m S_cand
  obtain ⟨hSpider, _, _, hm2⟩ := isTSpider_iff.mp hsp
  obtain ⟨hSG, hr_mem, _, hTree, _⟩ := isSpider_iff.mp hSpider
  let reachT : Finset V := (terminals ℱ).filter (fun t => G.Reachable r t)
  let sp (t : V) (ht : G.Reachable r t) : G.Walk r t := (exists_shortest_path hc ht).choose
  have hsp_min : ∀ (t : V) (ht : G.Reachable r t) (q : G.Walk r t),
      walkRealCost c (sp t ht) ≤ walkRealCost c q :=
    fun t ht => (exists_shortest_path hc ht).choose_spec.2
  let dist (t : V) : ℝ :=
    if ht : G.Reachable r t then walkRealCost c (sp t ht) else 0
  let leR : V → V → Bool := fun a b => decide (dist a ≤ dist b)
  let sorted : List V := reachT.toList.mergeSort leR
  let chosen : Finset V := (sorted.take m).toFinset
  have hS_cand_eq : S_cand = chosen.biUnion (fun t =>
      if ht : G.Reachable r t then (sp t ht).edges.toFinset else ∅) := by
    rfl
  let K_orig : Finset V := edgeVerts S_star ∩ terminals ℱ
  have hK_sub_reach : K_orig ⊆ reachT := by
    intro t ht
    rw [Finset.mem_inter] at ht
    refine Finset.mem_filter.mpr ⟨ht.2, ?_⟩
    have hreachS : (edgeGraph S_star).Reachable r t :=
      (hTree.connected ⟨r, hr_mem⟩ ⟨t, ht.1⟩).map
        (SimpleGraph.Embedding.induce (G := edgeGraph S_star) (edgeVerts S_star : Set V)).toHom
    exact hreachS.mono (edgeGraph_le_of_subset hSG)
  have hm_le : m ≤ reachT.card := Finset.card_le_card hK_sub_reach
  have hperm : sorted.Perm reachT.toList := List.mergeSort_perm reachT.toList leR
  have hnodup : sorted.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList reachT)
  have hsorted_len : sorted.length = reachT.card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hchosen_sub_reach : chosen ⊆ reachT := by
    intro t ht
    rw [List.mem_toFinset] at ht
    have hmem : t ∈ sorted := List.mem_of_mem_take ht
    exact Finset.mem_toList.mp (hperm.mem_iff.mp hmem)
  have hchosen_card : chosen.card = m := by
    rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, hsorted_len, min_eq_left hm_le]
  have hchosen_sub_T : chosen ⊆ terminals ℱ :=
    hchosen_sub_reach.trans (Finset.filter_subset _ _)
  have hpairwise : sorted.Pairwise (fun a b => leR a b = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [leR, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b => by
        simp only [leR, Bool.or_eq_true, decide_eq_true_eq]; exact le_total (dist a) (dist b))
      reachT.toList
  have hprefix_le : ∀ a ∈ chosen, ∀ b ∈ reachT \ chosen, dist a ≤ dist b := by
    intro a ha b hb
    rw [Finset.mem_sdiff] at hb
    have ha_take : a ∈ sorted.take m := List.mem_toFinset.mp ha
    have hb_mem : b ∈ sorted := hperm.mem_iff.mpr (Finset.mem_toList.mpr hb.1)
    have hb_not_take : b ∉ sorted.take m := fun h => hb.2 (List.mem_toFinset.mpr h)
    have hsplit := List.take_append_drop m sorted
    have hb_drop : b ∈ sorted.drop m := by
      rw [← hsplit, List.mem_append] at hb_mem
      exact hb_mem.resolve_left hb_not_take
    rw [← hsplit, List.pairwise_append] at hpairwise
    have hle := hpairwise.2.2 a ha_take b hb_drop
    simpa [leR] using hle
  have hS_sub_G : ∀ e ∈ S_cand, e ∈ G.edgeSet := by
    intro e he
    rw [hS_cand_eq, Finset.mem_biUnion] at he
    obtain ⟨t, _, het⟩ := he
    split_ifs at het with ht
    · exact SimpleGraph.Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp het)
    · simp at het
  have hconn_chosen : ∀ x ∈ chosen, ∀ y ∈ chosen, (edgeGraph S_cand).Reachable x y := by
    have hreach_r : ∀ t ∈ chosen, (edgeGraph S_cand).Reachable r t := by
      intro t ht
      have hrt : G.Reachable r t := (Finset.mem_filter.mp (hchosen_sub_reach ht)).2
      have hedges_sub : (sp t hrt).edges.toFinset ⊆ S_cand := by
        intro e he
        rw [hS_cand_eq, Finset.mem_biUnion]
        refine ⟨t, ht, ?_⟩
        split_ifs
        exact he
      exact reachable_of_walk_edges (sp t hrt) fun e he =>
        hedges_sub (List.mem_toFinset.mpr he)
    intro x hx y hy
    exact (hreach_r x hx).symm.trans (hreach_r y hy)
  have hchosen_ge2 : 2 ≤ chosen.card := hchosen_card ▸ hm2
  have hred_nat := coreReduction_ge_of_connected_terminals hℱ hempty hchosen_sub_T hchosen_ge2
    hconn_chosen
  have hred_half := half_le_coreReduction_of_connected_terminals hℱ hempty hchosen_sub_T hchosen_ge2
    hconn_chosen
  have hcost_chosen : edgeSetCost c S_cand ≤ ∑ t ∈ chosen, dist t := by
    rw [hS_cand_eq, edgeSetCost_eq_sum]
    have hbi : ∑ e ∈ chosen.biUnion (fun t =>
          if ht : G.Reachable r t then (sp t ht).edges.toFinset else ∅), c e ≤
        ∑ t ∈ chosen, ∑ e ∈ (if ht : G.Reachable r t then (sp t ht).edges.toFinset else ∅),
          c e := by
      clear * - hc
      induction chosen using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 := Finset.sum_union_inter
          (s₁ := if ht : G.Reachable r a then (sp a ht).edges.toFinset else ∅)
          (s₂ := s.biUnion (fun t =>
            if ht : G.Reachable r t then (sp t ht).edges.toFinset else ∅)) (f := c)
        have h2 : 0 ≤ ∑ e ∈ (if ht : G.Reachable r a then (sp a ht).edges.toFinset else ∅) ∩
            s.biUnion (fun t =>
              if ht : G.Reachable r t then (sp t ht).edges.toFinset else ∅), c e :=
          Finset.sum_nonneg fun e _ => hc e
        linarith
    refine hbi.trans (Finset.sum_le_sum fun t ht => ?_)
    have hrt : G.Reachable r t := (Finset.mem_filter.mp (hchosen_sub_reach ht)).2
    simp only [dist]
    split_ifs
    rw [← edgeSetCost_eq_sum]
    exact edgeSetCost_toFinset_le_walkRealCost hc (sp t hrt)
  have hsum_chosen_le : ∑ t ∈ chosen, dist t ≤ ∑ t ∈ K_orig, dist t :=
    sum_le_of_prefix_le hK_sub_reach hchosen_card hprefix_le
  obtain ⟨leg, hleg_cost⟩ := sum_spider_leg_costs_le hc hsp
  have hsum_K_le : ∑ t ∈ K_orig, dist t ≤ edgeSetCost c S_star := by
    have hdist_r : dist r = 0 := by
      have hrr : G.Reachable r r := SimpleGraph.Reachable.refl r
      simp only [dist]
      split_ifs
      have hle := hsp_min r hrr SimpleGraph.Walk.nil
      have hge : 0 ≤ walkRealCost c (sp r hrr) := by
        have h1 := edgeSetCost_toFinset_le_walkRealCost hc (sp r hrr)
        have h2 : 0 ≤ edgeSetCost c (sp r hrr).edges.toFinset := by
          rw [edgeSetCost_eq_sum]; exact Finset.sum_nonneg fun e _ => hc e
        linarith
      have hnil : walkRealCost c (SimpleGraph.Walk.nil (G := G) (u := r)) = 0 := by
        rw [walkRealCost_eq_sum_toFinset_of_isPath c SimpleGraph.Walk.IsPath.nil]
        simp [edgeSetCost_empty]
      linarith
    have hsplit_K : ∑ t ∈ K_orig, dist t = ∑ t ∈ K_orig.erase r, dist t := by
      by_cases hrK : r ∈ K_orig
      · rw [← Finset.add_sum_erase K_orig dist hrK, hdist_r, zero_add]
      · rw [Finset.erase_eq_of_notMem hrK]
    rw [hsplit_K]
    have hle_legs : ∑ t ∈ K_orig.erase r, dist t ≤
        ∑ t : ((K_orig.erase r : Finset V) : Set V), walkRealCost c (leg t.1 t.2) := by
      rw [← Finset.sum_attach (K_orig.erase r)]
      refine Finset.sum_le_sum fun t _ => ?_
      have hrt : G.Reachable r t.1 := ⟨leg t.1 t.2⟩
      simp only [dist]
      split_ifs
      exact hsp_min t.1 hrt (leg t.1 t.2)
    exact hle_legs.trans hleg_cost
  refine ⟨hS_sub_G, by omega, ?_, hcost_chosen.trans (hsum_chosen_le.trans hsum_K_le)⟩
  simpa [hchosen_card] using hred_half

/-- Explicit finite candidate pool for one step of Algorithm `alg:a` (`main.tex:562-610`):
union of the Assumption-2 restricted halo covers for every core and the `≤ |V| · τ` Klein–Ravi
shortest-path spider candidates. -/
noncomputable def densityCandidatePool (G : SimpleGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e)
    (ℱ : Set (Finset V)) (haloAlg : ∀ t ∈ terminals ℱ, Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) := by
  classical
  let haloCands : Finset (Finset (Sym2 V)) :=
    (terminals ℱ).attach.image (fun t => haloAlg t.1 t.2)
  let krCands : Finset (Finset (Sym2 V)) :=
    (Finset.univ.product (Finset.Icc 2 (terminals ℱ).card)).image
      (fun p => krSpiderCandidate G c hc ℱ p.1 p.2)
  exact (haloCands ∪ krCands).filter (fun S =>
    (∀ e ∈ S, e ∈ G.edgeSet) ∧ 1 ≤ coreReduction ℱ S)

/-- **Lemma `l:density`** (`main.tex:562-610`): for a disjointness-compliable family `ℱ` with
`∅ ∉ ℱ` and `ν₀ = numCores ℱ ∅ ≥ 1`, given an `α`-approximate restricted halo-cover algorithm
`haloAlg` (`α ≥ 1`, Assumption 2), the minimum-density candidate `S` in `densityCandidatePool`
satisfies `S ⊆ E(G)`, `Δ(S) ≥ 1`, `σ(S) ≤ max α 2 * (c(J_opt) / ν₀)`, and additionally
`c(S) ≤ α * c(J_opt)` whenever `ν₀ = 1`. -/
theorem exists_density_step {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {α : ℝ} (hα : 1 ≤ α)
    (haloAlg : ∀ t ∈ terminals ℱ, Finset (Sym2 V))
    (hhalo : ∀ (t : V) (ht : t ∈ terminals ℱ),
      (∃ R : Finset (Sym2 V), IsRestrictedCover G ℱ {t} R) →
      IsRestrictedCover G ℱ {t} (haloAlg t ht) ∧
      ∀ R : Finset (Sym2 V), IsRestrictedCover G ℱ {t} R →
        edgeSetCost c (haloAlg t ht) ≤ α * edgeSetCost c R)
    (hν : 1 ≤ numCores ℱ ∅)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover G ℱ J) :
    ∃ S ∈ densityCandidatePool G c hc ℱ haloAlg,
      (∀ e ∈ S, e ∈ G.edgeSet) ∧
      1 ≤ coreReduction ℱ S ∧
      ∀ J_opt : Finset (Sym2 V), IsFeasibleCover G ℱ J_opt →
        density c ℱ S ≤ max α 2 * (edgeSetCost c J_opt / (numCores ℱ ∅ : ℝ)) ∧
        (numCores ℱ ∅ = 1 → edgeSetCost c S ≤ α * edgeSetCost c J_opt) := by
  classical
  obtain ⟨Jstar, hJstar⟩ := exists_isMinimalOptimalCover hc hfeas
  obtain ⟨hJstar_opt, hJstar_min⟩ := isMinimalOptimalCover_iff.mp hJstar
  obtain ⟨hJstar_feas, hJstar_le⟩ := isOptimalCover_iff.mp hJstar_opt
  obtain ⟨hJstar_G, hJstar_cov⟩ := isFeasibleCover_iff.mp hJstar_feas
  have hacyc : (edgeGraph Jstar).IsAcyclic := minimal_cover_isAcyclic hJstar_min
  let _ : Fintype (edgeGraph Jstar).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph Jstar))
  let T := terminals ℱ
  have hν_eq : numCores ℱ ∅ = T.card := numCores_empty_eq_card_terminals hℱ hempty
  let Comps₁ : Finset (edgeGraph Jstar).ConnectedComponent :=
    Finset.univ.filter (fun comp => (compVerts Jstar comp ∩ T).card = 1)
  let Comps₂ : Finset (edgeGraph Jstar).ConnectedComponent :=
    Finset.univ.filter (fun comp => 2 ≤ (compVerts Jstar comp ∩ T).card)
  have hDisj₁₂ : Disjoint Comps₁ Comps₂ := by
    rw [Finset.disjoint_left]
    intro comp h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hsum_T : ∑ comp ∈ Comps₁, (compVerts Jstar comp ∩ T).card +
      ∑ comp ∈ Comps₂, (compVerts Jstar comp ∩ T).card = T.card := by
    rw [← Finset.sum_union hDisj₁₂, ← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, ht⟩; exact ht
      · intro ht
        let comp := (edgeGraph Jstar).connectedComponentMk t
        have ht_in : t ∈ compVerts Jstar comp ∩ T :=
          Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, ht⟩
        have hpos : 1 ≤ (compVerts Jstar comp ∩ T).card := Finset.card_pos.mpr ⟨t, ht_in⟩
        refine ⟨comp, ?_, mem_compVerts_iff.mpr rfl, ht⟩
        by_cases h1 : (compVerts Jstar comp ∩ T).card = 1
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      have h1 := mem_compVerts_iff.mp (Finset.mem_inter.mp ht₁).1
      have h2 := mem_compVerts_iff.mp (Finset.mem_inter.mp ht₂).1
      exact hne (h1.symm.trans h2)
  have hsum_cost : ∑ comp ∈ Comps₁, edgeSetCost c (compEdges Jstar comp) +
      ∑ comp ∈ Comps₂, edgeSetCost c (compEdges Jstar comp) ≤ edgeSetCost c Jstar := by
    rw [← Finset.sum_union hDisj₁₂, edgeSetCost_eq_sum]
    have hdisjE : ((Comps₁ ∪ Comps₂ : Finset _) : Set _).PairwiseDisjoint
        (fun comp => compEdges Jstar comp) := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨_, hv₁⟩ := mem_compEdges_iff.mp he₁
      obtain ⟨_, hv₂⟩ := mem_compEdges_iff.mp he₂
      induction e using Sym2.ind with
      | _ u v =>
        have h1 := mem_compVerts_iff.mp (hv₁ u (Sym2.mem_mk_left u v))
        have h2 := mem_compVerts_iff.mp (hv₂ u (Sym2.mem_mk_left u v))
        exact hne (h1.symm.trans h2)
    calc ∑ comp ∈ Comps₁ ∪ Comps₂, edgeSetCost c (compEdges Jstar comp)
        = ∑ comp ∈ Comps₁ ∪ Comps₂, ∑ e ∈ compEdges Jstar comp, c e :=
          Finset.sum_congr rfl fun comp _ => edgeSetCost_eq_sum c _
      _ = ∑ e ∈ (Comps₁ ∪ Comps₂).biUnion (fun comp => compEdges Jstar comp), c e :=
          (Finset.sum_biUnion hdisjE).symm
      _ ≤ ∑ e ∈ Jstar, c e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hc e)
          intro e he
          obtain ⟨comp, _, hce⟩ := Finset.mem_biUnion.mp he
          exact (mem_compEdges_iff.mp hce).1
  let Pool := densityCandidatePool G c hc ℱ haloAlg
  have hComps₁_cand : ∀ comp ∈ Comps₁, ∃ S ∈ Pool,
      edgeSetCost c S ≤ α * edgeSetCost c (compEdges Jstar comp) ∧
      1 ≤ coreReduction ℱ S := by
    intro comp hcomp
    have hcard1 : (compVerts Jstar comp ∩ T).card = 1 := (Finset.mem_filter.mp hcomp).2
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hcard1
    have ht_in : t ∈ compVerts Jstar comp ∩ T := ht_eq ▸ Finset.mem_singleton_self t
    have htT : t ∈ T := (Finset.mem_inter.mp ht_in).2
    have hrest : IsRestrictedCover G ℱ {t} (compEdges Jstar comp) :=
      component_unique_terminal_restricted_cover hℱ hJstar_min comp ht_eq
    obtain ⟨hS_rest, hS_le⟩ := hhalo t htT ⟨compEdges Jstar comp, hrest⟩
    have hS_G : ∀ e ∈ haloAlg t htT, e ∈ G.edgeSet :=
      (isFeasibleCover_iff.mp (isRestrictedCover_iff.mp hS_rest).1).1
    have hS_cov : CoversFamily (haloFamily ℱ {t}) (haloAlg t htT) :=
      (isFeasibleCover_iff.mp (isRestrictedCover_iff.mp hS_rest).1).2
    have hS_red : 1 ≤ coreReduction ℱ (haloAlg t htT) :=
      coreReduction_ge_one_of_covers_halo hℱ hempty htT hS_cov
    refine ⟨haloAlg t htT, ?_, hS_le (compEdges Jstar comp) hrest, hS_red⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, hS_G, hS_red⟩
    exact Finset.mem_image.mpr ⟨⟨t, htT⟩, Finset.mem_attach _ _, rfl⟩
  have hComps₂_decomp : ∀ comp ∈ Comps₂, ∃ 𝒮 : Finset (Finset (Sym2 V) × V),
      (∀ p ∈ 𝒮, IsTSpider G T p.1 p.2 ∧ p.1 ⊆ compEdges Jstar comp) ∧
      ∑ p ∈ 𝒮, edgeSetCost c p.1 ≤ edgeSetCost c (compEdges Jstar comp) ∧
      ∑ p ∈ 𝒮, (edgeVerts p.1 ∩ T).card = (compVerts Jstar comp ∩ T).card ∧
      𝒮.Nonempty := by
    intro comp hcomp
    have hcard2 : 2 ≤ (compVerts Jstar comp ∩ T).card := (Finset.mem_filter.mp hcomp).2
    have hce_G : ∀ e ∈ compEdges Jstar comp, e ∈ G.edgeSet :=
      fun e he => hJstar_G e (mem_compEdges_iff.mp he).1
    have htree_comp : ((edgeGraph Jstar).induce (compVerts Jstar comp : Set V)).IsTree :=
      component_isTree hJstar_min comp
    have hind_eq : (edgeGraph (compEdges Jstar comp)).induce (compVerts Jstar comp : Set V) =
        (edgeGraph Jstar).induce (compVerts Jstar comp : Set V) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, edgeGraph_adj_iff, mem_compEdges_iff]
      constructor
      · rintro ⟨⟨he, _⟩, hne⟩; exact ⟨he, hne⟩
      · rintro ⟨he, hne⟩
        refine ⟨⟨he, fun w hw => ?_⟩, hne⟩
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hu
        · exact hv
    have htree_ce : ((edgeGraph (compEdges Jstar comp)).induce
        (compVerts Jstar comp : Set V)).IsTree := by
      rw [hind_eq]; exact htree_comp
    obtain ⟨𝒮, h𝒮_sp, h𝒮_disj, h𝒮_cov⟩ :=
      klein_ravi_spider_decomposition hce_G htree_ce Finset.inter_subset_left hcard2
    have h𝒮_T : ∀ p ∈ 𝒮, IsTSpider G T p.1 p.2 ∧ p.1 ⊆ compEdges Jstar comp := by
      intro p hp
      obtain ⟨hsp', hsubH, hsubV⟩ := h𝒮_sp p hp
      refine ⟨?_, hsubH⟩
      rw [isTSpider_iff] at hsp' ⊢
      refine ⟨hsp'.1, fun v hv hvT =>
          hsp'.2.1 v hv (Finset.mem_inter.mpr ⟨hsubV hv, hvT⟩),
        fun v hv hvr hd => (Finset.mem_inter.mp (hsp'.2.2.1 v hv hvr hd)).2, ?_⟩
      have hEqInt : edgeVerts p.1 ∩ (compVerts Jstar comp ∩ T) = edgeVerts p.1 ∩ T := by
        ext w; simp only [Finset.mem_inter]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsubV h1, h3⟩⟩
      rw [← hEqInt]; exact hsp'.2.2.2
    have h𝒮_edge_disj : (𝒮 : Set (Finset (Sym2 V) × V)).PairwiseDisjoint (fun p => p.1) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have hvdisj := h𝒮_disj hp₁ hp₂ hne
      induction e using Sym2.ind with
      | _ u v =>
        exact Finset.disjoint_left.mp hvdisj
          (mem_edgeVerts_iff.mpr ⟨s(u, v), he₁, Sym2.mem_mk_left u v⟩)
          (mem_edgeVerts_iff.mpr ⟨s(u, v), he₂, Sym2.mem_mk_left u v⟩)
    have hcost_le : ∑ p ∈ 𝒮, edgeSetCost c p.1 ≤ edgeSetCost c (compEdges Jstar comp) := by
      rw [edgeSetCost_eq_sum]
      calc ∑ p ∈ 𝒮, edgeSetCost c p.1
          = ∑ p ∈ 𝒮, ∑ e ∈ p.1, c e := Finset.sum_congr rfl fun p _ => edgeSetCost_eq_sum c p.1
        _ = ∑ e ∈ 𝒮.biUnion (fun p => p.1), c e := (Finset.sum_biUnion h𝒮_edge_disj).symm
        _ ≤ ∑ e ∈ compEdges Jstar comp, c e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hc e)
            intro e he
            obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp he
            exact (h𝒮_T p hp).2 hep
    have hterm_eq : ∑ p ∈ 𝒮, (edgeVerts p.1 ∩ T).card = (compVerts Jstar comp ∩ T).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨p, hp, htp, htT⟩
          exact ⟨(h𝒮_sp p hp).2.2 htp, htT⟩
        · intro ht
          obtain ⟨p, hp, htp⟩ := h𝒮_cov t (Finset.mem_inter.mpr ht)
          exact ⟨p, hp, htp, ht.2⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (h𝒮_disj hp₁ hp₂ hne)
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < (compVerts Jstar comp ∩ T).card)
    obtain ⟨p₀, hp₀, _⟩ := h𝒮_cov t₀ ht₀
    exact ⟨𝒮, h𝒮_T, hcost_le, hterm_eq, ⟨p₀, hp₀⟩⟩
  have hPool_ne : Pool.Nonempty := by
    have hT_pos : 0 < T.card := by omega
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hT_pos
    let comp := (edgeGraph Jstar).connectedComponentMk t₀
    have ht₀_in : t₀ ∈ compVerts Jstar comp ∩ T :=
      Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, ht₀⟩
    have hpos : 1 ≤ (compVerts Jstar comp ∩ T).card := Finset.card_pos.mpr ⟨t₀, ht₀_in⟩
    by_cases h1 : (compVerts Jstar comp ∩ T).card = 1
    · obtain ⟨S, hS_pool, _, _⟩ := hComps₁_cand comp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      exact ⟨S, hS_pool⟩
    · obtain ⟨𝒮, h𝒮_T, _, _, ⟨p₀, hp₀⟩⟩ :=
        hComps₂_decomp comp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hsp₀ := (h𝒮_T p₀ hp₀).1
      obtain ⟨hG_c, hred_c, _, _⟩ := krSpiderCandidate_props hc hℱ hempty hsp₀
      let m := (edgeVerts p₀.1 ∩ T).card
      have hm2 : 2 ≤ m := (isTSpider_iff.mp hsp₀).2.2.2
      have hmT : m ≤ T.card := Finset.card_le_card Finset.inter_subset_right
      refine ⟨krSpiderCandidate G c hc ℱ p₀.2 m, Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ ?_, hG_c, hred_c⟩⟩
      exact Finset.mem_image.mpr ⟨(p₀.2, m),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm2, hmT⟩⟩, rfl⟩
  obtain ⟨S_best, hS_best_pool, hS_best_min⟩ :=
    Finset.exists_min_image Pool (density c ℱ) hPool_ne
  obtain ⟨_, hS_best_G, hS_best_red⟩ := Finset.mem_filter.mp hS_best_pool
  refine ⟨S_best, hS_best_pool, hS_best_G, hS_best_red, fun J_opt hJ_opt => ?_⟩
  have hopt_le : edgeSetCost c Jstar ≤ edgeSetCost c J_opt := hJstar_le J_opt hJ_opt
  have hopt_nonneg : 0 ≤ edgeSetCost c Jstar := by
    rw [edgeSetCost_eq_sum]; exact Finset.sum_nonneg fun e _ => hc e
  have hν_pos : (0 : ℝ) < (numCores ℱ ∅ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_nonneg : 0 ≤ max α 2 := le_trans (by norm_num) (le_max_right α 2)
  have hρ_ge_α : α ≤ max α 2 := le_max_left α 2
  have hρ_ge_2 : (2 : ℝ) ≤ max α 2 := le_max_right α 2
  constructor
  · suffices hstar : density c ℱ S_best ≤ max α 2 * (edgeSetCost c Jstar / (numCores ℱ ∅ : ℝ)) by
      exact hstar.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hopt_le (le_of_lt hν_pos)) hρ_nonneg)
    by_contra hlt
    push Not at hlt
    have hall : ∀ S ∈ Pool,
        max α 2 * edgeSetCost c Jstar * (coreReduction ℱ S : ℝ) <
          edgeSetCost c S * (numCores ℱ ∅ : ℝ) := by
      intro S hS
      have hgt : max α 2 * (edgeSetCost c Jstar / (numCores ℱ ∅ : ℝ)) < density c ℱ S :=
        lt_of_lt_of_le hlt (hS_best_min S hS)
      rw [density_eq] at hgt
      have hΔpos : (0 : ℝ) < (coreReduction ℱ S : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_filter.mp hS).2.2; omega)
      have h1 : max α 2 * edgeSetCost c Jstar / (numCores ℱ ∅ : ℝ) <
          edgeSetCost c S / (coreReduction ℱ S : ℝ) := by
        simpa [mul_div_assoc] using hgt
      exact (div_lt_div_iff₀ hν_pos hΔpos).mp h1
    have hlt₁ : ∀ comp ∈ Comps₁,
        edgeSetCost c Jstar * ((compVerts Jstar comp ∩ T).card : ℝ) <
          edgeSetCost c (compEdges Jstar comp) * (numCores ℱ ∅ : ℝ) := by
      intro comp hcomp
      obtain ⟨S, hS_pool, hS_cost, hS_red⟩ := hComps₁_cand comp hcomp
      have hgt := hall S hS_pool
      have hcard1 : ((compVerts Jstar comp ∩ T).card : ℝ) = 1 := by
        rw [(Finset.mem_filter.mp hcomp).2]; norm_num
      have hred1 : (1 : ℝ) ≤ (coreReduction ℱ S : ℝ) := Nat.one_le_cast.mpr hS_red
      have hα_pos : 0 < α := by linarith
      have h1 : α * edgeSetCost c Jstar <
          α * (edgeSetCost c (compEdges Jstar comp) * (numCores ℱ ∅ : ℝ)) := by
        calc α * edgeSetCost c Jstar
            ≤ max α 2 * edgeSetCost c Jstar := mul_le_mul_of_nonneg_right hρ_ge_α hopt_nonneg
          _ ≤ max α 2 * edgeSetCost c Jstar * (coreReduction ℱ S : ℝ) :=
              le_mul_of_one_le_right (mul_nonneg hρ_nonneg hopt_nonneg) hred1
          _ < edgeSetCost c S * (numCores ℱ ∅ : ℝ) := hgt
          _ ≤ (α * edgeSetCost c (compEdges Jstar comp)) * (numCores ℱ ∅ : ℝ) :=
              mul_le_mul_of_nonneg_right hS_cost (le_of_lt hν_pos)
          _ = α * (edgeSetCost c (compEdges Jstar comp) * (numCores ℱ ∅ : ℝ)) := by ring
      rw [hcard1, mul_one]
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hα_pos)
    have hlt₂ : ∀ comp ∈ Comps₂,
        edgeSetCost c Jstar * ((compVerts Jstar comp ∩ T).card : ℝ) <
          edgeSetCost c (compEdges Jstar comp) * (numCores ℱ ∅ : ℝ) := by
      intro comp hcomp
      obtain ⟨𝒮, h𝒮_T, h𝒮_cost, h𝒮_term, h𝒮_ne⟩ := hComps₂_decomp comp hcomp
      have hsp_lt : ∀ p ∈ 𝒮,
          edgeSetCost c Jstar * ((edgeVerts p.1 ∩ T).card : ℝ) <
            edgeSetCost c p.1 * (numCores ℱ ∅ : ℝ) := by
        intro p hp
        have hsp := (h𝒮_T p hp).1
        obtain ⟨hG_c, hred_c, hhalf_c, hcost_c⟩ := krSpiderCandidate_props hc hℱ hempty hsp
        let m := (edgeVerts p.1 ∩ T).card
        have hm2 : 2 ≤ m := (isTSpider_iff.mp hsp).2.2.2
        have hmT : m ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        have hS_pool : krSpiderCandidate G c hc ℱ p.2 m ∈ Pool :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p.2, m),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm2, hmT⟩⟩, rfl⟩),
            hG_c, hred_c⟩
        have hgt := hall _ hS_pool
        have h2m : (m : ℝ) ≤ 2 * (coreReduction ℱ (krSpiderCandidate G c hc ℱ p.2 m) : ℝ) := by
          linarith
        have h1 : 2 * (edgeSetCost c Jstar * (m : ℝ)) <
            2 * (edgeSetCost c p.1 * (numCores ℱ ∅ : ℝ)) := by
          calc 2 * (edgeSetCost c Jstar * (m : ℝ))
              ≤ 2 * (edgeSetCost c Jstar *
                  (2 * (coreReduction ℱ (krSpiderCandidate G c hc ℱ p.2 m) : ℝ))) := by
                have := mul_le_mul_of_nonneg_left h2m hopt_nonneg
                linarith
            _ = 2 * (2 * edgeSetCost c Jstar *
                  (coreReduction ℱ (krSpiderCandidate G c hc ℱ p.2 m) : ℝ)) := by ring
            _ ≤ 2 * (max α 2 * edgeSetCost c Jstar *
                  (coreReduction ℱ (krSpiderCandidate G c hc ℱ p.2 m) : ℝ)) := by
                have hred_nn : (0 : ℝ) ≤
                    (coreReduction ℱ (krSpiderCandidate G c hc ℱ p.2 m) : ℝ) :=
                  Nat.cast_nonneg _
                have := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hρ_ge_2 hopt_nonneg) hred_nn
                linarith
            _ < 2 * (edgeSetCost c (krSpiderCandidate G c hc ℱ p.2 m) * (numCores ℱ ∅ : ℝ)) := by
                linarith
            _ ≤ 2 * (edgeSetCost c p.1 * (numCores ℱ ∅ : ℝ)) := by
                have := mul_le_mul_of_nonneg_right hcost_c (le_of_lt hν_pos)
                linarith
        linarith
      have hsum_sp := Finset.sum_lt_sum_of_nonempty h𝒮_ne hsp_lt
      rw [← Finset.mul_sum, ← Finset.sum_mul] at hsum_sp
      have hcast_term : ∑ p ∈ 𝒮, ((edgeVerts p.1 ∩ T).card : ℝ) =
          ((compVerts Jstar comp ∩ T).card : ℝ) := by
        rw [← Nat.cast_sum, h𝒮_term]
      rw [hcast_term] at hsum_sp
      exact lt_of_lt_of_le hsum_sp (mul_le_mul_of_nonneg_right h𝒮_cost (le_of_lt hν_pos))
    have hUnion_ne : (Comps₁ ∪ Comps₂).Nonempty := by
      have hT_pos : 0 < T.card := by omega
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hT_pos
      let comp := (edgeGraph Jstar).connectedComponentMk t₀
      have hpos : 1 ≤ (compVerts Jstar comp ∩ T).card :=
        Finset.card_pos.mpr ⟨t₀, Finset.mem_inter.mpr ⟨mem_compVerts_iff.mpr rfl, ht₀⟩⟩
      by_cases h1 : (compVerts Jstar comp ∩ T).card = 1
      · exact ⟨comp, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
      · exact ⟨comp, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)⟩
    have hsum_all := Finset.sum_lt_sum_of_nonempty hUnion_ne (fun comp hcomp => by
      rcases Finset.mem_union.mp hcomp with h1 | h2
      · exact hlt₁ comp h1
      · exact hlt₂ comp h2)
    rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_union hDisj₁₂,
      Finset.sum_union hDisj₁₂] at hsum_all
    have hcast_T : ∑ comp ∈ Comps₁, ((compVerts Jstar comp ∩ T).card : ℝ) +
        ∑ comp ∈ Comps₂, ((compVerts Jstar comp ∩ T).card : ℝ) = (numCores ℱ ∅ : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, hsum_T, hν_eq]
    rw [hcast_T] at hsum_all
    have hle_tot : (∑ comp ∈ Comps₁, edgeSetCost c (compEdges Jstar comp) +
        ∑ comp ∈ Comps₂, edgeSetCost c (compEdges Jstar comp)) * (numCores ℱ ∅ : ℝ) ≤
        edgeSetCost c Jstar * (numCores ℱ ∅ : ℝ) :=
      mul_le_mul_of_nonneg_right hsum_cost (le_of_lt hν_pos)
    linarith
  · intro hν1
    have hT1 : T.card = 1 := by omega
    obtain ⟨t₀, ht₀_eq⟩ := Finset.card_eq_one.mp hT1
    have ht₀T : t₀ ∈ T := ht₀_eq ▸ Finset.mem_singleton_self t₀
    have hrest_opt : IsRestrictedCover G ℱ {t₀} J_opt := by
      rw [isRestrictedCover_iff]
      refine ⟨isFeasibleCover_iff.mpr ⟨(isFeasibleCover_iff.mp hJ_opt).1, ?_⟩,
        fun e _ C' hC' hne => ?_⟩
      · rw [coversFamily_iff]
        intro A hA
        exact (coversFamily_iff.mp (isFeasibleCover_iff.mp hJ_opt).2) A (mem_haloFamily_iff.mp hA).1
      · obtain ⟨u, rfl, huT⟩ := core_eq_singleton hℱ hempty hC'
        have hut : u = t₀ := Finset.mem_singleton.mp (ht₀_eq ▸ huT)
        exact (hne (by rw [hut])).elim
    obtain ⟨hS₀_rest, hS₀_le⟩ := hhalo t₀ ht₀T ⟨J_opt, hrest_opt⟩
    have hS₀_G : ∀ e ∈ haloAlg t₀ ht₀T, e ∈ G.edgeSet :=
      (isFeasibleCover_iff.mp (isRestrictedCover_iff.mp hS₀_rest).1).1
    have hS₀_cov : CoversFamily (haloFamily ℱ {t₀}) (haloAlg t₀ ht₀T) :=
      (isFeasibleCover_iff.mp (isRestrictedCover_iff.mp hS₀_rest).1).2
    have hS₀_red : 1 ≤ coreReduction ℱ (haloAlg t₀ ht₀T) :=
      coreReduction_ge_one_of_covers_halo hℱ hempty ht₀T hS₀_cov
    have hS₀_pool : haloAlg t₀ ht₀T ∈ Pool :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨t₀, ht₀T⟩, Finset.mem_attach _ _, rfl⟩), hS₀_G, hS₀_red⟩
    have hbest_le_S₀ : density c ℱ S_best ≤ density c ℱ (haloAlg t₀ ht₀T) :=
      hS_best_min _ hS₀_pool
    have hred_best_eq1 : coreReduction ℱ S_best = 1 := by
      have hle : coreReduction ℱ S_best ≤ numCores ℱ ∅ := by
        rw [coreReduction_eq]; exact Nat.sub_le _ _
      omega
    have hred_S₀_eq1 : coreReduction ℱ (haloAlg t₀ ht₀T) = 1 := by
      have hle : coreReduction ℱ (haloAlg t₀ ht₀T) ≤ numCores ℱ ∅ := by
        rw [coreReduction_eq]; exact Nat.sub_le _ _
      omega
    rw [density_eq, density_eq, hred_best_eq1, hred_S₀_eq1, Nat.cast_one, div_one, div_one]
      at hbest_le_S₀
    exact hbest_le_S₀.trans (hS₀_le J_opt hrest_opt)

end DensityLemma

section SpiderCoveringAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One iteration of Algorithm `alg:a` (`main.tex:624`) on the residual instance
`(G^J, c^J, ℱ^J)`, returning the lifted edge set `S_lift ⊆ E(G)` chosen by Lemma `l:density`. -/
noncomputable def spiderStep (G : SimpleGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e)
    (ℱ : Set (Finset V))
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (J : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  let _ : Fintype (edgeGraph J).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
  let hAlg' : ∀ c₀ ∈ terminals (residualFamily ℱ J),
      Finset (Sym2 (edgeGraph J).ConnectedComponent) := fun c₀ _ =>
    if h : IsCore (residualFamily ℱ J) {c₀} then haloAlg J c₀ h else ∅
  let Pool := densityCandidatePool (contractGraph G J) (contractCost G c J)
    (contractCost_nonneg hc J) (residualFamily ℱ J) hAlg'
  exact if hne : Pool.Nonempty then
    liftEdgeSet G c J
      (Finset.exists_min_image Pool (density (contractCost G c J) (residualFamily ℱ J)) hne).choose
  else ∅

/-- **Algorithm `alg:a` (`Spider-Covering Algorithm`)** (`main.tex:618-627`): starting from `J`,
repeatedly add `spiderStep` to `J` while `numCores ℱ J ≥ 1`, bounded by fuel `k`. -/
noncomputable def spiderCoveringLoop (G : SimpleGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e)
    (ℱ : Set (Finset V))
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent)) :
    ℕ → Finset (Sym2 V) → Finset (Sym2 V)
  | 0, J => J
  | k + 1, J =>
    if numCores ℱ J = 0 then J
    else spiderCoveringLoop G c hc ℱ haloAlg k (J ∪ spiderStep G c hc ℱ haloAlg J)

/-- **Algorithm `alg:a`** initialized at `J = ∅` with fuel `τ = numCores ℱ ∅`. -/
noncomputable def spiderCoveringAlg (G : SimpleGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e)
    (ℱ : Set (Finset V))
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent)) :
    Finset (Sym2 V) :=
  spiderCoveringLoop G c hc ℱ haloAlg (numCores ℱ ∅) ∅

/-- Real-valued single-step potential inequality: if `1 ≤ ν' < ν`, `ρ > 0`, `opt > 0`, and
`s / (ν - ν') ≤ ρ * opt / ν`, then `s ≤ ρ * opt * (Real.log ν - Real.log ν')`. -/
private theorem step_cost_le_log_diff {ν ν' : ℕ} {s ρ opt : ℝ}
    (hν' : 1 ≤ ν') (hlt : ν' < ν) (hρ : 0 < ρ) (hopt : 0 < opt)
    (hden : s / ((ν - ν' : ℕ) : ℝ) ≤ ρ * opt / (ν : ℝ)) :
    s ≤ ρ * opt * (Real.log (ν : ℝ) - Real.log (ν' : ℝ)) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hν'_pos : (0 : ℝ) < (ν' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_pos : (0 : ℝ) < ((ν - ν' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_eq : ((ν - ν' : ℕ) : ℝ) = (ν : ℝ) - (ν' : ℝ) := Nat.cast_sub (le_of_lt hlt)
  have hs_le : s ≤ ρ * opt * (((ν : ℝ) - (ν' : ℝ)) / (ν : ℝ)) := by
    have h1 := (div_le_iff₀ hdiff_pos).mp hden
    rw [hdiff_eq] at h1
    linarith [show ρ * opt / (ν : ℝ) * ((ν : ℝ) - (ν' : ℝ)) =
      ρ * opt * (((ν : ℝ) - (ν' : ℝ)) / (ν : ℝ)) by ring]
  have hratio_pos : 0 < (ν' : ℝ) / (ν : ℝ) := div_pos hν'_pos hν_pos
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div (ne_of_gt hν'_pos) (ne_of_gt hν_pos)] at hlog
  have hsub : ((ν : ℝ) - (ν' : ℝ)) / (ν : ℝ) ≤ Real.log (ν : ℝ) - Real.log (ν' : ℝ) := by
    have hEq : (ν' : ℝ) / (ν : ℝ) - 1 = -(((ν : ℝ) - (ν' : ℝ)) / (ν : ℝ)) := by
      field_simp
      ring
    linarith
  exact hs_le.trans (mul_le_mul_of_nonneg_left hsub (mul_nonneg (le_of_lt hρ) (le_of_lt hopt)))

/-- Last-step excess bound: for `α ≥ 1` and `ν ≥ 2`, `max α 2 * (1 - Real.log ν) ≤ α`. -/
private theorem last_step_excess_le {α : ℝ} (hα : 1 ≤ α) {ν : ℕ} (hν : 2 ≤ ν) :
    max α 2 * (1 - Real.log (ν : ℝ)) ≤ α := by
  have h2_le : (2 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hlog2 : Real.log 2 ≤ Real.log (ν : ℝ) := Real.log_le_log (by norm_num) h2_le
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hsub_lt : 1 - Real.log (ν : ℝ) < 1 / 2 := by linarith
  by_cases hα2 : α ≤ 2
  · rw [max_eq_right hα2]
    linarith
  · push Not at hα2
    rw [max_eq_left (le_of_lt hα2)]
    nlinarith

/-- Induction invariant for `spiderCoveringLoop`. -/
private theorem spiderCoveringLoop_spec {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {α : ℝ} (hα : 1 ≤ α)
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (hhalo : ∀ (J : Finset (Sym2 V)) (_hJG : ∀ e ∈ J, e ∈ G.edgeSet)
      (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
      (∃ R : Finset (Sym2 (edgeGraph J).ConnectedComponent),
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
      IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (haloAlg J c₀ hc₀) ∧
      ∀ R : Finset (Sym2 (edgeGraph J).ConnectedComponent),
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
        edgeSetCost (contractCost G c J) (haloAlg J c₀ hc₀) ≤
          α * edgeSetCost (contractCost G c J) R)
    {J_opt : Finset (Sym2 V)} (hopt_feas : IsFeasibleCover G ℱ J_opt) :
    ∀ (k : ℕ) (J : Finset (Sym2 V)),
      (∀ e ∈ J, e ∈ G.edgeSet) →
      numCores ℱ J ≤ k →
      let J_out := spiderCoveringLoop G c hc ℱ haloAlg k J
      IsFeasibleCover G ℱ J_out ∧
      (numCores ℱ J = 0 → J_out = J) ∧
      (1 ≤ numCores ℱ J →
        edgeSetCost c J_out ≤ edgeSetCost c J +
          (α + max α 2 * Real.log (numCores ℱ J : ℝ)) * edgeSetCost c J_opt) := by
  classical
  intro k
  induction k with
  | zero =>
    intro J hJG hle
    have hν0 : numCores ℱ J = 0 := by omega
    refine ⟨?_, fun _ => rfl, fun h1 => by omega⟩
    exact isFeasibleCover_iff.mpr
      ⟨hJG, (numCores_eq_zero_iff_coversFamily hℱ hempty J).mp hν0⟩
  | succ k ih =>
    intro J hJG hle
    by_cases hν0 : numCores ℱ J = 0
    · dsimp only [spiderCoveringLoop]
      split_ifs
      refine ⟨isFeasibleCover_iff.mpr
        ⟨hJG, (numCores_eq_zero_iff_coversFamily hℱ hempty J).mp hν0⟩, fun _ => rfl,
        fun h1 => by omega⟩
    · dsimp only [spiderCoveringLoop]
      split_ifs
      let _ : Fintype (edgeGraph J).ConnectedComponent :=
        Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph J))
      have hres_dc := residualFamily_isDisjointnessCompliable hℱ J
      have hres_empty : (∅ : Finset (edgeGraph J).ConnectedComponent) ∉ residualFamily ℱ J := by
        rw [mem_residualFamily_iff]
        have hEq : uncontract J (∅ : Finset (edgeGraph J).ConnectedComponent) = ∅ := by
          ext v; simp [mem_uncontract_iff]
        rw [hEq]; exact hempty
      let hAlg' : ∀ c₀ ∈ terminals (residualFamily ℱ J),
          Finset (Sym2 (edgeGraph J).ConnectedComponent) := fun c₀ _ =>
        if h : IsCore (residualFamily ℱ J) {c₀} then haloAlg J c₀ h else ∅
      have hAlg'_spec : ∀ (c₀ : (edgeGraph J).ConnectedComponent)
          (hc₀ : c₀ ∈ terminals (residualFamily ℱ J)),
          (∃ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
          IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (hAlg' c₀ hc₀) ∧
          ∀ R, IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
            edgeSetCost (contractCost G c J) (hAlg' c₀ hc₀) ≤
              α * edgeSetCost (contractCost G c J) R := by
        intro c₀ hc₀ hex
        have hcore : IsCore (residualFamily ℱ J) {c₀} :=
          (isCore_singleton_iff hres_empty).mpr hc₀
        have hEqAlg : hAlg' c₀ hc₀ = haloAlg J c₀ hcore := by
          simp only [hAlg']
          split_ifs
          rfl
        rw [hEqAlg]
        exact hhalo J hJG c₀ hcore hex
      have hres_ν_eq : numCores (residualFamily ℱ J) ∅ = numCores ℱ J :=
        numCores_residualFamily_empty hℱ hempty J
      have hres_ν1 : 1 ≤ numCores (residualFamily ℱ J) ∅ := by omega
      have hproj_feas : IsFeasibleCover (contractGraph G J) (residualFamily ℱ J)
          (projectEdgeSet J J_opt) :=
        isFeasibleCover_iff.mpr
          ⟨projectEdgeSet_subset_edgeSet (isFeasibleCover_iff.mp hopt_feas).1,
            coversFamily_projectEdgeSet (isFeasibleCover_iff.mp hopt_feas).2⟩
      obtain ⟨S₀', hS₀'_pool, _, _, hS₀'_opt⟩ :=
        exists_density_step (contractCost_nonneg hc J) hres_dc hres_empty hα hAlg' hAlg'_spec
          hres_ν1 ⟨projectEdgeSet J J_opt, hproj_feas⟩
      let Pool := densityCandidatePool (contractGraph G J) (contractCost G c J)
        (contractCost_nonneg hc J) (residualFamily ℱ J) hAlg'
      have hPool_ne : Pool.Nonempty := ⟨S₀', hS₀'_pool⟩
      let S' := (Finset.exists_min_image Pool
        (density (contractCost G c J) (residualFamily ℱ J)) hPool_ne).choose
      have hS'_spec := (Finset.exists_min_image Pool
        (density (contractCost G c J) (residualFamily ℱ J)) hPool_ne).choose_spec
      have hS'_pool : S' ∈ Pool := hS'_spec.1
      have hS'_min : ∀ T' ∈ Pool,
          density (contractCost G c J) (residualFamily ℱ J) S' ≤
            density (contractCost G c J) (residualFamily ℱ J) T' := hS'_spec.2
      obtain ⟨_, hS'_G, hS'_red⟩ := Finset.mem_filter.mp hS'_pool
      have hstep_eq : spiderStep G c hc ℱ haloAlg J = liftEdgeSet G c J S' := by
        unfold spiderStep
        dsimp only
        split_ifs with h1
        · rfl
        · exact (h1 hPool_ne).elim
      let J₁ := J ∪ spiderStep G c hc ℱ haloAlg J
      have hJ₁_eq : J₁ = J ∪ liftEdgeSet G c J S' := by simp [J₁, hstep_eq]
      have hJ₁_G : ∀ e ∈ J₁, e ∈ G.edgeSet := by
        intro e he
        rw [hJ₁_eq, Finset.mem_union] at he
        rcases he with h1 | h2
        · exact hJG e h1
        · exact liftEdgeSet_subset_edgeSet hS'_G e h2
      have hν₁_eq : numCores ℱ J₁ = numCores (residualFamily ℱ J) S' := by
        rw [hJ₁_eq]
        exact numCores_union_liftEdgeSet hℱ hempty hS'_G
      have hred_eq : coreReduction (residualFamily ℱ J) S' = numCores ℱ J - numCores ℱ J₁ := by
        rw [coreReduction_eq, hres_ν_eq, hν₁_eq]
      have hν₁_lt : numCores ℱ J₁ < numCores ℱ J := by omega
      have hν₁_le_k : numCores ℱ J₁ ≤ k := by omega
      have hcost_step_eq : edgeSetCost c (spiderStep G c hc ℱ haloAlg J) =
          edgeSetCost (contractCost G c J) S' := by
        rw [hstep_eq]
        exact edgeSetCost_liftEdgeSet_eq hS'_G
      have hcost_J₁_le : edgeSetCost c J₁ ≤
          edgeSetCost c J + edgeSetCost (contractCost G c J) S' := by
        rw [← hcost_step_eq]
        exact edgeSetCost_union_le hc J (spiderStep G c hc ℱ haloAlg J)
      have hproj_cost_le : edgeSetCost (contractCost G c J) (projectEdgeSet J J_opt) ≤
          edgeSetCost c J_opt :=
        edgeSetCost_projectEdgeSet_le hc (isFeasibleCover_iff.mp hopt_feas).1
      have hden_S' : density (contractCost G c J) (residualFamily ℱ J) S' ≤
          max α 2 * (edgeSetCost c J_opt / (numCores ℱ J : ℝ)) := by
        have h1 := (hS'_min S₀' hS₀'_pool).trans (hS₀'_opt _ hproj_feas).1
        rw [hres_ν_eq] at h1
        have hν_nn : (0 : ℝ) ≤ (numCores ℱ J : ℝ) := Nat.cast_nonneg _
        have hρ_nn : 0 ≤ max α 2 := le_trans (by norm_num) (le_max_right α 2)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hproj_cost_le hν_nn) hρ_nn)
      have hν1_S' : numCores ℱ J = 1 →
          edgeSetCost (contractCost G c J) S' ≤ α * edgeSetCost c J_opt := by
        intro h1
        have hS₀_le := (hS₀'_opt _ hproj_feas).2 (by omega)
        have hbest_le := hS'_min S₀' hS₀'_pool
        have hS'_red1 : coreReduction (residualFamily ℱ J) S' = 1 := by omega
        have hS₀_red1 : coreReduction (residualFamily ℱ J) S₀' = 1 := by
          have h1' := (Finset.mem_filter.mp hS₀'_pool).2.2
          have h2' : coreReduction (residualFamily ℱ J) S₀' ≤ numCores (residualFamily ℱ J) ∅ := by
            rw [coreReduction_eq]; exact Nat.sub_le _ _
          omega
        rw [density_eq, density_eq, hS'_red1, hS₀_red1, Nat.cast_one, div_one, div_one] at hbest_le
        exact (hbest_le.trans hS₀_le).trans
          (mul_le_mul_of_nonneg_left hproj_cost_le (by linarith))
      obtain ⟨hOut_feas, hOut_zero, hOut_pos⟩ := ih J₁ hJ₁_G hν₁_le_k
      refine ⟨hOut_feas, fun h => (hν0 h).elim, fun _ => ?_⟩
      have hopt_nn : 0 ≤ edgeSetCost c J_opt := by
        rw [edgeSetCost_eq_sum]; exact Finset.sum_nonneg fun e _ => hc e
      have hρ_pos : 0 < max α 2 := lt_of_lt_of_le (by norm_num) (le_max_right α 2)
      by_cases hν₁_zero : numCores ℱ J₁ = 0
      · rw [hOut_zero hν₁_zero]
        by_cases hν_eq1 : numCores ℱ J = 1
        · have hlog1 : Real.log (numCores ℱ J : ℝ) = 0 := by rw [hν_eq1]; simp
          rw [hlog1, mul_zero, add_zero]
          linarith [hν1_S' hν_eq1]
        · have hν_ge2 : 2 ≤ numCores ℱ J := by omega
          have hred_all : coreReduction (residualFamily ℱ J) S' = numCores ℱ J := by omega
          rw [density_eq, hred_all] at hden_S'
          have hν_pos : (0 : ℝ) < (numCores ℱ J : ℝ) := Nat.cast_pos.mpr (by omega)
          have hstep_le_ρ :
              edgeSetCost (contractCost G c J) S' ≤ max α 2 * edgeSetCost c J_opt := by
            have h1 := (div_le_iff₀ hν_pos).mp hden_S'
            have h2 : max α 2 * (edgeSetCost c J_opt / (numCores ℱ J : ℝ)) * (numCores ℱ J : ℝ) =
                max α 2 * edgeSetCost c J_opt := by
              field_simp
            linarith
          have hexcess := last_step_excess_le hα hν_ge2
          have hρ_le : max α 2 ≤ α + max α 2 * Real.log (numCores ℱ J : ℝ) := by linarith
          have hmul : max α 2 * edgeSetCost c J_opt ≤
              (α + max α 2 * Real.log (numCores ℱ J : ℝ)) * edgeSetCost c J_opt :=
            mul_le_mul_of_nonneg_right hρ_le hopt_nn
          linarith
      · have hν₁_ge1 : 1 ≤ numCores ℱ J₁ := by omega
        have hOut_le := hOut_pos hν₁_ge1
        by_cases hopt0 : edgeSetCost c J_opt = 0
        · have hstep0 : edgeSetCost (contractCost G c J) S' ≤ 0 := by
            rw [density_eq, hopt0, zero_div, mul_zero] at hden_S'
            have hΔ_pos : (0 : ℝ) < (coreReduction (residualFamily ℱ J) S' : ℝ) :=
              Nat.cast_pos.mpr (by omega)
            have := (div_le_iff₀ hΔ_pos).mp hden_S'
            linarith
          rw [hopt0, mul_zero, add_zero] at hOut_le ⊢
          linarith
        · have hopt_pos : 0 < edgeSetCost c J_opt := lt_of_le_of_ne hopt_nn (Ne.symm hopt0)
          rw [density_eq, hred_eq] at hden_S'
          have hstep_log : edgeSetCost (contractCost G c J) S' ≤
              max α 2 * edgeSetCost c J_opt *
                (Real.log (numCores ℱ J : ℝ) - Real.log (numCores ℱ J₁ : ℝ)) := by
            refine step_cost_le_log_diff hν₁_ge1 hν₁_lt hρ_pos hopt_pos ?_
            simpa [mul_div_assoc] using hden_S'
          linarith

/-- **Theorem `t:main` and Lemma (`main.tex:631`)** (`main.tex:319-323`, `631-665`):
for any finite graph `(G, c)` with `c ≥ 0` and any disjointness-compliable set family `ℱ` with
`∅ ∉ ℱ` and `τ = |𝒞_ℱ| = numCores ℱ ∅` cores, given an `α`-approximate restricted halo-cover
algorithm (`α ≥ 1`, Assumption 2) on residual instances, Algorithm `alg:a` (`spiderCoveringAlg`)
produces a feasible `ℱ`-cover of cost at most `(α + max α 2 * Real.log τ) * c(J_opt)` for every
feasible `ℱ`-cover `J_opt`. -/
theorem spiderCoveringAlg_approx {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {α : ℝ} (hα : 1 ≤ α)
    (haloAlg : ∀ (J : Finset (Sym2 V)) (c₀ : (edgeGraph J).ConnectedComponent),
      IsCore (residualFamily ℱ J) {c₀} → Finset (Sym2 (edgeGraph J).ConnectedComponent))
    (hhalo : ∀ (J : Finset (Sym2 V)) (_hJG : ∀ e ∈ J, e ∈ G.edgeSet)
      (c₀ : (edgeGraph J).ConnectedComponent) (hc₀ : IsCore (residualFamily ℱ J) {c₀}),
      (∃ R : Finset (Sym2 (edgeGraph J).ConnectedComponent),
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R) →
      IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} (haloAlg J c₀ hc₀) ∧
      ∀ R : Finset (Sym2 (edgeGraph J).ConnectedComponent),
        IsRestrictedCover (contractGraph G J) (residualFamily ℱ J) {c₀} R →
        edgeSetCost (contractCost G c J) (haloAlg J c₀ hc₀) ≤
          α * edgeSetCost (contractCost G c J) R)
    (hfeas : ∃ J : Finset (Sym2 V), IsFeasibleCover G ℱ J) :
    IsFeasibleCover G ℱ (spiderCoveringAlg G c hc ℱ haloAlg) ∧
    ∀ J_opt : Finset (Sym2 V), IsFeasibleCover G ℱ J_opt →
      edgeSetCost c (spiderCoveringAlg G c hc ℱ haloAlg) ≤
        (α + max α 2 * Real.log (numCores ℱ ∅ : ℝ)) * edgeSetCost c J_opt := by
  obtain ⟨J₀, hJ₀⟩ := hfeas
  have hspec0 := spiderCoveringLoop_spec hc hℱ hempty hα haloAlg hhalo hJ₀
    (numCores ℱ ∅) ∅ (fun _ h => by simp at h) le_rfl
  refine ⟨hspec0.1, fun J_opt hJ_opt => ?_⟩
  have hspec := spiderCoveringLoop_spec hc hℱ hempty hα haloAlg hhalo hJ_opt
    (numCores ℱ ∅) ∅ (fun _ h => by simp at h) le_rfl
  by_cases hν0 : numCores ℱ ∅ = 0
  · have hEq : spiderCoveringAlg G c hc ℱ haloAlg = ∅ := hspec.2.1 hν0
    rw [hEq, edgeSetCost_empty, hν0, Nat.cast_zero, Real.log_zero, mul_zero, add_zero]
    have hopt_nn : 0 ≤ edgeSetCost c J_opt := by
      rw [edgeSetCost_eq_sum]; exact Finset.sum_nonneg fun e _ => hc e
    exact mul_nonneg (by linarith) hopt_nn
  · have h1 := hspec.2.2 (by omega)
    rw [edgeSetCost_empty, zero_add] at h1
    exact h1

end SpiderCoveringAlgorithm

end

end Papers.arxiv_2512_20180
