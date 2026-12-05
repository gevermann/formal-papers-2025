module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.Defs

/-!
# Basic Properties, Reduction, and Example 1.1 (`arXiv:2502.03288`, Section 1)

This module formalizes:
- Basic constructors (`edgelessGraph`, `mkReducedGeoDigraph`) and degree lemmas.
- Remark 1.1 (`rem:1`): reduction of any mediated graph to an outdegree-$2$/$0$ mediated graph on
  the same vertex set (and the even-children analogue).
- Properties 1.1(i)–(iv) (`prop:1`, `prop:2`, `prop:4`, `prop:union`): domain/base monotonicity,
  triviality of $\mathcal{M}_\emptyset = \{(\emptyset, \emptyset)\}$, and closure under union.
- Example 1.1 (`fig:ejemplomg`): the $7$-vertex continuous ($\mathbb{R}^2$) and $10$-vertex
  discrete ($\mathbb{Z}^2$) $\mathcal{A}$-mediated graphs for $\mathcal{A}=\{(0,0),(7,0),(0,7)\}$.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Helper Constructors and Degree Lemmas -/

/-- The edgeless geometric digraph on a finite vertex set $A$. -/
def edgelessGraph {d : ℕ} (A : Finset (Fin d → ℝ)) : GeoDigraph d where
  vertices := A
  digraph := ⊥
  adj_mem := by intro _ _ h; exact False.elim h
  loopless := Digraph.isLoopless_bot

@[simp]
theorem edgelessGraph_vertices {d : ℕ} (A : Finset (Fin d → ℝ)) :
    (edgelessGraph A).vertices = A := by rfl

@[simp]
theorem edgelessGraph_digraph {d : ℕ} (A : Finset (Fin d → ℝ)) :
    (edgelessGraph A).digraph = ⊥ := by rfl

theorem edgelessGraph_isReducedMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} (hAM : (A : Set (Fin d → ℝ)) ⊆ M) :
    IsReducedMediatedGraph M A (edgelessGraph A) := by
  rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
  refine ⟨⟨hAM, Subset.rfl, ?_⟩, ?_, ?_⟩
  · intro v hv
    simp at hv
  · intro v hv
    simp at hv
  · intro a _
    rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact (edgelessGraph A).mem_outNeighbors_iff.mp hw

theorem edgelessGraph_isMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} (hAM : (A : Set (Fin d → ℝ)) ⊆ M) :
    IsMediatedGraph M A (edgelessGraph A) :=
  (isReducedMediatedGraph_iff.mp (edgelessGraph_isReducedMediatedGraph hAM)).1

theorem edgelessGraph_isReducedEvenMediatedGraph {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hAZ : (A : Set (Fin d → ℝ)) ⊆ intLattice d) :
    IsReducedEvenMediatedGraph A (edgelessGraph A) := by
  rw [isReducedEvenMediatedGraph_iff]
  refine ⟨edgelessGraph_isReducedMediatedGraph hAZ, ?_⟩
  intro v hv
  simp at hv

/-- Every vertex $v \in V \setminus A$ of a mediated graph has outdegree at least $2$. -/
theorem IsMediatedGraph.two_le_outDeg {d : ℕ} {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsMediatedGraph M A G) {v : Fin d → ℝ}
    (hv : v ∈ G.vertices \ A) : 2 ≤ G.outDeg v := by
  have hG' := isMediatedGraph_iff.mp hG
  rcases (hG'.2.2 v hv).1 with ⟨w, hw⟩
  have hw' : 2 • v - w ∈ G.outNeighbors v := (hG'.2.2 v hv).2 w hw
  have hne : w ≠ 2 • v - w := by
    intro heq
    have hv_eq : w = v := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hi
      linarith
    exact G.not_mem_outNeighbors_self v (hv_eq ▸ hw)
  rw [GeoDigraph.outDeg_def]
  have hsub : ({w, 2 • v - w} : Finset (Fin d → ℝ)) ⊆ G.outNeighbors v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({w, 2 • v - w} : Finset (Fin d → ℝ)).card := (Finset.card_pair hne).symm
    _ ≤ (G.outNeighbors v).card := Finset.card_le_card hsub

/-- In a reduced mediated graph, every $v \in V \setminus A$ has a unique unordered pair of
distinct outgoing neighbors $\{w_1, w_2\}$ with $w_1 + w_2 = 2 v$. -/
theorem IsReducedMediatedGraph.exists_children_pair {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsReducedMediatedGraph M A G)
    {v : Fin d → ℝ} (hv : v ∈ G.vertices \ A) :
    ∃ w₁ w₂ : Fin d → ℝ,
      w₁ ≠ w₂ ∧ G.outNeighbors v = {w₁, w₂} ∧ w₁ + w₂ = 2 • v := by
  have hred := isReducedMediatedGraph_iff.mp hG
  have hmed := isMediatedGraph_iff.mp hred.1
  rcases (hmed.2.2 v hv).1 with ⟨w₁, hw₁⟩
  let w₂ := 2 • v - w₁
  have hw₂ : w₂ ∈ G.outNeighbors v := (hmed.2.2 v hv).2 w₁ hw₁
  have hne : w₁ ≠ w₂ := by
    intro heq
    have hv_eq : w₁ = v := by
      ext i
      have hi := congrFun heq i
      simp only [w₂, Pi.sub_apply, two_nsmul, Pi.add_apply] at hi
      linarith
    exact G.not_mem_outNeighbors_self v (hv_eq ▸ hw₁)
  have hsub : ({w₁, w₂} : Finset (Fin d → ℝ)) ⊆ G.outNeighbors v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({w₁, w₂} : Finset (Fin d → ℝ)).card = (G.outNeighbors v).card := by
    rw [Finset.card_pair hne, ← GeoDigraph.outDeg_def, hred.2.1 v hv]
  refine ⟨w₁, w₂, hne, (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm, ?_⟩
  ext i
  simp only [w₂, Pi.add_apply, Pi.sub_apply, two_nsmul]
  ring

/-! ### Remark 1.1: Reduction to Outdegree-$2$/$0$ Mediated Graphs -/

/-- Remark 1.1 (`rem:1`): Every $\mathcal{A}$-mediated graph $G = (V, A)$ can be reduced to a
subgraph $G' = (V, A')$ on the same vertex set with $\deg^+(v) = 2$ for all $v \in V \setminus A$
and $\deg^+(a) = 0$ for all $a \in A$. -/
theorem exists_reduced_of_isMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G) :
    ∃ G' : GeoDigraph d,
      G'.vertices = G.vertices ∧
      (∀ u v, G'.digraph.Adj u v → G.digraph.Adj u v) ∧
      IsReducedMediatedGraph M A G' := by
  classical
  have hG' := isMediatedGraph_iff.mp hG
  have hchoice : ∀ v : Fin d → ℝ, v ∈ G.vertices \ A →
      ∃ w : Fin d → ℝ, w ∈ G.outNeighbors v := fun v hv => (hG'.2.2 v hv).1
  choose pick hpick using hchoice
  let adj' : (Fin d → ℝ) → (Fin d → ℝ) → Prop := fun u w =>
    ∃ hu : u ∈ G.vertices \ A, w = pick u hu ∨ w = 2 • u - pick u hu
  have hadj_sub : ∀ u w, adj' u w → G.digraph.Adj u w := by
    rintro u w ⟨hu, rfl | rfl⟩
    · exact G.mem_outNeighbors_iff.mp (hpick u hu)
    · exact G.mem_outNeighbors_iff.mp ((hG'.2.2 u hu).2 (pick u hu) (hpick u hu))
  let G' : GeoDigraph d := {
    vertices := G.vertices
    digraph := ⟨adj'⟩
    adj_mem := fun u w h => G.adj_mem u w (hadj_sub u w h)
    loopless := by
      rw [Digraph.isLoopless_iff]
      intro v hv
      exact G.loopless.not_adj_self v (hadj_sub v v hv)
  }
  have hout_eq : ∀ v (hv : v ∈ G.vertices \ A),
      G'.outNeighbors v = {pick v hv, 2 • v - pick v hv} := by
    intro v hv
    ext w
    rw [G'.mem_outNeighbors_iff]
    simp only [G', adj', mem_insert, mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩
  refine ⟨G', rfl, hadj_sub, ?_⟩
  rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
  refine ⟨⟨hG'.1, hG'.2.1, ?_⟩, ?_, ?_⟩
  · intro v hv
    rw [hout_eq v hv]
    refine ⟨⟨pick v hv, mem_insert_self _ _⟩, ?_⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · exact Or.inr rfl
    · refine Or.inl ?_
      ext i
      simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]
      ring
  · intro v hv
    rw [GeoDigraph.outDeg_def, hout_eq v hv]
    apply Finset.card_pair
    intro heq
    have hv_eq : pick v hv = v := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.sub_apply, two_nsmul, Pi.add_apply] at hi
      linarith
    have hp := hpick v hv
    rw [hv_eq] at hp
    exact G.not_mem_outNeighbors_self v hp
  · intro a ha
    rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases G'.mem_outNeighbors_iff.mp hw with ⟨ha', _⟩
    exact (mem_sdiff.mp ha').2 ha

/-- Even-children version of Remark 1.1: reducing an even-children mediated graph preserves
the even-children property. -/
theorem exists_reducedEven_of_isEvenMediatedGraph {d : ℕ} {A : Finset (Fin d → ℝ)}
    {G : GeoDigraph d} (hG : IsEvenMediatedGraph A G) :
    ∃ G' : GeoDigraph d,
      G'.vertices = G.vertices ∧
      (∀ u v, G'.digraph.Adj u v → G.digraph.Adj u v) ∧
      IsReducedEvenMediatedGraph A G' := by
  have hG' := isEvenMediatedGraph_iff.mp hG
  rcases exists_reduced_of_isMediatedGraph hG'.1 with ⟨G', hV, hsub, hred⟩
  refine ⟨G', hV, hsub, ?_⟩
  rw [isReducedEvenMediatedGraph_iff]
  refine ⟨hred, ?_⟩
  intro v hv w hw
  have hv' : v ∈ G.vertices \ A := hV ▸ hv
  have hw' : w ∈ G.outNeighbors v :=
    G.mem_outNeighbors_iff.mpr (hsub v w (G'.mem_outNeighbors_iff.mp hw))
  exact hG'.2 v hv' w hw'

/-! ### Properties 1.1 (i)–(iv) -/

/-- Property 1.1(i) (`prop:1`): Domain monotonicity — if
$G \in \mathcal{M}_{\mathcal{A}}^{\mathbb{M}}$ and $\mathbb{M} \subseteq \mathbb{M}'$, then
$G \in \mathcal{M}_{\mathcal{A}}^{\mathbb{M}'}$. -/
theorem isMediatedGraph_mono_domain {d : ℕ} {M M' : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMediatedGraph M A G) (hMM' : M ⊆ M') :
    IsMediatedGraph M' A G := by
  have hG' := isMediatedGraph_iff.mp hG
  rw [isMediatedGraph_iff]
  exact ⟨hG'.1.trans hMM', hG'.2.1, hG'.2.2⟩

/-- Property 1.1(ii) (`prop:2`, vertex-contained form): If $G \in \mathcal{M}_{\mathcal{A}}$ and
$\mathcal{A} \subseteq \mathcal{A}' \subseteq V$, then $G \in \mathcal{M}_{\mathcal{A}'}$. -/
theorem isMediatedGraph_mono_base {d : ℕ} {M : Set (Fin d → ℝ)}
    {A A' : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMediatedGraph M A G) (hAA' : A ⊆ A') (hA'V : A' ⊆ G.vertices) :
    IsMediatedGraph M A' G := by
  have hG' := isMediatedGraph_iff.mp hG
  rw [isMediatedGraph_iff]
  exact ⟨hG'.1, hA'V, fun v hv =>
    hG'.2.2 v (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (hAA' h)⟩)⟩

/-- Property 1.1(ii) (`prop:2`, adding isolated vertices in $\mathcal{A}' \setminus V$):
If $G \in \mathcal{M}_{\mathcal{A}}^{\mathbb{M}}$ and
$\mathcal{A} \subseteq \mathcal{A}' \subset \mathbb{M}$, then
$(V \cup \mathcal{A}', A) \in \mathcal{M}_{\mathcal{A}'}^{\mathbb{M}}$. -/
theorem isMediatedGraph_union_edgeless_base {d : ℕ} {M : Set (Fin d → ℝ)}
    {A A' : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMediatedGraph M A G) (hAA' : A ⊆ A') (hA'M : (A' : Set (Fin d → ℝ)) ⊆ M) :
    IsMediatedGraph M A' (G.union (edgelessGraph A')) := by
  have hG' := isMediatedGraph_iff.mp hG
  rw [isMediatedGraph_iff, GeoDigraph.union_vertices, edgelessGraph_vertices]
  refine ⟨?_, Finset.subset_union_right, ?_⟩
  · intro v hv
    simp only [Finset.coe_union, Set.mem_union] at hv
    rcases hv with h₁ | h₂
    · exact hG'.1 h₁
    · exact hA'M h₂
  · intro v hv
    simp only [mem_sdiff, mem_union] at hv
    have hvG : v ∈ G.vertices \ A :=
      mem_sdiff.mpr ⟨hv.1.resolve_right hv.2, fun h => hv.2 (hAA' h)⟩
    have hout : (G.union (edgelessGraph A')).outNeighbors v = G.outNeighbors v := by
      ext w
      simp [GeoDigraph.mem_outNeighbors_iff]
    rw [hout]
    exact hG'.2.2 v hvG

/-- Property 1.1(iii) (`prop:4`): The only $\emptyset$-mediated graph is the empty graph
$(\emptyset, \emptyset)$. -/
theorem isMediatedGraph_empty_iff {d : ℕ} {M : Set (Fin d → ℝ)} {G : GeoDigraph d} :
    IsMediatedGraph M ∅ G ↔ G = GeoDigraph.empty d := by
  constructor
  · intro hG
    have hG' := isMediatedGraph_iff.mp hG
    have hVempty : G.vertices = ∅ := by
      by_contra hne
      have hnonempty : G.vertices.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      let sqNorm : (Fin d → ℝ) → ℝ := fun v => ∑ i : Fin d, (v i) ^ 2
      obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image G.vertices sqNorm hnonempty
      have hv_sdiff : v ∈ G.vertices \ ∅ := by simp [hvV]
      rcases (hG'.2.2 v hv_sdiff).1 with ⟨w, hw⟩
      have hw' : 2 • v - w ∈ G.outNeighbors v := (hG'.2.2 v hv_sdiff).2 w hw
      have hwV : w ∈ G.vertices := G.outNeighbors_subset_vertices v hw
      have hw'V : 2 • v - w ∈ G.vertices := G.outNeighbors_subset_vertices v hw'
      have hw_ne_v : w ≠ v := fun h => G.not_mem_outNeighbors_self v (h ▸ hw)
      have hpos : 0 < ∑ i : Fin d, (w i - v i) ^ 2 := by
        have hne_i : ∃ i : Fin d, w i ≠ v i := by
          by_contra hall
          push Not at hall
          exact hw_ne_v (funext hall)
        rcases hne_i with ⟨i₀, hi₀⟩
        exact Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)⟩
      have hpara : sqNorm w + sqNorm (2 • v - w) =
          2 * sqNorm v + 2 * ∑ i : Fin d, (w i - v i) ^ 2 := by
        simp only [sqNorm, Pi.sub_apply, two_nsmul, Pi.add_apply]
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hle1 : sqNorm w ≤ sqNorm v := hvmax w hwV
      have hle2 : sqNorm (2 • v - w) ≤ sqNorm v := hvmax (2 • v - w) hw'V
      linarith
    ext u w
    · simp [hVempty]
    · simp only [GeoDigraph.empty_digraph, Digraph.bot_adj, iff_false]
      intro hadj
      have hu := (G.adj_mem u w hadj).1
      rw [hVempty] at hu
      exact Finset.notMem_empty u hu
  · rintro rfl
    rw [isMediatedGraph_iff]
    refine ⟨by simp, by simp, ?_⟩
    intro v hv
    simp at hv

/-- Property 1.1(iv) (`prop:union`): The union of an $\mathcal{A}$-mediated graph and an
$\mathcal{A}'$-mediated graph is an $(\mathcal{A} \cup \mathcal{A}')$-mediated graph. -/
theorem isMediatedGraph_union {d : ℕ} {M : Set (Fin d → ℝ)}
    {A A' : Finset (Fin d → ℝ)} {G G' : GeoDigraph d}
    (hG : IsMediatedGraph M A G) (hG' : IsMediatedGraph M A' G') :
    IsMediatedGraph M (A ∪ A') (G.union G') := by
  classical
  have h1 := isMediatedGraph_iff.mp hG
  have h2 := isMediatedGraph_iff.mp hG'
  rw [isMediatedGraph_iff, GeoDigraph.union_vertices]
  refine ⟨?_, Finset.union_subset_union h1.2.1 h2.2.1, ?_⟩
  · intro v hv
    simp only [Finset.coe_union, Set.mem_union] at hv
    rcases hv with h₁ | h₂
    · exact h1.1 h₁
    · exact h2.1 h₂
  · intro v hv
    simp only [mem_sdiff, mem_union, not_or] at hv
    rcases hv with ⟨hvG | hvG', hvA, hvA'⟩
    · refine ⟨?_, ?_⟩
      · rcases (h1.2.2 v (mem_sdiff.mpr ⟨hvG, hvA⟩)).1 with ⟨w, hw⟩
        exact ⟨w, (G.union G').mem_outNeighbors_iff.mpr
          ((GeoDigraph.union_digraph_adj G G' v w).mpr (Or.inl (G.mem_outNeighbors_iff.mp hw)))⟩
      · intro w hw
        rcases (GeoDigraph.union_digraph_adj G G' v w).mp
            ((G.union G').mem_outNeighbors_iff.mp hw) with h₁ | h₂
        · exact (G.union G').mem_outNeighbors_iff.mpr
            ((GeoDigraph.union_digraph_adj G G' v _).mpr (Or.inl (G.mem_outNeighbors_iff.mp
              ((h1.2.2 v (mem_sdiff.mpr ⟨hvG, hvA⟩)).2 w (G.mem_outNeighbors_iff.mpr h₁)))))
        · have hvG' : v ∈ G'.vertices := (G'.adj_mem v w h₂).1
          exact (G.union G').mem_outNeighbors_iff.mpr
            ((GeoDigraph.union_digraph_adj G G' v _).mpr (Or.inr (G'.mem_outNeighbors_iff.mp
              ((h2.2.2 v (mem_sdiff.mpr ⟨hvG', hvA'⟩)).2 w (G'.mem_outNeighbors_iff.mpr h₂)))))
    · refine ⟨?_, ?_⟩
      · rcases (h2.2.2 v (mem_sdiff.mpr ⟨hvG', hvA'⟩)).1 with ⟨w, hw⟩
        exact ⟨w, (G.union G').mem_outNeighbors_iff.mpr
          ((GeoDigraph.union_digraph_adj G G' v w).mpr (Or.inr (G'.mem_outNeighbors_iff.mp hw)))⟩
      · intro w hw
        rcases (GeoDigraph.union_digraph_adj G G' v w).mp
            ((G.union G').mem_outNeighbors_iff.mp hw) with h₁ | h₂
        · have hvG : v ∈ G.vertices := (G.adj_mem v w h₁).1
          exact (G.union G').mem_outNeighbors_iff.mpr
            ((GeoDigraph.union_digraph_adj G G' v _).mpr (Or.inl (G.mem_outNeighbors_iff.mp
              ((h1.2.2 v (mem_sdiff.mpr ⟨hvG, hvA⟩)).2 w (G.mem_outNeighbors_iff.mpr h₁)))))
        · exact (G.union G').mem_outNeighbors_iff.mpr
            ((GeoDigraph.union_digraph_adj G G' v _).mpr (Or.inr (G'.mem_outNeighbors_iff.mp
              ((h2.2.2 v (mem_sdiff.mpr ⟨hvG', hvA'⟩)).2 w (G'.mem_outNeighbors_iff.mpr h₂)))))

/-- Even-children version of Property 1.1(iv): the union of even-children mediated graphs
is an even-children mediated graph. -/
theorem isEvenMediatedGraph_union {d : ℕ} {A A' : Finset (Fin d → ℝ)} {G G' : GeoDigraph d}
    (hG : IsEvenMediatedGraph A G) (hG' : IsEvenMediatedGraph A' G') :
    IsEvenMediatedGraph (A ∪ A') (G.union G') := by
  have h1 := isEvenMediatedGraph_iff.mp hG
  have h2 := isEvenMediatedGraph_iff.mp hG'
  rw [isEvenMediatedGraph_iff]
  refine ⟨isMediatedGraph_union h1.1 h2.1, ?_⟩
  intro v hv w hw
  simp only [GeoDigraph.union_vertices, mem_sdiff, mem_union, not_or] at hv
  rcases (GeoDigraph.union_digraph_adj G G' v w).mp
      ((G.union G').mem_outNeighbors_iff.mp hw) with h₁ | h₂
  · have hvG : v ∈ G.vertices := (G.adj_mem v w h₁).1
    exact h1.2 v (mem_sdiff.mpr ⟨hvG, hv.2.1⟩) w (G.mem_outNeighbors_iff.mpr h₁)
  · have hvG' : v ∈ G'.vertices := (G'.adj_mem v w h₂).1
    exact h2.2 v (mem_sdiff.mpr ⟨hvG', hv.2.2⟩) w (G'.mem_outNeighbors_iff.mpr h₂)

/-! ### Example 1.1 (`fig:ejemplomg`): Continuous ($\mathbb{R}^2$) and Discrete ($\mathbb{Z}^2$)
Mediated Graphs for $\mathcal{A} = \{(0,0), (7,0), (0,7)\}$ -/

/-- Helper constructor for points in $\mathbb{R}^2$. -/
def pt2 (x y : ℝ) : Fin 2 → ℝ := ![x, y]

@[simp]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by rfl

@[simp]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by rfl

theorem pt2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pt2_mem_intLattice (x y : ℤ) : pt2 (x : ℝ) (y : ℝ) ∈ intLattice 2 := by
  rw [mem_intLattice_iff]
  intro i
  fin_cases i
  · exact ⟨x, rfl⟩
  · exact ⟨y, rfl⟩

/-- The base set $\mathcal{A} = \{(0,0), (7,0), (0,7)\} \subset \mathbb{R}^2$ of Examples 1.1
and 2.1. -/
noncomputable def example1Base : Finset (Fin 2 → ℝ) :=
  {pt2 0 0, pt2 7 0, pt2 0 7}

/-- Construct a reduced mediated `GeoDigraph d` from an explicit base set `A` and a list of
parent-child-child triples `(v, w₁, w₂)`. -/
noncomputable def mkReducedGeoDigraph {d : ℕ} (A : Finset (Fin d → ℝ))
    (triples : List ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)))
    (hclosed : ∀ t ∈ triples,
      t.2.1 ∈ A ∪ (triples.map Prod.fst).toFinset ∧
      t.2.2 ∈ A ∪ (triples.map Prod.fst).toFinset)
    (hloopless : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2) :
    GeoDigraph d where
  vertices := A ∪ (triples.map Prod.fst).toFinset
  digraph := ⟨fun u w => ∃ t ∈ triples, t.1 = u ∧ (t.2.1 = w ∨ t.2.2 = w)⟩
  adj_mem := by
    rintro u w ⟨t, ht, rfl, rfl | rfl⟩
    · exact ⟨mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht)),
        (hclosed t ht).1⟩
    · exact ⟨mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht)),
        (hclosed t ht).2⟩
  loopless := by
    rw [Digraph.isLoopless_iff]
    rintro v ⟨t, ht, rfl, h | h⟩
    · exact (hloopless t ht).1 h.symm
    · exact (hloopless t ht).2 h.symm

@[simp]
theorem mkReducedGeoDigraph_vertices {d : ℕ} (A : Finset (Fin d → ℝ))
    (triples : List ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)))
    (hclosed : ∀ t ∈ triples,
      t.2.1 ∈ A ∪ (triples.map Prod.fst).toFinset ∧
      t.2.2 ∈ A ∪ (triples.map Prod.fst).toFinset)
    (hloopless : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2) :
    (mkReducedGeoDigraph A triples hclosed hloopless).vertices =
      A ∪ (triples.map Prod.fst).toFinset := by rfl

/-- Certification lemma for `mkReducedGeoDigraph`: if parents are distinct, disjoint from `A`,
every triple is a valid midpoint with distinct children, and vertices lie in `M`, then the
constructed graph is a reduced $\mathcal{A}$-mediated graph on `M`. -/
theorem mkReducedGeoDigraph_isReducedMediatedGraph {d : ℕ} {M : Set (Fin d → ℝ)}
    (A : Finset (Fin d → ℝ))
    (triples : List ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)))
    (hclosed : ∀ t ∈ triples,
      t.2.1 ∈ A ∪ (triples.map Prod.fst).toFinset ∧
      t.2.2 ∈ A ∪ (triples.map Prod.fst).toFinset)
    (hloopless : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)
    (hM_A : ∀ a ∈ A, a ∈ M)
    (hM_T : ∀ t ∈ triples, t.1 ∈ M)
    (hdisj : ∀ t ∈ triples, t.1 ∉ A)
    (hnodup : (triples.map Prod.fst).Nodup)
    (hmid : ∀ t ∈ triples, t.2.1 + t.2.2 = 2 • t.1)
    (hdistinct : ∀ t ∈ triples, t.2.1 ≠ t.2.2) :
    IsReducedMediatedGraph M A (mkReducedGeoDigraph A triples hclosed hloopless) := by
  classical
  let G := mkReducedGeoDigraph A triples hclosed hloopless
  have huniq : ∀ t₁ ∈ triples, ∀ t₂ ∈ triples, t₁.1 = t₂.1 → t₁ = t₂ := by
    clear hclosed hloopless hM_A hM_T hdisj hmid hdistinct G
    induction triples with
    | nil => intro t₁ ht₁; cases ht₁
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      intro t₁ ht₁ t₂ ht₂ heq
      rcases List.mem_cons.mp ht₁ with rfl | h₁ <;> rcases List.mem_cons.mp ht₂ with rfl | h₂
      · rfl
      · exact absurd ⟨t₂, h₂, heq.symm⟩ hnodup.1
      · exact absurd ⟨t₁, h₁, heq⟩ hnodup.1
      · exact ih hnodup.2 t₁ h₁ t₂ h₂ heq
  have hout : ∀ t ∈ triples, G.outNeighbors t.1 = {t.2.1, t.2.2} := by
    intro t ht
    ext w
    rw [G.mem_outNeighbors_iff]
    simp only [G, mkReducedGeoDigraph, mem_insert, mem_singleton]
    constructor
    · rintro ⟨t', ht', heq, rfl | rfl⟩
      · cases huniq t' ht' t ht heq; exact Or.inl rfl
      · cases huniq t' ht' t ht heq; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨t, ht, rfl, Or.inl rfl⟩
      · exact ⟨t, ht, rfl, Or.inr rfl⟩
  rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
  refine ⟨⟨?_, Finset.subset_union_left, ?_⟩, ?_, ?_⟩
  · intro v hv
    simp only [mkReducedGeoDigraph, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      List.mem_toFinset, List.mem_map] at hv
    rcases hv with hA | ⟨t, ht, rfl⟩
    · exact hM_A v hA
    · exact hM_T t ht
  · intro v hv
    simp only [mkReducedGeoDigraph, mem_sdiff, mem_union, List.mem_toFinset,
      List.mem_map] at hv
    rcases hv.1.resolve_left hv.2 with ⟨t, ht, rfl⟩
    rw [hout t ht]
    refine ⟨⟨t.2.1, mem_insert_self _ _⟩, ?_⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw ⊢
    rcases hw with rfl | rfl
    · right
      ext i
      have hi := congrFun (hmid t ht) i
      simp only [Pi.add_apply, Pi.sub_apply, two_nsmul] at hi ⊢
      linarith
    · left
      ext i
      have hi := congrFun (hmid t ht) i
      simp only [Pi.add_apply, Pi.sub_apply, two_nsmul] at hi ⊢
      linarith
  · intro v hv
    simp only [mkReducedGeoDigraph, mem_sdiff, mem_union, List.mem_toFinset,
      List.mem_map] at hv
    rcases hv.1.resolve_left hv.2 with ⟨t, ht, rfl⟩
    rw [GeoDigraph.outDeg_def, hout t ht, Finset.card_pair (hdistinct t ht)]
  · intro a ha
    rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases G.mem_outNeighbors_iff.mp hw with ⟨t, ht, rfl, _⟩
    exact hdisj t ht ha

/-- The parent-children triples of the $7$-vertex continuous $\mathcal{A}$-mediated graph in
Example 1.1 (`fig:ejemplomg`, left, `MG_continuous.tex`). -/
noncomputable def example1ContinuousTriples :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 (7 / 2) (7 / 2), pt2 0 7, pt2 7 0),
    (pt2 2 2, pt2 (7 / 2) (7 / 2), pt2 (1 / 2) (1 / 2)),
    (pt2 1 1, pt2 2 2, pt2 0 0),
    (pt2 (1 / 2) (1 / 2), pt2 1 1, pt2 0 0) ]

/-- Example 1.1 (left, `MG_continuous.tex`): the $7$-vertex reduced $\mathcal{A}$-mediated graph
on $\mathbb{R}^2$ for $\mathcal{A} = \{(0,0), (7,0), (0,7)\}$. -/
noncomputable def example1ContinuousGraph : GeoDigraph 2 :=
  mkReducedGeoDigraph example1Base example1ContinuousTriples
    (by
      intro t ht
      simp only [example1ContinuousTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [example1Base, example1ContinuousTriples])
    (by
      intro t ht
      simp only [example1ContinuousTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

theorem example1ContinuousGraph_spec :
    IsReducedMediatedGraph Set.univ example1Base example1ContinuousGraph ∧
    example1ContinuousGraph.vertices.card = 7 := by
  constructor
  · refine mkReducedGeoDigraph_isReducedMediatedGraph example1Base example1ContinuousTriples
      _ _ (fun _ _ => trivial) (fun _ _ => trivial) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [example1ContinuousTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        simp [example1Base, pt2_eq_iff]
    · simp only [example1ContinuousTriples, List.map_cons, List.map_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]
      norm_num
    · intro t ht
      simp only [example1ContinuousTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        (ext i; fin_cases i <;> simp [pt2] <;> norm_num)
    · intro t ht
      simp only [example1ContinuousTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)
  · simp only [example1ContinuousGraph, mkReducedGeoDigraph_vertices, example1Base,
      example1ContinuousTriples, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil]
    rw [Finset.card_union_of_disjoint]
    · have h1 : ({pt2 0 0, pt2 7 0, pt2 0 7} : Finset (Fin 2 → ℝ)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
      have h2 : (insert (pt2 (7 / 2) (7 / 2)) (insert (pt2 2 2) (insert (pt2 1 1)
          (insert (pt2 (1 / 2) (1 / 2)) ∅))) : Finset (Fin 2 → ℝ)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_empty]
        · simp
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]; norm_num
        · simp [pt2_eq_iff]; norm_num
      rw [h1, h2]
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;>
        rcases hx₂ with h | h | h | h <;> rw [pt2_eq_iff] at h <;> norm_num at h

/-- The parent-children triples of the $10$-vertex discrete $\mathcal{A}$-mediated graph in
Example 1.1 (`fig:ejemplomg`, right, `MG_discrete.tex`). -/
noncomputable def example1DiscreteTriples :
    List ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  [ (pt2 2 4, pt2 0 7, pt2 4 1),
    (pt2 4 0, pt2 1 0, pt2 7 0),
    (pt2 1 2, pt2 0 0, pt2 2 4),
    (pt2 1 1, pt2 1 0, pt2 1 2),
    (pt2 2 0, pt2 0 0, pt2 4 0),
    (pt2 1 0, pt2 2 0, pt2 0 0),
    (pt2 4 1, pt2 7 0, pt2 1 2) ]

/-- Example 1.1 (right, `MG_discrete.tex`): the $10$-vertex reduced $\mathcal{A}$-mediated graph
on $\mathbb{Z}^2$ for $\mathcal{A} = \{(0,0), (7,0), (0,7)\}$. -/
noncomputable def example1DiscreteGraph : GeoDigraph 2 :=
  mkReducedGeoDigraph example1Base example1DiscreteTriples
    (by
      intro t ht
      simp only [example1DiscreteTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example1Base, example1DiscreteTriples])
    (by
      intro t ht
      simp only [example1DiscreteTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> intro h <;> rw [pt2_eq_iff] at h <;> norm_num at h)

theorem example1DiscreteGraph_spec :
    IsReducedMediatedGraph (intLattice 2) example1Base example1DiscreteGraph ∧
    example1DiscreteGraph.vertices.card = 10 := by
  constructor
  · refine mkReducedGeoDigraph_isReducedMediatedGraph example1Base example1DiscreteTriples
      _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [example1Base, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 0 0
      · simpa using pt2_mem_intLattice 7 0
      · simpa using pt2_mem_intLattice 0 7
    · intro t ht
      simp only [example1DiscreteTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using pt2_mem_intLattice 2 4
      · simpa using pt2_mem_intLattice 4 0
      · simpa using pt2_mem_intLattice 1 2
      · simpa using pt2_mem_intLattice 1 1
      · simpa using pt2_mem_intLattice 2 0
      · simpa using pt2_mem_intLattice 1 0
      · simpa using pt2_mem_intLattice 4 1
    · intro t ht
      simp only [example1DiscreteTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [example1Base, pt2_eq_iff]
    · simp only [example1DiscreteTriples, List.map_cons, List.map_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, pt2_eq_iff]
      norm_num
    · intro t ht
      simp only [example1DiscreteTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (ext i; fin_cases i <;> simp [pt2] <;> norm_num)
    · intro t ht
      simp only [example1DiscreteTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro h; rw [pt2_eq_iff] at h; norm_num at h)
  · simp only [example1DiscreteGraph, mkReducedGeoDigraph_vertices, example1Base,
      example1DiscreteTriples, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil]
    rw [Finset.card_union_of_disjoint]
    · have h1 : ({pt2 0 0, pt2 7 0, pt2 0 7} : Finset (Fin 2 → ℝ)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
      have h2 : (insert (pt2 2 4) (insert (pt2 4 0) (insert (pt2 1 2) (insert (pt2 1 1)
          (insert (pt2 2 0) (insert (pt2 1 0) (insert (pt2 4 1) ∅)))))) :
          Finset (Fin 2 → ℝ)).card = 7 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_empty]
        · simp
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
        · simp [pt2_eq_iff]
      rw [h1, h2]
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;>
        rcases hx₂ with h | h | h | h | h | h | h <;> rw [pt2_eq_iff] at h <;> norm_num at h

end Papers.arxiv_2502_03288
