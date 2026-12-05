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

public import Papers.arxiv_2502_03288.Laplacian

/-!
# Minimal and Maximal Mediated Graphs (`arXiv:2502.03288`, Section 2)

This module formalizes the order-theoretic, connectivity, and maximality results of Section 2:
- The cardinality partial order $\preceq$ (`mediatedLe`) and characterization of minimal and
  maximal mediated graphs as minimal/maximal elements of the poset, plus reduction invariance and
  the $\mathcal{B} = \emptyset$ case.
- A concrete $4$-vertex counterexample (`erratum2Graph`) refuting the literal statements of
  Theorem 3 (`theo:connected`) and Corollary 1 when $\mathcal{B}$ does not meet the relative
  interior $\mathrm{conv}(\mathcal{A})^\circ$.
- Directed reachability from $\mathcal{B}$ to $V \setminus \mathcal{A}$ in minimal mediated
  graphs, yielding both general sharp bounds and the exact paper bounds under the open-simplex
  interior hypothesis.
- Theorem 7 (`theo:maximal`): equivalence of cardinality-maximal mediated graphs and
  inclusion-maximal mediated sets, uniqueness of the maximal vertex set, and existence of reduced
  maximal mediated graphs in any lattice domain $\mathbb{M} \subseteq \mathbb{Z}^d$, together
  with the even-children analogues.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### Cardinality Partial Order $\preceq$ and Extremal Characterizations -/

/-- Reflexivity of the cardinality partial order $\preceq$ (Section 2, eq. (3)). -/
theorem mediatedLe_refl {d : ℕ} (G : GeoDigraph d) : mediatedLe G G :=
  mediatedLe_iff.mpr (Or.inr rfl)

/-- Transitivity of the cardinality partial order $\preceq$ (Section 2, eq. (3)). -/
theorem mediatedLe_trans {d : ℕ} {G₁ G₂ G₃ : GeoDigraph d}
    (h₁₂ : mediatedLe G₁ G₂) (h₂₃ : mediatedLe G₂ G₃) : mediatedLe G₁ G₃ := by
  rw [mediatedLe_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with h₁ | rfl
  · rcases h₂₃ with h₂ | rfl
    · exact Or.inl (lt_trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂₃

/-- Antisymmetry of the cardinality partial order $\preceq$ (Section 2, eq. (3)). -/
theorem mediatedLe_antisymm {d : ℕ} {G₁ G₂ : GeoDigraph d}
    (h₁₂ : mediatedLe G₁ G₂) (h₂₁ : mediatedLe G₂ G₁) : G₁ = G₂ := by
  rw [mediatedLe_iff] at h₁₂ h₂₁
  rcases h₁₂ with h₁ | rfl
  · rcases h₂₁ with h₂ | h₂
    · exact absurd (lt_trans h₁ h₂) (lt_irrefl _)
    · exact h₂.symm
  · rfl

/-- Minimal mediated graphs in $\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}(\mathcal{B})$ are
precisely the minimal elements of the poset $(\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}(\mathcal{B}),
\preceq)$. -/
theorem isMinMediatedGraph_iff_minimal {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d} :
    IsMinMediatedGraph M A B G ↔
      InMediatedFamily M A B G ∧
      ∀ G', InMediatedFamily M A B G' → mediatedLe G' G → G' = G := by
  rw [isMinMediatedGraph_iff]
  constructor
  · rintro ⟨hG, hmin⟩
    refine ⟨hG, fun G' hG' hle => ?_⟩
    rcases mediatedLe_iff.mp hle with hlt | rfl
    · exact absurd hlt (not_lt.mpr (hmin G' hG'))
    · rfl
  · rintro ⟨hG, hmin⟩
    refine ⟨hG, fun G' hG' => ?_⟩
    by_contra hlt
    have hlt' : G'.vertices.card < G.vertices.card := lt_of_not_ge hlt
    have heq : G' = G := hmin G' hG' (mediatedLe_iff.mpr (Or.inl hlt'))
    subst heq
    exact lt_irrefl _ hlt'

/-- Maximal mediated graphs in $\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}$ are precisely the
maximal elements of the poset $(\mathcal{M}_{\mathcal{A}}^{\mathbb{M}}, \preceq)$. -/
theorem isMaxMediatedGraph_iff_maximal {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} :
    IsMaxMediatedGraph M A G ↔
      IsMediatedGraph M A G ∧
      ∀ G', IsMediatedGraph M A G' → mediatedLe G G' → G' = G := by
  rw [isMaxMediatedGraph_iff]
  constructor
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun G' hG' hle => ?_⟩
    rcases mediatedLe_iff.mp hle with hlt | rfl
    · exact absurd hlt (not_lt.mpr (hmax G' hG'))
    · rfl
  · rintro ⟨hG, hmax⟩
    refine ⟨hG, fun G' hG' => ?_⟩
    by_contra hlt
    have hlt' : G.vertices.card < G'.vertices.card := lt_of_not_ge hlt
    have heq : G' = G := hmax G' hG' (mediatedLe_iff.mpr (Or.inl hlt'))
    subst heq
    exact lt_irrefl _ hlt'

/-- A graph is minimal in the reduced family iff it is minimal in the full mediated family and
reduced. -/
theorem isMinReducedMediatedGraph_iff_isMinMediatedGraph_and_reduced {d : ℕ}
    {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d} :
    IsMinReducedMediatedGraph M A B G ↔
      IsMinMediatedGraph M A B G ∧ IsReducedMediatedGraph M A G := by
  rw [isMinReducedMediatedGraph_iff, isMinMediatedGraph_iff, inReducedMediatedFamily_iff,
    inMediatedFamily_iff]
  constructor
  · rintro ⟨⟨hred, hBG⟩, hmin⟩
    have hmed : IsMediatedGraph M A G := (isReducedMediatedGraph_iff.mp hred).1
    refine ⟨⟨⟨hmed, hBG⟩, ?_⟩, hred⟩
    intro G' hG'
    rcases inMediatedFamily_iff.mp hG' with ⟨hG'med, hBG'⟩
    rcases exists_reduced_of_isMediatedGraph hG'med with ⟨G'', hV'', _, hG''red⟩
    have hG''fam : InReducedMediatedFamily M A B G'' :=
      inReducedMediatedFamily_iff.mpr ⟨hG''red, hV''.symm ▸ hBG'⟩
    simpa [hV''] using hmin G'' hG''fam
  · rintro ⟨⟨⟨_, hBG⟩, hmin⟩, hred⟩
    refine ⟨⟨hred, hBG⟩, ?_⟩
    intro G' hG'
    rcases inReducedMediatedFamily_iff.mp hG' with ⟨hG'red, hBG'⟩
    exact hmin G' (inMediatedFamily_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hG'red).1, hBG'⟩)

/-- For $\mathcal{B} = \emptyset$, any minimal $\mathcal{A}$-mediated graph has vertex set
$\mathcal{A}$. -/
theorem isMinMediatedGraph_empty_vertices {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A ∅ G) : G.vertices = A := by
  rcases isMinMediatedGraph_iff.mp hG with ⟨hGfam, hmin⟩
  have hGmed := (inMediatedFamily_iff.mp hGfam).1
  have hG' := isMediatedGraph_iff.mp hGmed
  have hAM : (A : Set (Fin d → ℝ)) ⊆ M :=
    (Finset.coe_subset.mpr hG'.2.1).trans hG'.1
  have hedg : InMediatedFamily M A ∅ (edgelessGraph A) :=
    inMediatedFamily_iff.mpr ⟨edgelessGraph_isMediatedGraph hAM, Finset.empty_subset _⟩
  have hcard : G.vertices.card ≤ A.card := by
    simpa [edgelessGraph_vertices] using hmin (edgelessGraph A) hedg
  exact (Finset.eq_of_subset_of_card_le hG'.2.1 hcard).symm

/-- For $\mathcal{B} = \emptyset$, the unique minimal reduced $\mathcal{A}$-mediated graph is
the edgeless graph on $\mathcal{A}$ (Section 2.1). -/
theorem isMinReducedMediatedGraph_empty_iff {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hAM : (A : Set (Fin d → ℝ)) ⊆ M) :
    IsMinReducedMediatedGraph M A ∅ G ↔ G = edgelessGraph A := by
  constructor
  · intro hG
    rcases isMinReducedMediatedGraph_iff_isMinMediatedGraph_and_reduced.mp hG with ⟨hmin, hred⟩
    have hV : G.vertices = A := isMinMediatedGraph_empty_vertices hmin
    have hred' := isReducedMediatedGraph_iff.mp hred
    ext u w
    · simp [hV]
    · simp only [edgelessGraph_digraph, Digraph.bot_adj, iff_false]
      intro hadj
      have huA : u ∈ A := hV ▸ (G.adj_mem u w hadj).1
      have hdeg0 : G.outDeg u = 0 := hred'.2.2 u huA
      rw [GeoDigraph.outDeg_def, Finset.card_eq_zero] at hdeg0
      have hw : w ∈ G.outNeighbors u := G.mem_outNeighbors_iff.mpr hadj
      rw [hdeg0] at hw
      exact Finset.notMem_empty w hw
  · rintro rfl
    rw [isMinReducedMediatedGraph_iff]
    refine ⟨inReducedMediatedFamily_iff.mpr
      ⟨edgelessGraph_isReducedMediatedGraph hAM, Finset.empty_subset _⟩, ?_⟩
    intro G' hG'
    have hG'med := (isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hG').1).1
    simpa [edgelessGraph_vertices] using Finset.card_le_card (isMediatedGraph_iff.mp hG'med).2.1

/-! ### Counterexample to Literal Theorem 3 (`theo:connected`) and Corollary 1 -/

/-- Base set $\mathcal{A} = \{(0,0), (2,0), (0,2)\} \subset \mathbb{Z}^2$ for the counterexample
to the literal statements of Theorem 3 and Corollary 1. -/
noncomputable def erratum2Base : Finset (Fin 2 → ℝ) :=
  {pt2 0 0, pt2 2 0, pt2 0 2}

/-- Singleton target set $\mathcal{B} = \{(1,0)\} \subset \mathrm{conv}(\mathcal{A}) \setminus
\mathrm{conv}(\mathcal{A})^\circ$. -/
noncomputable def erratum2Target : Finset (Fin 2 → ℝ) :=
  {pt2 1 0}

/-- The $4$-vertex reduced $\mathcal{A}$-mediated graph on $\{(0,0),(2,0),(0,2),(1,0)\}$ with
arcs $(1,0) \to (0,0)$ and $(1,0) \to (2,0)$, leaving $(0,2)$ isolated. -/
noncomputable def erratum2Graph : GeoDigraph 2 where
  vertices := {pt2 0 0, pt2 2 0, pt2 0 2, pt2 1 0}
  digraph := ⟨fun u v => u = pt2 1 0 ∧ (v = pt2 0 0 ∨ v = pt2 2 0)⟩
  adj_mem := by
    rintro u v ⟨rfl, rfl | rfl⟩ <;> simp
  loopless := by
    rw [Digraph.isLoopless_iff]
    rintro v ⟨rfl, h | h⟩ <;> (rw [pt2_eq_iff] at h; norm_num at h)

theorem erratum2Graph_vertices :
    erratum2Graph.vertices = {pt2 0 0, pt2 2 0, pt2 0 2, pt2 1 0} := by rfl

theorem erratum2Graph_adj_iff (u v : Fin 2 → ℝ) :
    erratum2Graph.digraph.Adj u v ↔
      u = pt2 1 0 ∧ (v = pt2 0 0 ∨ v = pt2 2 0) := by rfl

theorem erratum2Graph_vertices_card : erratum2Graph.vertices.card = 4 := by
  rw [erratum2Graph_vertices]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [pt2_eq_iff]
  · simp [pt2_eq_iff]
  · simp [pt2_eq_iff]

theorem erratum2Graph_vertices_subset_intLattice :
    (erratum2Graph.vertices : Set (Fin 2 → ℝ)) ⊆ intLattice 2 := by
  intro v hv
  rw [Finset.mem_coe, erratum2Graph_vertices] at hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simpa using pt2_mem_intLattice 0 0
  · simpa using pt2_mem_intLattice 2 0
  · simpa using pt2_mem_intLattice 0 2
  · simpa using pt2_mem_intLattice 1 0

/-- `erratum2Graph` is a minimal (and minimal reduced) $\mathcal{A}$-mediated graph for
$\mathcal{B} = \{(1,0)\}$ on any domain $\mathbb{M}$ containing its $4$ vertices (in particular
on $\mathbb{R}^2$ and on $\mathbb{Z}^2$). -/
theorem erratum2Graph_isMinMediatedGraph (M : Set (Fin 2 → ℝ))
    (hM : (erratum2Graph.vertices : Set (Fin 2 → ℝ)) ⊆ M) :
    IsMinMediatedGraph M erratum2Base erratum2Target erratum2Graph ∧
    IsMinReducedMediatedGraph M erratum2Base erratum2Target erratum2Graph := by
  have hout10 : erratum2Graph.outNeighbors (pt2 1 0) = {pt2 0 0, pt2 2 0} := by
    ext w; rw [erratum2Graph.mem_outNeighbors_iff, erratum2Graph_adj_iff]; simp
  have hsdiff : ∀ v ∈ erratum2Graph.vertices \ erratum2Base, v = pt2 1 0 := by
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvV, hvA⟩
    rw [erratum2Graph_vertices] at hvV
    simp only [mem_insert, mem_singleton] at hvV
    rcases hvV with rfl | rfl | rfl | rfl
    · exact absurd (by simp [erratum2Base]) hvA
    · exact absurd (by simp [erratum2Base]) hvA
    · exact absurd (by simp [erratum2Base]) hvA
    · rfl
  have hred : IsReducedMediatedGraph M erratum2Base erratum2Graph := by
    rw [isReducedMediatedGraph_iff, isMediatedGraph_iff]
    refine ⟨⟨hM, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      rw [erratum2Base] at ha; rw [erratum2Graph_vertices]
      simp only [mem_insert, mem_singleton] at ha ⊢; tauto
    · intro v hv
      rw [hsdiff v hv, hout10]
      refine ⟨⟨pt2 0 0, mem_insert_self _ _⟩, fun w hw => ?_⟩
      simp only [mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · right; ext i; fin_cases i <;> simp
      · left; ext i; fin_cases i <;> simp
    · intro v hv
      rw [hsdiff v hv, GeoDigraph.outDeg_def, hout10]
      exact Finset.card_pair fun h => by rw [pt2_eq_iff] at h; norm_num at h
    · intro a ha
      rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hadj := (erratum2Graph_adj_iff _ _).mp (erratum2Graph.mem_outNeighbors_iff.mp hw)
      rw [hadj.1] at ha
      simp [erratum2Base, pt2_eq_iff] at ha
  have hBsub : erratum2Target ⊆ erratum2Graph.vertices := by
    intro v hv; rw [erratum2Target, mem_singleton] at hv; subst hv
    rw [erratum2Graph_vertices]; simp
  have hmin : IsMinMediatedGraph M erratum2Base erratum2Target erratum2Graph := by
    rw [isMinMediatedGraph_iff]
    refine ⟨inMediatedFamily_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hred).1, hBsub⟩, ?_⟩
    intro G' hG'
    rcases inMediatedFamily_iff.mp hG' with ⟨hG'med, hBG'⟩
    have hAG' : erratum2Base ⊆ G'.vertices := (isMediatedGraph_iff.mp hG'med).2.1
    refine Finset.card_le_card fun v hv => ?_
    rw [erratum2Graph_vertices] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hAG' (by simp [erratum2Base])
    · exact hAG' (by simp [erratum2Base])
    · exact hAG' (by simp [erratum2Base])
    · exact hBG' (by simp [erratum2Target])
  exact ⟨hmin, isMinReducedMediatedGraph_iff_isMinMediatedGraph_and_reduced.mpr ⟨hmin, hred⟩⟩

/-- `erratum2Base = {(0,0), (2,0), (0,2)}` is affinely independent in $\mathbb{R}^2$. -/
theorem erratum2Base_affineIndependent :
    AffineIndependent ℝ (fun a : erratum2Base => (a : Fin 2 → ℝ)) := by
  classical
  rw [affineIndependent_iff]
  intro s w hwsum hwvsub a has
  let w' : (Fin 2 → ℝ) → ℝ := fun x =>
    if hx : ∃ h : x ∈ erratum2Base, ⟨x, h⟩ ∈ s then w ⟨x, hx.1⟩ else 0
  have hw'_eq : ∀ x : erratum2Base, x ∈ s → w' x.1 = w x := by
    intro x hx; simp [w', hx]
  have hw'_zero : ∀ x : erratum2Base, x ∉ s → w' x.1 = 0 := by
    intro x hx; simp [w', hx]
  have hsum_all : ∑ x ∈ erratum2Base, w' x = 0 := by
    rw [← Finset.sum_coe_sort erratum2Base w', ← Finset.sum_subset (Finset.subset_univ s)
      (fun x _ hx => hw'_zero x hx), Finset.sum_congr rfl (fun x hx => hw'_eq x hx)]
    exact hwsum
  have hlin : ∑ x ∈ erratum2Base, w' x • x = 0 := by
    have h1 : ∑ x ∈ s, w x • x.1 = 0 := by
      simpa [Finset.weightedVSub_eq_linear_combination s hwsum] using hwvsub
    rw [← Finset.sum_coe_sort erratum2Base (fun x => w' x • x),
      ← Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => by simp [hw'_zero x hx]),
      Finset.sum_congr rfl (fun x hx => by rw [hw'_eq x hx])]
    exact h1
  have hne01 : pt2 0 0 ≠ pt2 2 0 := fun h => by rw [pt2_eq_iff] at h; norm_num at h
  have hne02 : pt2 0 0 ≠ pt2 0 2 := fun h => by rw [pt2_eq_iff] at h; norm_num at h
  have hne12 : pt2 2 0 ≠ pt2 0 2 := fun h => by rw [pt2_eq_iff] at h; norm_num at h
  have hsum_exp : w' (pt2 0 0) + (w' (pt2 2 0) + w' (pt2 0 2)) = 0 := by
    simpa [erratum2Base, hne01, hne02, hne12] using hsum_all
  have hlin0 : w' (pt2 0 0) * 0 + (w' (pt2 2 0) * 2 + w' (pt2 0 2) * 0) = 0 := by
    have h := congrFun hlin 0
    simpa [erratum2Base, hne01, hne02, hne12] using h
  have hlin1 : w' (pt2 0 0) * 0 + (w' (pt2 2 0) * 0 + w' (pt2 0 2) * 2) = 0 := by
    have h := congrFun hlin 1
    simpa [erratum2Base, hne01, hne02, hne12] using h
  have h0 : w' (pt2 0 0) = 0 := by linarith
  have h1 : w' (pt2 2 0) = 0 := by linarith
  have h2 : w' (pt2 0 2) = 0 := by linarith
  rw [← hw'_eq a has]
  have ha : a.1 ∈ ({pt2 0 0, pt2 2 0, pt2 0 2} : Finset (Fin 2 → ℝ)) := a.2
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with h | h | h <;> rw [h] <;> assumption

/-- `erratum2Graph` has $2$ weak connected components, strictly exceeding $|\mathcal{B}| = 1$. -/
theorem erratum2Graph_weakComponentCount : erratum2Graph.weakComponentCount = 2 := by
  classical
  let H := erratum2Graph.inducedDigraph.toSimpleGraphInclusive
  let f : erratum2Graph.vertices → Bool := fun v => decide (v.1 = pt2 0 2)
  have hf_adj : ∀ u v : erratum2Graph.vertices, H.Adj u v → f u = f v := by
    intro u v huv
    have hdir : erratum2Graph.digraph.Adj u.1 v.1 ∨ erratum2Graph.digraph.Adj v.1 u.1 := by
      simpa [H, Digraph.toSimpleGraphInclusive, GeoDigraph.inducedDigraph_adj] using huv.2
    rcases hdir with h | h <;>
      (rw [erratum2Graph_adj_iff] at h; rcases h with ⟨h1, h2 | h2⟩ <;>
        simp [f, h1, h2, pt2_eq_iff])
  have hf_walk : ∀ u v : erratum2Graph.vertices, H.Walk u v → f u = f v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hf_adj _ _ hadj).trans ih
  let F : erratum2Graph.WeakComponent → Bool :=
    SimpleGraph.ConnectedComponent.lift f (fun u v p _ => hf_walk u v p)
  let v10 : erratum2Graph.vertices := ⟨pt2 1 0, by rw [erratum2Graph_vertices]; simp⟩
  let v00 : erratum2Graph.vertices := ⟨pt2 0 0, by rw [erratum2Graph_vertices]; simp⟩
  let v20 : erratum2Graph.vertices := ⟨pt2 2 0, by rw [erratum2Graph_vertices]; simp⟩
  let v02 : erratum2Graph.vertices := ⟨pt2 0 2, by rw [erratum2Graph_vertices]; simp⟩
  have hadj00 : H.Adj v10 v00 :=
    ⟨fun h => by have hv := congrArg Subtype.val h; rw [pt2_eq_iff] at hv; norm_num at hv,
      Or.inl ((GeoDigraph.inducedDigraph_adj _ _ _).mpr ⟨rfl, Or.inl rfl⟩)⟩
  have hadj20 : H.Adj v10 v20 :=
    ⟨fun h => by have hv := congrArg Subtype.val h; rw [pt2_eq_iff] at hv; norm_num at hv,
      Or.inl ((GeoDigraph.inducedDigraph_adj _ _ _).mpr ⟨rfl, Or.inr rfl⟩)⟩
  have hcomp00 : H.connectedComponentMk v00 = H.connectedComponentMk v10 :=
    SimpleGraph.ConnectedComponent.eq.mpr hadj00.symm.reachable
  have hcomp20 : H.connectedComponentMk v20 = H.connectedComponentMk v10 :=
    SimpleGraph.ConnectedComponent.eq.mpr hadj20.symm.reachable
  have hcover : ∀ c : erratum2Graph.WeakComponent,
      c = H.connectedComponentMk v10 ∨ c = H.connectedComponentMk v02 := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    have hv : v.1 ∈ ({pt2 0 0, pt2 2 0, pt2 0 2, pt2 1 0} : Finset (Fin 2 → ℝ)) := v.2
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact Or.inl ((congrArg H.connectedComponentMk (Subtype.ext h)).trans hcomp00)
    · exact Or.inl ((congrArg H.connectedComponentMk (Subtype.ext h)).trans hcomp20)
    · exact Or.inr (congrArg H.connectedComponentMk (Subtype.ext h))
    · exact Or.inl (congrArg H.connectedComponentMk (Subtype.ext h))
  have hF10 : F (H.connectedComponentMk v10) = false := by
    change decide (pt2 1 0 = pt2 0 2) = false
    rw [decide_eq_false_iff_not]
    intro h; rw [pt2_eq_iff] at h; norm_num at h
  have hF02 : F (H.connectedComponentMk v02) = true := by
    change decide (pt2 0 2 = pt2 0 2) = true; simp
  have hbij : Function.Bijective F := by
    refine ⟨fun c₁ c₂ heq => ?_, fun b => by
      cases b
      · exact ⟨H.connectedComponentMk v10, hF10⟩
      · exact ⟨H.connectedComponentMk v02, hF02⟩⟩
    rcases hcover c₁ with rfl | rfl <;> rcases hcover c₂ with rfl | rfl
    · rfl
    · rw [hF10, hF02] at heq; cases heq
    · rw [hF02, hF10] at heq; cases heq
    · rfl
  rw [GeoDigraph.weakComponentCount_def, Nat.card_congr (Equiv.ofBijective F hbij),
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The isolated vertex $(0,2) \in V \setminus \mathcal{B}$ has indegree $0$, refuting the
literal statement of Corollary 1. -/
theorem erratum2Graph_inDeg_isolated :
    pt2 0 2 ∈ erratum2Graph.vertices \ erratum2Target ∧
    erratum2Graph.inDeg (pt2 0 2) = 0 := by
  constructor
  · rw [mem_sdiff, erratum2Graph_vertices, erratum2Target]
    refine ⟨by simp, fun h => ?_⟩
    rw [mem_singleton, pt2_eq_iff] at h; norm_num at h
  · rw [GeoDigraph.inDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    have hadj := (erratum2Graph_adj_iff _ _).mp (erratum2Graph.mem_inNeighbors_iff.mp hu)
    rcases hadj.2 with h | h <;> (rw [pt2_eq_iff] at h; norm_num at h)

/-- Refutation of the literal universal statement of Theorem 3 (`theo:connected`): even when
$\mathcal{A} \subset \mathbb{Z}^2$ is affinely independent and
$\emptyset \neq \mathcal{B} \subset \mathrm{conv}(\mathcal{A}) \cap \mathbb{Z}^2$, a minimal
reduced $\mathcal{A}$-mediated graph for $\mathcal{B}$ can have strictly more than
$|\mathcal{B}|$ weak connected components. -/
theorem not_literal_theorem3_connected :
    ¬ ∀ (M : Set (Fin 2 → ℝ)) (A B : Finset (Fin 2 → ℝ)) (G : GeoDigraph 2),
      AffineIndependent ℝ (fun a : A => (a : Fin 2 → ℝ)) →
      B.Nonempty →
      (B : Set (Fin 2 → ℝ)) ⊆ convexHull ℝ (A : Set (Fin 2 → ℝ)) →
      IsMinReducedMediatedGraph M A B G →
      G.weakComponentCount ≤ B.card := by
  intro hall
  have hmin := erratum2Graph_isMinMediatedGraph (intLattice 2)
    erratum2Graph_vertices_subset_intLattice
  have hBconv : (erratum2Target : Set (Fin 2 → ℝ)) ⊆
      convexHull ℝ (erratum2Base : Set (Fin 2 → ℝ)) := by
    have hfam := inMediatedFamily_iff.mp (isMinMediatedGraph_iff.mp hmin.1).1
    exact (Finset.coe_subset.mpr hfam.2).trans
      (isMediatedGraph_vertices_subset_convexHull hfam.1)
  have hle := hall (intLattice 2) erratum2Base erratum2Target erratum2Graph
    erratum2Base_affineIndependent ⟨pt2 1 0, mem_singleton_self _⟩ hBconv hmin.2
  rw [erratum2Graph_weakComponentCount, erratum2Target, Finset.card_singleton] at hle
  omega

/-- Refutation of the literal universal statement of Corollary 1: even when
$\mathcal{A} \subset \mathbb{Z}^2$ is affinely independent and
$\emptyset \neq \mathcal{B} \subset \mathrm{conv}(\mathcal{A}) \cap \mathbb{Z}^2$, a minimal
reduced $\mathcal{A}$-mediated graph for $\mathcal{B}$ can have a vertex in
$V \setminus \mathcal{B}$ of indegree $0$. -/
theorem not_literal_corollary1_inDeg :
    ¬ ∀ (M : Set (Fin 2 → ℝ)) (A B : Finset (Fin 2 → ℝ)) (G : GeoDigraph 2),
      AffineIndependent ℝ (fun a : A => (a : Fin 2 → ℝ)) →
      B.Nonempty →
      (B : Set (Fin 2 → ℝ)) ⊆ convexHull ℝ (A : Set (Fin 2 → ℝ)) →
      IsMinReducedMediatedGraph M A B G →
      ∀ v ∈ G.vertices \ B, 1 ≤ G.inDeg v := by
  intro hall
  have hmin := erratum2Graph_isMinMediatedGraph (intLattice 2)
    erratum2Graph_vertices_subset_intLattice
  have hBconv : (erratum2Target : Set (Fin 2 → ℝ)) ⊆
      convexHull ℝ (erratum2Base : Set (Fin 2 → ℝ)) := by
    have hfam := inMediatedFamily_iff.mp (isMinMediatedGraph_iff.mp hmin.1).1
    exact (Finset.coe_subset.mpr hfam.2).trans
      (isMediatedGraph_vertices_subset_convexHull hfam.1)
  have hiso := erratum2Graph_inDeg_isolated
  have hle := hall (intLattice 2) erratum2Base erratum2Target erratum2Graph
    erratum2Base_affineIndependent ⟨pt2 1 0, mem_singleton_self _⟩ hBconv hmin.2
    (pt2 0 2) hiso.1
  omega

/-! ### General Directed Reachability & Sharp Repairs of Theorem 3 and Corollary 1 -/

/-- Directed reachability in a geometric digraph: there exists a directed path from `u` to `v`. -/
def DirReachable {d : ℕ} (G : GeoDigraph d) (u v : Fin d → ℝ) : Prop :=
  Relation.ReflTransGen G.digraph.Adj u v

theorem dirReachable_iff {d : ℕ} {G : GeoDigraph d} {u v : Fin d → ℝ} :
    DirReachable G u v ↔ Relation.ReflTransGen G.digraph.Adj u v := by rfl

theorem dirReachable_refl {d : ℕ} (G : GeoDigraph d) (u : Fin d → ℝ) :
    DirReachable G u u :=
  Relation.ReflTransGen.refl

theorem dirReachable_trans {d : ℕ} {G : GeoDigraph d} {u v w : Fin d → ℝ}
    (h₁ : DirReachable G u v) (h₂ : DirReachable G v w) :
    DirReachable G u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem dirReachable_of_adj {d : ℕ} {G : GeoDigraph d} {u v : Fin d → ℝ}
    (h : G.digraph.Adj u v) : DirReachable G u v :=
  Relation.ReflTransGen.single h

/-- General reachability property of minimal mediated graphs: in any minimal
$\mathcal{A}$-mediated graph $G$ for $\mathcal{B}$, every non-base vertex
$v \in V \setminus \mathcal{A}$ is reachable by a directed path from some $b \in \mathcal{B}$. -/
theorem isMinMediatedGraph_reachable_of_not_mem_base {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A B G) {v : Fin d → ℝ} (hv : v ∈ G.vertices \ A) :
    ∃ b ∈ B, DirReachable G b v := by
  classical
  rcases isMinMediatedGraph_iff.mp hG with ⟨hGfam, hmin⟩
  rcases inMediatedFamily_iff.mp hGfam with ⟨hGmed, hBG⟩
  have hG' := isMediatedGraph_iff.mp hGmed
  let R : Finset (Fin d → ℝ) := G.vertices.filter (fun u => ∃ b ∈ B, DirReachable G b u)
  let V'' : Finset (Fin d → ℝ) := A ∪ R
  have hV''_sub : V'' ⊆ G.vertices := Finset.union_subset hG'.2.1 (Finset.filter_subset _ _)
  have hBV'' : B ⊆ V'' := by
    intro b hb
    exact mem_union_right _ (mem_filter.mpr ⟨hBG hb, b, hb, dirReachable_refl G b⟩)
  have hV''_med : IsMediatedGraph M A (G.induceSub V'') := by
    rw [isMediatedGraph_iff, GeoDigraph.induceSub_vertices]
    refine ⟨(Finset.coe_subset.mpr hV''_sub).trans hG'.1, Finset.subset_union_left, ?_⟩
    intro u hu
    rcases mem_sdiff.mp hu with ⟨huV'', huA⟩
    have huR : u ∈ R := (mem_union.mp huV'').resolve_left huA
    rcases mem_filter.mp huR with ⟨huV, b, hbB, hreach⟩
    have hout : (G.induceSub V'').outNeighbors u = G.outNeighbors u := by
      ext w
      rw [(G.induceSub V'').mem_outNeighbors_iff, GeoDigraph.induceSub_adj, G.mem_outNeighbors_iff]
      refine ⟨fun h => h.2.2, fun hadj => ⟨huV'', ?_, hadj⟩⟩
      have hwV : w ∈ G.vertices := (G.adj_mem u w hadj).2
      have hwR : w ∈ R := mem_filter.mpr
        ⟨hwV, b, hbB, dirReachable_trans hreach (dirReachable_of_adj hadj)⟩
      exact mem_union_right _ hwR
    rw [hout]
    exact hG'.2.2 u (mem_sdiff.mpr ⟨huV, huA⟩)
  have hV''_fam : InMediatedFamily M A B (G.induceSub V'') :=
    inMediatedFamily_iff.mpr ⟨hV''_med, by simpa using hBV''⟩
  have hcard : G.vertices.card ≤ V''.card := by
    simpa [GeoDigraph.induceSub_vertices] using hmin (G.induceSub V'') hV''_fam
  have hV''_eq : V'' = G.vertices := Finset.eq_of_subset_of_card_le hV''_sub hcard
  have hvV'' : v ∈ V'' := hV''_eq ▸ (mem_sdiff.mp hv).1
  have hvR : v ∈ R := (mem_union.mp hvV'').resolve_left (mem_sdiff.mp hv).2
  exact (mem_filter.mp hvR).2

/-- Repaired Corollary 1 (general form): in any minimal $\mathcal{A}$-mediated graph $G$ for
$\mathcal{B}$, every vertex $v \in V \setminus (\mathcal{A} \cup \mathcal{B})$ has indegree at
least $1$. -/
theorem isMinMediatedGraph_inDeg_pos_of_not_mem_union {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A B G) {v : Fin d → ℝ} (hv : v ∈ G.vertices \ (A ∪ B)) :
    1 ≤ G.inDeg v := by
  rcases mem_sdiff.mp hv with ⟨hvV, hvAB⟩
  have hvA : v ∉ A := fun h => hvAB (mem_union_left _ h)
  have hvB : v ∉ B := fun h => hvAB (mem_union_right _ h)
  obtain ⟨b, hbB, hreach⟩ :=
    isMinMediatedGraph_reachable_of_not_mem_base hG (mem_sdiff.mpr ⟨hvV, hvA⟩)
  have hne : b ≠ v := fun h => hvB (h ▸ hbB)
  rcases Relation.ReflTransGen.cases_tail (dirReachable_iff.mp hreach) with rfl | ⟨u, _, huv⟩
  · exact absurd rfl hne
  · rw [GeoDigraph.inDeg_def]
    exact Finset.one_le_card.mpr ⟨u, G.mem_inNeighbors_iff.mpr huv⟩

/-- Two vertices connected by a directed path in `G` lie in the same weak connected component. -/
theorem weakComponent_eq_of_dirReachable {d : ℕ} {G : GeoDigraph d}
    {u v : Fin d → ℝ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
    (h : DirReachable G u v) :
    G.inducedDigraph.toSimpleGraphInclusive.connectedComponentMk ⟨u, hu⟩ =
      G.inducedDigraph.toSimpleGraphInclusive.connectedComponentMk ⟨v, hv⟩ := by
  have hrt : Relation.ReflTransGen G.digraph.Adj u v := dirReachable_iff.mp h
  clear h
  induction hrt with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hb : b ∈ G.vertices := (G.adj_mem b c hbc).1
    have hne : (⟨b, hb⟩ : G.vertices) ≠ ⟨c, hv⟩ := by
      intro heq
      have hbc_eq : b = c := congrArg Subtype.val heq
      subst hbc_eq
      exact G.loopless.not_adj_self b hbc
    have hadj : G.inducedDigraph.toSimpleGraphInclusive.Adj ⟨b, hb⟩ ⟨c, hv⟩ :=
      ⟨hne, Or.inl ((G.inducedDigraph_adj ⟨b, hb⟩ ⟨c, hv⟩).mpr hbc)⟩
    exact (ih hb).trans (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)

/-- Base vertices in $\mathcal{A} \setminus \mathcal{B}$ that receive no incoming arc from any
non-base vertex $u \in V \setminus \mathcal{A}$. -/
noncomputable def unreachedBaseVertices {d : ℕ} (G : GeoDigraph d)
    (A B : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  @Finset.filter _ (fun a => ∀ u ∈ G.vertices \ A, ¬ G.digraph.Adj u a)
    (Classical.decPred _) (A \ B)

@[simp]
theorem mem_unreachedBaseVertices_iff {d : ℕ} {G : GeoDigraph d}
    {A B : Finset (Fin d → ℝ)} {a : Fin d → ℝ} :
    a ∈ unreachedBaseVertices G A B ↔
      a ∈ A \ B ∧ ∀ u ∈ G.vertices \ A, ¬ G.digraph.Adj u a := by
  classical
  simp [unreachedBaseVertices]

theorem unreachedBaseVertices_subset {d : ℕ} (G : GeoDigraph d) (A B : Finset (Fin d → ℝ)) :
    unreachedBaseVertices G A B ⊆ A \ B :=
  fun _ ha => (mem_unreachedBaseVertices_iff.mp ha).1

/-- Repaired Theorem 3 (sharp general form): the number of weak connected components of any
minimal $\mathcal{A}$-mediated graph $G$ for $\mathcal{B}$ is at most $|\mathcal{B}|$ plus the
number of base vertices in $\mathcal{A} \setminus \mathcal{B}$ receiving no arc from
$V \setminus \mathcal{A}$. -/
theorem isMinMediatedGraph_weakComponentCount_le_add {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A B G) :
    G.weakComponentCount ≤ B.card + (unreachedBaseVertices G A B).card := by
  classical
  rcases isMinMediatedGraph_iff.mp hG with ⟨hGfam, _⟩
  rcases inMediatedFamily_iff.mp hGfam with ⟨hGmed, hBG⟩
  have hAG : A ⊆ G.vertices := (isMediatedGraph_iff.mp hGmed).2.1
  let Aiso : Finset (Fin d → ℝ) := unreachedBaseVertices G A B
  let S : Finset (Fin d → ℝ) := B ∪ Aiso
  have hSsub : S ⊆ G.vertices := by
    refine Finset.union_subset hBG ?_
    exact (unreachedBaseVertices_subset G A B).trans (Finset.sdiff_subset.trans hAG)
  have hdisj : Disjoint B Aiso := by
    rw [Finset.disjoint_left]
    intro x hxB hxAiso
    exact (mem_sdiff.mp (mem_unreachedBaseVertices_iff.mp hxAiso).1).2 hxB
  have hScard : S.card = B.card + Aiso.card := Finset.card_union_of_disjoint hdisj
  let f : S → G.WeakComponent := fun x =>
    G.inducedDigraph.toSimpleGraphInclusive.connectedComponentMk ⟨x.1, hSsub x.2⟩
  have hsurj : Function.Surjective f := by
    intro c
    refine SimpleGraph.ConnectedComponent.ind (fun v => ?_) c
    by_cases hvA : v.1 ∈ A
    · by_cases hvB : v.1 ∈ B
      · exact ⟨⟨v.1, mem_union_left _ hvB⟩, rfl⟩
      · by_cases hex : ∃ u ∈ G.vertices \ A, G.digraph.Adj u v.1
        · rcases hex with ⟨u, hu, huv⟩
          obtain ⟨b, hbB, hbu⟩ := isMinMediatedGraph_reachable_of_not_mem_base hG hu
          have hbv : DirReachable G b v.1 := dirReachable_trans hbu (dirReachable_of_adj huv)
          exact ⟨⟨b, mem_union_left _ hbB⟩,
            weakComponent_eq_of_dirReachable (hBG hbB) v.2 hbv⟩
        · push Not at hex
          have hvAiso : v.1 ∈ Aiso :=
            mem_unreachedBaseVertices_iff.mpr ⟨mem_sdiff.mpr ⟨hvA, hvB⟩, hex⟩
          exact ⟨⟨v.1, mem_union_right _ hvAiso⟩, rfl⟩
    · obtain ⟨b, hbB, hbv⟩ :=
        isMinMediatedGraph_reachable_of_not_mem_base hG (mem_sdiff.mpr ⟨v.2, hvA⟩)
      exact ⟨⟨b, mem_union_left _ hbB⟩,
        weakComponent_eq_of_dirReachable (hBG hbB) v.2 hbv⟩
  rw [GeoDigraph.weakComponentCount_def, ← hScard]
  calc
    Nat.card G.WeakComponent ≤ Nat.card S := Nat.card_le_card_of_surjective f hsurj
    _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Corollary of the general bound: any minimal $\mathcal{A}$-mediated graph for $\mathcal{B}$
has at most $|\mathcal{B}| + |\mathcal{A} \setminus \mathcal{B}| = |\mathcal{A} \cup \mathcal{B}|$
weak connected components. -/
theorem isMinMediatedGraph_weakComponentCount_le_card_union {d : ℕ} {M : Set (Fin d → ℝ)}
    {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A B G) :
    G.weakComponentCount ≤ (A ∪ B).card := by
  classical
  have h1 := isMinMediatedGraph_weakComponentCount_le_add hG
  have h2 : (unreachedBaseVertices G A B).card ≤ (A \ B).card :=
    Finset.card_le_card (unreachedBaseVertices_subset G A B)
  have h3 : (A \ B).card + B.card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  omega

/-- Under the open-simplex interior hypothesis, every base vertex $a \in \mathcal{A}$ receives an
incoming arc from a non-base vertex $u \in V \setminus \mathcal{A}$. -/
theorem isMediatedGraph_exists_nonbase_inNeighbor_of_openSimplex {d : ℕ}
    {M : Set (Fin d → ℝ)} {A : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMediatedGraph M A G)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (hcard : 2 ≤ A.card)
    {v : Fin d → ℝ} (hvV : v ∈ G.vertices) (hvOpen : inOpenSimplex A v) :
    ∀ a ∈ A, ∃ u ∈ G.vertices \ A, G.digraph.Adj u a := by
  rcases exists_reduced_of_isMediatedGraph hG with ⟨G', hV', hsub', hred'⟩
  have hmed' : IsMediatedGraph M A G' := (isReducedMediatedGraph_iff.mp hred').1
  have hindeg := isMediatedGraph_inDeg_pos_of_openSimplex hmed' haff hcard (hV'.symm ▸ hvV) hvOpen
  intro a ha
  have hpos : 1 ≤ G'.inDeg a := hindeg a ha
  rw [GeoDigraph.inDeg_def] at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hadj' : G'.digraph.Adj u a := G'.mem_inNeighbors_iff.mp hu
  have huV : u ∈ G.vertices := hV' ▸ (G'.adj_mem u a hadj').1
  have huA : u ∉ A := by
    intro huA
    have hdeg0 : G'.outDeg u = 0 := (isReducedMediatedGraph_iff.mp hred').2.2 u huA
    rw [GeoDigraph.outDeg_def, Finset.card_eq_zero] at hdeg0
    have haout : a ∈ G'.outNeighbors u := G'.mem_outNeighbors_iff.mpr hadj'
    rw [hdeg0] at haout
    exact Finset.notMem_empty a haout
  exact ⟨u, mem_sdiff.mpr ⟨huV, huA⟩, hsub' u a hadj'⟩

private theorem singleton_mem_of_inOpenSimplex {d : ℕ} {A : Finset (Fin d → ℝ)}
    {b : Fin d → ℝ} (hcard : A.card = 1) (hopen : inOpenSimplex A b) :
    A = {b} := by
  rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
  rcases inOpenSimplex_iff.mp hopen with ⟨w, _, hwsum, hweq⟩
  simp only [Finset.sum_singleton] at hwsum hweq
  rw [hwsum, one_smul] at hweq
  rw [hweq]

/-- Repaired Theorem 3 (`theo:connected`, interior hypothesis): if $\mathcal{A}$ is affinely
independent and $\mathcal{B}$ meets the relative interior $\mathrm{conv}(\mathcal{A})^\circ$,
then any minimal $\mathcal{A}$-mediated graph for $\mathcal{B}$ has at most $|\mathcal{B}|$ weak
connected components. -/
theorem isMinMediatedGraph_weakComponentCount_le_of_openSimplex {d : ℕ}
    {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A B G)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (hopen : ∃ b ∈ B, inOpenSimplex A b) :
    G.weakComponentCount ≤ B.card := by
  classical
  rcases hopen with ⟨b, hbB, hbOpen⟩
  have hle := isMinMediatedGraph_weakComponentCount_le_add hG
  have hAcard_pos : 0 < A.card := by
    rcases inOpenSimplex_iff.mp hbOpen with ⟨w, _, hwsum, _⟩
    by_contra h0
    have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hAe, Finset.sum_empty] at hwsum
    norm_num at hwsum
  have hfilt_empty : unreachedBaseVertices G A B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_unreachedBaseVertices_iff.mp ha with ⟨haAB, hno⟩
    rcases mem_sdiff.mp haAB with ⟨haA, haB⟩
    by_cases h1 : A.card = 1
    · have hAeq : A = {b} := singleton_mem_of_inOpenSimplex h1 hbOpen
      rw [hAeq, mem_singleton] at haA
      exact haB (haA ▸ hbB)
    · have h2 : 2 ≤ A.card := by omega
      rcases inMediatedFamily_iff.mp (isMinMediatedGraph_iff.mp hG).1 with ⟨hGmed, hBG⟩
      obtain ⟨u, hu, hua⟩ := isMediatedGraph_exists_nonbase_inNeighbor_of_openSimplex
        hGmed haff h2 (hBG hbB) hbOpen a haA
      exact hno u hu hua
  rw [hfilt_empty, Finset.card_empty, add_zero] at hle
  exact hle

/-- Repaired Corollary 1 (interior hypothesis): if $\mathcal{A}$ is affinely independent and
$\mathcal{B}$ meets the relative interior $\mathrm{conv}(\mathcal{A})^\circ$, then every vertex
$v \in V \setminus \mathcal{B}$ in a minimal $\mathcal{A}$-mediated graph for $\mathcal{B}$ has
indegree at least $1$. -/
theorem isMinMediatedGraph_inDeg_pos_of_openSimplex {d : ℕ}
    {M : Set (Fin d → ℝ)} {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hG : IsMinMediatedGraph M A B G)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (hopen : ∃ b ∈ B, inOpenSimplex A b) :
    ∀ v ∈ G.vertices \ B, 1 ≤ G.inDeg v := by
  intro v hv
  rcases mem_sdiff.mp hv with ⟨hvV, hvB⟩
  by_cases hvA : v ∈ A
  · rcases hopen with ⟨b, hbB, hbOpen⟩
    have h2 : 2 ≤ A.card := by
      by_contra hlt
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨v, hvA⟩
      have h1 : A.card = 1 := by omega
      have hAeq : A = {b} := singleton_mem_of_inOpenSimplex h1 hbOpen
      rw [hAeq, mem_singleton] at hvA
      exact hvB (hvA ▸ hbB)
    rcases inMediatedFamily_iff.mp (isMinMediatedGraph_iff.mp hG).1 with ⟨hGmed, hBG⟩
    exact isMediatedGraph_inDeg_pos_of_openSimplex hGmed haff h2 (hBG hbB) hbOpen v hvA
  · exact isMinMediatedGraph_inDeg_pos_of_not_mem_union hG
      (mem_sdiff.mpr ⟨hvV, fun h => (mem_union.mp h).elim hvA hvB⟩)

/-! ### Theorem 7 (`theo:maximal`): Maximal Mediated Graphs and Sets -/

/-- Theorem 7, part 1 (`theo:maximal`): An $\mathcal{A}$-mediated graph $G = (V, A)$ is maximal
(in vertex cardinality) if and only if $V$ is the inclusion-maximal $\mathcal{A}$-mediated set. -/
theorem isMaxMediatedGraph_iff_isMaxMediatedSet {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsMediatedGraph M A G) :
    IsMaxMediatedGraph M A G ↔ IsMaxMediatedSet M A G.vertices := by
  classical
  rw [isMaxMediatedGraph_iff, isMaxMediatedSet_iff]
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨isMediatedSet_iff.mpr ⟨G, hG, rfl⟩, ?_⟩
    intro V' hV'
    rcases isMediatedSet_iff.mp hV' with ⟨G', hG', rfl⟩
    have hunion : IsMediatedGraph M A (G.union G') := by
      simpa [Finset.union_idempotent] using isMediatedGraph_union hG hG'
    have hcard : (G.vertices ∪ G'.vertices).card ≤ G.vertices.card := by
      simpa [GeoDigraph.union_vertices] using hmax (G.union G') hunion
    have heq : G.vertices = G.vertices ∪ G'.vertices :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard
    intro v hv
    rw [heq]
    exact mem_union_right _ hv
  · rintro ⟨_, hmaxSet⟩
    refine ⟨hG, ?_⟩
    intro G' hG'
    have hsub : G'.vertices ⊆ G.vertices :=
      hmaxSet G'.vertices (isMediatedSet_iff.mpr ⟨G', hG', rfl⟩)
    exact Finset.card_le_card hsub

/-- Uniqueness of the inclusion-maximal $\mathcal{A}$-mediated set. -/
theorem isMaxMediatedSet_unique {d : ℕ} {M : Set (Fin d → ℝ)}
    {A V₁ V₂ : Finset (Fin d → ℝ)}
    (h₁ : IsMaxMediatedSet M A V₁) (h₂ : IsMaxMediatedSet M A V₂) :
    V₁ = V₂ :=
  Finset.Subset.antisymm
    ((isMaxMediatedSet_iff.mp h₂).2 V₁ (isMaxMediatedSet_iff.mp h₁).1)
    ((isMaxMediatedSet_iff.mp h₁).2 V₂ (isMaxMediatedSet_iff.mp h₂).1)

/-- Theorem 7, part 2 (`theo:maximal`): Any two maximal $\mathcal{A}$-mediated graphs have the
same vertex set. -/
theorem isMaxMediatedGraph_vertices_eq {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {G₁ G₂ : GeoDigraph d}
    (h₁ : IsMaxMediatedGraph M A G₁) (h₂ : IsMaxMediatedGraph M A G₂) :
    G₁.vertices = G₂.vertices :=
  isMaxMediatedSet_unique
    ((isMaxMediatedGraph_iff_isMaxMediatedSet (isMaxMediatedGraph_iff.mp h₁).1).mp h₁)
    ((isMaxMediatedGraph_iff_isMaxMediatedSet (isMaxMediatedGraph_iff.mp h₂).1).mp h₂)

/-- Existence of a reduced maximal $\mathcal{A}$-mediated graph in any lattice domain
$\mathbb{M} \subseteq \mathbb{Z}^d$ containing $\mathcal{A}$. -/
theorem exists_isMaxMediatedGraph_of_subset_intLattice {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} (hMZ : M ⊆ intLattice d)
    (hAM : (A : Set (Fin d → ℝ)) ⊆ M) :
    ∃ G : GeoDigraph d, IsReducedMediatedGraph M A G ∧ IsMaxMediatedGraph M A G := by
  classical
  let S : Finset (Fin d → ℝ) := (convexHull_inter_intLattice_finite A).toFinset
  have hbound : ∀ G : GeoDigraph d, IsMediatedGraph M A G → G.vertices.card ≤ S.card := by
    intro G hG
    refine Finset.card_le_card ?_
    intro v hv
    rw [Set.Finite.mem_toFinset]
    exact ⟨isMediatedGraph_vertices_subset_convexHull hG hv,
      hMZ ((isMediatedGraph_iff.mp hG).1 hv)⟩
  let cards : Finset ℕ :=
    (Finset.range (S.card + 1)).filter
      (fun k => ∃ G : GeoDigraph d, IsMediatedGraph M A G ∧ G.vertices.card = k)
  have hne : cards.Nonempty := by
    have hle : A.card ≤ S.card := by
      simpa [edgelessGraph_vertices] using
        hbound (edgelessGraph A) (edgelessGraph_isMediatedGraph hAM)
    exact ⟨A.card, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), edgelessGraph A,
      edgelessGraph_isMediatedGraph hAM, by simp [edgelessGraph_vertices]⟩⟩
  let kmax := cards.max' hne
  have hkmax_mem : kmax ∈ cards := Finset.max'_mem cards hne
  rcases (mem_filter.mp hkmax_mem).2 with ⟨G₀, hG₀med, hG₀card⟩
  have hG₀max : IsMaxMediatedGraph M A G₀ := by
    rw [isMaxMediatedGraph_iff]
    refine ⟨hG₀med, fun G' hG' => ?_⟩
    have hmem : G'.vertices.card ∈ cards :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound G' hG')), G', hG', rfl⟩
    rw [hG₀card]
    exact Finset.le_max' cards G'.vertices.card hmem
  rcases exists_reduced_of_isMediatedGraph hG₀med with ⟨G, hVG, _, hGred⟩
  refine ⟨G, hGred, ?_⟩
  rw [isMaxMediatedGraph_iff]
  exact ⟨(isReducedMediatedGraph_iff.mp hGred).1, fun G' hG' => by
    rw [hVG]
    exact (isMaxMediatedGraph_iff.mp hG₀max).2 G' hG'⟩

/-- Existence of the unique maximal $\mathcal{A}$-mediated set in any lattice domain
$\mathbb{M} \subseteq \mathbb{Z}^d$ containing $\mathcal{A}$. -/
theorem exists_isMaxMediatedSet_of_subset_intLattice {d : ℕ} {M : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} (hMZ : M ⊆ intLattice d)
    (hAM : (A : Set (Fin d → ℝ)) ⊆ M) :
    ∃ V : Finset (Fin d → ℝ), IsMaxMediatedSet M A V := by
  obtain ⟨G, _, hmax⟩ := exists_isMaxMediatedGraph_of_subset_intLattice hMZ hAM
  exact ⟨G.vertices,
    (isMaxMediatedGraph_iff_isMaxMediatedSet (isMaxMediatedGraph_iff.mp hmax).1).mp hmax⟩

/-! ### Even-Children Maximal Mediated Graphs and Sets -/

/-- Even-children analogue of Theorem 7: an even-children $\mathcal{A}$-mediated graph $G$ is
maximal (in vertex cardinality) iff its vertex set is the inclusion-maximal even-children
$\mathcal{A}$-mediated set $\overline{\mathcal{A}}$. -/
theorem isMaxEvenMediatedGraph_iff_isMaxEvenMediatedSet {d : ℕ}
    {A : Finset (Fin d → ℝ)} {G : GeoDigraph d} (hG : IsEvenMediatedGraph A G) :
    IsMaxEvenMediatedGraph A G ↔ IsMaxEvenMediatedSet A G.vertices := by
  classical
  rw [isMaxEvenMediatedGraph_iff, isMaxEvenMediatedSet_iff]
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨isEvenMediatedSet_iff.mpr ⟨G, hG, rfl⟩, ?_⟩
    intro V' hV'
    rcases isEvenMediatedSet_iff.mp hV' with ⟨G', hG', rfl⟩
    have hunion : IsEvenMediatedGraph A (G.union G') := by
      simpa [Finset.union_idempotent] using isEvenMediatedGraph_union hG hG'
    have hcard : (G.vertices ∪ G'.vertices).card ≤ G.vertices.card := by
      simpa [GeoDigraph.union_vertices] using hmax (G.union G') hunion
    have heq : G.vertices = G.vertices ∪ G'.vertices :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard
    intro v hv
    rw [heq]
    exact mem_union_right _ hv
  · rintro ⟨_, hmaxSet⟩
    refine ⟨hG, ?_⟩
    intro G' hG'
    have hsub : G'.vertices ⊆ G.vertices :=
      hmaxSet G'.vertices (isEvenMediatedSet_iff.mpr ⟨G', hG', rfl⟩)
    exact Finset.card_le_card hsub

/-- Uniqueness of the inclusion-maximal even-children $\mathcal{A}$-mediated set. -/
theorem isMaxEvenMediatedSet_unique {d : ℕ} {A V₁ V₂ : Finset (Fin d → ℝ)}
    (h₁ : IsMaxEvenMediatedSet A V₁) (h₂ : IsMaxEvenMediatedSet A V₂) :
    V₁ = V₂ :=
  Finset.Subset.antisymm
    ((isMaxEvenMediatedSet_iff.mp h₂).2 V₁ (isMaxEvenMediatedSet_iff.mp h₁).1)
    ((isMaxEvenMediatedSet_iff.mp h₁).2 V₂ (isMaxEvenMediatedSet_iff.mp h₂).1)

/-- Any two maximal even-children $\mathcal{A}$-mediated graphs have the same vertex set. -/
theorem isMaxEvenMediatedGraph_vertices_eq {d : ℕ} {A : Finset (Fin d → ℝ)}
    {G₁ G₂ : GeoDigraph d}
    (h₁ : IsMaxEvenMediatedGraph A G₁) (h₂ : IsMaxEvenMediatedGraph A G₂) :
    G₁.vertices = G₂.vertices :=
  isMaxEvenMediatedSet_unique
    ((isMaxEvenMediatedGraph_iff_isMaxEvenMediatedSet (isMaxEvenMediatedGraph_iff.mp h₁).1).mp h₁)
    ((isMaxEvenMediatedGraph_iff_isMaxEvenMediatedSet (isMaxEvenMediatedGraph_iff.mp h₂).1).mp h₂)

/-- Existence of a reduced maximal even-children $\mathcal{A}$-mediated graph for any finite
$\mathcal{A} \subset \mathbb{Z}^d$. -/
theorem exists_isMaxEvenMediatedGraph {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hAZ : (A : Set (Fin d → ℝ)) ⊆ intLattice d) :
    ∃ G : GeoDigraph d, IsReducedEvenMediatedGraph A G ∧ IsMaxEvenMediatedGraph A G := by
  classical
  let S : Finset (Fin d → ℝ) := (convexHull_inter_intLattice_finite A).toFinset
  have hbound : ∀ G : GeoDigraph d, IsEvenMediatedGraph A G → G.vertices.card ≤ S.card := by
    intro G hG
    have hmed : IsMediatedGraph (intLattice d) A G := (isEvenMediatedGraph_iff.mp hG).1
    refine Finset.card_le_card ?_
    intro v hv
    rw [Set.Finite.mem_toFinset]
    exact ⟨isMediatedGraph_vertices_subset_convexHull hmed hv,
      (isMediatedGraph_iff.mp hmed).1 hv⟩
  let cards : Finset ℕ :=
    (Finset.range (S.card + 1)).filter
      (fun k => ∃ G : GeoDigraph d, IsEvenMediatedGraph A G ∧ G.vertices.card = k)
  have hedgEven : IsEvenMediatedGraph A (edgelessGraph A) := by
    rcases isReducedEvenMediatedGraph_iff.mp (edgelessGraph_isReducedEvenMediatedGraph hAZ) with
      ⟨hred, heven⟩
    exact isEvenMediatedGraph_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hred).1, heven⟩
  have hne : cards.Nonempty := by
    have hle : A.card ≤ S.card := by
      simpa [edgelessGraph_vertices] using hbound (edgelessGraph A) hedgEven
    exact ⟨A.card, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), edgelessGraph A,
      hedgEven, by simp [edgelessGraph_vertices]⟩⟩
  let kmax := cards.max' hne
  have hkmax_mem : kmax ∈ cards := Finset.max'_mem cards hne
  rcases (mem_filter.mp hkmax_mem).2 with ⟨G₀, hG₀even, hG₀card⟩
  have hG₀max : IsMaxEvenMediatedGraph A G₀ := by
    rw [isMaxEvenMediatedGraph_iff]
    refine ⟨hG₀even, fun G' hG' => ?_⟩
    have hmem : G'.vertices.card ∈ cards :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound G' hG')), G', hG', rfl⟩
    rw [hG₀card]
    exact Finset.le_max' cards G'.vertices.card hmem
  rcases exists_reducedEven_of_isEvenMediatedGraph hG₀even with ⟨G, hVG, _, hGred⟩
  have hGeven : IsEvenMediatedGraph A G := by
    rcases isReducedEvenMediatedGraph_iff.mp hGred with ⟨hred, heven⟩
    exact isEvenMediatedGraph_iff.mpr ⟨(isReducedMediatedGraph_iff.mp hred).1, heven⟩
  refine ⟨G, hGred, ?_⟩
  rw [isMaxEvenMediatedGraph_iff]
  exact ⟨hGeven, fun G' hG' => by
    rw [hVG]
    exact (isMaxEvenMediatedGraph_iff.mp hG₀max).2 G' hG'⟩

/-- Existence of the unique maximal even-children $\mathcal{A}$-mediated set
$\overline{\mathcal{A}}$ for any finite $\mathcal{A} \subset \mathbb{Z}^d$. -/
theorem exists_isMaxEvenMediatedSet {d : ℕ} {A : Finset (Fin d → ℝ)}
    (hAZ : (A : Set (Fin d → ℝ)) ⊆ intLattice d) :
    ∃ V : Finset (Fin d → ℝ), IsMaxEvenMediatedSet A V := by
  obtain ⟨G, _, hmax⟩ := exists_isMaxEvenMediatedGraph hAZ
  exact ⟨G.vertices,
    (isMaxEvenMediatedGraph_iff_isMaxEvenMediatedSet (isMaxEvenMediatedGraph_iff.mp hmax).1).mp
      hmax⟩

end Papers.arxiv_2502_03288
