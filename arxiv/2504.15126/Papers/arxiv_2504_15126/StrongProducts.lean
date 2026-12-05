module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Topological persistence of
   configuration spaces and independence complexes for digraphs", arXiv:2504.15126,
   https://arxiv.org/abs/2504.15126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.StrongProduct
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import PaperLib.Combinatorics.SpectralGraph.ShannonPower
public import Papers.arxiv_2504_15126.ConfigurationPersistence

/-!
# Strong Products and Metric Formulas for Digraphs

Formalization of Section 5.1 (`\label{s-5}`, Lemmas 5.1, 5.3, and 5.6, and Corollaries 5.2, 5.4,
5.5, and 5.7) of Shiquan Ren, *Topological persistence of configuration spaces and independence
complexes for digraphs* (`arXiv:2504.15126`), under standard Lean axioms on canonical `Digraph`,
`SimpleGraph`, and `AbstractSimplicialComplex` carriers.

## Main declarations

- `Papers.«arxiv-2504.15126».toSimpleGraphInclusive_strongProd_le`,
  `Papers.«arxiv-2504.15126».toSimpleGraphInclusive_strongPow_le`,
  `Papers.«arxiv-2504.15126».toSimpleGraphInclusive_strongProd_segmentDigraph_lt`,
  `Papers.«arxiv-2504.15126».toSimpleGraphInclusive_strongPow_two_segmentDigraph_lt`
- `Papers.«arxiv-2504.15126».edist_digraphStrongProd`,
  `Papers.«arxiv-2504.15126».edist_digraphStrongPow`,
  `Papers.«arxiv-2504.15126».edist_graphStrongProd`,
  `Papers.«arxiv-2504.15126».edist_graphStrongPow`,
  `Papers.«arxiv-2504.15126».symmEdist_strongProd`,
  `Papers.«arxiv-2504.15126».symmEdist_strongPow`,
  `Papers.«arxiv-2504.15126».max_symmEdist_le_symmEdist_strongProd`,
  `Papers.«arxiv-2504.15126».iSup_symmEdist_le_symmEdist_strongPow`,
  `Papers.«arxiv-2504.15126».symmEdist_strongProd_segmentDigraph_counterexample`,
  `Papers.«arxiv-2504.15126».symmEdist_strongPow_two_segmentDigraph_counterexample`
- `Papers.«arxiv-2504.15126».mem_digraphConstraintIndepComplex_strongPow_iff`,
  `Papers.«arxiv-2504.15126».mem_digraphConstraintIndepComplex_strongPow_of_isSymmetric`,
  `Papers.«arxiv-2504.15126».mem_graphConstraintIndepComplex_strongPow_iff`,
  `Papers.«arxiv-2504.15126».cyclicDigraph_three_strongPow_two_indep_counterexample`,
  `Papers.«arxiv-2504.15126».segmentDigraph_strongPow_two_indep_counterexample`
- `Papers.«arxiv-2504.15126».DigraphMorphism.strongProd`,
  `Papers.«arxiv-2504.15126».DigraphMorphism.strongPow`,
  `Papers.«arxiv-2504.15126».GraphMorphism.strongProd`,
  `Papers.«arxiv-2504.15126».GraphMorphism.strongPow`,
  `Papers.«arxiv-2504.15126».cyclicDigraphThreeToTop`,
  `Papers.«arxiv-2504.15126».cyclicDigraphThreeToTop_strongPow_not_immersion`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`, Section 5.1):
  - `\label{le-apr-12-1}`, `\label{le-8.a1}`: underlying-graph inclusions for strong products and
    strong powers, symmetric equality, and strict-inclusion witnesses.
  - `\label{le-25-apr-le08a}`, `\label{co-25-apr-prod-5}`, `\label{pr-25-apr-ind-o1}`: directed,
    graph, and symmetric distances on strong products/powers and constraint independence complexes.
  - `\label{pr-25-apr-tot-geod-1}`, `\label{co-25-apr-tot-geod-2}`: product and power closure of
    geodesic immersions and embeddings.
-/

public section

namespace Papers.arxiv_2504_15126

open Function
open scoped SimpleGraph

/-! ### Strong Products, Underlying Graphs, and Metric Formulas (Section 5.1) -/

section StrongProductsAndMetrics
variable {V W V₁ V₂ V₁' V₂' V' : Type*}

private lemma min_iSup_fin {p : ℕ} (f : Fin p → ℕ∞) (c : ℕ∞) :
    min (⨆ i : Fin p, f i) c = ⨆ i : Fin p, min (f i) c := by
  rcases p with _ | p
  · simp
  · refine le_antisymm ?_ (iSup_le fun i ↦ le_min ((min_le_left _ _).trans (le_iSup f i))
      (min_le_right _ _))
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (p + 1))) f
      Finset.univ_nonempty
    have hsup : (⨆ i : Fin (p + 1), f i) = f i₀ :=
      le_antisymm (iSup_le fun i ↦ hi₀ i (Finset.mem_univ i)) (le_iSup f i₀)
    rw [hsup]
    exact le_iSup (fun i : Fin (p + 1) ↦ min (f i) c) i₀

private lemma iSup_fin_eq_sup' {p : ℕ} (hp : 1 ≤ p) (f : Fin p → ℕ∞) :
    (⨆ i : Fin p, f i) = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ f :=
  le_antisymm (iSup_le fun i ↦ Finset.le_sup' f (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_iSup f i)

/-- On any symmetric digraph `D`, `symmEdist D` agrees with the extended distance on the inclusive
underlying simple graph `D.toSimpleGraphInclusive`. -/
theorem symmEdist_eq_edist_toSimpleGraphInclusive_of_isSymmetric {D : Digraph V}
    (hD : D.IsSymmetric) (u v : V) :
    symmEdist D u v = D.toSimpleGraphInclusive.edist u v := by
  refine le_antisymm ?_ (edist_toSimpleGraphInclusive_le_symmEdist D u v)
  rw [symmEdist_eq_edist_of_isSymmetric hD, SimpleGraph.edist]
  refine le_iInf fun w ↦ ?_
  induction w with
  | nil => simp
  | @cons x y z hadj _ ih =>
    have hxy : D.Adj x y := hadj.2.elim id (fun h ↦ hD h)
    exact (D.edist_triangle x y z).trans
      (by simpa [Nat.cast_add, add_comm] using add_le_add (Digraph.edist_le_of_adj hxy) ih)

/-! #### Lemma 5.1 and Corollary 5.2 -/

/-- Lemma 5.1 (`\label{le-apr-12-1}`): the inclusive underlying graph of a binary strong product of
digraphs is a spanning subgraph of the binary strong product of the underlying graphs. -/
theorem toSimpleGraphInclusive_strongProd_le (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.strongProd D₂).toSimpleGraphInclusive ≤
      D₁.toSimpleGraphInclusive ⊠ D₂.toSimpleGraphInclusive :=
  Digraph.toSimpleGraphInclusive_strongProd_le D₁ D₂

/-- Corollary 5.2 (`\label{le-8.a1}`): the inclusive underlying graph of a `p`-fold strong power of
a digraph is a spanning subgraph of the `p`-fold strong power of its underlying graph. -/
theorem toSimpleGraphInclusive_strongPow_le (D : Digraph V) (p : ℕ) :
    (D.strongPow p).toSimpleGraphInclusive ≤ D.toSimpleGraphInclusive.strongPow p :=
  Digraph.toSimpleGraphInclusive_strongPow_le D p

/-- Equality in Lemma 5.1 when both factor digraphs are symmetric. -/
theorem toSimpleGraphInclusive_strongProd_of_isSymmetric {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) :
    (D₁.strongProd D₂).toSimpleGraphInclusive =
      D₁.toSimpleGraphInclusive ⊠ D₂.toSimpleGraphInclusive :=
  h₁.toSimpleGraphInclusive_strongProd h₂

/-- Equality in Corollary 5.2 when the digraph `D` is symmetric. -/
theorem toSimpleGraphInclusive_strongPow_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric)
    (p : ℕ) :
    (D.strongPow p).toSimpleGraphInclusive = D.toSimpleGraphInclusive.strongPow p :=
  hD.toSimpleGraphInclusive_strongPow p

/-- At `p = 1`, taking the inclusive underlying simple graph commutes unconditionally with
`strongPow 1`. -/
theorem toSimpleGraphInclusive_strongPow_one (D : Digraph V) :
    (D.strongPow 1).toSimpleGraphInclusive = D.toSimpleGraphInclusive.strongPow 1 := by
  refine le_antisymm (Digraph.toSimpleGraphInclusive_strongPow_le D 1) fun f g ⟨hne, hcoord⟩ ↦ ?_
  have hne0 : f 0 ≠ g 0 := fun h0 ↦ hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
  rcases (hcoord 0).resolve_left hne0 with ⟨_, hfg | hgf⟩
  · exact ⟨hne, .inl ⟨hne, fun i ↦ by rw [Fin.eq_zero i]; exact .inr hfg⟩⟩
  · exact ⟨hne, .inr ⟨hne.symm, fun i ↦ by rw [Fin.eq_zero i]; exact .inr hgf⟩⟩

/-- Strict-inclusion witness for Lemma 5.1 on `segmentDigraph`: the underlying graph of
`segmentDigraph.strongProd segmentDigraph` is strictly smaller than the strong square of
`segmentDigraph.toSimpleGraphInclusive`. -/
theorem toSimpleGraphInclusive_strongProd_segmentDigraph_lt :
    (segmentDigraph.strongProd segmentDigraph).toSimpleGraphInclusive <
      segmentDigraph.toSimpleGraphInclusive ⊠ segmentDigraph.toSimpleGraphInclusive := by
  have h := Digraph.fin_two_toSimpleGraphInclusive_strongProd_lt_and_edist
  simpa [segmentDigraph_def] using h.1

/-- Strict-inclusion witness for Corollary 5.2 on `segmentDigraph` at `p = 2`: `(0, 1)` and
`(1, 0)` are adjacent in `segmentDigraph.toSimpleGraphInclusive.strongPow 2` but not in
`(segmentDigraph.strongPow 2).toSimpleGraphInclusive`. -/
theorem toSimpleGraphInclusive_strongPow_two_segmentDigraph_lt :
    (segmentDigraph.strongPow 2).toSimpleGraphInclusive <
      segmentDigraph.toSimpleGraphInclusive.strongPow 2 := by
  refine lt_of_le_of_ne (toSimpleGraphInclusive_strongPow_le segmentDigraph 2) fun heq ↦ ?_
  have hne : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := fun h ↦ by
    have h0 := congrFun h 0; exact absurd h0 (by decide)
  have hadj : (segmentDigraph.toSimpleGraphInclusive.strongPow 2).Adj ![0, 1] ![1, 0] := by
    refine ⟨hne, fun i ↦ ?_⟩
    fin_cases i <;> simp [toSimpleGraphInclusive_segmentDigraph]
  rw [← heq] at hadj
  rcases hadj.2 with ⟨_, h01⟩ | ⟨_, h10⟩
  · have h1 := h01 1; simp [segmentDigraph_adj] at h1
  · have h0 := h10 0; simp [segmentDigraph_adj] at h0

/-! #### Lemma 5.3 and Corollary 5.4 -/

/-- Lemma 5.3(1) (`\label{le-25-apr-le08a}`) for directed distance:
`(D₁.strongProd D₂).edist p q = max (D₁.edist p.1 q.1) (D₂.edist p.2 q.2)`. -/
theorem edist_digraphStrongProd (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    (D₁.strongProd D₂).edist p q = max (D₁.edist p.1 q.1) (D₂.edist p.2 q.2) :=
  Digraph.edist_strongProd D₁ D₂ p q

/-- Corollary 5.4(1) (`\label{co-25-apr-prod-5}`) for directed distance:
`(D.strongPow p).edist f g = ⨆ i : Fin p, D.edist (f i) (g i)`. -/
theorem edist_digraphStrongPow (D : Digraph V) (p : ℕ) (f g : Fin p → V) :
    (D.strongPow p).edist f g = ⨆ i : Fin p, D.edist (f i) (g i) :=
  Digraph.edist_strongPow D p f g

/-- Lemma 5.3(2) (`\label{le-25-apr-le08a}`):
`(G₁ ⊠ G₂).edist p q = max (G₁.edist p.1 q.1) (G₂.edist p.2 q.2)`. -/
theorem edist_graphStrongProd (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (p q : V × W) :
    (G₁ ⊠ G₂).edist p q = max (G₁.edist p.1 q.1) (G₂.edist p.2 q.2) := by
  have htoDig : (G₁ ⊠ G₂).toDigraph = G₁.toDigraph.strongProd G₂.toDigraph := by
    ext a b
    simp only [SimpleGraph.toDigraph_adj, SimpleGraph.strongProd_adj, Digraph.strongProd_adj]
  rw [← edist_toDigraph (G₁ ⊠ G₂), htoDig, Digraph.edist_strongProd, edist_toDigraph,
    edist_toDigraph]

/-- Corollary 5.4(2) (`\label{co-25-apr-prod-5}`):
`(G.strongPow p).edist f g = ⨆ i : Fin p, G.edist (f i) (g i)`. -/
@[simp] theorem edist_graphStrongPow (G : SimpleGraph V) (p : ℕ) (f g : Fin p → V) :
    (G.strongPow p).edist f g = ⨆ i : Fin p, G.edist (f i) (g i) := by
  rw [← edist_toDigraph (G.strongPow p), ← Digraph.toDigraph_strongPow, Digraph.edist_strongPow]
  simp only [edist_toDigraph]

/-- Exact symmetric digraph distance formula on a binary strong product `D₁.strongProd D₂`. -/
theorem symmEdist_strongProd (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    symmEdist (D₁.strongProd D₂) p q =
      min (max (D₁.edist p.1 q.1) (D₂.edist p.2 q.2))
        (max (D₁.edist q.1 p.1) (D₂.edist q.2 p.2)) := by
  rw [symmEdist_def, Digraph.edist_strongProd, Digraph.edist_strongProd]

/-- Exact symmetric digraph distance formula on a `p`-fold strong power `D.strongPow p`. -/
theorem symmEdist_strongPow (D : Digraph V) (p : ℕ) (f g : Fin p → V) :
    symmEdist (D.strongPow p) f g =
      min (⨆ i : Fin p, D.edist (f i) (g i)) (⨆ i : Fin p, D.edist (g i) (f i)) := by
  rw [symmEdist_def, Digraph.edist_strongPow, Digraph.edist_strongPow]

/-- Unconditional lower bound on symmetric distance in a binary strong product of digraphs. -/
theorem max_symmEdist_le_symmEdist_strongProd (D₁ : Digraph V) (D₂ : Digraph W) (p q : V × W) :
    max (symmEdist D₁ p.1 q.1) (symmEdist D₂ p.2 q.2) ≤ symmEdist (D₁.strongProd D₂) p q := by
  rw [symmEdist_strongProd]
  exact max_le
    (le_min ((symmEdist_le_edist_left D₁ p.1 q.1).trans (le_max_left _ _))
      ((symmEdist_le_edist_right D₁ p.1 q.1).trans (le_max_left _ _)))
    (le_min ((symmEdist_le_edist_left D₂ p.2 q.2).trans (le_max_right _ _))
      ((symmEdist_le_edist_right D₂ p.2 q.2).trans (le_max_right _ _)))

/-- Unconditional lower bound on symmetric distance in a `p`-fold strong power of a digraph. -/
theorem iSup_symmEdist_le_symmEdist_strongPow (D : Digraph V) (p : ℕ) (f g : Fin p → V) :
    (⨆ i : Fin p, symmEdist D (f i) (g i)) ≤ symmEdist (D.strongPow p) f g := by
  rw [symmEdist_strongPow]
  exact iSup_le fun i ↦
    le_min ((symmEdist_le_edist_left D (f i) (g i)).trans (le_iSup (fun j ↦ D.edist (f j) (g j)) i))
      ((symmEdist_le_edist_right D (f i) (g i)).trans (le_iSup (fun j ↦ D.edist (g j) (f j)) i))

/-- For symmetric digraphs `D₁` and `D₂`, `symmEdist` satisfies the `max` product formula. -/
theorem symmEdist_strongProd_of_isSymmetric {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) (p q : V × W) :
    symmEdist (D₁.strongProd D₂) p q = max (symmEdist D₁ p.1 q.1) (symmEdist D₂ p.2 q.2) := by
  rw [symmEdist_eq_edist_of_isSymmetric (h₁.strongProd h₂), Digraph.edist_strongProd,
    symmEdist_eq_edist_of_isSymmetric h₁, symmEdist_eq_edist_of_isSymmetric h₂]

/-- For a symmetric digraph `D`, `symmEdist` on `D.strongPow p` equals the coordinatewise
supremum of `symmEdist D`. -/
theorem symmEdist_strongPow_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) (p : ℕ)
    (f g : Fin p → V) :
    symmEdist (D.strongPow p) f g = ⨆ i : Fin p, symmEdist D (f i) (g i) := by
  rw [symmEdist_eq_edist_of_isSymmetric (hD.strongPow p), Digraph.edist_strongPow]
  exact iSup_congr fun i ↦ (symmEdist_eq_edist_of_isSymmetric hD _ _).symm

/-- Erratum counterexample for Lemma 5.3(1) on symmetric distance: on
`segmentDigraph.strongProd segmentDigraph`, `symmEdist (0, 1) (1, 0) = ⊤` whereas
`max (symmEdist 0 1) (symmEdist 1 0) = 1`. -/
theorem symmEdist_strongProd_segmentDigraph_counterexample :
    symmEdist (segmentDigraph.strongProd segmentDigraph) (0, 1) (1, 0) = ⊤ ∧
      max (symmEdist segmentDigraph 0 1) (symmEdist segmentDigraph 1 0) = 1 ∧
      symmEdist (segmentDigraph.strongProd segmentDigraph) (0, 1) (1, 0) ≠
        max (symmEdist segmentDigraph 0 1) (symmEdist segmentDigraph 1 0) := by
  have h := Digraph.fin_two_toSimpleGraphInclusive_strongProd_lt_and_edist
  have h1 : (segmentDigraph.strongProd segmentDigraph).edist (0, 1) (1, 0) = ⊤ := by
    simpa [segmentDigraph_def] using h.2.2.1
  have h2 : (segmentDigraph.strongProd segmentDigraph).edist (1, 0) (0, 1) = ⊤ := by
    simpa [segmentDigraph_def] using h.2.2.2
  have hsymm : symmEdist (segmentDigraph.strongProd segmentDigraph) (0, 1) (1, 0) = ⊤ := by
    rw [symmEdist_def, h1, h2, min_self]
  have hmax : max (symmEdist segmentDigraph 0 1) (symmEdist segmentDigraph 1 0) = 1 := by
    rw [symmEdist_comm segmentDigraph 1 0, symmEdist_segmentDigraph_zero_one, max_self]
  exact ⟨hsymm, hmax, by rw [hsymm, hmax]; exact ENat.top_ne_natCast 1⟩

/-- Erratum counterexample for Corollary 5.4(1) on symmetric distance: on `segmentDigraph.strongPow
2`, `symmEdist ![0, 1] ![1, 0] = ⊤` whereas `⨆ i : Fin 2, symmEdist (![0, 1] i) (![1, 0] i) = 1`. -/
theorem symmEdist_strongPow_two_segmentDigraph_counterexample :
    symmEdist (segmentDigraph.strongPow 2) ![0, 1] ![1, 0] = ⊤ ∧
      (⨆ i : Fin 2, symmEdist segmentDigraph (![0, 1] i) (![1, 0] i)) = 1 ∧
      symmEdist (segmentDigraph.strongPow 2) ![0, 1] ![1, 0] ≠
        ⨆ i : Fin 2, symmEdist segmentDigraph (![0, 1] i) (![1, 0] i) := by
  have h10 : segmentDigraph.edist 1 0 = ⊤ := by
    have h := Digraph.fin_two_toSimpleGraphInclusive_strongProd_lt_and_edist.2.2.1
    have hsp : (segmentDigraph.strongProd segmentDigraph).edist (0, 1) (1, 0) = ⊤ := by
      simpa [segmentDigraph_def] using h
    rw [Digraph.edist_strongProd] at hsp
    have h01 : segmentDigraph.edist 0 1 = 1 :=
      Digraph.edist_eq_one_of_adj_of_ne ⟨rfl, rfl⟩ (by decide)
    rw [h01] at hsp
    by_contra hne
    exact absurd hsp (ne_of_lt (max_lt (ENat.natCast_lt_top 1) (lt_top_iff_ne_top.mpr hne)))
  have htop_fwd : (⨆ i : Fin 2, segmentDigraph.edist (![0, 1] i) (![1, 0] i)) = ⊤ :=
    eq_top_iff.mpr <| h10.symm.trans_le
      (le_iSup (fun i : Fin 2 ↦ segmentDigraph.edist (![0, 1] i) (![1, 0] i)) 1)
  have htop_bwd : (⨆ i : Fin 2, segmentDigraph.edist (![1, 0] i) (![0, 1] i)) = ⊤ :=
    eq_top_iff.mpr <| h10.symm.trans_le
      (le_iSup (fun i : Fin 2 ↦ segmentDigraph.edist (![1, 0] i) (![0, 1] i)) 0)
  have hsymm : symmEdist (segmentDigraph.strongPow 2) ![0, 1] ![1, 0] = ⊤ := by
    rw [symmEdist_strongPow, htop_fwd, htop_bwd, min_self]
  have hsup : (⨆ i : Fin 2, symmEdist segmentDigraph (![0, 1] i) (![1, 0] i)) = 1 := by
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · simp
      · simp [symmEdist_comm]
    · exact symmEdist_segmentDigraph_zero_one.symm.trans_le
        (le_iSup (fun i : Fin 2 ↦ symmEdist segmentDigraph (![0, 1] i) (![1, 0] i)) 0)
  exact ⟨hsymm, hsup, by rw [hsymm, hsup]; exact ENat.top_ne_natCast 1⟩

/-! #### Corollary 5.5 -/

/-- Exact characterization of faces of `digraphConstraintIndepComplex (D.strongPow p) n m`
(repairing Corollary 5.5(1), `\label{pr-25-apr-ind-o1}`). -/
theorem mem_digraphConstraintIndepComplex_strongPow_iff (D : Digraph V) (p n : ℕ) (m : ℕ∞)
    {σ : Finset (Fin p → V)} :
    σ ∈ digraphConstraintIndepComplex (D.strongPow p) n m ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < min (⨆ i : Fin p, D.edist (u i) (v i)) (⨆ i : Fin p, D.edist (v i) (u i)) ∧
          min (⨆ i : Fin p, D.edist (u i) (v i)) (⨆ i : Fin p, D.edist (v i) (u i)) ≤ m := by
  simp only [mem_digraphConstraintIndepComplex_iff, symmEdist_strongPow]

/-- Corollary 5.5(1) (`\label{pr-25-apr-ind-o1}`) for symmetric digraphs `D`. -/
theorem mem_digraphConstraintIndepComplex_strongPow_of_isSymmetric {D : Digraph V}
    (hD : D.IsSymmetric) (p n : ℕ) (m : ℕ∞) {σ : Finset (Fin p → V)} :
    σ ∈ digraphConstraintIndepComplex (D.strongPow p) n m ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < (⨆ i : Fin p, symmEdist D (u i) (v i)) ∧
          (⨆ i : Fin p, symmEdist D (u i) (v i)) ≤ m := by
  simp only [mem_digraphConstraintIndepComplex_iff, symmEdist_strongPow_of_isSymmetric hD]

/-- `Finset.univ.sup'` form of Corollary 5.5(1) for symmetric digraphs `D` and `1 ≤ p`. -/
theorem mem_digraphConstraintIndepComplex_strongPow_sup'_of_isSymmetric {D : Digraph V}
    (hD : D.IsSymmetric) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (m : ℕ∞) {σ : Finset (Fin p → V)} :
    σ ∈ digraphConstraintIndepComplex (D.strongPow p) n m ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
            (fun i : Fin p ↦ symmEdist D (u i) (v i)) ∧
          Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
            (fun i : Fin p ↦ symmEdist D (u i) (v i)) ≤ m := by
  simp only [mem_digraphConstraintIndepComplex_strongPow_of_isSymmetric hD, iSup_fin_eq_sup' hp]

/-- Corollary 5.5(2) (`\label{pr-25-apr-ind-o1}`): unconditional characterization of
`graphConstraintIndepComplex (G.strongPow p) n m`. -/
theorem mem_graphConstraintIndepComplex_strongPow_iff (G : SimpleGraph V) (p n : ℕ) (m : ℕ∞)
    {σ : Finset (Fin p → V)} :
    σ ∈ graphConstraintIndepComplex (G.strongPow p) n m ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < (⨆ i : Fin p, G.edist (u i) (v i)) ∧
          (⨆ i : Fin p, G.edist (u i) (v i)) ≤ m := by
  simp only [mem_graphConstraintIndepComplex_iff, edist_graphStrongPow]

/-- `Finset.univ.sup'` form of Corollary 5.5(2) for `1 ≤ p`. -/
theorem mem_graphConstraintIndepComplex_strongPow_sup'_iff (G : SimpleGraph V) {p : ℕ}
    (hp : 1 ≤ p) (n : ℕ) (m : ℕ∞) {σ : Finset (Fin p → V)} :
    σ ∈ graphConstraintIndepComplex (G.strongPow p) n m ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
            (fun i : Fin p ↦ G.edist (u i) (v i)) ∧
          Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
            (fun i : Fin p ↦ G.edist (u i) (v i)) ≤ m := by
  simp only [mem_graphConstraintIndepComplex_strongPow_iff, iSup_fin_eq_sup' hp]

/-- The 3-cycle simple graph `cyclicGraph 3` is the complete graph on `ZMod 3`. -/
theorem cyclicGraph_three_eq_top : cyclicGraph 3 = (⊤ : SimpleGraph (ZMod 3)) := by
  ext u v
  simp only [cyclicGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    cyclicDigraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  have hval : (v - u).val = 1 ∨ (v - u).val = 2 := by
    have hlt : (v - u).val < 3 := ZMod.val_lt _
    have h0 : (v - u).val ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm
    omega
  rcases hval with h1 | h2
  · left
    refine ⟨hne, ?_⟩
    have hvu : v - u = 1 := by
      rw [← ZMod.natCast_zmod_val (v - u), h1]
      rfl
    exact eq_add_of_sub_eq' hvu
  · right
    refine ⟨hne.symm, ?_⟩
    have hvu : v - u = 2 := by
      rw [← ZMod.natCast_zmod_val (v - u), h2]
      rfl
    have huv : u - v = 1 := by
      have hneg : -(v - u) = -(2 : ZMod 3) := congrArg Neg.neg hvu
      simpa using hneg.trans (by decide : -(2 : ZMod 3) = 1)
    exact eq_add_of_sub_eq' huv

private lemma antidiag3_symmEdist {u v : Fin 2 → ZMod 3}
    (hu : u = ![0, 0] ∨ u = ![1, 2] ∨ u = ![2, 1])
    (hv : v = ![0, 0] ∨ v = ![1, 2] ∨ v = ![2, 1]) (huv : u ≠ v) :
    symmEdist ((cyclicDigraph 3).strongPow 2) u v = 2 := by
  have hpair : ∀ a b : Fin 2 → ZMod 3,
      ((a = ![0, 0] ∧ b = ![1, 2]) ∨ (a = ![0, 0] ∧ b = ![2, 1]) ∨ (a = ![1, 2] ∧ b = ![2, 1])) →
        symmEdist ((cyclicDigraph 3).strongPow 2) a b = 2 := by
    intro a b hab
    have hed : ∀ x y : ZMod 3, (cyclicDigraph 3).edist x y = ((y - x).val : ℕ∞) :=
      edist_cyclicDigraph (by decide)
    have hev : ∀ x y : Fin 2 → ZMod 3,
        (⨆ i : Fin 2, (cyclicDigraph 3).edist (x i) (y i)) =
          max ((cyclicDigraph 3).edist (x 0) (y 0)) ((cyclicDigraph 3).edist (x 1) (y 1)) := by
      intro x y
      refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp) (max_le ?_ ?_)
      · exact le_iSup (fun i : Fin 2 ↦ (cyclicDigraph 3).edist (x i) (y i)) 0
      · exact le_iSup (fun i : Fin 2 ↦ (cyclicDigraph 3).edist (x i) (y i)) 1
    rw [symmEdist_strongPow, hev, hev]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hed, Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact hpair _ _ (.inl ⟨rfl, rfl⟩)
  · exact hpair _ _ (.inr (.inl ⟨rfl, rfl⟩))
  · rw [symmEdist_comm]; exact hpair _ _ (.inl ⟨rfl, rfl⟩)
  · exact absurd rfl huv
  · exact hpair _ _ (.inr (.inr ⟨rfl, rfl⟩))
  · rw [symmEdist_comm]; exact hpair _ _ (.inr (.inl ⟨rfl, rfl⟩))
  · rw [symmEdist_comm]; exact hpair _ _ (.inr (.inr ⟨rfl, rfl⟩))
  · exact absurd rfl huv

/-- Erratum counterexample for Corollary 5.5(1) on `cyclicDigraph 3`: for every `2 ≤ m ≤ ⊤`, the
anti-diagonal triple `{![0, 0], ![1, 2], ![2, 1]}` belongs to
`digraphConstraintIndepComplex ((cyclicDigraph 3).strongPow 2) 1 m`, yet the coordinatewise
supremum of `symmEdist (cyclicDigraph 3)` between `![0, 0]` and `![1, 2]` equals `1`. -/
theorem cyclicDigraph_three_strongPow_two_indep_counterexample {m : ℕ∞} (hm : 2 ≤ m) :
    ({![0, 0], ![1, 2], ![2, 1]} : Finset (Fin 2 → ZMod 3)) ∈
        digraphConstraintIndepComplex ((cyclicDigraph 3).strongPow 2) 1 m ∧
      (⨆ i : Fin 2, symmEdist (cyclicDigraph 3) (![0, 0] i) (![1, 2] i)) = 1 := by
  refine ⟨mem_digraphConstraintIndepComplex_iff.mpr ⟨⟨![0, 0], by simp⟩, fun u hu v hv huv ↦ ?_⟩,
    ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rw [antidiag3_symmEdist hu hv huv]
    exact ⟨by decide, hm⟩
  · have hed : ∀ x y : ZMod 3, (cyclicDigraph 3).edist x y = ((y - x).val : ℕ∞) :=
      edist_cyclicDigraph (by decide)
    have h0 : symmEdist (cyclicDigraph 3) (![0, 0] 0) (![1, 2] 0) = 1 := by
      rw [symmEdist_def, hed, hed]; decide
    have h1 : symmEdist (cyclicDigraph 3) (![0, 0] 1) (![1, 2] 1) = 1 := by
      rw [symmEdist_def, hed, hed]; decide
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · exact h0.le
      · exact h1.le
    · exact h0.symm.trans_le
        (le_iSup (fun i : Fin 2 ↦ symmEdist (cyclicDigraph 3) (![0, 0] i) (![1, 2] i)) 0)

/-- Erratum counterexample for Corollary 5.5(1) on `segmentDigraph` at `(n, m) = (1, ⊤)`:
`{![0, 1], ![1, 0]} ∈ digraphConstraintIndepComplex (segmentDigraph.strongPow 2) 1 ⊤`, yet
`⨆ i : Fin 2, symmEdist segmentDigraph (![0, 1] i) (![1, 0] i) = 1`. -/
theorem segmentDigraph_strongPow_two_indep_counterexample :
    ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ∈
        digraphConstraintIndepComplex (segmentDigraph.strongPow 2) 1 ⊤ ∧
      (⨆ i : Fin 2, symmEdist segmentDigraph (![0, 1] i) (![1, 0] i)) = 1 := by
  obtain ⟨hsymm, hsup, _⟩ := symmEdist_strongPow_two_segmentDigraph_counterexample
  refine ⟨mem_digraphConstraintIndepComplex_iff.mpr ⟨⟨![0, 1], by simp⟩, fun u hu v hv huv ↦ ?_⟩,
    hsup⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · rw [hsymm]; exact ⟨ENat.natCast_lt_top 1, le_top⟩
  · rw [symmEdist_comm, hsymm]; exact ⟨ENat.natCast_lt_top 1, le_top⟩
  · exact absurd rfl huv

/-! #### Lemma 5.6 and Corollary 5.7 -/

namespace DigraphMorphism

/-- Binary strong product `φ₁ ⊠ φ₂` of reflexive digraph morphisms. -/
def strongProd {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂} {D₂' : Digraph V₂'}
    (φ₁ : DigraphMorphism D₁ D₁') (φ₂ : DigraphMorphism D₂ D₂') :
    DigraphMorphism (D₁.strongProd D₂) (D₁'.strongProd D₂') where
  toFun p := (φ₁ p.1, φ₂ p.2)
  map_adj' p q h := by
    by_cases heq : (φ₁ p.1, φ₂ p.2) = (φ₁ q.1, φ₂ q.2)
    · exact .inr heq
    · rw [Digraph.strongProd_adj] at h
      refine .inl (Digraph.strongProd_adj.mpr ⟨heq, ?_, ?_⟩)
      · rcases h.2.1 with h1 | h1
        · exact .inl (congrArg φ₁ h1)
        · exact (φ₁.map_adj h1).symm
      · rcases h.2.2 with h2 | h2
        · exact .inl (congrArg φ₂ h2)
        · exact (φ₂.map_adj h2).symm

theorem strongProd_def {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂} {D₂' : Digraph V₂'}
    (φ₁ : DigraphMorphism D₁ D₁') (φ₂ : DigraphMorphism D₂ D₂') :
    ⇑(φ₁.strongProd φ₂) = fun p ↦ (φ₁ p.1, φ₂ p.2) := by rfl

@[simp] theorem strongProd_apply {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂}
    {D₂' : Digraph V₂'} (φ₁ : DigraphMorphism D₁ D₁') (φ₂ : DigraphMorphism D₂ D₂')
    (p : V₁ × V₂) : φ₁.strongProd φ₂ p = (φ₁ p.1, φ₂ p.2) := by rfl

/-- `p`-fold strong power `φ^{⊠p}` of a reflexive digraph morphism. -/
def strongPow {D : Digraph V} {D' : Digraph V'} (φ : DigraphMorphism D D') (p : ℕ) :
    DigraphMorphism (D.strongPow p) (D'.strongPow p) where
  toFun f i := φ (f i)
  map_adj' f g h := by
    by_cases heq : (fun i ↦ φ (f i)) = (fun i ↦ φ (g i))
    · exact .inr heq
    · rw [Digraph.strongPow_adj] at h
      refine .inl (Digraph.strongPow_adj.mpr ⟨heq, fun i ↦ ?_⟩)
      rcases h.2 i with hi | hi
      · exact .inl (congrArg φ hi)
      · exact (φ.map_adj hi).symm

theorem strongPow_def {D : Digraph V} {D' : Digraph V'} (φ : DigraphMorphism D D') (p : ℕ) :
    ⇑(φ.strongPow p) = fun f i ↦ φ (f i) := by rfl

@[simp] theorem strongPow_apply {D : Digraph V} {D' : Digraph V'} (φ : DigraphMorphism D D')
    (p : ℕ) (f : Fin p → V) (i : Fin p) : φ.strongPow p f i = φ (f i) := by rfl

/-- Sharp repair of Lemma 5.6(1) (`\label{pr-25-apr-tot-geod-1}`): directed geodesic immersions
of radius `m₀ / 2` close under binary strong products. -/
theorem IsDirectedGeodesicImmersion.strongProd {D₁ : Digraph V₁} {D₁' : Digraph V₁'}
    {D₂ : Digraph V₂} {D₂' : Digraph V₂'} {φ₁ : DigraphMorphism D₁ D₁'}
    {φ₂ : DigraphMorphism D₂ D₂'} {m₀ : ℕ}
    (h₁ : φ₁.IsDirectedGeodesicImmersion m₀) (h₂ : φ₂.IsDirectedGeodesicImmersion m₀) :
    (φ₁.strongProd φ₂).IsDirectedGeodesicImmersion m₀ := by
  intro p q hpq
  have hle := (max_symmEdist_le_symmEdist_strongProd D₁ D₂ p q).trans hpq
  have h1 := h₁ p.1 q.1 ((le_max_left _ _).trans hle)
  have h2 := h₂ p.2 q.2 ((le_max_right _ _).trans hle)
  rw [strongProd_apply, strongProd_apply, Digraph.edist_strongProd, Digraph.edist_strongProd]
  dsimp only
  rw [min_max_distrib_right, min_max_distrib_right, h1, h2]

/-- Induced strong totally geodesic immersion on `D₁.strongProd D₂` from directed geodesic
immersions on the factors. -/
theorem IsDirectedGeodesicImmersion.isStrongTotallyGeodesicImmersion_strongProd
    {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂} {D₂' : Digraph V₂'}
    {φ₁ : DigraphMorphism D₁ D₁'} {φ₂ : DigraphMorphism D₂ D₂'} {m₀ : ℕ}
    (h₁ : φ₁.IsDirectedGeodesicImmersion m₀) (h₂ : φ₂.IsDirectedGeodesicImmersion m₀) :
    (φ₁.strongProd φ₂).IsStrongTotallyGeodesicImmersion m₀ :=
  (h₁.strongProd h₂).isStrongTotallyGeodesicImmersion

/-- Sharp repair of Corollary 5.7(1) (`\label{co-25-apr-tot-geod-2}`): directed geodesic immersions
of radius `m₀ / 2` close under `p`-fold strong powers for every `p : ℕ`. -/
theorem IsDirectedGeodesicImmersion.strongPow {D : Digraph V} {D' : Digraph V'}
    {φ : DigraphMorphism D D'} {m₀ : ℕ} (hφ : φ.IsDirectedGeodesicImmersion m₀) (p : ℕ) :
    (φ.strongPow p).IsDirectedGeodesicImmersion m₀ := by
  intro f g hfg
  have hle := (iSup_symmEdist_le_symmEdist_strongPow D p f g).trans hfg
  rw [Digraph.edist_strongPow, Digraph.edist_strongPow, min_iSup_fin, min_iSup_fin]
  refine iSup_congr fun i ↦ ?_
  simpa only [strongPow_apply] using
    hφ (f i) (g i) ((le_iSup (fun j : Fin p ↦ symmEdist D (f j) (g j)) i).trans hle)

/-- Induced strong totally geodesic immersion on `D.strongPow p` from a directed geodesic immersion.
-/
theorem IsDirectedGeodesicImmersion.isStrongTotallyGeodesicImmersion_strongPow
    {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsDirectedGeodesicImmersion m₀) (p : ℕ) :
    (φ.strongPow p).IsStrongTotallyGeodesicImmersion m₀ :=
  (hφ.strongPow p).isStrongTotallyGeodesicImmersion

/-- Sharp repair of Lemma 5.6(1) for embeddings: directed totally geodesic embeddings close under
binary strong products. -/
theorem IsDirectedTotallyGeodesicEmbedding.strongProd {D₁ : Digraph V₁} {D₁' : Digraph V₁'}
    {D₂ : Digraph V₂} {D₂' : Digraph V₂'} {φ₁ : DigraphMorphism D₁ D₁'}
    {φ₂ : DigraphMorphism D₂ D₂'}
    (h₁ : φ₁.IsDirectedTotallyGeodesicEmbedding) (h₂ : φ₂.IsDirectedTotallyGeodesicEmbedding) :
    (φ₁.strongProd φ₂).IsDirectedTotallyGeodesicEmbedding := fun p q ↦ by
  rw [strongProd_apply, strongProd_apply, Digraph.edist_strongProd, Digraph.edist_strongProd]
  dsimp only
  rw [h₁ p.1 q.1, h₂ p.2 q.2]

/-- Induced strong totally geodesic embedding on `D₁.strongProd D₂` from directed totally geodesic
embeddings. -/
theorem IsDirectedTotallyGeodesicEmbedding.isStrongTotallyGeodesicEmbedding_strongProd
    {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂} {D₂' : Digraph V₂'}
    {φ₁ : DigraphMorphism D₁ D₁'} {φ₂ : DigraphMorphism D₂ D₂'}
    (h₁ : φ₁.IsDirectedTotallyGeodesicEmbedding) (h₂ : φ₂.IsDirectedTotallyGeodesicEmbedding) :
    (φ₁.strongProd φ₂).IsStrongTotallyGeodesicEmbedding :=
  (h₁.strongProd h₂).isStrongTotallyGeodesicEmbedding

/-- Sharp repair of Corollary 5.7(1) for embeddings: directed totally geodesic embeddings close
under `p`-fold strong powers. -/
theorem IsDirectedTotallyGeodesicEmbedding.strongPow {D : Digraph V} {D' : Digraph V'}
    {φ : DigraphMorphism D D'} (hφ : φ.IsDirectedTotallyGeodesicEmbedding) (p : ℕ) :
    (φ.strongPow p).IsDirectedTotallyGeodesicEmbedding := fun f g ↦ by
  rw [Digraph.edist_strongPow, Digraph.edist_strongPow]
  exact iSup_congr fun i ↦ by simpa only [strongPow_apply] using hφ (f i) (g i)

/-- Induced strong totally geodesic embedding on `D.strongPow p` from a directed totally geodesic
embedding. -/
theorem IsDirectedTotallyGeodesicEmbedding.isStrongTotallyGeodesicEmbedding_strongPow
    {D : Digraph V} {D' : Digraph V'} {φ : DigraphMorphism D D'}
    (hφ : φ.IsDirectedTotallyGeodesicEmbedding) (p : ℕ) :
    (φ.strongPow p).IsStrongTotallyGeodesicEmbedding :=
  (hφ.strongPow p).isStrongTotallyGeodesicEmbedding

/-- Lemma 5.6(1) for symmetric domain digraphs `D₁, D₂` (immersion form). -/
theorem IsStrongTotallyGeodesicImmersion.strongProd_of_isSymmetric
    {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂} {D₂' : Digraph V₂'}
    (hD₁ : D₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    {φ₁ : DigraphMorphism D₁ D₁'} {φ₂ : DigraphMorphism D₂ D₂'} {m₀ : ℕ}
    (h₁ : φ₁.IsStrongTotallyGeodesicImmersion m₀)
    (h₂ : φ₂.IsStrongTotallyGeodesicImmersion m₀) :
    (φ₁.strongProd φ₂).IsStrongTotallyGeodesicImmersion m₀ :=
  (((isDirectedGeodesicImmersion_iff_of_isSymmetric hD₁ φ₁ m₀).mpr h₁).strongProd
    ((isDirectedGeodesicImmersion_iff_of_isSymmetric hD₂ φ₂ m₀).mpr
      h₂)).isStrongTotallyGeodesicImmersion

/-- Corollary 5.7(1) for a symmetric domain digraph `D` (immersion form). -/
theorem IsStrongTotallyGeodesicImmersion.strongPow_of_isSymmetric
    {D : Digraph V} {D' : Digraph V'} (hD : D.IsSymmetric) {φ : DigraphMorphism D D'} {m₀ : ℕ}
    (hφ : φ.IsStrongTotallyGeodesicImmersion m₀) (p : ℕ) :
    (φ.strongPow p).IsStrongTotallyGeodesicImmersion m₀ :=
  (((isDirectedGeodesicImmersion_iff_of_isSymmetric hD φ m₀).mpr hφ).strongPow
    p).isStrongTotallyGeodesicImmersion

/-- Lemma 5.6(1) for symmetric domain digraphs `D₁, D₂` (embedding form). -/
theorem IsStrongTotallyGeodesicEmbedding.strongProd_of_isSymmetric
    {D₁ : Digraph V₁} {D₁' : Digraph V₁'} {D₂ : Digraph V₂} {D₂' : Digraph V₂'}
    (hD₁ : D₁.IsSymmetric) (hD₂ : D₂.IsSymmetric)
    {φ₁ : DigraphMorphism D₁ D₁'} {φ₂ : DigraphMorphism D₂ D₂'}
    (h₁ : φ₁.IsStrongTotallyGeodesicEmbedding) (h₂ : φ₂.IsStrongTotallyGeodesicEmbedding) :
    (φ₁.strongProd φ₂).IsStrongTotallyGeodesicEmbedding :=
  (((isDirectedTotallyGeodesicEmbedding_iff_of_isSymmetric hD₁ φ₁).mpr h₁).strongProd
    ((isDirectedTotallyGeodesicEmbedding_iff_of_isSymmetric hD₂ φ₂).mpr
      h₂)).isStrongTotallyGeodesicEmbedding

/-- Corollary 5.7(1) for a symmetric domain digraph `D` (embedding form). -/
theorem IsStrongTotallyGeodesicEmbedding.strongPow_of_isSymmetric
    {D : Digraph V} {D' : Digraph V'} (hD : D.IsSymmetric) {φ : DigraphMorphism D D'}
    (hφ : φ.IsStrongTotallyGeodesicEmbedding) (p : ℕ) :
    (φ.strongPow p).IsStrongTotallyGeodesicEmbedding :=
  (((isDirectedTotallyGeodesicEmbedding_iff_of_isSymmetric hD φ).mpr hφ).strongPow
    p).isStrongTotallyGeodesicEmbedding

end DigraphMorphism

namespace GraphMorphism

/-- Binary strong product `ψ₁ ⊠ ψ₂` of reflexive graph morphisms. -/
def strongProd {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} {G₂ : SimpleGraph V₂}
    {G₂' : SimpleGraph V₂'} (ψ₁ : GraphMorphism G₁ G₁') (ψ₂ : GraphMorphism G₂ G₂') :
    GraphMorphism (G₁ ⊠ G₂) (G₁' ⊠ G₂') where
  toFun p := (ψ₁ p.1, ψ₂ p.2)
  map_adj' p q h := by
    by_cases heq : (ψ₁ p.1, ψ₂ p.2) = (ψ₁ q.1, ψ₂ q.2)
    · exact .inr heq
    · rw [SimpleGraph.strongProd_adj] at h
      refine .inl (SimpleGraph.strongProd_adj.mpr ⟨heq, ?_, ?_⟩)
      · rcases h.2.1 with h1 | h1
        · exact .inl (congrArg ψ₁ h1)
        · exact (ψ₁.map_adj h1).symm
      · rcases h.2.2 with h2 | h2
        · exact .inl (congrArg ψ₂ h2)
        · exact (ψ₂.map_adj h2).symm

theorem strongProd_def {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'} {G₂ : SimpleGraph V₂}
    {G₂' : SimpleGraph V₂'} (ψ₁ : GraphMorphism G₁ G₁') (ψ₂ : GraphMorphism G₂ G₂') :
    ⇑(ψ₁.strongProd ψ₂) = fun p ↦ (ψ₁ p.1, ψ₂ p.2) := by rfl

@[simp] theorem strongProd_apply {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (ψ₁ : GraphMorphism G₁ G₁')
    (ψ₂ : GraphMorphism G₂ G₂') (p : V₁ × V₂) : ψ₁.strongProd ψ₂ p = (ψ₁ p.1, ψ₂ p.2) := by rfl

/-- `p`-fold strong power `ψ^{⊠p}` of a reflexive graph morphism. -/
def strongPow {G : SimpleGraph V} {G' : SimpleGraph V'} (ψ : GraphMorphism G G') (p : ℕ) :
    GraphMorphism (G.strongPow p) (G'.strongPow p) where
  toFun f i := ψ (f i)
  map_adj' f g h := by
    by_cases heq : (fun i ↦ ψ (f i)) = (fun i ↦ ψ (g i))
    · exact .inr heq
    · rw [SimpleGraph.strongPow_adj] at h
      refine .inl (SimpleGraph.strongPow_adj.mpr ⟨heq, fun i ↦ ?_⟩)
      rcases h.2 i with hi | hi
      · exact .inl (congrArg ψ hi)
      · exact (ψ.map_adj hi).symm

theorem strongPow_def {G : SimpleGraph V} {G' : SimpleGraph V'} (ψ : GraphMorphism G G') (p : ℕ) :
    ⇑(ψ.strongPow p) = fun f i ↦ ψ (f i) := by rfl

@[simp] theorem strongPow_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    (ψ : GraphMorphism G G') (p : ℕ) (f : Fin p → V) (i : Fin p) :
    ψ.strongPow p f i = ψ (f i) := by rfl

/-- Lemma 5.6(2) (`\label{pr-25-apr-tot-geod-1}`): strong totally geodesic graph immersions of
radius `m₀ / 2` close unconditionally under binary strong products. -/
theorem IsStrongTotallyGeodesicImmersion.strongProd {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} {ψ₁ : GraphMorphism G₁ G₁'}
    {ψ₂ : GraphMorphism G₂ G₂'} {m₀ : ℕ}
    (h₁ : ψ₁.IsStrongTotallyGeodesicImmersion m₀) (h₂ : ψ₂.IsStrongTotallyGeodesicImmersion m₀) :
    (ψ₁.strongProd ψ₂).IsStrongTotallyGeodesicImmersion m₀ := fun p q hpq ↦ by
  rw [edist_graphStrongProd] at hpq ⊢
  rw [strongProd_apply, strongProd_apply, edist_graphStrongProd]
  dsimp only
  rw [h₁ p.1 q.1 ((le_max_left _ _).trans hpq), h₂ p.2 q.2 ((le_max_right _ _).trans hpq)]

/-- Lemma 5.6(2) (`\label{pr-25-apr-tot-geod-1}`): strong totally geodesic graph embeddings close
unconditionally under binary strong products. -/
theorem IsStrongTotallyGeodesicEmbedding.strongProd {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} {ψ₁ : GraphMorphism G₁ G₁'}
    {ψ₂ : GraphMorphism G₂ G₂'}
    (h₁ : ψ₁.IsStrongTotallyGeodesicEmbedding) (h₂ : ψ₂.IsStrongTotallyGeodesicEmbedding) :
    (ψ₁.strongProd ψ₂).IsStrongTotallyGeodesicEmbedding := fun p q ↦ by
  rw [strongProd_apply, strongProd_apply, edist_graphStrongProd, edist_graphStrongProd]
  dsimp only
  rw [h₁ p.1 q.1, h₂ p.2 q.2]

/-- Corollary 5.7(2) (`\label{co-25-apr-tot-geod-2}`): strong totally geodesic graph immersions of
radius `m₀ / 2` close unconditionally under `p`-fold strong powers. -/
theorem IsStrongTotallyGeodesicImmersion.strongPow {G : SimpleGraph V} {G' : SimpleGraph V'}
    {ψ : GraphMorphism G G'} {m₀ : ℕ} (hψ : ψ.IsStrongTotallyGeodesicImmersion m₀) (p : ℕ) :
    (ψ.strongPow p).IsStrongTotallyGeodesicImmersion m₀ := fun f g hfg ↦ by
  rw [edist_graphStrongPow] at hfg ⊢
  rw [edist_graphStrongPow]
  exact iSup_congr fun i ↦ by
    simpa only [strongPow_apply] using
      hψ (f i) (g i) ((le_iSup (fun j : Fin p ↦ G.edist (f j) (g j)) i).trans hfg)

/-- Corollary 5.7(2) (`\label{co-25-apr-tot-geod-2}`): strong totally geodesic graph embeddings
close unconditionally under `p`-fold strong powers. -/
theorem IsStrongTotallyGeodesicEmbedding.strongPow {G : SimpleGraph V} {G' : SimpleGraph V'}
    {ψ : GraphMorphism G G'} (hψ : ψ.IsStrongTotallyGeodesicEmbedding) (p : ℕ) :
    (ψ.strongPow p).IsStrongTotallyGeodesicEmbedding := fun f g ↦ by
  rw [edist_graphStrongPow, edist_graphStrongPow]
  exact iSup_congr fun i ↦ by simpa only [strongPow_apply] using hψ (f i) (g i)

end GraphMorphism

/-- Arc inclusion morphism `cyclicDigraph 3 → (⊤ : SimpleGraph (ZMod 3)).toDigraph` acting as the
identity on vertices. -/
def cyclicDigraphThreeToTop :
    DigraphMorphism (cyclicDigraph 3) (⊤ : SimpleGraph (ZMod 3)).toDigraph where
  toFun := id
  map_adj' _ _ h := .inl h.1

theorem cyclicDigraphThreeToTop_def : ⇑cyclicDigraphThreeToTop = id := by rfl

@[simp] theorem cyclicDigraphThreeToTop_apply (u : ZMod 3) :
    cyclicDigraphThreeToTop u = u := by rfl

/-- `cyclicDigraphThreeToTop` is a strong totally geodesic embedding of digraphs. -/
theorem isStrongTotallyGeodesicEmbedding_cyclicDigraphThreeToTop :
    cyclicDigraphThreeToTop.IsStrongTotallyGeodesicEmbedding := fun u v ↦ by
  rw [cyclicDigraphThreeToTop_apply, cyclicDigraphThreeToTop_apply, symmEdist_toDigraph,
    ← edist_cyclicGraph_eq_symmEdist, cyclicGraph_three_eq_top]

/-- Erratum counterexample for Lemma 5.6(1) and Corollary 5.7(1) on asymmetric domains:
`cyclicDigraphThreeToTop` is a strong totally geodesic embedding, yet neither its binary strong
product nor its strong square is even a strong totally geodesic immersion of radius `2 / 2`. -/
theorem cyclicDigraphThreeToTop_strongPow_not_immersion :
    cyclicDigraphThreeToTop.IsStrongTotallyGeodesicEmbedding ∧
      ¬ (cyclicDigraphThreeToTop.strongPow 2).IsStrongTotallyGeodesicImmersion 2 ∧
      ¬ (cyclicDigraphThreeToTop.strongPow 2).IsStrongTotallyGeodesicEmbedding ∧
      ¬ (cyclicDigraphThreeToTop.strongProd
          cyclicDigraphThreeToTop).IsStrongTotallyGeodesicImmersion 2 := by
  have hdom : symmEdist ((cyclicDigraph 3).strongPow 2) ![0, 0] ![1, 2] = 2 :=
    antidiag3_symmEdist (.inl rfl) (.inr (.inl rfl)) fun h ↦ by
      have h0 := congrFun h 0; exact absurd h0 (by decide)
  have hmap : ∀ f : Fin 2 → ZMod 3, cyclicDigraphThreeToTop.strongPow 2 f = f :=
    fun f ↦ funext fun i ↦ by
      rw [DigraphMorphism.strongPow_apply, cyclicDigraphThreeToTop_apply]
  have hcod : symmEdist (((⊤ : SimpleGraph (ZMod 3)).toDigraph).strongPow 2)
      (cyclicDigraphThreeToTop.strongPow 2 ![0, 0])
      (cyclicDigraphThreeToTop.strongPow 2 ![1, 2]) = 1 := by
    rw [hmap, hmap, Digraph.toDigraph_strongPow, symmEdist_toDigraph,
      SimpleGraph.edist_eq_one_iff_adj]
    exact ⟨fun h ↦ absurd (congrFun h 0) (by decide), fun _ ↦ em _⟩
  have hnotPowImm : ¬ (cyclicDigraphThreeToTop.strongPow 2).IsStrongTotallyGeodesicImmersion 2 := by
    intro himm
    have heq := himm ![0, 0] ![1, 2] (by rw [hdom]; rfl)
    rw [hdom, hcod] at heq
    exact absurd heq (by decide)
  have hnotProdImm : ¬ (cyclicDigraphThreeToTop.strongProd
      cyclicDigraphThreeToTop).IsStrongTotallyGeodesicImmersion 2 := by
    intro himm
    have hed : ∀ x y : ZMod 3, (cyclicDigraph 3).edist x y = ((y - x).val : ℕ∞) :=
      edist_cyclicDigraph (by decide)
    have hd1 : ((cyclicDigraph 3).strongProd (cyclicDigraph 3)).edist (0, 0) (1, 2) = 2 := by
      rw [Digraph.edist_strongProd, hed, hed]; decide
    have hd2 : ((cyclicDigraph 3).strongProd (cyclicDigraph 3)).edist (1, 2) (0, 0) = 2 := by
      rw [Digraph.edist_strongProd, hed, hed]; decide
    have hdom' : symmEdist ((cyclicDigraph 3).strongProd (cyclicDigraph 3)) (0, 0) (1, 2) = 2 := by
      rw [symmEdist_def, hd1, hd2, min_self]
    have hcod' : symmEdist (((⊤ : SimpleGraph (ZMod 3)).toDigraph).strongProd
        (⊤ : SimpleGraph (ZMod 3)).toDigraph) (0, 0) (1, 2) = 1 := by
      rw [Digraph.toDigraph_strongProd, symmEdist_toDigraph, SimpleGraph.edist_eq_one_iff_adj]
      exact ⟨by decide, .inr (by decide), .inr (by decide)⟩
    have heq := himm (0, 0) (1, 2) (by rw [hdom']; rfl)
    simp only [DigraphMorphism.strongProd_apply, cyclicDigraphThreeToTop_apply, hdom',
      hcod'] at heq
    exact absurd heq (by decide)
  exact ⟨isStrongTotallyGeodesicEmbedding_cyclicDigraphThreeToTop, hnotPowImm,
    fun hemb ↦ hnotPowImm (hemb.isStrongTotallyGeodesicImmersion 2), hnotProdImm⟩

end StrongProductsAndMetrics

end Papers.arxiv_2504_15126
