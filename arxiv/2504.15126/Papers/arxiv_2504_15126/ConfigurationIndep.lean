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

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Papers.arxiv_2504_15126.ConfigurationSpaces
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# Constraint Independence Complexes, Automorphisms, and Concrete Examples for Digraphs

Formalization of the constraint independence complexes, automorphism group actions, and line,
zigzag, and cyclic digraph examples from Section 3.1 (`\label{ssa-3.1}`, Definitions 7–8,
Corollaries 3.4 and 3.7–3.8, Example 3.9 `\label{ex-0.8}`, and Example 3.10) of Shiquan Ren,
*Topological persistence of configuration spaces and independence complexes for digraphs*
(`arXiv:2504.15126`), under standard Lean axioms on canonical `Digraph`, `SimpleGraph`, and
`AbstractSimplicialComplex` carriers.

## Main declarations

- `Papers.«arxiv-2504.15126».digraphConstraintIndepComplex`,
  `Papers.«arxiv-2504.15126».graphConstraintIndepComplex`,
  `Papers.«arxiv-2504.15126».graphConstraintIndepComplex_one_top`
- `Papers.«arxiv-2504.15126».digraphUnorderedConfEquivSimplex`,
  `Papers.«arxiv-2504.15126».graphUnorderedConfEquivSimplex`
- `Papers.«arxiv-2504.15126».digraphIndepInclLeft`,
  `Papers.«arxiv-2504.15126».digraphIndepInclRight`,
  `Papers.«arxiv-2504.15126».graphIndepInclLeft`,
  `Papers.«arxiv-2504.15126».graphIndepInclRight`,
  `Papers.«arxiv-2504.15126».digraphAutToIndepAut`,
  `Papers.«arxiv-2504.15126».graphAutToIndepAut`
- `Papers.«arxiv-2504.15126».digraphConstraintIndepComplex_lineDigraph_top`,
  `Papers.«arxiv-2504.15126».digraphConstraintIndepComplex_zigzagDigraph_of_ne_top`,
  `Papers.«arxiv-2504.15126».digraphConstraintIndepComplex_zigzagDigraph_top`,
  `Papers.«arxiv-2504.15126».digraphConstraintIndepComplex_cyclicDigraph_eq_bot_of_lt`,
  `Papers.«arxiv-2504.15126».dimension_cyclicDigraph_succ_eq_one_of_eq`,
  `Papers.«arxiv-2504.15126».dimension_cyclicDigraph_succ_eq_two_iff`

## Source correspondence

- `independence_complex_for_digraphs_2025may.tex`
  (`arXiv:2504.15126`): Section 3.1 (`\label{def-5.a1}`, `\label{le-7.012m}`, `\label{def-5.b2}`,
  `\label{le-7.2b-12m}`, `\label{pr-05-05-22-1}`, `\label{ex-0.8}`, and Example 3.10).
-/

public section

namespace Papers.arxiv_2504_15126

open Function
open PreAbstractSimplicialComplex (SimplicialMap SimplicialAut SimplicialEquiv)

/-! ### 1. Constraint Independence Complexes, Automorphisms, and Concrete Examples -/

section ConstraintIndepComplexes
variable {V : Type*} {D : Digraph V} {G : SimpleGraph V} {k n n₁ n₂ : ℕ} {m m₁ m₂ : ℕ∞}

private def mkConstraintIndep (d : V → V → ℕ∞) (n : ℕ) (m : ℕ∞) :
    AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < d u v ∧ d u v ≤ m}
  isRelLowerSet_faces := fun {_} ⟨hσ, h⟩ ↦
    ⟨hσ, fun _ hτ ht ↦ ⟨ht, fun u hu v hv ↦ h u (hτ hu) v (hτ hv)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun u hu w hw hne ↦ by
    rw [Finset.mem_singleton] at hu hw; exact absurd (hu.trans hw.symm) hne⟩
private lemma mem_mkConstraintIndep_iff {d : V → V → ℕ∞} {σ : Finset V} :
    σ ∈ mkConstraintIndep d n m ↔ σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < d u v ∧ d u v ≤ m := Iff.rfl

/-- Constraint independence complex `\mathrm{Ind}(\vec G, n/2, m/2)` (`\label{def-5.a1}`). -/
noncomputable def digraphConstraintIndepComplex (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    AbstractSimplicialComplex V := mkConstraintIndep (symmEdist D) n m
lemma digraphConstraintIndepComplex_faces (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    (digraphConstraintIndepComplex D n m).faces = {σ : Finset V | σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < symmEdist D u v ∧ symmEdist D u v ≤ m} := by
  rw [digraphConstraintIndepComplex, mkConstraintIndep]
@[simp, grind =] theorem mem_digraphConstraintIndepComplex_iff {σ : Finset V} :
    σ ∈ digraphConstraintIndepComplex D n m ↔ σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < symmEdist D u v ∧ symmEdist D u v ≤ m := by
  rw [digraphConstraintIndepComplex, mem_mkConstraintIndep_iff]

/-- Constraint independence complex `\mathrm{Ind}(G, n/2, m/2)` (`\label{def-5.b2}`). -/
noncomputable def graphConstraintIndepComplex (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    AbstractSimplicialComplex V := mkConstraintIndep G.edist n m
lemma graphConstraintIndepComplex_faces (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    (graphConstraintIndepComplex G n m).faces = {σ : Finset V | σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < G.edist u v ∧ G.edist u v ≤ m} := by
  rw [graphConstraintIndepComplex, mkConstraintIndep]
@[simp, grind =] theorem mem_graphConstraintIndepComplex_iff {σ : Finset V} :
    σ ∈ graphConstraintIndepComplex G n m ↔ σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → (n : ℕ∞) < G.edist u v ∧ G.edist u v ≤ m := by
  rw [graphConstraintIndepComplex, mem_mkConstraintIndep_iff]
@[simp] theorem digraphConstraintIndepComplex_toDigraph (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    digraphConstraintIndepComplex G.toDigraph n m = graphConstraintIndepComplex G n m :=
  SetLike.ext fun _ ↦ by
    simp only [mem_digraphConstraintIndepComplex_iff, symmEdist_toDigraph,
      mem_graphConstraintIndepComplex_iff]

/-- At `(n, m) = (1, ⊤)`, `graphConstraintIndepComplex G 1 ⊤` coincides with `G.indepComplex`. -/
@[simp] theorem graphConstraintIndepComplex_one_top (G : SimpleGraph V) :
    graphConstraintIndepComplex G 1 ⊤ = G.indepComplex := SetLike.ext fun _ ↦ by
  simp only [mem_graphConstraintIndepComplex_iff, SimpleGraph.mem_indepComplex_iff,
    SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, Nat.cast_one, le_top, and_true]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
    imp_congr_right fun huv ↦ ⟨fun h hd ↦ h.ne' (SimpleGraph.edist_eq_one_iff_adj.mpr hd),
      fun hn ↦ lt_of_le_of_ne (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne huv))
        fun heq ↦ hn (SimpleGraph.edist_eq_one_iff_adj.mp heq.symm)⟩

private def unorderedConfToSimplexFun [DecidableEq V] (D : Digraph V) (hk : 1 ≤ k) (n : ℕ)
    (m : ℕ∞) (a : digraphUnorderedConfSpace D k n m) :
    {σ : Finset V // σ ∈ digraphConstraintIndepComplex D n m ∧ σ.card = k} :=
  Quotient.liftOn a
    (fun x ↦ ⟨Finset.univ.image x.1, mem_digraphConstraintIndepComplex_iff.mpr
        ⟨⟨x.1 ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun u hu v hv huv ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact (mem_digraphConfSpace_iff.mp x.2) i j fun e ↦ huv (congrArg x.1 e)⟩,
      by rw [Finset.card_image_of_injective _ (injective_of_mem_digraphConfSpace x.2),
        Finset.card_fin]⟩)
    fun _ _ ⟨σ, hσ⟩ ↦ Subtype.ext <| by
      dsimp only at hσ; rw [← hσ]; ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, val_smul_digraphConfSpace,
        tuplePermAct_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩

/-- Canonical bijection between `digraphUnorderedConfSpace D k n m` and `(k - 1)`-simplices of
`digraphConstraintIndepComplex D n m` for `1 ≤ k` (`\label{def-5.a1}`). -/
noncomputable def digraphUnorderedConfEquivSimplex [DecidableEq V] (D : Digraph V) (hk : 1 ≤ k)
    (n : ℕ) (m : ℕ∞) : digraphUnorderedConfSpace D k n m ≃
      {σ : Finset V // σ ∈ digraphConstraintIndepComplex D n m ∧ σ.card = k} :=
  Equiv.ofBijective (unorderedConfToSimplexFun D hk n m) ⟨Quotient.ind₂' fun x y heq ↦ by
      have himg : Finset.univ.image x.1 = Finset.univ.image y.1 := congrArg Subtype.val heq
      let ex : Fin k ≃ (Finset.univ.image x.1 : Set V) :=
        Equiv.ofBijective (fun i ↦ ⟨x.1 i, by simp⟩)
          ⟨fun _ _ h ↦ injective_of_mem_digraphConfSpace x.2 (congrArg Subtype.val h),
            fun ⟨_, hv⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hv; ⟨i, Subtype.ext hi⟩⟩
      let ey : Fin k ≃ (Finset.univ.image x.1 : Set V) :=
        Equiv.ofBijective (fun j ↦ ⟨y.1 j, by rw [himg]; simp⟩)
          ⟨fun _ _ h ↦ injective_of_mem_digraphConfSpace y.2 (congrArg Subtype.val h),
            fun ⟨_, hv⟩ ↦ by
              rw [himg] at hv
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv; exact ⟨j, Subtype.ext hj⟩⟩
      exact Quotient.sound' ⟨(ex.trans ey.symm).symm, Subtype.ext <| funext fun i ↦ by
        rw [val_smul_digraphConfSpace, tuplePermAct_apply]
        exact congrArg Subtype.val (ey.apply_symm_apply (ex i))⟩,
    fun ⟨σ, hσ, hcard⟩ ↦ by
      let e := Finset.equivFinOfCardEq hcard; let v : Fin k → V := fun i ↦ (e.symm i).1
      have hv : v ∈ digraphConfSpace D k n m := mem_digraphConfSpace_iff.mpr fun i j hij ↦
        (mem_digraphConstraintIndepComplex_iff.mp hσ).2 _ (e.symm i).2 _ (e.symm j).2
          fun heq ↦ hij (e.symm.injective (Subtype.ext heq))
      refine ⟨Quotient.mk'' ⟨v, hv⟩, Subtype.ext ?_⟩
      change Finset.univ.image v = σ; ext u; rw [Finset.mem_image]
      exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (e.symm i).2, fun hu ↦
        ⟨e ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)⟩⟩⟩
@[simp] theorem coe_digraphUnorderedConfEquivSimplex_mk [DecidableEq V] (D : Digraph V)
    (hk : 1 ≤ k) (n : ℕ) (m : ℕ∞) (x : digraphConfSpace D k n m) :
    ((digraphUnorderedConfEquivSimplex D hk n m (Quotient.mk'' x) :
      {σ : Finset V // σ ∈ digraphConstraintIndepComplex D n m ∧ σ.card = k}) : Finset V) =
      Finset.univ.image x.1 := by rw [digraphUnorderedConfEquivSimplex]; rfl

/-- Canonical bijection between `graphUnorderedConfSpace G k n m` and `(k - 1)`-simplices of
`graphConstraintIndepComplex G n m` for `1 ≤ k` (`\label{def-5.b2}`). -/
noncomputable def graphUnorderedConfEquivSimplex [DecidableEq V] (G : SimpleGraph V) (hk : 1 ≤ k)
    (n : ℕ) (m : ℕ∞) : graphUnorderedConfSpace G k n m ≃
      {σ : Finset V // σ ∈ graphConstraintIndepComplex G n m ∧ σ.card = k} :=
  let toDig : graphUnorderedConfSpace G k n m → digraphUnorderedConfSpace G.toDigraph k n m :=
    Quotient.map' (fun x ↦ ⟨x.1, (digraphConfSpace_toDigraph G k n m).symm ▸ x.2⟩)
      fun _ _ ⟨σ, hσ⟩ ↦ ⟨σ, Subtype.ext (by simp [← hσ])⟩
  have hbij : Bijective toDig := ⟨Quotient.ind₂' fun _ _ h ↦
      let ⟨σ, hσ⟩ := Quotient.exact' h
      Quotient.sound' ⟨σ, Subtype.ext (by simpa using congrArg Subtype.val hσ)⟩,
    Quotient.ind' fun y ↦ ⟨Quotient.mk'' ⟨y.1, (digraphConfSpace_toDigraph G k n m) ▸ y.2⟩,
      Quotient.sound' ⟨1, Subtype.ext (by dsimp only; rw [one_smul])⟩⟩⟩
  (Equiv.ofBijective toDig hbij).trans <|
    (digraphUnorderedConfEquivSimplex G.toDigraph hk n m).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by simp
@[simp] theorem coe_graphUnorderedConfEquivSimplex_mk [DecidableEq V] (G : SimpleGraph V)
    (hk : 1 ≤ k) (n : ℕ) (m : ℕ∞) (x : graphConfSpace G k n m) :
    ((graphUnorderedConfEquivSimplex G hk n m (Quotient.mk'' x) :
      {σ : Finset V // σ ∈ graphConstraintIndepComplex G n m ∧ σ.card = k}) : Finset V) =
      Finset.univ.image x.1 := by
  rw [graphUnorderedConfEquivSimplex]
  simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  change ((digraphUnorderedConfEquivSimplex G.toDigraph hk n m
    (Quotient.mk'' ⟨x.1, (digraphConfSpace_toDigraph G k n m).symm ▸ x.2⟩) :
      {σ : Finset V // σ ∈ digraphConstraintIndepComplex G.toDigraph n m ∧ σ.card = k}) :
        Finset V) = Finset.univ.image x.1
  exact coe_digraphUnorderedConfEquivSimplex_mk _ _ _ _ _

private lemma mkConstraintIndep_anti_left {d : V → V → ℕ∞} (hn : n₁ ≤ n₂) :
    mkConstraintIndep d n₂ m ≤ mkConstraintIndep d n₁ m := fun _ h ↦
  ⟨h.1, fun u hu v hv huv ↦ ⟨(Nat.cast_le.mpr hn).trans_lt (h.2 u hu v hv huv).1,
    (h.2 u hu v hv huv).2⟩⟩
private lemma mkConstraintIndep_mono_right {d : V → V → ℕ∞} (hm : m₁ ≤ m₂) :
    mkConstraintIndep d n m₁ ≤ mkConstraintIndep d n m₂ := fun _ h ↦
  ⟨h.1, fun u hu v hv huv ↦ ⟨(h.2 u hu v hv huv).1, (h.2 u hu v hv huv).2.trans hm⟩⟩
theorem digraphConstraintIndepComplex_anti_left (hn : n₁ ≤ n₂) :
    digraphConstraintIndepComplex D n₂ m ≤ digraphConstraintIndepComplex D n₁ m :=
  mkConstraintIndep_anti_left hn
theorem digraphConstraintIndepComplex_mono_right (hm : m₁ ≤ m₂) :
    digraphConstraintIndepComplex D n m₁ ≤ digraphConstraintIndepComplex D n m₂ :=
  mkConstraintIndep_mono_right hm
theorem graphConstraintIndepComplex_anti_left (hn : n₁ ≤ n₂) :
    graphConstraintIndepComplex G n₂ m ≤ graphConstraintIndepComplex G n₁ m :=
  mkConstraintIndep_anti_left hn
theorem graphConstraintIndepComplex_mono_right (hm : m₁ ≤ m₂) :
    graphConstraintIndepComplex G n m₁ ≤ graphConstraintIndepComplex G n m₂ :=
  mkConstraintIndep_mono_right hm

/-- Contravariant lower-threshold simplicial inclusion (`\label{le-7.012m}`). -/
noncomputable def digraphIndepInclLeft [DecidableEq V] (hn : n₁ ≤ n₂) : SimplicialMap
    (digraphConstraintIndepComplex D n₂ m).toPreAbstractSimplicialComplex
    (digraphConstraintIndepComplex D n₁ m).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (digraphConstraintIndepComplex_anti_left hn)
/-- Covariant upper-threshold simplicial inclusion (`\label{le-7.012m}`). -/
noncomputable def digraphIndepInclRight [DecidableEq V] (hm : m₁ ≤ m₂) : SimplicialMap
    (digraphConstraintIndepComplex D n m₁).toPreAbstractSimplicialComplex
    (digraphConstraintIndepComplex D n m₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (digraphConstraintIndepComplex_mono_right hm)
/-- Contravariant lower-threshold simplicial inclusion (`\label{le-7.2b-12m}`). -/
noncomputable def graphIndepInclLeft [DecidableEq V] (hn : n₁ ≤ n₂) : SimplicialMap
    (graphConstraintIndepComplex G n₂ m).toPreAbstractSimplicialComplex
    (graphConstraintIndepComplex G n₁ m).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (graphConstraintIndepComplex_anti_left hn)
/-- Covariant upper-threshold simplicial inclusion (`\label{le-7.2b-12m}`). -/
noncomputable def graphIndepInclRight [DecidableEq V] (hm : m₁ ≤ m₂) : SimplicialMap
    (graphConstraintIndepComplex G n m₁).toPreAbstractSimplicialComplex
    (graphConstraintIndepComplex G n m₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (graphConstraintIndepComplex_mono_right hm)
@[simp] theorem digraphIndepInclLeft_apply [DecidableEq V] (hn : n₁ ≤ n₂) (v : V) :
    digraphIndepInclLeft (D := D) (m := m) hn v = v := SimplicialMap.inclusion_apply _ v
@[simp] theorem digraphIndepInclRight_apply [DecidableEq V] (hm : m₁ ≤ m₂) (v : V) :
    digraphIndepInclRight (D := D) (n := n) hm v = v := SimplicialMap.inclusion_apply _ v
@[simp] theorem graphIndepInclLeft_apply [DecidableEq V] (hn : n₁ ≤ n₂) (v : V) :
    graphIndepInclLeft (G := G) (m := m) hn v = v := SimplicialMap.inclusion_apply _ v
@[simp] theorem graphIndepInclRight_apply [DecidableEq V] (hm : m₁ ≤ m₂) (v : V) :
    graphIndepInclRight (G := G) (n := n) hm v = v := SimplicialMap.inclusion_apply _ v

private def mkConstraintIndepAut {d : V → V → ℕ∞} (e : V ≃ V)
    (he : ∀ u v, d (e u) (e v) = d u v) :
    SimplicialAut (mkConstraintIndep d n m).toPreAbstractSimplicialComplex where
  toEquiv := e
  map_mem_iff' σ := by
    change σ.map e.toEmbedding ∈ mkConstraintIndep d n m ↔ σ ∈ mkConstraintIndep d n m
    simp only [mem_mkConstraintIndep_iff, Finset.map_nonempty, Finset.mem_map]
    refine and_congr_right fun _ ↦ ⟨fun h u hu v hv huv ↦ by
        simpa [he] using h (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩ (e.injective.ne huv),
      fun h u' ⟨u, hu, hu'⟩ v' ⟨v, hv, hv'⟩ huv' ↦ by
        subst hu' hv'; simpa [he] using h u hu v hv fun eq ↦ huv' (congrArg e eq)⟩

/-- Group homomorphism `α_{\vec G}(n/2, m/2)` (`\label{pr-05-05-22-1}`). -/
noncomputable def digraphAutToIndepAut (D : Digraph V) (n : ℕ) (m : ℕ∞) :
    DigraphAut D →* SimplicialAut
      (digraphConstraintIndepComplex D n m).toPreAbstractSimplicialComplex where
  toFun φ := mkConstraintIndepAut φ.toEquiv φ.symmEdist_eq
  map_one' := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
@[simp] theorem digraphAutToIndepAut_apply (D : Digraph V) (n : ℕ) (m : ℕ∞) (φ : DigraphAut D)
    (v : V) : digraphAutToIndepAut D n m φ v = φ v := by rw [digraphAutToIndepAut]; rfl
/-- Group homomorphism `α_G(n/2, m/2)` (`\label{pr-05-05-22-1}`). -/
noncomputable def graphAutToIndepAut (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) :
    G.Aut →* SimplicialAut (graphConstraintIndepComplex G n m).toPreAbstractSimplicialComplex where
  toFun ψ := mkConstraintIndepAut ψ.toEquiv ψ.edist_eq
  map_one' := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := SimplicialEquiv.ext (Equiv.ext fun _ ↦ rfl)
@[simp] theorem graphAutToIndepAut_apply (G : SimpleGraph V) (n : ℕ) (m : ℕ∞) (ψ : G.Aut)
    (v : V) : graphAutToIndepAut G n m ψ v = ψ v := by rw [graphAutToIndepAut]; rfl

/-! #### Example 3.9 (`lineDigraph`, `zigzagDigraph`, `lineGraph`) and Example 3.10 -/

/-- Example 3.9(3) (`\label{ex-0.8}`): `Ind(lineGraph) = Ind(lineDigraph)`. -/
@[simp] theorem graphConstraintIndepComplex_lineGraph (n : ℕ) (m : ℕ∞) :
    graphConstraintIndepComplex lineGraph n m = digraphConstraintIndepComplex lineDigraph n m :=
  SetLike.ext fun _ ↦ by
    simp only [mem_graphConstraintIndepComplex_iff, edist_lineGraph,
      mem_digraphConstraintIndepComplex_iff, symmEdist_lineDigraph]

/-- Example 3.9(1) (`\label{ex-0.8}`): faces of `digraphConstraintIndepComplex lineDigraph`. -/
theorem mem_digraphConstraintIndepComplex_lineDigraph_iff {σ : Finset ℤ} :
    σ ∈ digraphConstraintIndepComplex lineDigraph n m ↔ σ.Nonempty ∧
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < ((u - v).natAbs : ℕ∞) ∧ ((u - v).natAbs : ℕ∞) ≤ m := by
  simp only [mem_digraphConstraintIndepComplex_iff, symmEdist_lineDigraph]

/-- Sorted-tuple characterization of Example 3.9(1) for `StrictMono g`. -/
theorem mem_digraphConstraintIndepComplex_lineDigraph_strictMono_iff {g : Fin (k + 1) → ℤ}
    (hg : StrictMono g) : Finset.univ.image g ∈ digraphConstraintIndepComplex lineDigraph n m ↔
      ∀ j l : Fin (k + 1), j < l →
        (n : ℕ∞) < ((g l - g j).natAbs : ℕ∞) ∧ ((g l - g j).natAbs : ℕ∞) ≤ m := by
  rw [mem_digraphConstraintIndepComplex_lineDigraph_iff]
  refine ⟨fun ⟨_, h⟩ j l hjl ↦ h (g l) (by simp) (g j) (by simp) (hg.injective.ne hjl.ne'),
    fun h ↦ ⟨⟨g 0, by simp⟩, fun u hu v hv huv ↦ ?_⟩⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
  rcases lt_trichotomy j l with hjl | rfl | hlj
  · simpa [show (g j - g l).natAbs = (g l - g j).natAbs by omega] using h j l hjl
  · exact absurd rfl huv
  · exact h l j hlj

/-- Example 3.9(1) (`\label{ex-0.8}`): `Ind(lineDigraph, n/2, ∞) = ⨆ m > n, Ind(..., m/2)`. -/
theorem digraphConstraintIndepComplex_lineDigraph_top (n : ℕ) :
    digraphConstraintIndepComplex lineDigraph n ⊤ =
      ⨆ (m : ℕ) (_ : n < m), digraphConstraintIndepComplex lineDigraph n m := by
  refine le_antisymm ?_ (iSup₂_le fun _ _ ↦ digraphConstraintIndepComplex_mono_right le_top)
  intro σ hσ; change σ ∈ digraphConstraintIndepComplex lineDigraph n ⊤ at hσ
  rw [mem_digraphConstraintIndepComplex_lineDigraph_iff] at hσ
  let M : ℕ := max (n + 1) (σ.sup fun u ↦ σ.sup fun v ↦ (u - v).natAbs)
  exact le_iSup₂ (f := fun (m : ℕ) (_ : n < m) ↦ digraphConstraintIndepComplex lineDigraph n m)
    M (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _))
    (mem_digraphConstraintIndepComplex_lineDigraph_iff.mpr
      ⟨hσ.1, fun u hu v hv huv ↦ ⟨(hσ.2 u hu v hv huv).1, Nat.cast_le.mpr <|
        ((Finset.le_sup (f := fun v ↦ (u - v).natAbs) hv).trans
          (Finset.le_sup (f := fun u ↦ σ.sup fun v ↦ (u - v).natAbs) hu)).trans
            (le_max_right _ _)⟩⟩)

/-- Example 3.9(2) (`\label{ex-0.8}`): for `1 ≤ n` and `m ≠ ⊤`, `Ind(zigzagDigraph) = ⊥`. -/
theorem digraphConstraintIndepComplex_zigzagDigraph_of_ne_top (hn : 1 ≤ n) (hm : m ≠ ⊤) :
    digraphConstraintIndepComplex zigzagDigraph n m = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro σ hσ; change σ ∈ digraphConstraintIndepComplex zigzagDigraph n m at hσ
  change σ ∈ (⊥ : AbstractSimplicialComplex ℤ)
  rw [mem_digraphConstraintIndepComplex_iff] at hσ; rw [TauCeti.AbstractSimplicialComplex.mem_bot]
  obtain ⟨u, hu⟩ := hσ.1; refine ⟨u, Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun v hv ↦ ?_⟩⟩
  by_contra hvu; have hb := hσ.2 v hv u hu hvu; rw [symmEdist_zigzagDigraph] at hb
  by_cases h1 : (v - u).natAbs = 1
  · simp only [hvu, ↓reduceIte, h1] at hb
    exact not_lt_of_ge (Nat.cast_le.mpr hn : (1 : ℕ∞) ≤ n) hb.1
  · simp only [hvu, ↓reduceIte, h1] at hb; exact hm (top_unique hb.2)

/-- Example 3.9(2) (`\label{ex-0.8}`): for `1 ≤ n`, `Ind(zigzagDigraph, n/2, ∞)` is constant. -/
theorem digraphConstraintIndepComplex_zigzagDigraph_top (hn : 1 ≤ n) :
    digraphConstraintIndepComplex zigzagDigraph n ⊤ =
      digraphConstraintIndepComplex zigzagDigraph 1 ⊤ := SetLike.ext fun _ ↦ by
  simp only [mem_digraphConstraintIndepComplex_iff, le_top, and_true]
  refine and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦
    imp_congr_right fun huv ↦ ?_
  rw [symmEdist_zigzagDigraph, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
  by_cases h1 : (u - v).natAbs = 1
  · simp only [h1, ↓reduceIte]
    exact ⟨fun h ↦ absurd h (not_lt_of_ge (Nat.cast_le.mpr hn)), fun h ↦ absurd h (lt_irrefl 1)⟩
  · simp [h1, ENat.natCast_lt_top]

/-- Sorted-tuple characterization of `digraphConstraintIndepComplex zigzagDigraph n ⊤`. -/
theorem mem_digraphConstraintIndepComplex_zigzagDigraph_top_strictMono_iff (hn : 1 ≤ n)
    {g : Fin (k + 1) → ℤ} (hg : StrictMono g) :
    Finset.univ.image g ∈ digraphConstraintIndepComplex zigzagDigraph n ⊤ ↔
      ∀ j : Fin k, 1 < g j.succ - g j.castSucc := by
  rw [digraphConstraintIndepComplex_zigzagDigraph_top hn, mem_digraphConstraintIndepComplex_iff]
  refine ⟨fun ⟨_, h⟩ j ↦ ?_, fun h ↦ ⟨⟨g 0, by simp⟩, fun u hu v hv huv ↦ ?_⟩⟩
  · have hs := h (g j.castSucc) (by simp) (g j.succ) (by simp)
      (hg.injective.ne Fin.castSucc_lt_succ.ne)
    rw [symmEdist_zigzagDigraph, ite_eq_right_iff.mpr fun e ↦
      absurd e (hg.injective.ne Fin.castSucc_lt_succ.ne)] at hs
    by_cases h1 : (g j.castSucc - g j.succ).natAbs = 1
    · simp only [h1, ↓reduceIte] at hs; exact absurd hs.1 (lt_irrefl 1)
    · have := hg (Fin.castSucc_lt_succ (i := j)); omega
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
    have hd : ∀ {a b : Fin (k + 1)}, a < b → 1 < g b - g a := fun {a b} hab ↦ by
      have h1 := h ⟨a.val, by omega⟩
      have hle : g ⟨a.val + 1, by omega⟩ ≤ g b := hg.monotone (Fin.mk_le_mk.mpr hab)
      change 1 < g ⟨a.val + 1, by omega⟩ - g ⟨a.val, by omega⟩ at h1
      rw [show (⟨a.val, by omega⟩ : Fin (k + 1)) = a from Fin.ext rfl] at h1; omega
    have h1 : (g i - g l).natAbs ≠ 1 := by
      rcases lt_trichotomy i l with hil | rfl | hli
      · have := hd hil; omega
      · exact absurd rfl huv
      · have := hd hli; omega
    rw [symmEdist_zigzagDigraph, ite_eq_right_iff.mpr fun e ↦ absurd e huv,
      ite_eq_right_iff.mpr fun e ↦ absurd e h1]
    exact ⟨ENat.natCast_lt_top 1, le_top⟩

private def cyclicShiftAut (r : ℕ) (a : ZMod r) : DigraphAut (cyclicDigraph r) where
  toEquiv := Equiv.addRight a
  map_rel_iff' {x y} := by
    simp only [cyclicDigraph_adj, Equiv.coe_addRight, ne_eq]
    exact ⟨fun ⟨h, e⟩ ↦ ⟨fun eq ↦ h (congrArg (· + a) eq),
        add_right_cancel (by simpa [add_right_comm] using e)⟩,
      fun ⟨h, e⟩ ↦ ⟨fun eq ↦ h (add_right_cancel eq), by rw [e]; ring⟩⟩
private lemma symmEdist_cyclicDigraph_add_nat {r a : ℕ} (hr : 2 ≤ r) (ha : 2 * a ≤ r)
    (u : ZMod r) : symmEdist (cyclicDigraph r) u (u + (a : ZMod r)) = (a : ℕ∞) := by
  have : NeZero r := ⟨by omega⟩
  have heq := (cyclicShiftAut r u).symmEdist_eq 0 (a : ZMod r)
  simp only [cyclicShiftAut, RelIso.coe_fn_mk, Equiv.coe_addRight, zero_add] at heq
  rw [add_comm (a : ZMod r) u] at heq
  rw [heq, symmEdist_cyclicDigraph hr, ZMod.val_zero, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  exact congrArg Nat.cast (min_eq_left (by omega))
private lemma eq_succ_of_lt_le_succ {d : ℕ∞} (h1 : (n : ℕ∞) < d) (h2 : d ≤ ((n + 1 : ℕ) : ℕ∞)) :
    d = ((n + 1 : ℕ) : ℕ∞) := by
  cases d with
  | top => exact absurd h2 (not_le_of_gt (ENat.natCast_lt_top (n + 1)))
  | coe k =>
    have := Nat.cast_lt.mp h1; have := Nat.cast_le.mp h2; exact congrArg Nat.cast (by omega)
private lemma symmEdist_cyclicDigraph_zero (u v : ZMod 0) :
    symmEdist (cyclicDigraph 0) u v = (((u : ℤ) - (v : ℤ)).natAbs : ℕ∞) := by
  have hcy0 : (cyclicDigraph 0 : Digraph ℤ) = lineDigraph := by
    ext (a : ℤ) (b : ℤ)
    exact ⟨And.right, fun h ↦ ⟨fun e ↦ by rw [e] at h; exact isLoopless_lineDigraph b h, h⟩⟩
  rw [show symmEdist (cyclicDigraph 0) u v = symmEdist lineDigraph (u : ℤ) (v : ℤ) from
    congrFun (congrFun (congrArg symmEdist hcy0) u) v]
  exact symmEdist_lineDigraph (u : ℤ) (v : ℤ)
private lemma zmod_natCast_ne_zero {r a : ℕ} (ha0 : 0 < a) (har : a < r) : (a : ZMod r) ≠ 0 := by
  have : NeZero r := ⟨by omega⟩
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt har, ZMod.val_zero] at hv; omega

@[simp] theorem digraphConstraintIndepComplex_cyclicDigraph (r n : ℕ) (m : ℕ∞) :
    digraphConstraintIndepComplex (cyclicDigraph r) n m =
      graphConstraintIndepComplex (cyclicGraph r) n m := SetLike.ext fun _ ↦ by
  simp only [mem_digraphConstraintIndepComplex_iff, mem_graphConstraintIndepComplex_iff,
    edist_cyclicGraph_eq_symmEdist]

/-- Explicit characterization of `digraphConstraintIndepComplex (cyclicDigraph r) n m`. -/
theorem mem_digraphConstraintIndepComplex_cyclicDigraph_iff {r : ℕ} (hr : 2 ≤ r)
    {σ : Finset (ZMod r)} : σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n m ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v →
        (n : ℕ∞) < (min ((u.val : ℤ) - v.val).natAbs (r - ((u.val : ℤ) - v.val).natAbs) : ℕ) ∧
          ((min ((u.val : ℤ) - v.val).natAbs (r - ((u.val : ℤ) - v.val).natAbs) : ℕ) : ℕ∞) ≤
            m := by
  simp only [mem_digraphConstraintIndepComplex_iff, symmEdist_cyclicDigraph hr]

theorem card_mul_succ_le_of_mem_cyclicDigraph {r : ℕ} (hr : 1 ≤ r) {σ : Finset (ZMod r)}
    (hσ : σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n m) (hcard : 2 ≤ σ.card) :
    σ.card * (n + 1) ≤ r := by
  have : NeZero r := ⟨by omega⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt; obtain rfl : r = 1 := by omega
    exact absurd hcard (not_le_of_gt (by simpa using Finset.card_le_univ σ))
  let k : ℕ := σ.card; let τ : Finset ℕ := σ.image ZMod.val
  have hτ : τ.card = k := Finset.card_image_of_injective σ (ZMod.val_injective r)
  let f : Fin k ↪o ℕ := τ.orderEmbOfFin hτ
  have hf_lt : ∀ i : Fin k, f i < r := fun i ↦
    let ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem τ hτ i); hu ▸ ZMod.val_lt u
  have hf_dist : ∀ i j : Fin k, i < j → n + 1 ≤ min (f j - f i) (r - (f j - f i)) := by
    intro i j hij
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem τ hτ i)
    obtain ⟨v, hv, hvv⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem τ hτ j)
    have hlt := Nat.cast_lt.mp (((mem_digraphConstraintIndepComplex_cyclicDigraph_iff hr2).mp hσ).2
      u hu v hv fun e ↦ (f.strictMono hij).ne (by rw [← huv, ← hvv, e])).1
    have := f.strictMono hij
    rwa [show ((u.val : ℤ) - v.val).natAbs = f j - f i by
      rw [show (u.val : ℤ) - v.val = (f i : ℤ) - f j by rw [huv, hvv]]; omega] at hlt
  let z0 : Fin k := ⟨0, by omega⟩; let zlast : Fin k := ⟨k - 1, by omega⟩
  have hstep : ∀ s : ℕ, (hs : s < k) → s * (n + 1) ≤ f ⟨s, hs⟩ - f z0 := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := ih (by omega)
      have h0s : f z0 ≤ f ⟨s, by omega⟩ := f.monotone (Fin.mk_le_mk.mpr (Nat.zero_le s))
      have hd := (hf_dist ⟨s, by omega⟩ ⟨s + 1, hs⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self s))).trans
        (min_le_left _ _)
      have hss1 : f ⟨s, by omega⟩ ≤ f ⟨s + 1, hs⟩ := f.monotone (Fin.mk_le_mk.mpr (Nat.le_succ s))
      rw [Nat.succ_mul]; omega
  have hbound : (k - 1) * (n + 1) ≤ f zlast - f z0 := hstep (k - 1) (by omega)
  have h0l : z0 < zlast := Fin.mk_lt_mk.mpr (by omega)
  have hwrap := hf_dist z0 zlast h0l; have hlt0l := f.strictMono h0l; have hltz := hf_lt zlast
  have hmul : k * (n + 1) = (k - 1) * (n + 1) + (n + 1) := by
    rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < k), Nat.succ_mul]; simp
  change k * (n + 1) ≤ r; omega

/-- Cyclic digraph example part (1): if `1 ≤ r` and `r < 2 * (n + 1)`, the complex is `⊥`. -/
theorem digraphConstraintIndepComplex_cyclicDigraph_eq_bot_of_lt {r : ℕ} (hr : 1 ≤ r)
    (hn : r < 2 * (n + 1)) : digraphConstraintIndepComplex (cyclicDigraph r) n m = ⊥ ∧
      (digraphConstraintIndepComplex (cyclicDigraph r) n m).dimension = 0 := by
  have : NeZero r := ⟨by omega⟩
  have hbot : digraphConstraintIndepComplex (cyclicDigraph r) n m = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro σ hσ; change σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n m at hσ
    change σ ∈ (⊥ : AbstractSimplicialComplex (ZMod r))
    rw [mem_digraphConstraintIndepComplex_iff] at hσ; rw [TauCeti.AbstractSimplicialComplex.mem_bot]
    have hle1 : σ.card ≤ 1 := by
      by_contra hgt
      have := card_mul_succ_le_of_mem_cyclicDigraph hr hσ (by omega)
      have : 2 * (n + 1) ≤ σ.card * (n + 1) := Nat.mul_le_mul_right _ (by omega); omega
    exact Finset.card_eq_one.mp (le_antisymm hle1 (Finset.card_pos.mpr hσ.1))
  refine ⟨hbot, le_antisymm ?_ ?_⟩
  · rw [hbot, AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ; rcases TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ with ⟨v, rfl⟩; simp
  · exact (AbstractSimplicialComplex.le_dimension
      ((digraphConstraintIndepComplex (cyclicDigraph r) n m).singleton_mem 0)).trans_eq' (by simp)

private lemma symmEdist_cyclicDigraph_eq_succ_iff {r : ℕ} (hr : 2 ≤ r) (u v : ZMod r)
    (h : symmEdist (cyclicDigraph r) u v = ((n + 1 : ℕ) : ℕ∞)) :
    v = u + ((n + 1 : ℕ) : ZMod r) ∨ v = u - ((n + 1 : ℕ) : ZMod r) := by
  have : NeZero r := ⟨by omega⟩; rw [symmEdist_def] at h
  rcases min_cases ((cyclicDigraph r).edist u v) ((cyclicDigraph r).edist v u) with
    ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm, edist_cyclicDigraph hr] at h
    have hc : v - u = ((n + 1 : ℕ) : ZMod r) := by
      rw [← (Nat.cast_injective h : (v - u).val = n + 1), ZMod.natCast_zmod_val]
    exact .inl <| by rw [← sub_add_cancel v u, hc, add_comm]
  · rw [hm, edist_cyclicDigraph hr] at h
    have hc : u - v = ((n + 1 : ℕ) : ZMod r) := by
      rw [← (Nat.cast_injective h : (u - v).val = n + 1), ZMod.natCast_zmod_val]
    exact .inr <| by rw [← sub_sub_cancel u v, hc]
private lemma cyclicDigraph_mem_succ_subset {r : ℕ} (hr : 2 ≤ r) {σ : Finset (ZMod r)}
    (hσ : σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ)) {u : ZMod r}
    (hu : u ∈ σ) :
    σ ⊆ {u, u + ((n + 1 : ℕ) : ZMod r), u - ((n + 1 : ℕ) : ZMod r)} := fun v hv ↦ by
  rw [mem_digraphConstraintIndepComplex_iff] at hσ
  by_cases hvu : v = u
  · subst hvu; simp
  · have hb := hσ.2 u hu v hv (Ne.symm hvu)
    rcases symmEdist_cyclicDigraph_eq_succ_iff hr u v (eq_succ_of_lt_le_succ hb.1 hb.2) with
      rfl | rfl <;> simp
private lemma cyclicDigraph_zero_card_le_two {σ : Finset (ZMod 0)}
    (hσ : σ ∈ digraphConstraintIndepComplex (cyclicDigraph 0) n (n + 1 : ℕ)) : σ.card ≤ 2 := by
  by_contra hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < σ.card)
  have hd : ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → ((x : ℤ) - (y : ℤ)).natAbs = n + 1 := fun x hx y hy hxy ↦ by
    have h := (mem_digraphConstraintIndepComplex_iff.mp hσ).2 x hx y hy hxy
    rw [symmEdist_cyclicDigraph_zero] at h
    have := Nat.cast_lt.mp h.1; have := Nat.cast_le.mp h.2; omega
  have := hd a ha b hb hab; have := hd a ha c hc hac; have := hd b hb c hc hbc
  let a' : ℤ := a; let b' : ℤ := b; let c' : ℤ := c; omega

/-- Cyclic digraph example part (2a): at `m = n + 1`, every face has cardinality at most `3`. -/
theorem card_le_three_of_mem_cyclicDigraph_succ {r : ℕ} {σ : Finset (ZMod r)}
    (hσ : σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ)) : σ.card ≤ 3 := by
  rcases lt_trichotomy r 1 with hr0 | rfl | hr2
  · obtain rfl : r = 0 := by omega
    exact (cyclicDigraph_zero_card_le_two hσ).trans (by decide)
  · exact (Finset.card_le_univ σ).trans (by decide)
  · obtain ⟨u, hu⟩ := (mem_digraphConstraintIndepComplex_iff.mp hσ).1
    exact (Finset.card_le_card (cyclicDigraph_mem_succ_subset hr2 hσ hu)).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
theorem dimension_le_two_cyclicDigraph_succ (r n : ℕ) :
    (digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ)).dimension ≤ 2 := by
  rw [AbstractSimplicialComplex.dimension_le_iff]; intro σ hσ
  have := card_le_three_of_mem_cyclicDigraph_succ hσ; exact_mod_cast (by omega : σ.card - 1 ≤ 2)

/-- Cyclic digraph example part (2b): at `m = n + 1`, `r = 2 * (n + 1)`, dimension is `1`. -/
theorem dimension_cyclicDigraph_succ_eq_one_of_eq {r : ℕ} (hr : r = 2 * (n + 1)) :
    (digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ)).dimension = 1 ∧
      ∀ {σ : Finset (ZMod r)},
        (σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ) ∧ σ.card = 2) ↔
          ∃ u : ZMod r, σ = {u, u + ((n + 1 : ℕ) : ZMod r)} := by
  subst hr; let r : ℕ := 2 * (n + 1); have hr2 : 2 ≤ r := by omega
  let d : ZMod r := ((n + 1 : ℕ) : ZMod r)
  have hd_ne : d ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  have h2d : d + d = 0 := by
    rw [show d + d = ((2 * (n + 1) : ℕ) : ZMod r) by push_cast [d]; ring]; exact ZMod.natCast_self r
  have hdist_d := symmEdist_cyclicDigraph_add_nat hr2 (by omega : 2 * (n + 1) ≤ r)
  have hsub : ∀ {σ : Finset (ZMod r)},
      σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ) →
        ∃ u : ZMod r, σ ⊆ {u, u + d} := fun hσ ↦ by
    obtain ⟨u, hu⟩ := (mem_digraphConstraintIndepComplex_iff.mp hσ).1; refine ⟨u, fun v hv ↦ ?_⟩
    have hv' := cyclicDigraph_mem_succ_subset hr2 hσ hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv' ⊢
    rcases hv' with rfl | h1 | h2
    · exact .inl rfl
    · exact .inr (by simpa [d] using h1)
    · exact .inr (by rw [show u + d = u - d by
        rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left h2d).symm]]; simpa [d] using h2)
  have hchar : ∀ {σ : Finset (ZMod r)},
      (σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ) ∧ σ.card = 2) ↔
        ∃ u : ZMod r, σ = {u, u + d} := fun {σ} ↦ ⟨fun ⟨hσ, hcard⟩ ↦ by
      obtain ⟨u, hs⟩ := hsub hσ
      have hc2 : ({u, u + d} : Finset (ZMod r)).card = 2 :=
        Finset.card_pair fun h ↦ hd_ne (add_left_cancel (by rw [add_zero]; exact h.symm))
      exact ⟨u, Finset.eq_of_subset_of_card_le hs (by rw [hcard, hc2])⟩, by
      rintro ⟨u, rfl⟩
      refine ⟨mem_digraphConstraintIndepComplex_iff.mpr ⟨⟨u, by simp⟩, fun a ha b hb hab ↦ ?_⟩,
        Finset.card_pair fun h ↦ hd_ne (add_left_cancel (by rw [add_zero]; exact h.symm))⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try exact absurd rfl hab
      · rw [hdist_d _]; exact ⟨by exact_mod_cast Nat.lt_succ_self n, le_rfl⟩
      · rw [symmEdist_comm, hdist_d _]; exact ⟨by exact_mod_cast Nat.lt_succ_self n, le_rfl⟩⟩
  refine ⟨le_antisymm ?_ ?_, hchar⟩
  · rw [AbstractSimplicialComplex.dimension_le_iff]; intro σ hσ; obtain ⟨_, hs⟩ := hsub hσ
    exact_mod_cast (by have := (Finset.card_le_card hs).trans Finset.card_le_two; omega :
      σ.card - 1 ≤ 1)
  · obtain ⟨hm, hc⟩ := (hchar (σ := {0, d})).mpr ⟨0, by simp⟩
    have := AbstractSimplicialComplex.le_dimension hm; rwa [hc] at this

/-- Cyclic digraph example part (2c): at `m = n + 1`, dimension is `2` iff `r = 3 * (n + 1)`. -/
theorem dimension_cyclicDigraph_succ_eq_two_iff {r : ℕ} :
    ((digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ)).dimension = 2 ↔
        r = 3 * (n + 1)) ∧
      (r = 3 * (n + 1) → ∀ {σ : Finset (ZMod r)},
        (σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ) ∧ σ.card = 3) ↔
          ∃ u : ZMod r, σ = {u, u + ((n + 1 : ℕ) : ZMod r), u + 2 * ((n + 1 : ℕ) : ZMod r)}) := by
  have hchar : ∀ (hr : r = 3 * (n + 1)) {σ : Finset (ZMod r)},
      (σ ∈ digraphConstraintIndepComplex (cyclicDigraph r) n (n + 1 : ℕ) ∧ σ.card = 3) ↔
        ∃ u : ZMod r, σ = {u, u + ((n + 1 : ℕ) : ZMod r), u + 2 * ((n + 1 : ℕ) : ZMod r)} := by
    intro hr σ; subst hr; let r : ℕ := 3 * (n + 1); have hr2 : 2 ≤ r := by omega
    let d : ZMod r := ((n + 1 : ℕ) : ZMod r)
    have h3d : 3 * d = 0 := by
      rw [show 3 * d = ((3 * (n + 1) : ℕ) : ZMod r) by push_cast [d]; ring]
      exact ZMod.natCast_self r
    have hne01 : (0 : ZMod r) ≠ d := (zmod_natCast_ne_zero (by omega) (by omega)).symm
    have hne02 : (0 : ZMod r) ≠ 2 * d := by
      rw [show 2 * d = ((2 * (n + 1) : ℕ) : ZMod r) by push_cast [d]; ring]
      exact (zmod_natCast_ne_zero (by omega) (by omega)).symm
    have hne12 : d ≠ 2 * d :=
      fun h ↦ hne01 (add_right_cancel (by rw [zero_add, ← two_mul]; exact h))
    have hdist_d := symmEdist_cyclicDigraph_add_nat hr2 (by omega : 2 * (n + 1) ≤ r)
    have hdist_2d : ∀ u : ZMod r,
        symmEdist (cyclicDigraph r) u (u + 2 * d) = ((n + 1 : ℕ) : ℕ∞) := fun u ↦ by
      have h := hdist_d (u + 2 * d)
      rwa [show u + 2 * d + d = u by rw [show u + 2 * d + d = u + 3 * d by ring, h3d, add_zero],
        symmEdist_comm] at h
    have hcard3 : ∀ u : ZMod r, ({u, u + d, u + 2 * d} : Finset (ZMod r)).card = 3 := fun u ↦ by
      rw [Finset.card_insert_of_notMem, Finset.card_pair fun h ↦ hne12 (add_left_cancel h)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> [exact hne01 (add_left_cancel (by rw [add_zero]; exact h));
        exact hne02 (add_left_cancel (by rw [add_zero]; exact h))]
    refine ⟨fun ⟨hσ, hcard⟩ ↦ ?_, ?_⟩
    · obtain ⟨u, hu⟩ := (mem_digraphConstraintIndepComplex_iff.mp hσ).1
      have hsub : σ ⊆ {u, u + d, u + 2 * d} := fun v hv ↦ by
        have hv' := cyclicDigraph_mem_succ_subset hr2 hσ hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv' ⊢
        rcases hv' with rfl | h1 | h2
        · exact .inl rfl
        · exact .inr (.inl (by simpa [d] using h1))
        · exact .inr (.inr (by rw [show u + 2 * d = u - d by
            rw [show u - d = u + 2 * d - 3 * d by ring, h3d, sub_zero]]; simpa [d] using h2))
      exact ⟨u, Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard3 u])⟩
    · rintro ⟨u, rfl⟩
      refine ⟨mem_digraphConstraintIndepComplex_iff.mpr ⟨⟨u, by simp⟩, fun a ha b hb hab ↦ ?_⟩,
        hcard3 u⟩
      have hed : symmEdist (cyclicDigraph r) a b = ((n + 1 : ℕ) : ℕ∞) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          try exact absurd rfl hab
        · exact hdist_d _
        · exact hdist_2d _
        · rw [symmEdist_comm]; exact hdist_d _
        · rw [show u + 2 * d = (u + d) + d by ring]; exact hdist_d _
        · rw [symmEdist_comm]; exact hdist_2d _
        · rw [show u + 2 * d = (u + d) + d by ring, symmEdist_comm]; exact hdist_d _
      rw [hed]; exact ⟨by exact_mod_cast Nat.lt_succ_self n, le_rfl⟩
  refine ⟨⟨fun hdim ↦ ?_, fun hr ↦ ?_⟩, hchar⟩
  · rw [← AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex] at hdim
    obtain ⟨σ, hσ, hcard⟩ :=
      PreAbstractSimplicialComplex.exists_face_card_eq_of_dimension_eq (n := 2) hdim
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ
    have hr1 : 1 ≤ r := by
      by_contra hlt; obtain rfl : r = 0 := by omega
      have := cyclicDigraph_zero_card_le_two hσ; omega
    have hm := card_mul_succ_le_of_mem_cyclicDigraph hr1 hσ (by rw [hcard]; decide)
    have hmul : 3 * (n + 1) ≤ r := by rwa [hcard] at hm
    have hr2 : 2 ≤ r := by omega
    let d : ZMod r := ((n + 1 : ℕ) : ZMod r)
    obtain ⟨u, hu⟩ := (mem_digraphConstraintIndepComplex_iff.mp hσ).1
    have hfull : σ = {u, u + d, u - d} :=
      Finset.eq_of_subset_of_card_le (cyclicDigraph_mem_succ_subset hr2 hσ hu) <|
        hcard ▸ (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hne12 : u + d ≠ u - d := fun heq ↦ by
      have hc : ({u, u + d, u - d} : Finset (ZMod r)).card ≤ 2 := by
        rw [show ({u, u + d, u - d} : Finset (ZMod r)) = {u, u + d} by ext x; simp [heq]]
        exact Finset.card_le_two
      rw [← hfull, hcard] at hc; exact absurd hc (by decide)
    have hb := (mem_digraphConstraintIndepComplex_iff.mp hσ).2
      _ (by rw [hfull]; simp) _ (by rw [hfull]; simp) hne12
    have h3d : ((3 * (n + 1) : ℕ) : ZMod r) = 0 := by
      rcases symmEdist_cyclicDigraph_eq_succ_iff hr2 (u + d) (u - d)
          (eq_succ_of_lt_le_succ hb.1 hb.2) with h1 | h2
      · simpa [d] using show 3 * d = 0 from by
          calc 3 * d = ((u + d) + d) - (u - d) := by ring
            _ = 0 := by rw [← h1, sub_self]
      · exfalso
        have hu' : u - d = u := by calc u - d = (u + d) - d := h2
          _ = u := by ring
        exact zmod_natCast_ne_zero (by omega) (by omega)
          (show d = 0 by rw [show d = u - (u - d) by ring, hu', sub_self])
    exact le_antisymm (Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp h3d)) hmul
  · obtain ⟨hm, hc⟩ := (hchar hr (σ := {0, ((n + 1 : ℕ) : ZMod r),
      2 * ((n + 1 : ℕ) : ZMod r)})).mpr ⟨0, by simp⟩
    refine le_antisymm (dimension_le_two_cyclicDigraph_succ r n) ?_
    have := AbstractSimplicialComplex.le_dimension hm; rwa [hc] at this

end ConstraintIndepComplexes

end Papers.arxiv_2504_15126
