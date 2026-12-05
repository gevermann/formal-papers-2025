module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jizhou Li, Keisuke Fujioka, Akira Shudo,
   "Paperfolding Structures as Templates for Horseshoes in Multidimensional Hénon Maps",
   arXiv:2509.08251 (v1), https://arxiv.org/abs/2509.08251. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08251.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Papers.arxiv_2509_08251.HenonMaps
import Mathlib.Topology.Homotopy.Lifting
import PaperLib.Topology.Covering.Section
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Global Horizontal Slice Continuation and Horizontal/Vertical Slab Theory

This module formalizes the global covering-space continuation of disjoint horizontal slices, the
construction of Hausdorff-continuous horizontal and vertical slabs $H_i$ and $V_i$, and the
counterexample and sharp upper-hemicontinuous/singleton repairs for vertical-slab preimage
intersections from Jizhou Li, Keisuke Fujioka, and Akira Shudo, *Paperfolding Structures as
Templates for Horseshoes in Multidimensional Hénon Maps* (`arXiv:2509.08251v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2509_08251.continuedHorizontalSlice`,
  `Papers.arxiv_2509_08251.exists_continuous_horizontalSlices`: global joint continuity of the
  $N$ horizontal slices $h_i(s)$ and their preimage parameterizations $(\varphi_i, \psi_i)$ via
  invariance of domain, Brouwer perturbation, and covering homotopy lifting.
* `Papers.arxiv_2509_08251.horizontalSlabOfContinuation`,
  `Papers.arxiv_2509_08251.verticalSlabOfContinuation`,
  `Papers.arxiv_2509_08251.isHorizontalSlab_horizontalSlabOfContinuation`,
  `Papers.arxiv_2509_08251.isVerticalSlab_verticalSlabOfContinuation`,
  `Papers.arxiv_2509_08251.pairwise_disjoint_horizontalSlabOfContinuation`,
  `Papers.arxiv_2509_08251.pairwise_disjoint_verticalSlabOfContinuation`: horizontal slabs
  $H_i = \bigcup_{s \in I^s} h_i(s)$ and vertical slabs $V_i = f^{-1}(H_i)$.
* `Papers.arxiv_2509_08251.not_forall_isVerticalSlab_preimage_inter`: counterexample on the
  two-dimensional Hénon horseshoe ($a_0 = 15$, $r = 5$) showing that $f^{-1}(V) \cap V_a$ need not
  have Hausdorff-continuous fibers when $V \cap h_a(s)$ undergoes tangency bifurcation.
* `Papers.arxiv_2509_08251.IsUpperVerticalSlab`,
  `Papers.arxiv_2509_08251.IsVerticalSlab.isUpperVerticalSlab`,
  `Papers.arxiv_2509_08251.isUpperVerticalSlab_preimage_inter`,
  `Papers.arxiv_2509_08251.isVerticalSlab_preimage_inter_of_singleton`: sharp repair via upper
  hemicontinuous vertical slabs and the singleton intersection criterion for full Hausdorff
  continuity.

## Source correspondence

* Horizontal and vertical slabs $H_i$, $V_i$ from disjoint horizontal slices:
  `Paperfolding.tex:204-215`.
* Preimage intersection sub-claim for vertical slabs: `Paperfolding.tex:223-238`.

## Formalization notes

In `Paperfolding.tex:223-225` (`arXiv:2509.08251v1`), the inline sub-lemma asserts that for any
vertical slab $V \subseteq V_i$ and symbol $a$, $f^{-1}(V) \cap V_a$ is again a Hausdorff
continuous vertical slab. Theorem `not_forall_isVerticalSlab_preimage_inter` disproves this under
all standing hypotheses using the classical 2D Hénon horseshoe at $a_0 = 15$; theorems
`isUpperVerticalSlab_preimage_inter` and `isVerticalSlab_preimage_inter_of_singleton` establish
the sharp upper-hemicontinuous and singleton-transversality repairs. See
`Papers/arxiv_2509_08251/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2509_08251

open Function Metric Set Topology

/-! ### Parametrized Horizontal Slices and Global Covering Continuation -/

section SliceAndContinuation

variable {n_u n_s N : ℕ}
  {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
  {I_s : Set (EuclideanSpace ℝ (Fin n_s))}

/-- Horizontal slice $h(s) = \{(u', \psi(u', s)) \mid u' \in I^u\} \subseteq R$ at vertical level
$s \in I^s$ determined by a continuous family $\psi \in C(I^u \times I^s, I^s)$. -/
def continuedHorizontalSlice (ψ : C(I_u × I_s, I_s)) (s : I_s) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  {p ∈ hypercylinder I_u I_s | ∃ hu : p.1 ∈ I_u, p.2 = (ψ (⟨p.1, hu⟩, s)).1}

theorem continuedHorizontalSlice_def (ψ : C(I_u × I_s, I_s)) (s : I_s) :
    continuedHorizontalSlice ψ s =
      {p ∈ hypercylinder I_u I_s | ∃ hu : p.1 ∈ I_u, p.2 = (ψ (⟨p.1, hu⟩, s)).1} := by rfl

@[simp, grind =]
theorem mem_continuedHorizontalSlice_iff {ψ : C(I_u × I_s, I_s)} {s : I_s}
    {p : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    p ∈ continuedHorizontalSlice ψ s ↔
      ∃ hu : p.1 ∈ I_u, p.2 = (ψ (⟨p.1, hu⟩, s)).1 := by
  rw [continuedHorizontalSlice_def, mem_ofPred_eq, mem_hypercylinder_iff]
  exact ⟨fun ⟨_, hu, hp⟩ ↦ ⟨hu, hp⟩, fun ⟨hu, hp⟩ ↦ ⟨⟨hu, hp ▸ (ψ (⟨p.1, hu⟩, s)).2⟩, hu, hp⟩⟩

/-- Every slice `continuedHorizontalSlice ψ s` satisfies `IsHorizontalSlice I_u I_s`. -/
theorem isHorizontalSlice_continuedHorizontalSlice (ψ : C(I_u × I_s, I_s)) (s : I_s) :
    IsHorizontalSlice I_u I_s (continuedHorizontalSlice ψ s) := by
  rw [isHorizontalSlice_iff, continuedHorizontalSlice_def]
  exact ⟨fun u' ↦ ψ (u', s), ψ.continuous.comp (continuous_id.prodMk continuous_const), rfl⟩

private abbrev AmbProd (n_u n_s : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)

private abbrev CoveringTotal (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (I_u : Set (EuclideanSpace ℝ (Fin n_u))) (I_s : Set (EuclideanSpace ℝ (Fin n_s))) : Type :=
  {q : I_u × I_s // f (q.1.1, q.2.1) ∈ hypercylinder I_u I_s}

private def coveringProj (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (q : CoveringTotal f I_u I_s) : I_u × I_s :=
  (⟨(f (q.1.1.1, q.1.2.1)).1, (mem_hypercylinder_iff.mp q.2).1⟩, q.1.2)

@[simp]
private theorem coveringProj_snd (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (q : CoveringTotal f I_u I_s) : (coveringProj f q).2 = q.1.2 := rfl

@[simp]
private theorem coveringProj_fst_val (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (q : CoveringTotal f I_u I_s) : ((coveringProj f q).1 : _) = (f (q.1.1.1, q.1.2.1)).1 := rfl

private theorem continuous_coveringProj (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s) :
    Continuous (coveringProj f (I_u := I_u) (I_s := I_s)) := by
  have hval : Continuous (fun q : CoveringTotal f I_u I_s ↦ (q.1.1.1, q.1.2.1)) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  exact ((continuous_fst.comp (f.continuous.comp hval)).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)

private theorem compactSpace_coveringTotal (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (hIu : IsCompact I_u) (hIs : IsCompact I_s) : CompactSpace (CoveringTotal f I_u I_s) := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs
  have hR_closed : IsClosed (hypercylinder I_u I_s) :=
    hypercylinder_def I_u I_s ▸ hIu.isClosed.prod hIs.isClosed
  have hmap : Continuous (fun q : I_u × I_s ↦ f (q.1.1, q.2.1)) :=
    f.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact isCompact_iff_compactSpace.mp (hR_closed.preimage hmap).isCompact

/-- Pointwise extraction of the $N$ horizontal-disk preimage embeddings $g_j : I^u \to I^u$ at a
fixed vertical parameter $s \in I^s$. -/
private theorem exists_slice_embeddings_at (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (hcross : HasDisjointHorizontalSlices N f I_u I_s) (s : I_s) :
    ∃ (g : Fin N → C(I_u, I_u)) (ψs : Fin N → C(I_u, I_s)),
      (∀ (j : Fin N) (u' : I_u), f ((g j u').1, s.1) = (u'.1, (ψs j u').1)) ∧
      (∀ j : Fin N, Injective (g j)) ∧
      Pairwise (Disjoint on fun j : Fin N ↦ Set.range (g j)) ∧
      {u : I_u | f (u.1, s.1) ∈ hypercylinder I_u I_s} = ⋃ j : Fin N, Set.range (g j) := by
  obtain ⟨h, hslice, hdisj, hunion⟩ := (hasDisjointHorizontalSlices_iff.mp hcross) s.1 s.2
  choose ψ₀ hψ₀_cont hψ₀_eq using fun j : Fin N ↦ isHorizontalSlice_iff.mp (hslice j)
  have hpre (j : Fin N) (u' : I_u) :
      (f.symm (u'.1, (ψ₀ j u').1)).1 ∈ I_u ∧ (f.symm (u'.1, (ψ₀ j u').1)).2 = s.1 := by
    have hmem_hj : (u'.1, (ψ₀ j u').1) ∈ h j := by
      rw [hψ₀_eq j]; exact ⟨mem_hypercylinder_iff.mpr ⟨u'.2, (ψ₀ j u').2⟩, u'.2, rfl⟩
    have hmem_inter : (u'.1, (ψ₀ j u').1) ∈ f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s :=
      hunion ▸ mem_iUnion.mpr ⟨j, hmem_hj⟩
    obtain ⟨w, hw, hfw⟩ := hmem_inter.1
    exact f.symm_apply_eq.mpr hfw.symm ▸ mem_horizontalDisk_iff.mp hw
  let g : Fin N → C(I_u, I_u) := fun j ↦
    ⟨fun u' ↦ ⟨(f.symm (u'.1, (ψ₀ j u').1)).1, (hpre j u').1⟩,
      (continuous_fst.comp (f.symm.continuous.comp
        (continuous_subtype_val.prodMk (continuous_subtype_val.comp (hψ₀_cont j))))).subtype_mk _⟩
  let ψs : Fin N → C(I_u, I_s) := fun j ↦ ⟨ψ₀ j, hψ₀_cont j⟩
  have hfg (j : Fin N) (u' : I_u) : f ((g j u').1, s.1) = (u'.1, (ψs j u').1) := by
    rw [show ((g j u').1, s.1) = f.symm (u'.1, (ψ₀ j u').1) from
      Prod.ext rfl (hpre j u').2.symm, f.apply_symm_apply]; rfl
  have hinj (j : Fin N) : Injective (g j) := fun u₁ u₂ heq ↦ Subtype.ext <| by
    have h1 := congr_arg Prod.fst (hfg j u₁)
    rw [congr_arg Subtype.val heq] at h1
    exact h1.symm.trans (congr_arg Prod.fst (hfg j u₂))
  have hrange_disj : Pairwise (Disjoint on fun j : Fin N ↦ Set.range (g j)) := by
    intro j₁ j₂ hj; refine Set.disjoint_left.mpr ?_
    rintro u ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩
    have h1 : f ((g j₁ u₁).1, s.1) ∈ h j₁ := by
      rw [hfg j₁ u₁, hψ₀_eq j₁]; exact ⟨mem_hypercylinder_iff.mpr ⟨u₁.2, (ψ₀ j₁ u₁).2⟩, u₁.2, rfl⟩
    have h2 : f ((g j₁ u₁).1, s.1) ∈ h j₂ := by
      rw [← hu₂, hfg j₂ u₂, hψ₀_eq j₂]
      exact ⟨mem_hypercylinder_iff.mpr ⟨u₂.2, (ψ₀ j₂ u₂).2⟩, u₂.2, rfl⟩
    exact Set.disjoint_left.mp (hdisj hj) h1 h2
  have hrange_union :
      {u : I_u | f (u.1, s.1) ∈ hypercylinder I_u I_s} = ⋃ j : Fin N, Set.range (g j) := by
    ext u; simp only [mem_ofPred_eq, mem_iUnion, mem_range]; refine ⟨fun hfu ↦ ?_, ?_⟩
    · have hmem : f (u.1, s.1) ∈ f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s :=
        ⟨⟨(u.1, s.1), mem_horizontalDisk_iff.mpr ⟨u.2, rfl⟩, rfl⟩, hfu⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hunion ▸ hmem)
      obtain ⟨_, hu', hs'⟩ := hψ₀_eq j ▸ hj
      let u' : I_u := ⟨(f (u.1, s.1)).1, hu'⟩
      exact ⟨j, u', Subtype.ext (congr_arg Prod.fst
        (f.injective ((hfg j u').trans (Prod.ext rfl hs'.symm))))⟩
    · rintro ⟨j, u', rfl⟩; rw [hfg j u', mem_hypercylinder_iff]; exact ⟨u'.2, (ψs j u').2⟩
  exact ⟨g, ψs, hfg, hinj, hrange_disj, hrange_union⟩

/-- Pairwise disjoint compact subsets of a metric space admit open neighborhoods with pairwise
disjoint closures. -/
private theorem exists_open_disjoint_closures_of_compact {X : Type*} [MetricSpace X]
    {C : Fin N → Set X} (hcomp : ∀ i, IsCompact (C i)) (hdisj : Pairwise (Disjoint on C)) :
    ∃ V : Fin N → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧
      Pairwise (Disjoint on fun i : Fin N ↦ closure (V i)) := by
  classical
  let P := {ij : Fin N × Fin N // ij.1 ≠ ij.2}
  have hsep (ij : P) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ C ij.1.1, ∀ y ∈ C ij.1.2, r < dist x y := by
    obtain ⟨r, hr, hdist⟩ :=
      Metric.exists_pos_forall_lt_edist (hcomp ij.1.1) (hcomp ij.1.2).isClosed (hdisj ij.2)
    refine ⟨(r : ℝ), NNReal.coe_pos.mpr hr, fun x hx y hy ↦ ?_⟩
    have hed := hdist x hx y hy; rw [edist_dist] at hed
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r) |>.mp
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hed)
  choose r hr_pos hr_lt using hsep
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ ij : P, δ ≤ r ij := by
    rcases isEmpty_or_nonempty P with hP | hP
    · exact ⟨1, zero_lt_one, fun ij ↦ isEmptyElim ij⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ ↦ hr_pos ij,
        fun ij ↦ Finset.inf'_le r (Finset.mem_univ ij)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_δ
  let V : Fin N → Set X := fun i ↦ ⋃ x ∈ C i, ball x (δ / 3)
  refine ⟨V, fun _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_ball,
    fun _ x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (by positivity)⟩, ?_⟩
  intro i j hij; refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  obtain ⟨u₁, hu₁V, hzu₁⟩ := Metric.mem_closure_iff.mp hzi (δ / 6) (by positivity)
  obtain ⟨u₂, hu₂V, hzu₂⟩ := Metric.mem_closure_iff.mp hzj (δ / 6) (by positivity)
  obtain ⟨x, hxC, hux⟩ := mem_iUnion₂.mp hu₁V
  obtain ⟨y, hyC, huy⟩ := mem_iUnion₂.mp hu₂V
  have hxy : δ < dist x y := (hδ_le ⟨(i, j), hij⟩).trans_lt (hr_lt ⟨(i, j), hij⟩ x hxC y hyC)
  have htri : dist x y ≤ (dist x u₁ + dist u₁ z) + (dist z u₂ + dist u₂ y) :=
    (dist_triangle x z y).trans (add_le_add (dist_triangle x u₁ z) (dist_triangle z u₂ y))
  have h1 : dist x u₁ < δ / 3 := by simpa [dist_comm] using mem_ball.mp hux
  have h2 : dist u₁ z < δ / 6 := by simpa [dist_comm] using hzu₁
  have h3 : dist u₂ y < δ / 3 := mem_ball.mp huy
  linarith

/-- Invariance-of-domain interior ball lemma on `closedBall 0 (1/2)`. -/
private theorem exists_closedBall_subset_image_half {d : ℕ}
    {h : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hcont : Continuous h) (hinj : Injective h) :
    let z₀ : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall (h z₀) ρ ⊆
      (fun b : closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ↦
        h ⟨b.1, closedBall_subset_closedBall (by norm_num) b.2⟩) '' Set.univ := by
  classical
  intro z₀
  let E := EuclideanSpace ℝ (Fin d)
  let H : E → E := fun y ↦ if hy : y ∈ closedBall (0 : E) 1 then h ⟨y, hy⟩ else 0
  have hH_eq {y : E} (hy : y ∈ closedBall (0 : E) 1) : H y = h ⟨y, hy⟩ := dite_eq_left hy
  let U : Set E := ball (0 : E) (1 / 2)
  have hU_sub1 : U ⊆ closedBall (0 : E) 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hH_cont : ContinuousOn H U := by
    rw [continuousOn_iff_continuous_domRestrict,
      show U.domRestrict H = fun y : U ↦ h ⟨y.1, hU_sub1 y.2⟩ from
        funext fun y ↦ hH_eq (hU_sub1 y.2)]
    exact hcont.comp (continuous_subtype_val.subtype_mk fun y : U ↦ hU_sub1 y.2)
  have hH_inj : InjOn H U := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    rw [hH_eq (hU_sub1 hy₁), hH_eq (hU_sub1 hy₂)] at heq
    exact Subtype.ext_iff.mp (hinj heq)
  have hopen : IsOpen (H '' U) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := E) hH_cont hH_inj rfl
  have hz₀_mem : h z₀ ∈ H '' U :=
    ⟨0, mem_ball_self (by norm_num), hH_eq (mem_closedBall_self zero_le_one)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (h z₀) hz₀_mem
  refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
  obtain ⟨y, hyU, rfl⟩ := hball (closedBall_subset_ball (half_lt_self hε) hw)
  exact ⟨⟨y, ball_subset_closedBall hyU⟩, trivial, (hH_eq (hU_sub1 hyU)).symm⟩

/-- Local sheet structure around a vertical parameter $s_0 \in I^s$ for $N > 0$. -/
private theorem exists_local_sheets_at (hN : 0 < N) (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N f I_u I_s) (s₀ : I_s) :
    ∃ (r : ℝ) (V : Fin N → Set I_u), 0 < r ∧ (∀ i, IsOpen (V i)) ∧
      Pairwise (Disjoint on fun i : Fin N ↦ closure (V i)) ∧
      (∀ q : CoveringTotal f I_u I_s, dist q.1.2 s₀ ≤ r → q.1.1 ∈ ⋃ i : Fin N, V i) ∧
      (∀ (i : Fin N) (y : I_u × I_s), dist y.2 s₀ ≤ r →
        ∃! q : CoveringTotal f I_u I_s, q.1.1 ∈ closure (V i) ∧ coveringProj f q = y) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu.isCompact
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs.isCompact
  have : ConnectedSpace I_u := isConnected_iff_connectedSpace.mp hIu.isConnected
  obtain ⟨e_u⟩ := isTopologicalDisk_iff.mp hIu
  obtain ⟨g₀, ψ₀, hfg₀, hinj₀, hdisj₀, hunion₀⟩ := exists_slice_embeddings_at f hcross s₀
  let C₀ : Fin N → Set I_u := fun i ↦ Set.range (g₀ i)
  obtain ⟨V, hV_open, hV_sub, hV_cl_disj⟩ :=
    exists_open_disjoint_closures_of_compact (fun i ↦ isCompact_range (g₀ i).continuous) hdisj₀
  have hV_disj : Pairwise (Disjoint on V) :=
    fun _ _ hij ↦ (hV_cl_disj hij).mono subset_closure subset_closure
  have hR_closed : IsClosed (hypercylinder I_u I_s) :=
    hypercylinder_def I_u I_s ▸ hIu.isCompact.isClosed.prod hIs.isCompact.isClosed
  have hex_η₁ : ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ q : CoveringTotal f I_u I_s, dist q.1.2 s₀ ≤ η₁ → q.1.1 ∈ ⋃ i : Fin N, V i := by
    let S_bad : Set (I_u × I_s) :=
      {p : I_u × I_s | p.1 ∈ (⋃ i : Fin N, V i)ᶜ ∧ f (p.1.1, p.2.1) ∈ hypercylinder I_u I_s}
    have hS_closed : IsClosed S_bad :=
      ((isOpen_iUnion hV_open).isClosed_compl.preimage continuous_fst).inter
        (hR_closed.preimage (f.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))))
    have hproj_closed : IsClosed (Prod.snd '' S_bad) :=
      (hS_closed.isCompact.image continuous_snd).isClosed
    have hs₀_not : s₀ ∉ Prod.snd '' S_bad := by
      rintro ⟨⟨u, _⟩, ⟨hu_out, hfu⟩, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion₀ ▸ hfu : u ∈ ⋃ i : Fin N, C₀ i)
      exact hu_out (mem_iUnion.mpr ⟨i, hV_sub i hi⟩)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hproj_closed.isOpen_compl s₀ hs₀_not
    refine ⟨δ₁ / 2, half_pos hδ₁, fun q hq ↦ ?_⟩
    by_contra hnot
    exact hball₁ (mem_ball.mpr (hq.trans_lt (half_lt_self hδ₁))) ⟨q.1, ⟨hnot, q.2⟩, rfl⟩
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hex_η₁
  have hg₀_unique (i : Fin N) (u u' : I_u) (hu_cl : u ∈ closure (V i))
      (hfu : f (u.1, s₀.1) ∈ hypercylinder I_u I_s)
      (hfu1 : (f (u.1, s₀.1)).1 = u'.1) : u = g₀ i u' := by
    obtain ⟨k, u'', rfl⟩ := mem_iUnion.mp (hunion₀ ▸ hfu : u ∈ ⋃ k : Fin N, C₀ k)
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hV_cl_disj hne)
        (subset_closure (hV_sub k (mem_range_self u''))) hu_cl
    subst hki
    exact congr_arg (g₀ k) (Subtype.ext ((congr_arg Prod.fst (hfg₀ k u'')).symm.trans hfu1))
  have hex_δ_sheet (i₀ : Fin N) : ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ s : I_s, dist s s₀ ≤ δ₂ →
        ∀ (g : Fin N → C(I_u, I_u)) (ψs : Fin N → C(I_u, I_s)),
          (∀ (j : Fin N) (u' : I_u), f ((g j u').1, s.1) = (u'.1, (ψs j u').1)) →
          Pairwise (Disjoint on fun j : Fin N ↦ Set.range (g j)) →
          ∀ j₁ j₂ : Fin N,
            Set.range (g j₁) ⊆ V i₀ → Set.range (g j₂) ⊆ V i₀ → j₁ = j₂ := by
    let B1 := closedBall (0 : EuclideanSpace ℝ (Fin n_u)) 1
    let B2 := closedBall (0 : EuclideanSpace ℝ (Fin n_u)) (1 / 2)
    let h_map : B1 → EuclideanSpace ℝ (Fin n_u) := fun b ↦ (g₀ i₀ (e_u.symm b)).1
    have hh_cont : Continuous h_map :=
      continuous_subtype_val.comp ((g₀ i₀).continuous.comp e_u.symm.continuous)
    have hh_inj : Injective h_map := fun b₁ b₂ heq ↦
      e_u.symm.injective (hinj₀ i₀ (Subtype.ext heq))
    let z₀ : B1 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := exists_closedBall_subset_image_half hh_cont hh_inj
    let u_star : EuclideanSpace ℝ (Fin n_u) := h_map z₀
    have hu_star_mem : u_star ∈ I_u := (g₀ i₀ (e_u.symm z₀)).2
    let h_half : B2 → EuclideanSpace ℝ (Fin n_u) :=
      fun b ↦ h_map ⟨b.1, closedBall_subset_closedBall (by norm_num) b.2⟩
    have hh_half_cont : Continuous h_half := hh_cont.comp (continuous_subtype_val.subtype_mk _)
    have hh_half_inj : Injective h_half := fun b₁ b₂ heq ↦
      Subtype.ext (congr_arg (Subtype.val : B1 → _) (hh_inj heq))
    have : CompactSpace B2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let Img := Set.range h_half
    let e_h : B2 ≃ₜ Img := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun b ↦ (⟨h_half b, mem_range_self b⟩ : Img))
        ⟨fun b₁ b₂ heq ↦ hh_half_inj (congr_arg (Subtype.val : Img → _) heq),
         fun y ↦ ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩⟩)
      (hh_half_cont.subtype_mk _)
    have hsub_Img : closedBall u_star ρ ⊆ Img := fun w hw ↦ by
      obtain ⟨b, _, rfl⟩ := hρ_ball hw; exact ⟨b, rfl⟩
    let G : closedBall u_star ρ → B2 := fun z ↦ e_h.symm ⟨z.1, hsub_Img z.2⟩
    have hG_cont : Continuous G :=
      e_h.symm.continuous.comp (continuous_subtype_val.subtype_mk fun z ↦ hsub_Img z.2)
    have hhG (z : closedBall u_star ρ) : h_half (G z) = z.1 :=
      Subtype.ext_iff.mp (e_h.apply_symm_apply ⟨z.1, hsub_Img z.2⟩)
    let Bad : Set (I_u × I_u × I_s) :=
      {p : I_u × I_u × I_s |
        p.1 ∈ closure (V i₀) ∧ f (p.1.1, p.2.2.1) ∈ hypercylinder I_u I_s ∧
        (f (p.1.1, p.2.2.1)).1 = p.2.1.1 ∧ ρ ≤ dist p.1.1 (g₀ i₀ p.2.1).1}
    have hBad_closed : IsClosed Bad := by
      have c_u : Continuous (fun p : I_u × I_u × I_s ↦ p.1) := continuous_fst
      have c_u' : Continuous (fun p : I_u × I_u × I_s ↦ p.2.1) := continuous_fst.comp continuous_snd
      have c_s : Continuous (fun p : I_u × I_u × I_s ↦ p.2.2) := continuous_snd.comp continuous_snd
      have c_f : Continuous (fun p : I_u × I_u × I_s ↦ f (p.1.1, p.2.2.1)) :=
        f.continuous.comp ((continuous_subtype_val.comp c_u).prodMk
          (continuous_subtype_val.comp c_s))
      exact (isClosed_closure.preimage c_u).inter ((hR_closed.preimage c_f).inter
        ((isClosed_eq (continuous_fst.comp c_f) (continuous_subtype_val.comp c_u')).inter
          (isClosed_le continuous_const ((continuous_subtype_val.comp c_u).dist
            (continuous_subtype_val.comp ((g₀ i₀).continuous.comp c_u'))))))
    let projS : I_u × I_u × I_s → I_s := fun p ↦ p.2.2
    have hprojS_closed : IsClosed (projS '' Bad) :=
      (hBad_closed.isCompact.image (continuous_snd.comp continuous_snd)).isClosed
    have hs₀_not_Bad : s₀ ∉ projS '' Bad := by
      rintro ⟨⟨u, u', _⟩, ⟨hu_cl, hfu, hfu1, hdist⟩, rfl⟩
      rw [hg₀_unique i₀ u u' hu_cl hfu hfu1, dist_self] at hdist; linarith
    obtain ⟨δ', hδ', hball_Bad⟩ := Metric.isOpen_iff.mp hprojS_closed.isOpen_compl s₀ hs₀_not_Bad
    refine ⟨δ' / 2, half_pos hδ', fun s hs g ψs hfg hdisj_g j₁ j₂ hj₁ hj₂ ↦ ?_⟩
    have hs_not_Bad : s ∉ projS '' Bad :=
      hball_Bad (mem_ball.mpr (hs.trans_lt (half_lt_self hδ')))
    have hhit (j : Fin N) (hj : Set.range (g j) ⊆ V i₀) :
        (⟨u_star, hu_star_mem⟩ : I_u) ∈ Set.range (g j) := by
      let ι : B2 → I_u := fun b ↦ e_u.symm ⟨b.1, closedBall_subset_closedBall (by norm_num) b.2⟩
      have hι_cont : Continuous ι := e_u.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
      have hclose (b : B2) : ‖h_half b - (g j (ι b)).1‖ ≤ ρ := by
        have hnot_mem : (g j (ι b), ι b, s) ∉ Bad := fun hb ↦ hs_not_Bad ⟨_, hb, rfl⟩
        have hcl : g j (ι b) ∈ closure (V i₀) := subset_closure (hj (mem_range_self (ι b)))
        have hfu : f ((g j (ι b)).1, s.1) ∈ hypercylinder I_u I_s := by
          rw [hfg j (ι b), mem_hypercylinder_iff]; exact ⟨(ι b).2, (ψs j (ι b)).2⟩
        have hlt : dist (g j (ι b)).1 (g₀ i₀ (ι b)).1 < ρ := by
          by_contra hge
          exact hnot_mem ⟨hcl, hfu, congr_arg Prod.fst (hfg j (ι b)), not_lt.mp hge⟩
        rw [dist_comm, dist_eq_norm] at hlt; exact le_of_lt hlt
      have hF_mem (z : closedBall u_star ρ) :
          u_star + z.1 - (g j (ι (G z))).1 ∈ closedBall u_star ρ := by
        rw [mem_closedBall, dist_eq_norm, show u_star + z.1 - (g j (ι (G z))).1 - u_star =
          h_half (G z) - (g j (ι (G z))).1 by rw [hhG z]; abel]
        exact hclose (G z)
      let F : C(closedBall u_star ρ, closedBall u_star ρ) :=
        ⟨fun z ↦ ⟨u_star + z.1 - (g j (ι (G z))).1, hF_mem z⟩,
          ((continuous_const.add continuous_subtype_val).sub
            (continuous_subtype_val.comp ((g j).continuous.comp
              (hι_cont.comp hG_cont)))).subtype_mk hF_mem⟩
      obtain ⟨z, hz⟩ := TauCeti.brouwerFixedPoint_closedBall u_star (le_of_lt hρ_pos) F
      have hz_val : u_star + z.1 - (g j (ι (G z))).1 = z.1 := Subtype.ext_iff.mp hz
      refine ⟨ι (G z), Subtype.ext ?_⟩
      calc (g j (ι (G z))).1 = (u_star + z.1) - (u_star + z.1 - (g j (ι (G z))).1) := by abel
        _ = (u_star + z.1) - z.1 := by rw [hz_val]
        _ = u_star := add_sub_cancel_right u_star z.1
    by_contra hne
    exact Set.disjoint_left.mp (hdisj_g hne) (hhit j₁ hj₁) (hhit j₂ hj₂)
  choose δ₂ hδ₂_pos hδ₂ using hex_δ_sheet
  let r : ℝ := min η₁ (Finset.univ.inf' Finset.univ_nonempty δ₂)
  have hr_pos : 0 < r :=
    lt_min hη₁_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ₂_pos i)
  have hr_le_η₁ : r ≤ η₁ := min_le_left _ _
  have hr_le_δ₂ (i : Fin N) : r ≤ δ₂ i :=
    (min_le_right _ _).trans (Finset.inf'_le δ₂ (Finset.mem_univ i))
  refine ⟨r, V, hr_pos, hV_open, hV_cl_disj, fun q hq ↦ hη₁ q (hq.trans hr_le_η₁), ?_⟩
  intro i ⟨u', s⟩ hs
  obtain ⟨g, ψs, hfg, _, hdisj_g, hunion_g⟩ := exists_slice_embeddings_at f hcross s
  have hex_τ (j : Fin N) : ∃ i' : Fin N, Set.range (g j) ⊆ V i' := by
    let u₀ : I_u := g j (Classical.arbitrary I_u)
    have hfu₀ : f (u₀.1, s.1) ∈ hypercylinder I_u I_s := by
      rw [hfg j _, mem_hypercylinder_iff]; exact ⟨(Classical.arbitrary I_u).2, (ψs j _).2⟩
    obtain ⟨i', hi'⟩ := mem_iUnion.mp (hη₁ ⟨(u₀, s), hfu₀⟩ (hs.trans hr_le_η₁))
    let V_other := ⋃ k ∈ ({k : Fin N | k ≠ i'} : Set (Fin N)), V k
    have hsub_union : Set.range (g j) ⊆ V i' ∪ V_other := by
      rintro _ ⟨w, rfl⟩
      have hfu : f ((g j w).1, s.1) ∈ hypercylinder I_u I_s := by
        rw [hfg j w, mem_hypercylinder_iff]; exact ⟨w.2, (ψs j w).2⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hη₁ ⟨(g j w, s), hfu⟩ (hs.trans hr_le_η₁))
      exact if hki : k = i' then Or.inl (hki ▸ hk) else Or.inr (mem_iUnion₂.mpr ⟨k, hki, hk⟩)
    have hdisj_other : Disjoint (V i') V_other := Set.disjoint_left.mpr fun u hui huo ↦ by
      obtain ⟨k, hk_ne, huk⟩ := mem_iUnion₂.mp huo
      exact Set.disjoint_left.mp (hV_disj (Ne.symm hk_ne)) hui huk
    exact ⟨i', (isPreconnected_range (g j).continuous).subset_left_of_subset_union
      (hV_open i') (isOpen_biUnion fun k _ ↦ hV_open k) hdisj_other hsub_union
      ⟨u₀, mem_range_self _, hi'⟩⟩
  choose τ hτ using hex_τ
  have hτ_inj : Injective τ := fun j₁ j₂ heq ↦
    hδ₂ (τ j₁) s (hs.trans (hr_le_δ₂ (τ j₁))) g ψs hfg hdisj_g j₁ j₂ (hτ j₁) (heq ▸ hτ j₂)
  obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hτ_inj i
  have hfu_mem : f ((g j u').1, s.1) ∈ hypercylinder I_u I_s := by
    rw [hfg j u', mem_hypercylinder_iff]; exact ⟨u'.2, (ψs j u').2⟩
  refine ⟨⟨(g j u', s), hfu_mem⟩, ⟨subset_closure (hτ j (mem_range_self u')),
    Prod.ext (Subtype.ext (congr_arg Prod.fst (hfg j u'))) rfl⟩, ?_⟩
  rintro q' ⟨hq'_cl, hq'_proj⟩
  have hs_eq : q'.1.2 = s := congr_arg Prod.snd hq'_proj
  have hfu'_eq : (f (q'.1.1.1, q'.1.2.1)).1 = u'.1 :=
    congr_arg (fun p : I_u × I_s ↦ p.1.1) hq'_proj
  have hq'_in : q'.1.1 ∈ {u : I_u | f (u.1, s.1) ∈ hypercylinder I_u I_s} := by
    change f (q'.1.1.1, s.1) ∈ hypercylinder I_u I_s; rw [← hs_eq]; exact q'.2
  obtain ⟨j', u'', hu''⟩ := mem_iUnion.mp (hunion_g ▸ hq'_in)
  have hj_eq : j' = j := hτ_inj <| by
    by_contra hne
    exact Set.disjoint_left.mp (hV_cl_disj hne) (subset_closure (hτ j' ⟨u'', hu''⟩)) hq'_cl
  subst hj_eq
  have hu''_eq : u'' = u' := Subtype.ext <| by
    have h1 := congr_arg Prod.fst (hfg j' u'')
    rw [hu'', ← hs_eq, hfu'_eq] at h1; exact h1.symm
  subst hu''_eq
  exact Subtype.ext (Prod.ext hu''.symm hs_eq)

/-- For $N > 0$, `coveringProj f` is a covering map onto $I^u \times I^s$. -/
private theorem isCoveringMap_coveringProj (hN : 0 < N) (f : AmbProd n_u n_s ≃ₜ AmbProd n_u n_s)
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N f I_u I_s) :
    IsCoveringMap (coveringProj f (I_u := I_u) (I_s := I_s)) := by
  have : CompactSpace (CoveringTotal f I_u I_s) :=
    compactSpace_coveringTotal f hIu.isCompact hIs.isCompact
  rw [← isLocalHomeomorph_iff_isCoveringMap, isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  let s₀ : I_s := x.1.2
  obtain ⟨r, V, hr_pos, hV_open, hV_cl_disj, hcov_V, hex_uniq⟩ :=
    exists_local_sheets_at hN f hIu hIs hcross s₀
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov_V x (by simp [s₀, hr_pos.le]))
  let K : Set (CoveringTotal f I_u I_s) := {q | dist q.1.2 s₀ ≤ r ∧ q.1.1 ∈ closure (V i)}
  let W_cl : Set (I_u × I_s) := {y | dist y.2 s₀ ≤ r}
  have hK_closed : IsClosed K :=
    (isClosed_le ((continuous_snd.comp continuous_subtype_val).dist continuous_const)
      continuous_const).inter
      (isClosed_closure.preimage (continuous_fst.comp continuous_subtype_val))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  let p_cl : K → W_cl := fun q ↦ ⟨coveringProj f q.1, q.2.1⟩
  have hp_cl_cont : Continuous p_cl :=
    ((continuous_coveringProj f).comp continuous_subtype_val).subtype_mk _
  have hp_cl_bij : Bijective p_cl := ⟨fun q₁ q₂ heq ↦ Subtype.ext
    ((hex_uniq i (coveringProj f q₁.1) q₁.2.1).unique ⟨q₁.2.2, rfl⟩
      ⟨q₂.2.2, (Subtype.ext_iff.mp heq).symm⟩), fun y ↦ by
    obtain ⟨q, ⟨hq_cl, hq_proj⟩, -⟩ := hex_uniq i y.1 y.2
    have hs : q.1.2 = y.1.2 := by simpa only [coveringProj_snd] using congr_arg Prod.snd hq_proj
    exact ⟨⟨q, hs ▸ y.2, hq_cl⟩, Subtype.ext hq_proj⟩⟩
  let e_cl : K ≃ₜ W_cl :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p_cl hp_cl_bij) hp_cl_cont
  let U : Set (CoveringTotal f I_u I_s) := {q | dist q.1.2 s₀ < r ∧ q.1.1 ∈ V i}
  let W_op : Set (I_u × I_s) := {y | dist y.2 s₀ < r}
  have hU_open : IsOpen U :=
    (isOpen_lt ((continuous_snd.comp continuous_subtype_val).dist continuous_const)
      continuous_const).inter ((hV_open i).preimage (continuous_fst.comp continuous_subtype_val))
  have hW_open : IsOpen W_op := isOpen_lt (continuous_snd.dist continuous_const) continuous_const
  have hK_iff (q : K) : q.1 ∈ U ↔ (e_cl q).1 ∈ W_op := by
    change (dist q.1.1.2 s₀ < r ∧ q.1.1.1 ∈ V i) ↔ dist q.1.1.2 s₀ < r
    refine ⟨fun h ↦ h.1, fun hlt ↦ ⟨hlt, ?_⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov_V q.1 (le_of_lt hlt))
    have hji : j = i := by
      by_contra hne; exact Set.disjoint_left.mp (hV_cl_disj hne) (subset_closure hj) q.2.2
    exact hji ▸ hj
  let eU_sub : U ≃ₜ {q : K // q.1 ∈ U} :=
    { toFun := fun u ↦ ⟨⟨u.1, ⟨le_of_lt u.2.1, subset_closure u.2.2⟩⟩, u.2⟩
      invFun := fun q ↦ ⟨q.1.1, q.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hWW : W_op ⊆ W_cl := fun _ (hy : dist _ s₀ < r) ↦ le_of_lt hy
  let eW_sub : {w : W_cl // w.1 ∈ W_op} ≃ₜ W_op :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩, invFun := fun y ↦ ⟨⟨y.1, hWW y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let h_open : U ≃ₜ W_op := (eU_sub.trans (e_cl.subtype hK_iff)).trans eW_sub
  refine ⟨U, hU_open.mem_nhds ⟨by simp [s₀, hr_pos], hxi⟩, ?_⟩
  exact hW_open.isOpenEmbedding_subtypeVal.comp h_open.isOpenEmbedding

/-- **Global horizontal slice continuation**: under `HasDisjointHorizontalSlices N f I_u I_s` on
compact topological disks $I^u$ and $I^s$, there exist globally continuous maps
$\varphi_i \in C(I^u \times I^s, I^u)$ and $\psi_i \in C(I^u \times I^s, I^s)$
($i \in \mathrm{Fin}\,N$) satisfying $f(\varphi_i(u', s), s) = (u', \psi_i(u', s))$ whose slice
graphs decompose $f(d(s)) \cap R$ into $N$ pairwise disjoint horizontal slices at every
$s \in I^s$. -/
theorem exists_continuous_horizontalSlices
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (hcross : HasDisjointHorizontalSlices N f I_u I_s) :
    ∃ (φ : Fin N → C(I_u × I_s, I_u)) (ψ : Fin N → C(I_u × I_s, I_s)),
      (∀ (i : Fin N) (u' : I_u) (s : I_s),
        f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1)) ∧
      (∀ s : I_s,
        (∀ i : Fin N, IsHorizontalSlice I_u I_s (continuedHorizontalSlice (ψ i) s)) ∧
        Pairwise (Disjoint on fun i : Fin N ↦ continuedHorizontalSlice (ψ i) s) ∧
        f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s =
          ⋃ i : Fin N, continuedHorizontalSlice (ψ i) s) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun s ↦ ⟨fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, ?_⟩⟩
    obtain ⟨h₀, _, _, hunion₀⟩ := (hasDisjointHorizontalSlices_iff.mp hcross) s.1 s.2
    rw [hunion₀]; simp
  · obtain ⟨e_u⟩ := isTopologicalDisk_iff.mp hIu
    obtain ⟨e_s⟩ := isTopologicalDisk_iff.mp hIs
    let B_u := closedBall (0 : EuclideanSpace ℝ (Fin n_u)) 1
    let B_s := closedBall (0 : EuclideanSpace ℝ (Fin n_s)) 1
    let e_prod : B_u × B_s ≃ₜ I_u × I_s := e_u.symm.prodCongr e_s.symm
    let b₀ : B_u × B_s := (⟨0, mem_closedBall_self zero_le_one⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    let y₀ : I_u × I_s := e_prod b₀
    have hcov := isCoveringMap_coveringProj hN f hIu hIs hcross
    have hsmul {d : ℕ} (t : unitInterval) (b : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
        (t : ℝ) • b.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_mul t.2.2 (mem_closedBall_zero_iff.mp b.2) (norm_nonneg b.1)
        zero_le_one).trans_eq (one_mul 1)
    let H : C(unitInterval × (B_u × B_s), I_u × I_s) :=
      ⟨fun tb ↦ e_prod (⟨(tb.1 : ℝ) • tb.2.1.1, hsmul tb.1 tb.2.1⟩,
          ⟨(tb.1 : ℝ) • tb.2.2.1, hsmul tb.1 tb.2.2⟩),
        e_prod.continuous.comp
          ((((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
          (((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _))⟩
    obtain ⟨g_base, ψ_base, hfg_base, _, hdisj_base, _⟩ :=
      exists_slice_embeddings_at f hcross y₀.2
    let e₀ : Fin N → CoveringTotal f I_u I_s := fun i ↦ ⟨(g_base i y₀.1, y₀.2), by
      rw [hfg_base i y₀.1, mem_hypercylinder_iff]; exact ⟨y₀.1.2, (ψ_base i y₀.1).2⟩⟩
    have he₀_proj (i : Fin N) : coveringProj f (e₀ i) = y₀ :=
      Prod.ext (Subtype.ext (congr_arg Prod.fst (hfg_base i y₀.1))) rfl
    have he₀_inj : Injective e₀ := fun i₁ i₂ heq ↦ by
      by_contra hne
      have hg_eq : g_base i₁ y₀.1 = g_base i₂ y₀.1 := congr_arg (fun q ↦ q.1.1) heq
      exact Set.disjoint_left.mp (hdisj_base hne)
        (mem_range_self y₀.1) (hg_eq ▸ mem_range_self y₀.1)
    have hH_zero (i : Fin N) (b : B_u × B_s) :
        H (0, b) = coveringProj f (ContinuousMap.const (B_u × B_s) (e₀ i) b) := by
      rw [ContinuousMap.const_apply, he₀_proj i]
      change e_prod (⟨(0 : ℝ) • b.1.1, _⟩, ⟨(0 : ℝ) • b.2.1, _⟩) = e_prod b₀
      exact congr_arg e_prod
        (Prod.ext (Subtype.ext (zero_smul ℝ b.1.1)) (Subtype.ext (zero_smul ℝ b.2.1)))
    let L : Fin N → C(unitInterval × (B_u × B_s), CoveringTotal f I_u I_s) := fun i ↦
      hcov.liftHomotopy H (ContinuousMap.const (B_u × B_s) (e₀ i)) (hH_zero i)
    let e_symm_cm : C(I_u × I_s, B_u × B_s) := ⟨e_prod.symm, e_prod.symm.continuous⟩
    let σ : Fin N → C(I_u × I_s, CoveringTotal f I_u I_s) := fun i ↦
      (L i).comp ((ContinuousMap.const (I_u × I_s) (1 : unitInterval)).prodMk e_symm_cm)
    have hσ_sec (i : Fin N) (y : I_u × I_s) : coveringProj f (σ i y) = y := by
      have hlifts := congr_fun (hcov.liftHomotopy_lifts H
        (ContinuousMap.const (B_u × B_s) (e₀ i)) (hH_zero i)) (1, e_prod.symm y)
      change (coveringProj f ∘ L i) (1, e_prod.symm y) = y; rw [hlifts]
      change e_prod (⟨(1 : ℝ) • (e_prod.symm y).1.1, _⟩, ⟨(1 : ℝ) • (e_prod.symm y).2.1, _⟩) = y
      rw [show (⟨(1 : ℝ) • (e_prod.symm y).1.1, hsmul 1 (e_prod.symm y).1⟩,
          ⟨(1 : ℝ) • (e_prod.symm y).2.1, hsmul 1 (e_prod.symm y).2⟩) = e_prod.symm y from
        Prod.ext (Subtype.ext (one_smul ℝ _)) (Subtype.ext (one_smul ℝ _)),
        e_prod.apply_symm_apply]
    have hσ_y₀ (i : Fin N) : σ i y₀ = e₀ i := by
      have hconst_proj (t t' : unitInterval) :
          coveringProj f (L i (t, b₀)) = coveringProj f (L i (t', b₀)) := by
        have ht := congr_fun (hcov.liftHomotopy_lifts H
          (ContinuousMap.const (B_u × B_s) (e₀ i)) (hH_zero i)) (t, b₀)
        have ht' := congr_fun (hcov.liftHomotopy_lifts H
          (ContinuousMap.const (B_u × B_s) (e₀ i)) (hH_zero i)) (t', b₀)
        change (coveringProj f ∘ L i) (t, b₀) = (coveringProj f ∘ L i) (t', b₀); rw [ht, ht']
        change e_prod (⟨(t : ℝ) • 0, _⟩, ⟨(t : ℝ) • 0, _⟩) =
          e_prod (⟨(t' : ℝ) • 0, _⟩, ⟨(t' : ℝ) • 0, _⟩)
        simp only [smul_zero]
      have h10 : L i (1, b₀) = L i (0, b₀) :=
        hcov.const_of_comp ((L i).continuous.comp (continuous_id.prodMk continuous_const))
          hconst_proj 1 0
      have h0 : L i (0, b₀) = e₀ i :=
        hcov.liftHomotopy_zero H (ContinuousMap.const (B_u × B_s) (e₀ i)) (hH_zero i) b₀
      change L i (1, e_prod.symm (e_prod b₀)) = e₀ i
      rw [e_prod.symm_apply_apply, h10, h0]
    have : PreconnectedSpace I_u :=
      isPreconnected_iff_preconnectedSpace.mp hIu.isConnected.isPreconnected
    have : PreconnectedSpace I_s :=
      isPreconnected_iff_preconnectedSpace.mp hIs.isConnected.isPreconnected
    have hσ_inj_at (y : I_u × I_s) : Injective (fun i : Fin N ↦ σ i y) := fun i₁ i₂ heq ↦ by
      have hfn_eq : (σ i₁ : I_u × I_s → _) = σ i₂ :=
        hcov.eq_of_comp_eq (σ i₁).continuous (σ i₂).continuous
          (funext fun z ↦ (hσ_sec i₁ z).trans (hσ_sec i₂ z).symm) y heq
      exact he₀_inj ((hσ_y₀ i₁).symm.trans ((congr_fun hfn_eq y₀).trans (hσ_y₀ i₂)))
    let φ : Fin N → C(I_u × I_s, I_u) := fun i ↦
      ⟨fun y ↦ (σ i y).1.1, continuous_fst.comp (continuous_subtype_val.comp (σ i).continuous)⟩
    have hσ_snd (i : Fin N) (y : I_u × I_s) : (σ i y).1.2 = y.2 := by
      simpa only [coveringProj_snd] using congr_arg Prod.snd (hσ_sec i y)
    have hfφ_mem (i : Fin N) (y : I_u × I_s) :
        f ((φ i y).1, y.2.1) ∈ hypercylinder I_u I_s := hσ_snd i y ▸ (σ i y).2
    let ψ : Fin N → C(I_u × I_s, I_s) := fun i ↦
      ⟨fun y ↦ ⟨(f ((φ i y).1, y.2.1)).2, (mem_hypercylinder_iff.mp (hfφ_mem i y)).2⟩,
        (continuous_snd.comp (f.continuous.comp
          ((continuous_subtype_val.comp (φ i).continuous).prodMk
            (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩
    have hφψ (i : Fin N) (u' : I_u) (s : I_s) :
        f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1) := by
      refine Prod.ext ?_ rfl
      have h1 : (f (((σ i (u', s)).1.1).1, ((σ i (u', s)).1.2).1)).1 = u'.1 :=
        congr_arg (fun p : I_u × I_s ↦ p.1.1) (hσ_sec i (u', s))
      rwa [hσ_snd i (u', s)] at h1
    refine ⟨φ, ψ, hφψ, fun s ↦ ⟨fun i ↦ isHorizontalSlice_continuedHorizontalSlice (ψ i) s,
      ?_, ?_⟩⟩
    · intro i₁ i₂ hne; refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      obtain ⟨hu₁, hw₁_eq⟩ := mem_continuedHorizontalSlice_iff.mp hw₁
      obtain ⟨_, hw₂_eq⟩ := mem_continuedHorizontalSlice_iff.mp hw₂
      let u' : I_u := ⟨w.1, hu₁⟩
      have hfeq : f ((φ i₁ (u', s)).1, s.1) = f ((φ i₂ (u', s)).1, s.1) := by
        rw [hφψ i₁ u' s, hφψ i₂ u' s, ← hw₁_eq, ← hw₂_eq]
      have hφ_eq : φ i₁ (u', s) = φ i₂ (u', s) :=
        Subtype.ext (congr_arg Prod.fst (f.injective hfeq))
      exact hne (hσ_inj_at (u', s) (Subtype.ext
        (Prod.ext hφ_eq ((hσ_snd i₁ (u', s)).trans (hσ_snd i₂ (u', s)).symm))))
    · ext w
      simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
        mem_iUnion, mem_continuedHorizontalSlice_iff]
      constructor
      · rintro ⟨⟨⟨z1, z2⟩, ⟨hz1, rfl⟩, rfl⟩, hfz1, hfz2⟩
        let u' : I_u := ⟨(f (z1, s.1)).1, hfz1⟩
        let q : CoveringTotal f I_u I_s :=
          ⟨(⟨z1, hz1⟩, s), mem_hypercylinder_iff.mpr ⟨hfz1, hfz2⟩⟩
        obtain ⟨g_s, ψ_s, hfg_s, _, _, hunion_s⟩ := exists_slice_embeddings_at f hcross s
        have hex_j (x : CoveringTotal f I_u I_s) (hx : coveringProj f x = (u', s)) :
            ∃ j : Fin N, x.1.1 = g_s j u' := by
          have hxs : x.1.2 = s := by simpa only [coveringProj_snd] using congr_arg Prod.snd hx
          have hmem : x.1.1 ∈ {u : I_u | f (u.1, s.1) ∈ hypercylinder I_u I_s} := hxs ▸ x.2
          obtain ⟨j, u'', hu''⟩ := mem_iUnion.mp (hunion_s ▸ hmem)
          have hu''_eq : u'' = u' := Subtype.ext <| by
            have h1 := congr_arg Prod.fst (hfg_s j u'')
            have h2 : (f (x.1.1.1, x.1.2.1)).1 = u'.1 :=
              congr_arg (fun p : I_u × I_s ↦ p.1.1) hx
            rw [← hu'', hxs] at h2; exact h1.symm.trans h2
          exact ⟨j, hu''_eq ▸ hu''.symm⟩
        choose idx hidx using fun i : Fin N ↦ hex_j (σ i (u', s)) (hσ_sec i (u', s))
        have hidx_inj : Injective idx := fun i₁ i₂ heq ↦ hσ_inj_at (u', s) <| Subtype.ext <|
          Prod.ext (by rw [hidx i₁, hidx i₂, heq])
            ((hσ_snd i₁ (u', s)).trans (hσ_snd i₂ (u', s)).symm)
        obtain ⟨j₀, hj₀⟩ := hex_j q rfl
        obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hidx_inj j₀
        have hφ_z : (φ i (u', s)).1 = z1 := congr_arg Subtype.val ((hidx i).trans hj₀.symm)
        have h2 := congr_arg Prod.snd (hφψ i u' s); rw [hφ_z] at h2
        exact ⟨i, hfz1, h2⟩
      · rintro ⟨i, hw1, hw2⟩
        let u' : I_u := ⟨w.1, hw1⟩
        refine ⟨⟨((φ i (u', s)).1, s.1), ⟨(φ i (u', s)).2, rfl⟩, ?_⟩, hw1,
          hw2 ▸ (ψ i (u', s)).2⟩
        rw [hφψ i u' s]; exact Prod.ext rfl hw2.symm

end SliceAndContinuation

/-! ### Horizontal Slabs $H_i$ and Vertical Slabs $V_i$ -/

section HorizontalAndVerticalSlabs

variable {n_u n_s N : ℕ}
  {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
  {I_s : Set (EuclideanSpace ℝ (Fin n_s))}

/-- Horizontal slab $H = \bigcup_{s \in I^s} h(s) \subseteq R$ swept out by a continuous
slice-height map $\psi \in C(I^u \times I^s, I^s)$. -/
def horizontalSlabOfContinuation (ψ : C(I_u × I_s, I_s)) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  ⋃ s : I_s, continuedHorizontalSlice ψ s

theorem horizontalSlabOfContinuation_def (ψ : C(I_u × I_s, I_s)) :
    horizontalSlabOfContinuation ψ = ⋃ s : I_s, continuedHorizontalSlice ψ s := by rfl

@[simp, grind =]
theorem mem_horizontalSlabOfContinuation_iff {ψ : C(I_u × I_s, I_s)}
    {p : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    p ∈ horizontalSlabOfContinuation ψ ↔
      ∃ (s : I_s) (hu : p.1 ∈ I_u), p.2 = (ψ (⟨p.1, hu⟩, s)).1 := by
  simp [horizontalSlabOfContinuation_def]

/-- Vertical slab $V = f^{-1}(H)$ defined as the preimage of `horizontalSlabOfContinuation ψ`. -/
def verticalSlabOfContinuation
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : C(I_u × I_s, I_s)) :
    Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) :=
  f ⁻¹' horizontalSlabOfContinuation ψ

theorem verticalSlabOfContinuation_def
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    (ψ : C(I_u × I_s, I_s)) :
    verticalSlabOfContinuation f ψ = f ⁻¹' horizontalSlabOfContinuation ψ := by rfl

@[simp, grind =]
theorem mem_verticalSlabOfContinuation_iff
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {ψ : C(I_u × I_s, I_s)} {q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)} :
    q ∈ verticalSlabOfContinuation f ψ ↔ f q ∈ horizontalSlabOfContinuation ψ := by rfl

private theorem isHausdorffContinuous_range_of_compact {X Y Z : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [CompactSpace X] [CompactSpace Y]
    {g : X × Y → Z} (hg : Continuous g) :
    IsHausdorffContinuous (fun x : X ↦ Set.range fun y : Y ↦ g (x, y)) := by
  rw [isHausdorffContinuous_iff]
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
  intro x ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hle : hausdorffEDist (Set.range fun y : Y ↦ g (x', y))
      (Set.range fun y : Y ↦ g (x, y)) ≤ ENNReal.ofReal (ε / 2) := by
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨g (x, y), mem_range_self y, ?_⟩
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal (hδ ?_).le
      rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    · rintro _ ⟨y, rfl⟩
      refine ⟨g (x', y), mem_range_self y, ?_⟩
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal (hδ ?_).le
      rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle,
    (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle).trans_lt (half_lt_self hε)⟩

/-- Every `horizontalSlabOfContinuation ψ` lies inside `hypercylinder I_u I_s`. -/
theorem horizontalSlabOfContinuation_subset_hypercylinder (ψ : C(I_u × I_s, I_s)) :
    horizontalSlabOfContinuation ψ ⊆ hypercylinder I_u I_s := fun p hp ↦ by
  obtain ⟨s, hu, hp2⟩ := mem_horizontalSlabOfContinuation_iff.mp hp
  exact mem_hypercylinder_iff.mpr ⟨hu, hp2 ▸ (ψ (⟨p.1, hu⟩, s)).2⟩

/-- On compact `I_u` and `I_s`, `horizontalSlabOfContinuation ψ` is compact. -/
theorem isCompact_horizontalSlabOfContinuation
    (hIu : IsCompact I_u) (hIs : IsCompact I_s) (ψ : C(I_u × I_s, I_s)) :
    IsCompact (horizontalSlabOfContinuation ψ) := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs
  rw [show horizontalSlabOfContinuation ψ =
      Set.range (fun us : I_u × I_s ↦ (us.1.1, (ψ us).1)) by
    ext ⟨u, s'⟩; simp only [mem_horizontalSlabOfContinuation_iff, mem_range, Prod.ext_iff]
    exact ⟨fun ⟨s, hu, hs'⟩ ↦ ⟨(⟨u, hu⟩, s), rfl, hs'.symm⟩,
      fun ⟨⟨u₀, s⟩, h1, h2⟩ ↦ ⟨s, h1 ▸ u₀.2, h1 ▸ h2.symm⟩⟩]
  exact isCompact_range ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp ψ.continuous))

/-- Every `horizontalSlabOfContinuation ψ` over compact topological disks satisfies
`IsHorizontalSlab I_u I_s`. -/
theorem isHorizontalSlab_horizontalSlabOfContinuation
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (ψ : C(I_u × I_s, I_s)) : IsHorizontalSlab I_u I_s (horizontalSlabOfContinuation ψ) := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu.isCompact
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs.isCompact
  have : Nonempty I_s := hIs.nonempty.to_subtype
  let Ψ : I_u → Set (EuclideanSpace ℝ (Fin n_s)) := fun u' ↦ Set.range fun s : I_s ↦ (ψ (u', s)).1
  refine isHorizontalSlab_iff.mpr ⟨Ψ, fun u' ↦ ⟨Set.range_nonempty _, ?_, ?_⟩, ?_, ?_⟩
  · rw [show (Subtype.val : I_s → _) ⁻¹' Ψ u' = Set.range fun s : I_s ↦ ψ (u', s) by
      ext s'; simp only [Ψ, mem_preimage, mem_range, Subtype.ext_iff]]
    exact (isCompact_range (ψ.continuous.comp (continuous_const.prodMk continuous_id))).isClosed
  · rintro _ ⟨s, rfl⟩; exact (ψ (u', s)).2
  · exact isHausdorffContinuous_range_of_compact (continuous_subtype_val.comp ψ.continuous)
  · ext p
    simp only [Ψ, mem_horizontalSlabOfContinuation_iff, mem_ofPred_eq, mem_hypercylinder_iff,
      mem_range]
    exact ⟨fun ⟨s, hu, hp2⟩ ↦ ⟨⟨hu, hp2 ▸ (ψ (⟨p.1, hu⟩, s)).2⟩, hu, s, hp2.symm⟩,
      fun ⟨_, hu, s, hp2⟩ ↦ ⟨s, hu, hp2.symm⟩⟩

/-- Preimage of a slice `continuedHorizontalSlice ψ s` under injective $f$. -/
theorem preimage_continuedHorizontalSlice_eq
    {f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    {φ : C(I_u × I_s, I_u)} {ψ : C(I_u × I_s, I_s)}
    (hφψ : ∀ (u' : I_u) (s : I_s), f ((φ (u', s)).1, s.1) = (u'.1, (ψ (u', s)).1)) (s : I_s) :
    f ⁻¹' continuedHorizontalSlice ψ s = Set.range fun u' : I_u ↦ ((φ (u', s)).1, s.1) := by
  ext q; simp only [mem_preimage, mem_continuedHorizontalSlice_iff, mem_range]
  refine ⟨fun ⟨hu', hfq2⟩ ↦ ?_, ?_⟩
  · let u' : I_u := ⟨(f q).1, hu'⟩
    exact ⟨u', f.injective ((hφψ u' s).trans (Prod.ext rfl hfq2.symm))⟩
  · rintro ⟨u', rfl⟩; rw [hφψ u' s]; exact ⟨u'.2, rfl⟩

/-- Under $f(\varphi_i(u', s), s) = (u', \psi_i(u', s))$ and slicewise disjointness, the horizontal
slabs $H_i = \bigcup_{s \in I^s} h_i(s)$ are pairwise disjoint. -/
theorem pairwise_disjoint_horizontalSlabOfContinuation
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    (hdisj : ∀ s : I_s, Pairwise (Disjoint on fun i : Fin N ↦ continuedHorizontalSlice (ψ i) s)) :
    Pairwise (Disjoint on fun i : Fin N ↦ horizontalSlabOfContinuation (ψ i)) := by
  intro i j hij; refine Set.disjoint_left.mpr ?_
  intro p hpi hpj
  dsimp only at hpi hpj
  rw [horizontalSlabOfContinuation_def, mem_iUnion] at hpi hpj
  obtain ⟨s₁, hs₁⟩ := hpi
  obtain ⟨s₂, hs₂⟩ := hpj
  have hpre₁ : f.symm p ∈ f ⁻¹' continuedHorizontalSlice (ψ i) s₁ := by
    rw [mem_preimage, f.apply_symm_apply]; exact hs₁
  have hpre₂ : f.symm p ∈ f ⁻¹' continuedHorizontalSlice (ψ j) s₂ := by
    rw [mem_preimage, f.apply_symm_apply]; exact hs₂
  rw [preimage_continuedHorizontalSlice_eq (hφψ i) s₁] at hpre₁
  rw [preimage_continuedHorizontalSlice_eq (hφψ j) s₂] at hpre₂
  obtain ⟨_, hu₁⟩ := hpre₁
  obtain ⟨_, hu₂⟩ := hpre₂
  have hs_eq : s₁ = s₂ := Subtype.ext (congr_arg Prod.snd (hu₁.trans hu₂.symm))
  subst hs_eq
  exact Set.disjoint_left.mp (hdisj s₁ hij) hs₁ hs₂

/-- Explicit parameterization of the vertical slab $V_i = f^{-1}(H_i)$:
$V_i = \{(\varphi_i(u', s), s) \mid u' \in I^u,\, s \in I^s\} \subseteq R$. -/
theorem verticalSlabOfContinuation_eq_range
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : C(I_u × I_s, I_u)} {ψ : C(I_u × I_s, I_s)}
    (hφψ : ∀ (u' : I_u) (s : I_s), f ((φ (u', s)).1, s.1) = (u'.1, (ψ (u', s)).1)) :
    verticalSlabOfContinuation f ψ = Set.range fun us : I_u × I_s ↦ ((φ us).1, us.2.1) := by
  rw [verticalSlabOfContinuation_def, horizontalSlabOfContinuation_def, preimage_iUnion]
  ext q
  simp only [mem_iUnion, preimage_continuedHorizontalSlice_eq hφψ, mem_range, Prod.exists]
  exact ⟨fun ⟨s, u', h⟩ ↦ ⟨u', s, h⟩, fun ⟨u', s, h⟩ ↦ ⟨s, u', h⟩⟩

/-- Every vertical slab `verticalSlabOfContinuation f ψ` lies inside `hypercylinder I_u I_s`. -/
theorem verticalSlabOfContinuation_subset_hypercylinder
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : C(I_u × I_s, I_u)} {ψ : C(I_u × I_s, I_s)}
    (hφψ : ∀ (u' : I_u) (s : I_s), f ((φ (u', s)).1, s.1) = (u'.1, (ψ (u', s)).1)) :
    verticalSlabOfContinuation f ψ ⊆ hypercylinder I_u I_s := by
  rw [verticalSlabOfContinuation_eq_range f hφψ]
  rintro _ ⟨us, rfl⟩; exact mem_hypercylinder_iff.mpr ⟨(φ us).2, us.2.2⟩

/-- On compact `I_u` and `I_s`, `verticalSlabOfContinuation f ψ` is compact. -/
theorem isCompact_verticalSlabOfContinuation (hIu : IsCompact I_u) (hIs : IsCompact I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : C(I_u × I_s, I_u)} {ψ : C(I_u × I_s, I_s)}
    (hφψ : ∀ (u' : I_u) (s : I_s), f ((φ (u', s)).1, s.1) = (u'.1, (ψ (u', s)).1)) :
    IsCompact (verticalSlabOfContinuation f ψ) := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs
  rw [verticalSlabOfContinuation_eq_range f hφψ]
  exact isCompact_range ((continuous_subtype_val.comp φ.continuous).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- Every `verticalSlabOfContinuation f ψ` over compact topological disks satisfies
`IsVerticalSlab I_u I_s`. -/
theorem isVerticalSlab_verticalSlabOfContinuation
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : C(I_u × I_s, I_u)} {ψ : C(I_u × I_s, I_s)}
    (hφψ : ∀ (u' : I_u) (s : I_s), f ((φ (u', s)).1, s.1) = (u'.1, (ψ (u', s)).1)) :
    IsVerticalSlab I_u I_s (verticalSlabOfContinuation f ψ) := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu.isCompact
  have : CompactSpace I_s := isCompact_iff_compactSpace.mp hIs.isCompact
  have : Nonempty I_u := hIu.nonempty.to_subtype
  rw [isVerticalSlab_iff]
  let Φ : I_s → Set (EuclideanSpace ℝ (Fin n_u)) :=
    fun s ↦ Set.range fun u' : I_u ↦ (φ (u', s)).1
  refine ⟨Φ, fun s ↦ ⟨Set.range_nonempty _, ?_, ?_⟩, ?_, ?_⟩
  · have hpre : (Subtype.val : I_u → _) ⁻¹' Φ s = Set.range fun u' : I_u ↦ φ (u', s) := by
      ext u; simp only [Φ, mem_preimage, mem_range, Subtype.ext_iff]
    rw [hpre]
    exact (isCompact_range (φ.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  · rintro _ ⟨u', rfl⟩; exact (φ (u', s)).2
  · exact isHausdorffContinuous_range_of_compact
      (continuous_subtype_val.comp (φ.continuous.comp continuous_swap))
  · rw [verticalSlabOfContinuation_eq_range f hφψ]
    ext ⟨u, s⟩
    simp only [Φ, mem_range, Prod.exists, Prod.ext_iff, mem_ofPred_eq, mem_hypercylinder_iff]
    exact ⟨fun ⟨u', s₀, h1, h2⟩ ↦ ⟨⟨h1 ▸ (φ (u', s₀)).2, h2 ▸ s₀.2⟩, h2 ▸ s₀.2, u',
        by subst h2; exact h1⟩,
      fun ⟨_, hs, u', hu'⟩ ↦ ⟨u', ⟨s, hs⟩, hu', rfl⟩⟩

/-- The vertical slabs $V_i = f^{-1}(H_i)$ are pairwise disjoint whenever $H_i$ are pairwise
disjoint. -/
theorem pairwise_disjoint_verticalSlabOfContinuation
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) →
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {ψ : Fin N → C(I_u × I_s, I_s)}
    (hdisjH : Pairwise (Disjoint on fun i : Fin N ↦ horizontalSlabOfContinuation (ψ i))) :
    Pairwise (Disjoint on fun i : Fin N ↦ verticalSlabOfContinuation f (ψ i)) :=
  fun _ _ hij ↦ (hdisjH hij).preimage f

/-- Under the slice decomposition $f(d(s)) \cap R = \bigcup_i h_i(s)$, the union of the vertical
slabs $V_i = f^{-1}(H_i)$ equals $R \cap f^{-1}(R)$. -/
theorem iUnion_verticalSlabOfContinuation_eq
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ : Fin N → C(I_u × I_s, I_u)} {ψ : Fin N → C(I_u × I_s, I_s)}
    (hφψ : ∀ (i : Fin N) (u' : I_u) (s : I_s),
      f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1))
    (hunion : ∀ s : I_s,
      f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s =
        ⋃ i : Fin N, continuedHorizontalSlice (ψ i) s) :
    (⋃ i : Fin N, verticalSlabOfContinuation f (ψ i)) =
      hypercylinder I_u I_s ∩ f ⁻¹' hypercylinder I_u I_s := by
  ext q; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨i, hqi⟩ ↦ ⟨verticalSlabOfContinuation_subset_hypercylinder f (hφψ i) hqi,
    horizontalSlabOfContinuation_subset_hypercylinder (ψ i) hqi⟩, fun ⟨hqR, hfqR⟩ ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ := mem_hypercylinder_iff.mp hqR
  let s : I_s := ⟨q.2, hq2⟩
  have hfq_mem : f q ∈ f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s :=
    ⟨⟨q, mem_horizontalDisk_iff.mpr ⟨hq1, rfl⟩, rfl⟩, hfqR⟩
  rw [hunion s, mem_iUnion] at hfq_mem
  obtain ⟨i, hi⟩ := hfq_mem
  exact ⟨i, mem_iUnion.mpr ⟨s, hi⟩⟩

end HorizontalAndVerticalSlabs

/-! ### Counterexample to Hausdorff Continuity of Vertical-Slab Preimage Intersections -/

section PreimageCounterexample

private noncomputable def ceClamp (s : ℝ) : ℝ := max (7 / 2 : ℝ) (min (18 / 5 : ℝ) s)

private noncomputable def ceCurve (s : ℝ) : ℝ := (65 / 4 : ℝ) - ceClamp s ^ 2

private theorem ceClamp_bounds (s : ℝ) : (7 / 2 : ℝ) ≤ ceClamp s ∧ ceClamp s ≤ (18 / 5 : ℝ) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem ceCurve_bounds (s : ℝ) : (329 / 100 : ℝ) ≤ ceCurve s ∧ ceCurve s ≤ 4 := by
  obtain ⟨h1, h2⟩ := ceClamp_bounds s
  refine ⟨?_, ?_⟩ <;> dsimp only [ceCurve] <;> nlinarith

private theorem ceCurve_henon_bound {s : ℝ} (hs : |s| ≤ 5) :
    |15 - ceCurve s ^ 2 - s| ≤ 5 := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  by_cases hle1 : s ≤ (7 / 2 : ℝ)
  · have hc : ceClamp s = (7 / 2 : ℝ) := by
      dsimp only [ceClamp]; rw [min_eq_right (hle1.trans (by norm_num)), max_eq_left hle1]
    have hφ : ceCurve s = 4 := by dsimp only [ceCurve]; rw [hc]; norm_num
    rw [hφ, abs_le]; constructor <;> linarith
  · push Not at hle1
    by_cases hle2 : s ≤ (18 / 5 : ℝ)
    · obtain ⟨hφ1, hφ2⟩ := ceCurve_bounds s; rw [abs_le]; constructor <;> nlinarith
    · push Not at hle2
      have hc : ceClamp s = (18 / 5 : ℝ) := by
        dsimp only [ceClamp]; rw [min_eq_left hle2.le, max_eq_right (by norm_num)]
      have hφ : ceCurve s = (329 / 100 : ℝ) := by dsimp only [ceCurve]; rw [hc]; norm_num
      rw [hφ, abs_le]; constructor <;> norm_num <;> linarith

private theorem dist_vec1 (x y : ℝ) : dist (vec1 x) (vec1 y) = |x - y| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_sq_eq_abs (x - y)

/-- **Counterexample to Hausdorff continuity of $f^{-1}(V) \cap V_a$**: on the classical
two-dimensional Hénon horseshoe $f(x, z) = (15 - x^2 - z, x)$ over $R = [-5, 5] \times [-5, 5]$,
the disks $I^u = I^s = [-5, 5]$ satisfy `IsTopologicalDisk` and $f$ satisfies
`HasDisjointHorizontalSlices 2 f I_u I_s`, yet for every global slice continuation $(\varphi, \psi)$
there exist indices $i, a \in \mathrm{Fin}\,2$ and a vertical slab $V \subseteq V_i$ such that
$f^{-1}(V) \cap V_a$ fails `IsVerticalSlab`. -/
theorem not_forall_isVerticalSlab_preimage_inter :
    ∃ (f : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₜ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (I_u I_s : Set (EuclideanSpace ℝ (Fin 1))),
      IsTopologicalDisk 1 I_u ∧ IsTopologicalDisk 1 I_s ∧
      HasDisjointHorizontalSlices 2 f I_u I_s ∧
      ∀ (φ : Fin 2 → C(I_u × I_s, I_u)) (ψ : Fin 2 → C(I_u × I_s, I_s)),
        (∀ (i : Fin 2) (u' : I_u) (s : I_s),
          f ((φ i (u', s)).1, s.1) = (u'.1, (ψ i (u', s)).1)) →
        (∀ s : I_s,
          f '' horizontalDisk I_u s.1 ∩ hypercylinder I_u I_s =
            ⋃ i : Fin 2, continuedHorizontalSlice (ψ i) s) →
        ∃ (i a : Fin 2) (V : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
          V ⊆ verticalSlabOfContinuation f (ψ i) ∧
          IsVerticalSlab I_u I_s V ∧
          ¬ IsVerticalSlab I_u I_s
              (f ⁻¹' V ∩ verticalSlabOfContinuation f (ψ a)) := by
  let f : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₜ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    split2_1_1.symm.trans ((henon2DHomeomorph 15).trans split2_1_1)
  let I_u : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 5
  let I_s : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 5
  have hIu : IsTopologicalDisk 1 I_u := isTopologicalDisk_hypercube (by norm_num)
  have hIs : IsTopologicalDisk 1 I_s := isTopologicalDisk_hypercube (by norm_num)
  have hf_eval (u s : EuclideanSpace ℝ (Fin 1)) :
      f (u, s) = (vec1 (15 - u 0 ^ 2 - s 0), u) := by
    change split2_1_1 (henon2DHomeomorph 15 (split2_1_1.symm (u, s))) = _
    rw [split2_1_1_symm_apply, coe_henon2DHomeomorph, henon2D_apply, split2_1_1_apply,
      vec2_zero, vec2_one, vec1_eta]
  have hmem_cube {p : EuclideanSpace ℝ (Fin 1)} : p ∈ hypercube 1 5 ↔ |p 0| ≤ 5 := by
    rw [mem_hypercube_iff]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  have hrad {x z : ℝ} (hx : |x| ≤ 5) (hz : |z| ≤ 5) :
      5 ≤ 15 - x - z ∧ 15 - x - z ≤ 25 := by
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx; obtain ⟨hz1, hz2⟩ := abs_le.mp hz
    constructor <;> linarith
  have hcross : HasDisjointHorizontalSlices 2 f I_u I_s := by
    rw [hasDisjointHorizontalSlices_iff]
    intro s hs
    have hs5 : |s 0| ≤ 5 := hmem_cube.mp hs
    let br0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u' ↦ vec1 (Real.sqrt (15 - u' 0 - s 0))
    let br1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u' ↦ vec1 (-Real.sqrt (15 - u' 0 - s 0))
    let h : Fin 2 → Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      ![horizontalSliceGraph I_u br0, horizontalSliceGraph I_u br1]
    have hc_rad : Continuous (fun u' : EuclideanSpace ℝ (Fin 1) ↦ 15 - u' 0 - s 0) :=
      (continuous_const.sub (continuous_coord (d := 1) 0)).sub continuous_const
    have hbr0_cont : Continuous br0 := continuous_vec1 (Real.continuous_sqrt.comp hc_rad)
    have hbr1_cont : Continuous br1 := continuous_vec1 (Real.continuous_sqrt.comp hc_rad).neg
    have hsqrt_le5 {u' : EuclideanSpace ℝ (Fin 1)} (hu' : u' ∈ I_u) :
        Real.sqrt (15 - u' 0 - s 0) ≤ 5 := by
      have h25 := (hrad (hmem_cube.mp hu') hs5).2
      calc Real.sqrt (15 - u' 0 - s 0)
          ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 5 := Real.sqrt_sq (by norm_num)
    have hbr0_maps : MapsTo br0 I_u I_s := fun u' hu' ↦ by
      rw [hmem_cube]
      simp only [br0, vec1_zero, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_le5 hu'
    have hbr1_maps : MapsTo br1 I_u I_s := fun u' hu' ↦ by
      rw [hmem_cube]
      simp only [br1, vec1_zero, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt_le5 hu'
    refine ⟨h, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact isHorizontalSlice_horizontalSliceGraph hbr0_cont.continuousOn hbr0_maps
      · exact isHorizontalSlice_horizontalSliceGraph hbr1_cont.continuousOn hbr1_maps
    · intro i j hij; refine Set.disjoint_left.mpr ?_
      intro w hwi hwj; fin_cases i <;> fin_cases j
      · exact hij rfl
      · obtain ⟨hu', hw0⟩ := mem_horizontalSliceGraph_iff.mp hwi
        obtain ⟨_, hw1⟩ := mem_horizontalSliceGraph_iff.mp hwj
        have hpos : 0 < Real.sqrt (15 - w.1 0 - s 0) :=
          Real.sqrt_pos.mpr (by linarith [(hrad (hmem_cube.mp hu') hs5).1])
        have heq := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hw0.symm.trans hw1)
        simp only [br0, br1, vec1_zero] at heq; linarith
      · obtain ⟨hu', hw1⟩ := mem_horizontalSliceGraph_iff.mp hwi
        obtain ⟨_, hw0⟩ := mem_horizontalSliceGraph_iff.mp hwj
        have hpos : 0 < Real.sqrt (15 - w.1 0 - s 0) :=
          Real.sqrt_pos.mpr (by linarith [(hrad (hmem_cube.mp hu') hs5).1])
        have heq := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hw1.symm.trans hw0)
        simp only [br0, br1, vec1_zero] at heq; linarith
      · exact hij rfl
    · ext ⟨u', s'⟩
      simp only [mem_inter_iff, mem_image, mem_horizontalDisk_iff, mem_hypercylinder_iff,
        mem_iUnion, Fin.exists_fin_two, h, Matrix.cons_val_zero, Matrix.cons_val_one,
        mem_horizontalSliceGraph_iff]
      constructor
      · rintro ⟨⟨⟨u, s_in⟩, ⟨hu, hs_eq⟩, hfeq⟩, hu', _⟩
        dsimp only at hs_eq; rw [hs_eq, hf_eval] at hfeq
        have hu_eq : u = s' := (Prod.mk.inj hfeq).2; subst hu_eq
        have hsq : u 0 ^ 2 = 15 - u' 0 - s 0 := by
          have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (Prod.mk.inj hfeq).1
          simp only [vec1_zero] at h1; linarith
        have habs : |u 0| = Real.sqrt (15 - u' 0 - s 0) := by
          rw [← hsq, Real.sqrt_sq_eq_abs]
        rcases le_or_gt 0 (u 0) with hnn | hneg
        · left; refine ⟨hu', ext_fin1 ?_⟩
          have hu_val : u 0 = Real.sqrt (15 - u' 0 - s 0) := by
            rwa [abs_of_nonneg hnn] at habs
          simp [br0, hu_val]
        · right; refine ⟨hu', ext_fin1 ?_⟩
          have hu_val : u 0 = -Real.sqrt (15 - u' 0 - s 0) := by
            rw [abs_of_neg hneg] at habs; linarith
          simp [br1, hu_val]
      · rintro (⟨hu', rfl⟩ | ⟨hu', rfl⟩)
        · have hpos : 0 ≤ 15 - u' 0 - s 0 := by linarith [(hrad (hmem_cube.mp hu') hs5).1]
          refine ⟨⟨(br0 u', s), ⟨hbr0_maps hu', rfl⟩, ?_⟩, hu', hbr0_maps hu'⟩
          rw [hf_eval]; refine Prod.ext (ext_fin1 ?_) rfl
          simp only [br0, vec1_zero, Real.sq_sqrt hpos]; ring
        · have hpos : 0 ≤ 15 - u' 0 - s 0 := by linarith [(hrad (hmem_cube.mp hu') hs5).1]
          refine ⟨⟨(br1 u', s), ⟨hbr1_maps hu', rfl⟩, ?_⟩, hu', hbr1_maps hu'⟩
          rw [hf_eval]; refine Prod.ext (ext_fin1 ?_) rfl
          simp only [br1, vec1_zero, even_two.neg_pow, Real.sq_sqrt hpos]; ring
  refine ⟨f, I_u, I_s, hIu, hIs, hcross, fun φ ψ hφψ hunion ↦ ?_⟩
  let z0 : I_u := ⟨0, hmem_cube.mpr (by simp)⟩
  let s0 : I_s := ⟨0, hmem_cube.mpr (by simp)⟩
  have h15_mem : (vec1 0, vec1 (Real.sqrt 15)) ∈
      f '' horizontalDisk I_u s0.1 ∩ hypercylinder I_u I_s := by
    have hsqrt15 : |Real.sqrt 15| ≤ 5 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt 15 ≤ Real.sqrt (5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 5 := Real.sqrt_sq (by norm_num)
    rw [mem_inter_iff, mem_image, mem_hypercylinder_iff]
    refine ⟨⟨(vec1 (Real.sqrt 15), 0), mem_horizontalDisk_iff.mpr
      ⟨hmem_cube.mpr (by simpa using hsqrt15), rfl⟩, ?_⟩,
      hmem_cube.mpr (by simp), hmem_cube.mpr (by simpa using hsqrt15)⟩
    rw [hf_eval]; refine Prod.ext (ext_fin1 ?_) rfl
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  rw [hunion s0, mem_iUnion] at h15_mem
  obtain ⟨i_pos, hi_pos0⟩ := h15_mem
  obtain ⟨hu_z0, hψ_z0⟩ := mem_continuedHorizontalSlice_iff.mp hi_pos0
  have hz0_eq : (⟨vec1 0, hu_z0⟩ : I_u) = z0 := Subtype.ext (ext_fin1 (by simp [z0]))
  rw [hz0_eq] at hψ_z0
  have hψ_sq (u' : I_u) (s : I_s) :
      (ψ i_pos (u', s)).1 0 ^ 2 = 15 - u'.1 0 - s.1 0 ∧
      (φ i_pos (u', s)).1 = (ψ i_pos (u', s)).1 := by
    have hfeq := hφψ i_pos u' s; rw [hf_eval] at hfeq
    have hφ_eq : (φ i_pos (u', s)).1 = (ψ i_pos (u', s)).1 := (Prod.mk.inj hfeq).2
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (Prod.mk.inj hfeq).1
    simp only [vec1_zero] at h1; rw [hφ_eq] at h1; exact ⟨by linarith, hφ_eq⟩
  have hψ_pos (u' : I_u) (s : I_s) : 0 < (ψ i_pos (u', s)).1 0 := by
    have : PreconnectedSpace I_u := isPreconnected_iff_preconnectedSpace.mp
      hIu.isConnected.isPreconnected
    have : PreconnectedSpace I_s := isPreconnected_iff_preconnectedSpace.mp
      hIs.isConnected.isPreconnected
    let g_sign : I_u × I_s → ℝ := fun us ↦ (ψ i_pos us).1 0
    have hg_cont : Continuous g_sign :=
      (continuous_coord 0).comp (continuous_subtype_val.comp (ψ i_pos).continuous)
    have hsub : (Set.univ : Set (I_u × I_s)) ⊆ g_sign ⁻¹' Ioi 0 ∪ g_sign ⁻¹' Iio 0 := by
      intro ⟨u₁, s₁⟩ _
      have hsq := (hψ_sq u₁ s₁).1
      have h5 := (hrad (hmem_cube.mp u₁.2) (hmem_cube.mp s₁.2)).1
      have hne : g_sign (u₁, s₁) ≠ 0 := fun hz ↦ by
        change (ψ i_pos (u₁, s₁)).1 0 = 0 at hz; nlinarith
      exact (lt_or_gt_of_ne hne).symm
    have h0_pos : (z0, s0) ∈ g_sign ⁻¹' Ioi 0 := by
      change 0 < (ψ i_pos (z0, s0)).1 0
      rw [← hψ_z0, vec1_zero]; exact Real.sqrt_pos.mpr (by norm_num)
    have hdisj_sign : Disjoint (g_sign ⁻¹' Ioi 0) (g_sign ⁻¹' Iio 0) :=
      Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2
    exact isPreconnected_univ.subset_left_of_subset_union
      (isOpen_Ioi.preimage hg_cont) (isOpen_Iio.preimage hg_cont)
      hdisj_sign hsub ⟨(z0, s0), trivial, h0_pos⟩ (mem_univ (u', s))
  have hmem_Vpos {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)} :
      p ∈ verticalSlabOfContinuation f (ψ i_pos) ↔
        |p.2 0| ≤ 5 ∧ 0 < p.1 0 ∧ |15 - p.1 0 ^ 2 - p.2 0| ≤ 5 := by
    rw [verticalSlabOfContinuation_eq_range f (hφψ i_pos)]
    simp only [mem_range, Prod.exists, Prod.ext_iff]
    constructor
    · rintro ⟨u', s, hp1, hp2⟩; rw [← hp1, ← hp2]
      refine ⟨hmem_cube.mp s.2, (hψ_sq u' s).2 ▸ hψ_pos u' s, ?_⟩
      rw [(hψ_sq u' s).2, (hψ_sq u' s).1]
      have heq : 15 - (15 - u'.1 0 - s.1 0) - s.1 0 = u'.1 0 := by ring
      rw [heq]; exact hmem_cube.mp u'.2
    · rintro ⟨hs5, hp1_pos, himg5⟩
      let u' : I_u := ⟨vec1 (15 - p.1 0 ^ 2 - p.2 0), hmem_cube.mpr (by simpa using himg5)⟩
      let s : I_s := ⟨p.2, hmem_cube.mpr hs5⟩
      refine ⟨u', s, ?_, rfl⟩
      rw [(hψ_sq u' s).2]; apply ext_fin1
      have hsq := (hψ_sq u' s).1; simp only [u', s, vec1_zero] at hsq
      have hψ_p := hψ_pos u' s; nlinarith
  let V : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    {p ∈ hypercylinder I_u I_s | p.1 0 = ceCurve (p.2 0)}
  have hce_cont : Continuous ceCurve := by
    change Continuous (fun s : ℝ ↦ (65 / 4 : ℝ) - max (7 / 2 : ℝ) (min (18 / 5 : ℝ) s) ^ 2)
    fun_prop
  have hV_sub : V ⊆ verticalSlabOfContinuation f (ψ i_pos) := by
    rintro ⟨u, s⟩ ⟨hmemR, hu_eq⟩
    have hs5 : |s 0| ≤ 5 := hmem_cube.mp (mem_hypercylinder_iff.mp hmemR).2
    rw [hmem_Vpos]; dsimp only at hu_eq ⊢
    obtain ⟨hφ_low, _⟩ := ceCurve_bounds (s 0)
    exact ⟨hs5, by linarith, hu_eq ▸ ceCurve_henon_bound hs5⟩
  have hV_slab : IsVerticalSlab I_u I_s V := by
    rw [isVerticalSlab_iff]
    let Φ_V : I_s → Set (EuclideanSpace ℝ (Fin 1)) := fun s ↦ {vec1 (ceCurve (s.1 0))}
    have hγ_cont : Continuous (fun s : I_s ↦ vec1 (ceCurve (s.1 0))) :=
      continuous_vec1 (hce_cont.comp ((continuous_coord 0).comp continuous_subtype_val))
    have hγ_mem (s : I_s) : vec1 (ceCurve (s.1 0)) ∈ I_u := by
      rw [hmem_cube, vec1_zero, abs_le]
      obtain ⟨h1, h2⟩ := ceCurve_bounds (s.1 0); exact ⟨by linarith, by linarith⟩
    refine ⟨Φ_V, fun s ↦ ⟨singleton_nonempty _, ?_, singleton_subset_iff.mpr (hγ_mem s)⟩, ?_, ?_⟩
    · have hpre : (Subtype.val : I_u → _) ⁻¹' Φ_V s = {⟨vec1 (ceCurve (s.1 0)), hγ_mem s⟩} := by
        ext u; simp [Φ_V, Subtype.ext_iff]
      rw [hpre]; exact isClosed_singleton
    · rw [isHausdorffContinuous_iff]
      intro s ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
      exact ⟨δ, hδ_pos, fun s' hs' ↦ ⟨by simp [Φ_V, hausdorffEDist_singleton, edist_ne_top],
        by simpa only [Φ_V, hausdorffDist_singleton] using hδ hs'⟩⟩
    · ext ⟨u, s⟩; simp only [V, Φ_V, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨hR, hu⟩ ↦ ⟨hR, (mem_hypercylinder_iff.mp hR).2, ext_fin1 (by simp [hu])⟩,
        fun ⟨hR, _, hu⟩ ↦ ⟨hR, by rw [hu, vec1_zero]⟩⟩
  refine ⟨i_pos, i_pos, V, hV_sub, hV_slab, ?_⟩
  intro hbad
  obtain ⟨Φ, hΦ_props, hΦ_cont, hΦ_eq⟩ := isVerticalSlab_iff.mp hbad
  have hmem_Φ (s : I_s) (u : EuclideanSpace ℝ (Fin 1)) :
      u ∈ Φ s ↔ (u, s.1) ∈ f ⁻¹' V ∩ verticalSlabOfContinuation f (ψ i_pos) := by
    rw [hΦ_eq]; simp only [mem_ofPred_eq, mem_hypercylinder_iff]
    exact ⟨fun hu ↦ ⟨⟨(hΦ_props s).2.2 hu, s.2⟩, s.2, hu⟩, fun ⟨_, _, hu⟩ ↦ hu⟩
  let s_crit : I_s := ⟨vec1 (-5 / 4 : ℝ), hmem_cube.mpr (by norm_num [vec1_zero])⟩
  let u_crit : EuclideanSpace ℝ (Fin 1) := vec1 (18 / 5 : ℝ)
  have hu_crit_mem : u_crit ∈ Φ s_crit := by
    rw [hmem_Φ]; refine ⟨?_, ?_⟩
    · change f (u_crit, s_crit.1) ∈ V; rw [hf_eval]
      have hval : 15 - u_crit 0 ^ 2 - s_crit.1 0 = (329 / 100 : ℝ) := by
        simp only [u_crit, s_crit, vec1_zero]; norm_num
      have hce_val : ceCurve (u_crit 0) = (329 / 100 : ℝ) := by
        simp only [u_crit, vec1_zero, ceCurve, ceClamp]
        rw [min_self, max_eq_right (by norm_num)]; norm_num
      refine ⟨mem_hypercylinder_iff.mpr ⟨?_, ?_⟩, by simp [hval, hce_val]⟩
      · rw [hmem_cube, vec1_zero, hval]; norm_num
      · rw [hmem_cube]; simp only [u_crit, vec1_zero]; norm_num
    · rw [hmem_Vpos]; simp only [u_crit, s_crit, vec1_zero]; norm_num
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    isHausdorffContinuous_iff.mp hΦ_cont s_crit (1 / 20 : ℝ) (by norm_num)
  let step : ℝ := min (δ / 2) (1 / 2)
  have hstep_pos : 0 < step := lt_min (half_pos hδ_pos) (by norm_num)
  have hstep_le : step ≤ (1 / 2 : ℝ) := min_le_right _ _
  let z_pert : ℝ := (-5 / 4 : ℝ) + step
  have hz_pert5 : |z_pert| ≤ 5 := by
    rw [abs_le]; dsimp only [z_pert]; constructor <;> linarith
  let s_pert : I_s := ⟨vec1 z_pert, hmem_cube.mpr (by simpa using hz_pert5)⟩
  have hdist_s : dist s_pert s_crit < δ := by
    change dist (vec1 z_pert) (vec1 (-5 / 4 : ℝ)) < δ; rw [dist_vec1]
    have hdiff : z_pert - (-5 / 4 : ℝ) = step := by dsimp only [z_pert]; ring
    rw [hdiff, abs_of_pos hstep_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  obtain ⟨u, hu_pert, hdist_u⟩ := exists_dist_lt_of_hausdorffDist_lt' hu_crit_mem
    (hδ s_pert hdist_s).2 (hδ s_pert hdist_s).1
  have hu_close : |u 0 - (18 / 5 : ℝ)| < (1 / 20 : ℝ) := by
    have heq : u = vec1 (u 0) := (vec1_eta u).symm
    rw [heq, dist_vec1] at hdist_u; exact hdist_u
  have hu_gt : (7 / 2 : ℝ) < u 0 := by linarith [(abs_lt.mp hu_close).1]
  have hf_pert : f (u, s_pert.1) ∈ V := ((hmem_Φ s_pert u).mp hu_pert).1
  rw [hf_eval] at hf_pert
  have hcurve_eq : 15 - u 0 ^ 2 - z_pert = ceCurve (u 0) := by
    simpa [s_pert] using hf_pert.2
  have hc_le_u : ceClamp (u 0) ≤ u 0 := max_le hu_gt.le (min_le_right _ _)
  have hc_pos : 0 < ceClamp (u 0) := by linarith [(ceClamp_bounds (u 0)).1]
  have hsq_ge : ceClamp (u 0) ^ 2 ≤ u 0 ^ 2 := by nlinarith
  dsimp only [ceCurve, z_pert] at hcurve_eq
  linarith

end PreimageCounterexample

/-! ### Sharp Repair: Upper-Hemicontinuous Vertical Slabs and Singleton Criterion -/

section UpperVerticalSlabRepair

/-- A subset $V \subseteq R = I^u \times I^s$ is an upper-semicontinuous vertical slab of $R$ if
there exists an upper-hemicontinuous set-valued map $\Phi : I^s \to \mathcal{C}(I^u)$ into nonempty
closed subsets of $I^u$ whose fiberwise graph is $V$. -/
def IsUpperVerticalSlab {n_u n_s : ℕ} (I_u : Set (EuclideanSpace ℝ (Fin n_u)))
    (I_s : Set (EuclideanSpace ℝ (Fin n_s)))
    (V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))) : Prop :=
  ∃ Φ : I_s → Set (EuclideanSpace ℝ (Fin n_u)),
    (∀ s : I_s, (Φ s).Nonempty ∧ IsClosed ((Subtype.val : I_u → _) ⁻¹' Φ s) ∧ Φ s ⊆ I_u) ∧
    UpperHemicontinuous (fun s : I_s ↦ (Subtype.val : I_u → _) ⁻¹' Φ s) ∧
    V = {p ∈ hypercylinder I_u I_s | ∃ hs : p.2 ∈ I_s, p.1 ∈ Φ ⟨p.2, hs⟩}

variable {n_u n_s : ℕ}
  {I_u : Set (EuclideanSpace ℝ (Fin n_u))}
  {I_s : Set (EuclideanSpace ℝ (Fin n_s))}

@[simp, grind =]
theorem isUpperVerticalSlab_iff
    {V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))} :
    IsUpperVerticalSlab I_u I_s V ↔
      ∃ Φ : I_s → Set (EuclideanSpace ℝ (Fin n_u)),
        (∀ s : I_s, (Φ s).Nonempty ∧ IsClosed ((Subtype.val : I_u → _) ⁻¹' Φ s) ∧ Φ s ⊆ I_u) ∧
        UpperHemicontinuous (fun s : I_s ↦ (Subtype.val : I_u → _) ⁻¹' Φ s) ∧
        V = {p ∈ hypercylinder I_u I_s | ∃ hs : p.2 ∈ I_s, p.1 ∈ Φ ⟨p.2, hs⟩} := by rfl

/-- Over a compact horizontal disk $I^u$, every Hausdorff-continuous vertical slab satisfies
`IsUpperVerticalSlab`. -/
theorem IsVerticalSlab.isUpperVerticalSlab
    {V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    (hIu : IsCompact I_u) (hV : IsVerticalSlab I_u I_s V) :
    IsUpperVerticalSlab I_u I_s V := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu
  obtain ⟨Φ, hΦ_props, hΦ_cont, hΦ_eq⟩ := isVerticalSlab_iff.mp hV
  rw [isUpperVerticalSlab_iff]
  refine ⟨Φ, hΦ_props, ?_, hΦ_eq⟩
  rw [upperHemicontinuous_iff]
  intro s t ht
  obtain ⟨U, hU_open, hFsU, hUt⟩ := mem_nhdsSet_iff_exists.mp ht
  by_cases hU_univ : U = Set.univ
  · exact Filter.Eventually.of_forall fun s' ↦ mem_nhdsSet_iff_exists.mpr
      ⟨U, hU_open, hU_univ.symm ▸ subset_univ _, hUt⟩
  · obtain ⟨r, hr_pos, hr_lt⟩ := Metric.exists_pos_forall_lt_edist
      (hΦ_props s).2.1.isCompact hU_open.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hFsU)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      isHausdorffContinuous_iff.mp hΦ_cont s (r : ℝ) (NNReal.coe_pos.mpr hr_pos)
    filter_upwards [Metric.ball_mem_nhds s hδ_pos] with s' hs'
    refine mem_nhdsSet_iff_exists.mpr ⟨U, hU_open, ?_, hUt⟩
    intro y (hy : y.1 ∈ Φ s')
    obtain ⟨x_val, hx_mem, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hy
      (hδ s' (mem_ball.mp hs')).2 (hδ s' (mem_ball.mp hs')).1
    let x : I_u := ⟨x_val, (hΦ_props s).2.2 hx_mem⟩
    by_contra hy_not
    have hed := hr_lt x hx_mem y hy_not; rw [edist_dist] at hed
    have hlt_r : (r : ℝ) < dist x y :=
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r) |>.mp
        (by simpa only [ENNReal.ofReal_coe_nnreal] using hed)
    have hxy : dist x y = dist y.1 x_val := dist_comm x.1 y.1
    linarith

/-- Closed-graph constructor for `IsUpperVerticalSlab`: if $I^u$ is compact and $V \subseteq R$ is
closed in $R$ with nonempty horizontal fiber over every $s \in I^s$, then $V$ satisfies
`IsUpperVerticalSlab I_u I_s V`. -/
theorem isUpperVerticalSlab_of_isClosed_in_hypercylinder
    {V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    (hIu : IsCompact I_u) (hVR : V ⊆ hypercylinder I_u I_s)
    (hclosed : IsClosed ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹' V))
    (hne : ∀ s : I_s, ∃ u ∈ I_u, (u, s.1) ∈ V) :
    IsUpperVerticalSlab I_u I_s V := by
  have : CompactSpace I_u := isCompact_iff_compactSpace.mp hIu
  let Φ : I_s → Set (EuclideanSpace ℝ (Fin n_u)) := fun s ↦ {u ∈ I_u | (u, s.1) ∈ V}
  let F : I_s → Set I_u := fun s ↦ (Subtype.val : I_u → _) ⁻¹' Φ s
  let incl : I_u × I_s → hypercylinder I_u I_s :=
    fun q ↦ ⟨(q.1.1, q.2.1), mem_hypercylinder_iff.mpr ⟨q.1.2, q.2.2⟩⟩
  have hincl_cont : Continuous incl :=
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hG_closed : IsClosed {q : I_u × I_s | q.1 ∈ F q.2} := by
    have heq : {q : I_u × I_s | q.1 ∈ F q.2} = incl ⁻¹' (Subtype.val ⁻¹' V) := by
      ext ⟨u, s⟩; simp [F, Φ, incl]
    rw [heq]; exact hclosed.preimage hincl_cont
  rw [isUpperVerticalSlab_iff]
  refine ⟨Φ, fun s ↦ ?_, ?_, ?_⟩
  · obtain ⟨u, huI, huV⟩ := hne s
    exact ⟨⟨u, huI, huV⟩, hG_closed.preimage (continuous_id.prodMk continuous_const),
      fun _ h ↦ h.1⟩
  · rw [upperHemicontinuous_iff]
    intro s t ht
    obtain ⟨U, hU_open, hFsU, hUt⟩ := mem_nhdsSet_iff_exists.mp ht
    let K : Set I_u := Uᶜ
    have hsub : K ×ˢ ({s} : Set I_s) ⊆ {q : I_u × I_s | q.1 ∈ F q.2}ᶜ := by
      rintro ⟨u, s'⟩ ⟨huK, rfl⟩ huF; exact huK (hFsU huF)
    obtain ⟨O_u, O_s, -, hOs_open, hKOu, hsOs, hprod⟩ := generalized_tube_lemma
      hU_open.isClosed_compl.isCompact isCompact_singleton hG_closed.isOpen_compl hsub
    filter_upwards [hOs_open.mem_nhds (singleton_subset_iff.mp hsOs)] with s' hs'
    refine mem_nhdsSet_iff_exists.mpr ⟨U, hU_open, ?_, hUt⟩
    intro u huF; by_contra hu_not
    exact hprod (mk_mem_prod (hKOu hu_not) hs') (huF : (u, s') ∈ {q : I_u × I_s | q.1 ∈ F q.2})
  · ext ⟨u, s⟩
    simp only [Φ, mem_ofPred_eq, mem_hypercylinder_iff]
    exact ⟨fun hv ↦ ⟨mem_hypercylinder_iff.mp (hVR hv), (mem_hypercylinder_iff.mp (hVR hv)).2,
      (mem_hypercylinder_iff.mp (hVR hv)).1, hv⟩, fun ⟨_, _, _, hv⟩ ↦ hv⟩

/-- **Sharp upper-hemicontinuous repair for vertical-slab preimage intersections**: if
$V \subseteq R$ is closed in $R$ and intersects $h_a(s)$ for every $s \in I^s$, then
$f^{-1}(V) \cap V_a$ is closed in $R$, compact in ambient space, and satisfies
`IsUpperVerticalSlab I_u I_s`. -/
theorem isUpperVerticalSlab_preimage_inter
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ_a : C(I_u × I_s, I_u)} {ψ_a : C(I_u × I_s, I_s)}
    (hφψ_a : ∀ (u' : I_u) (s : I_s), f ((φ_a (u', s)).1, s.1) = (u'.1, (ψ_a (u', s)).1))
    {V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    (hVR : V ⊆ hypercylinder I_u I_s)
    (hV_closed : IsClosed ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹' V))
    (hinter : ∀ s : I_s, (V ∩ continuedHorizontalSlice ψ_a s).Nonempty) :
    IsClosed ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹'
        (f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a)) ∧
      IsCompact (f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a) ∧
      IsUpperVerticalSlab I_u I_s (f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a) := by
  have hR_comp : IsCompact (hypercylinder I_u I_s) :=
    hypercylinder_def I_u I_s ▸ hIu.isCompact.prod hIs.isCompact
  have hV_amb_closed : IsClosed V := by
    have heq : V = Subtype.val '' ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹' V) := by
      ext p; exact ⟨fun hp ↦ ⟨⟨p, hVR hp⟩, hp, rfl⟩, fun ⟨_, hq, hval⟩ ↦ hval ▸ hq⟩
    rw [heq]
    have : CompactSpace (hypercylinder I_u I_s) := isCompact_iff_compactSpace.mp hR_comp
    exact (hV_closed.isCompact.image continuous_subtype_val).isClosed
  have hVa_comp : IsCompact (verticalSlabOfContinuation f ψ_a) :=
    isCompact_verticalSlabOfContinuation hIu.isCompact hIs.isCompact f hφψ_a
  let W := f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a
  have hW_closed : IsClosed W := (hV_amb_closed.preimage f.continuous).inter hVa_comp.isClosed
  have hW_sub : W ⊆ hypercylinder I_u I_s :=
    inter_subset_right.trans (verticalSlabOfContinuation_subset_hypercylinder f hφψ_a)
  have hW_rel_closed : IsClosed ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹' W) :=
    hW_closed.preimage continuous_subtype_val
  refine ⟨hW_rel_closed, hR_comp.of_isClosed_subset hW_closed hW_sub,
    isUpperVerticalSlab_of_isClosed_in_hypercylinder hIu.isCompact hW_sub hW_rel_closed ?_⟩
  intro s
  obtain ⟨p, hpV, hpslice⟩ := hinter s
  have hpre : f.symm p ∈ f ⁻¹' continuedHorizontalSlice ψ_a s := by
    rw [mem_preimage, f.apply_symm_apply]; exact hpslice
  rw [preimage_continuedHorizontalSlice_eq hφψ_a s] at hpre
  obtain ⟨u', hu'⟩ := hpre
  refine ⟨(φ_a (u', s)).1, (φ_a (u', s)).2, ?_, ?_⟩
  · change f ((φ_a (u', s)).1, s.1) ∈ V
    change ((φ_a (u', s)).1, s.1) = f.symm p at hu'
    rw [hu', f.apply_symm_apply]; exact hpV
  · rw [verticalSlabOfContinuation_eq_range f hφψ_a]; exact ⟨(u', s), rfl⟩

/-- **Singleton-intersection criterion for `IsVerticalSlab`**: if $V \subseteq R$ is closed in $R$
and $V \cap h_a(s)$ consists of a unique point for every $s \in I^s$, then
$f^{-1}(V) \cap V_a$ is a full Hausdorff-continuous vertical slab (`IsVerticalSlab I_u I_s`). -/
theorem isVerticalSlab_preimage_inter_of_singleton
    (hIu : IsTopologicalDisk n_u I_u) (hIs : IsTopologicalDisk n_s I_s)
    (f : (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)) ≃ₜ
      (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s)))
    {φ_a : C(I_u × I_s, I_u)} {ψ_a : C(I_u × I_s, I_s)}
    (hφψ_a : ∀ (u' : I_u) (s : I_s), f ((φ_a (u', s)).1, s.1) = (u'.1, (ψ_a (u', s)).1))
    {V : Set (EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_s))}
    (hVR : V ⊆ hypercylinder I_u I_s)
    (hV_closed : IsClosed ((Subtype.val : hypercylinder I_u I_s → _) ⁻¹' V))
    (hsingleton : ∀ s : I_s, ∃! p, p ∈ V ∩ continuedHorizontalSlice ψ_a s) :
    IsVerticalSlab I_u I_s (f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a) := by
  have hinter : ∀ s : I_s, (V ∩ continuedHorizontalSlice ψ_a s).Nonempty :=
    fun s ↦ ⟨(hsingleton s).choose, (hsingleton s).choose_spec.1⟩
  obtain ⟨_, _, hupper⟩ :=
    isUpperVerticalSlab_preimage_inter hIu hIs f hφψ_a hVR hV_closed hinter
  obtain ⟨Φ, hΦ_props, hΦ_uhc, hΦ_eq⟩ := isUpperVerticalSlab_iff.mp hupper
  have hΦ_mem_iff (s : I_s) (u : EuclideanSpace ℝ (Fin n_u)) :
      u ∈ Φ s ↔ (u, s.1) ∈ f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a := by
    rw [hΦ_eq]; simp only [mem_ofPred_eq, mem_hypercylinder_iff]
    exact ⟨fun hu ↦ ⟨⟨(hΦ_props s).2.2 hu, s.2⟩, s.2, hu⟩, fun ⟨_, _, hu⟩ ↦ hu⟩
  have hΦ_sub (s : I_s) : (Φ s).Subsingleton := by
    intro u₁ hu₁ u₂ hu₂
    have h_in_slice (u : EuclideanSpace ℝ (Fin n_u))
        (hu : (u, s.1) ∈ f ⁻¹' V ∩ verticalSlabOfContinuation f ψ_a) :
        f (u, s.1) ∈ V ∩ continuedHorizontalSlice ψ_a s := by
      refine ⟨hu.1, ?_⟩
      have hva := hu.2
      rw [verticalSlabOfContinuation_eq_range f hφψ_a] at hva
      obtain ⟨⟨u', s'⟩, heq⟩ := hva
      have hs_eq : s' = s := Subtype.ext (congr_arg Prod.snd heq); subst hs_eq
      have hu_eq : (φ_a (u', s')).1 = u := congr_arg Prod.fst heq
      rw [← hu_eq, hφψ_a u' s']
      exact mem_continuedHorizontalSlice_iff.mpr ⟨u'.2, rfl⟩
    have hfeq : f (u₁, s.1) = f (u₂, s.1) := (hsingleton s).unique
      (h_in_slice u₁ ((hΦ_mem_iff s u₁).mp hu₁)) (h_in_slice u₂ ((hΦ_mem_iff s u₂).mp hu₂))
    exact congr_arg Prod.fst (f.injective hfeq)
  choose γ hγ_mem using fun s : I_s ↦ (hΦ_props s).1
  have hΦ_singleton (s : I_s) : Φ s = {γ s} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hγ_mem s, fun u hu ↦ hΦ_sub s hu (hγ_mem s)⟩
  let g : I_s → I_u := fun s ↦ ⟨γ s, (hΦ_props s).2.2 (hγ_mem s)⟩
  have hF_singleton (s : I_s) : (Subtype.val : I_u → _) ⁻¹' Φ s = {g s} := by
    ext u; simp [hΦ_singleton s, g, Subtype.ext_iff]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, Filter.tendsto_def]
    intro U hU
    obtain ⟨O, hOU, hO_open, hgO⟩ := _root_.mem_nhds_iff.mp hU
    have hO_nhds : O ∈ 𝓝ˢ ((Subtype.val : I_u → _) ⁻¹' Φ s) := by
      rw [hF_singleton s]; exact hO_open.mem_nhdsSet.mpr (singleton_subset_iff.mpr hgO)
    filter_upwards [upperHemicontinuous_iff.mp hΦ_uhc s O hO_nhds] with s' hs'
    rw [hF_singleton s', mem_nhdsSet_iff_exists] at hs'
    obtain ⟨W, _, hgW, hWO⟩ := hs'
    exact hOU (hWO (singleton_subset_iff.mp hgW))
  have hγ_cont : Continuous γ := continuous_subtype_val.comp hg_cont
  rw [isVerticalSlab_iff]
  refine ⟨Φ, hΦ_props, ?_, hΦ_eq⟩
  rw [isHausdorffContinuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
  refine ⟨δ, hδ_pos, fun s' hs' ↦ ?_⟩
  rw [hΦ_singleton s', hΦ_singleton s]
  exact ⟨by simp [hausdorffEDist_singleton, edist_ne_top],
    by simpa only [hausdorffDist_singleton] using hδ hs'⟩

end UpperVerticalSlabRepair

end Papers.arxiv_2509_08251
