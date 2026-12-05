module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix

/-!
# Weak Graph Morphisms and Product Spectra

Formalization of Section 2 (Definitions 2.1, 2.3, and 2.6, and product spectral formulas
Equations (2.5)–(2.9)) of Yanga Bavuma, Francesco G. Russo, and Stefano Spessato,
*On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Weak graph morphisms and subgraphs**: `WeakHom`, `WeakHom.ext`, `WeakHom.id`,
  `WeakHom.comp`, `WeakHom.ofHom`, `WeakHom.PreservesEdges`, `WeakHom.toHom`, `WeakHom.ofIso`,
  `WeakHom.fiberGraph`, `WeakHom.imageGraph`, `WeakHom.imageProj`, `WeakHom.imageIncl`,
  `WeakHom.imageIncl_comp_imageProj`, `WeakHom.not_exists_inv_bot_top_fin_two`.
- **Cartesian and strong product spectra**: `spectrum_real_adjMatrix_boxProd`,
  `spectrum_real_adjMatrix_strongProd`, `spectrum_real_adjMatrix_top_fin_two`,
  `spectrum_real_adjMatrix_top_fin_three`,
  `spectrum_real_adjMatrix_top_fin_two_boxProd_three`,
  `spectrum_real_adjMatrix_top_fin_two_strongProd_three`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section
 (lines 178–340):
-  and edge-preservation / fiber / image discussion: `WeakHom`,
  `WeakHom.PreservesEdges`, `WeakHom.toHom`, `WeakHom.ofIso`, `WeakHom.fiberGraph`,
  `WeakHom.imageGraph`, `WeakHom.imageProj`, `WeakHom.imageIncl`,
  `WeakHom.imageIncl_comp_imageProj`.
- Definitions 2.3 and 2.6 and Equations (2.5), (2.7),
  (2.8), and (2.9) (using full eigenvalue index ranges
  `i : Fin (Fintype.card V)` and `j : Fin (Fintype.card W)` rather than `i, j ∈ {1, 2}`):
  `spectrum_real_adjMatrix_boxProd`, `spectrum_real_adjMatrix_strongProd`,
  and the `K₂ □ K₃` / `K₂ ⊠ K₃` witnesses.

## Formalization notes

In `main.tex` (`arXiv:2507.14530`), line 200 characterizes an
isomorphism of graphs as a bijective weak morphism, whereas a bijective edge-preserving weak
morphism need not have a weak-morphism inverse (`WeakHom.not_exists_inv_bot_top_fin_two` on
`⊥ → ⊤` over `Fin 2`); graph isomorphisms are represented by `G ≃g H` embedded via
`WeakHom.ofIso`.
-/

@[expose] public section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2507_14530

open SimpleGraph

/-! ### 1. Weak Morphisms, Fibers, and Images -/

section WeakHom

variable {U V W X : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
  {L : SimpleGraph X}

/-- A **weak morphism of graphs** `WeakHom G H` is a map `toFun : U → V` sending every adjacent
pair in `G` to either equal vertices or an adjacent pair in `H`. -/
structure WeakHom {U V : Type*} (G : SimpleGraph U) (H : SimpleGraph V) where
  /-- Underlying vertex map of a weak morphism. -/
  toFun : U → V
  /-- Adjacency collapses to equality or maps to adjacency. -/
  map_adj_or_eq' : ∀ {u v : U}, G.Adj u v → toFun u = toFun v ∨ H.Adj (toFun u) (toFun v)

namespace WeakHom

instance : FunLike (WeakHom G H) U V where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext ⦃f g : WeakHom G H⦄ (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem coe_mk (f : U → V)
    (hf : ∀ {u v : U}, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) :
    ⇑(⟨f, @hf⟩ : WeakHom G H) = f := rfl

/-- Every adjacent pair under `f : WeakHom G H` maps to equal vertices or adjacent vertices. -/
theorem map_adj_or_eq (f : WeakHom G H) {u v : U} (h : G.Adj u v) :
    f u = f v ∨ H.Adj (f u) (f v) := f.map_adj_or_eq' h

/-- Identity weak morphism on a simple graph `G`. -/
def id (G : SimpleGraph U) : WeakHom G G where
  toFun u := u
  map_adj_or_eq' h := Or.inr h

/-- Definitional expansion of `WeakHom.id`. -/
theorem id_def (G : SimpleGraph U) : WeakHom.id G = ⟨fun u ↦ u, fun h ↦ Or.inr h⟩ := rfl
@[simp, grind =] theorem coe_id (G : SimpleGraph U) : ⇑(WeakHom.id G) = _root_.id := rfl
@[simp, grind =] theorem id_apply (G : SimpleGraph U) (u : U) : WeakHom.id G u = u := rfl

/-- Composition of weak graph morphisms `g : WeakHom H K` and `f : WeakHom G H`. -/
def comp (g : WeakHom H K) (f : WeakHom G H) : WeakHom G K where
  toFun u := g (f u)
  map_adj_or_eq' huv := (f.map_adj_or_eq huv).elim (fun h ↦ Or.inl (congrArg g h)) g.map_adj_or_eq

/-- Definitional expansion of `WeakHom.comp`. -/
theorem comp_def (g : WeakHom H K) (f : WeakHom G H) : (g.comp f : U → W) = g ∘ f := rfl
@[simp, grind =] theorem coe_comp (g : WeakHom H K) (f : WeakHom G H) : ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] theorem comp_apply (g : WeakHom H K) (f : WeakHom G H) (u : U) :
    (g.comp f) u = g (f u) := rfl
@[simp] theorem comp_id (f : WeakHom G H) : f.comp (WeakHom.id G) = f := by ext u; rfl
@[simp] theorem id_comp (f : WeakHom G H) : (WeakHom.id H).comp f = f := by ext u; rfl
theorem comp_assoc (h : WeakHom K L) (g : WeakHom H K) (f : WeakHom G H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- View a strict graph homomorphism `f : G →g H` as a weak morphism `WeakHom G H`. -/
def ofHom (f : G →g H) : WeakHom G H where
  toFun := f
  map_adj_or_eq' h := Or.inr (f.map_adj h)

/-- Definitional expansion of `WeakHom.ofHom`. -/
theorem ofHom_def (f : G →g H) : (ofHom f : U → V) = f := rfl
@[simp, grind =] theorem coe_ofHom (f : G →g H) : ⇑(ofHom f) = f := rfl
@[simp, grind =] theorem ofHom_apply (f : G →g H) (u : U) : ofHom f u = f u := rfl

/-- View a graph isomorphism `e : G ≃g H` as a weak morphism `WeakHom G H`. -/
def ofIso (e : G ≃g H) : WeakHom G H := ofHom e.toHom

/-- Definitional expansion of `WeakHom.ofIso`. -/
theorem ofIso_def (e : G ≃g H) : ofIso e = ofHom e.toHom := rfl
@[simp, grind =] theorem coe_ofIso (e : G ≃g H) : ⇑(ofIso e) = e := rfl
@[simp, grind =] theorem ofIso_apply (e : G ≃g H) (u : U) : ofIso e u = e u := rfl

/-- A weak morphism `f : WeakHom G H` **preserves edges** if `G.Adj u v → H.Adj (f u) (f v)`. -/
def PreservesEdges (f : WeakHom G H) : Prop := ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (f u) (f v)

/-- Definitional expansion of `WeakHom.PreservesEdges`. -/
theorem preservesEdges_def (f : WeakHom G H) :
    f.PreservesEdges = ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (f u) (f v) := rfl
theorem preservesEdges_iff (f : WeakHom G H) :
    f.PreservesEdges ↔ ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (f u) (f v) := Iff.rfl
/-- The identity weak morphism preserves edges. -/
theorem preservesEdges_id (G : SimpleGraph U) : (WeakHom.id G).PreservesEdges := fun _ _ h ↦ h
/-- Edge-preserving weak morphisms are closed under composition. -/
theorem PreservesEdges.comp {g : WeakHom H K} {f : WeakHom G H}
    (hg : g.PreservesEdges) (hf : f.PreservesEdges) : (g.comp f).PreservesEdges :=
  fun _ _ huv ↦ hg (hf huv)
/-- Every strict graph homomorphism viewed as a weak morphism preserves edges. -/
theorem preservesEdges_ofHom (f : G →g H) : (ofHom f).PreservesEdges := fun _ _ huv ↦ f.map_adj huv
/-- Every graph isomorphism viewed as a weak morphism preserves edges. -/
theorem preservesEdges_ofIso (e : G ≃g H) : (ofIso e).PreservesEdges :=
  preservesEdges_ofHom e.toHom

/-- Upgrade an edge-preserving weak morphism `f : WeakHom G H` to a strict `SimpleGraph.Hom`. -/
def toHom (f : WeakHom G H) (hf : f.PreservesEdges) : G →g H where
  toFun := f
  map_rel' h := hf h

/-- Definitional expansion of `WeakHom.toHom`. -/
theorem toHom_def (f : WeakHom G H) (hf : f.PreservesEdges) : (f.toHom hf : U → V) = f := rfl
@[simp, grind =] theorem coe_toHom (f : WeakHom G H) (hf : f.PreservesEdges) :
    ⇑(f.toHom hf) = f := rfl
@[simp, grind =] theorem toHom_apply (f : WeakHom G H) (hf : f.PreservesEdges) (u : U) :
    f.toHom hf u = f u := rfl
@[simp] theorem ofHom_toHom (f : WeakHom G H) (hf : f.PreservesEdges) :
    ofHom (f.toHom hf) = f := by ext u; rfl
@[simp] theorem toHom_ofHom (f : G →g H) :
    (ofHom f).toHom (preservesEdges_ofHom f) = f := by ext u; rfl

/-- The **fiber graph** `p.fiberGraph v` over `v : V` is `G.induce (p ⁻¹' {v})`. -/
def fiberGraph (p : WeakHom G H) (v : V) : SimpleGraph (p ⁻¹' {v}) := G.induce (p ⁻¹' {v})
/-- Definitional expansion of `WeakHom.fiberGraph`. -/
theorem fiberGraph_def (p : WeakHom G H) (v : V) : p.fiberGraph v = G.induce (p ⁻¹' {v}) := rfl
@[simp, grind =] theorem fiberGraph_adj (p : WeakHom G H) (v : V) (x y : p ⁻¹' {v}) :
    (p.fiberGraph v).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- The **image graph** `p.imageGraph` of `p : WeakHom G H` is `(G.map p).induce (Set.range p)`. -/
def imageGraph (p : WeakHom G H) : SimpleGraph (Set.range p) := (G.map p).induce (Set.range p)
/-- Definitional expansion of `WeakHom.imageGraph`. -/
theorem imageGraph_def (p : WeakHom G H) : p.imageGraph = (G.map p).induce (Set.range p) := rfl
@[simp, grind =] theorem imageGraph_adj (p : WeakHom G H) (x y : Set.range p) :
    p.imageGraph.Adj x y ↔ x.1 ≠ y.1 ∧ ∃ u v : U, G.Adj u v ∧ p u = x.1 ∧ p v = y.1 := Iff.rfl

/-- Canonical projection `G → p.imageGraph` onto the image graph of `p : WeakHom G H`. -/
def imageProj (p : WeakHom G H) : WeakHom G p.imageGraph where
  toFun u := ⟨p u, ⟨u, rfl⟩⟩
  map_adj_or_eq' {u v} huv := by
    by_cases heq : p u = p v
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr ⟨heq, u, v, huv, rfl, rfl⟩

/-- Definitional expansion of `WeakHom.imageProj`. -/
theorem imageProj_def (p : WeakHom G H) (u : U) : p.imageProj u = ⟨p u, ⟨u, rfl⟩⟩ := rfl
@[simp, grind =] theorem imageProj_apply (p : WeakHom G H) (u : U) : (p.imageProj u).1 = p u := rfl
/-- The canonical projection `p.imageProj` onto `p.imageGraph` is surjective. -/
theorem surjective_imageProj (p : WeakHom G H) : Function.Surjective p.imageProj := by
  rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩

/-- Canonical inclusion `p.imageGraph → H` from the image graph into the codomain `H`. -/
def imageIncl (p : WeakHom G H) : WeakHom p.imageGraph H where
  toFun w := w.1
  map_adj_or_eq' {x y} hxy := by
    rcases hxy with ⟨hne, u, v, huv, hu, hv⟩
    change p u = x.1 at hu; change p v = y.1 at hv
    rcases p.map_adj_or_eq huv with heq | hadj
    · exact absurd (hu.symm.trans (heq.trans hv)) hne
    · refine Or.inr ?_; rw [← hu, ← hv]; exact hadj

/-- Definitional expansion of `WeakHom.imageIncl`. -/
theorem imageIncl_def (p : WeakHom G H) (w : Set.range p) : p.imageIncl w = w.1 := rfl
@[simp, grind =] theorem imageIncl_apply (p : WeakHom G H) (w : Set.range p) :
    p.imageIncl w = w.1 := rfl

/-- The canonical inclusion `p.imageIncl` preserves edges. -/
theorem preservesEdges_imageIncl (p : WeakHom G H) : p.imageIncl.PreservesEdges := by
  intro x y hxy; rcases hxy with ⟨hne, u, v, huv, hu, hv⟩
  change p u = x.1 at hu; change p v = y.1 at hv
  rcases p.map_adj_or_eq huv with heq | hadj
  · exact absurd (hu.symm.trans (heq.trans hv)) hne
  · rw [imageIncl_apply, imageIncl_apply, ← hu, ← hv]; exact hadj

/-- Factoring `p : WeakHom G H` through its image graph: `p.imageIncl.comp p.imageProj = p`. -/
@[simp] theorem imageIncl_comp_imageProj (p : WeakHom G H) : p.imageIncl.comp p.imageProj = p := by
  ext u; rfl

/-- A bijective edge-preserving `WeakHom` need not admit a `WeakHom` inverse (`main.tex` line
200): `WeakHom.ofHom` applied to `⊥ →g ⊤` on `Fin 2` is bijective and preserves edges, yet no
`g : WeakHom (⊤ : SimpleGraph (Fin 2)) ⊥` satisfies `g.comp f = WeakHom.id ⊥`. -/
theorem not_exists_inv_bot_top_fin_two :
    let f : WeakHom (⊥ : SimpleGraph (Fin 2)) ⊤ := ofHom ⟨_root_.id, False.elim⟩
    Function.Bijective f ∧ f.PreservesEdges ∧
      ¬ ∃ g : WeakHom (⊤ : SimpleGraph (Fin 2)) ⊥, g.comp f = WeakHom.id ⊥ := by
  refine ⟨Function.bijective_id, preservesEdges_ofHom _, fun ⟨g, hg⟩ ↦ ?_⟩
  have h0 : g 0 = 0 := DFunLike.congr_fun hg 0
  have h1 : g 1 = 1 := DFunLike.congr_fun hg 1
  rcases g.map_adj_or_eq (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) with heq | hadj
  · exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans (heq.trans h1))
  · exact hadj

end WeakHom

end WeakHom

/-! ### 2. Real Adjacency Spectra of Cartesian and Strong Products -/

section ProductSpectra

private lemma spectrum_real_eq_range_of_orthonormal_eigenvectors {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → EuclideanSpace ℝ ι) (lam : ι → ℝ)
    (hv : Orthonormal ℝ v) (heig : ∀ i : ι, M *ᵥ ⇑(v i) = lam i • ⇑(v i)) :
    spectrum ℝ M = Set.range lam := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · rw [Set.range_eq_empty]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hx ⟨⟨_, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  · have hcard : Fintype.card ι = Module.finrank ℝ (EuclideanSpace ℝ ι) := by
      simp [finrank_euclideanSpace]
    let b : Module.Basis ι ℝ (EuclideanSpace ℝ ι) :=
      basisOfOrthonormalOfCardEqFinrank hv hcard
    have hb : (b : ι → EuclideanSpace ℝ ι) = v := coe_basisOfOrthonormalOfCardEqFinrank hv hcard
    let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toLpLin 2 2 M
    have hdiag : LinearMap.toMatrixAlgEquiv b T = Matrix.diagonal lam := by
      ext i j
      have hTj : T (b j) = lam j • b j := PiLp.ext fun x ↦ by
        have h1 : (T (b j)) x = (M *ᵥ ⇑(v j)) x := by rw [hb]; rfl
        have h2 : (lam j • b j) x = (lam j • ⇑(v j)) x := by rw [hb]; rfl
        rw [h1, h2, heig j]
      simp only [LinearMap.toMatrixAlgEquiv_apply, hTj, map_smul, Finsupp.smul_apply, b.repr_self,
        Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    rw [← Matrix.spectrum_toLpLin (𝕜 := ℝ) (A := M) 2,
      ← AlgEquiv.spectrum_eq (LinearMap.toMatrixAlgEquiv b) T, hdiag, spectrum_diagonal]

private lemma orthonormal_tensorVec {V W : Type*} [Fintype V] [Fintype W]
    (bV : OrthonormalBasis V ℝ (EuclideanSpace ℝ V))
    (bW : OrthonormalBasis W ℝ (EuclideanSpace ℝ W)) :
    Orthonormal ℝ (fun ij : V × W ↦
      WithLp.toLp 2 (fun uv : V × W ↦ bV ij.1 uv.1 * bW ij.2 uv.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hinner :
      ⟪WithLp.toLp 2 (fun uv : V × W ↦ bV i₁ uv.1 * bW j₁ uv.2),
        WithLp.toLp 2 (fun uv : V × W ↦ bV i₂ uv.1 * bW j₂ uv.2)⟫_ℝ =
        ⟪bV i₁, bV i₂⟫_ℝ * ⟪bW j₁, bW j₂⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hinner, (orthonormal_iff_ite.mp bV.orthonormal) i₁ i₂,
    (orthonormal_iff_ite.mp bW.orthonormal) j₁ j₂]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

private lemma range_eigenvalues_pair_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : ℝ → ℝ → ℝ) :
    Set.range (fun ij : V × W ↦
        f (G.isHermitian_adjMatrix_real.eigenvalues ij.1)
          (H.isHermitian_adjMatrix_real.eigenvalues ij.2)) =
      {μ : ℝ | ∃ (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)),
        μ = f (G.adjEigenvalues i) (H.adjEigenvalues j)} := by
  let eV : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let eW : W ≃ Fin (Fintype.card W) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  ext μ; simp only [Set.mem_range, Prod.exists, Set.mem_ofPred_eq, adjEigenvalues_def]
  exact ⟨fun ⟨u, w, h⟩ ↦ ⟨eV u, eW w, h.symm⟩, fun ⟨i, j, h⟩ ↦ ⟨eV.symm i, eW.symm j,
    by simpa [Matrix.IsHermitian.eigenvalues, eV, eW] using h.symm⟩⟩

/-- Real adjacency spectrum of the Cartesian (box) product `G □ H`:
`spectrum ℝ ((G □ H).adjMatrix ℝ) = {λᵢ + μⱼ}`. -/
theorem spectrum_real_adjMatrix_boxProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    spectrum ℝ ((G □ H).adjMatrix ℝ) =
      {μ : ℝ | ∃ (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)),
        μ = G.adjEigenvalues i + H.adjEigenvalues j} := by
  have hG := G.isHermitian_adjMatrix_real
  have hH := H.isHermitian_adjMatrix_real
  let bV := hG.eigenvectorBasis
  let bW := hH.eigenvectorBasis
  let v : V × W → EuclideanSpace ℝ (V × W) := fun ij ↦
    WithLp.toLp 2 (fun uv : V × W ↦ bV ij.1 uv.1 * bW ij.2 uv.2)
  let lam : V × W → ℝ := fun ij ↦ hG.eigenvalues ij.1 + hH.eigenvalues ij.2
  have heig : ∀ ij : V × W, (G □ H).adjMatrix ℝ *ᵥ ⇑(v ij) = lam ij • ⇑(v ij) := fun ij ↦ by
    rw [adjMatrix_boxProd]
    exact Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
      (hG.mulVec_eigenvectorBasis ij.1) (hH.mulVec_eigenvectorBasis ij.2)
  exact (spectrum_real_eq_range_of_orthonormal_eigenvectors ((G □ H).adjMatrix ℝ) v lam
    (orthonormal_tensorVec bV bW) heig).trans (range_eigenvalues_pair_eq G H (· + ·))

/-- Real adjacency spectrum of the strong product `G ⊠ H`:
`spectrum ℝ ((G ⊠ H).adjMatrix ℝ) = {λᵢ + μⱼ + λᵢ μⱼ}`. -/
theorem spectrum_real_adjMatrix_strongProd {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    spectrum ℝ ((G ⊠ H).adjMatrix ℝ) =
      {μ : ℝ | ∃ (i : Fin (Fintype.card V)) (j : Fin (Fintype.card W)),
        μ = G.adjEigenvalues i + H.adjEigenvalues j +
          G.adjEigenvalues i * H.adjEigenvalues j} := by
  have hG := G.isHermitian_adjMatrix_real
  have hH := H.isHermitian_adjMatrix_real
  let bV := hG.eigenvectorBasis
  let bW := hH.eigenvectorBasis
  let v : V × W → EuclideanSpace ℝ (V × W) := fun ij ↦
    WithLp.toLp 2 (fun uv : V × W ↦ bV ij.1 uv.1 * bW ij.2 uv.2)
  let lam : V × W → ℝ := fun ij ↦
    hG.eigenvalues ij.1 + hH.eigenvalues ij.2 + hG.eigenvalues ij.1 * hH.eigenvalues ij.2
  have heig : ∀ ij : V × W, (G ⊠ H).adjMatrix ℝ *ᵥ ⇑(v ij) = lam ij • ⇑(v ij) := fun ij ↦ by
    rw [adjMatrix_strongProd, Matrix.add_mulVec, Matrix.add_mulVec]
    have h1 := Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
      (hG.mulVec_eigenvectorBasis ij.1) (hH.mulVec_eigenvectorBasis ij.2)
    have h2 : (G.adjMatrix ℝ ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ ⇑(v ij) =
        hG.eigenvalues ij.1 • ⇑(v ij) := by
      simpa using Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
        (hG.mulVec_eigenvectorBasis ij.1)
        (by simp : (1 : Matrix W W ℝ) *ᵥ ⇑(bW ij.2) = (1 : ℝ) • ⇑(bW ij.2))
    have h3 : ((1 : Matrix V V ℝ) ⊗ₖ H.adjMatrix ℝ) *ᵥ ⇑(v ij) =
        hH.eigenvalues ij.2 • ⇑(v ij) := by
      simpa using Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul
        (by simp : (1 : Matrix V V ℝ) *ᵥ ⇑(bV ij.1) = (1 : ℝ) • ⇑(bV ij.1))
        (hH.mulVec_eigenvectorBasis ij.2)
    rw [h1, h2, h3]
    ext uv; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]; ring
  exact (spectrum_real_eq_range_of_orthonormal_eigenvectors ((G ⊠ H).adjMatrix ℝ) v lam
    (orthonormal_tensorVec bV bW) heig).trans
    (range_eigenvalues_pair_eq G H fun a b ↦ a + b + a * b)

private lemma set_range_adjEigenvalues_eq_spectrum_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.range G.adjEigenvalues = spectrum ℝ (G.adjMatrix ℝ) := by
  rw [G.isHermitian_adjMatrix_real.spectrum_real_eq_range_eigenvalues]
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  ext μ; simp only [Set.mem_range, adjEigenvalues_def]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨e.symm i, by simpa [Matrix.IsHermitian.eigenvalues, e] using h⟩,
    fun ⟨v, h⟩ ↦ ⟨e v, h⟩⟩

private lemma mem_spectrum_real_adjMatrix_iff_isRoot_charpoly {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ spectrum ℝ (G.adjMatrix ℝ) ↔ ((G.adjMatrix ℝ).charpoly).IsRoot μ := by
  have hG := G.isHermitian_adjMatrix_real
  rw [hG.spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨v, rfl⟩
    rw [Polynomial.IsRoot, hG.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp)
  · intro hroot
    have hmem : μ ∈ (G.adjMatrix ℝ).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
    rw [hG.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hmem
    obtain ⟨v, _, hv⟩ := hmem
    exact ⟨v, hv⟩

/-- Real adjacency spectrum of `K₂` (`⊤ : SimpleGraph (Fin 2)`): `{-1, 1}`. -/
theorem spectrum_real_adjMatrix_top_fin_two :
    spectrum ℝ ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) = {-1, 1} := by
  have hcp : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]; ring
  ext μ
  rw [mem_spectrum_real_adjMatrix_iff_isRoot_charpoly, Polynomial.IsRoot, hcp,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    sub_eq_zero, sq_eq_one_iff, or_comm]
  rfl

/-- Real adjacency spectrum of `K₃` (`⊤ : SimpleGraph (Fin 3)`): `{-1, 2}`. -/
theorem spectrum_real_adjMatrix_top_fin_three :
    spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) = {-1, 2} := by
  have hcp : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
    have hsig : (completeGraph (Fin 3)).signedAdjCharpoly ℝ =
        -Polynomial.X ^ 3 + 3 * Polynomial.X + 2 := by
      have hmap := (completeGraph (Fin 3)).signedAdjCharpoly_map (Int.castRingHom ℝ)
      rw [signedAdjCharpoly_completeGraph_fin_three] at hmap; simpa using hmap.symm
    rw [charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly, Fintype.card_fin, hsig]; ring
  ext μ; rw [mem_spectrum_real_adjMatrix_iff_isRoot_charpoly, Polynomial.IsRoot, hcp]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, mul_eq_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (sub_eq_zero.mp h1))
    (fun h2 ↦ Or.inl (eq_neg_of_add_eq_zero_left h2)), by rintro (rfl | rfl) <;> norm_num⟩

private lemma exists_pair_adjEigenvalues_fin_two_three (f : ℝ → ℝ → ℝ) {μ : ℝ} (a b : ℝ)
    (ha : a ∈ ({-1, 1} : Set ℝ)) (hb : b ∈ ({-1, 2} : Set ℝ)) (hμ : μ = f a b) :
    ∃ (i : Fin (Fintype.card (Fin 2))) (j : Fin (Fintype.card (Fin 3))),
      μ = f ((⊤ : SimpleGraph (Fin 2)).adjEigenvalues i)
        ((⊤ : SimpleGraph (Fin 3)).adjEigenvalues j) := by
  have h2 := (set_range_adjEigenvalues_eq_spectrum_real (⊤ : SimpleGraph (Fin 2))).trans
    spectrum_real_adjMatrix_top_fin_two
  have h3 := (set_range_adjEigenvalues_eq_spectrum_real (⊤ : SimpleGraph (Fin 3))).trans
    spectrum_real_adjMatrix_top_fin_three
  obtain ⟨i, rfl⟩ := h2.symm ▸ ha; obtain ⟨j, rfl⟩ := h3.symm ▸ hb; exact ⟨i, j, hμ⟩

private lemma mem_spectrum_top_fin_two_of_eigenvalue (i : Fin (Fintype.card (Fin 2))) :
    (⊤ : SimpleGraph (Fin 2)).adjEigenvalues i ∈ ({-1, 1} : Set ℝ) := by
  rw [← spectrum_real_adjMatrix_top_fin_two, ← set_range_adjEigenvalues_eq_spectrum_real]
  exact ⟨i, rfl⟩

private lemma mem_spectrum_top_fin_three_of_eigenvalue (j : Fin (Fintype.card (Fin 3))) :
    (⊤ : SimpleGraph (Fin 3)).adjEigenvalues j ∈ ({-1, 2} : Set ℝ) := by
  rw [← spectrum_real_adjMatrix_top_fin_three, ← set_range_adjEigenvalues_eq_spectrum_real]
  exact ⟨j, rfl⟩

/-- Concrete witness for Equation (2.7): the real adjacency spectrum of `K₂ □ K₃` is
`{-2, 0, 1, 3}`. -/
theorem spectrum_real_adjMatrix_top_fin_two_boxProd_three :
    spectrum ℝ (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).adjMatrix ℝ) =
      {-2, 0, 1, 3} := by
  rw [spectrum_real_adjMatrix_boxProd]
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, rfl⟩
    rcases mem_spectrum_top_fin_two_of_eigenvalue i with hi | hi <;>
      rcases mem_spectrum_top_fin_three_of_eigenvalue j with hj | hj <;>
      rw [hi, hj] <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact exists_pair_adjEigenvalues_fin_two_three (· + ·) (-1) (-1)
        (by simp) (by simp) (by norm_num)
    · exact exists_pair_adjEigenvalues_fin_two_three (· + ·) 1 (-1)
        (by simp) (by simp) (by norm_num)
    · exact exists_pair_adjEigenvalues_fin_two_three (· + ·) (-1) 2
        (by simp) (by simp) (by norm_num)
    · exact exists_pair_adjEigenvalues_fin_two_three (· + ·) 1 2
        (by simp) (by simp) (by norm_num)

/-- Concrete witness for Equation (2.9): the real adjacency spectrum of `K₂ ⊠ K₃` is
`{-1, 5}`. -/
theorem spectrum_real_adjMatrix_top_fin_two_strongProd_three :
    spectrum ℝ (((⊤ : SimpleGraph (Fin 2)) ⊠ (⊤ : SimpleGraph (Fin 3))).adjMatrix ℝ) =
      {-1, 5} := by
  rw [spectrum_real_adjMatrix_strongProd]
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, rfl⟩
    rcases mem_spectrum_top_fin_two_of_eigenvalue i with hi | hi <;>
      rcases mem_spectrum_top_fin_three_of_eigenvalue j with hj | hj <;>
      rw [hi, hj] <;> norm_num
  · rintro (rfl | rfl)
    · exact exists_pair_adjEigenvalues_fin_two_three (fun a b ↦ a + b + a * b) (-1) (-1)
        (by simp) (by simp) (by norm_num)
    · exact exists_pair_adjEigenvalues_fin_two_three (fun a b ↦ a + b + a * b) 1 2
        (by simp) (by simp) (by norm_num)

end ProductSpectra

end Papers.arxiv_2507_14530
