module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2504_07361.WeightedBoundaryGraph

/-!
# Green's Formula, Normal Derivatives, and Dirichlet Harmonic Extensions

This module formalizes explicit finite-sum formulas for $d^*$, $\Delta$, the outward normal
derivative $\partial u / \partial n$, the discrete Green's formula, unoriented edge-sum formulas for
the Dirichlet energy, and existence, uniqueness, and linearity of Dirichlet harmonic extensions on
connected finite weighted graphs with boundary $(G, B, m, w)$.

## Main declarations

- `WeightedBoundaryGraph.inner_boundarySpace_eq_setInner`,
  `WeightedBoundaryGraph.inner_boundarySpace_eq_setInner_of_eq`,
  `WeightedBoundaryGraph.inner_restrictBoundary_eq_setInner`.
- `WeightedBoundaryGraph.codifferential_apply`, `WeightedBoundaryGraph.laplacian_apply`,
  `WeightedBoundaryGraph.normalDeriv`, `WeightedBoundaryGraph.normalDeriv_eq_neg_laplacian`,
  `WeightedBoundaryGraph.green_formula`,
  `WeightedBoundaryGraph.normalDeriv_eq_sum_interior_of_isIndepSet`.
- `WeightedBoundaryGraph.inner_oneForms_eq_sum_edgeSet`,
  `WeightedBoundaryGraph.inner_differential_self_eq_finsum_edgeSet`.
- `WeightedBoundaryGraph.IsHarmonicExtension`,
  `WeightedBoundaryGraph.existsUnique_isHarmonicExtension`,
  `WeightedBoundaryGraph.exists_isHarmonicExtension`,
  `WeightedBoundaryGraph.harmonicExtension`,
  `WeightedBoundaryGraph.harmonicExtension_constBoundary`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`, Section 2,
lines 213–241): explicit Laplacian formula, outward normal derivative
`\label{eq-normal-derivative}`, discrete Green's formula `\label{eq-Green}`, and Dirichlet
harmonic extension $u_f$ of $f \in \mathbb{R}^B$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

/-! ### Explicit Finite-Sum Evaluations and Green's Formula -/

section FintypeEvaluations

variable {V : Type*} [Fintype V]

namespace WeightedBoundaryGraph

/-- Express the $\mathbb{R}^B$ inner product $\langle f, g \rangle_B$ via `W.setInner W.boundary`
using zero-extensions to $V$. -/
theorem inner_boundarySpace_eq_setInner (W : WeightedBoundaryGraph V) (f g : W.BoundarySpace) :
    ⟪f, g⟫_ℝ = W.setInner W.boundary f.extendByZero g.extendByZero := by
  classical
  let _ : Fintype W.boundary := Fintype.ofFinite W.boundary
  rw [W.inner_boundarySpace_eq_finsum f g, finsum_eq_sum_of_fintype, setInner_def]
  let emb : W.boundary ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (∑ x : W.boundary, f x * g x * W.vertexMeasure x.1) =
      ∑ x ∈ (Finset.univ : Finset W.boundary).map emb,
        if x ∈ W.boundary then
          f.extendByZero x * g.extendByZero x * W.vertexMeasure x
        else 0 := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [emb, x.2]
  rw [hsub]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot ↦ ?_
  have hxB : x ∉ W.boundary := fun hxB ↦
    hxnot (Finset.mem_map.mpr ⟨⟨x, hxB⟩, Finset.mem_univ _, rfl⟩)
  simp only [hxB, ↓reduceIte]

/-- If $u, v : V \to \mathbb{R}$ restrict to $f, g \in \mathbb{R}^B$ on $B$, then
$\langle f, g \rangle_B = \langle u, v \rangle_B$. -/
theorem inner_boundarySpace_eq_setInner_of_eq (W : WeightedBoundaryGraph V)
    {f g : W.BoundarySpace} {u v : V → ℝ}
    (hu : ∀ x : W.boundary, u x.1 = f x) (hv : ∀ x : W.boundary, v x.1 = g x) :
    ⟪f, g⟫_ℝ = W.setInner W.boundary u v := by
  rw [W.inner_boundarySpace_eq_setInner f g, setInner_def, setInner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [f.extendByZero_of_mem hx, g.extendByZero_of_mem hx, hu ⟨x, hx⟩, hv ⟨x, hx⟩]
  · rfl

@[simp, grind =]
theorem inner_restrictBoundary_eq_setInner (W : WeightedBoundaryGraph V) (u v : V → ℝ) :
    ⟪W.restrictBoundary u, W.restrictBoundary v⟫_ℝ = W.setInner W.boundary u v :=
  W.inner_boundarySpace_eq_setInner_of_eq (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ordered-pair Dirichlet-form identity
$\langle du, dv \rangle = \frac{1}{2} \sum_{x, y \in V} (u(y) - u(x))(v(y) - v(x)) w_{xy}$. -/
theorem inner_differential_eq_half_sum (W : WeightedBoundaryGraph V) (u v : W.ZeroForms) :
    ⟪W.differential u, W.differential v⟫_ℝ =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (u y - u x) * (v y - v x) * W.weight x y := by
  rw [W.inner_oneForms_eq_half_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : W.graph.Adj x y
  · rw [W.differential_apply_of_adj u hadj, W.differential_apply_of_adj v hadj]
  · rw [W.differential_apply_of_not_adj u hadj, W.differential_apply_of_not_adj v hadj,
      W.weight_of_not_adj hadj]; ring

/-- Ordered-pair Dirichlet energy formula
$\langle du, du \rangle = \frac{1}{2} \sum_{x, y \in V} (u(y) - u(x))^2 w_{xy}$. -/
theorem inner_differential_self_eq_half_sum (W : WeightedBoundaryGraph V) (u : W.ZeroForms) :
    ⟪W.differential u, W.differential u⟫_ℝ =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, (u y - u x) ^ 2 * W.weight x y := by
  rw [W.inner_differential_eq_half_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit vertex formula $(d^* \alpha)(x) = -\frac{1}{m_x} \sum_{y \in V} \alpha(x, y) w_{xy}$
for the codifferential $d^*$. -/
theorem codifferential_apply (W : WeightedBoundaryGraph V) (α : W.OneForms) (x : V) :
    W.codifferential α x = -(W.vertexMeasure x)⁻¹ * ∑ y : V, α x y * W.weight x y := by
  let ψ : W.ZeroForms := ⟨fun z ↦ -(W.vertexMeasure z)⁻¹ * ∑ y : V, α z y * W.weight z y⟩
  suffices hEq : W.codifferential α = ψ from DFunLike.congr_fun hEq x
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [codifferential_def, LinearMap.adjoint_inner_left, W.inner_oneForms_eq_half_sum,
    W.inner_zeroForms_eq]
  have hdiff : (∑ z : V, ∑ y : V, α z y * W.differential u z y * W.weight z y) =
      ∑ z : V, ∑ y : V, α z y * (u y - u z) * W.weight z y :=
    Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      by_cases hadj : W.graph.Adj z y
      · rw [W.differential_apply_of_adj u hadj]
      · rw [W.differential_apply_of_not_adj u hadj, W.weight_of_not_adj hadj]; ring
  have hsplit : (∑ z : V, ∑ y : V, α z y * (u y - u z) * W.weight z y) =
      (∑ z : V, ∑ y : V, α z y * u y * W.weight z y) -
        ∑ z : V, ∑ y : V, α z y * u z * W.weight z y := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : (∑ z : V, ∑ y : V, α z y * u y * W.weight z y) =
      -(∑ z : V, ∑ y : V, α z y * u z * W.weight z y) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [α.skew_apply y z, W.weight_symm y z]; ring
  have hrhs : (∑ z : V, ψ z * u z * W.vertexMeasure z) =
      -(∑ z : V, ∑ y : V, α z y * u z * W.weight z y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmz : W.vertexMeasure z ≠ 0 := (W.vertexMeasure_pos z).ne'
    have hmul : ψ z * u z * W.vertexMeasure z = -((∑ y : V, α z y * W.weight z y) * u z) := by
      calc
        (-(W.vertexMeasure z)⁻¹ * ∑ y : V, α z y * W.weight z y) * u z * W.vertexMeasure z
          = -(((W.vertexMeasure z)⁻¹ * W.vertexMeasure z) *
              ((∑ y : V, α z y * W.weight z y) * u z)) := by ring
        _ = -((∑ y : V, α z y * W.weight z y) * u z) := by rw [inv_mul_cancel₀ hmz, one_mul]
    rw [hmul, Finset.sum_mul]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hdiff, hsplit, hswap, hrhs]; ring

/-- Explicit vertex formula $(\Delta u)(x) = \frac{1}{m_x} \sum_{y \in V} (u(y) - u(x)) w_{xy}$
for the Laplacian $\Delta = -d^* d$. -/
theorem laplacian_apply (W : WeightedBoundaryGraph V) (u : W.ZeroForms) (x : V) :
    W.laplacian u x = (W.vertexMeasure x)⁻¹ * ∑ y : V, (u y - u x) * W.weight x y := by
  rw [laplacian_def, LinearMap.neg_apply, LinearMap.comp_apply, ZeroForms.neg_apply,
    W.codifferential_apply, neg_mul, neg_neg]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : W.graph.Adj x y
  · rw [W.differential_apply_of_adj u hadj]
  · rw [W.differential_apply_of_not_adj u hadj, W.weight_of_not_adj hadj]; ring

/-- The outward normal derivative
$\frac{\partial u}{\partial n}(x) = \frac{1}{m_x} \sum_{y \in V} (u(x) - u(y)) w_{xy}$. -/
noncomputable def normalDeriv (W : WeightedBoundaryGraph V) (u : W.ZeroForms) (x : V) : ℝ :=
  (W.vertexMeasure x)⁻¹ * ∑ y : V, (u x - u y) * W.weight x y

lemma normalDeriv_def (W : WeightedBoundaryGraph V) (u : W.ZeroForms) (x : V) :
    W.normalDeriv u x = (W.vertexMeasure x)⁻¹ * ∑ y : V, (u x - u y) * W.weight x y := rfl

/-- Identity $\frac{\partial u}{\partial n}(x) = -(\Delta u)(x)$ relating the outward normal
derivative and the weighted graph Laplacian. -/
theorem normalDeriv_eq_neg_laplacian (W : WeightedBoundaryGraph V) (u : W.ZeroForms) (x : V) :
    W.normalDeriv u x = -W.laplacian u x := by
  rw [normalDeriv_def, W.laplacian_apply, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Discrete Green's formula**:
$\langle \Delta u, v \rangle_\Omega = -\langle du, dv \rangle +
\langle \frac{\partial u}{\partial n}, v \rangle_B$ for all $u, v \in A^0(G)$. -/
theorem green_formula (W : WeightedBoundaryGraph V) (u v : W.ZeroForms) :
    W.setInner W.interior (W.laplacian u) v =
      -⟪W.differential u, W.differential v⟫_ℝ +
        W.setInner W.boundary (W.normalDeriv u) v := by
  have hdecomp := W.setInner_interior_add_boundary (W.laplacian u) v
  rw [← W.inner_zeroForms_eq, W.inner_laplacian_left] at hdecomp
  have hbdry : W.setInner W.boundary (W.normalDeriv u) v =
      -W.setInner W.boundary (W.laplacian u) v := by
    rw [setInner_def, setInner_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs
    · rw [W.normalDeriv_eq_neg_laplacian]; ring
    · ring
  linarith

/-- When $B$ is an independent set ($E(B, B) = \emptyset$) and $x \in B$, the outward normal
derivative $\frac{\partial u}{\partial n}(x)$ sums exclusively over interior neighbors
$y \in \Omega$. -/
theorem normalDeriv_eq_sum_interior_of_isIndepSet (W : WeightedBoundaryGraph V)
    (u : W.ZeroForms) (hind : W.graph.IsIndepSet W.boundary) {x : V} (hx : x ∈ W.boundary) :
    W.normalDeriv u x =
      (W.vertexMeasure x)⁻¹ *
        ∑ y : V, if y ∈ W.interior then (u x - u y) * W.weight x y else 0 := by
  rw [normalDeriv_def]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ W.interior
  · simp only [hy, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    have hyB : y ∈ W.boundary := by simpa using hy
    by_cases hxy : x = y
    · subst hxy; rw [W.weight_self, mul_zero]
    · rw [W.weight_of_not_adj (hind hx hyB hxy), mul_zero]

end WeightedBoundaryGraph

end FintypeEvaluations

/-! ### Unoriented Edge-Set Sums and Dirichlet Harmonic Extensions -/

section EdgeSumsAndHarmonicExtension

variable {V : Type*} [Finite V]

namespace WeightedBoundaryGraph

/-- Unoriented edge-sum formula
$\langle \alpha, \beta \rangle = \sum_{\{x, y\} \in E(G)} \alpha(x, y) \beta(x, y) w_{\{x, y\}}$
for the inner product on $A^1(G)$. -/
theorem inner_oneForms_eq_sum_edgeSet (W : WeightedBoundaryGraph V) (α β : W.OneForms) :
    ⟪α, β⟫_ℝ = ∑ᶠ e : W.graph.edgeSet,
      Sym2.lift ⟨fun x y ↦ α x y * β x y,
        fun x y ↦ by dsimp only; rw [α.skew_apply x y, β.skew_apply x y]; ring⟩ e.1 *
        W.edgeWeight e := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W.graph.edgeSet := Fintype.ofFinite W.graph.edgeSet
  rw [W.inner_oneForms_eq_half_sum α β, finsum_eq_sum_of_fintype]
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦ α x y * β x y,
    fun x y ↦ by dsimp only; rw [α.skew_apply x y, β.skew_apply x y]; ring⟩
  let D : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ W.graph.Adj p.1 p.2)
  have hsumD : (∑ x : V, ∑ y : V, α x y * β x y * W.weight x y) =
      ∑ p ∈ D, α p.1 p.2 * β p.1 p.2 * W.weight p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hadj
    · rfl
    · rw [W.weight_of_not_adj hadj, mul_zero]
  have hdouble : (∑ p ∈ D, α p.1 p.2 * β p.1 p.2 * W.weight p.1 p.2) =
      2 * ∑ e : W.graph.edgeSet, f e.1 * W.edgeWeight e := by
    let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
    let emb : W.graph.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
    let E : Finset (Sym2 V) := (Finset.univ : Finset W.graph.edgeSet).map emb
    have hmaps : ∀ p ∈ D, g p ∈ E := fun p hp ↦
      Finset.mem_map.mpr ⟨⟨s(p.1, p.2), W.graph.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2⟩,
        Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hmap : (∑ e : W.graph.edgeSet, f e.1 * W.edgeWeight e) =
        ∑ s ∈ E, if hs : s ∈ W.graph.edgeSet then f s * W.edgeWeight ⟨s, hs⟩ else 0 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [emb, e.2]
    rw [hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hsE ↦ ?_
    obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_map.mp hsE
    simp only [emb, Function.Embedding.coeFn_mk, hs, ↓reduceDIte]
    induction s using Sym2.ind with
    | _ x y =>
      have hadj : W.graph.Adj x y := W.graph.mem_edgeSet.mp hs
      have hfib : D.filter (fun p ↦ g p = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨u, v⟩
        simp only [D, g, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff',
          Prod.swap_prod_mk]
        exact ⟨fun h ↦ h.2, fun h ↦ h.elim
          (fun ⟨hu, hv⟩ ↦ ⟨hu ▸ hv ▸ hadj, Or.inl ⟨hu, hv⟩⟩)
          (fun ⟨hu, hv⟩ ↦ ⟨hu ▸ hv ▸ hadj.symm, Or.inr ⟨hu, hv⟩⟩)⟩
      rw [hfib, Finset.sum_pair (fun h ↦ W.graph.ne_of_adj hadj (Prod.mk.inj h).1)]
      change α x y * β x y * W.weight x y + α y x * β y x * W.weight y x =
        2 * ((α x y * β x y) * W.edgeWeight ⟨s(x, y), hs⟩)
      rw [α.skew_apply y x, β.skew_apply y x, W.weight_symm y x, W.weight_of_adj hadj]; ring
  change (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, α x y * β x y * W.weight x y =
    ∑ e : W.graph.edgeSet, f e.1 * W.edgeWeight e
  rw [hsumD, hdouble]; ring

/-- Unoriented edge-sum Dirichlet energy formula
$\langle du, du \rangle = \sum_{e = \{x, y\} \in E(G)} (u(x) - u(y))^2 w_e$. -/
theorem inner_differential_self_eq_finsum_edgeSet (W : WeightedBoundaryGraph V)
    (u : W.ZeroForms) :
    ⟪W.differential u, W.differential u⟫_ℝ = ∑ᶠ e : W.graph.edgeSet,
      Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun x y ↦ by dsimp only; ring⟩ e.1 *
        W.edgeWeight e := by
  rw [W.inner_oneForms_eq_sum_edgeSet]
  refine finsum_congr fun ⟨s, hs⟩ ↦ ?_
  induction s using Sym2.ind with
  | _ x y =>
    have hadj : W.graph.Adj x y := W.graph.mem_edgeSet.mp hs
    change W.differential u x y * W.differential u x y * W.edgeWeight ⟨s(x, y), hs⟩ =
      (u x - u y) ^ 2 * W.edgeWeight ⟨s(x, y), hs⟩
    rw [W.differential_apply_of_adj u hadj]; ring

/-- A $0$-form $u \in A^0(G)$ is a harmonic extension of $f \in \mathbb{R}^B$ if $\Delta u = 0$ on
the interior $\Omega = V \setminus B$ and $u|_B = f$. -/
def IsHarmonicExtension (W : WeightedBoundaryGraph V) (f : W.BoundarySpace)
    (u : W.ZeroForms) : Prop :=
  (∀ x ∈ W.interior, W.laplacian u x = 0) ∧ ∀ x : W.boundary, u x.1 = f x

lemma isHarmonicExtension_def (W : WeightedBoundaryGraph V) (f : W.BoundarySpace)
    (u : W.ZeroForms) :
    W.IsHarmonicExtension f u ↔
      (∀ x ∈ W.interior, W.laplacian u x = 0) ∧ ∀ x : W.boundary, u x.1 = f x := Iff.rfl

@[simp, grind =]
theorem isHarmonicExtension_iff {W : WeightedBoundaryGraph V} {f : W.BoundarySpace}
    {u : W.ZeroForms} :
    W.IsHarmonicExtension f u ↔
      (∀ x ∈ W.interior, W.laplacian u x = 0) ∧ ∀ x : W.boundary, u x.1 = f x := Iff.rfl

private noncomputable def dirichletOperator (W : WeightedBoundaryGraph V) :
    W.ZeroForms →ₗ[ℝ] W.ZeroForms where
  toFun u := ⟨fun x ↦ if x ∈ W.boundary then u x else -W.laplacian u x⟩
  map_add' u v := by
    ext x
    simp only [ZeroForms.mk_apply, ZeroForms.add_apply, map_add]
    split_ifs <;> ring
  map_smul' c u := by
    ext x
    simp only [ZeroForms.mk_apply, ZeroForms.smul_apply, map_smul, RingHom.id_apply]
    split_ifs <;> ring

private lemma dirichletOperator_eq_extendByZero_iff (W : WeightedBoundaryGraph V)
    (f : W.BoundarySpace) (u : W.ZeroForms) :
    dirichletOperator W u = ⟨f.extendByZero⟩ ↔ W.IsHarmonicExtension f u := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩, fun ⟨hint, hbdry⟩ ↦ ?_⟩
  · have hxB : x ∉ W.boundary := W.mem_interior_iff.mp hx
    have hval := DFunLike.congr_fun h x
    change (if x ∈ W.boundary then u x else -W.laplacian u x) = f.extendByZero x at hval
    simp only [hxB, ↓reduceIte, f.extendByZero_of_notMem hxB, neg_eq_zero] at hval
    exact hval
  · have hval := DFunLike.congr_fun h x.1
    change (if x.1 ∈ W.boundary then u x.1 else -W.laplacian u x.1) = f.extendByZero x.1 at hval
    simp only [x.2, ↓reduceIte, f.extendByZero_coe x] at hval
    exact hval
  · ext x
    change (if x ∈ W.boundary then u x else -W.laplacian u x) = f.extendByZero x
    by_cases hx : x ∈ W.boundary
    · simp only [hx, ↓reduceIte, f.extendByZero_of_mem hx, hbdry ⟨x, hx⟩]
    · simp only [hx, ↓reduceIte, f.extendByZero_of_notMem hx,
        hint x (W.mem_interior_iff.mpr hx), neg_zero]

private lemma dirichletOperator_bijective (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : W.boundary.Nonempty) :
    Function.Bijective (dirichletOperator W) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hinj : Function.Injective (dirichletOperator W) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hzero : W.IsHarmonicExtension 0 u := by
      refine (dirichletOperator_eq_extendByZero_iff W 0 u).mp ?_
      rw [hu]; ext x; simp only [ZeroForms.zero_apply, ZeroForms.mk_apply]
      by_cases hx : x ∈ W.boundary
      · rw [BoundarySpace.extendByZero_of_mem _ hx, BoundarySpace.zero_apply]
      · rw [BoundarySpace.extendByZero_of_notMem _ hx]
    have hgreen := W.green_formula u u
    have hint0 : W.setInner W.interior (W.laplacian u) u = 0 := by
      rw [setInner_def]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · rw [hzero.1 x hx, zero_mul, zero_mul]
      · rfl
    have hbdry0 : W.setInner W.boundary (W.normalDeriv u) u = 0 := by
      rw [setInner_def]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · have hux : u x = 0 := by simpa using hzero.2 ⟨x, hx⟩
        rw [hux, mul_zero, zero_mul]
      · rfl
    rw [hint0, hbdry0, add_zero, eq_comm, neg_eq_zero, inner_self_eq_zero] at hgreen
    obtain ⟨c, hc⟩ := (W.differential_eq_zero_iff_const_of_connected hconn u).mp hgreen
    obtain ⟨x₀, hx₀⟩ := hB
    have hc0 : c = 0 := by
      have hux₀ : u x₀ = 0 := by simpa using hzero.2 ⟨x₀, hx₀⟩
      rw [← hc x₀, hux₀]
    ext x
    rw [hc x, hc0, ZeroForms.zero_apply]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Existence and uniqueness of Dirichlet harmonic extensions**: on a connected finite weighted
graph with nonempty boundary $B$, every boundary function $f \in \mathbb{R}^B$ admits a unique
harmonic extension $u_f \in A^0(G)$. -/
theorem existsUnique_isHarmonicExtension (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : W.boundary.Nonempty) (f : W.BoundarySpace) :
    ∃! u : W.ZeroForms, W.IsHarmonicExtension f u := by
  simp_rw [← dirichletOperator_eq_extendByZero_iff W]
  exact (dirichletOperator_bijective W hconn hB).existsUnique ⟨f.extendByZero⟩

/-- Existence of a harmonic extension $u_f \in A^0(G)$ for every $f \in \mathbb{R}^B$ on a
connected finite weighted graph (without assuming $B$ is nonempty). -/
theorem exists_isHarmonicExtension (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (f : W.BoundarySpace) :
    ∃ u : W.ZeroForms, W.IsHarmonicExtension f u := by
  by_cases hB : W.boundary.Nonempty
  · exact (W.existsUnique_isHarmonicExtension hconn hB f).exists
  · exact ⟨0, fun x _ ↦ by rw [map_zero, ZeroForms.zero_apply],
      fun x ↦ False.elim (hB ⟨x.1, x.2⟩)⟩

/-- The linear harmonic extension operator $\mathbb{R}^B \toₗ[\mathbb{R}] A^0(G)$, sending
$f \in \mathbb{R}^B$ to $0$ when $B = \emptyset$ and to the unique harmonic extension $u_f$ when
$B \neq \emptyset$. -/
noncomputable def harmonicExtension (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) : W.BoundarySpace →ₗ[ℝ] W.ZeroForms where
  toFun f :=
    if hB : W.boundary.Nonempty then
      (W.existsUnique_isHarmonicExtension hconn hB f).choose
    else 0
  map_add' f g := by
    by_cases hB : W.boundary.Nonempty
    · simp only [hB, ↓reduceDIte]
      have hf := (W.existsUnique_isHarmonicExtension hconn hB f).choose_spec.1
      have hg := (W.existsUnique_isHarmonicExtension hconn hB g).choose_spec.1
      have hfg : W.IsHarmonicExtension (f + g)
          ((W.existsUnique_isHarmonicExtension hconn hB f).choose +
            (W.existsUnique_isHarmonicExtension hconn hB g).choose) :=
        ⟨fun x hx ↦ by rw [map_add, ZeroForms.add_apply, hf.1 x hx, hg.1 x hx, add_zero],
          fun x ↦ by rw [ZeroForms.add_apply, hf.2 x, hg.2 x, BoundarySpace.add_apply]⟩
      exact (W.existsUnique_isHarmonicExtension hconn hB (f + g)).unique
        (W.existsUnique_isHarmonicExtension hconn hB (f + g)).choose_spec.1 hfg
    · simp [hB]
  map_smul' c f := by
    by_cases hB : W.boundary.Nonempty
    · simp only [hB, ↓reduceDIte, RingHom.id_apply]
      have hf := (W.existsUnique_isHarmonicExtension hconn hB f).choose_spec.1
      have hcf : W.IsHarmonicExtension (c • f)
          (c • (W.existsUnique_isHarmonicExtension hconn hB f).choose) :=
        ⟨fun x hx ↦ by rw [map_smul, ZeroForms.smul_apply, hf.1 x hx, mul_zero],
          fun x ↦ by rw [ZeroForms.smul_apply, hf.2 x, BoundarySpace.smul_apply]⟩
      exact (W.existsUnique_isHarmonicExtension hconn hB (c • f)).unique
        (W.existsUnique_isHarmonicExtension hconn hB (c • f)).choose_spec.1 hcf
    · simp [hB]

/-- For every $f \in \mathbb{R}^B$, `W.harmonicExtension hconn f` is a harmonic extension of $f$. -/
theorem isHarmonicExtension_harmonicExtension (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (f : W.BoundarySpace) :
    W.IsHarmonicExtension f (W.harmonicExtension hconn f) := by
  by_cases hB : W.boundary.Nonempty
  · have hdef : W.harmonicExtension hconn f =
        (W.existsUnique_isHarmonicExtension hconn hB f).choose := by
      change (if h : W.boundary.Nonempty then
        (W.existsUnique_isHarmonicExtension hconn h f).choose else 0) = _
      simp only [hB, ↓reduceDIte]
    rw [hdef]; exact (W.existsUnique_isHarmonicExtension hconn hB f).choose_spec.1
  · have hdef : W.harmonicExtension hconn f = 0 := by
      change (if h : W.boundary.Nonempty then
        (W.existsUnique_isHarmonicExtension hconn h f).choose else 0) = 0
      simp only [hB, ↓reduceDIte]
    rw [hdef]
    exact ⟨fun x _ ↦ by rw [map_zero, ZeroForms.zero_apply], fun x ↦ False.elim (hB ⟨x.1, x.2⟩)⟩

@[simp, grind =]
theorem harmonicExtension_apply_boundary (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (f : W.BoundarySpace) (x : W.boundary) :
    W.harmonicExtension hconn f x.1 = f x :=
  (W.isHarmonicExtension_harmonicExtension hconn f).2 x

/-- The harmonic extension $u_f$ satisfies $\Delta u_f(x) = 0$ at every interior vertex
$x \in \Omega$. -/
theorem laplacian_harmonicExtension_of_mem_interior (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (f : W.BoundarySpace) {x : V} (hx : x ∈ W.interior) :
    W.laplacian (W.harmonicExtension hconn f) x = 0 :=
  (W.isHarmonicExtension_harmonicExtension hconn f).1 x hx

/-- When $B$ is nonempty, any harmonic extension $u$ of $f$ coincides with
`W.harmonicExtension hconn f`. -/
theorem harmonicExtension_eq_of_isHarmonicExtension (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : W.boundary.Nonempty)
    {f : W.BoundarySpace} {u : W.ZeroForms} (hu : W.IsHarmonicExtension f u) :
    W.harmonicExtension hconn f = u :=
  (W.existsUnique_isHarmonicExtension hconn hB f).unique
    (W.isHarmonicExtension_harmonicExtension hconn f) hu

/-- When $B$ is nonempty, the harmonic extension of the constant boundary function $c$ is the
constant function $c$ on all of $V$. -/
theorem harmonicExtension_constBoundary (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : W.boundary.Nonempty) (c : ℝ) (x : V) :
    W.harmonicExtension hconn (W.constBoundary c) x = c := by
  let _ : Fintype V := Fintype.ofFinite V
  let u : W.ZeroForms := ⟨fun _ ↦ c⟩
  have hu : W.IsHarmonicExtension (W.constBoundary c) u :=
    ⟨fun y _ ↦ by rw [W.laplacian_apply]; simp [u], fun _ ↦ rfl⟩
  rw [W.harmonicExtension_eq_of_isHarmonicExtension hconn hB hu]; rfl

end WeightedBoundaryGraph

end EdgeSumsAndHarmonicExtension

end Papers.arxiv_2504_07361
