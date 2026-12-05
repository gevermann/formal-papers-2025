module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Liu, "Fiber Bundle Networks: A
   Geometric Machine Learning Paradigm", arXiv:2512.01151 (v1),
   https://arxiv.org/abs/2512.01151v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2512_01151.BundleAndMetric

/-!
# Sections, Prototypes, and Variational Energy Functional

Formalizes Sections 3.4–3.6 and the convexity properties noted in Section 5 of Dong Liu,
*Fiber Bundle Networks: A Geometric Machine Learning Paradigm* (`arXiv:2512.01151v1`), building on
the shared definitions in `Defs.lean` and Riemannian bundle structures in `BundleAndMetric.lean`:
1. Fiber membership of bundle sections $s : C \to \mathcal{E}$ (Definition 3.2) and intra-class
   optimality of class-mean initialization $s^{(0)}(c) = \frac{1}{|D_c|} \sum_{v_i : c_i = c} v_i$
   both at the prototype and bundle-section levels.
2. Nonnegativity and normalization of semantic adjacency edge weights $w_{ij}$ induced by
   `InnerProductSpace.cosineSimilarity`, membership characterization of the semantic graph
   $\mathcal{E}_{\mathrm{sem}}$, and expansion of $E_{\mathrm{tension}}$.
3. Convexity of $E_{\mathrm{attachment}}$ and $E_{\mathrm{tension}}$ with respect to sections $s$
   and log-metric parameters $\theta$, boundedness and non-convexity of $E_{\mathrm{repulsion}}$,
   joint differentiability of $E[s, G(\theta)]$ away from prototype collisions, and Fréchet and
   componentwise stationarity at local minimizers.

## Main declarations
- `Papers.arxiv_2512_01151.section_mem_fiber`: every bundle section maps $c$ into $F_c$.
- `Papers.arxiv_2512_01151.initPrototype_minimizes_intraClass`,
  `Papers.arxiv_2512_01151.initSection_minimizes_intraClass`: intra-class squared Riemannian
  distance optimality of $s^{(0)}$ for prototypes and bundle sections.
- `Papers.arxiv_2512_01151.normalizedEdgeWeight_cosineSimilarity_nonneg`,
  `Papers.arxiv_2512_01151.sum_normalizedEdgeWeight_eq_one`,
  `Papers.arxiv_2512_01151.mem_semanticEdges_iff`,
  `Papers.arxiv_2512_01151.tensionEnergy_semantic`: semantic graph weights and tension expansion.
- `Papers.arxiv_2512_01151.convexOn_attachmentEnergy_section`,
  `Papers.arxiv_2512_01151.convexOn_tensionEnergy_section`,
  `Papers.arxiv_2512_01151.convexOn_attachmentEnergy_logMetric`,
  `Papers.arxiv_2512_01151.convexOn_tensionEnergy_logMetric`: convexity of attachment and
  tension energies in $s$ and $\theta$ (Section 5).
- `Papers.arxiv_2512_01151.not_convexOn_repulsionEnergy_section`: non-convexity of
  $s \mapsto E_{\mathrm{repulsion}}[s, G]$ on prototype configurations (Section 5).
- `Papers.arxiv_2512_01151.differentiableAt_expVariationalEnergy`: joint Fréchet
  differentiability of $(s, \theta) \mapsto E[s, G(\theta)]$ away from prototype collisions.
- `Papers.arxiv_2512_01151.fderiv_variationalEnergy_section_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2512_01151.fderiv_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2512_01151.fderiv_prototype_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2512_01151.partial_s_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `Papers.arxiv_2512_01151.partial_theta_expVariationalEnergy_eq_zero_of_isLocalMin`:
  first-order variational optimality conditions at local minimizers (Sections 3.5–3.6).

## Source correspondence
- Definition 3.2 (`main.tex:197-199`): `section_mem_fiber`.
- Section 3.4 (`main.tex:205-208`): `initPrototype_minimizes_intraClass`,
  `initSection_minimizes_intraClass`.
- Section 3.5 (`main.tex:215-263`): `normalizedEdgeWeight_nonneg`,
  `normalizedEdgeWeight_cosineSimilarity_nonneg`, `sum_normalizedEdgeWeight_eq_one`,
  `mem_semanticEdges_iff`, `tensionEnergy_semantic`,
  `fderiv_variationalEnergy_section_eq_zero_of_isLocalMin`,
  `fderiv_prototype_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `partial_s_expVariationalEnergy_eq_zero_of_isLocalMin`.
- Section 3.6 & Section 5 (`main.tex:267-279`, `main.tex:335`):
  `convexOn_attachmentEnergy_section`, `convexOn_tensionEnergy_section`,
  `convexOn_attachmentEnergy_logMetric`, `convexOn_tensionEnergy_logMetric`,
  `repulsionEnergy_le`, `not_convexOn_repulsionEnergy_section`,
  `differentiableAt_expVariationalEnergy`, `fderiv_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `fderiv_prototype_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `partial_s_expVariationalEnergy_eq_zero_of_isLocalMin`,
  `partial_theta_expVariationalEnergy_eq_zero_of_isLocalMin`.

## Formalization Notes
None.
-/

public section

open Set Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2512_01151

/-! ### 1. Bundle Sections and Prototype Initialization (Section 3.4, Definition 3.2) -/

section SectionsAndPrototypes

/-- Every value $s(c)$ of a bundle section lies in the fiber $F_c = \{c\} \times \mathbb{R}^d$. -/
theorem section_mem_fiber {C : Type*} {d : ℕ} (s : BundleSection C d) (c : C) :
    s.1 c ∈ bundleFiber c := by
  rw [mem_bundleFiber_iff]
  exact congrFun s.2 c

private lemma sum_sq_sub_mean_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (x : ι → ℝ)
    (y : ℝ) :
    ∑ i ∈ S, (x i - ((S.card : ℝ)⁻¹ * ∑ k ∈ S, x k)) ^ 2 ≤ ∑ i ∈ S, (x i - y) ^ 2 := by
  set μ : ℝ := (S.card : ℝ)⁻¹ * ∑ k ∈ S, x k
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hsum_dev : ∑ i ∈ S, (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [μ, mul_inv_cancel_left₀ hcard, sub_self]
  have hdecomp : ∑ i ∈ S, (x i - y) ^ 2 =
      ∑ i ∈ S, (x i - μ) ^ 2 + (S.card : ℝ) * (μ - y) ^ 2 := by
    have hterm : ∀ i ∈ S, (x i - y) ^ 2 = (x i - μ) ^ 2 + 2 * (μ - y) * (x i - μ) + (μ - y) ^ 2 :=
      fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_dev, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hnonneg : 0 ≤ (S.card : ℝ) * (μ - y) ^ 2 := by positivity
  linarith

/-- For every nonempty class $D_c$ and nonnegative diagonal metric weights $a_j \ge 0$, the
class-mean prototype $s^{(0)}(c)$ minimizes the intra-class sum of squared Riemannian distances
$\sum_{i \in D_c} d_G^2(v_i, v)$. -/
theorem initPrototype_minimizes_intraClass {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) {c : C} (hc : (classIndices D c).Nonempty)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i ∈ classIndices D c, riemannianDistSq a (D i).2 (initPrototype D c) ≤
      ∑ i ∈ classIndices D c, riemannianDistSq a (D i).2 v := by
  simp only [riemannianDistSq_def]
  rw [Finset.sum_comm, Finset.sum_comm (s := classIndices D c)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ha j)
  have hcoord : (initPrototype D c).ofLp j =
      ((classIndices D c).card : ℝ)⁻¹ * ∑ k ∈ classIndices D c, (D k).2.ofLp j := by
    rw [initPrototype_def]
    simp
  rw [hcoord]
  exact sum_sq_sub_mean_le (classIndices D c) hc (fun i ↦ (D i).2.ofLp j) (v.ofLp j)

/-- For every nonempty class $D_c$ and nonnegative diagonal metric weights $a_j \ge 0$, the
class-mean bundle section $s^{(0)}$ minimizes the intra-class sum of squared Riemannian distances
$\sum_{i \in D_c} d_G^2(v_i, s(c)_2)$ over all bundle sections `s : BundleSection C d`
(Section 3.4, Definition 3.2, Equation (14)). -/
theorem initSection_minimizes_intraClass {M : ℕ} {C : Type*} [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) {c : C} (hc : (classIndices D c).Nonempty)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) (s : BundleSection C d) :
    ∑ i ∈ classIndices D c, riemannianDistSq a (D i).2 ((initSection D).1 c).2 ≤
      ∑ i ∈ classIndices D c, riemannianDistSq a (D i).2 (s.1 c).2 := by
  rw [initSection_def, sectionEquivPrototype_symm_apply]
  exact initPrototype_minimizes_intraClass D hc ha (s.1 c).2

end SectionsAndPrototypes

/-! ### 2. Semantic Similarity and Variational Energy Functional (Section 3.5) -/

section VariationalEnergy

theorem normalizedEdgeWeight_nonneg {C : Type*} {sim : C → C → ℝ}
    {neighbors : C → Finset C} {c₁ c₂ : C}
    (h12 : 0 ≤ sim c₁ c₂) (hall : ∀ c₃ ∈ neighbors c₁, 0 ≤ sim c₁ c₃) :
    0 ≤ normalizedEdgeWeight sim neighbors c₁ c₂ := by
  rw [normalizedEdgeWeight_def]
  exact div_nonneg h12 (Finset.sum_nonneg hall)

/-- Nonnegativity of normalized semantic edge weights $w_{ij}$ induced by category-embedding
cosine similarity `InnerProductSpace.cosineSimilarity` whenever neighborhood similarities are
nonnegative (Section 3.5, Equation (18)). -/
theorem normalizedEdgeWeight_cosineSimilarity_nonneg {C E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (emb : C → E) (neighbors : C → Finset C) {c₁ c₂ : C}
    (h12 : 0 ≤ InnerProductSpace.cosineSimilarity (emb c₁) (emb c₂))
    (hall : ∀ c₃ ∈ neighbors c₁,
      0 ≤ InnerProductSpace.cosineSimilarity (emb c₁) (emb c₃)) :
    0 ≤ normalizedEdgeWeight
      (fun x y ↦ InnerProductSpace.cosineSimilarity (emb x) (emb y)) neighbors c₁ c₂ :=
  normalizedEdgeWeight_nonneg h12 hall

theorem sum_normalizedEdgeWeight_eq_one {C : Type*} (sim : C → C → ℝ)
    (neighbors : C → Finset C) {c₁ : C}
    (hsum : ∑ c₃ ∈ neighbors c₁, sim c₁ c₃ ≠ 0) :
    ∑ c₂ ∈ neighbors c₁, normalizedEdgeWeight sim neighbors c₁ c₂ = 1 := by
  simp_rw [normalizedEdgeWeight_def]
  rw [← Finset.sum_div, div_self hsum]

/-- Membership characterization for `semanticEdges`: $(c_1, c_2) \in \mathcal{E}_{\mathrm{sem}}$
if and only if $c_2 \in N(c_1)$ (Section 3.5, Equation (18)). -/
@[simp] lemma mem_semanticEdges_iff {C : Type*} [Fintype C] [DecidableEq C]
    (neighbors : C → Finset C) (e : C × C) :
    e ∈ semanticEdges neighbors ↔ e.2 ∈ neighbors e.1 := by
  rw [semanticEdges_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨c₁, c₂, hc₂, rfl, rfl⟩
    exact hc₂
  · intro h
    exact ⟨e.1, e.2, h, rfl, rfl⟩

/-- Expansion of the semantic tension energy over `semanticEdges neighbors` with normalized
weights $w_{ij}$ into an explicit double sum over categories and their neighbors
(Section 3.5, Equations (17)–(18)). -/
theorem tensionEnergy_semantic {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
    (sim : C → C → ℝ) (neighbors : C → Finset C) (a : Fin d → ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    tensionEnergy (semanticEdges neighbors)
      (fun e ↦ normalizedEdgeWeight sim neighbors e.1 e.2) a s =
      ∑ c₁ : C, ∑ c₂ ∈ neighbors c₁,
        normalizedEdgeWeight sim neighbors c₁ c₂ * riemannianDistSq a (s c₁) (s c₂) := by
  rw [tensionEnergy_def, semanticEdges_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact (Prod.mk.inj hxy).2
  · intro c₁ _ c₁' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨c₂, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨c₂', _, h⟩
    exact hne (Prod.mk.inj h).1.symm

end VariationalEnergy

/-! ### 3. Convexity and First-Order Stationarity (Sections 3.5–3.6 & 5) -/

section ConvexityAndStationarity

private lemma convexOn_sq_real : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
  Even.convexOn_pow (by decide : Even 2)

private lemma convexOn_finset_sum {X ι : Type*} [AddCommMonoid X] [Module ℝ X]
    (S : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ S, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ S, f i x) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hfi := (hf i hi).2 (mem_univ x) (mem_univ y) hα hβ hαβ
  simpa only [smul_eq_mul] using hfi

/-- For fixed nonnegative diagonal weights $a_j \ge 0$, the attachment energy
$s \mapsto E_{\mathrm{attachment}}[s, G]$ is convex on the space of sections (Section 5). -/
theorem convexOn_attachmentEnergy_section {M : ℕ} {C : Type*} {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ConvexOn ℝ Set.univ (fun s : C → EuclideanSpace ℝ (Fin d) ↦ attachmentEnergy D a s) := by
  have hterm : ∀ (i : Fin M) (j : Fin d),
      ConvexOn ℝ Set.univ (fun s : C → EuclideanSpace ℝ (Fin d) ↦
        a j * ((D i).2.ofLp j - (s (D i).1).ofLp j) ^ 2) := by
    intro i j
    refine ⟨convex_univ, fun s₁ _ s₂ _ α β hα hβ hαβ ↦ ?_⟩
    have hlin : (D i).2.ofLp j - ((α • s₁ + β • s₂) (D i).1).ofLp j =
        α * ((D i).2.ofLp j - (s₁ (D i).1).ofLp j) +
          β * ((D i).2.ofLp j - (s₂ (D i).1).ofLp j) := by
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (D i).2.ofLp j - (α * (s₁ (D i).1).ofLp j + β * (s₂ (D i).1).ofLp j)
          = (α + β) * (D i).2.ofLp j - (α * (s₁ (D i).1).ofLp j + β * (s₂ (D i).1).ofLp j) := by
            rw [hαβ, one_mul]
        _ = α * ((D i).2.ofLp j - (s₁ (D i).1).ofLp j) +
              β * ((D i).2.ofLp j - (s₂ (D i).1).ofLp j) := by ring
    have hsq := convexOn_sq_real.2
      (mem_univ ((D i).2.ofLp j - (s₁ (D i).1).ofLp j))
      (mem_univ ((D i).2.ofLp j - (s₂ (D i).1).ofLp j)) hα hβ hαβ
    dsimp only [smul_eq_mul] at hsq ⊢
    rw [hlin]
    calc a j * (α * ((D i).2.ofLp j - (s₁ (D i).1).ofLp j) +
          β * ((D i).2.ofLp j - (s₂ (D i).1).ofLp j)) ^ 2
        ≤ a j * (α * ((D i).2.ofLp j - (s₁ (D i).1).ofLp j) ^ 2 +
            β * ((D i).2.ofLp j - (s₂ (D i).1).ofLp j) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (ha j)
      _ = α * (a j * ((D i).2.ofLp j - (s₁ (D i).1).ofLp j) ^ 2) +
            β * (a j * ((D i).2.ofLp j - (s₂ (D i).1).ofLp j) ^ 2) := by ring
  have hsum : ConvexOn ℝ Set.univ
      (fun s : C → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin M, ∑ j : Fin d, a j * ((D i).2.ofLp j - (s (D i).1).ofLp j) ^ 2) :=
    convexOn_finset_sum Finset.univ fun i _ ↦
      convexOn_finset_sum Finset.univ fun j _ ↦ hterm i j
  simpa [attachmentEnergy_def, riemannianDistSq_def] using
    hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- For fixed nonnegative weights $a_j \ge 0$ and nonnegative edge weights $w_{ij} \ge 0$,
the tension energy $s \mapsto E_{\mathrm{tension}}[s, G]$ is convex on sections (Section 5). -/
theorem convexOn_tensionEnergy_section {C : Type*} {d : ℕ}
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    {a : Fin d → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ConvexOn ℝ Set.univ (fun s : C → EuclideanSpace ℝ (Fin d) ↦ tensionEnergy edges w a s) := by
  have hterm : ∀ (e : C × C) (j : Fin d),
      ConvexOn ℝ Set.univ
        (fun s : C → EuclideanSpace ℝ (Fin d) ↦ a j * ((s e.1).ofLp j - (s e.2).ofLp j) ^ 2) := by
    intro e j
    refine ⟨convex_univ, fun s₁ _ s₂ _ α β hα hβ hαβ ↦ ?_⟩
    have hlin : ((α • s₁ + β • s₂) e.1).ofLp j - ((α • s₁ + β • s₂) e.2).ofLp j =
        α * ((s₁ e.1).ofLp j - (s₁ e.2).ofLp j) +
          β * ((s₂ e.1).ofLp j - (s₂ e.2).ofLp j) := by
      simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hsq := convexOn_sq_real.2
      (mem_univ ((s₁ e.1).ofLp j - (s₁ e.2).ofLp j))
      (mem_univ ((s₂ e.1).ofLp j - (s₂ e.2).ofLp j)) hα hβ hαβ
    dsimp only [smul_eq_mul] at hsq ⊢
    rw [hlin]
    calc a j * (α * ((s₁ e.1).ofLp j - (s₁ e.2).ofLp j) +
          β * ((s₂ e.1).ofLp j - (s₂ e.2).ofLp j)) ^ 2
        ≤ a j * (α * ((s₁ e.1).ofLp j - (s₁ e.2).ofLp j) ^ 2 +
            β * ((s₂ e.1).ofLp j - (s₂ e.2).ofLp j) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (ha j)
      _ = α * (a j * ((s₁ e.1).ofLp j - (s₁ e.2).ofLp j) ^ 2) +
            β * (a j * ((s₂ e.1).ofLp j - (s₂ e.2).ofLp j) ^ 2) := by ring
  have hsum : ConvexOn ℝ Set.univ
      (fun s : C → EuclideanSpace ℝ (Fin d) ↦
        ∑ e ∈ edges, w e * ∑ j : Fin d, a j * ((s e.1).ofLp j - (s e.2).ofLp j) ^ 2) :=
    convexOn_finset_sum edges fun e he ↦
      (convexOn_finset_sum Finset.univ fun j _ ↦ hterm e j).smul (hw e he)
  simpa [tensionEnergy_def, riemannianDistSq_def] using hsum

/-- For fixed prototypes $s$, the attachment energy
$\theta \mapsto E_{\mathrm{attachment}}[s, G(\theta)]$ is convex in the log-metric parameters
$\theta \in \mathbb{R}^d$ (Section 5). -/
theorem convexOn_attachmentEnergy_logMetric {M : ℕ} {C : Type*} {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (s : C → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin d) ↦ attachmentEnergy D (metricWeights θ) s) := by
  have hcoord : ∀ j : Fin d,
      ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (θ.ofLp j)) := by
    intro j
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ α β hα hβ hαβ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hα hβ hαβ
  have hsum : ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin M, ∑ j : Fin d,
          Real.exp (θ.ofLp j) * ((D i).2.ofLp j - (s (D i).1).ofLp j) ^ 2) := by
    refine convexOn_finset_sum Finset.univ fun i _ ↦
      convexOn_finset_sum Finset.univ fun j _ ↦ ?_
    simpa [mul_comm] using (hcoord j).smul (sq_nonneg ((D i).2.ofLp j - (s (D i).1).ofLp j))
  simpa [attachmentEnergy_def, riemannianDistSq_def, metricWeights_def] using
    hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- For fixed prototypes $s$ and nonnegative edge weights $w_{ij} \ge 0$, the tension energy
$\theta \mapsto E_{\mathrm{tension}}[s, G(\theta)]$ is convex in $\theta \in \mathbb{R}^d$
(Section 5). -/
theorem convexOn_tensionEnergy_logMetric {C : Type*} {d : ℕ}
    (edges : Finset (C × C)) {w : C × C → ℝ} (hw : ∀ e ∈ edges, 0 ≤ w e)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin d) ↦ tensionEnergy edges w (metricWeights θ) s) := by
  have hcoord : ∀ j : Fin d,
      ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (θ.ofLp j)) := by
    intro j
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ α β hα hβ hαβ ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hα hβ hαβ
  have hsum : ConvexOn ℝ Set.univ
      (fun θ : EuclideanSpace ℝ (Fin d) ↦
        ∑ e ∈ edges, w e * ∑ j : Fin d,
          Real.exp (θ.ofLp j) * ((s e.1).ofLp j - (s e.2).ofLp j) ^ 2) := by
    refine convexOn_finset_sum edges fun e he ↦
      (convexOn_finset_sum Finset.univ fun j _ ↦ ?_).smul (hw e he)
    simpa [mul_comm] using (hcoord j).smul (sq_nonneg ((s e.1).ofLp j - (s e.2).ofLp j))
  simpa [tensionEnergy_def, riemannianDistSq_def, metricWeights_def] using hsum

/-- Boundedness of the repulsion energy: for any configuration $s : C \to \mathbb{R}^d$,
$E_{\mathrm{repulsion}}[s, G] \le |C|(|C| - 1) \max(0, \mathrm{margin})^2$ (Section 5). -/
theorem repulsionEnergy_le {C : Type*} [Fintype C] {d : ℕ} (margin : ℝ) (a : Fin d → ℝ)
    (s : C → EuclideanSpace ℝ (Fin d)) :
    repulsionEnergy margin a s ≤
      (Fintype.card C * (Fintype.card C - 1) : ℝ) * (max 0 margin) ^ 2 := by
  rw [repulsionEnergy_def]
  have hterm : ∀ p ∈ (Finset.univ : Finset C).offDiag,
      (max 0 (margin - riemannianDist a (s p.1) (s p.2))) ^ 2 ≤ (max 0 margin) ^ 2 := by
    intro p _
    have hle : max 0 (margin - riemannianDist a (s p.1) (s p.2)) ≤ max 0 margin :=
      max_le (le_max_left 0 margin)
        (le_trans (sub_le_self margin (riemannianDist_nonneg a _ _)) (le_max_right 0 margin))
    exact pow_le_pow_left₀ (le_max_left 0 _) hle 2
  calc ∑ p ∈ (Finset.univ : Finset C).offDiag,
        (max 0 (margin - riemannianDist a (s p.1) (s p.2))) ^ 2
      ≤ ∑ _p ∈ (Finset.univ : Finset C).offDiag, (max 0 margin) ^ 2 := Finset.sum_le_sum hterm
    _ = ((Finset.univ : Finset C).offDiag.card : ℝ) * (max 0 margin) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card C * (Fintype.card C - 1) : ℝ) * (max 0 margin) ^ 2 := by
        congr 1
        rw [Finset.offDiag_card, Finset.card_univ]
        set n := Fintype.card C
        rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
        ring

/-- Non-convexity of the repulsion energy: whenever $|C| \ge 2$, $d \ge 1$, $a_0 > 0$, and
$\mathrm{margin} > 0$, the map $s \mapsto E_{\mathrm{repulsion}}[s, G]$ fails to be convex on
$C \to \mathbb{R}^d$ (Section 5). -/
theorem not_convexOn_repulsionEnergy_section {C : Type*} [Fintype C]
    (hC : 2 ≤ Fintype.card C) {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha0 : 0 < a ⟨0, hd⟩)
    {margin : ℝ} (hmargin : 0 < margin) :
    ¬ ConvexOn ℝ Set.univ
      (fun s : C → EuclideanSpace ℝ (Fin d) ↦ repulsionEnergy margin a s) := by
  intro hconv
  let j₀ : Fin d := ⟨0, hd⟩
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let scale : ℝ := margin / Real.sqrt (a j₀)
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ 1
  have hu_apply : ∀ j : Fin d, u.ofLp j = if j = j₀ then 1 else 0 := PiLp.single_apply 2 ℝ j₀ 1
  let σ : Equiv.Perm (Fin (Fintype.card C)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let s₁ : C → EuclideanSpace ℝ (Fin d) := fun c ↦ (((e c : ℕ) : ℝ) * scale) • u
  let s₂ : C → EuclideanSpace ℝ (Fin d) := fun c ↦ (((σ (e c) : ℕ) : ℝ) * scale) • u
  have hrep_zero : ∀ f : C ↪ Fin (Fintype.card C),
      repulsionEnergy margin a (fun c ↦ (((f c : ℕ) : ℝ) * scale) • u) = 0 := by
    intro f
    rw [repulsionEnergy_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hd_ge : margin ≤ riemannianDist a
        ((((f p.1 : ℕ) : ℝ) * scale) • u) ((((f p.2 : ℕ) : ℝ) * scale) • u) := by
      rw [riemannianDist_def]
      have hsum : ∑ j : Fin d,
          a j * (((((f p.1 : ℕ) : ℝ) * scale) • u).ofLp j -
            ((((f p.2 : ℕ) : ℝ) * scale) • u).ofLp j) ^ 2 =
          ((((f p.1 : ℕ) : ℝ) - ((f p.2 : ℕ) : ℝ)) * margin) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp only [PiLp.smul_apply, smul_eq_mul, hu_apply, ↓reduceIte, mul_one]
          have hsq : a j₀ * scale ^ 2 = margin ^ 2 := by
            dsimp [scale]; rw [div_pow, Real.sq_sqrt ha0.le, mul_div_cancel₀ _ ha0.ne']
          calc a j₀ * (((f p.1 : ℕ) : ℝ) * scale - ((f p.2 : ℕ) : ℝ) * scale) ^ 2
              = (a j₀ * scale ^ 2) * (((f p.1 : ℕ) : ℝ) - ((f p.2 : ℕ) : ℝ)) ^ 2 := by ring
            _ = ((((f p.1 : ℕ) : ℝ) - ((f p.2 : ℕ) : ℝ)) * margin) ^ 2 := by rw [hsq]; ring
        · intro j _ hj; simp [hu_apply, hj]
        · intro hj; exact absurd (Finset.mem_univ j₀) hj
      rw [hsum, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hmargin]
      have hidx_ne : (f p.1 : ℕ) ≠ (f p.2 : ℕ) :=
        Fin.val_ne_of_ne (f.injective.ne (Finset.mem_offDiag.mp hp).2.2)
      have habs_ge : (1 : ℝ) ≤ |((f p.1 : ℕ) : ℝ) - ((f p.2 : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have : ((f p.1 : ℕ) : ℝ) + 1 ≤ ((f p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((f p.2 : ℕ) : ℝ) + 1 ≤ ((f p.1 : ℕ) : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    rw [max_eq_left (sub_nonpos.mpr hd_ge)]; norm_num
  let c₀ : C := e.symm ⟨0, by omega⟩
  let c₁ : C := e.symm ⟨1, by omega⟩
  have hc_ne : c₀ ≠ c₁ := e.symm.injective.ne (by simp)
  let smid : C → EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂
  have hsmid_eq : smid c₀ = smid c₁ := by
    ext j
    simp only [smid, s₁, s₂, c₀, c₁, e.apply_symm_apply, σ, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Nat.cast_zero, Nat.cast_one]
    ring
  have hmid_pos : 0 < repulsionEnergy margin a smid := by
    rw [repulsionEnergy_def]
    have hle := Finset.single_le_sum
      (f := fun p : C × C ↦ (max 0 (margin - riemannianDist a (smid p.1) (smid p.2))) ^ 2)
      (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_offDiag (x := (c₀, c₁)).mpr ⟨Finset.mem_univ c₀, Finset.mem_univ c₁, hc_ne⟩)
    rw [hsmid_eq, riemannianDist_self, sub_zero, max_eq_right hmargin.le] at hle
    exact lt_of_lt_of_le (sq_pos_of_pos hmargin) hle
  have hs₁_zero : repulsionEnergy margin a s₁ = 0 := hrep_zero e.toEmbedding
  have hs₂_zero : repulsionEnergy margin a s₂ = 0 := hrep_zero (e.trans σ).toEmbedding
  have hcineq := hconv.2 (mem_univ s₁) (mem_univ s₂)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change repulsionEnergy margin a smid ≤
    (1 / 2 : ℝ) * repulsionEnergy margin a s₁ + (1 / 2 : ℝ) * repulsionEnergy margin a s₂ at hcineq
  rw [hs₁_zero, hs₂_zero] at hcineq
  linarith

private lemma differentiable_max_zero_sub_sq (m : ℝ) :
    Differentiable ℝ (fun r : ℝ ↦ (max 0 (m - r)) ^ 2) := by
  intro r
  rcases lt_trichotomy r m with hlt | rfl | hgt
  · exact (((differentiableAt_const m).sub differentiableAt_id).pow 2).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt] with x hx; simp [max_eq_right (sub_nonneg.mpr hx.le)])
  · have hquad : HasDerivAt (fun x : ℝ ↦ (x - r) ^ 2) 0 r := by
      simpa [sq] using ((hasDerivAt_id r).sub_const r).fun_mul ((hasDerivAt_id r).sub_const r)
    have hbig : (fun x : ℝ ↦ (max 0 (r - x)) ^ 2 - (max 0 (r - r)) ^ 2 - (x - r) • (0 : ℝ))
        =O[nhds r] fun x : ℝ ↦ (x - r) ^ 2 := by
      refine Asymptotics.IsBigO.of_norm_le fun x ↦ ?_
      simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, mul_zero]
      have h1 : max 0 (r - x) ≤ |x - r| :=
        max_le (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)
      calc ‖(max 0 (r - x)) ^ 2‖ = (max 0 (r - x)) ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
        _ ≤ |x - r| ^ 2 := pow_le_pow_left₀ (le_max_left 0 _) h1 2
        _ = (x - r) ^ 2 := sq_abs (x - r)
    exact (hasDerivAt_iff_isLittleO.mpr
      (hbig.trans_isLittleO (by simpa using hasDerivAt_iff_isLittleO.mp hquad))).differentiableAt
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with x hx
          rw [max_eq_left (sub_nonpos.mpr hx.le)]; norm_num)

private lemma differentiableAt_riemannianDistSq_metricWeights {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {θ u v : E → EuclideanSpace ℝ (Fin d)} {p₀ : E}
    (hθ : DifferentiableAt ℝ θ p₀) (hu : DifferentiableAt ℝ u p₀)
    (hv : DifferentiableAt ℝ v p₀) :
    DifferentiableAt ℝ (fun p : E ↦ riemannianDistSq (metricWeights (θ p)) (u p) (v p)) p₀ := by
  have hrew : (fun p : E ↦ riemannianDistSq (metricWeights (θ p)) (u p) (v p)) =
      fun p ↦ ∑ j : Fin d, Real.exp ((θ p).ofLp j) * ((u p).ofLp j - (v p).ofLp j) ^ 2 := by
    ext p; simp [riemannianDistSq_def, metricWeights_def]
  rw [hrew]
  refine DifferentiableAt.fun_sum
    (A := fun j (p : E) ↦ Real.exp ((θ p).ofLp j) * ((u p).ofLp j - (v p).ofLp j) ^ 2)
    fun j _ ↦ ?_
  have hproj : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp j) :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j).differentiable
  exact ((hproj.differentiableAt.comp p₀ hθ).exp).mul
    (((hproj.differentiableAt.comp p₀ hu).sub (hproj.differentiableAt.comp p₀ hv)).pow 2)

/-- Joint Fréchet differentiability of $(s, \theta) \mapsto E[s, G(\theta)]$ whenever either
$\mathrm{margin} \le 0$ or the prototypes $s(c)$ are pairwise distinct (Sections 3.5–3.6). -/
theorem differentiableAt_expVariationalEnergy {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d)) (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ) (s : C → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d))
    (hsep : margin ≤ 0 ∨ ∀ c₁ c₂ : C, c₁ ≠ c₂ → s c₁ ≠ s c₂) :
    DifferentiableAt ℝ
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2) (s, θ) := by
  simp only [expVariationalEnergy_def, variationalEnergy_def, attachmentEnergy_def,
    tensionEnergy_def, repulsionEnergy_def]
  let P := (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  have hθ : DifferentiableAt ℝ (fun p : P ↦ p.2) (s, θ) := differentiableAt_snd
  have heval : ∀ c : C, DifferentiableAt ℝ (fun p : P ↦ p.1 c) (s, θ) :=
    fun c ↦ ((ContinuousLinearMap.proj c).comp
      (ContinuousLinearMap.fst ℝ (C → EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)))).differentiableAt
  refine (((DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_riemannianDistSq_metricWeights hθ
      (differentiableAt_const (D i).2) (heval (D i).1)).const_mul (M : ℝ)⁻¹).add
    ((DifferentiableAt.fun_sum fun e _ ↦
      (differentiableAt_riemannianDistSq_metricWeights hθ (heval e.1) (heval e.2)).const_mul (w e)
      ).const_mul lam₁)).add ((?_ : DifferentiableAt ℝ (fun p : P ↦
        ∑ pair ∈ (Finset.univ : Finset C).offDiag,
          (max 0 (margin - riemannianDist (metricWeights p.2) (p.1 pair.1) (p.1 pair.2))) ^ 2)
      (s, θ)).const_mul lam₂)
  rcases hsep with hmargin | hne
  · have hzero : (fun p : P ↦ ∑ pair ∈ (Finset.univ : Finset C).offDiag,
        (max 0 (margin - riemannianDist (metricWeights p.2) (p.1 pair.1) (p.1 pair.2))) ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext p; refine Finset.sum_eq_zero fun pair _ ↦ ?_
      have hd := riemannianDist_nonneg (metricWeights p.2) (p.1 pair.1) (p.1 pair.2)
      simp [max_eq_left (by linarith : margin - riemannianDist _ _ _ ≤ 0)]
    rw [hzero]; exact differentiableAt_const 0
  · refine DifferentiableAt.fun_sum fun pair hpair ↦ ?_
    rw [Finset.mem_offDiag] at hpair
    have hsq_diff :=
      differentiableAt_riemannianDistSq_metricWeights hθ (heval pair.1) (heval pair.2)
    have hdist_ne : riemannianDist (metricWeights θ) (s pair.1) (s pair.2) ≠ 0 := by
      rw [ne_eq, riemannianDist_eq_zero_iff (metricWeights_pos θ)]
      exact hne pair.1 pair.2 hpair.2.2
    have hsq_ne : riemannianDistSq (metricWeights θ) (s pair.1) (s pair.2) ≠ 0 := by
      intro h0; apply hdist_ne
      rw [riemannianDist_def, ← riemannianDistSq_def, h0, Real.sqrt_zero]
    have hrew_d : (fun p : P ↦ riemannianDist (metricWeights p.2) (p.1 pair.1) (p.1 pair.2)) =
        fun p ↦ Real.sqrt (riemannianDistSq (metricWeights p.2) (p.1 pair.1) (p.1 pair.2)) := by
      ext p; rw [riemannianDist_def, riemannianDistSq_def]
    exact (differentiable_max_zero_sub_sq margin).differentiableAt.comp (s, θ)
      (hrew_d ▸ (Real.hasDerivAt_sqrt hsq_ne).differentiableAt.comp (s, θ) hsq_diff)

/-- Fixed-metric variational stationarity (Section 3.5, Equation (22): $\frac{\delta E}{\delta s}
= 0$): for fixed metric weights $a : \mathrm{Fin}\, d \to \mathbb{R}$, at any local minimizer
$s^*$ of $s \mapsto E[s, G]$, the Fréchet derivative vanishes. -/
theorem fderiv_variationalEnergy_section_eq_zero_of_isLocalMin
    {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ) (a : Fin d → ℝ)
    {s_star : C → EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin
      (fun s : C → EuclideanSpace ℝ (Fin d) ↦
        variationalEnergy D edges w margin lam₁ lam₂ a s) s_star) :
    fderiv ℝ
      (fun s : C → EuclideanSpace ℝ (Fin d) ↦
        variationalEnergy D edges w margin lam₁ lam₂ a s) s_star = 0 :=
  hmin.fderiv_eq_zero

/-- First-order variational optimality condition (Section 3.5–3.6, Equations (18) and (20)):
at any local minimizer $(s^*, \theta^*)$ of $E[s, G(\theta)]$, the Fréchet derivative vanishes. -/
theorem fderiv_expVariationalEnergy_eq_zero_of_isLocalMin
    {M : ℕ} {C : Type*} [Fintype C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    {p_star : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2) p_star) :
    fderiv ℝ
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2) p_star = 0 :=
  hmin.fderiv_eq_zero

/-- Prototype-wise Fréchet stationarity
$\frac{\partial E}{\partial s(c)}(s^*, \theta^*) = 0$ at any local minimizer $(s^*, \theta^*)$
(Section 3.5, Equation (24); Section 3.6, Equation (26)). -/
theorem fderiv_prototype_expVariationalEnergy_eq_zero_of_isLocalMin
    {M : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}
    (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ)
    (margin lam₁ lam₂ : ℝ)
    {p_star : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2) p_star)
    (c : C) :
    fderiv ℝ
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂
          (Function.update p_star.1 c v) p_star.2) (p_star.1 c) = 0 := by
  let g : EuclideanSpace ℝ (Fin d) → (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) :=
    fun v ↦ (Function.update p_star.1 c v, p_star.2)
  have hg : Continuous g := by fun_prop
  have hg0 : g (p_star.1 c) = p_star := by simp [g]
  have hloc : IsLocalMin
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂
          (Function.update p_star.1 c v) p_star.2) (p_star.1 c) :=
    (by simpa only [hg0] using hmin : IsLocalMin
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2)
      (g (p_star.1 c))).comp_continuous hg.continuousAt
  exact hloc.fderiv_eq_zero

private lemma deriv_comp_curve_eq_zero_of_isLocalMin {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x₀ : X} (hmin : IsLocalMin f x₀) {g : ℝ → X}
    (hg : Continuous g) (hg0 : g 0 = x₀) :
    deriv (fun t : ℝ ↦ f (g t)) 0 = 0 :=
  ((by simpa only [hg0] using hmin : IsLocalMin f (g 0)).comp_continuous
    hg.continuousAt).deriv_eq_zero

/-- Componentwise prototype stationarity $\frac{\partial E}{\partial s(c)_j}(s^*, \theta^*) = 0$
at any local minimizer $(s^*, \theta^*)$ (Section 3.5, Equation (24); Section 3.6,
Equation (26)). -/
theorem partial_s_expVariationalEnergy_eq_zero_of_isLocalMin {M : ℕ} {C : Type*} [Fintype C]
    [DecidableEq C] {d : ℕ} (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ) (margin lam₁ lam₂ : ℝ)
    {p_star : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2) p_star)
    (c : C) (j : Fin d) :
    deriv (fun t : ℝ ↦
      expVariationalEnergy D edges w margin lam₁ lam₂
        (Function.update p_star.1 c (p_star.1 c + t • EuclideanSpace.single j 1)) p_star.2) 0 =
      0 :=
  deriv_comp_curve_eq_zero_of_isLocalMin hmin (g := fun t : ℝ ↦
    (Function.update p_star.1 c (p_star.1 c + t • EuclideanSpace.single j 1), p_star.2))
    (by fun_prop) (by simp)

/-- Componentwise log-metric stationarity $\frac{\partial E}{\partial \theta_j}(s^*, \theta^*) = 0$
at any local minimizer $(s^*, \theta^*)$ (Section 3.6, Equation (26)). -/
theorem partial_theta_expVariationalEnergy_eq_zero_of_isLocalMin {M : ℕ} {C : Type*} [Fintype C]
    {d : ℕ} (D : Fin M → C × EuclideanSpace ℝ (Fin d))
    (edges : Finset (C × C)) (w : C × C → ℝ) (margin lam₁ lam₂ : ℝ)
    {p_star : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)}
    (hmin : IsLocalMin
      (fun p : (C → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        expVariationalEnergy D edges w margin lam₁ lam₂ p.1 p.2) p_star)
    (j : Fin d) :
    deriv (fun t : ℝ ↦
      expVariationalEnergy D edges w margin lam₁ lam₂
        p_star.1 (p_star.2 + t • EuclideanSpace.single j 1)) 0 = 0 :=
  deriv_comp_curve_eq_zero_of_isLocalMin hmin
    (g := fun t : ℝ ↦ (p_star.1, p_star.2 + t • EuclideanSpace.single j 1))
    (by fun_prop) (by simp)

end ConvexityAndStationarity
end Papers.arxiv_2512_01151
