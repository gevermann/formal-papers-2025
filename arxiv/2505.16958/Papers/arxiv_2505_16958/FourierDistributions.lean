module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.CompactLieLaplacian
public import Papers.arxiv_2505_16958.MatrixSingularBounds
public import Papers.arxiv_2505_16958.WeylCounting

import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Smooth and Distributional Fourier Coefficients on Compact Lie Groups

This module formalizes the scalar and vector-valued smooth test-function spaces
$C^\infty(G, \mathbb{C})$ and $C^\infty(G, \mathbb{C}^n)$, their distribution duals
$\mathcal{D}'(G)$ and $\mathcal{D}'(G, \mathbb{C}^n)$, canonical embeddings
$C^\infty \hookrightarrow \mathcal{D}'$, matrix-valued Fourier coefficients, Plancherel
identity, Schur orthogonality, and finite Fourier synthesis.

## Main declarations

* `Papers.«arxiv-2505.16958».SmoothFun`, `Papers.«arxiv-2505.16958».SmoothVec`,
  `Papers.«arxiv-2505.16958».blockColMatrix`: smooth test-function spaces and block columns.
* `Papers.«arxiv-2505.16958».distribCoord`, `Papers.«arxiv-2505.16958».ofDistribCoords`,
  `Papers.«arxiv-2505.16958».continuous_iff_continuous_comp_smoothCoordIncl`: coordinate
  decomposition and continuity equivalence for $\mathcal{D}'(G, \mathbb{C}^n)$.
* `Papers.«arxiv-2505.16958».smoothToDistrib`, `Papers.«arxiv-2505.16958».vecSmoothToDistrib`:
  injective canonical embeddings $C^\infty \hookrightarrow \mathcal{D}'$.
* `Papers.«arxiv-2505.16958».l2FourierMatrix`, `Papers.«arxiv-2505.16958».smoothFourierMatrix`,
  `Papers.«arxiv-2505.16958».vecSmoothFourierMatrix`,
  `Papers.«arxiv-2505.16958».distribFourierMatrix`,
  `Papers.«arxiv-2505.16958».vecDistribFourierMatrix`,
  `Papers.«arxiv-2505.16958».smoothFourierSynthesis`: Fourier coefficients, Plancherel identity,
  `fourierOp` bridge, Schur orthogonality, and finite Fourier synthesis.

## Source correspondence

* `main.tex`, Section 2.1 (lines 258–340): Fourier coefficients,
  Plancherel identity, distributional Fourier coefficients, and vector coordinate decomposition.
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

/-! ### 1. Smooth Test Functions, Distributions, and Coordinate Decomposition -/

section SpacesAndCoords

/-- Space $C^\infty(G, \mathbb{C})$ of smooth complex-valued functions on $G$ equipped with the
weak Whitney topology `TauCeti.ManifoldWeakWhitney`. -/
abbrev SmoothFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [TopologicalSpace G] [ChartedSpace E G] :=
  C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℂ), ℂ⟯

/-- Space $C^\infty(G, \mathbb{C}^n)$ of smooth $\mathbb{C}^n$-valued functions on $G$ equipped
with the weak Whitney topology `TauCeti.ManifoldWeakWhitney`. -/
abbrev SmoothVec (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [TopologicalSpace G] [ChartedSpace E G] (n : ℕ) :=
  C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, EuclideanSpace ℂ (Fin n)), EuclideanSpace ℂ (Fin n)⟯

/-- Assemble an `n`-tuple of `d × d` complex blocks into an `n × 1` block column matrix. -/
def blockColMatrix {n d : ℕ} (v : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n × Fin d) (Fin 1 × Fin d) ℂ :=
  blockMatrix (fun i (_ : Fin 1) ↦ v i)

theorem blockColMatrix_def {n d : ℕ} (v : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    blockColMatrix v = blockMatrix (fun i (_ : Fin 1) ↦ v i) := by rfl

@[simp, grind =]
theorem blockColMatrix_apply {n d : ℕ} (v : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (p : Fin n × Fin d) (q : Fin 1 × Fin d) :
    blockColMatrix v p q = v p.1 p.2 q.2 := by
  rw [blockColMatrix_def, blockMatrix_apply]

theorem frobenius_norm_sq_blockColMatrix {n d : ℕ} (v : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ‖blockColMatrix v‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [blockColMatrix_def, frobenius_norm_sq_blockMatrix]; simp

theorem frobenius_norm_blockColMatrix {n d : ℕ} (v : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ‖blockColMatrix v‖ = Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_blockColMatrix]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]

/-- The `i`-th coordinate distribution $\tilde u_i \in \mathcal{D}'(G)$ of
$u \in \mathcal{D}'(G, \mathbb{C}^n)$, defined by
$\langle \tilde u_i, \varphi \rangle = \langle u, \varphi \otimes e_i \rangle$. -/
noncomputable def distribCoord {n : ℕ} (i : Fin n) (u : StrongDual ℂ (SmoothVec E G n)) :
    StrongDual ℂ (SmoothFun E G) :=
  u.comp (smoothCoordIncl i)

theorem distribCoord_def {n : ℕ} (i : Fin n) (u : StrongDual ℂ (SmoothVec E G n)) :
    distribCoord i u = u.comp (smoothCoordIncl i) := by rfl

@[simp, grind =]
theorem distribCoord_apply {n : ℕ} (i : Fin n) (u : StrongDual ℂ (SmoothVec E G n))
    (φ : SmoothFun E G) :
    distribCoord i u φ = u (smoothCoordIncl i φ) := by rfl

/-- Coordinate pairing decomposition
$\langle u, f \rangle = \sum_{i=1}^n \langle \tilde u_i, f_i \rangle$ (`main.tex:370`). -/
theorem sum_distribCoord_smoothCoordProj {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n))
    (f : SmoothVec E G n) :
    ∑ i : Fin n, distribCoord i u (smoothCoordProj i f) = u f := by
  simp only [distribCoord_apply]
  rw [← map_sum, sum_smoothCoordIncl_smoothCoordProj]

/-- Reconstruct a vector distribution in $\mathcal{D}'(G, \mathbb{C}^n)$ from its $n$ scalar
coordinate distributions in $\mathcal{D}'(G)$. -/
noncomputable def ofDistribCoords {n : ℕ} (u : Fin n → StrongDual ℂ (SmoothFun E G)) :
    StrongDual ℂ (SmoothVec E G n) :=
  ∑ i : Fin n, (u i).comp (smoothCoordProj i)

theorem ofDistribCoords_def {n : ℕ} (u : Fin n → StrongDual ℂ (SmoothFun E G)) :
    ofDistribCoords u = ∑ i : Fin n, (u i).comp (smoothCoordProj i) := by rfl

@[simp, grind =]
theorem ofDistribCoords_apply {n : ℕ} (u : Fin n → StrongDual ℂ (SmoothFun E G))
    (f : SmoothVec E G n) :
    ofDistribCoords u f = ∑ i : Fin n, u i (smoothCoordProj i f) := by
  simp [ofDistribCoords_def, sum_apply]

@[simp]
theorem distribCoord_ofDistribCoords {n : ℕ} (u : Fin n → StrongDual ℂ (SmoothFun E G))
    (i : Fin n) :
    distribCoord i (ofDistribCoords u) = u i := by
  ext φ; simp only [distribCoord_apply, ofDistribCoords_apply, smoothCoordProj_smoothCoordIncl]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), map_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem ofDistribCoords_distribCoord {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n)) :
    ofDistribCoords (fun i ↦ distribCoord i u) = u := by
  ext f
  simp only [ofDistribCoords_apply, distribCoord_apply, ← map_sum,
    sum_smoothCoordIncl_smoothCoordProj]

/-- A $\mathbb{C}$-linear functional $u : C^\infty(G, \mathbb{C}^n) \to \mathbb{C}$ is
continuous iff each coordinate functional $f_i \mapsto u(f_i \otimes e_i)$ is continuous
(`main.tex:372`). -/
theorem continuous_iff_continuous_comp_smoothCoordIncl {n : ℕ}
    (u : SmoothVec E G n →ₗ[ℂ] ℂ) :
    Continuous u ↔
      ∀ i : Fin n,
        Continuous (u.comp (smoothCoordIncl (E := E) (M := G) i).toLinearMap) := by
  refine ⟨fun hu i ↦ hu.comp (smoothCoordIncl i).continuous, fun hcoords ↦ ?_⟩
  have heq : (u : SmoothVec E G n → ℂ) =
      fun f ↦ ∑ i : Fin n, u (smoothCoordIncl i (smoothCoordProj i f)) := by
    ext f; rw [← map_sum, sum_smoothCoordIncl_smoothCoordProj]
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hcoords a).comp (smoothCoordProj a).continuous).add ih

end SpacesAndCoords

/-! ### 2. Canonical Embeddings $C^\infty \hookrightarrow \mathcal{D}'$ -/

section SmoothToDistrib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

private lemma exists_finiteAtlasSeminorm_zero_bound :
    ∃ (N : ℕ) (c : Fin N → G)
      (K : ∀ i, TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) (c i)).target),
      ∀ (f : SmoothFun E G) (y : G),
        ‖f y‖ ≤ ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp) f := by
  obtain ⟨N, c, K, hK⟩ := TauCeti.exists_finite_compact_chart_cover (I := 𝓘(ℝ, E)) (M := G)
  refine ⟨N, c, K, fun f y ↦ ?_⟩
  obtain ⟨i, hy, hyK⟩ := hK y
  let z : (extChartAt 𝓘(ℝ, E) (c i)).target :=
    ⟨extChartAt 𝓘(ℝ, E) (c i) y, (extChartAt 𝓘(ℝ, E) (c i)).map_source hy⟩
  have hval := ContMDiffMap.chartIteratedFDeriv_zero_apply f (c i) z Fin.elim0
  rw [(extChartAt 𝓘(ℝ, E) (c i)).left_inv hy] at hval
  have hnorm : ‖f y‖ ≤ ‖f.chartIteratedFDeriv (c i) 0 (by simp) z‖ := by
    rw [← hval]
    exact ((f.chartIteratedFDeriv (c i) 0 (by simp) z).le_opNorm Fin.elim0).trans_eq (mul_one _)
  exact hnorm.trans <|
    (ContMDiffMap.finiteAtlasSeminorm_le_iff c K 0 (by simp) f (apply_nonneg _ _)).mp
      le_rfl i 0 le_rfl z (interior_subset hyK)

omit [FiniteDimensional ℝ E] [CompactSpace G] in
private lemma continuous_linear_of_bound {g : SmoothFun E G → ℝ} (hg_cont : Continuous g)
    (hg0 : g 0 = 0) (L : SmoothFun E G →ₗ[ℂ] ℂ) (hL : ∀ φ : SmoothFun E G, ‖L φ‖ ≤ g φ) :
    Continuous L := by
  have : IsTopologicalAddGroup (SmoothFun E G) :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  filter_upwards [(isOpen_lt hg_cont continuous_const).mem_nhds
    (by simpa [hg0] using hε)] with φ hφ
  rw [Metric.mem_ball, dist_zero_right]
  exact (hL φ).trans_lt hφ

omit [FiniteDimensional ℝ E] in
private lemma integrable_mul_smooth [MeasurableSpace G] [BorelSpace G]
    (f φ : SmoothFun E G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    Integrable (fun x ↦ f x * φ x) (TauCeti.haarProb G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact TauCeti.integrable_continuousMap G ⟨_, f.contMDiff.continuous.mul φ.contMDiff.continuous⟩

variable [MeasurableSpace G] [BorelSpace G]

/-- Canonical embedding $C^\infty(G, \mathbb{C}) \hookrightarrow \mathcal{D}'(G)$ via
$\langle f, \varphi \rangle = \int_G f(x) \varphi(x)\,dx$. -/
noncomputable def smoothToDistrib (f : SmoothFun E G) : StrongDual ℂ (SmoothFun E G) :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let L : SmoothFun E G →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ x, f x * φ x ∂TauCeti.haarProb G
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [ContMDiffMap.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_mul_smooth f φ₁) (integrable_mul_smooth f φ₂)
      map_smul' := fun c φ ↦ by
        simp_rw [complex_smul_apply, smul_eq_mul, mul_left_comm (f _), RingHom.id_apply]
        exact integral_const_mul c _ }
  { toLinearMap := L
    cont := by
      obtain ⟨_, c, K, hcK⟩ := exists_finiteAtlasSeminorm_zero_bound (E := E) (G := G)
      let fC : C(G, ℂ) := ⟨f, f.contMDiff.continuous⟩
      refine continuous_linear_of_bound
        (g := fun φ ↦ ‖fC‖ * ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp) φ)
        (continuous_const.mul (ContMDiffMap.continuous_finiteAtlasSeminorm c K 0 (by simp)))
        (by simp) L fun φ ↦ ?_
      have hle : ∀ x : G, ‖f x * φ x‖ ≤ ‖fC‖ * ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp) φ :=
        fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul (fC.norm_coe_le_norm x) (hcK φ x) (norm_nonneg _) (norm_nonneg _)
      calc ‖L φ‖ ≤ ∫ x, ‖f x * φ x‖ ∂TauCeti.haarProb G := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, ‖fC‖ * ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp) φ
              ∂TauCeti.haarProb G :=
            integral_mono ((integrable_mul_smooth f φ).norm) (integrable_const _) hle
        _ = ‖fC‖ * ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp) φ := by
            simp [integral_const] }

theorem smoothToDistrib_def [IsTopologicalGroup G] (f φ : SmoothFun E G) :
    smoothToDistrib f φ = ∫ x, f x * φ x ∂TauCeti.haarProb G := by rfl

@[simp, grind =]
theorem smoothToDistrib_apply [IsTopologicalGroup G] (f φ : SmoothFun E G) :
    smoothToDistrib f φ = ∫ x, f x * φ x ∂TauCeti.haarProb G := by rfl

@[simp]
theorem smoothToDistrib_zero : smoothToDistrib (0 : SmoothFun E G) = 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  ext φ; simp

theorem smoothToDistrib_add (f g : SmoothFun E G) :
    smoothToDistrib (f + g) = smoothToDistrib f + smoothToDistrib g := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  ext φ; simp only [smoothToDistrib_apply, ContMDiffMap.coe_add, Pi.add_apply, add_mul, add_apply]
  exact integral_add (integrable_mul_smooth f φ) (integrable_mul_smooth g φ)

theorem smoothToDistrib_neg (f : SmoothFun E G) :
    smoothToDistrib (-f) = -smoothToDistrib f := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  ext φ; simp [integral_neg]

theorem smoothToDistrib_sub (f g : SmoothFun E G) :
    smoothToDistrib (f - g) = smoothToDistrib f - smoothToDistrib g := by
  rw [sub_eq_add_neg, smoothToDistrib_add, smoothToDistrib_neg, ← sub_eq_add_neg]

theorem smoothToDistrib_smul (c : ℂ) (f : SmoothFun E G) :
    smoothToDistrib (c • f) = c • smoothToDistrib f := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  ext φ; simp [mul_assoc, integral_const_mul]

/-- The canonical embedding `smoothToDistrib : C^∞(G, ℂ) → 𝒟'(G)` is injective. -/
theorem smoothToDistrib_injective : Function.Injective (smoothToDistrib (E := E) (G := G)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  intro f g hfg
  apply sub_eq_zero.mp
  let h : SmoothFun E G := f - g
  have h0 : smoothToDistrib h (conjSmooth h) = 0 := by
    have hs : smoothToDistrib h = 0 := by
      rw [← sub_eq_zero, ← smoothToDistrib_sub] at hfg; exact hfg
    simp [hs]
  rw [smoothToDistrib_apply] at h0
  have hint : Integrable (fun x ↦ h x * conjSmooth h x) (TauCeti.haarProb G) :=
    integrable_mul_smooth h (conjSmooth h)
  have hre : ∫ x, ‖h x‖ ^ 2 ∂TauCeti.haarProb G = 0 := by
    have hre0 : RCLike.reCLM (∫ x, h x * conjSmooth h x ∂TauCeti.haarProb G) = 0 := by
      rw [h0]; exact map_zero RCLike.reCLM
    rw [← RCLike.reCLM.integral_comp_comm hint] at hre0
    refine Eq.trans ?_ hre0
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change ‖h x‖ ^ 2 = (h x * conjSmooth h x).re
    rw [conjSmooth_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.sq_norm]
  have hae : (fun x : G ↦ ‖h x‖ ^ 2) =ᵐ[TauCeti.haarProb G] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (TauCeti.integrable_continuousMap G ⟨_, h.contMDiff.continuous.norm.pow 2⟩)).mp hre
  have hall := (h.contMDiff.continuous.norm.pow 2).ae_eq_iff_eq (μ := TauCeti.haarProb G)
    continuous_zero |>.mp hae
  ext x; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hall x))

@[simp]
theorem smoothToDistrib_eq_zero_iff {f : SmoothFun E G} :
    smoothToDistrib f = 0 ↔ f = 0 :=
  ⟨fun h ↦ smoothToDistrib_injective (h.trans smoothToDistrib_zero.symm),
    fun h ↦ by subst h; exact smoothToDistrib_zero⟩

/-- Canonical embedding $C^\infty(G, \mathbb{C}^n) \hookrightarrow \mathcal{D}'(G, \mathbb{C}^n)$
defined by $\langle f, \varphi \rangle = \int_G \sum_{i=1}^n f_i(x) \varphi_i(x)\,dx$. -/
noncomputable def vecSmoothToDistrib {n : ℕ} (f : SmoothVec E G n) :
    StrongDual ℂ (SmoothVec E G n) :=
  ofDistribCoords (fun i ↦ smoothToDistrib (smoothCoordProj i f))

theorem vecSmoothToDistrib_def {n : ℕ} (f : SmoothVec E G n) :
    vecSmoothToDistrib f = ofDistribCoords (fun i ↦ smoothToDistrib (smoothCoordProj i f)) := by
  rfl

@[simp, grind =]
theorem vecSmoothToDistrib_apply [IsTopologicalGroup G] {n : ℕ} (f φ : SmoothVec E G n) :
    vecSmoothToDistrib f φ =
      ∫ x, ∑ i : Fin n, (f x).ofLp i * (φ x).ofLp i ∂TauCeti.haarProb G := by
  rw [vecSmoothToDistrib_def, ofDistribCoords_apply]
  simp_rw [smoothToDistrib_apply]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_mul_smooth (smoothCoordProj i f) (smoothCoordProj i φ)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smoothCoordProj_apply, smoothCoordProj_apply]

@[simp]
theorem distribCoord_vecSmoothToDistrib {n : ℕ} (i : Fin n) (f : SmoothVec E G n) :
    distribCoord i (vecSmoothToDistrib f) = smoothToDistrib (smoothCoordProj i f) := by
  rw [vecSmoothToDistrib_def, distribCoord_ofDistribCoords]

/-- The canonical embedding `vecSmoothToDistrib : C^∞(G, ℂⁿ) → 𝒟'(G, ℂⁿ)` is injective. -/
theorem vecSmoothToDistrib_injective {n : ℕ} :
    Function.Injective (vecSmoothToDistrib (E := E) (G := G) (n := n)) := by
  intro f g hfg
  ext x i
  have hi : smoothToDistrib (smoothCoordProj i f) = smoothToDistrib (smoothCoordProj i g) := by
    rw [← distribCoord_vecSmoothToDistrib i f, ← distribCoord_vecSmoothToDistrib i g, hfg]
  have hpt := congrArg (fun u : SmoothFun E G ↦ u x) (smoothToDistrib_injective hi)
  simpa only [smoothCoordProj_apply] using hpt

end SmoothToDistrib

/-! ### 3. Scalar & Vector Fourier Coefficients, `fourierOp` Bridge, Schur & Plancherel -/

section FourierMatrices

section L2Coeffs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Matrix-valued Fourier coefficient $\widehat{f}(\xi) = \int_G f(x)\,\xi(x)^*\,dx$ of a scalar
function `f : G → ℂ`, with `(α, β)` entry $\int_G f(x)\,\overline{\xi_{\beta\alpha}(x)}\,dx$. -/
noncomputable def l2FourierMatrix (f : G → ℂ) (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  fun α β ↦ ∫ x, f x * starRingEnd ℂ (repMatrix ξ.model x β α) ∂TauCeti.haarProb G

theorem l2FourierMatrix_def (f : G → ℂ) (ξ : TauCeti.IrrepClass ℂ G) :
    l2FourierMatrix f ξ =
      fun α β ↦ ∫ x, f x * starRingEnd ℂ (repMatrix ξ.model x β α) ∂TauCeti.haarProb G := by rfl

theorem l2FourierMatrix_apply_eq (f : G → ℂ) (ξ : TauCeti.IrrepClass ℂ G)
    (α β : Fin ξ.model.dim) :
    l2FourierMatrix f ξ α β =
      ∫ x, f x * starRingEnd ℂ (repMatrix ξ.model x β α) ∂TauCeti.haarProb G := by rfl

@[simp, grind =]
theorem l2FourierMatrix_apply (f : G → ℂ) (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim) :
    l2FourierMatrix f ξ α β =
      ∫ x, f x * starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep x (ξ.model.basis α)⟫_ℂ
        ∂TauCeti.haarProb G := by
  rw [l2FourierMatrix_apply_eq]; simp_rw [repMatrix_apply]

/-- Bridge between `l2FourierMatrix` and `TauCeti.IrrepModel.fourierOp`:
`(l2FourierMatrix f ξ) α β = ⟪ξ.model.basis α, ξ.model.fourierOp f (ξ.model.basis β)⟫_ℂ`. -/
theorem l2FourierMatrix_eq_fourierOp {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G))
    (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim) :
    l2FourierMatrix f ξ α β = ⟪ξ.model.basis α, ξ.model.fourierOp f (ξ.model.basis β)⟫_ℂ := by
  rw [l2FourierMatrix_apply, ξ.model.inner_fourierOp_right hf (ξ.model.basis α) (ξ.model.basis β)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hconj : starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep x (ξ.model.basis α)⟫_ℂ =
      ⟪ξ.model.rep x (ξ.model.basis α), ξ.model.basis β⟫_ℂ := inner_conj_symm _ _
  rw [hconj]

/-- Squared Frobenius (Hilbert–Schmidt) norm of `l2FourierMatrix f ξ` equals
`(ξ.model.fourierOp f).hilbertSchmidtNorm ^ 2` for `f ∈ L¹(G)`. -/
theorem frobenius_norm_sq_l2FourierMatrix_eq_hilbertSchmidtNorm_sq {f : G → ℂ}
    (hf : Integrable f (TauCeti.haarProb G)) (ξ : TauCeti.IrrepClass ℂ G) :
    ‖l2FourierMatrix f ξ‖ ^ 2 = (ξ.model.fourierOp f).hilbertSchmidtNorm ^ 2 := by
  rw [frobenius_norm_sq_eq_sum,
    (ξ.model.fourierOp f).sq_hilbertSchmidtNorm ξ.model.basis.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
      ξ.model.basis ξ.model.basis,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [l2FourierMatrix_eq_fourierOp hf ξ β α]; rfl

/-- $L^1$ Fourier uniqueness for `l2FourierMatrix`. -/
theorem ae_eq_zero_of_l2FourierMatrix_eq_zero {f : G → ℂ} (hf : Integrable f (TauCeti.haarProb G))
    (hfour : ∀ ξ : TauCeti.IrrepClass ℂ G, l2FourierMatrix f ξ = 0) :
    f =ᵐ[TauCeti.haarProb G] 0 := by
  refine TauCeti.ae_eq_zero_of_fourierOp_eq_zero (TauCeti.isIrrepSkeleton_model ℂ G) hf fun ξ ↦ ?_
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [zero_apply, inner_zero_right, ← ξ.model.basis.sum_repr u, ← ξ.model.basis.sum_repr v]
  simp_rw [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  have hent := congrArg (fun M : Matrix _ _ ℂ ↦ M β α) (hfour ξ)
  rw [Matrix.zero_apply, l2FourierMatrix_eq_fourierOp hf ξ β α] at hent
  simp [hent]

end L2Coeffs

section SmoothAndDistribCoeffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

section SmoothMatrices

variable [MeasurableSpace G] [BorelSpace G]

/-- Matrix-valued Fourier coefficient $\widehat{f}(\xi)$ of a smooth scalar function
`f : SmoothFun E G`. -/
noncomputable def smoothFourierMatrix (f : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  l2FourierMatrix (⇑f) ξ

omit [FiniteDimensional ℝ E] in
theorem smoothFourierMatrix_def [IsTopologicalGroup G] (f : SmoothFun E G)
    (ξ : TauCeti.IrrepClass ℂ G) :
    smoothFourierMatrix f ξ = l2FourierMatrix (⇑f) ξ := by rfl

theorem smoothFourierMatrix_apply_eq [IsTopologicalGroup G] (f : SmoothFun E G)
    (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim) :
    smoothFourierMatrix f ξ α β = smoothToDistrib (conjRepEntrySmooth ξ.model β α) f := by
  rw [smoothFourierMatrix_def, l2FourierMatrix_apply_eq, smoothToDistrib_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [conjRepEntrySmooth_apply, repEntrySmooth_apply, repMatrix_apply, mul_comm]

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem smoothFourierMatrix_apply [IsTopologicalGroup G] (f : SmoothFun E G)
    (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim) :
    smoothFourierMatrix f ξ α β =
      ∫ x, f x * starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep x (ξ.model.basis α)⟫_ℂ
        ∂TauCeti.haarProb G := by
  rw [smoothFourierMatrix_def, l2FourierMatrix_apply]

@[simp]
theorem smoothFourierMatrix_zero (ξ : TauCeti.IrrepClass ℂ G) :
    smoothFourierMatrix (0 : SmoothFun E G) ξ = 0 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro α β
  rw [smoothFourierMatrix_apply_eq, map_zero, Matrix.zero_apply]

theorem smoothFourierMatrix_sub (f g : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G) :
    smoothFourierMatrix (f - g) ξ = smoothFourierMatrix f ξ - smoothFourierMatrix g ξ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro α β
  rw [smoothFourierMatrix_apply_eq, map_sub, Matrix.sub_apply, smoothFourierMatrix_apply_eq,
    smoothFourierMatrix_apply_eq]

omit [FiniteDimensional ℝ E] in
/-- **Plancherel identity** (`main.tex:272`) on $C^\infty(G, \mathbb{C})$:
$\sum_{[\xi] \in \widehat{G}} d_\xi \|\widehat{f}(\xi)\|_{\mathrm{HS}}^2 = \int_G |f(x)|^2\,dx$. -/
theorem tsum_plancherel_smoothFourierMatrix [IsTopologicalGroup G] (f : SmoothFun E G) :
    (∑' ξ : TauCeti.IrrepClass ℂ G,
      (ξ.model.dim : ℝ) * ‖smoothFourierMatrix f ξ‖ ^ 2) =
      ∫ x, ‖f x‖ ^ 2 ∂TauCeti.haarProb G := by
  let fC : C(G, ℂ) := ⟨f, f.contMDiff.continuous⟩
  let fLp : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ fC
  have htsum := TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp
    (TauCeti.isIrrepSkeleton_model ℂ G) fLp
  have hf_int : Integrable (⇑f) (TauCeti.haarProb G) := TauCeti.integrable_continuousMap G fC
  have hterm : ∀ ξ : TauCeti.IrrepClass ℂ G,
      (ξ.model.dim : ℝ) * ‖smoothFourierMatrix f ξ‖ ^ 2 =
        (ξ.model.dim : ℝ) * (ξ.model.fourierOp fLp).hilbertSchmidtNorm ^ 2 := fun ξ ↦ by
    congr 1
    rw [smoothFourierMatrix_def, frobenius_norm_sq_l2FourierMatrix_eq_hilbertSchmidtNorm_sq hf_int]
    have hcae := ξ.model.fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (TauCeti.haarProb G) fC)
    exact congrArg (fun T ↦ T.hilbertSchmidtNorm ^ 2) hcae.symm
  have hint_c : Integrable (fun x ↦ fC x * starRingEnd ℂ (fC x)) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨_, fC.continuous.mul (continuous_star.comp fC.continuous)⟩
  have hre_c : RCLike.re (∫ x, fC x * starRingEnd ℂ (fC x) ∂TauCeti.haarProb G) =
      ∫ x, ‖f x‖ ^ 2 ∂TauCeti.haarProb G := by
    change RCLike.reCLM (∫ x, fC x * starRingEnd ℂ (fC x) ∂TauCeti.haarProb G) = _
    rw [← RCLike.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (f x * starRingEnd ℂ (f x)).re = ‖f x‖ ^ 2
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  rw [tsum_congr hterm, htsum, ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp, hre_c]

omit [FiniteDimensional ℝ E] in
theorem frobenius_norm_smoothFourierMatrix_le_sup (f : SmoothFun E G)
    (ξ : TauCeti.IrrepClass ℂ G) :
    ‖smoothFourierMatrix f ξ‖ ≤ ‖(⟨f, f.contMDiff.continuous⟩ : C(G, ℂ))‖ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let fC : C(G, ℂ) := ⟨f, f.contMDiff.continuous⟩
  have hf_int : Integrable (⇑f) (TauCeti.haarProb G) := TauCeti.integrable_continuousMap G fC
  have hterm : ‖smoothFourierMatrix f ξ‖ ^ 2 ≤
      (ξ.model.dim : ℝ) * ‖smoothFourierMatrix f ξ‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast ξ.model.dim_pos)
  have hsum : (ξ.model.dim : ℝ) * ‖smoothFourierMatrix f ξ‖ ^ 2 ≤
      ∫ x, ‖f x‖ ^ 2 ∂TauCeti.haarProb G := by
    rw [← tsum_plancherel_smoothFourierMatrix f]
    let fLp := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ fC
    have hsumm : Summable fun η : TauCeti.IrrepClass ℂ G ↦
        (η.model.dim : ℝ) * ‖smoothFourierMatrix f η‖ ^ 2 :=
      (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp
        (TauCeti.isIrrepSkeleton_model ℂ G) fLp).congr fun η ↦ by
        rw [smoothFourierMatrix_def,
          frobenius_norm_sq_l2FourierMatrix_eq_hilbertSchmidtNorm_sq hf_int]
        have hcae := η.model.fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
          (TauCeti.haarProb G) fC)
        exact congrArg (fun T ↦ (η.model.dim : ℝ) * T.hilbertSchmidtNorm ^ 2) hcae
    exact hsumm.le_tsum ξ (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hint : ∫ x, ‖f x‖ ^ 2 ∂TauCeti.haarProb G ≤ ‖fC‖ ^ 2 := by
    calc ∫ x, ‖f x‖ ^ 2 ∂TauCeti.haarProb G
        ≤ ∫ _ : G, ‖fC‖ ^ 2 ∂TauCeti.haarProb G :=
          integral_mono (TauCeti.integrable_continuousMap G ⟨_, fC.continuous.norm.pow 2⟩)
            (integrable_const _) fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (fC.norm_coe_le_norm x) 2
      _ = ‖fC‖ ^ 2 := by simp [integral_const]
  rw [← Real.sqrt_sq (norm_nonneg (smoothFourierMatrix f ξ))]
  exact (Real.sqrt_le_sqrt (hterm.trans (hsum.trans hint))).trans_eq (Real.sqrt_sq (norm_nonneg fC))

/-- Smooth scalar Fourier uniqueness. -/
theorem smoothFourierMatrix_injective :
    Function.Injective (smoothFourierMatrix (E := E) (G := G)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  intro f g hfg
  have hsub : ∀ ξ, l2FourierMatrix (⇑(f - g)) ξ = 0 := fun ξ ↦ by
    change smoothFourierMatrix (f - g) ξ = 0
    rw [smoothFourierMatrix_sub, hfg, sub_self]
  have hae : (⇑(f - g)) =ᵐ[TauCeti.haarProb G] 0 :=
    ae_eq_zero_of_l2FourierMatrix_eq_zero
      (TauCeti.integrable_continuousMap G ⟨_, (f - g).contMDiff.continuous⟩) hsub
  have hall := ((f - g).contMDiff.continuous.ae_eq_iff_eq (μ := TauCeti.haarProb G)
    continuous_zero).mp hae
  exact sub_eq_zero.mp (ContMDiffMap.ext fun x ↦ congrFun hall x)

/-- Vector-valued smooth Fourier coefficients
$\widehat{f}(\xi)_i = \widehat{f_i}(\xi)$ (`main.tex:322`). -/
noncomputable def vecSmoothFourierMatrix {n : ℕ} (f : SmoothVec E G n)
    (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  smoothFourierMatrix (smoothCoordProj i f) ξ

omit [FiniteDimensional ℝ E] in
theorem vecSmoothFourierMatrix_def {n : ℕ} (f : SmoothVec E G n)
    (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) :
    vecSmoothFourierMatrix f ξ i = smoothFourierMatrix (smoothCoordProj i f) ξ := by rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem vecSmoothFourierMatrix_apply [IsTopologicalGroup G] {n : ℕ} (f : SmoothVec E G n)
    (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) (α β : Fin ξ.model.dim) :
    vecSmoothFourierMatrix f ξ i α β =
      ∫ x, (f x).ofLp i * starRingEnd ℂ ⟪ξ.model.basis β, ξ.model.rep x (ξ.model.basis α)⟫_ℂ
        ∂TauCeti.haarProb G := by
  rw [vecSmoothFourierMatrix_def, smoothFourierMatrix_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smoothCoordProj_apply]

theorem vecSmoothFourierMatrix_injective {n : ℕ} :
    Function.Injective (vecSmoothFourierMatrix (E := E) (G := G) (n := n)) := by
  intro f g hfg
  ext x i
  have hi : smoothCoordProj i f = smoothCoordProj i g :=
    smoothFourierMatrix_injective (funext fun ξ ↦ congrFun (congrFun hfg ξ) i)
  simpa only [smoothCoordProj_apply] using congrArg (fun u : SmoothFun E G ↦ u x) hi

end SmoothMatrices

/-- Distributional Fourier coefficient $\widehat{u}(\xi) = \langle u, \xi^* \rangle$ with
$(\alpha, \beta)$ entry $\langle u, \overline{\xi_{\beta\alpha}} \rangle$ (`main.tex:278`). -/
noncomputable def distribFourierMatrix (u : StrongDual ℂ (SmoothFun E G))
    (ξ : TauCeti.IrrepClass ℂ G) : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  fun α β ↦ u (conjRepEntrySmooth ξ.model β α)

theorem distribFourierMatrix_def (u : StrongDual ℂ (SmoothFun E G)) (ξ : TauCeti.IrrepClass ℂ G) :
    distribFourierMatrix u ξ = fun α β ↦ u (conjRepEntrySmooth ξ.model β α) := by rfl

@[simp, grind =]
theorem distribFourierMatrix_apply (u : StrongDual ℂ (SmoothFun E G))
    (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim) :
    distribFourierMatrix u ξ α β = u (conjRepEntrySmooth ξ.model β α) := by rfl

@[simp]
theorem distribFourierMatrix_smoothToDistrib [MeasurableSpace G] [BorelSpace G]
    (f : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G) :
    distribFourierMatrix (smoothToDistrib f) ξ = smoothFourierMatrix f ξ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro α β
  rw [distribFourierMatrix_apply, smoothFourierMatrix_apply_eq, smoothToDistrib_apply,
    smoothToDistrib_apply]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Vector distributional Fourier coefficient
$\widehat{u_i}(\xi)_{\alpha\beta} = \langle u, \overline{\xi_{\beta\alpha}} \otimes e_i \rangle$
(`main.tex:336`). -/
noncomputable def vecDistribFourierMatrix {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n))
    (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  fun α β ↦ u (smoothCoordIncl i (conjRepEntrySmooth ξ.model β α))

theorem vecDistribFourierMatrix_def {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n))
    (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) :
    vecDistribFourierMatrix u ξ i =
      fun α β ↦ u (smoothCoordIncl i (conjRepEntrySmooth ξ.model β α)) := by rfl

@[simp, grind =]
theorem vecDistribFourierMatrix_apply {n : ℕ} (u : StrongDual ℂ (SmoothVec E G n))
    (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) (α β : Fin ξ.model.dim) :
    vecDistribFourierMatrix u ξ i α β = u (smoothCoordIncl i (conjRepEntrySmooth ξ.model β α)) := by
  rfl

theorem vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord {n : ℕ}
    (u : StrongDual ℂ (SmoothVec E G n)) (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) :
    vecDistribFourierMatrix u ξ i = distribFourierMatrix (distribCoord i u) ξ := by rfl

@[simp]
theorem vecDistribFourierMatrix_vecSmoothToDistrib [MeasurableSpace G] [BorelSpace G] {n : ℕ}
    (f : SmoothVec E G n) (ξ : TauCeti.IrrepClass ℂ G) (i : Fin n) :
    vecDistribFourierMatrix (vecSmoothToDistrib f) ξ i = vecSmoothFourierMatrix f ξ i := by
  rw [vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord,
    distribCoord_vecSmoothToDistrib, distribFourierMatrix_smoothToDistrib]
  rfl

/-- Finite Fourier synthesis
$x \mapsto \sum_{\xi \in S} d_\xi \mathrm{Tr}(\xi(x) F(\xi))$ in `SmoothFun E G`. -/
noncomputable def smoothFourierSynthesis (S : Finset (TauCeti.IrrepClass ℂ G))
    (F : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    SmoothFun E G :=
  ∑ ξ ∈ S, (ξ.model.dim : ℂ) •
    ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, F ξ β α • repEntrySmooth (E := E) ξ.model α β

theorem smoothFourierSynthesis_def (S : Finset (TauCeti.IrrepClass ℂ G))
    (F : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    smoothFourierSynthesis (E := E) S F = ∑ ξ ∈ S, (ξ.model.dim : ℂ) •
      ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        F ξ β α • repEntrySmooth (E := E) ξ.model α β := by rfl

omit [FiniteDimensional ℝ E] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] in
theorem coe_finset_sum_smooth {ι : Type*} (s : Finset ι) (g : ι → SmoothFun E G) (x : G) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem smoothFourierSynthesis_apply (S : Finset (TauCeti.IrrepClass ℂ G))
    (F : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) (x : G) :
    smoothFourierSynthesis (E := E) S F x =
      ∑ ξ ∈ S, (ξ.model.dim : ℂ) *
        (Matrix.of (fun α β ↦ repMatrix ξ.model x α β) * F ξ).trace := by
  rw [smoothFourierSynthesis_def, coe_finset_sum_smooth]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [complex_smul_apply, smul_eq_mul, coe_finset_sum_smooth, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, repMatrix_apply, repEntrySmooth_apply]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ mul_comm _ _

/-- Schur orthogonality for `repEntrySmooth`. -/
theorem smoothFourierMatrix_repEntrySmooth [MeasurableSpace G] [BorelSpace G]
    (ξ₁ ξ₂ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ₁.model.dim) (γ δ : Fin ξ₂.model.dim) :
    let _ : Decidable (ξ₁ = ξ₂) := Classical.propDecidable _
    smoothFourierMatrix (repEntrySmooth (E := E) ξ₁.model α β) ξ₂ γ δ =
      if h : ξ₁ = ξ₂ then
        if β = h ▸ γ ∧ α = h ▸ δ then (ξ₁.model.dim : ℂ)⁻¹ else 0
      else 0 := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let m₁ := ContRepresentation.matrixCoeffLp ξ₁.model.rep ξ₁.model.continuous_rep
    (ξ₁.model.basis β) (ξ₁.model.basis α)
  let m₂ := ContRepresentation.matrixCoeffLp ξ₂.model.rep ξ₂.model.continuous_rep
    (ξ₂.model.basis γ) (ξ₂.model.basis δ)
  have hinner : smoothFourierMatrix (repEntrySmooth (E := E) ξ₁.model α β) ξ₂ γ δ =
      ⟪m₁, m₂⟫_ℂ := by
    rw [smoothFourierMatrix_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContRepresentation.coeFn_matrixCoeffLp ξ₁.model.rep ξ₁.model.continuous_rep
        (ξ₁.model.basis β) (ξ₁.model.basis α),
      ContRepresentation.coeFn_matrixCoeffLp ξ₂.model.rep ξ₂.model.continuous_rep
        (ξ₂.model.basis γ) (ξ₂.model.basis δ)] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, repEntrySmooth_apply]
    have h2 : starRingEnd ℂ ⟪ξ₂.model.basis δ, ξ₂.model.rep x (ξ₂.model.basis γ)⟫_ℂ =
        ⟪ξ₂.model.rep x (ξ₂.model.basis γ), ξ₂.model.basis δ⟫_ℂ := inner_conj_symm _ _
    have h1 : starRingEnd ℂ ⟪ξ₁.model.rep x (ξ₁.model.basis β), ξ₁.model.basis α⟫_ℂ =
        ⟪ξ₁.model.basis α, ξ₁.model.rep x (ξ₁.model.basis β)⟫_ℂ := inner_conj_symm _ _
    rw [h2, h1, mul_comm]
  rw [hinner]
  dsimp only
  by_cases heq : ξ₁ = ξ₂
  · subst heq
    simp only [↓reduceDIte]
    rw [ξ₁.model.rep.schur_orthogonality_basis ξ₁.model.continuous_rep
      ξ₁.model.isUnitary ξ₁.model.isIrreducible ξ₁.model.basis α β δ γ]
    by_cases h1 : β = γ <;> by_cases h2 : α = δ <;> simp [h1, h2]
  · simp only [heq, ↓reduceDIte]
    exact ξ₁.model.rep.schur_orthogonality ξ₁.model.continuous_rep ξ₂.model.rep
      ξ₂.model.continuous_rep ξ₂.model.isUnitary ξ₁.model.isIrreducible ξ₂.model.isIrreducible
      ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv heq) _ _ _ _

private lemma smoothFourierMatrix_repEntrySmooth_self [MeasurableSpace G] [BorelSpace G]
    (ξ : TauCeti.IrrepClass ℂ G) (α β γ δ : Fin ξ.model.dim) :
    smoothFourierMatrix (repEntrySmooth (E := E) ξ.model α β) ξ γ δ =
      if β = γ ∧ α = δ then (ξ.model.dim : ℂ)⁻¹ else 0 := by
  have h := smoothFourierMatrix_repEntrySmooth (E := E) ξ ξ α β γ δ
  dsimp only at h
  simp only [↓reduceDIte] at h
  exact h

private lemma smoothFourierMatrix_repEntrySmooth_of_ne [MeasurableSpace G] [BorelSpace G]
    {ξ₁ ξ₂ : TauCeti.IrrepClass ℂ G} (hne : ξ₁ ≠ ξ₂)
    (α β : Fin ξ₁.model.dim) (γ δ : Fin ξ₂.model.dim) :
    smoothFourierMatrix (repEntrySmooth (E := E) ξ₁.model α β) ξ₂ γ δ = 0 := by
  have h := smoothFourierMatrix_repEntrySmooth (E := E) ξ₁ ξ₂ α β γ δ
  dsimp only at h
  simp only [hne, ↓reduceDIte] at h
  exact h

/-- Orthogonality of finite Fourier synthesis:
`smoothFourierMatrix (smoothFourierSynthesis S F) ξ₀ = if ξ₀ ∈ S then F ξ₀ else 0`. -/
@[simp]
theorem smoothFourierMatrix_smoothFourierSynthesis [MeasurableSpace G] [BorelSpace G]
    (S : Finset (TauCeti.IrrepClass ℂ G))
    (F : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ)
    (ξ₀ : TauCeti.IrrepClass ℂ G) :
    let _ : Decidable (ξ₀ ∈ S) := Classical.propDecidable _
    smoothFourierMatrix (smoothFourierSynthesis (E := E) S F) ξ₀ =
      if ξ₀ ∈ S then F ξ₀ else 0 := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro γ δ
  rw [smoothFourierSynthesis_def (E := E), smoothFourierMatrix_apply_eq]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.ite_apply, Matrix.zero_apply]
  have hterm : ∀ ξ ∈ S, (ξ.model.dim : ℂ) * ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
      F ξ β α *
        smoothToDistrib (conjRepEntrySmooth ξ₀.model δ γ) (repEntrySmooth (E := E) ξ.model α β) =
      if ξ = ξ₀ then F ξ₀ γ δ else 0 := fun ξ _ ↦ by
    by_cases hξ : ξ = ξ₀
    · subst hξ
      have hd : (ξ.model.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.model.dim_pos.ne'
      have hs1 : ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, F ξ β α *
          smoothToDistrib (conjRepEntrySmooth ξ.model δ γ)
            (repEntrySmooth (E := E) ξ.model α β) =
          (ξ.model.dim : ℂ)⁻¹ * F ξ γ δ := by
        rw [Finset.sum_eq_single δ]
        · rw [Finset.sum_eq_single γ]
          · rw [← smoothFourierMatrix_apply_eq, smoothFourierMatrix_repEntrySmooth_self,
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), mul_comm]
          · intro β _ hβ
            rw [← smoothFourierMatrix_apply_eq, smoothFourierMatrix_repEntrySmooth_self,
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hβ), mul_zero]
          · intro h; exact absurd (Finset.mem_univ γ) h
        · intro α _ hα
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          rw [← smoothFourierMatrix_apply_eq, smoothFourierMatrix_repEntrySmooth_self,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hα), mul_zero]
        · intro h; exact absurd (Finset.mem_univ δ) h
      rw [hs1, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      simp only [↓reduceIte]
    · simp only [hξ, ↓reduceIte]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_)
      rw [← smoothFourierMatrix_apply_eq, smoothFourierMatrix_repEntrySmooth_of_ne hξ, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  convert rfl

end SmoothAndDistribCoeffs

end FourierMatrices

end Papers.arxiv_2505_16958
