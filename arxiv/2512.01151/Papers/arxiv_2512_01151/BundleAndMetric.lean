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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import Papers.arxiv_2512_01151.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# Classification Fiber Bundle, Wavelet Feature Space, and Diagonal Riemannian Metric

Formalizes Sections 3.1–3.3 of Dong Liu, *Fiber Bundle Networks: A Geometric Machine Learning
Paradigm* (`arXiv:2512.01151v1`):
1. The trivial classification fiber bundle $(\mathcal{E}, C, \pi)$ over a category space $C$
   with fiber $\mathbb{R}^d$ (`Bundle.Trivial C (EuclideanSpace ℝ (Fin d))`) and its fiberwise
   diagonal Riemannian bundle metric `diagonalBundleMetric`.
2. Multi-resolution discrete wavelet subband frequency partitions, orthogonal MRA subspace
   projections, recursive subband decomposition, orthogonal subband Parseval energy conservation,
   top-$k$ coefficient selection, and subband feature concatenation into $\mathbb{R}^{(L+1)k}$.
3. Diagonal Riemannian metrics $G = \mathrm{diag}(a_1, \ldots, a_d)$ with exponential
   reparameterization $a_i = \exp(\theta_i) > 0$, positive definiteness of $G$, quadratic-form
   representation $d_G^2(v_1, v_2) = (v_1 - v_2)^\top G (v_1 - v_2)$, Riemannian distance $d_G$,
   and exact identification of the geodesic distance on `FiberRiemannianSpace` with $d_G$.

## Main declarations
- `Papers.arxiv_2512_01151.totalSpaceHomeomorphProd`: trivialization homeomorphism
  $\mathcal{E} \simeq_t C \times \mathbb{R}^d$.
- `Papers.arxiv_2512_01151.classificationFiberBundle`: `FiberBundle` instance on
  `ClassificationBundle C d`.
- `Papers.arxiv_2512_01151.diagonalBundleMetric`: fiberwise `Bundle.RiemannianMetric` on
  `ClassificationBundle C d` induced by positive diagonal weights $a_i > 0$.
- `Papers.arxiv_2512_01151.mra_orthogonal_decomp`,
  `Papers.arxiv_2512_01151.mra_parseval_energy`: orthogonal MRA subspace decomposition and
  Parseval energy identity across nested approximation subspaces.
- `Papers.arxiv_2512_01151.topKEnergyCoeffs_antitone`,
  `Papers.arxiv_2512_01151.topKEnergyCoeffs_le_of_notMem`,
  `Papers.arxiv_2512_01151.sum_sq_topKEnergyCoeffs_le`,
  `Papers.arxiv_2512_01151.cosineSimilarity_le_of_mem_topKSimilarNeighbors`: top-$k$ energy
  ordering, energy retention bounds, and top-$K$ semantic neighbor similarity optimality.
- `Papers.arxiv_2512_01151.dist_fiberRiemannianSpace_eq`: equality between the geodesic
  Riemannian distance on `FiberRiemannianSpace` and $d_G(v_1, v_2)$.

## Source correspondence
- Section 3.1, Definition 3.1 (`main.tex:73-91`): `totalSpaceHomeomorphProd`,
  `totalSpaceHomeomorphProd_apply`, `totalSpaceHomeomorphProd_symm_apply`,
  `classificationFiberBundle`, `diagonalBundleMetric`, `diagonalBundleMetric_inner_apply`.
- Section 3.2 (`main.tex:92-176`, Figure `wavelet_tree.png`): `approxBand_union_detailBand`,
  `approxBand_inter_detailBand`, `detailBand_disjoint`, `nyquist_band_partition`,
  `recursive_subband_decomp`, `parseval_subband_energy`, `subband_energy_ratio_sum`,
  `mraApprox`, `mraDetail`, `mraDetail1`, `mraApprox_eq_add_mraDetail`,
  `inner_mraDetail1_eq_zero`, `inner_mraApprox_mraDetail1_eq_zero`, `mra_orthogonal_decomp`,
  `mra_parseval_energy`, `topKEnergyCoeffs_antitone`, `topKEnergyCoeffs_le_of_notMem`,
  `sum_sq_topKEnergyCoeffs_le`, `notMem_topKSimilarNeighbors_self`,
  `card_topKSimilarNeighbors`, `cosineSimilarity_le_of_mem_topKSimilarNeighbors`,
  `concatSubbandFeatures_approx`, `concatSubbandFeatures_detail`.
- Section 3.3 (`main.tex:179-192`): `metricWeights_pos`, `metricWeights_zero`,
  `metricTensor_posDef`, `metricTensor_metricWeights_posDef`, `metricTensor_metricWeights_zero`,
  `riemannianDistSq_eq_dotProduct`, `riemannianDistSq_nonneg`, `riemannianDistSq_self`,
  `riemannianDist_sq`, `riemannianDist_self`, `riemannianDist_nonneg`, `riemannianDist_comm`,
  `riemannianDist_triangle`, `riemannianDist_eq_dist_sqrtScale`, `riemannianDist_eq_zero_iff`,
  `riemannianDist_one`, `riemannianDist_metricWeights_zero`, `dist_fiberRiemannianSpace_eq`.

## Formalization Notes
None.
-/

public section

open Bundle Manifold Set Finset
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2512_01151

/-! ### 1. Classification Fiber Bundle and Fiberwise Bundle Metric (Section 3.1) -/

section FiberBundle

/-- Homeomorphism between the total space $\mathcal{E}$ and the Cartesian product
$C \times \mathbb{R}^d$ induced by the trivial bundle structure. -/
def totalSpaceHomeomorphProd (C : Type*) [TopologicalSpace C] (d : ℕ) :
    TotalSpace C d ≃ₜ C × EuclideanSpace ℝ (Fin d) :=
  Bundle.Trivial.homeomorphProd C (EuclideanSpace ℝ (Fin d))

@[simp]
lemma totalSpaceHomeomorphProd_apply {C : Type*} [TopologicalSpace C] {d : ℕ}
    (p : TotalSpace C d) :
    totalSpaceHomeomorphProd C d p = (p.1, p.2) :=
  Bundle.Trivial.homeomorphProd_apply C (EuclideanSpace ℝ (Fin d)) p

@[simp]
lemma totalSpaceHomeomorphProd_symm_apply {C : Type*} [TopologicalSpace C] {d : ℕ}
    (p : C × EuclideanSpace ℝ (Fin d)) :
    (totalSpaceHomeomorphProd C d).symm p = ⟨p.1, p.2⟩ := by
  ext <;> simp [totalSpaceHomeomorphProd]

/-- The classification bundle carries Mathlib's `FiberBundle` structure when `C` is equipped with
a topology (such as the discrete topology on a finite label set). -/
@[instance_reducible]
noncomputable def classificationFiberBundle (C : Type*) [TopologicalSpace C] (d : ℕ) :
    FiberBundle (EuclideanSpace ℝ (Fin d)) (ClassificationBundle C d) :=
  Bundle.Trivial.fiberBundle C (EuclideanSpace ℝ (Fin d))

private lemma diagonalBilinearForm_apply {d : ℕ} (a : Fin d → ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Manifold.matrixBilinearForm (metricTensor a) v w =
      ∑ i : Fin d, a i * v.ofLp i * w.ofLp i := by
  rw [TauCeti.Manifold.matrixBilinearForm_apply, metricTensor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ hji.symm, zero_mul, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Fiberwise diagonal Riemannian metric on `ClassificationBundle C d` induced by positive weights
$a_i > 0$, endowing every fiber $F_c \cong \mathbb{R}^d$ with the inner product
$\langle v, w \rangle_G = \sum_{i=1}^d a_i v_i w_i$. -/
noncomputable def diagonalBundleMetric (C : Type*) {d : ℕ}
    (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    Bundle.RiemannianMetric (ClassificationBundle C d) where
  inner _ := TauCeti.Manifold.matrixBilinearForm (metricTensor a)
  symm _ v w := by
    rw [metricTensor_def]
    exact TauCeti.Manifold.matrixBilinearForm_symm (Matrix.PosDef.diagonal ha).isHermitian v w
  pos _ v hv := by
    have hpos : (metricTensor a).PosDef := by
      rw [metricTensor_def]
      exact Matrix.PosDef.diagonal ha
    have hsum := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_sum_pos (metricTensor a)).1 hpos).2
      v hv
    simpa only [TauCeti.Manifold.matrixBilinearForm_apply] using hsum
  continuousAt _ :=
    ((TauCeti.Manifold.matrixBilinearForm (metricTensor a)).continuous₂.comp
      (continuous_id.prodMk continuous_id)).continuousAt
  isVonNBounded _ := by
    cases d with
    | zero =>
      refine (Bornology.isVonNBounded_singleton (0 : EuclideanSpace ℝ (Fin 0))).subset ?_
      intro v _
      exact Subsingleton.elim v 0
    | succ n =>
      let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty a
      have hamin : 0 < amin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ ha i
      refine (NormedSpace.isVonNBounded_closedBall ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (Real.sqrt amin⁻¹)).subset fun v hv ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hlt : ∑ i : Fin (n + 1), a i * (v.ofLp i) ^ 2 < 1 := by
        have hv' : TauCeti.Manifold.matrixBilinearForm (metricTensor a) v v < 1 := hv
        rw [diagonalBilinearForm_apply] at hv'
        simpa only [sq, mul_assoc] using hv'
      have hlow : amin * ‖v‖ ^ 2 ≤ ∑ i : Fin (n + 1), a i * (v.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le a (Finset.mem_univ i)) (sq_nonneg _)
      have hnsq : ‖v‖ ^ 2 ≤ amin⁻¹ := calc
        ‖v‖ ^ 2 = amin⁻¹ * (amin * ‖v‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hamin.ne', one_mul]
        _ ≤ amin⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hamin.le)
        _ = amin⁻¹ := mul_one _
      exact Real.le_sqrt_of_sq_le hnsq

/-- Coordinate inner-product evaluation for `diagonalBundleMetric`. -/
@[simp]
theorem diagonalBundleMetric_inner_apply (C : Type*) {d : ℕ}
    (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) (c : C)
    (v w : ClassificationBundle C d c) :
    (diagonalBundleMetric C a ha).inner c v w = ∑ i : Fin d, a i * v.ofLp i * w.ofLp i :=
  diagonalBilinearForm_apply a v w

end FiberBundle

/-! ### 2. Wavelet Multi-Resolution Decomposition and Feature Construction (Section 3.2) -/

section WaveletFeatures

/-- At layer $\ell \ge 1$, the approximation band $[0, f_s / 2^{\ell+1}]$ and detail band
$[f_s / 2^{\ell+1}, f_s / 2^\ell]$ partition the previous approximation band
$[0, f_s / 2^\ell]$. -/
theorem approxBand_union_detailBand {f_s : ℝ} (hf : 0 ≤ f_s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    approxBand f_s ℓ ∪ detailBand f_s ℓ = approxBand f_s (ℓ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hℓ)
  rw [approxBand_def, detailBand_def, approxBand_def]
  have h1 : 0 ≤ f_s / (2 : ℝ) ^ (m + 2) := by positivity
  have h2 : f_s / (2 : ℝ) ^ (m + 2) ≤ f_s / (2 : ℝ) ^ (m + 1) := by
    gcongr <;> norm_num
  exact Set.Icc_union_Icc_eq_Icc h1 h2

/-- At layer $\ell \ge 1$, the approximation band $[0, f_s / 2^{\ell+1}]$ and detail band
$[f_s / 2^{\ell+1}, f_s / 2^\ell]$ intersect solely at the cutoff frequency $f_s / 2^{\ell+1}$
(Section 3.2, Equation (3), Figure `wavelet_tree.png`). -/
theorem approxBand_inter_detailBand {f_s : ℝ} (hf : 0 ≤ f_s) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    approxBand f_s ℓ ∩ detailBand f_s ℓ = {f_s / (2 : ℝ) ^ (ℓ + 1)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hℓ)
  rw [approxBand_def, detailBand_def]
  have h1 : 0 ≤ f_s / (2 : ℝ) ^ (m + 2) := by positivity
  have h2 : f_s / (2 : ℝ) ^ (m + 2) ≤ f_s / (2 : ℝ) ^ (m + 1) := by
    gcongr <;> norm_num
  exact Set.Icc_inter_Icc_eq_singleton h1 h2

/-- Detail subbands at non-adjacent decomposition layers ($\ell_1 + 1 < \ell_2$) have strictly
separated frequency ranges $[f_s / 2^{\ell_2+1}, f_s / 2^{\ell_2}]$ and
$[f_s / 2^{\ell_1+1}, f_s / 2^{\ell_1}]$ and are disjoint for $f_s > 0$
(Section 3.2, Equation (3), Figure `wavelet_tree.png`). -/
theorem detailBand_disjoint {f_s : ℝ} (hf : 0 < f_s) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ + 1 < ℓ₂) :
    Disjoint (detailBand f_s ℓ₁) (detailBand f_s ℓ₂) := by
  rw [detailBand_def, detailBand_def, Set.disjoint_left]
  intro x hx₁ hx₂
  have hlt : f_s / (2 : ℝ) ^ ℓ₂ < f_s / (2 : ℝ) ^ (ℓ₁ + 1) :=
    div_lt_div_of_pos_left hf (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
  linarith [hx₁.1, hx₂.2]

/-- Across $L$ decomposition layers, the leaf frequency bands $\{A_L, D_1, \ldots, D_L\}$ cover
the entire Nyquist frequency interval $[0, f_s / 2]$. -/
theorem nyquist_band_partition {f_s : ℝ} (hf : 0 ≤ f_s) (L : ℕ) :
    approxBand f_s L ∪ ⋃ ℓ ∈ Finset.Icc 1 L, detailBand f_s ℓ = Set.Icc 0 (f_s / 2) := by
  induction L with
  | zero =>
    simp [approxBand_def]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.set_biUnion_insert, ← Set.union_assoc,
      approxBand_union_detailBand hf (by omega), Nat.add_sub_cancel, ih]

/-- Recursive $L$-layer wavelet subband decomposition: repeated splitting
$A_\ell = A_{\ell+1} + D_{\ell+1}$ for $0 \le \ell < L$ expresses the original signal $A_0$ as
$A_0 = A_L + \sum_{\ell=1}^L D_\ell$ (Section 3.2, Equation (4), Figure `wavelet_tree.png`). -/
theorem recursive_subband_decomp {H : Type*} [AddCommGroup H] (A D : ℕ → H) (L : ℕ)
    (hstep : ∀ ℓ < L, A ℓ = A (ℓ + 1) + D (ℓ + 1)) :
    A 0 = A L + ∑ i : Fin L, D (i.1 + 1) := by
  induction L with
  | zero =>
    simp
  | succ n ih =>
    rw [ih (fun ℓ hℓ ↦ hstep ℓ (Nat.lt_succ_of_lt hℓ)), hstep n (Nat.lt_succ_self n),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    abel

/-- Parseval energy conservation for an $L$-layer orthogonal wavelet decomposition
$S = A_L + \sum_{\ell=1}^L D_\ell$ in a real inner product space:
$\|S\|^2 = \|A_L\|^2 + \sum_{\ell=1}^L \|D_\ell\|^2$. -/
theorem parseval_subband_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℕ} (A_L : H) (D : Fin L → H)
    (hDD : ∀ i j : Fin L, i ≠ j → ⟪D i, D j⟫_ℝ = 0)
    (hAD : ∀ i : Fin L, ⟪A_L, D i⟫_ℝ = 0) :
    ‖A_L + ∑ i : Fin L, D i‖ ^ 2 = ‖A_L‖ ^ 2 + ∑ i : Fin L, ‖D i‖ ^ 2 := by
  have horth_sum : ⟪A_L, ∑ i : Fin L, D i⟫_ℝ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hAD i
  have hpyth1 : ‖A_L + ∑ i : Fin L, D i‖ ^ 2 = ‖A_L‖ ^ 2 + ‖∑ i : Fin L, D i‖ ^ 2 := by
    rw [norm_add_sq_real, horth_sum]
    ring
  have hpyth2 : ‖∑ i : Fin L, D i‖ ^ 2 = ∑ i : Fin L, ‖D i‖ ^ 2 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_mul_norm, sq]
    · intro j _ hji
      exact hDD i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hpyth1, hpyth2]

/-- Relative subband energy ratios $\frac{\|A_L\|^2}{\|S\|^2}$ and $\frac{\|D_\ell\|^2}{\|S\|^2}$
sum to $1$ for every nonzero signal $S = A_L + \sum_{\ell=1}^L D_\ell$. -/
theorem subband_energy_ratio_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : ℕ} {S A_L : H} {D : Fin L → H}
    (hS : S ≠ 0)
    (hdecomp : S = A_L + ∑ i : Fin L, D i)
    (hDD : ∀ i j : Fin L, i ≠ j → ⟪D i, D j⟫_ℝ = 0)
    (hAD : ∀ i : Fin L, ⟪A_L, D i⟫_ℝ = 0) :
    ‖A_L‖ ^ 2 / ‖S‖ ^ 2 + ∑ i : Fin L, ‖D i‖ ^ 2 / ‖S‖ ^ 2 = 1 := by
  have hnorm_ne : ‖S‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hS)
  rw [← Finset.sum_div, ← add_div, ← parseval_subband_energy A_L D hDD hAD, ← hdecomp,
    div_self hnorm_ne]

/-- Orthogonal MRA approximation projection $A_\ell = P_{V_\ell}(S)$ at resolution level $\ell$. -/
noncomputable def mraApprox {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, (V ℓ).HasOrthogonalProjection] (ℓ : ℕ) (S : H) : H :=
  ((V ℓ).orthogonalProjectionOnto S : H)

/-- Orthogonal MRA detail projection $D_\ell = P_{V_\ell^\perp \cap V_{\ell-1}}(S)$ at level
$\ell \ge 1$. -/
noncomputable def mraDetail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    (ℓ : ℕ) (S : H) : H :=
  (((V ℓ)ᗮ ⊓ V (ℓ - 1)).orthogonalProjectionOnto S : H)

/-- One-indexed MRA detail projection $D_{i+1}$ for $i \in \mathrm{Fin}\,L$. -/
noncomputable def mraDetail1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    {L : ℕ} (i : Fin L) (S : H) : H :=
  mraDetail V (i.1 + 1) S

private lemma mra_antitone_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) {L : ℕ} (hV : ∀ ℓ < L, V (ℓ + 1) ≤ V ℓ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    V b ≤ V a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    exact (hV k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hb)).trans (ih (Nat.le_of_succ_le hb))

/-- Single-scale orthogonal MRA splitting $A_\ell = A_{\ell+1} + D_{\ell+1}$ for nested complete
approximation subspaces $V_{\ell+1} \le V_\ell$ (Section 3.2, Equation (4)). -/
theorem mraApprox_eq_add_mraDetail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, (V ℓ).HasOrthogonalProjection]
    [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    {L : ℕ} (hV : ∀ ℓ < L, V (ℓ + 1) ≤ V ℓ) (S : H) {ℓ : ℕ} (hℓ : ℓ < L) :
    mraApprox V ℓ S = mraApprox V (ℓ + 1) S + mraDetail V (ℓ + 1) S := by
  have hsub : V (ℓ + 1) ≤ V (ℓ + 1 - 1) := by
    simpa only [Nat.add_sub_cancel] using hV ℓ hℓ
  have hmem_W : (V ℓ).starProjection S - (V (ℓ + 1)).starProjection S ∈
      (V (ℓ + 1))ᗮ ⊓ V (ℓ + 1 - 1) := by
    refine ⟨(Submodule.mem_orthogonal' _ _).2 fun u hu ↦ ?_, ?_⟩
    · have hu_l : u ∈ V ℓ := by
        simpa only [Nat.add_sub_cancel] using hsub hu
      rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right,
        Submodule.inner_starProjection_left_eq_right,
        (V ℓ).starProjection_eq_self_iff.mpr hu_l,
        (V (ℓ + 1)).starProjection_eq_self_iff.mpr hu, sub_self]
    · rw [Nat.add_sub_cancel]
      exact (V ℓ).sub_mem (Submodule.starProjection_apply_mem _ S)
        ((hV ℓ hℓ) (Submodule.starProjection_apply_mem _ S))
  have horth : S - ((V ℓ).starProjection S - (V (ℓ + 1)).starProjection S) ∈
      ((V (ℓ + 1))ᗮ ⊓ V (ℓ + 1 - 1))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    have hz_l : z ∈ V ℓ := (Nat.add_sub_cancel ℓ 1) ▸ hz.2
    have hsplit : S - ((V ℓ).starProjection S - (V (ℓ + 1)).starProjection S) =
        (S - (V ℓ).starProjection S) + (V (ℓ + 1)).starProjection S := by abel
    rw [hsplit, inner_add_left, Submodule.starProjection_inner_eq_zero S z hz_l,
      (Submodule.mem_orthogonal _ _).1 hz.1 _ (Submodule.starProjection_apply_mem _ S),
      add_zero]
  have hproj : ((V (ℓ + 1))ᗮ ⊓ V (ℓ + 1 - 1)).starProjection S =
      (V ℓ).starProjection S - (V (ℓ + 1)).starProjection S :=
    Submodule.eq_starProjection_of_mem_orthogonal hmem_W horth
  change (V ℓ).starProjection S =
    (V (ℓ + 1)).starProjection S + ((V (ℓ + 1))ᗮ ⊓ V (ℓ + 1 - 1)).starProjection S
  rw [hproj]
  abel

/-- Detail projections at distinct levels $i \ne j$ are pairwise orthogonal in $H$
(Section 3.2, Equation (6)). -/
theorem inner_mraDetail1_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    {L : ℕ} (hV : ∀ ℓ < L, V (ℓ + 1) ≤ V ℓ) (S : H) {i j : Fin L} (hij : i ≠ j) :
    ⟪mraDetail1 V i S, mraDetail1 V j S⟫_ℝ = 0 := by
  have aux : ∀ {a b : Fin L}, a.1 < b.1 → ⟪mraDetail1 V a S, mraDetail1 V b S⟫_ℝ = 0 := by
    intro a b hab
    have hmem_a : mraDetail1 V a S ∈ (V (a.1 + 1))ᗮ :=
      (((V (a.1 + 1))ᗮ ⊓ V (a.1 + 1 - 1)).orthogonalProjectionOnto S).2.1
    have hmem_b : mraDetail1 V b S ∈ V b.1 :=
      (Nat.add_sub_cancel b.1 1) ▸
        (((V (b.1 + 1))ᗮ ⊓ V (b.1 + 1 - 1)).orthogonalProjectionOnto S).2.2
    have hsub : V b.1 ≤ V (a.1 + 1) := mra_antitone_le V hV hab b.2.le
    exact (Submodule.mem_orthogonal' _ _).1 hmem_a _ (hsub hmem_b)
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact aux hlt
  · exact absurd (Fin.ext heq) hij
  · rw [real_inner_comm]
    exact aux hgt

/-- The coarsest approximation projection $A_L$ is orthogonal to every detail projection $D_{i+1}$
(Section 3.2, Equation (6)). -/
theorem inner_mraApprox_mraDetail1_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, (V ℓ).HasOrthogonalProjection]
    [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    {L : ℕ} (hV : ∀ ℓ < L, V (ℓ + 1) ≤ V ℓ) (S : H) (i : Fin L) :
    ⟪mraApprox V L S, mraDetail1 V i S⟫_ℝ = 0 := by
  have hmem_i : mraDetail1 V i S ∈ (V (i.1 + 1))ᗮ :=
    (((V (i.1 + 1))ᗮ ⊓ V (i.1 + 1 - 1)).orthogonalProjectionOnto S).2.1
  have hmem_L : mraApprox V L S ∈ V L := ((V L).orthogonalProjectionOnto S).2
  have hsub : V L ≤ V (i.1 + 1) := mra_antitone_le V hV i.2 le_rfl
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal' _ _).1 hmem_i _ (hsub hmem_L)

/-- Multi-level orthogonal MRA decomposition $A_0 = A_L + \sum_{i=0}^{L-1} D_{i+1}$
(Section 3.2, Equation (4)). -/
theorem mra_orthogonal_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, (V ℓ).HasOrthogonalProjection]
    [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    {L : ℕ} (hV : ∀ ℓ < L, V (ℓ + 1) ≤ V ℓ) (S : H) :
    mraApprox V 0 S = mraApprox V L S + ∑ i : Fin L, mraDetail1 V i S :=
  recursive_subband_decomp (mraApprox V · S) (mraDetail V · S) L
    (fun _ hℓ ↦ mraApprox_eq_add_mraDetail V hV S hℓ)

/-- Parseval energy identity $\|A_0\|^2 = \|A_L\|^2 + \sum_{i=0}^{L-1} \|D_{i+1}\|^2$ for
orthogonal MRA projections (Section 3.2, Equation (7)). -/
theorem mra_parseval_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℕ → Submodule ℝ H) [∀ ℓ, (V ℓ).HasOrthogonalProjection]
    [∀ ℓ, ((V ℓ)ᗮ ⊓ V (ℓ - 1)).HasOrthogonalProjection]
    {L : ℕ} (hV : ∀ ℓ < L, V (ℓ + 1) ≤ V ℓ) (S : H) :
    ‖mraApprox V 0 S‖ ^ 2 = ‖mraApprox V L S‖ ^ 2 + ∑ i : Fin L, ‖mraDetail1 V i S‖ ^ 2 := by
  rw [mra_orthogonal_decomp V hV S]
  exact parseval_subband_energy (mraApprox V L S) (fun i ↦ mraDetail1 V i S)
    (fun _ _ hij ↦ inner_mraDetail1_eq_zero V hV S hij)
    (fun i ↦ inner_mraApprox_mraDetail1_eq_zero V hV S i)

private lemma dist_energyComplement_eq {m : ℕ} (c : Fin m → ℝ) (i : Fin m) :
    dist ((∑ r : Fin m, (c r) ^ 2) - (c i) ^ 2) 0 = (∑ r : Fin m, (c r) ^ 2) - (c i) ^ 2 := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  exact sub_nonneg.mpr (Finset.single_le_sum (fun r _ ↦ sq_nonneg (c r)) (Finset.mem_univ i))

/-- Top-$k$ selected coefficients are ordered in non-increasing order of energy $|c|^2$
(Section 3.2, Equation (8)). -/
theorem topKEnergyCoeffs_antitone {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ)
    {l₁ l₂ : Fin k} (hl : l₁ ≤ l₂) :
    (topKEnergyCoeffs hk c l₂) ^ 2 ≤ (topKEnergyCoeffs hk c l₁) ^ 2 := by
  have hNN := ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding
    (hk.trans_eq (Fintype.card_fin m).symm)
    (fun i : Fin m ↦ (∑ r : Fin m, (c r) ^ 2) - (c i) ^ 2) 0
  have hmono := hNN.monotone_dist hl
  simp only [← topKEnergyIndices_def hk c, dist_energyComplement_eq] at hmono
  rw [topKEnergyCoeffs_def, topKEnergyCoeffs_def]
  linarith

/-- Every unselected coefficient has energy at most that of every top-$k$ selected coefficient
(Section 3.2, Equation (8)). -/
theorem topKEnergyCoeffs_le_of_notMem {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ)
    (l : Fin k) {j : Fin m} (hj : j ∉ Set.range (topKEnergyIndices hk c)) :
    (c j) ^ 2 ≤ (topKEnergyCoeffs hk c l) ^ 2 := by
  have hNN := ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding
    (by simpa using hk) (fun i : Fin m ↦ (∑ r : Fin m, (c r) ^ 2) - (c i) ^ 2) 0
  rw [← topKEnergyIndices_def hk c] at hNN
  have hle := hNN.dist_le_of_notMem_range l hj
  rw [dist_energyComplement_eq, dist_energyComplement_eq] at hle
  rw [topKEnergyCoeffs_def]
  linarith

/-- The energy retained by the top-$k$ selected coefficients is bounded above by the total
subband coefficient energy $\sum_{i=1}^m c_i^2$ (Section 3.2, Equation (8)). -/
theorem sum_sq_topKEnergyCoeffs_le {m k : ℕ} (hk : k ≤ m) (c : Fin m → ℝ) :
    ∑ l : Fin k, (topKEnergyCoeffs hk c l) ^ 2 ≤ ∑ i : Fin m, (c i) ^ 2 := by
  have hinj : Function.Injective (topKEnergyIndices hk c) := (topKEnergyIndices hk c).injective
  calc
    ∑ l : Fin k, (topKEnergyCoeffs hk c l) ^ 2 =
        ∑ i ∈ Finset.univ.image (topKEnergyIndices hk c), (c i) ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [topKEnergyCoeffs_def]
    _ ≤ ∑ i : Fin m, (c i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

/-- A category $c$ never belongs to its own top-$K$ similar neighbor set
$N(c) \subseteq C \setminus \{c\}$ (Section 3.5). -/
theorem notMem_topKSimilarNeighbors_self {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (emb : C → E) (K : ℕ) (c : C) (hK : K ≤ Fintype.card {c' : C // c' ≠ c}) :
    c ∉ topKSimilarNeighbors emb K c hK := by
  rw [topKSimilarNeighbors_def, Finset.mem_image]
  rintro ⟨l, _, hl⟩
  exact (ProbabilityTheory.nearestNeighborEmbedding hK _ 0 l).2 hl

/-- The top-$K$ similar neighbor set $N(c)$ has exact cardinality $K$ whenever
$K \le |C \setminus \{c\}|$ (Section 3.5). -/
theorem card_topKSimilarNeighbors {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (emb : C → E) (K : ℕ) (c : C) (hK : K ≤ Fintype.card {c' : C // c' ≠ c}) :
    (topKSimilarNeighbors emb K c hK).card = K := by
  rw [topKSimilarNeighbors_def, Finset.card_image_of_injective]
  · exact Finset.card_fin K
  · intro l₁ l₂ h
    exact (ProbabilityTheory.nearestNeighborEmbedding hK _ 0).injective (Subtype.ext h)

private lemma dist_one_sub_cosineSimilarity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    dist (1 - InnerProductSpace.cosineSimilarity x y) 0 =
      1 - InnerProductSpace.cosineSimilarity x y := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  exact sub_nonneg.mpr (abs_le.mp (InnerProductSpace.abs_cosineSimilarity_le_one x y)).2

/-- Every selected neighbor $c_1 \in N(c)$ has cosine similarity with $c$ at least as large as
every unselected category $c_2 \notin N(c)$ ($c_2 \ne c$) (Section 3.5). -/
theorem cosineSimilarity_le_of_mem_topKSimilarNeighbors {C E : Type*} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (emb : C → E) (K : ℕ) (c : C) (hK : K ≤ Fintype.card {c' : C // c' ≠ c})
    {c₁ c₂ : C} (hc₁ : c₁ ∈ topKSimilarNeighbors emb K c hK)
    (hc₂ : c₂ ∉ topKSimilarNeighbors emb K c hK) (hne : c₂ ≠ c) :
    InnerProductSpace.cosineSimilarity (emb c) (emb c₂) ≤
      InnerProductSpace.cosineSimilarity (emb c) (emb c₁) := by
  let f : {c' : C // c' ≠ c} → ℝ :=
    fun c' ↦ 1 - InnerProductSpace.cosineSimilarity (emb c) (emb c'.1)
  let σ := ProbabilityTheory.nearestNeighborEmbedding hK f 0
  have hNN := ProbabilityTheory.isNearestNeighborEmbedding_nearestNeighborEmbedding hK f 0
  rw [topKSimilarNeighbors_def, Finset.mem_image] at hc₁
  rcases hc₁ with ⟨l, _, rfl⟩
  have hj : (⟨c₂, hne⟩ : {c' : C // c' ≠ c}) ∉ Set.range σ := fun ⟨l', hl'⟩ ↦
    hc₂ (topKSimilarNeighbors_def emb K c hK ▸
      Finset.mem_image.mpr ⟨l', Finset.mem_univ l', congrArg Subtype.val hl'⟩)
  have hle := hNN.dist_le_of_notMem_range l hj
  simp only [f, dist_one_sub_cosineSimilarity] at hle
  linarith

/-- The first $k$ coordinates $0, \ldots, k-1$ of `concatSubbandFeatures` recover the lowest-band
approximation coefficients $A_L^{(1:k)}$ (Section 3.2, Equation (10)). -/
@[simp] theorem concatSubbandFeatures_approx (L k : ℕ) (aCoeffs : Fin k → ℝ)
    (dCoeffs : Fin L → Fin k → ℝ) (j : Fin k) :
    (concatSubbandFeatures L k aCoeffs dCoeffs).ofLp
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left k (Nat.succ_pos L))⟩ =
      aCoeffs j := by
  rw [concatSubbandFeatures_apply, dite_eq_left (Nat.div_eq_of_lt j.2)]
  congr 1
  ext
  exact Nat.mod_eq_of_lt j.2

/-- Coordinates $(L - \ell)k + j$ of `concatSubbandFeatures` recover the $j$-th detail
coefficient of band $D_{\ell+1}$ in reverse layer order $D_L^{(1:k)}, \ldots, D_1^{(1:k)}$
(Section 3.2, Equation (10)). -/
@[simp] theorem concatSubbandFeatures_detail (L k : ℕ) (aCoeffs : Fin k → ℝ)
    (dCoeffs : Fin L → Fin k → ℝ) (ℓ : Fin L) (j : Fin k) :
    (concatSubbandFeatures L k aCoeffs dCoeffs).ofLp
        ⟨(L - ℓ.1) * k + j.1, by
          have h1 : L - ℓ.1 ≤ L := Nat.sub_le L ℓ.1
          have h2 : (L - ℓ.1) * k + j.1 < (L - ℓ.1 + 1) * k := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_lt_add_left j.2 _
          exact Nat.lt_of_lt_of_le h2
            (Nat.mul_le_mul_right k (Nat.add_le_add_right h1 1))⟩ =
      dCoeffs ℓ j := by
  rw [concatSubbandFeatures_apply]
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  have hdiv : ((L - ℓ.1) * k + j.1) / k = L - ℓ.1 := by
    rw [Nat.mul_comm (L - ℓ.1) k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : ((L - ℓ.1) * k + j.1) % k = j.1 := by
    rw [Nat.mul_comm (L - ℓ.1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hne : ((L - ℓ.1) * k + j.1) / k ≠ 0 := by
    rw [hdiv]
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt ℓ.2)
  have hlt : ((L - ℓ.1) * k + j.1) / k - 1 < L := by
    rw [hdiv]
    omega
  rw [dite_eq_right hne, dite_eq_left hlt]
  refine congrArg₂ dCoeffs (Fin.ext ?_) (Fin.ext hmod)
  simp only [hdiv]
  exact Nat.sub_sub_self ℓ.2.le

end WaveletFeatures

/-! ### 3. Learnable Diagonal Riemannian Metric and Geodesic Distance (Section 3.3) -/

section DiagonalRiemannianMetric

/-- Every diagonal metric weight $a_i = \exp(\theta_i)$ is strictly positive. -/
theorem metricWeights_pos {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 < metricWeights θ i := by
  rw [metricWeights_def]
  exact Real.exp_pos (θ.ofLp i)

/-- Initialization $\theta = 0$ yields the unit Euclidean metric weights $a_i = 1$. -/
@[simp]
theorem metricWeights_zero {d : ℕ} :
    metricWeights (0 : EuclideanSpace ℝ (Fin d)) = fun _ ↦ (1 : ℝ) := by
  ext i
  simp [metricWeights_def]

/-- Whenever every diagonal weight is strictly positive ($a_i > 0$), the diagonal metric tensor
$G = \mathrm{diag}(a_1, \ldots, a_d)$ is symmetric positive definite (Section 3.3). -/
theorem metricTensor_posDef {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    (metricTensor a).PosDef := by
  rw [metricTensor_def]
  exact Matrix.PosDef.diagonal ha

/-- Under the exponential reparameterization $a_i = \exp(\theta_i)$, the metric tensor
$G(\theta) = \mathrm{diag}(\exp(\theta_1), \ldots, \exp(\theta_d))$ is automatically positive
definite for every $\theta \in \mathbb{R}^d$ (Section 3.3, line 191). -/
theorem metricTensor_metricWeights_posDef {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    (metricTensor (metricWeights θ)).PosDef :=
  metricTensor_posDef (metricWeights_pos θ)

/-- Unit diagonal weights $a_i = 1$ yield the identity metric tensor $G = I_d$. -/
@[simp]
theorem metricTensor_one {d : ℕ} :
    metricTensor (fun _ : Fin d ↦ (1 : ℝ)) = 1 := by
  rw [metricTensor_def, Matrix.diagonal_one]

/-- At zero parameter initialization $\theta = 0$, the diagonal metric tensor $G(0)$ reduces to the
identity matrix $I_d$ (Section 3.3, line 191). -/
theorem metricTensor_metricWeights_zero {d : ℕ} :
    metricTensor (metricWeights (0 : EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [metricWeights_zero, metricTensor_one]

/-- Quadratic-form identity $d_G^2(v_1, v_2) = (v_1 - v_2)^\top G (v_1 - v_2)$ expressing the
squared Riemannian distance via the diagonal metric tensor $G = \mathrm{diag}(a_1, \ldots, a_d)$
(Section 3.3, Equation (13)). -/
theorem riemannianDistSq_eq_dotProduct {d : ℕ} (a : Fin d → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDistSq a v₁ v₂ =
      (v₁.ofLp - v₂.ofLp) ⬝ᵥ ((metricTensor a) *ᵥ (v₁.ofLp - v₂.ofLp)) := by
  rw [riemannianDistSq_def, metricTensor_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.sub_apply]
  ring

theorem riemannianDistSq_nonneg {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ riemannianDistSq a v₁ v₂ := by
  rw [riemannianDistSq_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)

@[simp]
theorem riemannianDistSq_self {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    riemannianDistSq a v v = 0 := by
  simp [riemannianDistSq_def]

theorem riemannianDist_sq {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v₁ v₂ ^ 2 = riemannianDistSq a v₁ v₂ := by
  rw [riemannianDist_def, riemannianDistSq_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)

@[simp]
theorem riemannianDist_self {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v v = 0 := by
  simp [riemannianDist_def]

theorem riemannianDist_nonneg {d : ℕ} (a : Fin d → ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ riemannianDist a v₁ v₂ := by
  rw [riemannianDist_def]
  exact Real.sqrt_nonneg _

theorem riemannianDist_comm {d : ℕ} (a : Fin d → ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v₁ v₂ = riemannianDist a v₂ v₁ := by
  rw [riemannianDist_def, riemannianDist_def]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- Exact isometric reduction: $d_G(v_1, v_2)$ equals the standard Euclidean distance between
$\sqrt{G} v_1$ and $\sqrt{G} v_2$ in `EuclideanSpace ℝ (Fin d)`. -/
theorem riemannianDist_eq_dist_sqrtScale {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v₁ v₂ = dist (sqrtScaleVec a v₁) (sqrtScaleVec a v₂) := by
  rw [riemannianDist_def, EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.dist_eq, sq_abs, sqrtScaleVec_apply, sqrtScaleVec_apply, ← mul_sub, mul_pow,
    Real.sq_sqrt (ha i)]

theorem riemannianDist_triangle {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v₁ v₃ ≤ riemannianDist a v₁ v₂ + riemannianDist a v₂ v₃ := by
  rw [riemannianDist_eq_dist_sqrtScale ha v₁ v₃, riemannianDist_eq_dist_sqrtScale ha v₁ v₂,
    riemannianDist_eq_dist_sqrtScale ha v₂ v₃]
  exact dist_triangle _ _ _

/-- Positive definiteness of $d_G$: when $a_i > 0$ for all $i$, $d_G(v_1, v_2) = 0$ if and only
if $v_1 = v_2$. -/
theorem riemannianDist_eq_zero_iff {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist a v₁ v₂ = 0 ↔ v₁ = v₂ := by
  rw [riemannianDist_eq_dist_sqrtScale (fun i ↦ (ha i).le), dist_eq_zero]
  constructor
  · intro h
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp i) h
    simp only [sqrtScaleVec_apply] at hi
    exact mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i)) hi
  · rintro rfl
    rfl

/-- At unit weights $a_i = 1$ (corresponding to $\theta = 0$), $d_G$ reduces to the standard
Euclidean distance on `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem riemannianDist_one {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist (fun _ : Fin d ↦ (1 : ℝ)) v₁ v₂ = dist v₁ v₂ := by
  rw [riemannianDist_eq_dist_sqrtScale (fun _ ↦ zero_le_one)]
  congr 1 <;> (ext i; simp)

/-- At zero parameter initialization $\theta = 0$, the exponential-weight Riemannian distance
$d_{G(0)}$ reduces directly to the standard Euclidean distance (Section 3.3, line 191). -/
theorem riemannianDist_metricWeights_zero {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    riemannianDist (metricWeights (0 : EuclideanSpace ℝ (Fin d))) v₁ v₂ = dist v₁ v₂ := by
  rw [metricWeights_zero, riemannianDist_one]

private noncomputable def sqrtScaleCLM {d : ℕ} (a : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin (Matrix.diagonal fun i ↦ Real.sqrt (a i))).toContinuousLinearMap

private lemma sqrtScaleCLM_apply {d : ℕ} (a : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    sqrtScaleCLM a v = sqrtScaleVec a v := by
  ext i
  simp [sqrtScaleCLM, sqrtScaleVec_apply, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

private lemma isContDiffDiffeomorph_sqrtScaleVec {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    IsContDiffDiffeomorph ℝ ∞ (sqrtScaleVec a) := by
  have h1 : ContDiff ℝ ∞ (sqrtScaleVec a) := by
    simpa only [funext (sqrtScaleCLM_apply a)] using (sqrtScaleCLM a).contDiff
  have h2 : ContDiff ℝ ∞ (sqrtScaleVec (fun i ↦ (a i)⁻¹)) := by
    simpa only [funext (sqrtScaleCLM_apply (fun i ↦ (a i)⁻¹))] using
      (sqrtScaleCLM (fun i ↦ (a i)⁻¹)).contDiff
  refine ⟨h1, sqrtScaleVec (fun i ↦ (a i)⁻¹), fun v ↦ ?_, fun v ↦ ?_, h2⟩
  · ext i
    simp only [sqrtScaleVec_apply]
    rw [Real.sqrt_inv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i)), one_mul]
  · ext i
    simp only [sqrtScaleVec_apply]
    rw [Real.sqrt_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i)), one_mul]

private noncomputable abbrev unitMatrixMetric (d : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :=
  TauCeti.Manifold.matrixRiemannianMetric
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
    (fun _ _ ↦ contDiff_const) (fun _ ↦ Matrix.PosDef.one)

private lemma dist_unitMatrixMetric_eq {d : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    dist (TauCeti.WithMetric.toWithMetric (unitMatrixMetric d) y₁)
      (TauCeti.WithMetric.toWithMetric (unitMatrixMetric d) y₂) = dist y₁ y₂ := by
  have hsum (z v : EuclideanSpace ℝ (Fin d)) :
      ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * v i * v j = 1 * ‖v‖ ^ 2 := by
    rw [← TauCeti.Manifold.matrixBilinearForm_apply,
      TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin, one_mul]
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [h1, real_inner_self_eq_norm_sq]
  have hle := TauCeti.Manifold.dist_matrixRiemannianMetric_le (n := d) (m := ∞)
    (g := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (hg_smooth := fun _ _ ↦ contDiff_const)
    (hg_pos := fun _ ↦ Matrix.PosDef.one) (c_max := 1) zero_le_one (fun z v ↦ (hsum z v).le) y₁ y₂
  have hge := TauCeti.Manifold.dist_matrixRiemannianMetric_ge (n := d) (m := ∞)
    (g := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (hg_smooth := fun _ _ ↦ contDiff_const)
    (hg_pos := fun _ ↦ Matrix.PosDef.one) (c_min := 1) zero_le_one (fun z v ↦ (hsum z v).ge) y₁ y₂
  simp only [Real.sqrt_one, one_mul] at hle hge
  rw [dist_eq_norm]
  exact le_antisymm hle hge

private noncomputable def fiberToUnitIsometry {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (TauCeti.WithMetric (diagonalRiemannianMetric a ha))
      (TauCeti.WithMetric (unitMatrixMetric d)) where
  toDiffeomorph :=
    ((TauCeti.WithMetric.diffeomorph (diagonalRiemannianMetric a ha) ∞).trans
      (TauCeti.Manifold.toManifoldDiffeomorph (isContDiffDiffeomorph_sqrtScaleVec a ha))).trans
      (TauCeti.WithMetric.diffeomorph (unitMatrixMetric d) ∞).symm
  inner_mfderiv' p v w := by
    let gA := diagonalRiemannianMetric a ha
    let g1 := unitMatrixMetric d
    let eE := TauCeti.Manifold.toManifoldDiffeomorph (isContDiffDiffeomorph_sqrtScaleVec a ha)
    let e : TauCeti.WithMetric gA ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯ TauCeti.WithMetric g1 :=
      ((TauCeti.WithMetric.diffeomorph gA ∞).trans eE).trans
        (TauCeti.WithMetric.diffeomorph g1 ∞).symm
    have hcomp : (e : TauCeti.WithMetric gA → TauCeti.WithMetric g1) =
        (TauCeti.WithMetric.toWithMetric g1) ∘ (sqrtScaleCLM a) ∘
          TauCeti.WithMetric.ofWithMetric := by
      ext x; simp [e, eE, sqrtScaleCLM_apply]
    have hd_to : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (TauCeti.WithMetric.toWithMetric g1) :=
      (TauCeti.WithMetric.contMDiff_toWithMetric (k := 1)).mdifferentiable one_ne_zero
    have hd_lin : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (sqrtScaleCLM a) :=
      ((sqrtScaleCLM a).contDiff (n := 1)).contMDiff.mdifferentiable one_ne_zero
    have hd_of : MDifferentiable 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gA → _) :=
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiable one_ne_zero
    have hder (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (e p)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p u) =
        sqrtScaleVec a (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p u) := by
      rw [hcomp, mfderiv_comp_apply p (hd_to _) (hd_lin.comp hd_of p) u,
        mfderiv_comp_apply p (hd_lin _) (hd_of p) u]
      have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric gA → _) p u = u := by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; rfl
      have h2 (y : EuclideanSpace ℝ (Fin d)) :
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
            (sqrtScaleCLM a) y u = sqrtScaleCLM a u := by
        rw [mfderiv_eq_fderiv, (sqrtScaleCLM a).fderiv (x := y)]; rfl
      rw [h1, h2 _, TauCeti.WithMetric.mfderiv_toWithMetric]
      exact sqrtScaleCLM_apply a u
    have h_lhs : inner ℝ
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p w) =
        ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (e p)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p v)) i *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (e p)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p w)) j :=
      TauCeti.Manifold.inner_withMetric_matrixRiemannianMetric (e p) _ _
    have h_rhs : inner ℝ v w = ∑ i : Fin d, ∑ j : Fin d, metricTensor a i j *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p v) i *
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p w) j :=
      TauCeti.Manifold.inner_withMetric_matrixRiemannianMetric
        (g := fun _ ↦ metricTensor a) (hg_smooth := fun _ _ ↦ contDiff_const)
        (hg_pos := fun _ ↦ Matrix.PosDef.diagonal ha) p v w
    change inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) e p w) =
      inner ℝ v w
    rw [h_lhs, h_rhs, hder v, hder w]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, one_mul, sqrtScaleVec_apply, metricTensor_def,
        Matrix.diagonal_apply_eq]
      ring_nf
      rw [Real.sq_sqrt (ha i).le]
      ring
    · intro j _ hji
      rw [metricTensor_def, Matrix.diagonal_apply_ne _ hji.symm, zero_mul, zero_mul]
    · exact absurd (Finset.mem_univ i)
    · intro j _ hji
      rw [Matrix.one_apply_ne hji.symm, zero_mul, zero_mul]
    · exact absurd (Finset.mem_univ i)

noncomputable instance instMetricSpaceFiberRiemannianSpace {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) :
    MetricSpace (TauCeti.WithMetric (diagonalRiemannianMetric a ha)) :=
  TauCeti.Manifold.instMetricSpaceWithMetricMatrixRiemannianMetric

noncomputable instance instIsRiemannianManifoldFiberRiemannianSpace {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) :
    IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (TauCeti.WithMetric (diagonalRiemannianMetric a ha)) :=
  TauCeti.Manifold.instIsRiemannianManifoldWithMetricMatrixRiemannianMetric

/-- The geodesic Riemannian distance on `FiberRiemannianSpace a ha` coincides identically with
$d_G(v_1, v_2) = \sqrt{\sum_{i=1}^d a_i (v_{1,i} - v_{2,i})^2}$ (Section 3.3, Equation (13)). -/
theorem dist_fiberRiemannianSpace_eq {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    dist (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v₁)
      (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v₂) =
      riemannianDist a v₁ v₂ := by
  let Φ := fiberToUnitIsometry a ha
  have hiso : dist (Φ (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v₁))
      (Φ (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v₂)) =
      dist (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v₁)
        (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v₂) := by
    rw [dist_edist, dist_edist,
      IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))),
      IsRiemannianManifold.out (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))),
      Φ.riemannianEDist_eq]
  have hΦ (v : EuclideanSpace ℝ (Fin d)) :
      Φ (TauCeti.WithMetric.toWithMetric (diagonalRiemannianMetric a ha) v) =
        TauCeti.WithMetric.toWithMetric (unitMatrixMetric d) (sqrtScaleVec a v) := by
    rw [← TauCeti.RiemannianIsometry.coe_toDiffeomorph]
    simp [Φ, fiberToUnitIsometry]
  rw [← hiso, hΦ v₁, hΦ v₂, dist_unitMatrixMetric_eq,
    riemannianDist_eq_dist_sqrtScale (fun i ↦ (ha i).le)]

end DiagonalRiemannianMetric

end Papers.arxiv_2512_01151
