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

public import Papers.arxiv_2505_16958.SobolevSymbols

import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Formal Transposes and Distributional Extensions

This module formalizes formal transposes `IsFormalTranspose`, `HasFormalTranspose`, and
`formalTranspose`, defines the canonical distributional extension `distribExtension` by duality
(`main.tex:452`), constructs the explicit Fourier-synthesis formal transpose
`leftInvariantTranspose` for any left-invariant continuous linear operator
`D : C^∞(G, ℂ^n) →L[ℂ] C^∞(G, ℂ^m)`, and proves the distributional Fourier-multiplier formula
(`main.tex:420, 452`).

## Main declarations

* `Papers.«arxiv-2505.16958».IsFormalTranspose`, `Papers.«arxiv-2505.16958».HasFormalTranspose`,
  `Papers.«arxiv-2505.16958».formalTranspose`: bilinear formal transpose predicate and unique
  transpose operator.
* `Papers.«arxiv-2505.16958».distribExtension`,
  `Papers.«arxiv-2505.16958».distribExtension_vecSmoothToDistrib`: canonical distributional
  extension and agreement with `D` on `C^∞(G, ℂ^n)`.
* `Papers.«arxiv-2505.16958».leftInvariantTranspose`,
  `Papers.«arxiv-2505.16958».isFormalTranspose_leftInvariantTranspose`,
  `Papers.«arxiv-2505.16958».hasFormalTranspose_of_isLeftInvariant`: continuous formal transpose of
  every left-invariant continuous linear operator.
* `Papers.«arxiv-2505.16958».vecDistribFourierMatrix_distribExtension_of_isLeftInvariant` and its
  block-column corollary (`blockColMatrix` form): distributional Fourier-multiplier identities
  (`main.tex:420, 452`).

## Source correspondence

* `main.tex`, Section 2.1 (lines 419–420) and Section 3 (line 452):
  distributional extension of left-invariant operators via formal transpose.
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

section FormalTransposeAndExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

private lemma frobenius_norm_mul_le_l2OpNorm_mul_frobenius_norm
    {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ‖A * B‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A‖ * ‖B‖ := by
  set T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A
  have hsq : ‖A * B‖ ^ 2 ≤ (‖T‖ * ‖B‖) ^ 2 := by
    have hcol : ∀ β : Fin d,
        ∑ α : Fin d, ‖(A * B) α β‖ ^ 2 = ‖T (WithLp.toLp 2 (fun γ : Fin d ↦ B γ β))‖ ^ 2 :=
      fun β ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp [T, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hB_col : ∀ β : Fin d,
        ‖WithLp.toLp 2 (fun γ : Fin d ↦ B γ β)‖ ^ 2 = ∑ α : Fin d, ‖B α β‖ ^ 2 := fun β ↦ by
      rw [EuclideanSpace.norm_sq_eq]
    calc ‖A * B‖ ^ 2
        = ∑ β : Fin d, ∑ α : Fin d, ‖(A * B) α β‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
      _ = ∑ β : Fin d, ‖T (WithLp.toLp 2 (fun γ : Fin d ↦ B γ β))‖ ^ 2 := by
          simp_rw [hcol]
      _ ≤ ∑ β : Fin d, (‖T‖ * ‖WithLp.toLp 2 (fun γ : Fin d ↦ B γ β)‖) ^ 2 :=
          Finset.sum_le_sum fun β _ ↦ pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      _ = ‖T‖ ^ 2 * ∑ β : Fin d, ∑ α : Fin d, ‖B α β‖ ^ 2 := by
          simp_rw [mul_pow, hB_col, ← Finset.mul_sum]
      _ = (‖T‖ * ‖B‖) ^ 2 := by
          rw [mul_pow, frobenius_norm_sq_eq_sum, Finset.sum_comm]
  rw [← Real.sqrt_sq (norm_nonneg (A * B))]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (norm_nonneg T) (norm_nonneg B)))

private noncomputable def onePlusLaplacian : SmoothFun E G →L[ℂ] SmoothFun E G :=
  ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami

omit [FiniteDimensional ℝ E] in
private lemma integrable_mul_smooth_sym [MeasurableSpace G] [BorelSpace G]
    (f φ : SmoothFun E G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    Integrable (fun x ↦ f x * φ x) (TauCeti.haarProb G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact TauCeti.integrable_continuousMap G ⟨_, f.contMDiff.continuous.mul φ.contMDiff.continuous⟩

private lemma onePlusLaplacian_conjRepEntrySmooth (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim) :
    onePlusLaplacian (E := E) (conjRepEntrySmooth m α β) =
      ((1 + laplaceEigenvalue (E := E) m : ℝ) : ℂ) • conjRepEntrySmooth m α β := by
  have h1 : posLaplaceBeltrami (conjRepEntrySmooth (E := E) m α β) =
      (laplaceEigenvalue (E := E) m : ℂ) • conjRepEntrySmooth m α β := by
    rw [conjRepEntrySmooth_def, posLaplaceBeltrami_conjSmooth, posLaplaceBeltrami_repEntrySmooth]
    ext x; simp [conjSmooth_apply]
  change conjRepEntrySmooth m α β + posLaplaceBeltrami (conjRepEntrySmooth m α β) = _
  rw [h1]; ext x; simp [complex_smul_apply]; ring

private lemma iterate_onePlusLaplacian_conjRepEntrySmooth (k : ℕ) (m : TauCeti.IrrepModel ℂ G)
    (α β : Fin m.dim) :
    ((onePlusLaplacian (E := E) (G := G))^[k]) (conjRepEntrySmooth m α β) =
      (((1 + laplaceEigenvalue (E := E) m : ℝ) ^ k : ℝ) : ℂ) • conjRepEntrySmooth m α β := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, onePlusLaplacian_conjRepEntrySmooth, smul_smul]
    congr 1; push_cast; ring

private lemma integral_onePlusLaplacian_mul [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] (f ψ : SmoothFun E G) :
    ∫ x, onePlusLaplacian f x * ψ x ∂TauCeti.haarProb G =
      ∫ x, f x * onePlusLaplacian ψ x ∂TauCeti.haarProb G := by
  change ∫ x, (f x + posLaplaceBeltrami f x) * ψ x ∂TauCeti.haarProb G =
    ∫ x, f x * (ψ x + posLaplaceBeltrami ψ x) ∂TauCeti.haarProb G
  simp_rw [add_mul, mul_add]
  rw [integral_add (integrable_mul_smooth_sym f ψ)
      (integrable_mul_smooth_sym (posLaplaceBeltrami f) ψ),
    integral_add (integrable_mul_smooth_sym f ψ)
      (integrable_mul_smooth_sym f (posLaplaceBeltrami ψ)),
    integral_posLaplaceBeltrami_mul f ψ]

private lemma smoothFourierMatrix_iterate_onePlusLaplacian [MeasurableSpace G] [BorelSpace G]
    (k : ℕ) (f : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G) :
    smoothFourierMatrix (((onePlusLaplacian (E := E) (G := G))^[k]) f) ξ =
      ((japaneseBracket (E := E) ξ ^ (2 * k) : ℝ) : ℂ) • smoothFourierMatrix f ξ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro α β
  rw [Matrix.smul_apply, smul_eq_mul, smoothFourierMatrix_apply_eq, smoothFourierMatrix_apply_eq]
  simp only [smoothToDistrib_apply]
  have hid : ∀ (r : ℕ) (g : SmoothFun E G),
      ∫ x, (((onePlusLaplacian (E := E) (G := G))^[r]) g) x *
        conjRepEntrySmooth ξ.model β α x ∂TauCeti.haarProb G =
      ∫ x, g x * (((onePlusLaplacian (E := E) (G := G))^[r])
        (conjRepEntrySmooth ξ.model β α)) x ∂TauCeti.haarProb G := fun r ↦ by
    induction r with
    | zero => intro g; rfl
    | succ r ih =>
      intro g
      conv_lhs => rw [Function.iterate_succ_apply _ r]
      rw [ih (onePlusLaplacian g), integral_onePlusLaplacian_mul]
      conv_rhs => rw [Function.iterate_succ_apply' _ r]
  simp_rw [mul_comm (conjRepEntrySmooth _ _ _ _)]
  rw [hid k f, iterate_onePlusLaplacian_conjRepEntrySmooth]
  have hpow : (1 + laplaceEigenvalue (E := E) ξ.model) ^ k =
      japaneseBracket (E := E) ξ ^ (2 * k) := by
    rw [← sq_japaneseBracket, pow_mul]
  rw [hpow]
  simp only [complex_smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

private lemma exists_finiteAtlasSeminorm_zero_bound_sym :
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

private lemma l2OpNorm_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) Aᴴ‖ =
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A‖ := by
  set T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A
  set S := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) Aᴴ
  have hadj : S = ContinuousLinearMap.adjoint T := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, T, S, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def, map_sum,
      map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hadj, ContinuousLinearMap.adjoint.norm_map]

private lemma frobenius_norm_smul_real (r : ℝ) {R S : Type*} [Fintype R] [Fintype S]
    (A : Matrix R S ℂ) :
    ‖(r : ℂ) • A‖ = |r| * ‖A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg ((r : ℂ) • A)), ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r)]
  congr 1; simp only [frobenius_norm_sq_eq_sum, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

omit [FiniteDimensional ℝ E] [CompactSpace G] in
private lemma norm_chartCkSeminorm_smul_complex (x₀ : G)
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) (c : ℂ)
    (f : SmoothFun E G) :
    ContMDiffMap.chartCkSeminorm x₀ K k (by simp) (c • f) ≤
      ‖c‖ * ContMDiffMap.chartCkSeminorm x₀ K k (by simp) f := by
  refine (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k (by simp) (c • f)
    (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))).mpr fun m hm z hz ↦ ?_
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  let Lc : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℂ ℂ c : ℂ →L[ℂ] ℂ).restrictScalars ℝ
  have hLc_norm : ‖Lc‖ ≤ ‖c‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by simp [Lc]
  have hcomp : ((c • f : SmoothFun E G) : G → ℂ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm =
      Lc ∘ ((f : G → ℂ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) := by ext y; simp [Lc]
  rw [hcomp]
  have hf_cd : ContDiffOn ℝ ∞ ((f : G → ℂ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀).target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hle := Lc.norm_iteratedFDerivWithin_comp_left (hf_cd.contDiffWithinAt z.2)
    (isOpen_extChartAt_target x₀).uniqueDiffOn z.2 (by simp : (m : ℕ∞ω) ≤ ∞)
  have hbound := (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k (by simp) f
    (apply_nonneg _ _)).mp le_rfl m hm z hz
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hbound
  exact hle.trans (mul_le_mul hLc_norm hbound (norm_nonneg _) (norm_nonneg _))

private lemma sum_norm_mul_le_frobenius_norm_sym {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∑ α : Fin d, ∑ β : Fin d, ‖A α β‖ * ‖B β α‖ ≤ ‖A‖ * ‖B‖ := by
  let f1 : Fin d × Fin d → ℝ := fun p ↦ ‖A p.1 p.2‖
  let f2 : Fin d × Fin d → ℝ := fun p ↦ ‖B p.2 p.1‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) f1 f2
  have hf1 : ∑ p : Fin d × Fin d, f1 p ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  have hf2 : ∑ p : Fin d × Fin d, f2 p ^ 2 = ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hf1, hf2] at hcs
  have hsq : (∑ α : Fin d, ∑ β : Fin d, ‖A α β‖ * ‖B β α‖) ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    calc (∑ α : Fin d, ∑ β : Fin d, ‖A α β‖ * ‖B β α‖) ^ 2
        = (∑ p : Fin d × Fin d, f1 p * f2 p) ^ 2 := by rw [Fintype.sum_prod_type]
      _ ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := hcs
      _ = (‖A‖ * ‖B‖) ^ 2 := by rw [mul_pow]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg A) (norm_nonneg B))

private lemma sum_norm_le_dim_mul_frobenius_norm_sym {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ α : Fin d, ∑ β : Fin d, ‖A β α‖ ≤ (d : ℝ) * ‖A‖ := by
  have h := sum_norm_mul_le_frobenius_norm_sym (Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℂ))) A
  have h1 : ‖Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℂ))‖ = (d : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum]
    simp only [Matrix.of_apply, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← sq]
    exact Real.sqrt_sq (Nat.cast_nonneg d)
  simpa [h1] using h

variable [MeasurableSpace G] [BorelSpace G]

/-- Symmetry of the canonical pairing `vecSmoothToDistrib f φ = vecSmoothToDistrib φ f`. -/
theorem vecSmoothToDistrib_comm {n : ℕ} (f φ : SmoothVec E G n) :
    vecSmoothToDistrib f φ = vecSmoothToDistrib φ f := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  simp_rw [vecSmoothToDistrib_apply, mul_comm]

/-- Formal bilinear transpose relation on $C^\infty(G, \mathbb{C}^n) \times
C^\infty(G, \mathbb{C}^m)$: $\langle D f, \varphi \rangle = \langle f, D^t \varphi \rangle$
under `vecSmoothToDistrib`. -/
def IsFormalTranspose {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (Dt : SmoothVec E G m →L[ℂ] SmoothVec E G n) : Prop :=
  ∀ (f : SmoothVec E G n) (φ : SmoothVec E G m),
    vecSmoothToDistrib (D f) φ = vecSmoothToDistrib f (Dt φ)

theorem isFormalTranspose_def {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (Dt : SmoothVec E G m →L[ℂ] SmoothVec E G n) :
    IsFormalTranspose D Dt ↔
      ∀ (f : SmoothVec E G n) (φ : SmoothVec E G m),
        vecSmoothToDistrib (D f) φ = vecSmoothToDistrib f (Dt φ) := by
  exact Iff.rfl

/-- Uniqueness of the formal transpose when it exists. -/
theorem IsFormalTranspose.eq {n m : ℕ} {D : SmoothVec E G n →L[ℂ] SmoothVec E G m}
    {Dt₁ Dt₂ : SmoothVec E G m →L[ℂ] SmoothVec E G n}
    (h₁ : IsFormalTranspose D Dt₁) (h₂ : IsFormalTranspose D Dt₂) : Dt₁ = Dt₂ := by
  refine ContinuousLinearMap.ext fun φ ↦ vecSmoothToDistrib_injective ?_
  ext f
  rw [vecSmoothToDistrib_comm (Dt₁ φ) f, ← h₁ f φ, h₂ f φ, vecSmoothToDistrib_comm f (Dt₂ φ)]

/-- Existence of a continuous $\mathbb{C}$-linear formal transpose $D^t : C^\infty(G, \mathbb{C}^m)
\to C^\infty(G, \mathbb{C}^n)$. -/
def HasFormalTranspose {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) : Prop :=
  ∃ Dt : SmoothVec E G m →L[ℂ] SmoothVec E G n, IsFormalTranspose D Dt

theorem hasFormalTranspose_def {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) :
    HasFormalTranspose D ↔
      ∃ Dt : SmoothVec E G m →L[ℂ] SmoothVec E G n, IsFormalTranspose D Dt := by
  exact Iff.rfl

/-- Unique formal transpose $D^t : C^\infty(G, \mathbb{C}^m) \to C^\infty(G, \mathbb{C}^n)$ of an
operator `D` admitting a formal transpose. -/
noncomputable def formalTranspose {n m : ℕ} (D : SmoothVec E G n →L[ℂ] SmoothVec E G m)
    (hDt : HasFormalTranspose D) : SmoothVec E G m →L[ℂ] SmoothVec E G n :=
  Classical.choose hDt

theorem isFormalTranspose_formalTranspose {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hDt : HasFormalTranspose D) :
    IsFormalTranspose D (formalTranspose D hDt) := by
  exact Classical.choose_spec hDt

theorem formalTranspose_eq_of_isFormalTranspose {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hDt : HasFormalTranspose D)
    {Dt : SmoothVec E G m →L[ℂ] SmoothVec E G n} (h : IsFormalTranspose D Dt) :
    formalTranspose D hDt = Dt :=
  (isFormalTranspose_formalTranspose hDt).eq h

/-- Canonical distributional extension $D : \mathcal{D}'(G, \mathbb{C}^n) \to
\mathcal{D}'(G, \mathbb{C}^m)$ of a continuous linear operator admitting a formal transpose $D^t$,
defined by $\langle D u, \varphi \rangle = \langle u, D^t \varphi \rangle$ (`main.tex:452`). -/
noncomputable def distribExtension {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (hDt : HasFormalTranspose D)
    (u : StrongDual ℂ (SmoothVec E G n)) : StrongDual ℂ (SmoothVec E G m) :=
  u.comp (formalTranspose D hDt)

theorem distribExtension_def {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (hDt : HasFormalTranspose D)
    (u : StrongDual ℂ (SmoothVec E G n)) :
    distribExtension D hDt u = u.comp (formalTranspose D hDt) := by
  rfl

@[simp, grind =]
theorem distribExtension_apply {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (hDt : HasFormalTranspose D)
    (u : StrongDual ℂ (SmoothVec E G n)) (φ : SmoothVec E G m) :
    distribExtension D hDt u φ = u (formalTranspose D hDt φ) := by
  rfl

/-- On smooth functions $f \in C^\infty(G, \mathbb{C}^n)$, the distributional extension agrees
with $D$: `distribExtension D hDt (vecSmoothToDistrib f) = vecSmoothToDistrib (D f)`. -/
@[simp]
theorem distribExtension_vecSmoothToDistrib {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hDt : HasFormalTranspose D)
    (f : SmoothVec E G n) :
    distribExtension D hDt (vecSmoothToDistrib f) = vecSmoothToDistrib (D f) := by
  ext φ
  rw [distribExtension_apply, isFormalTranspose_formalTranspose hDt f φ]

theorem isFormalTranspose_zero (n m : ℕ) :
    IsFormalTranspose (0 : SmoothVec E G n →L[ℂ] SmoothVec E G m)
      (0 : SmoothVec E G m →L[ℂ] SmoothVec E G n) := fun f φ ↦ by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  simp [vecSmoothToDistrib_apply]

theorem hasFormalTranspose_zero (n m : ℕ) :
    HasFormalTranspose (0 : SmoothVec E G n →L[ℂ] SmoothVec E G m) :=
  ⟨0, isFormalTranspose_zero n m⟩

@[simp]
theorem distribExtension_zero_op {n m : ℕ}
    (h0 : HasFormalTranspose (0 : SmoothVec E G n →L[ℂ] SmoothVec E G m))
    (u : StrongDual ℂ (SmoothVec E G n)) :
    distribExtension (0 : SmoothVec E G n →L[ℂ] SmoothVec E G m) h0 u = 0 := by
  ext φ
  rw [distribExtension_apply,
    formalTranspose_eq_of_isFormalTranspose h0 (isFormalTranspose_zero n m),
    zero_apply, map_zero, zero_apply]

private noncomputable def transposeFourierWeight {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (φ : SmoothVec E G m) (i : Fin n)
    (ξ : TauCeti.IrrepClass ℂ G) : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ :=
  ∑ j : Fin m, (opMatrixSymbol D i j 1 ξ)ᴴ *
    smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ

private lemma transposeFourierWeight_add {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (φ₁ φ₂ : SmoothVec E G m) (i : Fin n)
    (ξ : TauCeti.IrrepClass ℂ G) :
    transposeFourierWeight D (φ₁ + φ₂) i ξ =
      transposeFourierWeight D φ₁ i ξ + transposeFourierWeight D φ₂ i ξ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  simp only [transposeFourierWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.mul_add]
  congr 1
  apply Matrix.ext; intro α β
  rw [Matrix.add_apply, smoothFourierMatrix_apply_eq, smoothFourierMatrix_apply_eq,
    smoothFourierMatrix_apply_eq, map_add, map_add, map_add]

private lemma transposeFourierWeight_smul {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (c : ℂ) (φ : SmoothVec E G m) (i : Fin n)
    (ξ : TauCeti.IrrepClass ℂ G) :
    transposeFourierWeight D (c • φ) i ξ =
      starRingEnd ℂ c • transposeFourierWeight D φ i ξ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  simp only [transposeFourierWeight, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.mul_smul]
  congr 1
  have hconj : conjSmooth (smoothCoordProj j (c • φ)) =
      starRingEnd ℂ c • conjSmooth (smoothCoordProj j φ) := by
    ext x; simp [conjSmooth_apply, complex_smul_apply]
  apply Matrix.ext; intro α β
  rw [Matrix.smul_apply, smul_eq_mul, smoothFourierMatrix_apply_eq, hconj, map_smul, smul_eq_mul,
    smoothFourierMatrix_apply_eq]

private lemma exists_transposeFourierWeight_seminorm_bound {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (i : Fin n) :
    ∃ (N : ℕ) (c : Fin N → G)
      (K : ∀ k, TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) (c k)).target)
      (C : ℝ) (τ : ℝ), 0 < C ∧ ∀ (r : ℕ) (φ : SmoothVec E G m) (ξ : TauCeti.IrrepClass ℂ G),
        ‖transposeFourierWeight D φ i ξ‖ ≤
          C * (∑ j : Fin m, ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp)
            (((onePlusLaplacian (E := E) (G := G))^[r])
              (conjSmooth (smoothCoordProj j φ)))) *
            japaneseBracket (E := E) ξ ^ (τ - 2 * (r : ℝ)) := by
  obtain ⟨N, c, K, hcK⟩ := exists_finiteAtlasSeminorm_zero_bound_sym (E := E) (G := G)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨N, c, K, 1, 0, zero_lt_one, fun r φ ξ ↦ ?_⟩
    simp [transposeFourierWeight]
  · have hsym := fun j : Fin m ↦ exists_opMatrixSymbol_poly_growth D i j
    choose Cs hCs_pos τs hCs using hsym
    let j₀ : Fin m := ⟨0, hm⟩
    let C : ℝ := ∑ j : Fin m, Cs j
    let τ : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ τs
    have hC_pos : 0 < C := Finset.sum_pos (fun j _ ↦ hCs_pos j) ⟨j₀, Finset.mem_univ j₀⟩
    refine ⟨N, c, K, C, τ, hC_pos, fun r φ ξ ↦ ?_⟩
    have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
    have hj1 : 1 ≤ japaneseBracket (E := E) ξ := one_le_japaneseBracket ξ
    let p₀ := ContMDiffMap.finiteAtlasSeminorm (E := E) (I := 𝓘(ℝ, E)) (M := G) (F := ℂ)
      (n := ∞) c K 0 (by simp)
    have hf_le : ∀ j : Fin m,
        ‖smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ‖ ≤
          p₀ (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ))) *
            japaneseBracket (E := E) ξ ^ (-(2 * (r : ℝ))) := fun j ↦ by
      have h1 := congrArg norm (smoothFourierMatrix_iterate_onePlusLaplacian r
        (conjSmooth (smoothCoordProj j φ)) ξ)
      rw [frobenius_norm_smul_real, abs_of_nonneg (pow_nonneg hj_pos.le _)] at h1
      have hsup : ‖(⟨((onePlusLaplacian (E := E) (G := G))^[r])
            (conjSmooth (smoothCoordProj j φ)),
          (((onePlusLaplacian (E := E) (G := G))^[r])
            (conjSmooth (smoothCoordProj j φ))).contMDiff.continuous⟩ : C(G, ℂ))‖ ≤
          p₀ (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ))) :=
        (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr fun y ↦ hcK _ y
      have hbd := h1.symm.trans_le ((frobenius_norm_smoothFourierMatrix_le_sup _ ξ).trans hsup)
      rw [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _),
        mul_comm, show (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact hbd
    have htri := norm_sum_le (Finset.univ : Finset (Fin m)) fun j ↦
      (opMatrixSymbol D i j 1 ξ)ᴴ * smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ
    calc ‖transposeFourierWeight D φ i ξ‖
        ≤ ∑ j : Fin m, ‖(opMatrixSymbol D i j 1 ξ)ᴴ *
              smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ‖ := htri
      _ ≤ ∑ j : Fin m,
            ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
              (opMatrixSymbol D i j 1 ξ)ᴴ‖ *
              ‖smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ‖ :=
          Finset.sum_le_sum fun j _ ↦ frobenius_norm_mul_le_l2OpNorm_mul_frobenius_norm _ _
      _ = ∑ j : Fin m,
            ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
              (opMatrixSymbol D i j 1 ξ)‖ *
              ‖smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [l2OpNorm_conjTranspose]
      _ ≤ ∑ j : Fin m, (Cs j * japaneseBracket (E := E) ξ ^ τs j) *
            (p₀ (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ))) *
              japaneseBracket (E := E) ξ ^ (-(2 * (r : ℝ)))) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (hCs j ξ) (hf_le j) (norm_nonneg _)
            (mul_nonneg (hCs_pos j).le (Real.rpow_nonneg hj_pos.le _))
      _ ≤ ∑ j : Fin m, (C * japaneseBracket (E := E) ξ ^ τ) *
            (p₀ (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ))) *
              japaneseBracket (E := E) ξ ^ (-(2 * (r : ℝ)))) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg hj_pos.le _))
          exact mul_le_mul (Finset.single_le_sum (f := Cs) (fun k _ ↦ (hCs_pos k).le)
              (Finset.mem_univ j))
            (Real.rpow_le_rpow_of_exponent_le hj1 (Finset.le_sup' τs (Finset.mem_univ j)))
            (Real.rpow_nonneg hj_pos.le _) hC_pos.le
      _ = C * (∑ j : Fin m, p₀ (((onePlusLaplacian (E := E) (G := G))^[r])
              (conjSmooth (smoothCoordProj j φ)))) *
            japaneseBracket (E := E) ξ ^ (τ - 2 * (r : ℝ)) := by
          have hpow : japaneseBracket (E := E) ξ ^ τ *
              japaneseBracket (E := E) ξ ^ (-(2 * (r : ℝ))) =
              japaneseBracket (E := E) ξ ^ (τ - 2 * (r : ℝ)) := by
            rw [← Real.rpow_add hj_pos, sub_eq_add_neg]
          rw [Finset.mul_sum]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hpow]; ring

private lemma transposeFourierWeight_rapid_decay {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (φ : SmoothVec E G m) (i : Fin n)
    (N₀ : ℝ) (_hN₀ : 0 < N₀) :
    ∃ C₀ > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      ‖transposeFourierWeight D φ i ξ‖ ≤ C₀ * japaneseBracket (E := E) ξ ^ (-N₀) := by
  obtain ⟨_, c, K, C, τ, hC_pos, hbd⟩ := exists_transposeFourierWeight_seminorm_bound D i
  let r : ℕ := Nat.ceil ((τ + N₀) / 2)
  have hr : τ - 2 * (r : ℝ) ≤ -N₀ := by
    have hc : (τ + N₀) / 2 ≤ (r : ℝ) := Nat.le_ceil _
    linarith
  let C₀ : ℝ := C * (∑ j : Fin m, ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp)
    (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ)))) + 1
  have hC₀_pos : 0 < C₀ := by
    have hnn : 0 ≤ ∑ j : Fin m, ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp)
        (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ))) :=
      Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    have hmul_nn : 0 ≤ C * ∑ j : Fin m, ContMDiffMap.finiteAtlasSeminorm c K 0 (by simp)
        (((onePlusLaplacian (E := E) (G := G))^[r]) (conjSmooth (smoothCoordProj j φ))) :=
      mul_nonneg hC_pos.le hnn
    dsimp [C₀]; linarith
  refine ⟨C₀, hC₀_pos, fun ξ ↦ (hbd r φ ξ).trans ?_⟩
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hj1 : 1 ≤ japaneseBracket (E := E) ξ := one_le_japaneseBracket ξ
  exact mul_le_mul (by dsimp [C₀]; linarith)
    (Real.rpow_le_rpow_of_exponent_le hj1 hr)
    (Real.rpow_nonneg hj_pos.le _) hC₀_pos.le

private noncomputable def synthTerm
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ)
    (ξ : TauCeti.IrrepClass ℂ G) : SmoothFun E G :=
  (ξ.model.dim : ℂ) • ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
    v ξ β α • repEntrySmooth (E := E) ξ.model α β

private noncomputable def synthSeries
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    SmoothFun E G :=
  ∑' ξ : TauCeti.IrrepClass ℂ G, synthTerm (E := E) v ξ

omit [MeasurableSpace G] [BorelSpace G] in
private lemma chartCkSeminorm_synthTerm_le (x₀ : G)
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) :
    ∃ Ck > 0, ∀ (v : ∀ ξ : TauCeti.IrrepClass ℂ G,
        Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) (ξ : TauCeti.IrrepClass ℂ G),
      ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k (by simp) (synthTerm (E := E) v ξ) ≤
        Ck * (ξ.model.dim : ℝ) ^ (2 * k + 2) * japaneseBracket (E := E) ξ ^ k *
          ‖v ξ‖ := by
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_chartCkSeminorm_repEntrySmooth_bound (E := E) x₀ K k
  refine ⟨Ck, hCk_pos, fun v ξ ↦ ?_⟩
  have hsum_le : ∑ α, ∑ β, ‖v ξ β α‖ ≤ (ξ.model.dim : ℝ) * ‖v ξ‖ :=
    sum_norm_le_dim_mul_frobenius_norm_sym (v ξ)
  calc ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k (by simp) (synthTerm (E := E) v ξ)
      ≤ ‖(ξ.model.dim : ℂ)‖ *
          ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
            x₀ K k (by simp) (∑ α, ∑ β, v ξ β α • repEntrySmooth ξ.model α β) :=
        norm_chartCkSeminorm_smul_complex x₀ K k _ _
    _ ≤ (ξ.model.dim : ℝ) * ∑ α,
          ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
            x₀ K k (by simp) (∑ β, v ξ β α • repEntrySmooth ξ.model α β) := by
        rw [Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _)
          (Nat.cast_nonneg _)
    _ ≤ (ξ.model.dim : ℝ) * ∑ α, ∑ β,
          ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
            x₀ K k (by simp) (v ξ β α • repEntrySmooth ξ.model α β) := by
        gcongr with α
        exact Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _
    _ ≤ (ξ.model.dim : ℝ) * ∑ α, ∑ β, ‖v ξ β α‖ * (Ck * ((ξ.model.dim : ℝ) ^ 2 *
          (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k) := by
        gcongr with α β
        exact (norm_chartCkSeminorm_smul_complex x₀ K k _ _).trans
          (mul_le_mul_of_nonneg_left (hCk ξ.model α β) (norm_nonneg _))
    _ = Ck * (ξ.model.dim : ℝ) ^ (2 * k + 1) * japaneseBracket (E := E) ξ ^ k *
          ∑ α, ∑ β, ‖v ξ β α‖ := by
        have hfact :
            ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, ‖v ξ β α‖ *
              (Ck * ((ξ.model.dim : ℝ) ^ 2 *
                (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k) =
            (Ck * ((ξ.model.dim : ℝ) ^ 2 *
              (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k) *
              ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, ‖v ξ β α‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
        rw [hfact, japaneseBracket_def, Real.sqrt_eq_rpow, mul_pow, ← pow_mul,
          ← Real.rpow_natCast ((1 + _) ^ _),
          ← Real.rpow_mul (by linarith [laplaceEigenvalue_nonneg (E := E) ξ.model]),
          pow_add, pow_one]
        ring
    _ ≤ Ck * (ξ.model.dim : ℝ) ^ (2 * k + 1) * japaneseBracket (E := E) ξ ^ k *
          ((ξ.model.dim : ℝ) * ‖v ξ‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by have := japaneseBracket_pos (E := E) ξ; positivity)
    _ = Ck * (ξ.model.dim : ℝ) ^ (2 * k + 2) * japaneseBracket (E := E) ξ ^ k *
          ‖v ξ‖ := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; ring

private lemma hasSum_and_smoothFourierMatrix_synthSeries
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ)
    (hv : ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      ‖v ξ‖ ≤ C * japaneseBracket (E := E) ξ ^ (-N)) :
    HasSum (synthTerm (E := E) v) (synthSeries (E := E) v) ∧
      ∀ ξ : TauCeti.IrrepClass ℂ G, smoothFourierMatrix (synthSeries (E := E) v) ξ = v ξ := by
  obtain ⟨f, hf_sum, hf_four⟩ := exists_hasSum_smoothFourierSynthesis_of_rapid_decay v hv
  have hsumm : Summable (synthTerm (E := E) v) := hf_sum.summable
  let evalx (x : G) : SmoothFun E G →+ ℂ :=
    { toFun := fun g ↦ g x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hf_eq : f = synthSeries (E := E) v := ContMDiffMap.ext fun x ↦
    (hf_sum.map (evalx x) (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x)).unique
      (hsumm.hasSum.map (evalx x) (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x))
  exact ⟨hf_eq ▸ hf_sum, fun ξ ↦ hf_eq ▸ hf_four ξ⟩

private noncomputable def iterOnePlusLaplacianCLM : ℕ → (SmoothFun E G →L[ℂ] SmoothFun E G)
  | 0 => ContinuousLinearMap.id ℂ (SmoothFun E G)
  | r + 1 => (onePlusLaplacian (E := E) (G := G)).comp (iterOnePlusLaplacianCLM r)

omit [MeasurableSpace G] [BorelSpace G] in
private lemma iterOnePlusLaplacianCLM_apply (r : ℕ) (f : SmoothFun E G) :
    iterOnePlusLaplacianCLM (E := E) (G := G) r f =
      ((onePlusLaplacian (E := E) (G := G))^[r]) f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change onePlusLaplacian (iterOnePlusLaplacianCLM r f) = _
    rw [ih, Function.iterate_succ_apply']

private lemma continuous_synthSeries_transposeFourierWeight {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (i : Fin n) :
    Continuous
      (fun φ : SmoothVec E G m ↦ synthSeries (E := E) (transposeFourierWeight D φ i)) := by
  let T_real : SmoothVec E G m →ₗ[ℝ] SmoothFun E G :=
    { toFun := fun φ ↦ synthSeries (E := E) (transposeFourierWeight D φ i)
      map_add' := fun φ₁ φ₂ ↦ by
        apply smoothFourierMatrix_injective
        funext ξ
        have h1 := (hasSum_and_smoothFourierMatrix_synthSeries
          (transposeFourierWeight D (φ₁ + φ₂) i)
          (transposeFourierWeight_rapid_decay D (φ₁ + φ₂) i)).2 ξ
        have h2 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ₁ i)
          (transposeFourierWeight_rapid_decay D φ₁ i)).2 ξ
        have h3 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ₂ i)
          (transposeFourierWeight_rapid_decay D φ₂ i)).2 ξ
        apply Matrix.ext; intro α β
        rw [h1, transposeFourierWeight_add, Matrix.add_apply, ← h2, ← h3]
        let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
        rw [smoothFourierMatrix_apply_eq, smoothFourierMatrix_apply_eq,
          smoothFourierMatrix_apply_eq, map_add]
      map_smul' := fun r φ ↦ by
        apply smoothFourierMatrix_injective
        funext ξ
        have h1 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D (r • φ) i)
          (transposeFourierWeight_rapid_decay D (r • φ) i)).2 ξ
        have h2 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ i)
          (transposeFourierWeight_rapid_decay D φ i)).2 ξ
        have hsm : ((r : ℝ) • φ) = ((r : ℂ) • φ) := by ext x j; simp
        have hsm2 : ((r : ℝ) • synthSeries (E := E) (transposeFourierWeight D φ i)) =
            ((r : ℂ) • synthSeries (E := E) (transposeFourierWeight D φ i)) := by
          ext x; simp
        rw [hsm] at h1
        rw [RingHom.id_apply, hsm, hsm2, h1, transposeFourierWeight_smul, Complex.conj_ofReal]
        apply Matrix.ext; intro α β
        rw [Matrix.smul_apply, smul_eq_mul, ← h2]
        let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
        rw [smoothFourierMatrix_apply_eq, smoothFourierMatrix_apply_eq, map_smul, smul_eq_mul] }
  change Continuous T_real
  refine WithSeminorms.continuous_of_continuous_comp
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞))
    T_real ?_
  rintro ⟨x₀, ⟨k, hk⟩, K⟩
  obtain ⟨_, c, K₀, C, τ, hC_pos, hbd⟩ := exists_transposeFourierWeight_seminorm_bound D i
  obtain ⟨Ck, hCk_pos, hCk⟩ := chartCkSeminorm_synthTerm_le (E := E) (G := G) x₀ K k
  obtain ⟨CG, hCG_pos, hCG⟩ := exists_dim_le_japaneseBracket_rpow (E := E) (G := G)
  let d : ℕ := Module.finrank ℝ E
  let r : ℕ := Nat.ceil ((τ + ((2 * k + 2 : ℕ) : ℝ) * ((d : ℝ) / 2) + (k : ℝ) + (d : ℝ) + 1) / 2)
  have hr_le : τ - 2 * (r : ℝ) + ((2 * k + 2 : ℕ) : ℝ) * ((d : ℝ) / 2) + (k : ℝ) ≤
      -((d : ℝ) + 1) := by
    have hceil := Nat.le_ceil
      ((τ + ((2 * k + 2 : ℕ) : ℝ) * ((d : ℝ) / 2) + (k : ℝ) + (d : ℝ) + 1) / 2)
    change (τ + ((2 * k + 2 : ℕ) : ℝ) * ((d : ℝ) / 2) + (k : ℝ) + (d : ℝ) + 1) / 2 ≤ (r : ℝ)
      at hceil
    linarith
  let p₀ := ContMDiffMap.finiteAtlasSeminorm (E := E) (I := 𝓘(ℝ, E)) (M := G) (F := ℂ)
    (n := ∞) c K₀ 0 (by simp)
  have hsumm_w := summable_dim_sq_japaneseBracket_rpow (E := E) (G := G) (s := (d : ℝ) + 1)
    (by linarith)
  let B_const : ℝ := Ck * CG ^ (2 * k + 2) * C
  have hB_pos : 0 < B_const := by positivity
  let M_tsum : ℝ := B_const * ∑' ξ : TauCeti.IrrepClass ℂ G,
    (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))
  have hM_nn : 0 ≤ M_tsum := mul_nonneg hB_pos.le
    (tsum_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
  let cM : ℝ≥0 := ⟨M_tsum, hM_nn⟩
  let q_each : Fin m → Seminorm ℝ (SmoothVec E G m) := fun j ↦
    p₀.comp (((iterOnePlusLaplacianCLM (E := E) (G := G) r).toLinearMap.restrictScalars ℝ).comp
      (conjSmooth.toLinearMap.comp ((smoothCoordProj j).toLinearMap.restrictScalars ℝ)))
  let q_sum : Seminorm ℝ (SmoothVec E G m) := ∑ j : Fin m, q_each j
  have hq_sum_apply : ∀ (s : Finset (Fin m)) (φ : SmoothVec E G m),
      (∑ j ∈ s, q_each j) φ = ∑ j ∈ s, q_each j φ := fun s φ ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  let q_bound : Seminorm ℝ (SmoothVec E G m) := cM • q_sum
  have hq_fn : ∀ φ : SmoothVec E G m, q_bound φ = M_tsum * ∑ j : Fin m, q_each j φ := fun φ ↦ by
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    exact congrArg (M_tsum * ·) (hq_sum_apply Finset.univ φ)
  have hq_cont : Continuous q_bound := by
    have hfun : (⇑q_bound) = fun φ : SmoothVec E G m ↦ M_tsum * ∑ j : Fin m, q_each j φ :=
      funext hq_fn
    rw [hfun]
    refine continuous_const.mul ?_
    have hsum_cont : ∀ s : Finset (Fin m),
        Continuous fun φ : SmoothVec E G m ↦ ∑ j ∈ s, q_each j φ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        refine Continuous.add ?_ ih
        exact (ContMDiffMap.continuous_finiteAtlasSeminorm c K₀ 0 (by simp)).comp
          ((iterOnePlusLaplacianCLM (E := E) (G := G) r).continuous.comp
            (conjSmooth.continuous.comp (smoothCoordProj j).continuous))
    exact hsum_cont Finset.univ
  refine Seminorm.continuous_of_le hq_cont fun φ ↦ ?_
  rw [Seminorm.comp_apply, ContMDiffMap.chartSeminormFamily_apply]
  have hderiv_le : ContMDiffMap.chartDerivativeSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
      x₀ K k hk (T_real φ) ≤
      ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k (by simp) (T_real φ) :=
    (ContMDiffMap.chartDerivativeSeminorm_le_iff x₀ K k hk (T_real φ)
      (apply_nonneg _ _)).mpr fun z hz ↦
      (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k (by simp) (T_real φ)
        (apply_nonneg _ _)).mp le_rfl k le_rfl z hz
  let S_φ : ℝ := ∑ j : Fin m, p₀ (((onePlusLaplacian (E := E) (G := G))^[r])
    (conjSmooth (smoothCoordProj j φ)))
  have hS_nn : 0 ≤ S_φ := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hterm_ck : ∀ ξ : TauCeti.IrrepClass ℂ G,
      ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k (by simp) (synthTerm (transposeFourierWeight D φ i) ξ) ≤
        B_const * S_φ *
          ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))) := fun ξ ↦ by
    have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
    have hj1 : 1 ≤ japaneseBracket (E := E) ξ := one_le_japaneseBracket ξ
    have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
      nlinarith
    have hd_pow : (ξ.model.dim : ℝ) ^ (2 * k + 2) ≤
        (CG * japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hCG ξ) _
    have hpow_le : (japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2) *
        japaneseBracket (E := E) ξ ^ k * japaneseBracket (E := E) ξ ^ (τ - 2 * (r : ℝ)) ≤
        japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ _), ← Real.rpow_mul hj_pos.le,
        ← Real.rpow_natCast (japaneseBracket (E := E) ξ) k, ← Real.rpow_add hj_pos,
        ← Real.rpow_add hj_pos]
      refine Real.rpow_le_rpow_of_exponent_le hj1 ?_
      push_cast; push_cast at hr_le; linarith
    calc ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
          x₀ K k (by simp) (synthTerm (transposeFourierWeight D φ i) ξ)
        ≤ Ck * (ξ.model.dim : ℝ) ^ (2 * k + 2) * japaneseBracket (E := E) ξ ^ k *
            ‖transposeFourierWeight D φ i ξ‖ := hCk _ ξ
      _ ≤ Ck * (CG * japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2) *
            japaneseBracket (E := E) ξ ^ k *
            (C * S_φ * japaneseBracket (E := E) ξ ^ (τ - 2 * (r : ℝ))) := by
          gcongr
          exact hbd r φ ξ
      _ = B_const * S_φ *
            ((japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2) *
              japaneseBracket (E := E) ξ ^ k * japaneseBracket (E := E) ξ ^ (τ - 2 * (r : ℝ))) := by
          rw [mul_pow]; dsimp [B_const]; ring
      _ ≤ B_const * S_φ * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hB_pos.le hS_nn)
      _ ≤ B_const * S_φ *
            ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Real.rpow_nonneg hj_pos.le _) hd1)
            (mul_nonneg hB_pos.le hS_nn)
  have hhas := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ i)
    (transposeFourierWeight_rapid_decay D φ i)).1
  have hsumm_ck : Summable fun ξ : TauCeti.IrrepClass ℂ G ↦
      ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k (by simp) (synthTerm (transposeFourierWeight D φ i) ξ) :=
    Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hterm_ck
      (hsumm_w.mul_left (B_const * S_φ))
  have hck_tsum : ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
      x₀ K k (by simp) (T_real φ) ≤ M_tsum * S_φ := by
    let q := ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
      x₀ K k (by simp)
    have hq_cont : Continuous q :=
      ContMDiffMap.continuous_chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k (by simp)
    have h_le_tsum : q (T_real φ) ≤
        ∑' ξ : TauCeti.IrrepClass ℂ G, q (synthTerm (transposeFourierWeight D φ i) ξ) :=
      le_of_tendsto_of_tendsto
        ((hq_cont.continuousAt (x := T_real φ)).tendsto.comp hhas)
        hsumm_ck.hasSum
        (Eventually.of_forall fun s ↦
          Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) s _)
    calc q (T_real φ)
        ≤ ∑' ξ : TauCeti.IrrepClass ℂ G, q (synthTerm (transposeFourierWeight D φ i) ξ) :=
          h_le_tsum
      _ ≤ ∑' ξ : TauCeti.IrrepClass ℂ G,
            B_const * S_φ *
              ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))) :=
          Summable.tsum_le_tsum hterm_ck hsumm_ck (hsumm_w.mul_left (B_const * S_φ))
      _ = M_tsum * S_φ := by rw [tsum_mul_left]; dsimp [M_tsum]; ring
  refine (hderiv_le.trans hck_tsum).trans_eq ?_
  rw [hq_fn]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [q_each, Seminorm.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    ContinuousLinearMap.coe_coe, iterOnePlusLaplacianCLM_apply]

/-- Explicit continuous $\mathbb{C}$-linear Fourier-multiplier transpose $D^t :
C^\infty(G, \mathbb{C}^m) \to C^\infty(G, \mathbb{C}^n)$ of any continuous linear operator `D`,
coinciding with the formal transpose when `D` is left-invariant. -/
noncomputable def leftInvariantTranspose {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) :
    SmoothVec E G m →L[ℂ] SmoothVec E G n :=
  ∑ i : Fin n, (smoothCoordIncl i).comp
    { toFun := fun φ ↦ conjSmooth (synthSeries (E := E) (transposeFourierWeight D φ i))
      map_add' := fun φ₁ φ₂ ↦ by
        have hinj : Function.Injective (conjSmooth (E := E) (G := G)) := fun a b h ↦ by
          have := congrArg (conjSmooth (E := E) (G := G)) h
          simpa [conjSmooth_conjSmooth] using this
        apply hinj
        rw [map_add, conjSmooth_conjSmooth, conjSmooth_conjSmooth, conjSmooth_conjSmooth]
        apply smoothFourierMatrix_injective; funext ξ
        let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
        have h1 := (hasSum_and_smoothFourierMatrix_synthSeries
          (transposeFourierWeight D (φ₁ + φ₂) i)
          (transposeFourierWeight_rapid_decay D (φ₁ + φ₂) i)).2 ξ
        have h2 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ₁ i)
          (transposeFourierWeight_rapid_decay D φ₁ i)).2 ξ
        have h3 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ₂ i)
          (transposeFourierWeight_rapid_decay D φ₂ i)).2 ξ
        rw [h1, transposeFourierWeight_add]
        apply Matrix.ext; intro α β
        rw [Matrix.add_apply, ← h2, ← h3, smoothFourierMatrix_apply_eq,
          smoothFourierMatrix_apply_eq, smoothFourierMatrix_apply_eq, map_add]
      map_smul' := fun c φ ↦ by
        have hinj : Function.Injective (conjSmooth (E := E) (G := G)) := fun a b h ↦ by
          have := congrArg (conjSmooth (E := E) (G := G)) h
          simpa [conjSmooth_conjSmooth] using this
        have hconj_c : ∀ ψ : SmoothFun E G,
            conjSmooth (c • ψ) = starRingEnd ℂ c • conjSmooth ψ := fun ψ ↦ by
          ext x; simp [conjSmooth_apply, complex_smul_apply]
        apply hinj
        rw [RingHom.id_apply, hconj_c, conjSmooth_conjSmooth, conjSmooth_conjSmooth]
        apply smoothFourierMatrix_injective; funext ξ
        let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
        have h1 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D (c • φ) i)
          (transposeFourierWeight_rapid_decay D (c • φ) i)).2 ξ
        have h2 := (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ i)
          (transposeFourierWeight_rapid_decay D φ i)).2 ξ
        rw [h1, transposeFourierWeight_smul]
        apply Matrix.ext; intro α β
        rw [Matrix.smul_apply, smul_eq_mul, ← h2, smoothFourierMatrix_apply_eq,
          smoothFourierMatrix_apply_eq, map_smul, smul_eq_mul]
      cont := conjSmooth.continuous.comp (continuous_synthSeries_transposeFourierWeight D i) }

private lemma smoothCoordProj_leftInvariantTranspose {n m : ℕ}
    (D : SmoothVec E G n →L[ℂ] SmoothVec E G m) (φ : SmoothVec E G m) (i : Fin n) :
    smoothCoordProj i (leftInvariantTranspose D φ) =
      conjSmooth (synthSeries (E := E) (transposeFourierWeight D φ i)) := by
  dsimp [leftInvariantTranspose]
  rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
  simp_rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, smoothCoordProj_smoothCoordIncl]
  rw [Finset.sum_eq_single i (fun r _ hri ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hri))
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte]

/-- For every left-invariant operator `D`, `leftInvariantTranspose D` is its formal transpose. -/
theorem isFormalTranspose_leftInvariantTranspose {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D) :
    IsFormalTranspose D (leftInvariantTranspose D) := by
  intro f φ
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hLHS : HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
      ∑ j : Fin m, ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
          (∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) β α)
      (vecSmoothToDistrib (D f) φ) := by
    have hcoord : ∀ j : Fin m,
        HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
          ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
            starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
              (∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) β α)
          (smoothToDistrib (smoothCoordProj j (D f)) (smoothCoordProj j φ)) := fun j ↦ by
      have hp := hasSum_distrib_pairing (smoothToDistrib (smoothCoordProj j (D f)))
        (smoothCoordProj j φ)
      refine hp.congr_fun fun ξ ↦ ?_
      rw [distribFourierMatrix_smoothToDistrib, ← vecSmoothFourierMatrix_def,
        vecSmoothFourierMatrix_of_isLeftInvariant hD f ξ j]
    have hsum := hasSum_sum (s := Finset.univ) fun j _ ↦ hcoord j
    rw [← ofDistribCoords_apply (fun j ↦ smoothToDistrib (smoothCoordProj j (D f))) φ,
      ← vecSmoothToDistrib_def (D f)] at hsum
    refine hsum.congr_fun fun ξ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have hRHS : HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
      ∑ i : Fin n, ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        starRingEnd ℂ (transposeFourierWeight D φ i ξ β α) *
          vecSmoothFourierMatrix f ξ i β α)
      (vecSmoothToDistrib f (leftInvariantTranspose D φ)) := by
    have hcoord : ∀ i : Fin n,
        HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
          ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
            starRingEnd ℂ (transposeFourierWeight D φ i ξ β α) *
              vecSmoothFourierMatrix f ξ i β α)
          (smoothToDistrib (smoothCoordProj i f)
            (smoothCoordProj i (leftInvariantTranspose D φ))) :=
      fun i ↦ by
        have hp := hasSum_distrib_pairing (smoothToDistrib (smoothCoordProj i f))
          (smoothCoordProj i (leftInvariantTranspose D φ))
        refine hp.congr_fun fun ξ ↦ ?_
        rw [distribFourierMatrix_smoothToDistrib, ← vecSmoothFourierMatrix_def,
          smoothCoordProj_leftInvariantTranspose, conjSmooth_conjSmooth,
          (hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ i)
            (transposeFourierWeight_rapid_decay D φ i)).2 ξ]
    have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hcoord i
    rw [← ofDistribCoords_apply (fun i ↦ smoothToDistrib (smoothCoordProj i f))
        (leftInvariantTranspose D φ), ← vecSmoothToDistrib_def f] at hsum
    refine hsum.congr_fun fun ξ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have heq : (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
      ∑ j : Fin m, ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
          (∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecSmoothFourierMatrix f ξ i) β α) =
      fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
        ∑ i : Fin n, ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
          starRingEnd ℂ (transposeFourierWeight D φ i ξ β α) *
            vecSmoothFourierMatrix f ξ i β α := funext fun ξ ↦ by
    congr 1
    simp only [Matrix.sum_apply, Matrix.mul_apply, transposeFourierWeight,
      Matrix.conjTranspose_apply, RCLike.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum, Finset.sum_mul]
    calc ∑ j : Fin m, ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
          ∑ i : Fin n, ∑ γ : Fin ξ.model.dim,
            starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
              (opMatrixSymbol D i j 1 ξ β γ * vecSmoothFourierMatrix f ξ i γ α)
        = ∑ j : Fin m, ∑ i : Fin n, ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
            ∑ γ : Fin ξ.model.dim,
              starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                (opMatrixSymbol D i j 1 ξ β γ * vecSmoothFourierMatrix f ξ i γ α) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : ∀ α : Fin ξ.model.dim,
              (∑ β : Fin ξ.model.dim, ∑ i : Fin n, ∑ γ : Fin ξ.model.dim,
                starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                  (opMatrixSymbol D i j 1 ξ β γ * vecSmoothFourierMatrix f ξ i γ α)) =
              ∑ i : Fin n, ∑ β : Fin ξ.model.dim, ∑ γ : Fin ξ.model.dim,
                starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                  (opMatrixSymbol D i j 1 ξ β γ * vecSmoothFourierMatrix f ξ i γ α) :=
            fun α ↦ Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin m, ∑ α : Fin ξ.model.dim, ∑ γ : Fin ξ.model.dim,
            ∑ β : Fin ξ.model.dim,
              opMatrixSymbol D i j 1 ξ β γ *
                starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                vecSmoothFourierMatrix f ξ i γ α := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      _ = ∑ i : Fin n, ∑ α : Fin ξ.model.dim, ∑ γ : Fin ξ.model.dim,
            ∑ j : Fin m, ∑ β : Fin ξ.model.dim,
              opMatrixSymbol D i j 1 ξ β γ *
                starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                vecSmoothFourierMatrix f ξ i γ α := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : ∀ α : Fin ξ.model.dim,
              (∑ j : Fin m, ∑ γ : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
                opMatrixSymbol D i j 1 ξ β γ *
                  starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                  vecSmoothFourierMatrix f ξ i γ α) =
              ∑ γ : Fin ξ.model.dim, ∑ j : Fin m, ∑ β : Fin ξ.model.dim,
                opMatrixSymbol D i j 1 ξ β γ *
                  starRingEnd ℂ (smoothFourierMatrix (conjSmooth (smoothCoordProj j φ)) ξ β α) *
                  vecSmoothFourierMatrix f ξ i γ α := fun α ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ h1 α
  exact hLHS.unique (heq ▸ hRHS)

/-- Every left-invariant continuous linear operator admits a formal transpose. -/
theorem hasFormalTranspose_of_isLeftInvariant {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D) :
    HasFormalTranspose D :=
  ⟨leftInvariantTranspose D, isFormalTranspose_leftInvariantTranspose hD⟩

/-- Fourier-multiplier identity for the distributional extension of a left-invariant operator
(`main.tex:420, 452`):
$\widehat{(Du)_j}(\xi) = \sum_{i=1}^n \sigma_D(i, j, 1, \xi) \widehat{u_i}(\xi)$. -/
theorem vecDistribFourierMatrix_distribExtension_of_isLeftInvariant {n m : ℕ}
    {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D)
    (hDt : HasFormalTranspose D) (u : StrongDual ℂ (SmoothVec E G n))
    (ξ : TauCeti.IrrepClass ℂ G) (j : Fin m) :
    vecDistribFourierMatrix (distribExtension D hDt u) ξ j =
      ∑ i : Fin n, opMatrixSymbol D i j 1 ξ * vecDistribFourierMatrix u ξ i := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  apply Matrix.ext; intro γ δ
  rw [vecDistribFourierMatrix_apply, distribExtension_apply,
    formalTranspose_eq_of_isFormalTranspose hDt (isFormalTranspose_leftInvariantTranspose hD),
    Matrix.sum_apply]
  let φ₀ : SmoothVec E G m := smoothCoordIncl j (conjRepEntrySmooth ξ.model δ γ)
  have hcomp : ∀ i : Fin n,
      smoothCoordProj i (leftInvariantTranspose D φ₀) =
        ∑ σ : Fin ξ.model.dim,
          opMatrixSymbol D i j 1 ξ γ σ • conjRepEntrySmooth (E := E) ξ.model δ σ := fun i ↦ by
    rw [smoothCoordProj_leftInvariantTranspose]
    let gᵢ : SmoothFun E G := ∑ σ : Fin ξ.model.dim,
      starRingEnd ℂ (opMatrixSymbol D i j 1 ξ γ σ) • repEntrySmooth (E := E) ξ.model δ σ
    have hsynth : synthSeries (E := E) (transposeFourierWeight D φ₀ i) = gᵢ := by
      apply smoothFourierMatrix_injective
      funext η
      rw [(hasSum_and_smoothFourierMatrix_synthSeries (transposeFourierWeight D φ₀ i)
        (transposeFourierWeight_rapid_decay D φ₀ i)).2 η]
      apply Matrix.ext; intro α β
      classical
      have hLHS_η : transposeFourierWeight D φ₀ i η α β =
          if h : ξ = η then
            if β = h ▸ δ then
              starRingEnd ℂ (opMatrixSymbol D i j 1 ξ γ (h ▸ α)) * (ξ.model.dim : ℂ)⁻¹
            else 0
          else 0 := by
        dsimp [transposeFourierWeight]
        rw [Finset.sum_eq_single j]
        · have hconj_j : conjSmooth (smoothCoordProj j φ₀) =
              repEntrySmooth (E := E) ξ.model δ γ := by
            ext x; simp [φ₀, smoothCoordProj_smoothCoordIncl, conjSmooth_apply]
          rw [hconj_j, Matrix.mul_apply]
          simp_rw [Matrix.conjTranspose_apply, RCLike.star_def, smoothFourierMatrix_repEntrySmooth]
          by_cases h : ξ = η
          · subst h
            simp only [↓reduceDIte, mul_ite, mul_zero]
            rw [Finset.sum_eq_single γ]
            · by_cases hβ : δ = β
              · simp only [hβ.symm, ↓reduceIte, and_self]; rfl
              · simp only [hβ, Ne.symm hβ, and_false, ↓reduceIte]
            · intro μ _ hμ; simp only [hμ.symm, false_and, ↓reduceIte]
            · intro hmem; exact absurd (Finset.mem_univ γ) hmem
          · simp only [h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
        · intro r _ hrj
          have hconj_r : conjSmooth (smoothCoordProj r φ₀) = 0 := by
            ext x
            simp [φ₀, smoothCoordProj_smoothCoordIncl, ite_eq_right_iff.mpr (fun h ↦ absurd h hrj)]
          rw [hconj_r, smoothFourierMatrix_zero, Matrix.mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have hRHS_η : smoothFourierMatrix gᵢ η α β =
          if h : ξ = η then
            if β = h ▸ δ then
              starRingEnd ℂ (opMatrixSymbol D i j 1 ξ γ (h ▸ α)) * (ξ.model.dim : ℂ)⁻¹
            else 0
          else 0 := by
        dsimp [gᵢ]
        rw [smoothFourierMatrix_apply_eq, map_sum]
        simp_rw [map_smul, smul_eq_mul, ← smoothFourierMatrix_apply_eq,
          smoothFourierMatrix_repEntrySmooth]
        by_cases h : ξ = η
        · subst h
          simp only [↓reduceDIte]
          rw [Finset.sum_eq_single α]
          · by_cases hβ : δ = β
            · simp only [hβ.symm, ↓reduceIte, and_self]
            · simp only [hβ, Ne.symm hβ, and_false, ↓reduceIte, mul_zero]
          · intro σ _ hσα
            simp only [hσα, false_and, ↓reduceIte, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ α) hmem
        · simp only [h, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [hLHS_η, hRHS_η]
    rw [hsynth]
    ext x
    simp only [conjSmooth_apply, gᵢ, coe_finset_sum_smooth, complex_smul_apply, smul_eq_mul,
      map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, repEntrySmooth_apply,
      conjRepEntrySmooth_apply]
  calc u (leftInvariantTranspose D φ₀)
      = u (∑ i : Fin n, smoothCoordIncl i (smoothCoordProj i (leftInvariantTranspose D φ₀))) := by
        rw [sum_smoothCoordIncl_smoothCoordProj]
    _ = ∑ i : Fin n, u (smoothCoordIncl i (∑ σ : Fin ξ.model.dim,
          opMatrixSymbol D i j 1 ξ γ σ • conjRepEntrySmooth (E := E) ξ.model δ σ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcomp i]
    _ = ∑ i : Fin n, ∑ σ : Fin ξ.model.dim,
          opMatrixSymbol D i j 1 ξ γ σ * vecDistribFourierMatrix u ξ i σ δ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [map_sum, map_smul, smul_eq_mul, vecDistribFourierMatrix_apply]
    _ = ∑ i : Fin n, (opMatrixSymbol D i j 1 ξ * vecDistribFourierMatrix u ξ i) γ δ := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_apply]

theorem blockColMatrix_vecDistribFourierMatrix_distribExtension_of_isLeftInvariant
    {n m : ℕ} {D : SmoothVec E G n →L[ℂ] SmoothVec E G m} (hD : IsLeftInvariant D)
    (hDt : HasFormalTranspose D) (u : StrongDual ℂ (SmoothVec E G n))
    (ξ : TauCeti.IrrepClass ℂ G) :
    blockColMatrix (vecDistribFourierMatrix (distribExtension D hDt u) ξ) =
      opBlockSymbol D 1 ξ * blockColMatrix (vecDistribFourierMatrix u ξ) := by
  ext ⟨j, α⟩ ⟨k, β⟩
  fin_cases k
  simp only [blockColMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, opBlockSymbol_apply,
    vecDistribFourierMatrix_distribExtension_of_isLeftInvariant hD hDt, Matrix.sum_apply]

end FormalTransposeAndExtension

end Papers.arxiv_2505_16958
