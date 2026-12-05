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

public import Papers.arxiv_2505_16958.FourierDistributions

import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Fourier Decay Characterizations of Smooth Functions and Distributions (Propositions 2.1 & 2.2)

This module proves the Fourier-decay characterizations of scalar and vector-valued smooth functions
$C^\infty(G, \mathbb{C}^n)$ (Proposition 2.1, `\label{prop_fourier_smooth}`) and distributions
$\mathcal{D}'(G, \mathbb{C}^n)$ (Proposition 2.2, `\label{prop_fourier_distrib}`), together with
$C^\infty$ and pointwise Fourier inversion, distributional Fourier pairing, and distributional
Fourier uniqueness.

## Main declarations

* `Papers.«arxiv-2505.16958».smoothFourierMatrix_rapid_decay`,
  `Papers.«arxiv-2505.16958».exists_hasSum_smoothFourierSynthesis_of_rapid_decay`,
  `Papers.«arxiv-2505.16958».scalar_fourier_smooth_iff`,
  `Papers.«arxiv-2505.16958».prop_fourier_smooth`: Proposition 2.1 (`\label{prop_fourier_smooth}`).
* `Papers.«arxiv-2505.16958».hasSum_smoothFourierSynthesis_self`,
  `Papers.«arxiv-2505.16958».hasSum_pointwise_smoothFourier`: $C^\infty$ and pointwise Fourier
  inversion.
* `Papers.«arxiv-2505.16958».distribFourierMatrix_poly_growth`,
  `Papers.«arxiv-2505.16958».hasSum_distrib_pairing`,
  `Papers.«arxiv-2505.16958».distribFourierMatrix_injective`,
  `Papers.«arxiv-2505.16958».vecDistribFourierMatrix_injective`,
  `Papers.«arxiv-2505.16958».scalar_fourier_distrib_iff`,
  `Papers.«arxiv-2505.16958».prop_fourier_distrib`: Proposition 2.2 (`\label{prop_fourier_distrib}`)
  and distributional Fourier uniqueness.

## Source correspondence

* `main.tex`, Section 2.1 (lines 268 and 341–374): pointwise Fourier
  inversion, Proposition 2.1 (`\label{prop_fourier_smooth}`), and Proposition 2.2
  (`\label{prop_fourier_distrib}`).
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

/-! ### 1. Rapid Decay, `C^∞` Fourier Inversion, and Proposition 2.1 -/

section SmoothCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

private noncomputable def onePlusLaplacian : SmoothFun E G →L[ℂ] SmoothFun E G :=
  ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami

private lemma exists_finiteAtlasSeminorm_zero_bound_char :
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
private lemma continuous_linear_of_bound_char {g : SmoothFun E G → ℝ} (hg_cont : Continuous g)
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
private lemma integrable_mul_smooth_char [MeasurableSpace G] [BorelSpace G]
    (f φ : SmoothFun E G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    Integrable (fun x ↦ f x * φ x) (TauCeti.haarProb G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  exact TauCeti.integrable_continuousMap G ⟨_, f.contMDiff.continuous.mul φ.contMDiff.continuous⟩

private lemma sum_norm_mul_le_frobenius_norm_char {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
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

private lemma sum_norm_le_dim_mul_frobenius_norm_char {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ α : Fin d, ∑ β : Fin d, ‖A β α‖ ≤ (d : ℝ) * ‖A‖ := by
  have h := sum_norm_mul_le_frobenius_norm_char (Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℂ))) A
  have h1 : ‖Matrix.of (fun (_ _ : Fin d) ↦ (1 : ℂ))‖ = (d : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_eq_sum]
    simp only [Matrix.of_apply, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← sq]
    exact Real.sqrt_sq (Nat.cast_nonneg d)
  simpa [h1] using h

private lemma frobenius_norm_le_dim_mul_of_entry_char {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ α β : Fin d, ‖A α β‖ ≤ B) :
    ‖A‖ ≤ (d : ℝ) * B := by
  have hsq : ‖A‖ ^ 2 ≤ ((d : ℝ) * B) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    calc ∑ α : Fin d, ∑ β : Fin d, ‖A α β‖ ^ 2
        ≤ ∑ _α : Fin d, ∑ _β : Fin d, B ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hA α β) 2
      _ = ((d : ℝ) * B) ^ 2 := by simp [sq]; ring
  rw [← Real.sqrt_sq (norm_nonneg A)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hB))

private lemma sqrt_sum_frobenius_norm_sq_le_char {n d : ℕ}
    (w : Fin n → Matrix (Fin d) (Fin d) ℂ) (C : Fin n → ℝ) (hC : ∀ i, 0 ≤ C i)
    {R : ℝ} (hR : 0 ≤ R) (hw : ∀ i, ‖w i‖ ≤ C i * R) :
    Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2) ≤ (∑ i : Fin n, C i) * R := by
  have h1 : ∑ i : Fin n, ‖w i‖ ^ 2 ≤ ∑ i : Fin n, (C i * R) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
  have h2 : ∑ i : Fin n, (C i * R) ^ 2 ≤ ((∑ i : Fin n, C i) * R) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ mul_nonneg (hC i) hR).trans_eq
      (by rw [Finset.sum_mul])
  exact (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq
    (Real.sqrt_sq (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC i) hR))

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

variable [MeasurableSpace G] [BorelSpace G]

private lemma integral_onePlusLaplacian_mul [IsTopologicalGroup G] (f ψ : SmoothFun E G) :
    ∫ x, onePlusLaplacian f x * ψ x ∂TauCeti.haarProb G =
      ∫ x, f x * onePlusLaplacian ψ x ∂TauCeti.haarProb G := by
  change ∫ x, (f x + posLaplaceBeltrami f x) * ψ x ∂TauCeti.haarProb G =
    ∫ x, f x * (ψ x + posLaplaceBeltrami ψ x) ∂TauCeti.haarProb G
  simp_rw [add_mul, mul_add]
  rw [integral_add (integrable_mul_smooth_char f ψ)
      (integrable_mul_smooth_char (posLaplaceBeltrami f) ψ),
    integral_add (integrable_mul_smooth_char f ψ)
      (integrable_mul_smooth_char f (posLaplaceBeltrami ψ)),
    integral_posLaplaceBeltrami_mul f ψ]

private lemma smoothFourierMatrix_iterate_onePlusLaplacian (k : ℕ) (f : SmoothFun E G)
    (ξ : TauCeti.IrrepClass ℂ G) :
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

private lemma frobenius_norm_smul_real (r : ℝ) {R S : Type*} [Fintype R] [Fintype S]
    (A : Matrix R S ℂ) :
    ‖(r : ℂ) • A‖ = |r| * ‖A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg ((r : ℂ) • A)), ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r)]
  congr 1; simp only [frobenius_norm_sq_eq_sum, Matrix.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

omit [FiniteDimensional ℝ E] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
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

/-- Rapid decay of smooth scalar Fourier coefficients:
for every $N > 0$, there is $C > 0$ with
$\|\widehat{f}(\xi)\|_{\mathrm{HS}} \le C \langle\xi\rangle^{-N}$. -/
theorem smoothFourierMatrix_rapid_decay (f : SmoothFun E G) (N : ℝ) :
    ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      ‖smoothFourierMatrix f ξ‖ ≤ C * japaneseBracket (E := E) ξ ^ (-N) := by
  let k : ℕ := Nat.ceil (N / 2)
  let g : SmoothFun E G := ((onePlusLaplacian (E := E) (G := G))^[k]) f
  let gC : C(G, ℂ) := ⟨g, g.contMDiff.continuous⟩
  refine ⟨‖gC‖ + 1, by positivity, fun ξ ↦ ?_⟩
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hbound : japaneseBracket (E := E) ξ ^ (2 * k) * ‖smoothFourierMatrix f ξ‖ ≤
      ‖gC‖ := by
    have h1 := congrArg norm (smoothFourierMatrix_iterate_onePlusLaplacian k f ξ)
    rw [frobenius_norm_smul_real, abs_of_nonneg (pow_nonneg hj_pos.le _)] at h1
    exact h1.symm.trans_le (frobenius_norm_smoothFourierMatrix_le_sup g ξ)
  have hk_ge : N ≤ (2 * k : ℕ) := by
    have hceil : N / 2 ≤ (k : ℝ) := Nat.le_ceil _; push_cast; linarith
  have hpow_ge : japaneseBracket (E := E) ξ ^ N ≤ japaneseBracket (E := E) ξ ^ (2 * k) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) hk_ge
  have hmul : japaneseBracket (E := E) ξ ^ N * ‖smoothFourierMatrix f ξ‖ ≤ ‖gC‖ + 1 :=
    (mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)).trans (hbound.trans (by linarith))
  rw [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hj_pos N)]
  linarith

/-- If `v` has rapid Fourier decay, the Fourier series of `v` converges in `SmoothFun E G`
(weak Whitney topology) to a smooth function `f` satisfying `smoothFourierMatrix f = v`. -/
theorem exists_hasSum_smoothFourierSynthesis_of_rapid_decay
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ)
    (hv : ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      ‖v ξ‖ ≤ C * japaneseBracket (E := E) ξ ^ (-N)) :
    ∃ f : SmoothFun E G,
      HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) •
        ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
          v ξ β α • repEntrySmooth (E := E) ξ.model α β) f ∧
        ∀ ξ : TauCeti.IrrepClass ℂ G, smoothFourierMatrix f ξ = v ξ := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  have : IsTopologicalAddGroup (SmoothFun E G) :=
    ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
  let _ : UniformSpace (SmoothFun E G) :=
    IsTopologicalAddGroup.rightUniformSpace (SmoothFun E G)
  have : IsUniformAddGroup (SmoothFun E G) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (SmoothFun E G) := ContMDiffMap.completeSpace_manifoldWeakWhitney
  let term : TauCeti.IrrepClass ℂ G → SmoothFun E G := fun ξ ↦
    (ξ.model.dim : ℂ) • ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
      v ξ β α • repEntrySmooth (E := E) ξ.model α β
  have hsumm_term : Summable term := by
    refine WithSeminorms.summable_of_summable_seminorm
      (ContMDiffMap.withSeminorms_manifoldWeakWhitney
        (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)) ?_
    rintro ⟨x₀, ⟨k, hk⟩, K⟩
    obtain ⟨Ck, hCk_pos, hCk⟩ := exists_chartCkSeminorm_repEntrySmooth_bound (E := E) x₀ K k
    obtain ⟨CG, hCG_pos, hCG⟩ := exists_dim_le_japaneseBracket_rpow (E := E) (G := G)
    let d := Module.finrank ℝ E
    let M : ℝ := (2 * k + 2 : ℕ) * ((d : ℝ) / 2) + (k : ℝ) + (d : ℝ) + 1
    obtain ⟨CN, hCN_pos, hCN⟩ := hv M (by positivity)
    let B : ℝ := Ck * CG ^ (2 * k + 2) * CN
    refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun ξ ↦ ?_)
      ((summable_dim_sq_japaneseBracket_rpow (E := E) (G := G)
        (s := (d : ℝ) + 1) (by linarith)).mul_left B)
    set q := ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
      x₀ K k hk
    have hderiv_le : ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞)
        ⟨x₀, ⟨k, hk⟩, K⟩ (term ξ) ≤ q (term ξ) := by
      dsimp only [q]
      rw [ContMDiffMap.chartSeminormFamily_apply]
      exact (ContMDiffMap.chartDerivativeSeminorm_le_iff x₀ K k hk (term ξ) (apply_nonneg _ _)).mpr
        fun z hz ↦ (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k hk (term ξ)
          (apply_nonneg _ _)).mp le_rfl k le_rfl z hz
    have hck_term : ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
        x₀ K k hk (term ξ) ≤ Ck * (ξ.model.dim : ℝ) ^ (2 * k + 2) *
        japaneseBracket (E := E) ξ ^ k * ‖v ξ‖ := by
      have hsum_le : ∑ α, ∑ β, ‖v ξ β α‖ ≤ (ξ.model.dim : ℝ) * ‖v ξ‖ :=
        sum_norm_le_dim_mul_frobenius_norm_char (v ξ)
      calc ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
            x₀ K k hk (term ξ)
          ≤ ‖(ξ.model.dim : ℂ)‖ *
              ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
                x₀ K k hk (∑ α, ∑ β, v ξ β α • repEntrySmooth ξ.model α β) :=
            norm_chartCkSeminorm_smul_complex x₀ K k _ _
        _ ≤ (ξ.model.dim : ℝ) * ∑ α,
              ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
                x₀ K k hk (∑ β, v ξ β α • repEntrySmooth ξ.model α β) := by
            rw [Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _)
              (Nat.cast_nonneg _)
        _ ≤ (ξ.model.dim : ℝ) * ∑ α, ∑ β,
              ContMDiffMap.chartCkSeminorm (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞)
                x₀ K k hk (v ξ β α • repEntrySmooth ξ.model α β) := by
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
            mul_le_mul_of_nonneg_left hsum_le
              (by have := japaneseBracket_pos (E := E) ξ; positivity)
        _ = Ck * (ξ.model.dim : ℝ) ^ (2 * k + 2) * japaneseBracket (E := E) ξ ^ k *
              ‖v ξ‖ := by
            rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; ring
    have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
    have hd_pow : (ξ.model.dim : ℝ) ^ (2 * k + 2) ≤
        (CG * japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hCG ξ) _
    have hpow_comb : (japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2) *
        japaneseBracket (E := E) ξ ^ k * japaneseBracket (E := E) ξ ^ (-M) =
        japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ _), ← Real.rpow_mul hj_pos.le,
        ← Real.rpow_natCast (japaneseBracket (E := E) ξ) k, ← Real.rpow_add hj_pos,
        ← Real.rpow_add hj_pos]
      congr 1; dsimp [M]; ring
    have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
      nlinarith
    calc ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞)
          ⟨x₀, ⟨k, hk⟩, K⟩ (term ξ)
        ≤ Ck * (ξ.model.dim : ℝ) ^ (2 * k + 2) * japaneseBracket (E := E) ξ ^ k *
            ‖v ξ‖ := hderiv_le.trans hck_term
      _ ≤ Ck * ((CG * japaneseBracket (E := E) ξ ^ ((d : ℝ) / 2)) ^ (2 * k + 2)) *
            japaneseBracket (E := E) ξ ^ k * (CN * japaneseBracket (E := E) ξ ^ (-M)) := by
          gcongr
          · exact hCN ξ
      _ = B * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := by
          rw [mul_pow, ← hpow_comb]; dsimp [B]; ring
      _ ≤ B * ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1))) := by
          have : 0 ≤ B := by positivity
          have : 0 ≤ japaneseBracket (E := E) ξ ^ (-((d : ℝ) + 1)) := Real.rpow_nonneg hj_pos.le _
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left this hd1) (by positivity)
  refine ⟨∑' ξ, term ξ, hsumm_term.hasSum, fun ξ₀ ↦ ?_⟩
  apply Matrix.ext; intro γ δ
  let L : StrongDual ℂ (SmoothFun E G) := smoothToDistrib (conjRepEntrySmooth ξ₀.model δ γ)
  have hmap : HasSum (fun ξ ↦ L (term ξ)) (L (∑' ξ, term ξ)) :=
    hsumm_term.hasSum.map L L.continuous
  have hsingle : ∀ ξ : TauCeti.IrrepClass ℂ G,
      L (term ξ) = if ξ = ξ₀ then v ξ₀ γ δ else 0 := fun ξ ↦ by
    have h1 := congrArg (fun M : Matrix _ _ ℂ ↦ M γ δ)
      (smoothFourierMatrix_smoothFourierSynthesis (E := E)
        ({ξ} : Finset (TauCeti.IrrepClass ℂ G)) v ξ₀)
    rw [smoothFourierSynthesis_def, Finset.sum_singleton, smoothFourierMatrix_apply_eq] at h1
    simp only [Finset.mem_singleton, eq_comm (a := ξ₀)] at h1
    dsimp only [L, term]
    by_cases hξ : ξ = ξ₀
    · simp only [hξ, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [hξ, ↓reduceIte, Matrix.zero_apply] at h1 ⊢; exact h1
  rw [smoothFourierMatrix_apply_eq, ← hmap.tsum_eq]
  simp_rw [hsingle]
  exact tsum_ite_eq ξ₀ (fun _ ↦ v ξ₀ γ δ)

/-- Scalar smooth Fourier characterization (Fact (2) of Proposition 2.1, `main.tex:352–356`). -/
theorem scalar_fourier_smooth_iff
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    (∃ f : SmoothFun E G, ∀ ξ, smoothFourierMatrix f ξ = v ξ) ↔
      ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
        ‖v ξ‖ ≤ C * japaneseBracket (E := E) ξ ^ (-N) := by
  refine ⟨fun ⟨f, hf⟩ N _hN ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨C, hC, hbd⟩ := smoothFourierMatrix_rapid_decay f N
    exact ⟨C, hC, fun ξ ↦ hf ξ ▸ hbd ξ⟩
  · obtain ⟨f, _, hf⟩ := exists_hasSum_smoothFourierSynthesis_of_rapid_decay v hv
    exact ⟨f, hf⟩

/-- **$C^\infty$ Fourier inversion** in `SmoothFun E G`. -/
theorem hasSum_smoothFourierSynthesis_self (f : SmoothFun E G) :
    HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) •
      ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        smoothFourierMatrix f ξ β α • repEntrySmooth (E := E) ξ.model α β) f := by
  obtain ⟨g, hg_sum, hg_four⟩ := exists_hasSum_smoothFourierSynthesis_of_rapid_decay
    (smoothFourierMatrix f) fun N _ ↦ smoothFourierMatrix_rapid_decay f N
  rw [smoothFourierMatrix_injective (funext hg_four)] at hg_sum
  exact hg_sum

/-- **Pointwise Fourier inversion** (`main.tex:268`) on $C^\infty(G, \mathbb{C})$:
$f(x) = \sum_{[\xi] \in \widehat{G}} d_\xi \mathrm{Tr}(\xi(x) \widehat{f}(\xi))$. -/
theorem hasSum_pointwise_smoothFourier (f : SmoothFun E G) (x : G) :
    HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦
      (ξ.model.dim : ℂ) *
        (Matrix.of (fun α β ↦ repMatrix ξ.model x α β) * smoothFourierMatrix f ξ).trace) (f x) := by
  let evalx : SmoothFun E G →+ ℂ :=
    { toFun := fun φ ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have h := (hasSum_smoothFourierSynthesis_self f).map evalx
    (ContMDiffMap.continuous_eval_const_manifoldWeakWhitney x)
  refine h.congr_fun fun ξ ↦ ?_
  change _ = ((ξ.model.dim : ℂ) • ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
      smoothFourierMatrix f ξ β α • repEntrySmooth (E := E) ξ.model α β) x
  rw [complex_smul_apply, smul_eq_mul, coe_finset_sum_smooth]
  simp only [coe_finset_sum_smooth, complex_smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, repMatrix_apply, repEntrySmooth_apply]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ mul_comm _ _

omit [MeasurableSpace G] [BorelSpace G] in
/-- Equivalence between rapid decay of the block column matrix and componentwise rapid decay
(Fact (3) of Proposition 2.1, `main.tex:357`). -/
theorem smooth_rapid_decay_blockCol_iff_components {n : ℕ}
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Fin n → Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    (∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
        Real.sqrt (∑ i : Fin n, ‖v ξ i‖ ^ 2) ≤ C * japaneseBracket (E := E) ξ ^ (-N)) ↔
      (∀ (i : Fin n) (N : ℝ), 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
        ‖v ξ i‖ ≤ C * japaneseBracket (E := E) ξ ^ (-N)) := by
  refine ⟨fun h i N hN ↦ ?_, fun h N hN ↦ ?_⟩
  · obtain ⟨C, hC, hbd⟩ := h N hN
    refine ⟨C, hC, fun ξ ↦ ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg (v ξ i))]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖v ξ j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans (hbd ξ)
  · choose C hC_pos hC using fun i ↦ h i N hN
    have hsum_nn : 0 ≤ ∑ i : Fin n, C i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    refine ⟨1 + ∑ i : Fin n, C i, by linarith, fun ξ ↦ ?_⟩
    have hj_nn : 0 ≤ japaneseBracket (E := E) ξ ^ (-N) :=
      Real.rpow_nonneg (japaneseBracket_pos ξ).le _
    exact (sqrt_sum_frobenius_norm_sq_le_char (v ξ) C (fun i ↦ (hC_pos i).le) hj_nn
      fun i ↦ hC i ξ).trans (mul_le_mul_of_nonneg_right (by linarith) hj_nn)

/-- **Proposition 2.1** (`prop_fourier_smooth`, `main.tex:341–359`). -/
theorem prop_fourier_smooth {n : ℕ}
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Fin n → Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    (∃ f : SmoothVec E G n, ∀ ξ i, vecSmoothFourierMatrix f ξ i = v ξ i) ↔
      ∀ N : ℝ, 0 < N → ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
        Real.sqrt (∑ i : Fin n, ‖v ξ i‖ ^ 2) ≤
          C * japaneseBracket (E := E) ξ ^ (-N) := by
  rw [smooth_rapid_decay_blockCol_iff_components]
  refine ⟨fun ⟨f, hf⟩ i N hN ↦ ?_, fun hv ↦ ?_⟩
  · exact ((scalar_fourier_smooth_iff (fun ξ ↦ v ξ i)).mp
      ⟨smoothCoordProj i f, fun ξ ↦ by rw [← vecSmoothFourierMatrix_def]; exact hf ξ i⟩) N hN
  · choose fi hfi using fun i ↦ (scalar_fourier_smooth_iff (fun ξ ↦ v ξ i)).mpr (hv i)
    refine ⟨∑ i : Fin n, smoothCoordIncl i (fi i), fun ξ i ↦ ?_⟩
    have hproj : smoothCoordProj i (∑ j : Fin n, smoothCoordIncl j (fi j)) = fi i := by
      rw [map_sum]; simp_rw [smoothCoordProj_smoothCoordIncl]
      rw [Finset.sum_eq_single i
        (fun j _ hji ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji))
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [↓reduceIte]
    rw [vecSmoothFourierMatrix_def, hproj, hfi i ξ]

end SmoothCharacterization

/-! ### 2. Distribution Characterization, Uniqueness, and Proposition 2.2 -/

section DistribCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

/-- Polynomial growth of distributional Fourier coefficients (`main.tex:372`). -/
theorem distribFourierMatrix_poly_growth [MeasurableSpace G] [BorelSpace G]
    (u : StrongDual ℂ (SmoothFun E G)) :
    ∃ C > (0 : ℝ), ∃ N > (0 : ℝ), ∀ ξ : TauCeti.IrrepClass ℂ G,
      ‖distribFourierMatrix u ξ‖ ≤ C * japaneseBracket (E := E) ξ ^ N := by
  obtain ⟨s, C₀, _, hbound⟩ := Seminorm.bound_of_continuous
    (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := 𝓘(ℝ, E)) (M := G) (F := ℂ) (n := ∞))
    ((normSeminorm ℝ ℂ).comp (u.toLinearMap.restrictScalars ℝ)) (continuous_norm.comp u.continuous)
  let k : ℕ := s.sup fun j ↦ j.2.1.1
  have hterm : ∀ j ∈ s, ∃ Cj > 0, ∀ (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim),
      ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞) j
        (conjRepEntrySmooth ξ.model β α) ≤
        Cj * ((ξ.model.dim : ℝ) ^ 2 *
          (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k := fun j hj ↦ by
    obtain ⟨Cj, hCj_pos, hCj⟩ :=
      exists_chartCkSeminorm_conjRepEntrySmooth_bound (E := E) j.1 j.2.2 k
    refine ⟨Cj, hCj_pos, fun ξ α β ↦ ?_⟩
    rw [ContMDiffMap.chartSeminormFamily_apply]
    have hjk : j.2.1.1 ≤ k := Finset.le_sup (f := fun j ↦ j.2.1.1) hj
    have hder : ContMDiffMap.chartDerivativeSeminorm j.1 j.2.2 j.2.1.1 j.2.1.2
        (conjRepEntrySmooth (E := E) ξ.model β α) ≤
        ContMDiffMap.chartCkSeminorm j.1 j.2.2 k (by simp)
          (conjRepEntrySmooth (E := E) ξ.model β α) :=
      (ContMDiffMap.chartDerivativeSeminorm_le_iff _ _ _ _ _ (apply_nonneg _ _)).mpr fun z hz ↦
        (ContMDiffMap.chartCkSeminorm_le_iff _ _ _ _ _ (apply_nonneg _ _)).mp
          le_rfl j.2.1.1 hjk z hz
    exact hder.trans (hCj ξ.model β α)
  choose! Cs hCs_pos hCs using hterm
  let C_sum : ℝ := 1 + ∑ j ∈ s, Cs j
  have hC_sum_pos : 0 < C_sum := by
    have : 0 ≤ ∑ j ∈ s, Cs j := Finset.sum_nonneg fun j hj ↦ (hCs_pos j hj).le
    linarith
  obtain ⟨CG, hCG_pos, hCG⟩ := exists_dim_le_japaneseBracket_rpow (E := E) (G := G)
  let N : ℝ := ((2 * k + 1 : ℕ) : ℝ) * ((Module.finrank ℝ E : ℝ) / 2) + (k : ℝ) + 1
  let C : ℝ := ((C₀ : ℝ) + 1) * C_sum * CG ^ (2 * k + 1)
  refine ⟨C, by positivity, N, by positivity, fun ξ ↦ ?_⟩
  have hsup_le : ∀ α β : Fin ξ.model.dim,
      (s.sup (ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞)))
        (conjRepEntrySmooth ξ.model β α) ≤
        C_sum * (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k := fun α β ↦ by
    have hnn : 0 ≤ C_sum * (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k :=
      by have := japaneseBracket_pos (E := E) ξ; positivity
    refine Seminorm.finset_sup_apply_le hnn fun j hj ↦ (hCs j hj ξ α β).trans ?_
    have hpow_eq : ((ξ.model.dim : ℝ) ^ 2 *
        (1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) ^ k =
        (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k := by
      rw [japaneseBracket_def, Real.sqrt_eq_rpow, mul_pow, ← pow_mul,
        ← Real.rpow_natCast ((1 + laplaceEigenvalue (E := E) ξ.model) ^ ((1 : ℝ) / 2)) k]
    rw [hpow_eq]
    have hcs_le : Cs j ≤ C_sum := by
      have h1 := Finset.single_le_sum (f := Cs) (fun r hr ↦ (hCs_pos r hr).le) hj
      change Cs j ≤ 1 + ∑ x ∈ s, Cs x
      linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hcs_le
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) (2 * k))
        (pow_nonneg (japaneseBracket_pos ξ).le k))
  have hentry : ∀ α β : Fin ξ.model.dim, ‖distribFourierMatrix u ξ α β‖ ≤
      ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) * japaneseBracket (E := E) ξ ^ k :=
    fun α β ↦ by
      rw [distribFourierMatrix_apply]
      have hq := hbound (conjRepEntrySmooth ξ.model β α)
      have h0 : 0 ≤ (s.sup (ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ) (n := ∞)))
          (conjRepEntrySmooth ξ.model β α) := apply_nonneg _ _
      calc ‖u (conjRepEntrySmooth ξ.model β α)‖
          ≤ ((C₀ : ℝ) + 1) * (s.sup (ContMDiffMap.chartSeminormFamily (I := 𝓘(ℝ, E)) (F := ℂ)
              (n := ∞))) (conjRepEntrySmooth ξ.model β α) :=
            hq.trans (mul_le_mul_of_nonneg_right
              (by exact_mod_cast le_add_of_nonneg_right zero_le_one) h0)
        _ ≤ ((C₀ : ℝ) + 1) * (C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
              japaneseBracket (E := E) ξ ^ k) :=
            mul_le_mul_of_nonneg_left (hsup_le α β) (by positivity)
        _ = ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
              japaneseBracket (E := E) ξ ^ k := by ring
  have hhs_nn : 0 ≤ ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k) *
      japaneseBracket (E := E) ξ ^ k := by
    have := japaneseBracket_pos (E := E) ξ; positivity
  have hhs := frobenius_norm_le_dim_mul_of_entry_char hhs_nn hentry
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hd_pow : (ξ.model.dim : ℝ) ^ (2 * k + 1) ≤
      (CG * japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hCG ξ) _
  have hpow_le : (japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) *
      japaneseBracket (E := E) ξ ^ k ≤ japaneseBracket (E := E) ξ ^ N := by
    rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ _), ← Real.rpow_mul hj_pos.le,
      ← Real.rpow_natCast (japaneseBracket (E := E) ξ) k, ← Real.rpow_add hj_pos]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (by dsimp [N]; linarith)
  calc ‖distribFourierMatrix u ξ‖
      ≤ ((C₀ : ℝ) + 1) * C_sum * (ξ.model.dim : ℝ) ^ (2 * k + 1) *
          japaneseBracket (E := E) ξ ^ k := hhs.trans_eq (by rw [pow_succ]; ring)
    _ ≤ ((C₀ : ℝ) + 1) * C_sum *
          (CG * japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) *
          japaneseBracket (E := E) ξ ^ k := by gcongr
    _ = C * ((japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ (2 * k + 1) *
          japaneseBracket (E := E) ξ ^ k) := by rw [mul_pow]; dsimp [C]; ring
    _ ≤ C * japaneseBracket (E := E) ξ ^ N := mul_le_mul_of_nonneg_left hpow_le (by positivity)

section PairingAndUniqueness

variable [MeasurableSpace G] [BorelSpace G]

omit [FiniteDimensional ℝ E] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma conjSmooth_complex_smul (c : ℂ) (f : SmoothFun E G) :
    conjSmooth (c • f) = starRingEnd ℂ c • conjSmooth f := by
  ext x; simp [conjSmooth_apply, complex_smul_apply]

/-- **Distributional Fourier inversion pairing**: every $u \in \mathcal{D}'(G)$ is recovered on
test functions $\varphi \in C^\infty(G)$ via its Fourier matrices. -/
theorem hasSum_distrib_pairing (u : StrongDual ℂ (SmoothFun E G)) (φ : SmoothFun E G) :
    HasSum (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
      ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        starRingEnd ℂ (smoothFourierMatrix (conjSmooth φ) ξ β α) *
          distribFourierMatrix u ξ β α) (u φ) := by
  have h1 :=
    (hasSum_smoothFourierSynthesis_self (conjSmooth φ)).map conjSmooth conjSmooth.continuous
  have h2 := h1.map u u.continuous
  rw [conjSmooth_conjSmooth] at h2
  refine h2.congr_fun fun ξ ↦ ?_
  have hinner : conjSmooth ((ξ.model.dim : ℂ) • ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        smoothFourierMatrix (conjSmooth φ) ξ β α • repEntrySmooth (E := E) ξ.model α β) =
      (ξ.model.dim : ℂ) • ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
        starRingEnd ℂ (smoothFourierMatrix (conjSmooth φ) ξ β α) •
          conjRepEntrySmooth (E := E) ξ.model α β := by
    rw [conjSmooth_complex_smul, Complex.conj_natCast, map_sum]
    congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [conjSmooth_complex_smul, conjRepEntrySmooth_def]
  simp only [Function.comp_apply]
  rw [hinner, map_smul, smul_eq_mul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, smul_eq_mul, distribFourierMatrix_apply]

/-- Distributional scalar Fourier uniqueness. -/
theorem distribFourierMatrix_injective :
    Function.Injective (distribFourierMatrix (E := E) (G := G)) := by
  intro u v huv
  ext φ
  have h1 := hasSum_distrib_pairing u φ
  have h2 := hasSum_distrib_pairing v φ
  have hcongr : (fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
        ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
          starRingEnd ℂ (smoothFourierMatrix (conjSmooth φ) ξ β α) *
            distribFourierMatrix u ξ β α) =
      fun ξ : TauCeti.IrrepClass ℂ G ↦ (ξ.model.dim : ℂ) *
        ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
          starRingEnd ℂ (smoothFourierMatrix (conjSmooth φ) ξ β α) *
            distribFourierMatrix v ξ β α :=
    funext fun ξ ↦ by simp_rw [congrFun huv ξ]
  exact h1.unique (hcongr ▸ h2)

@[simp]
theorem distribFourierMatrix_eq_zero_iff {u : StrongDual ℂ (SmoothFun E G)} :
    (∀ ξ, distribFourierMatrix u ξ = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ distribFourierMatrix_injective (funext fun ξ ↦ ?_), fun h ξ ↦ ?_⟩
  · apply Matrix.ext; intro α β
    rw [distribFourierMatrix_apply, distribFourierMatrix_apply, zero_apply]
    have hent := congrArg (fun M : Matrix _ _ ℂ ↦ M α β) (h ξ)
    rwa [distribFourierMatrix_apply, Matrix.zero_apply] at hent
  · apply Matrix.ext; intro α β; simp [h]

/-- Distributional vector Fourier uniqueness. -/
theorem vecDistribFourierMatrix_injective {n : ℕ} :
    Function.Injective (vecDistribFourierMatrix (E := E) (G := G) (n := n)) := by
  intro u v huv
  have hcoord : ∀ i : Fin n, distribCoord i u = distribCoord i v := fun i ↦
    distribFourierMatrix_injective (funext fun ξ ↦ by
      rw [← vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord,
        ← vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord]
      exact congrFun (congrFun huv ξ) i)
  rw [← ofDistribCoords_distribCoord u, ← ofDistribCoords_distribCoord v]
  congr 1; exact funext hcoord

@[simp]
theorem vecDistribFourierMatrix_eq_zero_iff {n : ℕ} {u : StrongDual ℂ (SmoothVec E G n)} :
    (∀ ξ i, vecDistribFourierMatrix u ξ i = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ vecDistribFourierMatrix_injective (funext fun ξ ↦ funext fun i ↦ ?_),
    fun h ξ i ↦ ?_⟩
  · apply Matrix.ext; intro α β
    rw [vecDistribFourierMatrix_apply, vecDistribFourierMatrix_apply, zero_apply]
    have hent := congrArg (fun M : Matrix _ _ ℂ ↦ M α β) (h ξ i)
    rwa [vecDistribFourierMatrix_apply, Matrix.zero_apply] at hent
  · apply Matrix.ext; intro α β; simp [h]

/-- Scalar distribution Fourier characterization (`main.tex:372`). -/
theorem scalar_fourier_distrib_iff
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    (∃ u : StrongDual ℂ (SmoothFun E G), ∀ ξ, distribFourierMatrix u ξ = v ξ) ↔
      ∃ C > (0 : ℝ), ∃ N > (0 : ℝ), ∀ ξ : TauCeti.IrrepClass ℂ G,
        ‖v ξ‖ ≤ C * japaneseBracket (E := E) ξ ^ N := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨C, hC_pos, N, hN_pos, hv⟩ ↦ ?_⟩
  · obtain ⟨C, hC, M, hM, hbd⟩ := distribFourierMatrix_poly_growth u
    exact ⟨C, hC, M, hM, fun ξ ↦ hu ξ ▸ hbd ξ⟩
  · let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    obtain ⟨_, c, K, hcK⟩ := exists_finiteAtlasSeminorm_zero_bound_char (E := E) (G := G)
    let k : ℕ := Nat.ceil ((N + (Module.finrank ℝ E : ℝ) + 1) / 2)
    let s : ℝ := (2 * k : ℝ) - N
    have hs_gt : (Module.finrank ℝ E : ℝ) < s := by
      have hk : (N + (Module.finrank ℝ E : ℝ) + 1) / 2 ≤ (k : ℝ) := Nat.le_ceil _
      dsimp [s]; linarith
    have hsumm_w := summable_dim_sq_japaneseBracket_rpow (E := E) (G := G) hs_gt
    let P := onePlusLaplacian (E := E) (G := G)
    let p₀ := ContMDiffMap.finiteAtlasSeminorm (E := E) (I := 𝓘(ℝ, E)) (M := G) (F := ℂ)
      (n := ∞) c K 0 (by simp)
    let coeff : SmoothFun E G → ∀ ξ : TauCeti.IrrepClass ℂ G, Fin ξ.model.dim →
        Fin ξ.model.dim → ℂ := fun φ ξ α β ↦
      ∫ x, φ x * repEntrySmooth (E := E) ξ.model α β x ∂TauCeti.haarProb G
    have hcoeff_eq : ∀ (φ : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G) (α β : Fin ξ.model.dim),
        coeff φ ξ α β = starRingEnd ℂ (smoothFourierMatrix (conjSmooth φ) ξ β α) := fun φ ξ α β ↦ by
      dsimp [coeff]
      rw [smoothFourierMatrix_apply, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [conjSmooth_apply, repEntrySmooth_apply]
    have hcoeff_bd : ∀ (φ : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G),
        japaneseBracket (E := E) ξ ^ (2 * k) *
          ‖smoothFourierMatrix (conjSmooth φ) ξ‖ ≤ p₀ ((P^[k]) (conjSmooth φ)) :=
      fun φ ξ ↦ by
        have h1 := congrArg norm
          (smoothFourierMatrix_iterate_onePlusLaplacian k (conjSmooth φ) ξ)
        rw [frobenius_norm_smul_real, abs_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)] at h1
        have hsup : ‖(⟨(P^[k]) (conjSmooth φ),
            ((P^[k]) (conjSmooth φ)).contMDiff.continuous⟩ : C(G, ℂ))‖ ≤
            p₀ ((P^[k]) (conjSmooth φ)) :=
          (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr fun x ↦ hcK _ x
        exact h1.symm.trans_le ((frobenius_norm_smoothFourierMatrix_le_sup _ ξ).trans hsup)
    let term : SmoothFun E G → TauCeti.IrrepClass ℂ G → ℂ := fun φ ξ ↦
      (ξ.model.dim : ℂ) * ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, coeff φ ξ α β * v ξ β α
    have hterm_le : ∀ (φ : SmoothFun E G) (ξ : TauCeti.IrrepClass ℂ G),
        ‖term φ ξ‖ ≤ C * p₀ ((P^[k]) (conjSmooth φ)) *
          ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s)) := fun φ ξ ↦ by
      have hcs : ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim, ‖coeff φ ξ α β‖ * ‖v ξ β α‖ ≤
          ‖smoothFourierMatrix (conjSmooth φ) ξ‖ * ‖v ξ‖ := by
        have h := sum_norm_mul_le_frobenius_norm_char
          (Matrix.of (fun α β ↦ coeff φ ξ α β)) (v ξ)
        have heq : ‖Matrix.of (fun α β ↦ coeff φ ξ α β)‖ =
            ‖smoothFourierMatrix (conjSmooth φ) ξ‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
            rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Matrix.of_apply, hcoeff_eq, Complex.norm_conj]
        simpa [heq] using h
      have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
      have hhs_φ : ‖smoothFourierMatrix (conjSmooth φ) ξ‖ ≤
          p₀ ((P^[k]) (conjSmooth φ)) * japaneseBracket (E := E) ξ ^ (-(2 * k : ℝ)) := by
        rw [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hj_pos _),
          mul_comm, show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact hcoeff_bd φ ξ
      have hpow_eq : japaneseBracket (E := E) ξ ^ (-(2 * k : ℝ)) *
          japaneseBracket (E := E) ξ ^ N = japaneseBracket (E := E) ξ ^ (-s) := by
        rw [← Real.rpow_add hj_pos]; congr 1; dsimp [s]; ring
      have hd1 : (ξ.model.dim : ℝ) ≤ (ξ.model.dim : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
        nlinarith
      calc ‖term φ ξ‖
          = (ξ.model.dim : ℝ) * ‖∑ α, ∑ β, coeff φ ξ α β * v ξ β α‖ := by
            rw [norm_mul, Complex.norm_natCast]
        _ ≤ (ξ.model.dim : ℝ) * ∑ α, ∑ β, ‖coeff φ ξ α β‖ * ‖v ξ β α‖ := by
            gcongr; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ by rw [norm_mul]))
        _ ≤ (ξ.model.dim : ℝ) * (‖smoothFourierMatrix (conjSmooth φ) ξ‖ * ‖v ξ‖) := by gcongr
        _ ≤ (ξ.model.dim : ℝ) * ((p₀ ((P^[k]) (conjSmooth φ)) *
              japaneseBracket (E := E) ξ ^ (-(2 * k : ℝ))) *
              (C * japaneseBracket (E := E) ξ ^ N)) := by
            gcongr
            · exact hv ξ
        _ = C * p₀ ((P^[k]) (conjSmooth φ)) *
              ((ξ.model.dim : ℝ) * japaneseBracket (E := E) ξ ^ (-s)) := by
            rw [← hpow_eq]; ring
        _ ≤ C * p₀ ((P^[k]) (conjSmooth φ)) *
              ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s)) := by
            have : 0 ≤ C * p₀ ((P^[k]) (conjSmooth φ)) := mul_nonneg hC_pos.le (apply_nonneg _ _)
            have : 0 ≤ japaneseBracket (E := E) ξ ^ (-s) := Real.rpow_nonneg hj_pos.le _
            gcongr
    have hsumm : ∀ φ : SmoothFun E G, Summable (term φ) := fun φ ↦
      Summable.of_norm_bounded (hsumm_w.mul_left (C * p₀ ((P^[k]) (conjSmooth φ)))) (hterm_le φ)
    let L : SmoothFun E G →ₗ[ℂ] ℂ :=
      { toFun := fun φ ↦ ∑' ξ, term φ ξ
        map_add' := fun φ₁ φ₂ ↦ by
          have hadd : term (φ₁ + φ₂) = fun ξ ↦ term φ₁ ξ + term φ₂ ξ := funext fun ξ ↦ by
            simp only [term, coeff, ContMDiffMap.coe_add, Pi.add_apply, add_mul]
            have hsum_int : ∀ α β, ∫ x, φ₁ x * repEntrySmooth (E := E) ξ.model α β x +
                φ₂ x * repEntrySmooth (E := E) ξ.model α β x ∂TauCeti.haarProb G =
                (∫ x, φ₁ x * repEntrySmooth (E := E) ξ.model α β x ∂TauCeti.haarProb G) +
                ∫ x, φ₂ x * repEntrySmooth (E := E) ξ.model α β x ∂TauCeti.haarProb G :=
              fun α β ↦ integral_add (integrable_mul_smooth_char φ₁ _)
                (integrable_mul_smooth_char φ₂ _)
            simp_rw [hsum_int, add_mul, Finset.sum_add_distrib, mul_add]
          rw [hadd]; exact (hsumm φ₁).tsum_add (hsumm φ₂)
        map_smul' := fun a φ ↦ by
          have hsmul : term (a • φ) = fun ξ ↦ a * term φ ξ := funext fun ξ ↦ by
            simp only [term, coeff, complex_smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
              Finset.mul_sum]
            ring_nf
          simp only [RingHom.id_apply, smul_eq_mul, hsmul]; exact tsum_mul_left }
    let M_tsum : ℝ := C * ∑' ξ : TauCeti.IrrepClass ℂ G,
      (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s)
    have hM_nn : 0 ≤ M_tsum := mul_nonneg hC_pos.le
      (tsum_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
    have hg_cont : Continuous fun φ : SmoothFun E G ↦ M_tsum * p₀ ((P^[k]) (conjSmooth φ)) :=
      continuous_const.mul ((ContMDiffMap.continuous_finiteAtlasSeminorm c K 0 (by simp)).comp
        ((P.continuous.iterate k).comp conjSmooth.continuous))
    have hg0 : M_tsum * p₀ ((P^[k]) (conjSmooth (0 : SmoothFun E G))) = 0 := by
      have hp0 : ∀ r : ℕ, (P^[r]) (0 : SmoothFun E G) = 0 := fun r ↦ by
        induction r with | zero => rfl | succ r ih => simp [Function.iterate_succ_apply', ih]
      simp [hp0]
    refine ⟨{ toLinearMap := L
              cont := continuous_linear_of_bound_char hg_cont hg0 L fun φ ↦ by
                calc ‖L φ‖ ≤ ∑' ξ, ‖term φ ξ‖ := norm_tsum_le_tsum_norm (hsumm φ).norm
                  _ ≤ ∑' ξ, C * p₀ ((P^[k]) (conjSmooth φ)) *
                        ((ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s)) :=
                      Summable.tsum_le_tsum (hterm_le φ) (hsumm φ).norm (hsumm_w.mul_left _)
                  _ = M_tsum * p₀ ((P^[k]) (conjSmooth φ)) := by
                      rw [tsum_mul_left]; dsimp [M_tsum]; ring }, fun ξ₀ ↦ ?_⟩
    apply Matrix.ext; intro γ δ
    rw [distribFourierMatrix_apply]
    change ∑' ξ, term (conjRepEntrySmooth ξ₀.model δ γ) ξ = v ξ₀ γ δ
    classical
    have hsingle : ∀ ξ : TauCeti.IrrepClass ℂ G,
        term (conjRepEntrySmooth ξ₀.model δ γ) ξ = if ξ = ξ₀ then v ξ₀ γ δ else 0 := fun ξ ↦ by
      have hcf : ∀ α β : Fin ξ.model.dim,
          coeff (conjRepEntrySmooth ξ₀.model δ γ) ξ α β =
            smoothFourierMatrix (repEntrySmooth (E := E) ξ.model α β) ξ₀ γ δ := fun α β ↦ by
        dsimp [coeff]
        rw [smoothFourierMatrix_apply_eq (E := E), smoothToDistrib_apply]
      by_cases hξ : ξ = ξ₀
      · subst hξ
        simp only [↓reduceIte]
        have hd : (ξ.model.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ξ.model.dim_pos.ne'
        have hs1 : ∑ α : Fin ξ.model.dim, ∑ β : Fin ξ.model.dim,
            coeff (conjRepEntrySmooth ξ.model δ γ) ξ α β * v ξ β α =
            (ξ.model.dim : ℂ)⁻¹ * v ξ γ δ := by
          rw [Finset.sum_eq_single δ]
          · rw [Finset.sum_eq_single γ]
            · rw [hcf, smoothFourierMatrix_repEntrySmooth]
              simp only [↓reduceDIte, and_self, ↓reduceIte]
            · intro β _ hβ
              rw [hcf, smoothFourierMatrix_repEntrySmooth]
              simp only [↓reduceDIte]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hβ), zero_mul]
            · intro h; exact absurd (Finset.mem_univ γ) h
          · intro α _ hα
            refine Finset.sum_eq_zero fun β _ ↦ ?_
            rw [hcf, smoothFourierMatrix_repEntrySmooth]
            simp only [↓reduceDIte]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hα), zero_mul]
          · intro h; exact absurd (Finset.mem_univ δ) h
        dsimp [term]; rw [hs1, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      · simp only [hξ, ↓reduceIte]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_)
        rw [hcf, smoothFourierMatrix_repEntrySmooth]
        simp only [hξ, ↓reduceDIte, zero_mul]
    simp_rw [hsingle]
    exact tsum_ite_eq ξ₀ (fun _ ↦ v ξ₀ γ δ)

omit [MeasurableSpace G] [BorelSpace G] in
/-- Equivalence between polynomial growth of the block column matrix and componentwise polynomial
growth (`main.tex:365, 372`). -/
theorem distrib_poly_growth_blockCol_iff_components {n : ℕ}
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Fin n → Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    (∃ C > (0 : ℝ), ∃ N > (0 : ℝ), ∀ ξ : TauCeti.IrrepClass ℂ G,
        Real.sqrt (∑ i : Fin n, ‖v ξ i‖ ^ 2) ≤ C * japaneseBracket (E := E) ξ ^ N) ↔
      (∀ i : Fin n, ∃ C > (0 : ℝ), ∃ N > (0 : ℝ), ∀ ξ : TauCeti.IrrepClass ℂ G,
        ‖v ξ i‖ ≤ C * japaneseBracket (E := E) ξ ^ N) := by
  refine ⟨fun ⟨C, hC, N, hN, hbd⟩ i ↦ ⟨C, hC, N, hN, fun ξ ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (v ξ i))]
    exact (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖v ξ j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans (hbd ξ)
  · choose C hC_pos N hN_pos hbd using h
    have hsum_nn : 0 ≤ ∑ i : Fin n, C i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    refine ⟨1 + ∑ i : Fin n, C i, by linarith, ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, zero_lt_one, fun ξ ↦ by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, Real.rpow_one]
        linarith [japaneseBracket_pos (E := E) ξ]⟩
    · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let N' : ℝ := 1 + Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ N
      have hN'_pos : 0 < N' := by
        have := Finset.le_sup' N (Finset.mem_univ i₀); linarith [hN_pos i₀]
      refine ⟨N', hN'_pos, fun ξ ↦ ?_⟩
      have hj_nn : 0 ≤ japaneseBracket (E := E) ξ ^ N' :=
        Real.rpow_nonneg (japaneseBracket_pos ξ).le _
      have hcomp : ∀ i : Fin n, ‖v ξ i‖ ≤ C i * japaneseBracket (E := E) ξ ^ N' :=
        fun i ↦ (hbd i ξ).trans <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ)
            ((Finset.le_sup' N (Finset.mem_univ i)).trans (by dsimp [N']; linarith)))
          (hC_pos i).le
      exact (sqrt_sum_frobenius_norm_sq_le_char (v ξ) C (fun i ↦ (hC_pos i).le) hj_nn hcomp).trans
        (mul_le_mul_of_nonneg_right (by linarith) hj_nn)

/-- **Proposition 2.2** (`prop_fourier_distrib`, `main.tex:360–373`). -/
theorem prop_fourier_distrib {n : ℕ}
    (v : ∀ ξ : TauCeti.IrrepClass ℂ G, Fin n → Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) :
    (∃ u : StrongDual ℂ (SmoothVec E G n), ∀ ξ i, vecDistribFourierMatrix u ξ i = v ξ i) ↔
      ∃ C > (0 : ℝ), ∃ N > (0 : ℝ), ∀ ξ : TauCeti.IrrepClass ℂ G,
        Real.sqrt (∑ i : Fin n, ‖v ξ i‖ ^ 2) ≤ C * japaneseBracket (E := E) ξ ^ N := by
  rw [distrib_poly_growth_blockCol_iff_components]
  refine ⟨fun ⟨u, hu⟩ i ↦ ?_, fun hv ↦ ?_⟩
  · exact (scalar_fourier_distrib_iff (fun ξ ↦ v ξ i)).mp
      ⟨distribCoord i u, fun ξ ↦ by
        rw [← vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord]; exact hu ξ i⟩
  · choose ui hui using fun i ↦ (scalar_fourier_distrib_iff (fun ξ ↦ v ξ i)).mpr (hv i)
    refine ⟨ofDistribCoords ui, fun ξ i ↦ ?_⟩
    rw [vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord,
      distribCoord_ofDistribCoords, hui i ξ]

end PairingAndUniqueness

end DistribCharacterization

end Papers.arxiv_2505_16958
