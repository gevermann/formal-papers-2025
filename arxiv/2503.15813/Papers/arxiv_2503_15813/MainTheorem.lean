module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import Papers.arxiv_2503_15813.BallSpectrum
public import Papers.arxiv_2503_15813.GaussianSymmetrization

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Isoperimetric Inequality for Lower-Order Neumann Eigenvalues in Gauss Space

This module proves Theorem 1.1 (`\label{thm 1}`, equation `(1.5)`) of Gao and Wang
(`arXiv:2503.15813`), together with all intermediate variational and symmetrization steps
`(3.1)`–`(3.10)`, the equality-case rigidity characterization $\Omega = B$, the Chiacchio–Di Blasio
Gaussian Szegő–Weinberger corollary $\mu_1(\Omega) \le \mu_1(B)$, norm equivalence for the paper's
display $H^1(\Omega, d\gamma_m)$ sum-norm, and a genuine non-ball strict-inequality witness on the
open unit hypercube $(-1, 1)^m$ ($m \ge 2$), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_15813.gaussianH1PaperNorm`,
  `Papers.arxiv_2503_15813.norm_le_gaussianH1PaperNorm`,
  `Papers.arxiv_2503_15813.gaussianH1PaperNorm_le_sqrt_two_mul_norm`: the paper's display
  $H^1(\Omega, d\gamma_m)$ sum-norm $\|u\|_{L^2} + \|\nabla u\|_{L^2}$ and its equivalence with
  the Hilbert $H^1(\Omega, d\gamma_m)$ norm.
* `Papers.arxiv_2503_15813.inner_value_trial_const_one_eq_zero_of_symm`: zero Gaussian mean of
  the odd trial functions $v_a(x) = G(\|x\|)\,\langle a, x \rangle / \|x\|$ on origin-symmetric
  domains.
* `Papers.arxiv_2503_15813.exists_orthonormalBasis_trial_orthogonal`: QR / triangular
  orthogonalization `(3.2)` producing an orthonormal basis $b_1, \dots, b_m$ of $\mathbb{R}^m$
  whose trial functions $v_{b_i}$ satisfy $\int_\Omega v_{b_i} u_j\,d\gamma_m = 0$ for all
  $0 \le j < i$.
* `Papers.arxiv_2503_15813.neumannEigenvalue_isoperimetric_gauss`: **Theorem 1.1** under compact
  Gaussian Sobolev embedding `IsCompactOperator (GaussianH1.valueL m Ω)`, establishing both
  $$\sum_{i=1}^{m-1} \frac{1}{\mu_i(\Omega)} \ge \frac{m-1}{\mu_1(B_R)}$$
  and the equality characterization $\Omega = B_R$.
* `Papers.arxiv_2503_15813.neumannEigenvalue_isoperimetric_gauss_of_isBounded`: unconditional
  **Theorem 1.1** for bounded origin-symmetric connected Lipschitz domains in $\mathbb{R}^m$.
* `Papers.arxiv_2503_15813.neumannEigenvalue_one_le_ball`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_one_le_ball_of_isBounded`: Gaussian
  Szegő–Weinberger inequality $\mu_1(\Omega) \le \mu_1(B_R)$ with equality iff $\Omega = B_R$.
* `Papers.arxiv_2503_15813.openUnitHypercube`,
  `Papers.arxiv_2503_15813.exists_strict_isoperimetric_hypercube`: genuine non-ball
  strict-inequality witness on $(-1, 1)^m$ ($m \ge 2$).

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 1 (norm display,
  `(1.4)`, Theorem 1.1 `(1.5)`, Szegő–Weinberger comparison) and Section 3 (`(3.1)`–`(3.10)` and
  equality rigidity).

## Formalization Notes

* `main.tex`, Theorem 1.1 (`\label{thm 1}`, lines 215–225) states
  `(1.5)` for possibly unbounded origin-symmetric Lipschitz domains without assuming compact
  Gaussian Sobolev embedding. As proven in `UnboundedCounterexample.lean`, on the planar unbounded
  connected origin-symmetric Lipschitz domain `beadedStripDomain` the embedding
  `GaussianH1.valueL 2 beadedStripDomain` fails to be compact and $\mu_k(\Omega) = 0$ for all $k$.
  Theorem 1.1 holds under `IsCompactOperator (GaussianH1.valueL m Ω)`
  (`neumannEigenvalue_isoperimetric_gauss`) and unconditionally on all bounded Lipschitz domains
  (`neumannEigenvalue_isoperimetric_gauss_of_isBounded`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Display Sum-Norm Equivalence on $H^1(\Omega, d\gamma_m)$ -/

section PaperNorm

/-- The $L^2$-sum norm
$\|u\|_{L^2(\Omega, d\gamma_m)} + \|\nabla u\|_{L^2(\Omega, d\gamma_m)}$ on
$H^1(\Omega, d\gamma_m)$. -/
def gaussianH1PaperNorm {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) : ℝ :=
  ‖GaussianH1.value u‖ + ‖GaussianH1.gradient u‖

@[simp]
theorem gaussianH1PaperNorm_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    gaussianH1PaperNorm u = ‖GaussianH1.value u‖ + ‖GaussianH1.gradient u‖ := by
  rfl

theorem gaussianH1PaperNorm_def {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))} :
    (gaussianH1PaperNorm : GaussianH1 m Ω → ℝ) =
      fun u ↦ ‖GaussianH1.value u‖ + ‖GaussianH1.gradient u‖ := by
  rfl

theorem gaussianH1PaperNorm_nonneg {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    0 ≤ gaussianH1PaperNorm u :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Lower equivalence bound `‖u‖ ≤ gaussianH1PaperNorm u`. -/
theorem norm_le_gaussianH1PaperNorm {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    ‖u‖ ≤ gaussianH1PaperNorm u := by
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_sq (gaussianH1PaperNorm_nonneg u)]
  refine Real.sqrt_le_sqrt ?_
  rw [GaussianH1.norm_sq_eq, gaussianH1PaperNorm_apply]
  nlinarith [norm_nonneg (GaussianH1.value u), norm_nonneg (GaussianH1.gradient u)]

/-- Upper equivalence bound `gaussianH1PaperNorm u ≤ √2 * ‖u‖`. -/
theorem gaussianH1PaperNorm_le_sqrt_two_mul_norm {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    gaussianH1PaperNorm u ≤ Real.sqrt 2 * ‖u‖ := by
  have hrhs : 0 ≤ Real.sqrt 2 * ‖u‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)
  rw [← Real.sqrt_sq (gaussianH1PaperNorm_nonneg u), ← Real.sqrt_sq hrhs]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), GaussianH1.norm_sq_eq,
    gaussianH1PaperNorm_apply]
  nlinarith [sq_nonneg (‖GaussianH1.value u‖ - ‖GaussianH1.gradient u‖)]

end PaperNorm

/-! ### 2. Origin Symmetry and QR / Triangular Orthogonalization `(3.2)` -/

section OrthogonalFrame

/-- On any origin-symmetric open set $\Omega \subseteq \mathbb{R}^m$, the odd trial function
$v_a(x) = G(\|x\|)\,\langle a, x \rangle / \|x\|$ has zero Gaussian integral
$\int_\Omega v_a(x)\,d\gamma_m = 0$. -/
theorem setIntegral_trialFunVal_eq_zero_of_symm (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))} (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (a : EuclideanSpace ℝ (Fin m)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
      trialFunVal m hm hR a x ∂gaussianMeasure m = 0 := by
  let T : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.neg ℝ
  have hTs : T ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin m))) = Ω := by
    ext x
    change -x ∈ Ω ↔ x ∈ Ω
    exact ⟨fun hx ↦ by simpa only [neg_neg] using hsymm (-x) hx, fun hx ↦ hsymm x hx⟩
  have hinv := setIntegral_gaussian_comp_linearIsometryEquiv T Ω.isOpen.measurableSet hTs
    (trialFunVal m hm hR a)
  have hneg : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        trialFunVal m hm hR a (T x) ∂gaussianMeasure m =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        trialFunVal m hm hR a x ∂gaussianMeasure m) := by
    have hpt : ∀ x, trialFunVal m hm hR a (T x) = -trialFunVal m hm hR a x :=
      fun x ↦ trialFunVal_neg m hm hR a x
    simp_rw [hpt]
    exact integral_neg _
  linarith

/-- On any origin-symmetric open set $\Omega \subseteq \mathbb{R}^m$, `trialGaussianH1 m hm hR Ω a`
is orthogonal in $L^2(\Omega, d\gamma_m)$ to the constant function `1`. -/
theorem inner_value_trial_const_one_eq_zero_of_symm (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))} (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (a : EuclideanSpace ℝ (Fin m)) :
    ⟪GaussianH1.value (trialGaussianH1 m hm hR Ω a),
      GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω)⟫_ℝ = 0 := by
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hae : (fun x ↦ ⟪GaussianH1.value (trialGaussianH1 m hm hR Ω a) x,
        GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω) x⟫_ℝ) =ᵐ[μ]
      trialFunVal m hm hR a := by
    filter_upwards [value_trialGaussianH1_ae m hm hR Ω a,
      Lp.coeFn_const 2 μ (1 : ℝ)] with x hx1 hx2
    rw [hx1, GaussianH1.value_const, hx2, Function.const_apply, RCLike.inner_apply, conj_trivial,
      one_mul]
  rw [L2.inner_def, integral_congr_ae hae]
  exact setIntegral_trialFunVal_eq_zero_of_symm m hm hR hsymm a

private lemma exists_orthonormal_triangular_aux (m : ℕ)
    (w : Fin m → EuclideanSpace ℝ (Fin m)) :
    ∀ k ≤ m, ∃ v : Fin k → EuclideanSpace ℝ (Fin m),
      Orthonormal ℝ v ∧
      ∀ (r : Fin k) (j : Fin m), j.1 < m - k + r.1 → ⟪v r, w j⟫_ℝ = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩, fun r ↦ Fin.elim0 r⟩
  | succ k ih =>
    intro hk1
    obtain ⟨v, hv_on, hv_orth⟩ := ih (Nat.le_of_succ_le hk1)
    let E := EuclideanSpace ℝ (Fin m)
    let f : Fin k ⊕ Fin (m - (k + 1)) → E :=
      Sum.elim v (fun t ↦ w ⟨t.1, by omega⟩)
    let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
    have hcard : Fintype.card (Fin k ⊕ Fin (m - (k + 1))) = m - 1 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    have hdim_lt : Module.finrank ℝ S < Module.finrank ℝ E := by
      have hle : Module.finrank ℝ S ≤ Fintype.card (Fin k ⊕ Fin (m - (k + 1))) :=
        finrank_range_le_card f
      rw [hcard] at hle
      rw [finrank_euclideanSpace, Fintype.card_fin]
      omega
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hdim_lt
      exact lt_irrefl _ hdim_lt
    have horth_ne_bot : Sᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.1 hS_ne_top
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    have hu₀_norm_ne : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.2 hu₀_ne
    let v₀ : E := ‖u₀‖⁻¹ • u₀
    have hv₀_mem : v₀ ∈ Sᗮ := Sᗮ.smul_mem ‖u₀‖⁻¹ hu₀_mem
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu₀_norm_ne]
    have hv₀_v : ∀ r : Fin k, ⟪v₀, v r⟫_ℝ = 0 := by
      intro r
      have hmem : v r ∈ S := Submodule.subset_span ⟨Sum.inl r, rfl⟩
      exact (Submodule.mem_orthogonal' S v₀).1 hv₀_mem (v r) hmem
    have hv₀_w : ∀ (j : Fin m), j.1 < m - (k + 1) → ⟪v₀, w j⟫_ℝ = 0 := by
      intro j hj
      have hmem : w j ∈ S := Submodule.subset_span ⟨Sum.inr ⟨j.1, hj⟩, rfl⟩
      exact (Submodule.mem_orthogonal' S v₀).1 hv₀_mem (w j) hmem
    let v' : Fin (k + 1) → E := Fin.cons v₀ v
    refine ⟨v', ⟨?_, ?_⟩, ?_⟩
    · intro r
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · simpa only [v', Fin.cons_zero] using hv₀_norm
      · simpa only [v', Fin.cons_succ] using hv_on.1 s
    · intro r₁ r₂
      refine Fin.cases ?_ (fun s₁ ↦ ?_) r₁
      · refine Fin.cases ?_ (fun s₂ ↦ ?_) r₂
        · intro hne
          exact (hne rfl).elim
        · intro _
          simpa only [v', Fin.cons_zero, Fin.cons_succ] using hv₀_v s₂
      · refine Fin.cases ?_ (fun s₂ ↦ ?_) r₂
        · intro _
          simpa only [v', Fin.cons_succ, Fin.cons_zero, real_inner_comm] using hv₀_v s₁
        · intro hne
          have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg Fin.succ h)
          simpa only [v', Fin.cons_succ] using hv_on.2 hs_ne
    · intro r j
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · intro hj
        simp only [Fin.val_zero, add_zero] at hj
        simpa only [v', Fin.cons_zero] using hv₀_w j hj
      · intro hj
        simp only [Fin.val_succ] at hj
        have hj' : j.1 < m - k + s.1 := by omega
        simpa only [v', Fin.cons_succ] using hv_orth s j hj'

/-- Finite-dimensional QR / triangular orthogonalization: for any family
`w : Fin m → EuclideanSpace ℝ (Fin m)`, there exists an orthonormal basis `b` of
`EuclideanSpace ℝ (Fin m)` with `⟪b i, w j⟫_ℝ = 0` whenever `j < i`. -/
theorem exists_orthonormalBasis_triangular_orthogonal (m : ℕ)
    (w : Fin m → EuclideanSpace ℝ (Fin m)) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
      ∀ i j : Fin m, j < i → ⟪b i, w j⟫_ℝ = 0 := by
  obtain ⟨v, hv_on, hv_orth⟩ := exists_orthonormal_triangular_aux m w m le_rfl
  have hcard : Fintype.card (Fin m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [finrank_euclideanSpace]
  let B0 : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_on.linearIndependent hcard
  have hcoe : (B0 : Fin m → EuclideanSpace ℝ (Fin m)) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv_on.linearIndependent hcard
  have hB0_on : Orthonormal ℝ B0 := hcoe.symm ▸ hv_on
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := B0.toOrthonormalBasis hB0_on
  have hb_coe : (b : Fin m → EuclideanSpace ℝ (Fin m)) = v :=
    (B0.coe_toOrthonormalBasis hB0_on).trans hcoe
  refine ⟨b, fun i j hij ↦ ?_⟩
  have hbi : b i = v i := congrFun hb_coe i
  rw [hbi]
  exact hv_orth i j (by omega)

/-- **Orthogonal trial frame**: on an origin-symmetric open set
$\Omega \subseteq \mathbb{R}^m$ ($1 \le m$), for any radius $R > 0$ and any sequence
`eigvec : ℕ → GaussianH1 m Ω` whose zeroth element is a constant function on $\Omega$, there exists
an orthonormal basis `b` of $\mathbb{R}^m$ such that for each `i : Fin m` and every `k < i.1 + 1`,
`trialGaussianH1 m hm hR Ω (b i)` is orthogonal in $L^2(\Omega, d\gamma_m)$ to `eigvec k`. -/
theorem exists_orthonormalBasis_trial_orthogonal (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))} (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (eigvec : ℕ → GaussianH1 m Ω) (c₀ : ℝ) (hc₀ : eigvec 0 = GaussianH1.const c₀) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
      ∀ (i : Fin m), ∀ k < i.1 + 1,
        ⟪GaussianH1.value (trialGaussianH1 m hm hR Ω (b i)),
          GaussianH1.value (eigvec k)⟫_ℝ = 0 := by
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    { toFun := fun a ↦ GaussianH1.value (trialGaussianH1 m hm hR Ω a)
      map_add' := fun a₁ a₂ ↦ by
        rw [trialGaussianH1_add, ← GaussianH1.valueL_apply, map_add,
          GaussianH1.valueL_apply, GaussianH1.valueL_apply]
      map_smul' := fun c a ↦ by
        rw [trialGaussianH1_smul, ← GaussianH1.valueL_apply, map_smul,
          GaussianH1.valueL_apply, RingHom.id_apply] }
  let w : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦
    ∑ l : Fin m,
      ⟪T (EuclideanSpace.single l (1 : ℝ)), GaussianH1.value (eigvec (j.1 + 1))⟫_ℝ •
        EuclideanSpace.single l (1 : ℝ)
  have hw_inner : ∀ (a : EuclideanSpace ℝ (Fin m)) (j : Fin m),
      ⟪a, w j⟫_ℝ = ⟪T a, GaussianH1.value (eigvec (j.1 + 1))⟫_ℝ := by
    intro a j
    have ha_eq : a = ∑ l : Fin m, a l • EuclideanSpace.single l (1 : ℝ) := by
      ext l
      simp [EuclideanSpace.single, Pi.single_apply]
    have hTa : T a = ∑ l : Fin m, a l • T (EuclideanSpace.single l (1 : ℝ)) := by
      conv_lhs => rw [ha_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ T.map_smul (a l) _
    rw [hTa, sum_inner]
    dsimp only [w]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, mul_comm]
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_triangular_orthogonal m w
  refine ⟨b, fun i k hk ↦ ?_⟩
  rcases k with _ | j
  · have hconst_smul : GaussianH1.value (GaussianH1.const c₀ : GaussianH1 m Ω) =
        c₀ • GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω) := by
      have hconst : (GaussianH1.const c₀ : GaussianH1 m Ω) = c₀ • GaussianH1.const (1 : ℝ) := by
        apply GaussianH1.ext_value
        rw [GaussianH1.value_const, ← GaussianH1.valueL_apply, map_smul,
          GaussianH1.valueL_apply, GaussianH1.value_const]
        apply Lp.ext
        filter_upwards [Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) c₀,
          Lp.coeFn_smul c₀ (Lp.const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (1 : ℝ)),
          Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (1 : ℝ)]
          with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3, Function.const_apply, Function.const_apply, smul_eq_mul,
          mul_one]
      rw [← GaussianH1.valueL_apply, ← GaussianH1.valueL_apply, hconst, map_smul]
    rw [hc₀, hconst_smul, real_inner_smul_right,
      inner_value_trial_const_one_eq_zero_of_symm m hm hR hsymm (b i), mul_zero]
  · have hj_lt : j < i.1 := Nat.lt_of_succ_lt_succ hk
    let jf : Fin m := ⟨j, hj_lt.trans i.2⟩
    have hjf_lt : jf < i := hj_lt
    have h0 := hb i jf hjf_lt
    rw [hw_inner (b i) jf] at h0
    exact h0

end OrthogonalFrame

/-! ### 3. Section 3 Inequalities `(3.3)`–`(3.10)` and Ball Radial Energy Identity -/

section ProofSteps

private lemma norm_value_trialGaussianH1_sq_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    ‖GaussianH1.value (trialGaussianH1 m hm hR Ω a)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        trialFunVal m hm hR a x ^ 2 ∂gaussianMeasure m := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [value_trialGaussianH1_ae m hm hR Ω a] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

private lemma norm_gradient_trialGaussianH1_sq_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    ‖GaussianH1.gradient (trialGaussianH1 m hm hR Ω a)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        ‖trialGradVal m hm hR a x‖ ^ 2 ∂gaussianMeasure m := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [gradient_trialGaussianH1_ae m hm hR Ω a] with x hx
  rw [hx]

private lemma integrableOn_trialFunVal_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦ trialFunVal m hm hR a x ^ 2) s
      (gaussianMeasure m) := by
  refine Integrable.integrableOn (Integrable.of_bound
    (((contDiff_one_trialFunVal m hm hR a).continuous.pow 2).aestronglyMeasurable)
    ((radialBallEigenfun m hm hR R * ‖a‖) ^ 2)
    (ae_of_all _ fun x ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact sq_le_sq.2 (by
    rw [abs_of_nonneg (mul_nonneg (radialBallEigenfun_pos m hm hR R ⟨hR, le_rfl⟩).le
      (norm_nonneg a)), abs_abs]
    exact norm_trialFunVal_le m hm hR a x)

private lemma integrableOn_radialDeriv_dir_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦
        radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2))
      s (gaussianMeasure m) := by
  have hG := integrableOn_radialExtensionDeriv_sq m hm hR s
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
      radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)) :=
    (((continuous_radialExtensionDeriv m hm hR).comp continuous_norm).pow 2).measurable.mul
      ((((innerSL ℝ a).continuous.pow 2).measurable).div (continuous_norm.measurable.pow_const 2))
  refine (hG.mul_const (‖a‖ ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_zero, div_zero, mul_zero]
    positivity
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    have hcs : ⟪a, x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a x) 2
      rwa [sq_abs, mul_pow] at h2
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 hcs) (sq_nonneg _)

private lemma integrableOn_radialDiv_dir_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦
        radialDivExtension m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2))
      s (gaussianMeasure m) := by
  have hY := integrableOn_radialDivExtension_sq m hm hR s
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦
      radialDivExtension m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)) :=
    (((contDiff_one_radialDivExtension m hm hR).continuous.comp continuous_norm).pow 2
      |>.measurable).mul
      ((((innerSL ℝ a).continuous.pow 2).measurable).div (continuous_norm.measurable.pow_const 2))
  refine (hY.mul_const (‖a‖ ^ 2)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))]
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      norm_zero, div_zero, mul_zero]
    positivity
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    have hcs : ⟪a, x⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a x) 2
      rwa [sq_abs, mul_pow] at h2
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 hcs) (sq_nonneg _)

private lemma integrableOn_radialDiv_tan_sq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦
        radialDivExtension m hm hR ‖x‖ ^ 2 * (‖a‖ ^ 2 - ⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2))
      s (gaussianMeasure m) := by
  have h1 := (integrableOn_radialDivExtension_sq m hm hR s).mul_const (‖a‖ ^ 2)
  have h2 := integrableOn_radialDiv_dir_sq m hm hR s a
  refine (h1.sub h2).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

private lemma setIntegral_norm_sq_trialGradVal_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (s : Set (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m)) :
    ∫ x in s, ‖trialGradVal m hm hR a x‖ ^ 2 ∂gaussianMeasure m =
      (∫ x in s, radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
        ∂gaussianMeasure m) +
        ∫ x in s, radialDivExtension m hm hR ‖x‖ ^ 2 * (‖a‖ ^ 2 - ⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
          ∂gaussianMeasure m := by
  have hae_ne : ∀ᵐ x ∂(gaussianMeasure m).restrict s, x ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (gaussianMeasure_singleton_eq_zero hm 0))
  have hcongr : ∫ x in s, ‖trialGradVal m hm hR a x‖ ^ 2 ∂gaussianMeasure m =
      ∫ x in s, (radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) +
        radialDivExtension m hm hR ‖x‖ ^ 2 * (‖a‖ ^ 2 - ⟪a, x⟫_ℝ ^ 2 / ‖x‖ ^ 2))
        ∂gaussianMeasure m := by
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with x hx
    exact norm_sq_trialGradVal_eq m hm hR a hx
  rw [hcongr, integral_add (integrableOn_radialDeriv_dir_sq m hm hR s a)
    (integrableOn_radialDiv_tan_sq m hm hR s a)]

private lemma sum_trialFunVal_sq_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, trialFunVal m hm hR (b i) x ^ 2 = radialExtension m hm hR ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp [trialFunVal_zero, radialExtension_of_le m hm hR hR.le]
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hterm : ∀ i : Fin m,
        trialFunVal m hm hR (b i) x ^ 2 =
          radialDivExtension m hm hR ‖x‖ ^ 2 * ⟪b i, x⟫_ℝ ^ 2 := fun i ↦ by
      rw [trialFunVal_def]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hparseval : ∑ i : Fin m, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      have hp := b.sum_inner_mul_inner x x
      rw [real_inner_self_eq_norm_sq] at hp
      rw [← hp]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b i), sq]
    rw [hparseval, show radialDivExtension m hm hR ‖x‖ ^ 2 * ‖x‖ ^ 2 =
      (‖x‖ * radialDivExtension m hm hR ‖x‖) ^ 2 by ring,
      mul_radialDivExtension_eq m hm hR hr]

private lemma sum_erase_last_eq_sum_Icc {m : ℕ} (hm2 : 2 ≤ m) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), f (i.1 + 1) =
      ∑ k ∈ Finset.Icc 1 (m - 1), f k := by
  let last : Fin m := ⟨m - 1, by omega⟩
  refine Finset.sum_nbij (fun i : Fin m ↦ i.1 + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i hi
    have hne : i ≠ last := (Finset.mem_erase.1 hi).1
    have hval_ne : i.1 ≠ m - 1 := fun h ↦ hne (Fin.ext h)
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_coe.2 ?_, by dsimp only; omega⟩
    rw [Finset.mem_erase]
    refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    have h1 : k - 1 = m - 1 := congrArg Fin.val h
    omega

/-- Eigenvalue-ordering upper bound on the weighted tangential gradient sum. -/
theorem tangential_sum_le_inv_sum_mul {m : ℕ} (hm2 : 2 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    {μ : ℕ → ℝ} (hμ1 : 0 < μ 1) (hmono : Monotone μ) :
    ∑ i : Fin m, (μ (i.1 + 1))⁻¹ *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
          radialDivExtension m (by omega) hR ‖x‖ ^ 2 * (1 - ⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
          ∂gaussianMeasure m) ≤
      (∑ k ∈ Finset.Icc 1 (m - 1), (μ k)⁻¹) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
          radialDivExtension m (by omega) hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
  have hm : 1 ≤ m := by omega
  let U : Set (EuclideanSpace ℝ (Fin m)) := Ω
  let ν := gaussianMeasure m
  let J : ℝ := ∫ x in U, radialDivExtension m hm hR ‖x‖ ^ 2 ∂ν
  let S : Fin m → ℝ := fun i ↦
    ∫ x in U, radialDivExtension m hm hR ‖x‖ ^ 2 * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) ∂ν
  let T : Fin m → ℝ := fun i ↦
    ∫ x in U, radialDivExtension m hm hR ‖x‖ ^ 2 * (1 - ⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2) ∂ν
  have hS_nn : ∀ i : Fin m, 0 ≤ S i := fun i ↦
    setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hTS : ∀ i : Fin m, T i + S i = J := by
    intro i
    have hbi : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
    have hTi : IntegrableOn (fun x : EuclideanSpace ℝ (Fin m) ↦
        radialDivExtension m hm hR ‖x‖ ^ 2 * (1 - ⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)) U ν := by
      simpa only [hbi] using integrableOn_radialDiv_tan_sq m hm hR U (b i)
    dsimp only [T, S, J]
    rw [← integral_add hTi (integrableOn_radialDiv_dir_sq m hm hR U (b i))]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    ring
  have hsum_S : ∑ i : Fin m, S i = J := by
    dsimp only [S, J]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrableOn_radialDiv_dir_sq m hm hR U (b i)]
    have hae_ne : ∀ᵐ x ∂ν.restrict U, x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (gaussianMeasure_singleton_eq_zero hm 0))
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with x hx
    have hparseval : ∑ i : Fin m, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
      have hp := b.sum_inner_mul_inner x x
      rw [real_inner_self_eq_norm_sq] at hp
      rw [← hp]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b i), sq]
    rw [← Finset.mul_sum, ← Finset.sum_div, hparseval,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), mul_one]
  let last : Fin m := ⟨m - 1, by omega⟩
  have hT_last : T last = ∑ i ∈ Finset.univ.erase last, S i := by
    have h1 := Finset.add_sum_erase Finset.univ S (Finset.mem_univ last)
    have h2 := hTS last
    linarith
  have hlast_le : (μ (last.1 + 1))⁻¹ * T last ≤
      ∑ i ∈ Finset.univ.erase last, (μ (i.1 + 1))⁻¹ * S i := by
    rw [hT_last, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : i.1 + 1 ≤ last.1 + 1 := by dsimp only [last]; omega
    have hpos_i : 0 < μ (i.1 + 1) := hμ1.trans_le (hmono (by omega : 1 ≤ i.1 + 1))
    have hinv_le : (μ (last.1 + 1))⁻¹ ≤ (μ (i.1 + 1))⁻¹ :=
      inv_anti₀ hpos_i (hmono hi_le)
    exact mul_le_mul_of_nonneg_right hinv_le (hS_nn i)
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i : Fin m ↦ (μ (i.1 + 1))⁻¹ * T i) (Finset.mem_univ last)).symm
  change ∑ i : Fin m, (μ (i.1 + 1))⁻¹ * T i ≤ (∑ k ∈ Finset.Icc 1 (m - 1), (μ k)⁻¹) * J
  rw [hsplit]
  calc
    (μ (last.1 + 1))⁻¹ * T last + ∑ i ∈ Finset.univ.erase last, (μ (i.1 + 1))⁻¹ * T i
      ≤ (∑ i ∈ Finset.univ.erase last, (μ (i.1 + 1))⁻¹ * S i) +
          ∑ i ∈ Finset.univ.erase last, (μ (i.1 + 1))⁻¹ * T i := by linarith [hlast_le]
    _ = ∑ i ∈ Finset.univ.erase last, (μ (i.1 + 1))⁻¹ * (T i + S i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i ∈ Finset.univ.erase last, (μ (i.1 + 1))⁻¹) * J := by
        simp_rw [hTS, ← Finset.sum_mul]
    _ = (∑ k ∈ Finset.Icc 1 (m - 1), (μ k)⁻¹) * J := by
        rw [sum_erase_last_eq_sum_Icc hm2 (fun k ↦ (μ k)⁻¹)]

private lemma inv_eigenvalue_avg_le {m : ℕ} (hm2 : 2 ≤ m) {μ : ℕ → ℝ}
    (hμ1 : 0 < μ 1) (hmono : Monotone μ) :
    ((1 : ℝ) / (m : ℝ)) * (∑ i : Fin m, (μ (i.1 + 1))⁻¹) ≤
      ((1 : ℝ) / ((m : ℝ) - 1)) * (∑ k ∈ Finset.Icc 1 (m - 1), (μ k)⁻¹) := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hsplit : (∑ i : Fin m, (μ (i.1 + 1))⁻¹) =
      (μ m)⁻¹ + ∑ k ∈ Finset.Icc 1 (m - 1), (μ k)⁻¹ := by
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ (μ (i.1 + 1))⁻¹)
      (Finset.mem_univ last), sum_erase_last_eq_sum_Icc hm2 (fun k ↦ (μ k)⁻¹)]
    have hl : last.1 + 1 = m := by dsimp only [last]; omega
    rw [hl]
  let S₁ : ℝ := ∑ k ∈ Finset.Icc 1 (m - 1), (μ k)⁻¹
  have hcard : (Finset.Icc 1 (m - 1)).card = m - 1 := by
    rw [Nat.card_Icc]
    omega
  have hle_sum : ((m : ℝ) - 1) * (μ m)⁻¹ ≤ S₁ := by
    have h1 : ∑ _k ∈ Finset.Icc 1 (m - 1), (μ m)⁻¹ ≤ S₁ := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk_pos : 0 < μ k := hμ1.trans_le (hmono hk.1)
      exact inv_anti₀ hk_pos (hmono (by omega : k ≤ m))
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
    exact h1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  rw [hsplit]
  change ((1 : ℝ) / (m : ℝ)) * ((μ m)⁻¹ + S₁) ≤ ((1 : ℝ) / ((m : ℝ) - 1)) * S₁
  rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hm_pos hm1_pos]
  nlinarith

/-- **Ball radial energy identity on $B_R$**:
$$\int_{B_R} \left(G'(\|x\|)^2 + (m - 1)\frac{G(\|x\|)^2}{\|x\|^2}\right) d\gamma_m =
  \mu_1(B_R) \int_{B_R} G(\|x\|)^2\,d\gamma_m$$
with strictly positive $L^2(B_R, d\gamma_m)$ integral $\int_{B_R} G(\|x\|)^2\,d\gamma_m > 0$. -/
theorem ball_radialExtension_energy_eq (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    0 < (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m) +
        ((m : ℝ) - 1) * (∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
          radialDivExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m) =
        neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin m)) R,
            radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let Bs : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let b0 : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → GaussianH1 m B := fun i ↦ trialGaussianH1 m hm hR B (b0 i)
  have hb0_eq : ∀ i : Fin m, b0 i = EuclideanSpace.single i (1 : ℝ) :=
    fun i ↦ EuclideanSpace.basisFun_apply (Fin m) ℝ i
  have hval_sum : ∑ i : Fin m, ‖GaussianH1.value (v i)‖ ^ 2 =
      ∫ x in Bs, radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
    dsimp only [v]
    simp_rw [norm_value_trialGaussianH1_sq_eq m hm hR B]
    change (∑ i : Fin m, ∫ x in Bs, trialFunVal m hm hR (b0 i) x ^ 2 ∂gaussianMeasure m) = _
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrableOn_trialFunVal_sq m hm hR Bs (b0 i)]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ sum_trialFunVal_sq_eq m hm hR b0 x
  have hi0 : Fin m := ⟨0, by omega⟩
  have hpos_G : 0 < ∫ x in Bs, radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
    rw [← hval_sum]
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨hi0, Finset.mem_univ hi0, ?_⟩
    dsimp only [v]
    rw [hb0_eq hi0]
    exact (trial_ball_energy_and_norm_pos hm hR hi0).1
  refine ⟨hpos_G, ?_⟩
  have hgrad_sum_rhs : ∑ i : Fin m, ‖GaussianH1.gradient (v i)‖ ^ 2 =
      neumannEigenvalue m B 1 *
        ∫ x in Bs, radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
    rw [neumannEigenvalue_ball_one_eq_radialBallEig hm hR, ← hval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [v]
    rw [hb0_eq i]
    exact (trial_ball_energy_and_norm_pos hm hR i).2
  have hgrad_sum_lhs : ∑ i : Fin m, ‖GaussianH1.gradient (v i)‖ ^ 2 =
      (∫ x in Bs, radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m) +
        ((m : ℝ) - 1) * ∫ x in Bs, radialDivExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m := by
    dsimp only [v]
    simp_rw [norm_gradient_trialGaussianH1_sq_eq m hm hR B]
    change (∑ i : Fin m, ∫ x in Bs, ‖trialGradVal m hm hR (b0 i) x‖ ^ 2 ∂gaussianMeasure m) = _
    simp_rw [setIntegral_norm_sq_trialGradVal_eq m hm hR Bs]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← integral_finsetSum Finset.univ
        fun i _ ↦ integrableOn_radialDeriv_dir_sq m hm hR Bs (b0 i)]
      have hae_ne : ∀ᵐ x ∂(gaussianMeasure m).restrict Bs, x ≠ 0 :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (gaussianMeasure_singleton_eq_zero hm 0))
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with x hx
      have hparseval : ∑ i : Fin m, ⟪b0 i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
        have hp := b0.sum_inner_mul_inner x x
        rw [real_inner_self_eq_norm_sq] at hp
        rw [← hp]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b0 i), sq]
      rw [← Finset.mul_sum, ← Finset.sum_div, hparseval,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), mul_one]
    · rw [← integral_finsetSum Finset.univ
        fun i _ ↦ integrableOn_radialDiv_tan_sq m hm hR Bs (b0 i), ← integral_const_mul]
      have hae_ne : ∀ᵐ x ∂(gaussianMeasure m).restrict Bs, x ≠ 0 :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (gaussianMeasure_singleton_eq_zero hm 0))
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with x hx
      have hbi_norm : ∀ i : Fin m, ‖b0 i‖ ^ 2 = 1 := fun i ↦ by rw [b0.orthonormal.1 i, one_pow]
      simp_rw [hbi_norm]
      have hparseval : ∑ i : Fin m, ⟪b0 i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
        have hp := b0.sum_inner_mul_inner x x
        rw [real_inner_self_eq_norm_sq] at hp
        rw [← hp]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b0 i), sq]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, hparseval,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)), mul_comm]
  rw [← hgrad_sum_lhs, hgrad_sum_rhs]

end ProofSteps

/-! ### 4. One-Dimensional Rigidity and Main Isoperimetric Theorem (Theorem 1.1) -/

section MainIsoperimetric

/-- In dimension $m = 1$, every connected origin-symmetric open set $\Omega \subseteq \mathbb{R}^1$
with $\gamma_1(\Omega) = \gamma_1(B_R)$ ($R > 0$) coincides with `ball 0 R`. -/
private lemma eq_ball_dim_one {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin 1)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (hvol : gaussianMeasure 1 (Ω : Set (EuclideanSpace ℝ (Fin 1))) =
      gaussianMeasure 1 (ball (0 : EuclideanSpace ℝ (Fin 1)) R)) :
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) = ball (0 : EuclideanSpace ℝ (Fin 1)) R := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hφ_norm : ∀ t : ℝ, ‖φ t‖ = |t| := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (φ t)), EuclideanSpace.norm_sq_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hφ_surj : ∀ x : EuclideanSpace ℝ (Fin 1), φ (x 0) = x := fun x ↦ by
    ext i
    rw [Fin.eq_zero i]
  let I : Set ℝ := φ ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 1)))
  have hI_open : IsOpen I := Ω.isOpen.preimage hφ_cont
  have hI_symm : ∀ t ∈ I, -t ∈ I := fun t ht ↦ by
    have hneg : φ (-t) = -φ t := by ext i; rfl
    change φ (-t) ∈ Ω
    rw [hneg]
    exact hsymm (φ t) ht
  have hI_img : I = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ''
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext t
    constructor
    · intro ht
      exact ⟨φ t, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      change φ (x 0) ∈ Ω
      rwa [hφ_surj x]
  have hI_conn : IsPreconnected I := by
    rw [hI_img]
    exact hconn.image _ (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousOn
  have hI_ord : I.OrdConnected := hI_conn.ordConnected
  have hΩ_pos : 0 < gaussianMeasure 1 (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [hvol]
    exact gaussianMeasure_ball_pos 1 hR
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    nonempty_iff_ne_empty.2 fun hempty ↦ by simp [hempty] at hΩ_pos
  have h0_mem : (0 : ℝ) ∈ I := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    have ht₀ : x₀ 0 ∈ I := by change φ (x₀ 0) ∈ Ω; rwa [hφ_surj x₀]
    have hnt₀ : -(x₀ 0) ∈ I := hI_symm _ ht₀
    rcases le_total 0 (x₀ 0) with hle | hle
    · exact hI_ord.out hnt₀ ht₀ ⟨by linarith, hle⟩
    · exact hI_ord.out ht₀ hnt₀ ⟨hle, by linarith⟩
  have hΩ_lt_one : gaussianMeasure 1 (Ω : Set (EuclideanSpace ℝ (Fin 1))) < 1 := by
    rw [hvol]
    exact gaussianMeasure_ball_lt_one le_rfl R
  have hI_bdd : BddAbove I := by
    have hne_univ : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ≠ Set.univ := by
      intro huniv
      rw [huniv, measure_univ] at hΩ_lt_one
      exact lt_irrefl _ hΩ_lt_one
    obtain ⟨x₁, hx₁⟩ := nonempty_compl.2 hne_univ
    refine ⟨|x₁ 0|, fun t ht ↦ ?_⟩
    by_contra! hlt
    have hmem : x₁ 0 ∈ I :=
      hI_ord.out (hI_symm t ht) ht
        ⟨by linarith [neg_abs_le (x₁ 0)], (le_abs_self (x₁ 0)).trans hlt.le⟩
    have hx₁_mem : x₁ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
      rw [← hφ_surj x₁]
      exact hmem
    exact hx₁ hx₁_mem
  let r : ℝ := sSup I
  have hr_pos : 0 < r := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open 0 h0_mem
    have hmem : ε / 2 ∈ I := hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith)
    exact (half_pos hε).trans_le (le_csSup hI_bdd hmem)
  have hI_eq : I = Ioo (-r) r := by
    ext t
    constructor
    · intro ht
      have habs_mem : |t| ∈ I := by
        rcases le_total 0 t with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0]
          exact hI_symm t ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI_open |t| habs_mem
      have hmem2 : |t| + ε / 2 ∈ I := hball (by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith)
      have hlt : |t| < r := by
        have hle := le_csSup hI_bdd hmem2
        linarith
      exact abs_lt.1 hlt
    · intro ht
      have hlt : |t| < r := abs_lt.2 ht
      obtain ⟨s, hsI, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hlt
      exact hI_ord.out (hI_symm s hsI) hsI
        ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hts.le⟩
  have hΩ_eq_r : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = ball 0 r := by
    ext x
    have hx_iff : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) ↔ x 0 ∈ I := by
      change x ∈ Ω ↔ φ (x 0) ∈ Ω
      rw [hφ_surj x]
    have hnorm_x : ‖x‖ = |x 0| := by
      rw [← hφ_surj x, hφ_norm (x 0)]
    rw [hx_iff, hI_eq, mem_Ioo, ← abs_lt, ← hnorm_x, mem_ball_zero_iff]
  have hr_eq_R : r = R := by
    have hvol_eq : (gaussianMeasure 1 (ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal =
        (gaussianMeasure 1 (ball (0 : EuclideanSpace ℝ (Fin 1)) R)).toReal := by
      rw [← hΩ_eq_r, hvol]
    exact (strictMonoOn_gaussianMeasure_ball_toReal 1 le_rfl).injOn hr_pos.le hR.le hvol_eq
  rw [hΩ_eq_r, hr_eq_R]

/-- **Harmonic-mean Neumann isoperimetric inequality in Gauss space under compact Sobolev
embedding**:
Let $\Omega \subseteq \mathbb{R}^m$ ($1 \le m$) be a connected origin-symmetric Lipschitz domain
such that `GaussianH1.valueL m Ω` is compact, and let $B_R = \mathrm{ball}(0, R)$ ($R > 0$) be the
origin-centered Euclidean ball with the same Gaussian volume $\gamma_m(\Omega) = \gamma_m(B_R)$.
Then
$$\sum_{i=1}^{m-1} \frac{1}{\mu_i(\Omega)} \ge \frac{m-1}{\mu_1(B_R)},$$
and equality holds if and only if $\Omega = B_R$. -/
theorem neumannEigenvalue_isoperimetric_gauss {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (hK : IsCompactOperator (GaussianH1.valueL m Ω))
    (hvol : gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)) :
    ((m - 1 : ℝ) /
        neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 ≤
      ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹) ∧
    ((∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹ =
        (m - 1 : ℝ) /
          neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1) ↔
      (Ω : Set (EuclideanSpace ℝ (Fin m))) = ball (0 : EuclideanSpace ℝ (Fin m)) R) := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  let Bs : Set (EuclideanSpace ℝ (Fin m)) := ball 0 R
  let U : Set (EuclideanSpace ℝ (Fin m)) := Ω
  have heq_of_ball : (Ω : Set (EuclideanSpace ℝ (Fin m))) = Bs →
      ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹ =
        (m - 1 : ℝ) / neumannEigenvalue m B 1 := by
    intro hΩB
    have hΩ_eq : Ω = B := Opens.ext hΩB
    rw [hΩ_eq]
    have hcongr : ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m B i)⁻¹ =
        ∑ _i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m B 1)⁻¹ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [neumannEigenvalue_ball_eq_radialBallEig hm hR hi.1 (hi.2.trans (Nat.sub_le m 1)),
        neumannEigenvalue_ball_one_eq_radialBallEig hm hR]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega,
      nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, ← div_eq_mul_inv]
  rcases eq_or_lt_of_le hm with rfl | hm2'
  · have hΩB : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = Bs :=
      eq_ball_dim_one hR Ω hconn hsymm hvol
    have hsum_eq := heq_of_ball hΩB
    exact ⟨hsum_eq.ge, ⟨fun _ ↦ hΩB, heq_of_ball⟩⟩
  · have hm2 : 2 ≤ m := hm2'
    have hΩ_pos : 0 < gaussianMeasure m U := by
      rw [hvol]
      exact gaussianMeasure_ball_pos m hR
    have hne : U.Nonempty := nonempty_iff_ne_empty.2 fun hempty ↦ by simp [hempty] at hΩ_pos
    obtain ⟨basis, μseq, eigvec, _, hmono_seq, _, hval, heig, hμ_eq⟩ :=
      exists_neumannEigenbasis_of_isCompactOperator hm hne hK
    have heig_bilin : ∀ j v,
        gaussianDirichletBilin m Ω (eigvec j) v = μseq j * gaussianL2Bilin m Ω (eigvec j) v :=
      fun j v ↦ (heig j).2 v
    have hμ0 : μseq 0 = 0 := (hμ_eq 0).trans (neumannEigenvalue_zero_eq_zero hne)
    obtain ⟨_, c₀, hc₀⟩ := (isNeumannEigenpair_zero_iff hconn).1 (hμ0 ▸ heig 0)
    obtain ⟨b, hb_orth⟩ := exists_orthonormalBasis_trial_orthogonal m hm hR hsymm eigvec c₀ hc₀
    have hμ1_pos : 0 < neumannEigenvalue m Ω 1 :=
      neumannEigenvalue_one_pos_of_isCompactOperator hm hne hconn hK
    have hmono : Monotone (neumannEigenvalue m Ω) := neumannEigenvalue_mono hm hne hK
    have hμ_pos : ∀ i : Fin m, 0 < neumannEigenvalue m Ω (i.1 + 1) := fun i ↦
      hμ1_pos.trans_le (hmono (by omega : 1 ≤ i.1 + 1))
    let A : Fin m → ℝ := fun i ↦
      ∫ x in U, radialExtensionDeriv m hm hR ‖x‖ ^ 2 * (⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
        ∂gaussianMeasure m
    let T : Fin m → ℝ := fun i ↦
      ∫ x in U, radialDivExtension m hm hR ‖x‖ ^ 2 * (1 - ⟪b i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2)
        ∂gaussianMeasure m
    let I_G_B : ℝ := ∫ x in Bs, radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m
    let I_G_U : ℝ := ∫ x in U, radialExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m
    let I_dG_B : ℝ := ∫ x in Bs, radialExtensionDeriv m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m
    let I_Y_B : ℝ := ∫ x in Bs, radialDivExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m
    let I_Y_U : ℝ := ∫ x in U, radialDivExtension m hm hR ‖x‖ ^ 2 ∂gaussianMeasure m
    let Sinv : ℝ := ∑ k ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω k)⁻¹
    have h33 : ∀ i : Fin m,
        ∫ x in U, trialFunVal m hm hR (b i) x ^ 2 ∂gaussianMeasure m ≤
          (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * (A i + T i) := by
      intro i
      have hvar := neumannEigenvalue_mul_norm_sq_le_of_orthogonal hmono_seq hval heig_bilin
        (i.1 + 1) (trialGaussianH1 m hm hR Ω (b i)) (hb_orth i)
      rw [norm_value_trialGaussianH1_sq_eq, norm_gradient_trialGaussianH1_sq_eq,
        setIntegral_norm_sq_trialGradVal_eq m hm hR U (b i)] at hvar
      have hbi : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
      rw [hbi] at hvar
      exact (le_inv_mul_iff₀ (hμ_pos i)).2 hvar
    have h34 : I_G_U ≤ (∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * A i) +
        ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * T i := by
      have hsum_lhs : I_G_U =
          ∑ i : Fin m, ∫ x in U, trialFunVal m hm hR (b i) x ^ 2 ∂gaussianMeasure m := by
        dsimp only [I_G_U]
        rw [← integral_finsetSum Finset.univ
          fun i _ ↦ integrableOn_trialFunVal_sq m hm hR U (b i)]
        exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦
          (sum_trialFunVal_sq_eq m hm hR b x).symm
      rw [hsum_lhs, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [mul_add] using h33 i
    have h35_pt : ∀ i : Fin m, A i ≤ (1 / (m : ℝ)) * I_dG_B := by
      intro i
      have h1 := setIntegral_radialExtensionDeriv_sq_inner_le m hm hR Ω.isOpen.measurableSet (b i)
      have hbi : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
      rwa [hbi] at h1
    have h35_sum : ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * A i ≤
        ((1 / (m : ℝ)) * ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹) * I_dG_B := by
      calc
        ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * A i
          ≤ ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * ((1 / (m : ℝ)) * I_dG_B) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (h35_pt i) (inv_pos.2 (hμ_pos i)).le
        _ = ((1 / (m : ℝ)) * ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹) * I_dG_B := by
            rw [← Finset.sum_mul]
            ring
    have hI_dG_nn : 0 ≤ I_dG_B :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have h39_rad : ((1 / (m : ℝ)) * ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹) * I_dG_B ≤
        ((1 / ((m : ℝ) - 1)) * Sinv) * I_dG_B :=
      mul_le_mul_of_nonneg_right (inv_eigenvalue_avg_le hm2 hμ1_pos hmono) hI_dG_nn
    have h36 : ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * T i ≤ Sinv * I_Y_U :=
      tangential_sum_le_inv_sum_mul hm2 hR Ω b hμ1_pos hmono
    have h37 : I_Y_U ≤ I_Y_B := by
      have hant : AntitoneOn (fun r : ℝ ↦ radialDivExtension m hm hR r ^ 2) (Ici 0) := by
        intro r₁ hr₁ r₂ hr₂ hle
        exact pow_le_pow_left₀ (radialDivExtension_pos m hm hR hr₂).le
          (antitoneOn_radialDivExtension m hm hR hr₁ hr₂ hle) 2
      exact gaussian_symmetrization_antitone Ω.isOpen.measurableSet hR.le hvol.symm hant
        (integrableOn_radialDivExtension_sq m hm hR U)
    have hS_nn : 0 ≤ Sinv :=
      Finset.sum_nonneg fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact (inv_pos.2 (hμ1_pos.trans_le (hmono hk.1))).le
    have h38 : ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * T i ≤ Sinv * I_Y_B :=
      h36.trans (mul_le_mul_of_nonneg_left h37 hS_nn)
    have h310 : I_G_B ≤ I_G_U := by
      have hmon : MonotoneOn (fun r : ℝ ↦ radialExtension m hm hR r ^ 2) (Ici 0) := by
        intro r₁ hr₁ r₂ hr₂ hle
        exact pow_le_pow_left₀ (radialExtension_nonneg m hm hR hr₁)
          (monotoneOn_radialExtension m hm hR hr₁ hr₂ hle) 2
      exact gaussian_symmetrization_monotone Ω.isOpen.measurableSet hR.le hvol.symm hmon
        (integrableOn_radialExtension_sq m hm hR U)
    obtain ⟨hIG_pos, henergy_B⟩ := ball_radialExtension_energy_eq m hm hR
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hrhs_id : ((1 / ((m : ℝ) - 1)) * Sinv) * I_dG_B + Sinv * I_Y_B =
        (Sinv / ((m : ℝ) - 1)) * (neumannEigenvalue m B 1 * I_G_B) := by
      have h1 : ((1 / ((m : ℝ) - 1)) * Sinv) * I_dG_B + Sinv * I_Y_B =
          (Sinv / ((m : ℝ) - 1)) * (I_dG_B + ((m : ℝ) - 1) * I_Y_B) := by
        field_simp [hm1_pos.ne']
      rw [h1, henergy_B]
    have hchain : I_G_B ≤ (Sinv / ((m : ℝ) - 1)) * (neumannEigenvalue m B 1 * I_G_B) := by
      calc
        I_G_B ≤ I_G_U := h310
        _ ≤ (∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * A i) +
              ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * T i := h34
        _ ≤ ((1 / (m : ℝ)) * ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹) * I_dG_B +
              Sinv * I_Y_B := add_le_add h35_sum h38
        _ ≤ ((1 / ((m : ℝ) - 1)) * Sinv) * I_dG_B + Sinv * I_Y_B := by linarith [h39_rad]
        _ = (Sinv / ((m : ℝ) - 1)) * (neumannEigenvalue m B 1 * I_G_B) := hrhs_id
    have hμB_pos : 0 < neumannEigenvalue m B 1 := by
      have h1 := one_lt_neumannEigenvalue_ball hm hR
      linarith
    have hmain_ineq : ((m : ℝ) - 1) / neumannEigenvalue m B 1 ≤ Sinv := by
      have h1 : 1 ≤ (Sinv / ((m : ℝ) - 1)) * neumannEigenvalue m B 1 := by
        have hmul : 1 * I_G_B ≤ ((Sinv / ((m : ℝ) - 1)) * neumannEigenvalue m B 1) * I_G_B := by
          simpa only [one_mul, mul_assoc] using hchain
        exact le_of_mul_le_mul_right hmul hIG_pos
      rw [div_le_iff₀ hμB_pos]
      have h3 := mul_le_mul_of_nonneg_left h1 hm1_pos.le
      have hrew : ((m : ℝ) - 1) * ((Sinv / ((m : ℝ) - 1)) * neumannEigenvalue m B 1) =
          Sinv * neumannEigenvalue m B 1 := by
        field_simp [hm1_pos.ne']
      rwa [mul_one, hrew] at h3
    refine ⟨hmain_ineq, ⟨fun heq ↦ ?_, heq_of_ball⟩⟩
    have hrhs_eq : (Sinv / ((m : ℝ) - 1)) * (neumannEigenvalue m B 1 * I_G_B) = I_G_B := by
      have heq' : Sinv = ((m : ℝ) - 1) / neumannEigenvalue m B 1 := heq
      rw [heq']
      field_simp [hm1_pos.ne', hμB_pos.ne']
    have h35_eq : ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * A i =
        ((1 / (m : ℝ)) * ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹) * I_dG_B := by
      linarith [h310, h34, h35_sum, h38, h39_rad, hrhs_id, hrhs_eq]
    have hAi_eq : ∀ i : Fin m, A i = (1 / (m : ℝ)) * I_dG_B := by
      have hsum_zero : ∑ i : Fin m,
          (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * ((1 / (m : ℝ)) * I_dG_B - A i) = 0 := by
        have hrew : (∑ i : Fin m,
              (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * ((1 / (m : ℝ)) * I_dG_B - A i)) =
            ((1 / (m : ℝ)) * ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹) * I_dG_B -
              ∑ i : Fin m, (neumannEigenvalue m Ω (i.1 + 1))⁻¹ * A i := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        rw [hrew, h35_eq, sub_self]
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (inv_pos.2 (hμ_pos i)).le (sub_nonneg.2 (h35_pt i))).1 hsum_zero
      intro i
      have hi0 := (mul_eq_zero.1 (hall_zero i (Finset.mem_univ i))).resolve_left
        (inv_pos.2 (hμ_pos i)).ne'
      linarith
    have hsum_A : ∑ i : Fin m, A i = I_dG_B := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      simp_rw [hAi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    have hdiff0 := gaussianMeasure_ball_diff_eq_zero_of_orthonormalBasis_sum_eq m hm hR Ω b hsum_A
    exact eq_ball_of_gaussianMeasure_eq_of_diff_eq_zero hm hR Ω hLip hvol hdiff0

/-- **Unconditional harmonic-mean Neumann isoperimetric inequality on bounded Lipschitz domains**:
For any bounded connected origin-symmetric Lipschitz domain $\Omega \subset \mathbb{R}^m$
($1 \le m$) and the origin-centered ball $B_R$ ($R > 0$) with $\gamma_m(\Omega) = \gamma_m(B_R)$,
$$\sum_{i=1}^{m-1} \frac{1}{\mu_i(\Omega)} \ge \frac{m-1}{\mu_1(B_R)},$$
with equality if and only if $\Omega = B_R$. -/
theorem neumannEigenvalue_isoperimetric_gauss_of_isBounded {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    (hR : 0 < R) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (hvol : gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)) :
    ((m - 1 : ℝ) /
        neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 ≤
      ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹) ∧
    ((∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹ =
        (m - 1 : ℝ) /
          neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1) ↔
      (Ω : Set (EuclideanSpace ℝ (Fin m))) = ball (0 : EuclideanSpace ℝ (Fin m)) R) :=
  neumannEigenvalue_isoperimetric_gauss hm hR Ω hconn hLip hsymm
    (isCompactOperator_valueL_of_isBounded hm Ω hLip hb) hvol

end MainIsoperimetric

/-! ### 5. Chiacchio–Di Blasio Szegő–Weinberger Corollary and Strict-Inequality Witness -/

section CorollariesAndWitness

/-- **Gaussian Szegő–Weinberger corollary**:
under compact Gaussian Sobolev embedding, $\mu_1(\Omega) \le \mu_1(B_R)$ with equality if and only
if $\Omega = B_R$. -/
theorem neumannEigenvalue_one_le_ball {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (hK : IsCompactOperator (GaussianH1.valueL m Ω))
    (hvol : gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)) :
    neumannEigenvalue m Ω 1 ≤
        neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 ∧
      (neumannEigenvalue m Ω 1 =
          neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 ↔
        (Ω : Set (EuclideanSpace ℝ (Fin m))) = ball (0 : EuclideanSpace ℝ (Fin m)) R) := by
  let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 R, isOpen_ball⟩
  rcases eq_or_lt_of_le hm with rfl | hm2'
  · have hΩB : (Ω : Set (EuclideanSpace ℝ (Fin 1))) = ball 0 R :=
      eq_ball_dim_one hR Ω hconn hsymm hvol
    have hΩ_eq : Ω = B := Opens.ext hΩB
    rw [hΩ_eq]
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hm2 : 2 ≤ m := hm2'
    obtain ⟨hmain, heq_iff⟩ := neumannEigenvalue_isoperimetric_gauss hm hR Ω hconn hLip hsymm hK
      hvol
    have hΩ_pos : 0 < gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [hvol]
      exact gaussianMeasure_ball_pos m hR
    have hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty :=
      nonempty_iff_ne_empty.2 fun hempty ↦ by simp [hempty] at hΩ_pos
    have hμ1_pos : 0 < neumannEigenvalue m Ω 1 :=
      neumannEigenvalue_one_pos_of_isCompactOperator hm hne hconn hK
    have hμB_pos : 0 < neumannEigenvalue m B 1 := by
      have h1 := one_lt_neumannEigenvalue_ball hm hR
      linarith
    have hmono := neumannEigenvalue_mono hm hne hK
    have hsum_upper : ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹ ≤
        ((m : ℝ) - 1) / neumannEigenvalue m Ω 1 := by
      have h1 : ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω i)⁻¹ ≤
          ∑ _i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Ω 1)⁻¹ :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact inv_anti₀ hμ1_pos (hmono hi.1)
      rw [Finset.sum_const, Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega, nsmul_eq_mul,
        Nat.cast_sub hm, Nat.cast_one, ← div_eq_mul_inv] at h1
      exact h1
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hdiv_le : ((m : ℝ) - 1) / neumannEigenvalue m B 1 ≤
        ((m : ℝ) - 1) / neumannEigenvalue m Ω 1 := hmain.trans hsum_upper
    have hle : neumannEigenvalue m Ω 1 ≤ neumannEigenvalue m B 1 := by
      rw [div_le_div_iff₀ hμB_pos hμ1_pos] at hdiv_le
      exact le_of_mul_le_mul_left hdiv_le hm1_pos
    refine ⟨hle, ⟨fun heq1 ↦ ?_, fun hΩB ↦ by have hΩ_eq : Ω = B := Opens.ext hΩB; rw [hΩ_eq]⟩⟩
    apply heq_iff.1
    apply le_antisymm
    · rw [← heq1]
      exact hsum_upper
    · exact hmain

/-- **Unconditional Gaussian Szegő–Weinberger corollary on bounded Lipschitz domains**. -/
theorem neumannEigenvalue_one_le_ball_of_isBounded {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hsymm : ∀ x ∈ Ω, -x ∈ Ω)
    (hvol : gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R)) :
    neumannEigenvalue m Ω 1 ≤
        neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 ∧
      (neumannEigenvalue m Ω 1 =
          neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 ↔
        (Ω : Set (EuclideanSpace ℝ (Fin m))) = ball (0 : EuclideanSpace ℝ (Fin m)) R) :=
  neumannEigenvalue_one_le_ball hm hR Ω hconn hLip hsymm
    (isCompactOperator_valueL_of_isBounded hm Ω hLip hb) hvol

/-- The open unit hypercube $(-1, 1)^m \subset \mathbb{R}^m$. -/
def openUnitHypercube (m : ℕ) : Opens (EuclideanSpace ℝ (Fin m)) where
  carrier := {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i| < 1}
  is_open' := by
    have heq : {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, |x i| < 1} =
        ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ |x i|) ⁻¹' Iio 1 := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i))
        continuous_const

@[simp]
theorem mem_openUnitHypercube_iff {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ openUnitHypercube m ↔ ∀ i : Fin m, |x i| < 1 := by
  rfl

/-- **Non-ball strict-inequality witness**: for every dimension $m \ge 2$, the open unit hypercube
`Q = openUnitHypercube m` is a nonempty, bounded, connected, origin-symmetric Lipschitz domain in
$\mathbb{R}^m$ whose equal-Gaussian-volume ball $B_R$ satisfies the **strict** harmonic-mean
isoperimetric inequality
$$\sum_{i=1}^{m-1} \frac{1}{\mu_i(Q)} > \frac{m-1}{\mu_1(B_R)}.$$ -/
theorem exists_strict_isoperimetric_hypercube {m : ℕ} (hm2 : 2 ≤ m) :
    ∃ R : ℝ, 0 < R ∧
      IsPreconnected (openUnitHypercube m : Set (EuclideanSpace ℝ (Fin m))) ∧
      (openUnitHypercube m : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin (m - 1))) ∧
      Bornology.IsBounded (openUnitHypercube m : Set (EuclideanSpace ℝ (Fin m))) ∧
      (∀ x ∈ openUnitHypercube m, -x ∈ openUnitHypercube m) ∧
      gaussianMeasure m (openUnitHypercube m : Set (EuclideanSpace ℝ (Fin m))) =
        gaussianMeasure m (ball (0 : EuclideanSpace ℝ (Fin m)) R) ∧
      ((m - 1 : ℝ) /
          neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1 <
        ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m (openUnitHypercube m) i)⁻¹) := by
  have hm : 1 ≤ m := by omega
  let Q := openUnitHypercube m
  have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ Q := fun _ ↦ by simp
  have hQ_conv : Convex ℝ (Q : Set (EuclideanSpace ℝ (Fin m))) := by
    intro x hx y hy a b ha hb hab i
    change |a * x i + b * y i| < 1
    calc
      |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1
            simpa using hy i
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha')
              (mul_le_mul_of_nonneg_left (hy i).le hb)
      _ = 1 := by linarith
  have hQ_conn : IsPreconnected (Q : Set (EuclideanSpace ℝ (Fin m))) := hQ_conv.isPreconnected
  have hQ_lip : (Q : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))) :=
    hQ_conv.isLipschitzDomain_of_affineIsometryEquiv Q.isOpen
      (splitFirstCoordEquiv hm).toAffineIsometryEquiv
  have hQ_sub_ball : (Q : Set (EuclideanSpace ℝ (Fin m))) ⊆
      ball (0 : EuclideanSpace ℝ (Fin m)) ((m : ℝ) + 1) := by
    intro x hx
    rw [mem_ball_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ m := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin m, ‖x i‖ ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            nlinarith [hx i, abs_nonneg (x i)]
        _ = m := by simp
    have hmp1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hmp1.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hQ_bdd : Bornology.IsBounded (Q : Set (EuclideanSpace ℝ (Fin m))) :=
    isBounded_ball.subset hQ_sub_ball
  have hQ_symm : ∀ x ∈ Q, -x ∈ Q := fun x hx i ↦ by simpa only [PiLp.neg_apply, abs_neg] using hx i
  have hQ_lt_one : gaussianMeasure m (Q : Set (EuclideanSpace ℝ (Fin m))) < 1 :=
    (measure_mono hQ_sub_ball).trans_lt (gaussianMeasure_ball_lt_one hm ((m : ℝ) + 1))
  obtain ⟨R, ⟨hR_pos, hvol⟩, -⟩ :=
    existsUnique_ball_radius_gaussianMeasure_eq_of_nonempty hm (Ω := Q) ⟨0, h0_mem⟩ hQ_lt_one
  have hQ_ne_ball : (Q : Set (EuclideanSpace ℝ (Fin m))) ≠ ball 0 R := by
    intro heq
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by simpa [i0, i1] using congrArg Fin.val h
    rcases lt_or_ge 1 R with h1R | hR1
    · let e0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.basisFun (Fin m) ℝ i0
      have he0_ball : e0 ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R := by
        rw [mem_ball_zero_iff, (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal.1 i0]
        exact h1R
      rw [← heq] at he0_ball
      have habs := he0_ball i0
      simp [e0] at habs
    · let z : EuclideanSpace ℝ (Fin m) :=
        WithLp.toLp 2 (fun j : Fin m ↦ if j = i0 ∨ j = i1 then (3 / 4 : ℝ) * R else 0)
      have hzQ : z ∈ (Q : Set (EuclideanSpace ℝ (Fin m))) := by
        intro j
        change |if j = i0 ∨ j = i1 then (3 / 4 : ℝ) * R else 0| < 1
        split_ifs
        · rw [abs_of_pos (by linarith)]
          linarith
        · norm_num
      rw [heq, mem_ball_zero_iff] at hzQ
      have hz_sq_lt : ‖z‖ ^ 2 < R ^ 2 := sq_lt_sq.2 (by rwa [abs_of_nonneg (norm_nonneg z),
        abs_of_pos hR_pos])
      have hz_sq_ge : (9 / 8 : ℝ) * R ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsub : ({i0, i1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ sq_nonneg ‖z j‖
        rw [Finset.sum_pair hi01] at hpair
        have hz0 : ‖z i0‖ ^ 2 = (9 / 16 : ℝ) * R ^ 2 := by
          change ‖if i0 = i0 ∨ i0 = i1 then (3 / 4 : ℝ) * R else 0‖ ^ 2 = _
          simp only [true_or, ↓reduceIte, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        have hz1 : ‖z i1‖ ^ 2 = (9 / 16 : ℝ) * R ^ 2 := by
          change ‖if i1 = i0 ∨ i1 = i1 then (3 / 4 : ℝ) * R else 0‖ ^ 2 = _
          simp only [or_true, ↓reduceIte, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
        linarith
      nlinarith [sq_pos_of_pos hR_pos]
  obtain ⟨hle, heq_iff⟩ := neumannEigenvalue_isoperimetric_gauss_of_isBounded hm hR_pos Q
    hQ_conn hQ_lip hQ_bdd hQ_symm hvol.symm
  have hstrict : ((m - 1 : ℝ) /
      neumannEigenvalue m ⟨ball (0 : EuclideanSpace ℝ (Fin m)) R, isOpen_ball⟩ 1) <
      ∑ i ∈ Finset.Icc 1 (m - 1), (neumannEigenvalue m Q i)⁻¹ :=
    lt_of_le_of_ne hle fun h ↦ hQ_ne_ball (heq_iff.1 h.symm)
  exact ⟨R, hR_pos, hQ_conn, hQ_lip, hQ_bdd, hQ_symm, hvol.symm, hstrict⟩

end CorollariesAndWitness

end Papers.arxiv_2503_15813

end
