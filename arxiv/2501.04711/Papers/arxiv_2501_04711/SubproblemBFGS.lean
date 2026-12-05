module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debdas Ghosh, Anshika, Jen-Chih Yao, and
   Xiaopeng Zhao, "Quasi-Newton Method for Set Optimization Problems with Set-Valued Mapping Given
   by Finitely Many Vector-Valued Functions", arXiv:2501.04711, https://arxiv.org/abs/2501.04711.
   Original paper copyright (c) 2024 the author(s), licensed under CC-BY-4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_04711.PartitionVOP
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Convex.Strong

/-!
# Sections 3.2 & 4.1: BFGS Hessian Approximations, Subproblem `ξ_x`, and Properties of `Φ`

This module formalizes Section 3.2 (`Revision_Paper.tex`, lines 476–598) and Section 4.1
(`Revision_Paper.tex`, lines 608–698) of `arXiv:2501.04711`:

1. **Quadratic models and BFGS Hessian updates (`\eqref{bfgs_formula}`, Remark 3.1,
   `Revision_Paper.tex:478-498`)**: componentwise matrix tuples `HessianApprox n m`,
   scalar-along-`e` embeddings `scalarHessianApprox`, quadratic approximations `quadModel`, primal
   BFGS updates `vecBfgsUpdate` (via `Optimization.bfgsUpdate`), the quasi-Newton secant equation
   `vecBfgsUpdate_secant`, hereditary positive definiteness `posDef_vecBfgsUpdate`, and Remark 3.1
   (`curvature_pos_of_strongConvexOn`: strict curvature `0 < s_kᵀ y_k` for strongly convex maps).
2. **`K`-positive definiteness, strong convexity, and necessary optimality (Lemma 3.5, Remark 3.2,
   Proposition 3.9,
   `Revision_Paper.tex:501-588`)**: `IsKPosDef` (satisfied both by componentwise SPD matrices on
   `ℝ^m_+` and by `scalarHessianApprox e H` on any cone `K`), strong convexity of
   `u ↦ G_e(Df^{a_j}(x)[u] + (1/2) B^{a_j}(x)(u, u))` (`strongConvexOn_gerstewitz_quad`), unique
   attainment `∃! u` for `min_u ξ_x(a, u)` (`existsUnique_isMin_xiFunc`), attainment of `Φ(x)` on
   `P_x × ℝ^n`, and Proposition 3.9 (`eq_zero_of_isLocalWeakMinSOP_of_eq_phiFunc`).
3. **Semicontinuity, continuity, and quadratic gradient bounds for `Φ` (Propositions 4.1–4.2,
`Revision_Paper.tex:608-697`)**: unconditional lower
   semicontinuity `lowerSemicontinuousAt_phiFunc`, continuity at stationary points and locally
   constant partition points, and the sharp lower-curvature gradient-norm bound
   `abs_phiFunc_le_sq_norm_fderiv` (see `Counterexamples.lean` and `README.md` for the exact
   counterexamples to literal Propositions 4.1 and 4.2).
-/

@[expose] public section

open Filter Topology Matrix
open scoped Pointwise NNReal BigOperators

namespace Papers.arxiv_2501_04711

/-! ### Quadratic approximations, BFGS updates, Remark 3.1, and `K`-positive definiteness -/

section BFGSAndKPosDef

variable {n m p : ℕ}

/-- Coordinatewise `n × n` Hessian approximation tuple `(B^{i,1}, ..., B^{i,m})` for a vector map
`f^i : ℝ^n → ℝ^m` (`Revision_Paper.tex:155-156, 480-490`). -/
abbrev HessianApprox (n m : ℕ) : Type := Fin m → Matrix (Fin n) (Fin n) ℝ

/-- Quadratic form evaluation `uᵀ B u ∈ ℝ^m` with `ℓ`-th coordinate `uᵀ B^ℓ u`. -/
def quadEval (B : HessianApprox n m) (u : EuclidVec n) : EuclidVec m :=
  WithLp.toLp 2 (fun l : Fin m ↦ dotProduct u.ofLp (B l *ᵥ u.ofLp))

@[simp]
theorem quadEval_ofLp (B : HessianApprox n m) (u : EuclidVec n) (l : Fin m) :
    (quadEval B u).ofLp l = dotProduct u.ofLp (B l *ᵥ u.ofLp) := rfl

@[simp]
theorem quadEval_zero (B : HessianApprox n m) : quadEval B 0 = 0 := by
  ext l
  simp [quadEval]

theorem quadEval_smul (B : HessianApprox n m) (c : ℝ) (u : EuclidVec n) :
    quadEval B (c • u) = (c ^ 2) • quadEval B u := by
  ext l
  simp only [quadEval_ofLp, WithLp.ofLp_smul, Pi.smul_apply, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

theorem continuous_quadEval (B : HessianApprox n m) : Continuous (quadEval B) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
  have hc : Continuous (fun u : EuclidVec n ↦ u.ofLp) := PiLp.continuous_ofLp 2 _
  have hlin : Continuous (fun v : Fin n → ℝ ↦ B l *ᵥ v) :=
    (Matrix.mulVecLin (B l)).continuous_of_finiteDimensional
  exact Continuous.dotProduct hc (hlin.comp hc)

/-- Embedding a single `n × n` matrix `H ∈ ℝ^{n × n}` along the direction `e ∈ ℝ^m`, as initialized
in Algorithm 1 Step 2 (`Revision_Paper.tex:708`). -/
def scalarHessianApprox (e : EuclidVec m) (H : Matrix (Fin n) (Fin n) ℝ) : HessianApprox n m :=
  fun l ↦ e.ofLp l • H

theorem scalarHessianApprox_apply (e : EuclidVec m) (H : Matrix (Fin n) (Fin n) ℝ) (l : Fin m) :
    scalarHessianApprox e H l = e.ofLp l • H := rfl

@[simp]
theorem quadEval_scalarHessianApprox (e : EuclidVec m) (H : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclidVec n) :
    quadEval (scalarHessianApprox e H) u = (dotProduct u.ofLp (H *ᵥ u.ofLp)) • e := by
  ext l
  simp [quadEval, scalarHessianApprox, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Quadratic model `Q^i(x) = f^i(x_k) + Df^i(x_k)[x - x_k] + (1/2)(x - x_k)ᵀ B^i(x_k)(x - x_k)`
(`Revision_Paper.tex:480-483`). -/
noncomputable def quadModel (F : FiniteSetObj n m p) (i : Fin p) (x_k : EuclidVec n)
    (B : HessianApprox n m) (x : EuclidVec n) : EuclidVec m :=
  F.f i x_k + fderiv ℝ (F.f i) x_k (x - x_k) + (2⁻¹ : ℝ) • quadEval B (x - x_k)

/-- Componentwise primal BFGS update (`\eqref{bfgs_formula}`, `Revision_Paper.tex:487-490`):
updates each `n × n` component matrix `B^ℓ` using step `s_k` and gradient difference `y_k^ℓ`. -/
noncomputable def vecBfgsUpdate (B : HessianApprox n m) (s : EuclidVec n)
    (y : Fin m → Fin n → ℝ) : HessianApprox n m :=
  fun l ↦ Optimization.bfgsUpdate (B l) s.ofLp (y l)

theorem vecBfgsUpdate_apply (B : HessianApprox n m) (s : EuclidVec n)
    (y : Fin m → Fin n → ℝ) (l : Fin m) :
    vecBfgsUpdate B s y l = Optimization.bfgsUpdate (B l) s.ofLp (y l) := rfl

/-- **Quasi-Newton secant equation (`Revision_Paper.tex:484-489`)**:
`vecBfgsUpdate B s y` satisfies `(B^+)^ℓ s = y^ℓ` for every coordinate `ℓ ∈ [m]`. -/
theorem vecBfgsUpdate_secant {B : HessianApprox n m} {s : EuclidVec n} {y : Fin m → Fin n → ℝ}
    (hB : ∀ l, (B l).PosDef) (hs : s ≠ 0) (hy : ∀ l, 0 < dotProduct (y l) s.ofLp) (l : Fin m) :
    vecBfgsUpdate B s y l *ᵥ s.ofLp = y l := by
  have hs_ofLp : s.ofLp ≠ 0 := fun h0 ↦ hs ((WithLp.ofLp_injective 2) h0)
  have hquad : dotProduct s.ofLp (B l *ᵥ s.ofLp) ≠ 0 := by
    have hpos : 0 < dotProduct (star s.ofLp) (B l *ᵥ s.ofLp) :=
      (hB l).dotProduct_mulVec_pos hs_ofLp
    rw [star_trivial] at hpos
    exact hpos.ne'
  exact Optimization.bfgsUpdate_mulVec hquad (hy l).ne'

/-- **Hereditary positive definiteness of BFGS (`Revision_Paper.tex:490`)**:
If every `B^ℓ` is symmetric positive definite, `s ≠ 0`, and the curvature condition
`0 < sᵀ y^ℓ` holds, then every updated matrix `(B^+)^ℓ` remains symmetric positive definite. -/
theorem posDef_vecBfgsUpdate {B : HessianApprox n m} {s : EuclidVec n} {y : Fin m → Fin n → ℝ}
    (hB : ∀ l, (B l).PosDef) (hs : s ≠ 0) (hy : ∀ l, 0 < dotProduct (y l) s.ofLp) :
    ∀ l : Fin m, (vecBfgsUpdate B s y l).PosDef := by
  intro l
  have hs_ofLp : s.ofLp ≠ 0 := fun h0 ↦ hs ((WithLp.ofLp_injective 2) h0)
  exact Optimization.posDef_bfgsUpdate (hB l) hs_ofLp (hy l)

/-- **Remark 3.1 (`\label{remark_eigen_value_bigger_than_rho}`, `Revision_Paper.tex:494-496`)**:
If a differentiable scalar function `g : ℝ^n → ℝ` is `μ`-strongly convex (`0 < μ`), then for any
two distinct points `x_k ≠ x_{k+1}`, the BFGS curvature condition holds strictly:
`μ * ‖x_{k+1} - x_k‖^2 ≤ (Dg(x_{k+1}) - Dg(x_k))[x_{k+1} - x_k]`, hence strictly positive. -/
theorem curvature_pos_of_strongConvexOn {g : EuclidVec n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hdiff : Differentiable ℝ g) (hconv : StrongConvexOn Set.univ μ g)
    {x y : EuclidVec n} (hxy : x ≠ y) :
    0 < (fderiv ℝ g y - fderiv ℝ g x) (y - x) ∧
      μ * ‖y - x‖ ^ 2 ≤ (fderiv ℝ g y - fderiv ℝ g x) (y - x) := by
  have hsub : ∀ a b : EuclidVec n, fderiv ℝ g a (b - a) ≤ g b - g a - μ / 2 * ‖a - b‖ ^ 2 := by
    intro a b
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (a + t • (b - a)) - g a))
        (𝓝[>] 0) (𝓝 (fderiv ℝ g a (b - a))) := by
      simpa [smul_eq_mul] using tendsto_pos_slope_fderiv (hdiff a) (b - a)
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (g (a + t • (b - a)) - g a) ≤ g b - g a - (1 - t) * (μ / 2 * ‖a - b‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT ( zero_lt_one : (0 : ℝ) < 1 )] with t ⟨ht0, ht1⟩
      have hsc := hconv.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : 0 ≤ 1 - t) ht0.le
        (by ring)
      have hpt : (1 - t) • a + t • b = a + t • (b - a) := by module
      rw [hpt] at hsc
      simp only [smul_eq_mul] at hsc
      rw [inv_mul_le_iff₀ ht0]
      nlinarith
    have hlim_rhs : Tendsto (fun t : ℝ ↦ g b - g a - (1 - t) * (μ / 2 * ‖a - b‖ ^ 2))
        (𝓝[>] 0) (𝓝 (g b - g a - μ / 2 * ‖a - b‖ ^ 2)) := by
      have hc : Continuous (fun t : ℝ ↦ g b - g a - (1 - t) * (μ / 2 * ‖a - b‖ ^ 2)) := by
        fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hslope hlim_rhs hbound
  have h1 := hsub x y
  have h2 := hsub y x
  have hnorm_symm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
  rw [hnorm_symm] at h1
  have hlin : fderiv ℝ g y (x - y) = - fderiv ℝ g y (y - x) := by
    rw [← map_neg, neg_sub]
  rw [hlin] at h2
  have hcoerc : μ * ‖y - x‖ ^ 2 ≤ (fderiv ℝ g y - fderiv ℝ g x) (y - x) := by
    change μ * ‖y - x‖ ^ 2 ≤ fderiv ℝ g y (y - x) - fderiv ℝ g x (y - x)
    linarith
  have hpos_norm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  exact ⟨lt_of_lt_of_le (by positivity) hcoerc, hcoerc⟩

/-- Every symmetric positive definite `n × n` matrix `H` satisfies a uniform lower quadratic bound
`ρ * ‖u‖^2 ≤ uᵀ H u` on `EuclidVec n` with `0 < ρ`. -/
theorem exists_pos_mul_norm_sq_le_dotProduct_of_posDef {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : EuclidVec n, ρ * ‖u‖ ^ 2 ≤ dotProduct u.ofLp (H *ᵥ u.ofLp) := by
  let S : Set (EuclidVec n) := Metric.sphere (0 : EuclidVec n) 1
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmem : ‖u‖⁻¹ • u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      rw [hS] at hmem
      exact False.elim hmem
  · have hcont : ContinuousOn (fun u : EuclidVec n ↦ dotProduct u.ofLp (H *ᵥ u.ofLp)) S := by
      have hc : Continuous (fun u : EuclidVec n ↦ u.ofLp) := PiLp.continuous_ofLp 2 _
      have hlin : Continuous (fun v : Fin n → ℝ ↦ H *ᵥ v) :=
        (Matrix.mulVecLin H).continuous_of_finiteDimensional
      exact (Continuous.dotProduct hc (hlin.comp hc)).continuousOn
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : EuclidVec n) 1).exists_isMinOn hS hcont
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
      have h0' : u₀ = 0 := WithLp.ofLp_injective 2 h0
      rw [h0', norm_zero] at h1
      norm_num at h1
    have hpos : 0 < dotProduct u₀.ofLp (H *ᵥ u₀.ofLp) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_pos hu₀_ne
    refine ⟨dotProduct u₀.ofLp (H *ᵥ u₀.ofLp), hpos, fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hunit : ‖u‖⁻¹ • u ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      have hle : dotProduct u₀.ofLp (H *ᵥ u₀.ofLp) ≤
          dotProduct (‖u‖⁻¹ • u).ofLp (H *ᵥ (‖u‖⁻¹ • u).ofLp) := hmin hunit
      simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul] at hle
      have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hn
      have hmul := mul_le_mul_of_nonneg_right hle hsq.le
      calc
        dotProduct u₀.ofLp (H *ᵥ u₀.ofLp) * ‖u‖ ^ 2
          ≤ ‖u‖⁻¹ * (‖u‖⁻¹ * dotProduct u.ofLp (H *ᵥ u.ofLp)) * ‖u‖ ^ 2 := hmul
        _ = dotProduct u.ofLp (H *ᵥ u.ofLp) := by field_simp [hn.ne']

/-- **`K`-positive definiteness (`\eqref{strong_convexity_eq1}`, `Revision_Paper.tex:520-523`)**:
`B : HessianApprox n m` is symmetric in each coordinate and satisfies `uᵀ B u ⪰_K ρ ‖u‖^2 e` for
some `ρ > 0`. -/
def IsKPosDef (K : ProperCone ℝ (EuclidVec m)) (e : EuclidVec m) (B : HessianApprox n m) : Prop :=
  (∀ l : Fin m, (B l).IsSymm) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : EuclidVec n, ConeLe K ((ρ * ‖u‖ ^ 2) • e) (quadEval B u)

/-- Producer 1: For every proper cone `K`, `e ∈ K`, and SPD matrix `H ∈ ℝ^{n × n}`, the scalar
embedding `scalarHessianApprox e H` is `K`-positive definite (`IsKPosDef K e`). -/
theorem isKPosDef_scalarHessianApprox_of_posDef {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} (he : e ∈ K) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    IsKPosDef K e (scalarHessianApprox e H) := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_pos_mul_norm_sq_le_dotProduct_of_posDef hH
  refine ⟨fun l ↦ ?_, ρ, hρ, fun u ↦ ?_⟩
  · ext r c
    simp [scalarHessianApprox, hH.isHermitian.isSymm.apply]
  · rw [coneLe_iff, quadEval_scalarHessianApprox, ← sub_smul]
    exact K.smul_mem he (sub_nonneg.mpr (hbound u))

/-- Producer 2: On the standard nonnegative orthant `K = ℝ^m_+` with `e ∈ interior (ℝ^m_+)`, any
tuple of componentwise SPD matrices `B^1, ..., B^m` is `K`-positive definite. -/
theorem isKPosDef_nonnegOrthant_of_posDef [NeZero m]
    {e : EuclidVec m}
    (he : e ∈ interior (ProperCone.nonnegOrthant (Fin m) : Set (EuclidVec m)))
    {B : HessianApprox n m} (hB : ∀ l : Fin m, (B l).PosDef) :
    IsKPosDef (ProperCone.nonnegOrthant (Fin m)) e B := by
  rw [ProperCone.mem_interior_nonnegOrthant_iff] at he
  choose ρ hρ hbound using fun l : Fin m ↦ exists_pos_mul_norm_sq_le_dotProduct_of_posDef (hB l)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  let μ : ℝ := Finset.univ.inf' hne (fun l ↦ ρ l / e.ofLp l)
  have hμ : 0 < μ := by
    rw [Finset.lt_inf'_iff]
    intro l _
    exact div_pos (hρ l) (he l)
  refine ⟨fun l ↦ (hB l).isHermitian.isSymm, μ, hμ, fun u ↦ ?_⟩
  rw [coneLe_iff, ProperCone.mem_nonnegOrthant_iff]
  intro l
  have hle : μ ≤ ρ l / e.ofLp l := Finset.inf'_le _ (Finset.mem_univ l)
  have hmul : μ * e.ofLp l ≤ ρ l := (le_div_iff₀ (he l)).mp hle
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, quadEval_ofLp, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_nonneg]
  calc
    μ * ‖u‖ ^ 2 * e.ofLp l = (μ * e.ofLp l) * ‖u‖ ^ 2 := by ring
    _ ≤ ρ l * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖u‖)
    _ ≤ dotProduct u.ofLp (B l *ᵥ u.ofLp) := hbound l u

/-- Exact quadratic convex-combination identity for symmetric `HessianApprox`. -/
theorem quadEval_convex_comb {B : HessianApprox n m} (hSymm : ∀ l, (B l).IsSymm)
    {a b : ℝ} (hab : a + b = 1) (u₁ u₂ : EuclidVec n) :
    a • quadEval B u₁ + b • quadEval B u₂ - quadEval B (a • u₁ + b • u₂) =
      (a * b) • quadEval B (u₁ - u₂) := by
  ext l
  have hsym : dotProduct u₁.ofLp (B l *ᵥ u₂.ofLp) = dotProduct u₂.ofLp (B l *ᵥ u₁.ofLp) := by
    rw [dotProduct_comm, ← (hSymm l).dotProduct_mulVec_comm, dotProduct_comm]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, quadEval_ofLp,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_sub, mulVec_smul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

end BFGSAndKPosDef

/-! ### Lemma 3.5, `ξ_x`, `Φ`, existence/uniqueness, and Proposition 3.9 -/

section SubproblemAndOptimality

variable {n m p : ℕ}

/-- **Lemma 3.5 (`\label{g_is_strong_convex}`, `Revision_Paper.tex:503-536`)**:
For any linear map `L : ℝ^n →L[ℝ] ℝ^m` (in particular `Df^{a_j}(x)`) and `K`-positive definite
`B` with modulus `ρ > 0`, `g(u) = G_e(L u + (1/2) uᵀ B u)` is `ρ`-strongly convex on `ℝ^n`. -/
theorem strongConvexOn_gerstewitz_quad [NeZero m] {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    (L : EuclidVec n →L[ℝ] EuclidVec m) {B : HessianApprox n m}
    (hSymm : ∀ l, (B l).IsSymm) {ρ : ℝ}
    (hcoerc : ∀ u : EuclidVec n, ConeLe K ((ρ * ‖u‖ ^ 2) • e) (quadEval B u)) :
    StrongConvexOn Set.univ ρ
      (fun u : EuclidVec n ↦ K.gerstewitz e (L u + (2⁻¹ : ℝ) • quadEval B u)) := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  let h : EuclidVec n → EuclidVec m := fun u ↦ L u + (2⁻¹ : ℝ) • quadEval B u
  have hdiff_eq : a • h u₁ + b • h u₂ - h (a • u₁ + b • u₂) =
      (2⁻¹ * (a * b)) • quadEval B (u₁ - u₂) := by
    dsimp [h]
    have hL : a • L u₁ + b • L u₂ - L (a • u₁ + b • u₂) = 0 := by
      rw [map_add, map_smul, map_smul, sub_self]
    calc
      a • (L u₁ + (2⁻¹ : ℝ) • quadEval B u₁) + b • (L u₂ + (2⁻¹ : ℝ) • quadEval B u₂) -
          (L (a • u₁ + b • u₂) + (2⁻¹ : ℝ) • quadEval B (a • u₁ + b • u₂))
        = (a • L u₁ + b • L u₂ - L (a • u₁ + b • u₂)) + (2⁻¹ : ℝ) •
            (a • quadEval B u₁ + b • quadEval B u₂ - quadEval B (a • u₁ + b • u₂)) := by
          module
      _ = (2⁻¹ * (a * b)) • quadEval B (u₁ - u₂) := by
          rw [hL, zero_add, quadEval_convex_comb hSymm hab, smul_smul]
  have hcone : ConeLe K (h (a • u₁ + b • u₂))
      (a • h u₁ + b • h u₂ - (a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)) • e) := by
    rw [coneLe_iff]
    have h1 : quadEval B (u₁ - u₂) - (ρ * ‖u₁ - u₂‖ ^ 2) • e ∈ K := hcoerc (u₁ - u₂)
    have hnn : 0 ≤ 2⁻¹ * (a * b) := by positivity
    have h2 := K.smul_mem h1 hnn
    have hrew : (a • h u₁ + b • h u₂ - (a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)) • e) -
        h (a • u₁ + b • u₂) =
        (2⁻¹ * (a * b)) • (quadEval B (u₁ - u₂) - (ρ * ‖u₁ - u₂‖ ^ 2) • e) := by
      calc
        (a • h u₁ + b • h u₂ - (a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)) • e) - h (a • u₁ + b • u₂)
          = (a • h u₁ + b • h u₂ - h (a • u₁ + b • u₂)) -
              (a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)) • e := by abel
        _ = (2⁻¹ * (a * b)) • quadEval B (u₁ - u₂) -
              (a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)) • e := by rw [hdiff_eq]
        _ = (2⁻¹ * (a * b)) • (quadEval B (u₁ - u₂) - (ρ * ‖u₁ - u₂‖ ^ 2) • e) := by
              rw [smul_sub, smul_smul]
              congr 2
              ring
    rwa [hrew]
  dsimp only
  simp only [smul_eq_mul]
  calc
    K.gerstewitz e (h (a • u₁ + b • u₂))
      ≤ K.gerstewitz e (a • h u₁ + b • h u₂ - (a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)) • e) :=
        ProperCone.gerstewitz_mono htop he hcone
    _ = K.gerstewitz e (a • h u₁ + b • h u₂) - a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2) := by
        have h1 := ProperCone.gerstewitz_add_smul htop he (a • h u₁ + b • h u₂)
          (-(a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2)))
        simpa [sub_eq_add_neg, neg_smul] using h1
    _ ≤ a * K.gerstewitz e (h u₁) + b * K.gerstewitz e (h u₂) -
          a * b * (ρ / 2 * ‖u₁ - u₂‖ ^ 2) := by
        have hsubadd := ProperCone.gerstewitz_add_le htop he (a • h u₁) (b • h u₂)
        rw [ProperCone.gerstewitz_smul_of_nonneg htop he ha,
          ProperCone.gerstewitz_smul_of_nonneg htop he hb] at hsubadd
        linarith

theorem toFinset_nonempty_of_ne_nil {α : Type*} [DecidableEq α] {a : List α} (ha : a ≠ []) :
    a.toFinset.Nonempty := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil a ha
  exact ⟨i, List.mem_toFinset.mpr hi⟩

/-- **Equation `(6)` (`\label{g_function}`, `Revision_Paper.tex:555-557`)**:
Subproblem objective `ξ_x(a, u) = max_{j ∈ [|a|]} G_e(Df^{a_j}(x)[u] + (1/2) uᵀ B^{a_j} u)`. -/
noncomputable def xiFunc (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (e : EuclidVec m) (B : Fin p → HessianApprox n m) (x : EuclidVec n)
    (a : List (Fin p)) (u : EuclidVec n) : ℝ := by
  classical
  exact if h : a = [] then 0 else
    a.toFinset.sup' (toFinset_nonempty_of_ne_nil h)
      (fun i ↦ K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u))

theorem xiFunc_nil (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (e : EuclidVec m) (B : Fin p → HessianApprox n m) (x : EuclidVec n) (u : EuclidVec n) :
    xiFunc F K e B x [] u = 0 := by
  classical
  simp [xiFunc]

theorem xiFunc_eq_sup' {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {B : Fin p → HessianApprox n m} {x : EuclidVec n}
    {a : List (Fin p)} (ha : a ≠ []) (u : EuclidVec n) :
    xiFunc F K e B x a u =
      a.toFinset.sup' (toFinset_nonempty_of_ne_nil ha)
        (fun i ↦ K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u)) := by
  classical
  simp [xiFunc, ha]

theorem le_xiFunc_of_mem {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {B : Fin p → HessianApprox n m} {x : EuclidVec n}
    {a : List (Fin p)} {i : Fin p} (hi : i ∈ a) (u : EuclidVec n) :
    K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u) ≤
      xiFunc F K e B x a u := by
  classical
  have ha : a ≠ [] := List.ne_nil_of_mem hi
  rw [xiFunc_eq_sup' ha]
  exact Finset.le_sup'
    (fun j ↦ K.gerstewitz e (fderiv ℝ (F.f j) x u + (2⁻¹ : ℝ) • quadEval (B j) u))
    (List.mem_toFinset.mpr hi)

theorem xiFunc_le_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {B : Fin p → HessianApprox n m} {x : EuclidVec n}
    {a : List (Fin p)} (ha : a ≠ []) {u : EuclidVec n} {r : ℝ} :
    xiFunc F K e B x a u ≤ r ↔
      ∀ i ∈ a, K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u) ≤ r := by
  classical
  rw [xiFunc_eq_sup' ha, Finset.sup'_le_iff]
  simp only [List.mem_toFinset]

theorem xiFunc_lt_iff {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    {e : EuclidVec m} {B : Fin p → HessianApprox n m} {x : EuclidVec n}
    {a : List (Fin p)} (ha : a ≠ []) {u : EuclidVec n} {r : ℝ} :
    xiFunc F K e B x a u < r ↔
      ∀ i ∈ a, K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u) < r := by
  classical
  rw [xiFunc_eq_sup' ha, Finset.sup'_lt_iff]
  simp only [List.mem_toFinset]

theorem xiFunc_zero [NeZero m] {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    (B : Fin p → HessianApprox n m) (x : EuclidVec n) (a : List (Fin p)) :
    xiFunc F K e B x a 0 = 0 := by
  classical
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  by_cases ha : a = []
  · simp [xiFunc, ha]
  · rw [xiFunc_eq_sup' ha]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      simp [ProperCone.gerstewitz_zero htop he]
    · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil a ha
      have hle := Finset.le_sup'
        (fun j ↦ K.gerstewitz e (fderiv ℝ (F.f j) x 0 + (2⁻¹ : ℝ) • quadEval (B j) 0))
        (List.mem_toFinset.mpr hi)
      have hz : K.gerstewitz e (fderiv ℝ (F.f i) x 0 + (2⁻¹ : ℝ) • quadEval (B i) 0) = 0 := by
        simp [ProperCone.gerstewitz_zero htop he]
      exact hz ▸ hle

theorem continuous_xiFunc [NeZero m] {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)}
    (hK : K.IsSalient) {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    (B : Fin p → HessianApprox n m) (x : EuclidVec n) (a : List (Fin p)) :
    Continuous (xiFunc F K e B x a) := by
  classical
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  by_cases ha : a = []
  · subst ha
    have h0 : xiFunc F K e B x [] = fun _ ↦ 0 := by ext u; simp [xiFunc]
    rw [h0]
    exact continuous_const
  · have heq : xiFunc F K e B x a = fun u ↦
        a.toFinset.sup' (toFinset_nonempty_of_ne_nil ha)
          (fun i ↦ K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B i) u)) :=
      funext (xiFunc_eq_sup' ha)
    rw [heq]
    refine Continuous.finset_sup'_apply (toFinset_nonempty_of_ne_nil ha) fun i _ ↦ ?_
    exact (ProperCone.continuous_gerstewitz htop he).comp
      ((fderiv ℝ (F.f i) x).continuous.add ((continuous_quadEval (B i)).const_smul (2⁻¹ : ℝ)))

/-- Strong convexity of `u ↦ ξ_x(a, u)` when `a ≠ []` and every `B i` is `K`-positive definite
(`Revision_Paper.tex:568`). -/
theorem strongConvexOn_xiFunc [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    (x : EuclidVec n) {a : List (Fin p)} (ha : a ≠ []) :
    ∃ ρ > 0, StrongConvexOn Set.univ ρ (xiFunc F K e B x a) := by
  classical
  choose ρ hρ hcoerc using fun i : Fin p ↦ (hB i).2
  let ρ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρ_min : 0 < ρ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ i
  refine ⟨ρ_min, hρ_min, convex_univ, fun u₁ _ u₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  rw [xiFunc_le_iff ha]
  intro i hi
  have hle_ρ : ρ_min ≤ ρ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hcoerc_min : ∀ u : EuclidVec n, ConeLe K ((ρ_min * ‖u‖ ^ 2) • e) (quadEval (B i) u) := by
    intro u
    refine ConeLe.trans ?_ (hcoerc i u)
    rw [coneLe_iff, ← sub_smul]
    exact K.smul_mem (interior_subset he)
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hle_ρ (sq_nonneg ‖u‖)))
  have hsc := strongConvexOn_gerstewitz_quad hK he (fderiv ℝ (F.f i) x) (hB i).1 hcoerc_min
  have hpt := hsc.2 (Set.mem_univ u₁) (Set.mem_univ u₂) hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hpt ⊢
  have h₁ := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B) (x := x) hi u₁
  have h₂ := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B) (x := x) hi u₂
  linarith [mul_le_mul_of_nonneg_left h₁ hc₁, mul_le_mul_of_nonneg_left h₂ hc₂]

/-- **Existence and uniqueness (`∃!`) of the minimizer `u_{a,x}` of `ξ_x(a, ·)`
(`Revision_Paper.tex:568-571`)**:
For every nonempty `a : List (Fin p)`, `u ↦ ξ_x(a, u)` attains a unique global minimum on `ℝ^n`. -/
theorem existsUnique_isMin_xiFunc [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    (x : EuclidVec n) {a : List (Fin p)} (ha : a ≠ []) :
    ∃! uStar : EuclidVec n, ∀ u : EuclidVec n,
      xiFunc F K e B x a uStar ≤ xiFunc F K e B x a u := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, hLpos, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil a ha
  obtain ⟨ρ₀, hρ₀, hcoerc₀⟩ := (hB i₀).2
  have hlower : ∀ u : EuclidVec n,
      -(L : ℝ) * ‖fderiv ℝ (F.f i₀) x‖ * ‖u‖ + ρ₀ / 2 * ‖u‖ ^ 2 ≤ xiFunc F K e B x a u := by
    intro u
    have hle1 := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B) (x := x) hi₀ u
    have hle2 : K.gerstewitz e (fderiv ℝ (F.f i₀) x u + (ρ₀ / 2 * ‖u‖ ^ 2) • e) ≤
        K.gerstewitz e (fderiv ℝ (F.f i₀) x u + (2⁻¹ : ℝ) • quadEval (B i₀) u) := by
      refine ProperCone.gerstewitz_mono htop he ?_
      have hc := K.smul_mem (hcoerc₀ u) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [show (fderiv ℝ (F.f i₀) x u + (2⁻¹ : ℝ) • quadEval (B i₀) u) -
          (fderiv ℝ (F.f i₀) x u + (ρ₀ / 2 * ‖u‖ ^ 2) • e) =
          (2⁻¹ : ℝ) • (quadEval (B i₀) u - (ρ₀ * ‖u‖ ^ 2) • e) by module]
    rw [ProperCone.gerstewitz_add_smul htop he] at hle2
    have hlip_neg : -(L : ℝ) * ‖fderiv ℝ (F.f i₀) x‖ * ‖u‖ ≤
        K.gerstewitz e (fderiv ℝ (F.f i₀) x u) := by
      have hd := hLip.dist_le_mul 0 (fderiv ℝ (F.f i₀) x u)
      rw [ProperCone.gerstewitz_zero htop he, dist_zero_left, dist_zero_left,
        Real.norm_eq_abs] at hd
      have habs : -K.gerstewitz e (fderiv ℝ (F.f i₀) x u) ≤ (L : ℝ) * ‖fderiv ℝ (F.f i₀) x u‖ :=
        (neg_le_abs _).trans hd
      have h_op : (L : ℝ) * ‖fderiv ℝ (F.f i₀) x u‖ ≤
          (L : ℝ) * (‖fderiv ℝ (F.f i₀) x‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (F.f i₀) x).le_opNorm u) (NNReal.coe_nonneg L)
      linarith
    linarith
  let R : ℝ := 2 * (L : ℝ) * ‖fderiv ℝ (F.f i₀) x‖ / ρ₀ + 1
  have hR_pos : 0 < R := by positivity
  have h0_ball : (0 : EuclidVec n) ∈ Metric.closedBall (0 : EuclidVec n) R := by
    simp [hR_pos.le]
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    (isCompact_closedBall (0 : EuclidVec n) R).exists_isMinOn ⟨0, h0_ball⟩
      (continuous_xiFunc hK he B x a).continuousOn
  have huStar_le_zero : xiFunc F K e B x a uStar ≤ 0 := by
    simpa [xiFunc_zero hK he] using huStar_min h0_ball
  have hglobal : ∀ u : EuclidVec n, xiFunc F K e B x a uStar ≤ xiFunc F K e B x a u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : EuclidVec n) R
    · exact huStar_min hu
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
      have hpos_xi : 0 < xiFunc F K e B x a u := by
        have hl := hlower u
        have hgt : 2 * (L : ℝ) * ‖fderiv ℝ (F.f i₀) x‖ / ρ₀ < ‖u‖ := by linarith
        rw [div_lt_iff₀ hρ₀] at hgt
        have hpos_u : 0 < ‖u‖ := hR_pos.trans hu
        nlinarith [mul_lt_mul_of_pos_right hgt hpos_u]
      exact huStar_le_zero.trans hpos_xi.le
  obtain ⟨ρ_sc, hρ_sc, hsc⟩ := strongConvexOn_xiFunc (F := F) hK he hB x ha
  refine ⟨uStar, hglobal, fun u' hu' ↦ ?_⟩
  by_contra hne
  have hmid := hsc.2 (Set.mem_univ u') (Set.mem_univ uStar)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have heq_val : xiFunc F K e B x a u' = xiFunc F K e B x a uStar :=
    le_antisymm (hu' uStar) (hglobal u')
  have hnorm_pos : 0 < ‖u' - uStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hstrict : xiFunc F K e B x a ((2⁻¹ : ℝ) • u' + (2⁻¹ : ℝ) • uStar) <
      xiFunc F K e B x a uStar := by
    nlinarith [mul_pos hρ_sc hnorm_pos]
  exact (not_lt_of_ge (hglobal _)) hstrict

/-- **Equation `(10)` (`\label{phi_function}`, `Revision_Paper.tex:574`)**:
`Φ(x) = min_{(a, u) ∈ P_x × ℝ^n} ξ_x(a, u)`. -/
noncomputable def phiFunc (F : FiniteSetObj n m p) (K : ProperCone ℝ (EuclidVec m))
    (e : EuclidVec m) (B : Fin p → HessianApprox n m) (x : EuclidVec n) : ℝ := by
  classical
  exact if h : (partitionSet F K x).Nonempty then
    (partitionSet F K x).inf' h (fun a ↦ sInf (Set.range (xiFunc F K e B x a)))
  else 0

theorem phiFunc_eq_sInf_of_partitionSet_eq_singleton {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} {x : EuclidVec n} {a : List (Fin p)}
    (hpart : partitionSet F K x = {a}) (e : EuclidVec m) (B : Fin p → HessianApprox n m) :
    phiFunc F K e B x = sInf (Set.range (xiFunc F K e B x a)) := by
  unfold phiFunc
  rw [hpart]
  simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton]

/-- Attainment of `Φ(x) = min_{(a, u) ∈ P_x × ℝ^n} ξ_x(a, u)` (`Revision_Paper.tex:572-575`). -/
theorem exists_mem_partitionSet_eq_phiFunc [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i)) (x : EuclidVec n) :
    ∃ aBar ∈ partitionSet F K x, ∃ uBar : EuclidVec n,
      xiFunc F K e B x aBar uBar = phiFunc F K e B x ∧
        ∀ a ∈ partitionSet F K x, ∀ u : EuclidVec n,
          phiFunc F K e B x ≤ xiFunc F K e B x a u := by
  classical
  have hne : (partitionSet F K x).Nonempty := partitionSet_nonempty F K x
  have ha_ne : ∀ a ∈ partitionSet F K x, a ≠ [] := by
    intro a ha hnil
    have hlen := length_of_mem_partitionSet ha
    rw [hnil, List.length_nil] at hlen
    exact (minCard_pos hK x).ne hlen
  have hmin_a : ∀ a ∈ partitionSet F K x,
      ∃ u_a : EuclidVec n, xiFunc F K e B x a u_a = sInf (Set.range (xiFunc F K e B x a)) ∧
        ∀ u : EuclidVec n, sInf (Set.range (xiFunc F K e B x a)) ≤ xiFunc F K e B x a u := by
    intro a ha
    obtain ⟨u_a, hu_a⟩ := (existsUnique_isMin_xiFunc hK he hB x (ha_ne a ha)).exists
    have hbdd : BddBelow (Set.range (xiFunc F K e B x a)) :=
      ⟨xiFunc F K e B x a u_a, by rintro _ ⟨u, rfl⟩; exact hu_a u⟩
    have hcs : sInf (Set.range (xiFunc F K e B x a)) = xiFunc F K e B x a u_a :=
      le_antisymm (csInf_le hbdd ⟨u_a, rfl⟩)
        (le_csInf ⟨_, u_a, rfl⟩ (by rintro _ ⟨u, rfl⟩; exact hu_a u))
    exact ⟨u_a, hcs.symm, fun u ↦ hcs ▸ hu_a u⟩
  obtain ⟨aBar, haBar, hinf_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun a ↦ sInf (Set.range (xiFunc F K e B x a)))
  obtain ⟨uBar, huBar_eq, _⟩ := hmin_a aBar haBar
  refine ⟨aBar, haBar, uBar, ?_, fun a ha u ↦ ?_⟩
  · simp only [phiFunc, hne, ↓reduceDIte, ← hinf_eq, huBar_eq]
  · simp only [phiFunc, hne, ↓reduceDIte]
    exact (Finset.inf'_le _ ha).trans ((hmin_a a ha).choose_spec.2 u)

theorem phiFunc_le_xiFunc [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {x : EuclidVec n} {a : List (Fin p)} (ha : a ∈ partitionSet F K x) (u : EuclidVec n) :
    phiFunc F K e B x ≤ xiFunc F K e B x a u :=
  (exists_mem_partitionSet_eq_phiFunc hK he hB x).choose_spec.2.choose_spec.2 a ha u

theorem phiFunc_nonpos [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i)) (x : EuclidVec n) :
    phiFunc F K e B x ≤ 0 := by
  obtain ⟨a, ha⟩ := partitionSet_nonempty F K x
  simpa [xiFunc_zero hK he] using phiFunc_le_xiFunc hK he hB ha 0

/-- **Remark 3.2 & Equations `(5)`–`(11)` (`\label{psi_e_ge_0}`, `Revision_Paper.tex:540-580`)**:
At any stationary point `xBar` of `(SOP)`, `0 ≤ ξ_{xBar}(a, u)` for all `a ∈ P_{xBar}` and `u`,
`Φ(xBar) = 0`, and every `(aBar, uBar) ∈ P_{xBar} × ℝ^n` attaining `Φ(xBar)` has `uBar = 0`. -/
theorem phiFunc_eq_zero_and_u_eq_zero_of_isStationarySOP [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {xBar : EuclidVec n} (hstat : IsStationarySOP F K xBar) :
    phiFunc F K e B xBar = 0 ∧
      ∀ aBar ∈ partitionSet F K xBar, ∀ uBar : EuclidVec n,
        xiFunc F K e B xBar aBar uBar = phiFunc F K e B xBar → uBar = 0 := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  have hxi_pos : ∀ a ∈ partitionSet F K xBar, ∀ u : EuclidVec n,
      0 ≤ xiFunc F K e B xBar a u ∧ (u ≠ 0 → 0 < xiFunc F K e B xBar a u) := by
    intro a ha u
    obtain ⟨j, hj⟩ := (isStationarySOP_iff_gerstewitz hK he).mp hstat a ha u
    have hj' : 0 ≤ K.gerstewitz e (fderiv ℝ (F.f a[j.1]) xBar u) := hj
    obtain ⟨ρ, hρ, hcoerc⟩ := (hB a[j.1]).2
    have hmem : a[j.1] ∈ a := List.getElem_mem j.2
    have hle1 := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B) (x := xBar) hmem u
    have hle2 : K.gerstewitz e (fderiv ℝ (F.f a[j.1]) xBar u) + ρ / 2 * ‖u‖ ^ 2 ≤
        K.gerstewitz e (fderiv ℝ (F.f a[j.1]) xBar u + (2⁻¹ : ℝ) • quadEval (B a[j.1]) u) := by
      rw [← ProperCone.gerstewitz_add_smul htop he]
      refine ProperCone.gerstewitz_mono htop he ?_
      have hc := K.smul_mem (hcoerc u) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [show (fderiv ℝ (F.f a[j.1]) xBar u + (2⁻¹ : ℝ) • quadEval (B a[j.1]) u) -
          (fderiv ℝ (F.f a[j.1]) xBar u + (ρ / 2 * ‖u‖ ^ 2) • e) =
          (2⁻¹ : ℝ) • (quadEval (B a[j.1]) u - (ρ * ‖u‖ ^ 2) • e) by module]
    refine ⟨by nlinarith [sq_nonneg ‖u‖], fun hu0 ↦ ?_⟩
    have hn : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    nlinarith [mul_pos hρ hn]
  obtain ⟨a₀, ha₀, u₀, heq₀, _⟩ := exists_mem_partitionSet_eq_phiFunc hK he hB xBar
  have hphi0 : phiFunc F K e B xBar = 0 :=
    le_antisymm (phiFunc_nonpos hK he hB xBar) (heq₀ ▸ (hxi_pos a₀ ha₀ u₀).1)
  refine ⟨hphi0, fun aBar haBar uBar heq ↦ ?_⟩
  by_contra hu0
  have hpos := (hxi_pos aBar haBar uBar).2 hu0
  rw [heq, hphi0] at hpos
  exact lt_irrefl 0 hpos

/-- **Proposition 3.9 (`\label{prop_minimal}`, `Revision_Paper.tex:584-586`)**:
Necessary optimality condition for local (and hence global) weakly minimal points of `(SOP)`:
if `xBar` is locally weakly minimal and `(aBar, uBar) ∈ P_{xBar} × ℝ^n` satisfies
`Φ(xBar) = ξ_{xBar}(aBar, uBar)`, then `uBar = 0`. -/
theorem eq_zero_of_isLocalWeakMinSOP_of_eq_phiFunc [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {xBar : EuclidVec n} (hmin : IsLocalWeakMinSOP F K xBar)
    {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar) {uBar : EuclidVec n}
    (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar) :
    uBar = 0 :=
  (phiFunc_eq_zero_and_u_eq_zero_of_isStationarySOP hK he hB (hmin.isStationarySOP hK)).2
    aBar haBar uBar heq.symm

/-- Global weakly minimal specialization of Proposition 3.9 (`Revision_Paper.tex:584-586`). -/
theorem eq_zero_of_isWeakMinSOP_of_eq_phiFunc [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {xBar : EuclidVec n} (hmin : IsWeakMinSOP F K xBar)
    {aBar : List (Fin p)} (haBar : aBar ∈ partitionSet F K xBar) {uBar : EuclidVec n}
    (heq : phiFunc F K e B xBar = xiFunc F K e B xBar aBar uBar) :
    uBar = 0 :=
  eq_zero_of_isLocalWeakMinSOP_of_eq_phiFunc hK he hB hmin.isLocalWeakMinSOP haBar heq

end SubproblemAndOptimality

/-! ### Section 4.1: Semicontinuity, continuity, and quadratic gradient bounds for `Φ` -/

section PhiProperties

variable {n m p : ℕ}

/-- Unconditional fiber-covering lemma: near any `xBar ∈ ℝ^n`, every `a ∈ P_x` contains a
partition selector `aBar ∈ P_{xBar}` as a sub-collection of indices. -/
theorem eventually_exists_mem_partitionSet_subset {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient) (xBar : EuclidVec n) :
    ∀ᶠ x in 𝓝 xBar, ∀ a ∈ partitionSet F K x,
      ∃ aBar ∈ partitionSet F K xBar, aBar.toFinset ⊆ a.toFinset := by
  classical
  have hopen : ∀ r ∈ minValFinset F K xBar, ∀ i₀ ∈ activeFiberIdx F K xBar r,
      ∀ b : Fin p, b ∉ activeFiberIdx F K xBar r →
      ∀ᶠ x in 𝓝 xBar, F.f i₀ x - F.f b x ∉ (K : Set (EuclidVec m)) := by
    intro r hr i₀ hi₀ b hb
    rw [mem_minValFinset_iff] at hr
    have hi₀_eq : F.f i₀ xBar = r := (mem_activeFiberIdx_iff.mp hi₀).2
    have hne : F.f b xBar ≠ r := fun heq ↦
      hb (mem_activeFiberIdx_iff.mpr ⟨mem_activeMinIdx_iff.mpr (heq ▸ hr), heq⟩)
    have hnotK : F.f i₀ xBar - F.f b xBar ∉ (K : Set (EuclidVec m)) := by
      rw [hi₀_eq]
      exact fun hmem ↦ hne ((mem_coneMinSet_iff.mp hr).2 (F.f b xBar) ⟨b, rfl⟩ hmem)
    exact (K.isClosed.isOpen_compl.preimage ((F.continuous i₀).sub (F.continuous b))).mem_nhds
      hnotK
  have hev : ∀ᶠ x in 𝓝 xBar, ∀ r ∈ minValFinset F K xBar,
      ∀ i₀ ∈ activeFiberIdx F K xBar r, ∀ b : Fin p,
        b ∉ activeFiberIdx F K xBar r → F.f i₀ x - F.f b x ∉ (K : Set (EuclidVec m)) := by
    refine (Finset.eventually_all _).mpr fun r hr ↦ ?_
    refine (Finset.eventually_all _).mpr fun i₀ hi₀ ↦ ?_
    exact Filter.eventually_all.mpr fun b ↦
      Filter.eventually_imp_distrib_left.mpr fun hb ↦ hopen r hr i₀ hi₀ b hb
  filter_upwards [hev] with x hx a ha
  obtain ⟨_, _, _, hsurj_a⟩ := mem_partitionSet_iff.mp ha
  let rList : List (EuclidVec m) := (minValFinset F K xBar).toList
  have hrEnum : IsMinEnumeration F K xBar rList :=
    ⟨Finset.nodup_toList _, fun z ↦ by simp [rList]⟩
  have hex : ∀ z ∈ rList, ∃ b ∈ a, b ∈ activeFiberIdx F K xBar z := by
    intro z hzr
    have hz_min : z ∈ coneMinSet K (F.eval xBar) := (hrEnum.2 z).mp hzr
    obtain ⟨i₀, hi₀⟩ := activeFiberIdx_nonempty_of_mem hz_min
    obtain ⟨r_x, hr_x, hdom⟩ :=
      exists_mem_coneMinSet_coneLe_of_isCompact hK (F.eval_isCompact x) ⟨i₀, rfl⟩
    obtain ⟨b, hba, hfb⟩ := hsurj_a r_x hr_x
    rw [coneLe_iff, ← hfb] at hdom
    have hfib : b ∈ activeFiberIdx F K xBar z := by
      by_contra hb_not
      exact hx z (mem_minValFinset_iff.mpr hz_min) i₀ hi₀ b hb_not hdom
    exact ⟨b, hba, hfib⟩
  choose bIdx hb_mem hb_fib using hex
  let c : List (Fin p) := rList.attach.map (fun z ↦ bIdx z.1 z.2)
  have hfc : List.Forall₂ (fun i z ↦ i ∈ activeFiberIdx F K xBar z) c rList := by
    rw [List.forall₂_map_left_iff]
    have hsame : ∀ s : List {z // z ∈ rList},
        List.Forall₂ (fun z y ↦ bIdx z.1 z.2 ∈ activeFiberIdx F K xBar y)
          s (s.map Subtype.val) := by
      intro s
      induction s with
      | nil => exact List.Forall₂.nil
      | cons z tl ih => exact List.Forall₂.cons (hb_fib z.1 z.2) ih
    simpa [List.attach_map_subtype_val] using hsame rList.attach
  refine ⟨c.toFinset.sort (· ≤ ·), (bijOn_sort_forall₂_partitionSet hrEnum).mapsTo hfc, ?_⟩
  intro i hi
  rw [List.mem_toFinset] at hi ⊢
  rw [Finset.mem_sort, List.mem_toFinset] at hi
  simp only [c, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hi
  obtain ⟨z, hzr, rfl⟩ := hi
  exact hb_mem z hzr

/-- **Repaired Proposition 4.1a (Global Lower Semicontinuity of `Φ`,
`Revision_Paper.tex:611-665`)**:
For any continuous family `x ↦ B(x)` of `K`-positive definite Hessian approximations,
`x ↦ Φ(x)` is lower semicontinuous at **every** `xBar ∈ ℝ^n` (without regularity). -/
theorem lowerSemicontinuousAt_phiFunc [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : EuclidVec n → Fin p → HessianApprox n m}
    (hB_cont : ∀ i l, Continuous (fun x ↦ B x i l))
    (hB_pd : ∀ x i, IsKPosDef K e (B x i)) (xBar : EuclidVec n) :
    LowerSemicontinuousAt (fun x ↦ phiFunc F K e (B x) x) xBar := by
  classical
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨L, _, hLip⟩ := ProperCone.lipschitzWith_gerstewitz htop he
  intro γ hγ
  -- Step 1: Uniform quadratic Gerstewitz coercivity on `closedBall xBar 1 × sphere 0 1`.
  let W : Set (EuclidVec n) := Metric.closedBall xBar 1
  let S : Set (EuclidVec n) := Metric.sphere (0 : EuclidVec n) 1
  have hcoerc_unif : ∃ μ > 0, ∀ x ∈ W, ∀ i : Fin p, ∀ u : EuclidVec n,
      μ * ‖u‖ ^ 2 ≤ K.gerstewitz e (quadEval (B x i) u) := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨1, zero_lt_one, fun x _ i u ↦ ?_⟩
      rcases eq_or_ne u 0 with rfl | hu
      · simp [ProperCone.gerstewitz_zero htop he]
      · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hmem : ‖u‖⁻¹ • u ∈ S := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
            inv_mul_cancel₀ hn.ne']
        rw [hS] at hmem
        exact False.elim hmem
    · have hprod_comp : IsCompact (W ×ˢ S) :=
        (isCompact_closedBall xBar 1).prod (isCompact_sphere 0 1)
      have hprod_ne : (W ×ˢ S).Nonempty := ⟨(xBar, hS.some), by simp [W], hS.some_mem⟩
      have hex_i : ∀ i : Fin p, ∃ μ_i > 0, ∀ x ∈ W, ∀ u : EuclidVec n,
          μ_i * ‖u‖ ^ 2 ≤ K.gerstewitz e (quadEval (B x i) u) := by
        intro i
        have hq_cont : Continuous (fun xu : EuclidVec n × EuclidVec n ↦
            K.gerstewitz e (quadEval (B xu.1 i) xu.2)) := by
          refine (ProperCone.continuous_gerstewitz htop he).comp ?_
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
          have hu_c : Continuous (fun xu : EuclidVec n × EuclidVec n ↦ xu.2.ofLp) :=
            (PiLp.continuous_ofLp 2 _).comp continuous_snd
          have hmul_c :
              Continuous (fun xu : EuclidVec n × EuclidVec n ↦ B xu.1 i l *ᵥ xu.2.ofLp) :=
            Continuous.matrix_mulVec ((hB_cont i l).comp continuous_fst) hu_c
          exact Continuous.dotProduct hu_c hmul_c
        obtain ⟨⟨x₀, u₀⟩, hxu₀, hmin⟩ := hprod_comp.exists_isMinOn hprod_ne hq_cont.continuousOn
        obtain ⟨ρ₀, hρ₀, hcoerc₀⟩ := (hB_pd x₀ i).2
        have hnorm₁ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hxu₀.2
        have hpos₀ : 0 < K.gerstewitz e (quadEval (B x₀ i) u₀) := by
          have hm := ProperCone.gerstewitz_mono htop he (hcoerc₀ u₀)
          rw [hnorm₁, one_pow, mul_one, ProperCone.gerstewitz_smul_of_nonneg htop he hρ₀.le,
            show K.gerstewitz e e = 1 by
              simpa [ProperCone.gerstewitz_zero htop he] using
                ProperCone.gerstewitz_add_smul htop he 0 1] at hm
          linarith
        refine ⟨K.gerstewitz e (quadEval (B x₀ i) u₀), hpos₀, fun x hx u ↦ ?_⟩
        rcases eq_or_ne u 0 with rfl | hu
        · simp [ProperCone.gerstewitz_zero htop he]
        · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have hunit : ‖u‖⁻¹ • u ∈ S := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
              inv_mul_cancel₀ hn.ne']
          have hle : K.gerstewitz e (quadEval (B x₀ i) u₀) ≤
              K.gerstewitz e (quadEval (B x i) (‖u‖⁻¹ • u)) :=
            isMinOn_iff.mp hmin (x, ‖u‖⁻¹ • u) ⟨hx, hunit⟩
          have hc_nn : 0 ≤ ‖u‖⁻¹ ^ 2 := by positivity
          rw [quadEval_smul, ProperCone.gerstewitz_smul_of_nonneg htop he hc_nn] at hle
          have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hn
          have hm := mul_le_mul_of_nonneg_right hle hsq.le
          calc
            K.gerstewitz e (quadEval (B x₀ i) u₀) * ‖u‖ ^ 2
              ≤ ‖u‖⁻¹ ^ 2 * K.gerstewitz e (quadEval (B x i) u) * ‖u‖ ^ 2 := hm
            _ = K.gerstewitz e (quadEval (B x i) u) := by field_simp [hn.ne']
      choose μ_i hμ_pos hμ_le using hex_i
      let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty μ_i
      exact ⟨μ, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hμ_pos i, fun x hx i u ↦
        (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg ‖u‖)).trans
          (hμ_le i x hx u)⟩
  obtain ⟨μ, hμ, hμ_bound⟩ := hcoerc_unif
  -- Step 2: Uniform gradient norm bound `C` on `W = closedBall xBar 1`.
  have hC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ W, ∀ i : Fin p, ‖fderiv ℝ (F.f i) x‖ ≤ C := by
    have hex_C : ∀ i : Fin p, ∃ C_i : ℝ, ∀ x ∈ W, ‖fderiv ℝ (F.f i) x‖ ≤ C_i := by
      intro i
      obtain ⟨x_m, _, hmax⟩ := (isCompact_closedBall xBar 1).exists_isMaxOn
        ⟨xBar, by simp⟩ (F.continuous_fderiv i).norm.continuousOn
      exact ⟨‖fderiv ℝ (F.f i) x_m‖, fun x hx ↦ isMaxOn_iff.mp hmax x hx⟩
    choose C_i hC_i using hex_C
    let C : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty C_i)
    exact ⟨C, le_max_left _ _, fun x hx i ↦
      (hC_i i x hx).trans ((Finset.le_sup' C_i (Finset.mem_univ i)).trans (le_max_right _ _))⟩
  obtain ⟨C, hC_nn, hC⟩ := hC_bound
  let R : ℝ := 2 * (L : ℝ) * C / μ
  have hR_nn : 0 ≤ R := by positivity
  -- Step 3: Equicontinuity of `x ↦ Df^i(x) u + (1/2) quadEval (B x i) u` at `xBar` on `‖u‖ ≤ R`.
  let ε : ℝ := (phiFunc F K e (B xBar) xBar - γ) / 2
  have hε : 0 < ε := by
    dsimp only at hγ
    dsimp [ε]
    linarith
  have hev_close : ∀ i : Fin p, ∀ᶠ x in 𝓝 xBar, ∀ u ∈ Metric.closedBall (0 : EuclidVec n) R,
      |K.gerstewitz e (fderiv ℝ (F.f i) xBar u + (2⁻¹ : ℝ) • quadEval (B xBar i) u) -
        K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B x i) u)| ≤ ε := by
    intro i
    have hD_cont : ContinuousAt (fderiv ℝ (F.f i)) xBar := (F.continuous_fderiv i).continuousAt
    have hB_vec_cont : Continuous (fun x ↦ fun l : Fin m ↦ B x i l) :=
      continuous_pi fun l ↦ hB_cont i l
    let δ₁ : ℝ := ε / (2 * ((L : ℝ) + 1) * (R + 1))
    have hδ₁ : 0 < δ₁ := by positivity
    have hev₁ : ∀ᶠ x in 𝓝 xBar, ‖fderiv ℝ (F.f i) x - fderiv ℝ (F.f i) xBar‖ < δ₁ := by
      have h := hD_cont.tendsto (Metric.ball_mem_nhds _ hδ₁)
      filter_upwards [h] with x hx
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    -- Bound quadratic difference via matrix entry differences on `Fin m × Fin n × Fin n`.
    let δ₂ : ℝ := ε / (2 * ((L : ℝ) + 1) * (R ^ 2 + 1) * ((m : ℝ) + 1) * ((n : ℝ) ^ 2 + 1))
    have hδ₂ : 0 < δ₂ := by positivity
    have hev₂ : ∀ᶠ x in 𝓝 xBar, ∀ l : Fin m, ∀ r c : Fin n,
        |B x i l r c - B xBar i l r c| < δ₂ := by
      refine Filter.eventually_all.mpr fun l ↦ Filter.eventually_all.mpr fun r ↦
        Filter.eventually_all.mpr fun c ↦ ?_
      have hc_entry : ContinuousAt (fun x ↦ B x i l r c) xBar := by
        have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) :=
          (continuous_apply c).comp (continuous_apply r)
        exact (h1.comp (hB_cont i l)).continuousAt
      filter_upwards [hc_entry.tendsto (Metric.ball_mem_nhds _ hδ₂)] with x hx
      simpa [Metric.mem_ball, Real.dist_eq] using hx
    filter_upwards [hev₁, hev₂] with x hx₁ hx₂ u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hlip_diff := hLip.dist_le_mul
      (fderiv ℝ (F.f i) xBar u + (2⁻¹ : ℝ) • quadEval (B xBar i) u)
      (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B x i) u)
    rw [Real.dist_eq, dist_eq_norm] at hlip_diff
    have hnorm_D : ‖fderiv ℝ (F.f i) xBar u - fderiv ℝ (F.f i) x u‖ ≤ δ₁ * R := by
      rw [norm_sub_rev]
      calc
        ‖(fderiv ℝ (F.f i) x - fderiv ℝ (F.f i) xBar) u‖
          ≤ ‖fderiv ℝ (F.f i) x - fderiv ℝ (F.f i) xBar‖ * ‖u‖ :=
            (fderiv ℝ (F.f i) x - fderiv ℝ (F.f i) xBar).le_opNorm u
        _ ≤ δ₁ * R := mul_le_mul hx₁.le hu (norm_nonneg u) hδ₁.le
    have hnorm_Q : ‖(2⁻¹ : ℝ) • quadEval (B xBar i) u - (2⁻¹ : ℝ) • quadEval (B x i) u‖ ≤
        2⁻¹ * ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2))) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      -- `L²` norm in `EuclidVec m` is bounded by sum of coordinate absolute values.
      have hcoord : ∀ l : Fin m,
          |(quadEval (B xBar i) u - quadEval (B x i) u).ofLp l| ≤ (n : ℝ) ^ 2 * (δ₂ * R ^ 2) := by
        intro l
        simp only [WithLp.ofLp_sub, Pi.sub_apply, quadEval_ofLp]
        have hsum_eq : dotProduct u.ofLp (B xBar i l *ᵥ u.ofLp) -
            dotProduct u.ofLp (B x i l *ᵥ u.ofLp) =
            ∑ r : Fin n, ∑ c : Fin n,
              u.ofLp r * (B xBar i l r c - B x i l r c) * u.ofLp c := by
          simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          ring
        rw [hsum_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ r : Fin n, |∑ c : Fin n, u.ofLp r * (B xBar i l r c - B x i l r c) * u.ofLp c|
            ≤ ∑ r : Fin n, ∑ c : Fin n, δ₂ * R ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun c _ ↦ ?_
              rw [abs_mul, abs_mul, abs_sub_comm]
              have hr_le : |u.ofLp r| ≤ R := (PiLp.norm_apply_le u r).trans hu
              have hc_le : |u.ofLp c| ≤ R := (PiLp.norm_apply_le u c).trans hu
              have hent : |B x i l r c - B xBar i l r c| ≤ δ₂ := (hx₂ l r c).le
              calc
                |u.ofLp r| * |B x i l r c - B xBar i l r c| * |u.ofLp c|
                  ≤ R * δ₂ * R := mul_le_mul (mul_le_mul hr_le hent (abs_nonneg _) hR_nn) hc_le
                    (abs_nonneg _) (mul_nonneg hR_nn hδ₂.le)
                _ = δ₂ * R ^ 2 := by ring
          _ = (n : ℝ) ^ 2 * (δ₂ * R ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hsq_le : ‖quadEval (B xBar i) u - quadEval (B x i) u‖ ^ 2 ≤
          ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ l : Fin m, ‖(quadEval (B xBar i) u - quadEval (B x i) u).ofLp l‖ ^ 2
            ≤ ∑ _l : Fin m, ((n : ℝ) ^ 2 * (δ₂ * R ^ 2)) ^ 2 := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              rw [Real.norm_eq_abs]
              have hnn_l := abs_nonneg ((quadEval (B xBar i) u - quadEval (B x i) u).ofLp l)
              exact sq_le_sq' (by linarith [hcoord l]) (hcoord l)
          _ = (m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2))) ^ 2 := by
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
              nlinarith [sq_nonneg ((n : ℝ) ^ 2 * (δ₂ * R ^ 2))]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
    have htot : ‖(fderiv ℝ (F.f i) xBar u + (2⁻¹ : ℝ) • quadEval (B xBar i) u) -
        (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B x i) u)‖ ≤
        δ₁ * R + 2⁻¹ * ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2))) := by
      rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add hnorm_D hnorm_Q)
    have hL1 : (L : ℝ) * (δ₁ * R) ≤ ε / 2 := by
      dsimp [δ₁]
      have hden : 0 < 2 * ((L : ℝ) + 1) * (R + 1) := by positivity
      have hrew1 : (L : ℝ) * (ε / (2 * ((L : ℝ) + 1) * (R + 1)) * R) =
          ((L : ℝ) * R * ε) / (2 * ((L : ℝ) + 1) * (R + 1)) := by ring
      rw [hrew1, div_le_iff₀ hden]
      nlinarith [NNReal.coe_nonneg L, hR_nn, hε]
    have hL2 : (L : ℝ) * (2⁻¹ * ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2)))) ≤ ε / 2 := by
      dsimp [δ₂]
      have hden : 0 < 2 * ((L : ℝ) + 1) * (R ^ 2 + 1) * ((m : ℝ) + 1) * ((n : ℝ) ^ 2 + 1) := by
        positivity
      have hrew : (L : ℝ) * (2⁻¹ * ((m : ℝ) * ((n : ℝ) ^ 2 *
          (ε / (2 * ((L : ℝ) + 1) * (R ^ 2 + 1) * ((m : ℝ) + 1) * ((n : ℝ) ^ 2 + 1)) * R ^ 2)))) =
          (2⁻¹ * (L : ℝ) * (m : ℝ) * (n : ℝ) ^ 2 * R ^ 2 * ε) /
            (2 * ((L : ℝ) + 1) * (R ^ 2 + 1) * ((m : ℝ) + 1) * ((n : ℝ) ^ 2 + 1)) := by ring
      rw [hrew, div_le_iff₀ hden]
      have hfac : (L : ℝ) * (m : ℝ) * (n : ℝ) ^ 2 * R ^ 2 ≤
          ((L : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) ^ 2 + 1) * (R ^ 2 + 1) := by
        have h1 : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
        have h2 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
        have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 1 := by linarith
        have h4 : R ^ 2 ≤ R ^ 2 + 1 := by linarith
        have hm12 : (L : ℝ) * (m : ℝ) ≤ ((L : ℝ) + 1) * ((m : ℝ) + 1) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg m) (by positivity)
        have hm123 : (L : ℝ) * (m : ℝ) * (n : ℝ) ^ 2 ≤
            ((L : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) ^ 2 + 1) :=
          mul_le_mul hm12 h3 (sq_nonneg _) (by positivity)
        exact mul_le_mul hm123 h4 (sq_nonneg R) (by positivity)
      nlinarith
    calc
      |K.gerstewitz e (fderiv ℝ (F.f i) xBar u + (2⁻¹ : ℝ) • quadEval (B xBar i) u) -
          K.gerstewitz e (fderiv ℝ (F.f i) x u + (2⁻¹ : ℝ) • quadEval (B x i) u)|
        ≤ (L : ℝ) * (δ₁ * R + 2⁻¹ * ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2)))) :=
          hlip_diff.trans (mul_le_mul_of_nonneg_left htot (NNReal.coe_nonneg L))
      _ = (L : ℝ) * (δ₁ * R) + (L : ℝ) * (2⁻¹ * ((m : ℝ) * ((n : ℝ) ^ 2 * (δ₂ * R ^ 2)))) := by
          ring
      _ ≤ ε / 2 + ε / 2 := add_le_add hL1 hL2
      _ = ε := add_halves ε
  filter_upwards [Metric.closedBall_mem_nhds xBar zero_lt_one,
    eventually_exists_mem_partitionSet_subset hK xBar,
    Filter.eventually_all.mpr hev_close] with x hxW hx_part hx_eq
  obtain ⟨a_x, ha_x, u_x, heq_phi, _⟩ := exists_mem_partitionSet_eq_phiFunc hK he (hB_pd x) x
  -- Show `‖u_x‖ ≤ R`.
  have hu_x_bound : u_x ∈ Metric.closedBall (0 : EuclidVec n) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hphi_le : xiFunc F K e (B x) x a_x u_x ≤ 0 :=
      heq_phi.trans_le (phiFunc_nonpos hK he (hB_pd x) x)
    have ha_ne : a_x ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet ha_x
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK x).ne hlen
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil a_x ha_ne
    have hval_le :
        K.gerstewitz e (fderiv ℝ (F.f i₀) x u_x + (2⁻¹ : ℝ) • quadEval (B x i₀) u_x) ≤ 0 :=
      (le_xiFunc_of_mem (B := B x) (x := x) hi₀ u_x).trans hphi_le
    have hsub := ProperCone.gerstewitz_add_le htop he
      (fderiv ℝ (F.f i₀) x u_x + (2⁻¹ : ℝ) • quadEval (B x i₀) u_x) (-fderiv ℝ (F.f i₀) x u_x)
    have hcancel_add : fderiv ℝ (F.f i₀) x u_x + (2⁻¹ : ℝ) • quadEval (B x i₀) u_x +
        -fderiv ℝ (F.f i₀) x u_x = (2⁻¹ : ℝ) • quadEval (B x i₀) u_x := by abel
    have hhalf_nn : (0 : ℝ) ≤ 2⁻¹ := by norm_num
    rw [hcancel_add, ProperCone.gerstewitz_smul_of_nonneg htop he hhalf_nn] at hsub
    have hquad_ge := hμ_bound x hxW i₀ u_x
    have hneg_le : K.gerstewitz e (-fderiv ℝ (F.f i₀) x u_x) ≤ (L : ℝ) * C * ‖u_x‖ := by
      have hd := hLip.dist_le_mul (-fderiv ℝ (F.f i₀) x u_x) 0
      rw [ProperCone.gerstewitz_zero htop he, dist_zero_right, dist_zero_right, norm_neg] at hd
      have h1 : K.gerstewitz e (-fderiv ℝ (F.f i₀) x u_x) ≤ (L : ℝ) * ‖fderiv ℝ (F.f i₀) x u_x‖ :=
        (le_abs_self _).trans hd
      have h2 : ‖fderiv ℝ (F.f i₀) x u_x‖ ≤ C * ‖u_x‖ :=
        ((fderiv ℝ (F.f i₀) x).le_opNorm u_x).trans
          (mul_le_mul_of_nonneg_right (hC x hxW i₀) (norm_nonneg u_x))
      calc
        K.gerstewitz e (-fderiv ℝ (F.f i₀) x u_x) ≤ (L : ℝ) * (C * ‖u_x‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))
        _ = (L : ℝ) * C * ‖u_x‖ := by ring
    have hμ_sq : 2⁻¹ * (μ * ‖u_x‖ ^ 2) ≤ (L : ℝ) * C * ‖u_x‖ := by linarith
    rcases eq_or_ne u_x 0 with rfl | hu0
    · simp [hR_nn]
    · have hn : 0 < ‖u_x‖ := norm_pos_iff.mpr hu0
      rw [le_div_iff₀ hμ]
      nlinarith
  obtain ⟨aBar, haBar, hsub_fin⟩ := hx_part a_x ha_x
  have hphi_bar_le : phiFunc F K e (B xBar) xBar ≤ xiFunc F K e (B xBar) xBar aBar u_x :=
    phiFunc_le_xiFunc hK he (hB_pd xBar) haBar u_x
  have haBar_ne : aBar ≠ [] := by
    intro hnil
    have hlen := length_of_mem_partitionSet haBar
    rw [hnil, List.length_nil] at hlen
    exact (minCard_pos hK xBar).ne hlen
  have hxi_close : xiFunc F K e (B xBar) xBar aBar u_x ≤ xiFunc F K e (B x) x a_x u_x + ε := by
    rw [xiFunc_le_iff haBar_ne]
    intro i hi
    have hia_x : i ∈ a_x := List.mem_toFinset.mp (hsub_fin (List.mem_toFinset.mpr hi))
    have hle_x := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B x) (x := x) hia_x u_x
    have hdiff := (abs_le.mp (hx_eq i u_x hu_x_bound)).2
    linarith
  have hfinal : phiFunc F K e (B xBar) xBar - ε ≤ phiFunc F K e (B x) x := by
    linarith [heq_phi]
  dsimp [ε] at hfinal
  linarith

/-- **Repaired Proposition 4.1b (Continuity of `Φ` at Stationary Points)**:
At every stationary point `xBar` of `(SOP)`, `x ↦ Φ(x)` is continuous (`Φ(xBar) = 0` and
`Φ(x) ≤ 0` combine with lower semicontinuity). -/
theorem continuousAt_phiFunc_of_isStationarySOP [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : EuclidVec n → Fin p → HessianApprox n m}
    (hB_cont : ∀ i l, Continuous (fun x ↦ B x i l))
    (hB_pd : ∀ x i, IsKPosDef K e (B x i))
    {xBar : EuclidVec n} (hstat : IsStationarySOP F K xBar) :
    ContinuousAt (fun x ↦ phiFunc F K e (B x) x) xBar := by
  have h0 : phiFunc F K e (B xBar) xBar = 0 :=
    (phiFunc_eq_zero_and_u_eq_zero_of_isStationarySOP hK he (hB_pd xBar) hstat).1
  refine continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨lowerSemicontinuousAt_phiFunc hK he hB_cont hB_pd xBar, fun γ hγ ↦ ?_⟩
  dsimp only at hγ
  rw [h0] at hγ
  exact Filter.Eventually.of_forall fun x ↦ (phiFunc_nonpos hK he (hB_pd x) x).trans_lt hγ

/-- **Repaired Proposition 4.1c (Continuity of `Φ` under Locally Constant Partition Set)**:
Whenever `partitionSet F K x = partitionSet F K xBar` in a neighborhood of `xBar`, `x ↦ Φ(x)` is
continuous at `xBar`. -/
theorem continuousAt_phiFunc_of_eventuallyEq_partitionSet [NeZero m] [NeZero p]
    {F : FiniteSetObj n m p} {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {B : EuclidVec n → Fin p → HessianApprox n m}
    (hB_cont : ∀ i l, Continuous (fun x ↦ B x i l))
    (hB_pd : ∀ x i, IsKPosDef K e (B x i))
    {xBar : EuclidVec n}
    (hpart : ∀ᶠ x in 𝓝 xBar, partitionSet F K x = partitionSet F K xBar) :
    ContinuousAt (fun x ↦ phiFunc F K e (B x) x) xBar := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  refine continuousAt_iff_lower_upperSemicontinuousAt.mpr
    ⟨lowerSemicontinuousAt_phiFunc hK he hB_cont hB_pd xBar, fun γ hγ ↦ ?_⟩
  obtain ⟨aBar, haBar, uBar, heqBar, _⟩ :=
    exists_mem_partitionSet_eq_phiFunc hK he (hB_pd xBar) xBar
  have hcont_x : Continuous (fun x ↦ xiFunc F K e (B x) x aBar uBar) := by
    classical
    have ha_ne : aBar ≠ [] := by
      intro hnil
      have hlen := length_of_mem_partitionSet haBar
      rw [hnil, List.length_nil] at hlen
      exact (minCard_pos hK xBar).ne hlen
    simp_rw [xiFunc_eq_sup' ha_ne]
    refine Continuous.finset_sup'_apply (toFinset_nonempty_of_ne_nil ha_ne) fun i _ ↦ ?_
    refine (ProperCone.continuous_gerstewitz htop he).comp ?_
    have hD : Continuous (fun x ↦ fderiv ℝ (F.f i) x uBar) :=
      (ContinuousLinearMap.apply ℝ (EuclidVec m) uBar).continuous.comp (F.continuous_fderiv i)
    have hQ : Continuous (fun x ↦ quadEval (B x i) uBar) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
      have hmul : Continuous (fun x ↦ B x i l *ᵥ uBar.ofLp) :=
        Continuous.matrix_mulVec (hB_cont i l) continuous_const
      exact Continuous.dotProduct continuous_const hmul
    exact hD.add (hQ.const_smul (2⁻¹ : ℝ))
  have hev_lt : ∀ᶠ x in 𝓝 xBar, xiFunc F K e (B x) x aBar uBar < γ :=
    hcont_x.continuousAt.eventually (gt_mem_nhds (heqBar.trans_lt hγ))
  filter_upwards [hpart, hev_lt] with x hpx hlt
  have haBar_x : aBar ∈ partitionSet F K x := hpx.symm ▸ haBar
  exact (phiFunc_le_xiFunc hK he (hB_pd x) haBar_x uBar).trans_lt hlt

/-- **Repaired Proposition 4.2 (`\label{bounded}`, `Revision_Paper.tex:670-696`)**:
Suppose `B^i(x)` has uniform `K`-coercivity modulus `p_min > 0` (`uᵀ B^i(x) u ⪰_K p_min ‖u‖^2 e`)
and `L` is a Lipschitz constant of `G_e`. Then for every `a ∈ P_x` and every simplex weight
`λ : Fin a.length → ℝ` (`0 ≤ λ_j`, `∑_j λ_j = 1`),
`|min_{u ∈ ℝ^n} ξ_x(a, u)| ≤ (L^2 / (2 p_min)) * ‖∑_j λ_j Df^{a_j}(x)‖^2`,
and at any minimizing selector `aBar ∈ P_x` for `Φ(x)`,
`|Φ(x)| ≤ (L^2 / (2 p_min)) * ‖∑_j λ_j Df^{aBar_j}(x)‖^2`. -/
theorem abs_phiFunc_le_sq_norm_fderiv [NeZero m] [NeZero p] {F : FiniteSetObj n m p}
    {K : ProperCone ℝ (EuclidVec m)} (hK : K.IsSalient)
    {e : EuclidVec m} (he : e ∈ interior (K : Set (EuclidVec m)))
    {L : ℝ≥0} (hLip : LipschitzWith L (K.gerstewitz e))
    {B : Fin p → HessianApprox n m} (hB : ∀ i, IsKPosDef K e (B i))
    {p_min : ℝ} (hp_min : 0 < p_min)
    (hcoerc : ∀ i : Fin p, ∀ u : EuclidVec n, ConeLe K ((p_min * ‖u‖ ^ 2) • e) (quadEval (B i) u))
    (x : EuclidVec n) :
    ∃ aBar ∈ partitionSet F K x,
      ∀ (lam : Fin aBar.length → ℝ), (∀ j, 0 ≤ lam j) → (∑ j, lam j = 1) →
        |phiFunc F K e B x| ≤ (L : ℝ) ^ 2 / (2 * p_min) *
          ‖∑ j : Fin aBar.length, lam j • fderiv ℝ (F.f aBar[j]) x‖ ^ 2 := by
  have htop : K ≠ ⊤ := ProperCone.ne_top_of_isSalient hK
  obtain ⟨v₀, hv₀, _⟩ := exists_mem_dualSlice_gerstewitz hK he 0
  have hv₀_norm : ‖v₀‖ ≤ (L : ℝ) := norm_le_of_mem_dualSlice hK he hLip hv₀
  obtain ⟨aBar, haBar, uBar, heq, _⟩ := exists_mem_partitionSet_eq_phiFunc hK he hB x
  refine ⟨aBar, haBar, fun lam hlam_nn hlam_sum ↦ ?_⟩
  have hphi_np : phiFunc F K e B x ≤ 0 := phiFunc_nonpos hK he hB x
  rw [abs_of_nonpos hphi_np]
  let A : EuclidVec n →L[ℝ] EuclidVec m := ∑ j : Fin aBar.length, lam j • fderiv ℝ (F.f aBar[j]) x
  have hlower_j : ∀ j : Fin aBar.length,
      inner ℝ (fderiv ℝ (F.f aBar[j]) x uBar) v₀ + p_min / 2 * ‖uBar‖ ^ 2 ≤
        xiFunc F K e B x aBar uBar := by
    intro j
    have hmem : aBar[j.1] ∈ aBar := List.getElem_mem j.2
    have h1 := le_xiFunc_of_mem (F := F) (K := K) (e := e) (B := B) (x := x) hmem uBar
    have h2 : K.gerstewitz e (fderiv ℝ (F.f aBar[j.1]) x uBar) + p_min / 2 * ‖uBar‖ ^ 2 ≤
        K.gerstewitz e
          (fderiv ℝ (F.f aBar[j.1]) x uBar + (2⁻¹ : ℝ) • quadEval (B aBar[j.1]) uBar) := by
      rw [← ProperCone.gerstewitz_add_smul htop he]
      refine ProperCone.gerstewitz_mono htop he ?_
      have hc := K.smul_mem (hcoerc aBar[j.1] uBar) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      rwa [show (fderiv ℝ (F.f aBar[j.1]) x uBar + (2⁻¹ : ℝ) • quadEval (B aBar[j.1]) uBar) -
          (fderiv ℝ (F.f aBar[j.1]) x uBar + (p_min / 2 * ‖uBar‖ ^ 2) • e) =
          (2⁻¹ : ℝ) • (quadEval (B aBar[j.1]) uBar - (p_min * ‖uBar‖ ^ 2) • e) by module]
    have h3 := inner_le_gerstewitz_of_mem_dualSlice hK he hv₀ (fderiv ℝ (F.f aBar[j.1]) x uBar)
    have h3' : inner ℝ (fderiv ℝ (F.f aBar[j]) x uBar) v₀ ≤
        K.gerstewitz e (fderiv ℝ (F.f aBar[j.1]) x uBar) := h3
    linarith
  have hsum_le : ∑ j : Fin aBar.length,
      lam j * (inner ℝ (fderiv ℝ (F.f aBar[j]) x uBar) v₀ + p_min / 2 * ‖uBar‖ ^ 2) ≤
      ∑ j : Fin aBar.length, lam j * xiFunc F K e B x aBar uBar :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hlower_j j) (hlam_nn j)
  have hrhs_eq : ∑ j : Fin aBar.length, lam j * xiFunc F K e B x aBar uBar =
      phiFunc F K e B x := by
    rw [← Finset.sum_mul, hlam_sum, one_mul, heq]
  have hlhs_eq : ∑ j : Fin aBar.length,
      lam j * (inner ℝ (fderiv ℝ (F.f aBar[j]) x uBar) v₀ + p_min / 2 * ‖uBar‖ ^ 2) =
      inner ℝ (A uBar) v₀ + p_min / 2 * ‖uBar‖ ^ 2 := by
    have hA_app : A uBar = ∑ j : Fin aBar.length, lam j • fderiv ℝ (F.f aBar[j]) x uBar := by
      simp [A]
    rw [hA_app, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hlam_sum, one_mul]
  have hinner_ge : -(L : ℝ) * ‖A‖ * ‖uBar‖ ≤ inner ℝ (A uBar) v₀ := by
    have hcauchy : -‖A uBar‖ * ‖v₀‖ ≤ inner ℝ (A uBar) v₀ := by
      have h := (abs_le.mp (abs_real_inner_le_norm (A uBar) v₀)).1
      linarith
    have hAv : ‖A uBar‖ * ‖v₀‖ ≤ (L : ℝ) * ‖A‖ * ‖uBar‖ := by
      calc
        ‖A uBar‖ * ‖v₀‖ ≤ (‖A‖ * ‖uBar‖) * (L : ℝ) :=
          mul_le_mul (A.le_opNorm uBar) hv₀_norm (norm_nonneg v₀) (by positivity)
        _ = (L : ℝ) * ‖A‖ * ‖uBar‖ := by ring
    linarith
  have hquad_ineq : -(L : ℝ) * ‖A‖ * ‖uBar‖ + p_min / 2 * ‖uBar‖ ^ 2 ≤ phiFunc F K e B x := by
    linarith [hsum_le, hrhs_eq, hlhs_eq]
  have hsq : 0 ≤ (p_min * ‖uBar‖ - (L : ℝ) * ‖A‖) ^ 2 := sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p_min)]
  -- Rearrange: `(-phiFunc) * (2 * p_min) ≤ L^2 * ‖A‖^2`.
  have hmul := mul_le_mul_of_nonneg_right (neg_le_neg hquad_ineq) (by positivity : 0 ≤ 2 * p_min)
  have halg : -(-(L : ℝ) * ‖A‖ * ‖uBar‖ + p_min / 2 * ‖uBar‖ ^ 2) * (2 * p_min) =
      (L : ℝ) ^ 2 * ‖A‖ ^ 2 - (p_min * ‖uBar‖ - (L : ℝ) * ‖A‖) ^ 2 := by ring
  rw [halg] at hmul
  have hrhs_rew : (L : ℝ) ^ 2 * ‖A‖ ^ 2 =
      (L : ℝ) ^ 2 * ‖∑ j, lam j • fderiv ℝ (F.f aBar[j]) x‖ ^ 2 := rfl
  nlinarith

end PhiProperties

end Papers.arxiv_2501_04711
