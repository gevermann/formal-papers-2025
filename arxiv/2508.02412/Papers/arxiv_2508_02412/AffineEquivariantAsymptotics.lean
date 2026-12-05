module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.AffineEquivariance
public import Papers.arxiv_2508_02412.GaussianContiguity
public import Papers.arxiv_2508_02412.MethodOfMomentsJointLimit
public import Papers.arxiv_2508_02412.TobiCore

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Covariance of Affine Equivariant Estimators and Whitening Linearization Shortcut

This module formalizes Theorems 2 and 3 (`\label{theo:form_of_the_limiting_cov}` and
`\label{theo:shortcut}`) of Una Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear
discrimination using skewness*, `arXiv:2508.02412v1`:

1. **Universal limiting covariance structure**:
   `limiting_cov_form_of_affineEquivariant` shows that every measurable sample affine equivariant
   estimator admitting a $\sqrt{n}$-Gaussian limit ($B > 0$) has normalized asymptotic covariance
   matrix $C (\tau / \|\boldsymbol{\theta}\|^2) \mathbf{Q}_{\boldsymbol{\theta}}
   \boldsymbol{\Sigma}^{-1} \mathbf{Q}_{\boldsymbol{\theta}}$ for a strictly positive scalar
   $C > 0$, and `limiting_cov_const_invariant_of_same_tau` proves that for $p \ge 2$ the scalar $C$
   depends on $(\boldsymbol{\mu}_1, \boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ solely through $\tau$.
2. **Whitening linearization shortcut**:
   `whitening_shortcut_asymptotic_var` and `whitening_shortcut_asymptotic_var_vec` express $C > 0$
   as the asymptotic variance of $-(1 + \sqrt{1 + \beta\tau})^{-1}(\mathbf{m}/\|\mathbf{m}\|
   \otimes \mathbf{t})^\top \sqrt{n}\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2) +
   \sqrt{1 + \beta\tau}\,\mathbf{t}^\top \hat{\mathbf{r}}$ for any unit $\mathbf{t} \perp
   \mathbf{m}$, requiring unit length of $\hat{\mathbf{u}}$ only almost surely on the whitened
   mixture sample and deriving $H = ((1 + \beta\tau)^{1/2}\|\mathbf{m}\|)^{-1} > 0$ automatically.

## Source correspondence

Formalizes Section 3 (`\label{theo:form_of_the_limiting_cov}`, `lines
158–186`) and Appendix A (`lines 1166–1238`) of `main.tex`
(`arXiv:2508.02412v1`).

## Formalization Notes

* **Erratum #4 (`\label{theo:form_of_the_limiting_cov}`, `main.tex` lines 158–163, and
  `\label{lem:auxiliary_1}`, `main.tex` lines 1108–1117)**: `\label{theo:form_of_the_limiting_cov}`
  and `\label{lem:auxiliary_1}` assume $B \ne 0$ for
  $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - B\mathbf{m}) \rightsquigarrow
  \mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda}_z)$, whereas $B > 0$ is required for
  $\hat{\boldsymbol{\theta}} / \|\hat{\boldsymbol{\theta}}\|$ to converge to
  $+\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$ rather than
  $-\boldsymbol{\theta}/\|\boldsymbol{\theta}\|$. Here `limiting_cov_form_of_affineEquivariant` uses
  `0 < H`, while `ErrataAndWitnesses.lean` establishes both the explicit counterexample for
  $B < 0$ and the signed general-$B \ne 0$ repair.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Elementwise Matrix.Norms.Frobenius
  MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Gaussian Limit Uniqueness & Universal Limiting Covariance -/

section LimitingCovForm

private lemma toEuclideanLin_ofLp_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_mul_apply {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  have h := congr_fun (Matrix.mulVec_mulVec v.ofLp A B) i
  simpa only [toEuclideanLin_ofLp_eq] using h.symm

private lemma toEuclideanLin_one_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_eq_dotProduct_ofLp {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_left {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp, toEuclideanLin_ofLp_eq,
    toEuclideanLin_ofLp_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_transpose]

private lemma norm_orthogonal_toEuclideanLin_eq {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hOtO, toEuclideanLin_one_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two centered multivariate Gaussians with positive-semidefinite covariance matrices that are
both limits in distribution of the same sequence have identical covariance matrices. -/
theorem tendstoInDistribution_multivariateGaussian_unique_cov {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    {Λ₁ Λ₂ : Matrix (Fin p) (Fin p) ℝ} (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (h1 : TendstoInDistribution X atTop id P (multivariateGaussian 0 Λ₁))
    (h2 : TendstoInDistribution X atTop id P (multivariateGaussian 0 Λ₂)) :
    Λ₁ = Λ₂ := by
  have hquad : ∀ u : EuclideanSpace ℝ (Fin p),
      u.ofLp ⬝ᵥ Λ₁.mulVec u.ofLp = u.ofLp ⬝ᵥ Λ₂.mulVec u.ofLp := by
    intro u
    have h1u := ((tendstoInDistribution_multivariateGaussian_iff hΛ₁ h1.forall_aemeasurable
      (HasLaw.id (μ := multivariateGaussian 0 Λ₁))).mp h1 u).tendsto
    have h2u := ((tendstoInDistribution_multivariateGaussian_iff hΛ₂ h2.forall_aemeasurable
      (HasLaw.id (μ := multivariateGaussian 0 Λ₂))).mp h2 u).tendsto
    have hpm := tendsto_nhds_unique h1u h2u
    have hmeas := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ)) hpm
    have hvar := congrArg (fun ν : Measure ℝ ↦ Var[id; ν]) hmeas
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, variance_id_gaussianReal,
      NNReal.coe_mk] using hvar
  have hsymm₁ : Λ₁ᵀ = Λ₁ := Matrix.isHermitian_iff_isSymm.mp hΛ₁.isHermitian
  have hsymm₂ : Λ₂ᵀ = Λ₂ := Matrix.isHermitian_iff_isSymm.mp hΛ₂.isHermitian
  ext i j
  let ei : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin p → ℝ)
  let ej : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin p → ℝ)
  have hqi := hquad ei
  have hqj := hquad ej
  have hqij := hquad (ei + ej)
  have heval (M : Matrix (Fin p) (Fin p) ℝ) (u : EuclideanSpace ℝ (Fin p)) :
      u.ofLp ⬝ᵥ M.mulVec u.ofLp = ∑ a : Fin p, ∑ b : Fin p, u a * M a b * u b := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [heval Λ₁ ei, heval Λ₂ ei] at hqi
  rw [heval Λ₁ ej, heval Λ₂ ej] at hqj
  rw [heval Λ₁ (ei + ej), heval Λ₂ (ei + ej)] at hqij
  have hdiag (M : Matrix (Fin p) (Fin p) ℝ) (r : Fin p) :
      (∑ a : Fin p, ∑ b : Fin p,
        (WithLp.toLp 2 (Pi.single r (1 : ℝ) : Fin p → ℝ)) a * M a b *
        (WithLp.toLp 2 (Pi.single r (1 : ℝ) : Fin p → ℝ)) b) = M r r := by
    simp [Pi.single_apply]
  have hsum_ij (M : Matrix (Fin p) (Fin p) ℝ) (hM : Mᵀ = M) :
      (∑ a : Fin p, ∑ b : Fin p, (ei + ej) a * M a b * (ei + ej) b) =
        M i i + M j j + 2 * M i j := by
    have h1 : ∀ a b : Fin p, (ei + ej) a * M a b * (ei + ej) b =
        ei a * M a b * ei b + ej a * M a b * ej b +
          ei a * M a b * ej b + ej a * M a b * ei b := fun a b ↦ by
      simp only [PiLp.add_apply]; ring
    have hdiag_i : (∑ a : Fin p, ∑ b : Fin p, ei a * M a b * ei b) = M i i := hdiag M i
    have hdiag_j : (∑ a : Fin p, ∑ b : Fin p, ej a * M a b * ej b) = M j j := hdiag M j
    have hji : M j i = M i j := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun hM i) j
    have hcross1 : (∑ a : Fin p, ∑ b : Fin p, ei a * M a b * ej b) = M i j := by
      simp [ei, ej, Pi.single_apply]
    have hcross2 : (∑ a : Fin p, ∑ b : Fin p, ej a * M a b * ei b) = M j i := by
      simp [ei, ej, Pi.single_apply]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [hdiag_i, hdiag_j, hcross1, hcross2, hji]; ring
  rw [hdiag Λ₁ i, hdiag Λ₂ i] at hqi
  rw [hdiag Λ₁ j, hdiag Λ₂ j] at hqj
  rw [hsum_ij Λ₁ hsymm₁, hsum_ij Λ₂ hsymm₂, hqi, hqj] at hqij
  linarith

/-- Orthogonal stabilizer invariance of the centered standardized mixture sample:
if `O ∈ O(p)` fixes `m`, then `(O z_k)` has the same i.i.d. law as `(z_k)`. -/
theorem IsIIDGaussianLocationMixture.map_orthogonal_stabilizer {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α₁ α₂ : ℝ}
    {m : EuclideanSpace ℝ (Fin p)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hOm : O *ᵥ m.ofLp = m.ofLp) :
    IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1
      (fun k ω ↦ O.toEuclideanLin (z k ω)) := by
  obtain ⟨hz_indep, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  have hOm_lin : O.toEuclideanLin m = m := by
    ext i; change (O *ᵥ m.ofLp) i = m.ofLp i; rw [hOm]
  have hOOt : O * 1 * Oᵀ = 1 := by
    rw [Matrix.mul_one]; exact (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO
  let L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun v ↦ O.toEuclideanLin v
  have hmeas : Measurable L := by fun_prop
  rw [isIIDGaussianLocationMixture_iff]
  refine ⟨hz_indep.comp (fun _ ↦ L) (fun _ ↦ hmeas), fun k ↦ ?_⟩
  refine ⟨hmeas.comp_aemeasurable (hz_law k).aemeasurable, ?_⟩
  change P.map (L ∘ z k) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable (hz_law k).aemeasurable,
    (hz_law k).map_eq]
  have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m)
    Matrix.PosSemidef.one O 0
  simpa only [L, add_zero, map_smul, hOm_lin, hOOt] using h0

/-- Any two i.i.d. sequences with the same Gaussian location mixture law induce identical
joint pushforward measures on `Fin n → EuclideanSpace ℝ (Fin p)`. -/
theorem IsIIDGaussianLocationMixture.map_fin_eq {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {z₁ z₂ : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz₁ : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S z₁)
    (hz₂ : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S z₂) (n : ℕ) :
    P.map (fun ω (i : Fin n) ↦ z₁ i.1 ω) = P.map (fun ω (i : Fin n) ↦ z₂ i.1 ω) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  have : IsProbabilityMeasure μ_mix :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  have hpi (z : ℕ → Ω → EuclideanSpace ℝ (Fin p))
      (hz : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S z) :
      P.map (fun ω (i : Fin n) ↦ z i.1 ω) = Measure.pi (fun _ : Fin n ↦ μ_mix) := by
    obtain ⟨hz_indep, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
    have haemeas : AEMeasurable (fun ω (i : Fin n) ↦ z i.1 ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable haemeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω (i : Fin n) ↦ z i.1 ω) ⁻¹' Set.univ.pi s =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (z i.1) ⁻¹' s i := by
      ext ω; simp
    rw [hpre]
    have hind : iIndepFun (fun i : Fin n ↦ z i.1) P := hz_indep.precomp Fin.val_injective
    rw [hind.measure_inter_preimage_eq_mul Finset.univ fun i _ ↦ hs i]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply_of_aemeasurable (hz_law i.1).aemeasurable (hs i), (hz_law i.1).map_eq]
  rw [hpi z₁ hz₁, hpi z₂ hz₂]

private lemma exists_unit_orth_of_two_le {p : ℕ} (hp : 2 ≤ p)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    ∃ t : EuclideanSpace ℝ (Fin p), ‖t‖ = 1 ∧ ⟪m, t⟫ = 0 := by
  have hex : ∃ i₀ : Fin p, m i₀ ≠ 0 := by
    by_contra! hall
    exact hm (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  let i₁ : Fin p := ⟨(i₀.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
  have hi₁_ne : i₁ ≠ i₀ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp only [i₁] at hval
    have hmod : (i₀.1 + 1) % p = if i₀.1 + 1 < p then i₀.1 + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq_p : i₀.1 + 1 = p := by omega
        rw [heq_p, Nat.mod_self]
    rw [hmod] at hval
    split_ifs at hval <;> omega
  let v : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 ((Pi.single i₁ (m i₀) : Fin p → ℝ) - (Pi.single i₀ (m i₁) : Fin p → ℝ))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hv1 := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x i₁) h0
    simp [v, hi₁_ne, hi₀] at hv1
  have hmv : ⟪m, v⟫ = 0 := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · rw [inner_smul_right, hmv, mul_zero]

private lemma orthComplProjMatrix_eq_zero_of_le_one {p : ℕ} (hp : p ≤ 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    orthComplProjMatrix m = 0 := by
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  ext i j
  have hij : i = j := by omega
  subst hij
  have hm_i : m i ^ 2 = ‖m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · rw [Real.norm_eq_abs, sq_abs]
    · intro b _ hb; exact False.elim (hb (by omega))
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp only [orthComplProjMatrix_def, lineProjMatrix_def, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ↓reduceIte, Matrix.zero_apply]
  have h1 : (‖m‖ ^ 2)⁻¹ * (m i * m i) = 1 := by
    rw [← sq, hm_i, inv_mul_cancel₀ (pow_ne_zero 2 hm_norm)]
  linarith

private lemma posDefInvSqrt_ne_zero_ae {p : ℕ} {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (posDefInvSqrt S).toEuclideanLin h ≠ 0 := fun h0 ↦ hh <| WithLp.ofLp_injective 2 <| by
  have hmul : posDefInvSqrt S *ᵥ h.ofLp = 0 := congrArg WithLp.ofLp h0
  rw [← Matrix.one_mulVec h.ofLp, ← hS.covSqrt_mul_posDefInvSqrt, ← Matrix.mulVec_mulVec, hmul,
    Matrix.mulVec_zero]; rfl

private lemma norm_sq_posDefInvSqrt_ae {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ‖(posDefInvSqrt S).toEuclideanLin h‖ ^ 2 = mahalanobisTau h S := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hS.isSymm_posDefInvSqrt.eq,
    ← toEuclideanLin_mul_apply, hS.posDefInvSqrt_mul_self,
    mahalanobisTau_eq_inner_discriminantDir, discriminantDir_def]

/-- **Universal limiting covariance structure of affine equivariant estimators
(`\label{theo:form_of_the_limiting_cov}`, `main.tex` lines 158–163)**:
for any sample affine equivariant estimator $\hat{\boldsymbol{\theta}}$ admitting a
$\sqrt{n}$-Gaussian limit $\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - H\mathbf{m})
\rightsquigarrow \mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda}_z)$ ($H > 0$, see Erratum #4) on
the standardized mixture $\mathbf{z}_i \sim \alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{m},
\mathbf{I}_p) + \alpha_2 \mathcal{N}_p(\alpha_1 \mathbf{m}, \mathbf{I}_p)$, there exists
$C > 0$ such that on the general mixture $\mathbf{x}_i = \boldsymbol{\Sigma}^{1/2}\mathbf{z}_i +
(\alpha_1\boldsymbol{\mu}_1 + \alpha_2\boldsymbol{\mu}_2)$,
$$\sqrt{n}\left(\frac{\hat{\boldsymbol{\theta}}(\mathbf{x}_i)}
  {\|\hat{\boldsymbol{\theta}}(\mathbf{x}_i)\|} -
  \frac{\boldsymbol{\theta}}{\|\boldsymbol{\theta}\|}\right)
  \rightsquigarrow \mathcal{N}_p\left(\mathbf{0},
    C \frac{\tau}{\|\boldsymbol{\theta}\|^2}
    \mathbf{Q}_{\boldsymbol{\theta}} \boldsymbol{\Sigma}^{-1}
    \mathbf{Q}_{\boldsymbol{\theta}}\right).$$
Moreover, for any unit vector $\mathbf{t} \perp \mathbf{m}$, the standardized normalized
estimator satisfies $\sqrt{n}\mathbf{t}^\top(\hat{\boldsymbol{\theta}}(\mathbf{z}_i)/
\|\hat{\boldsymbol{\theta}}(\mathbf{z}_i)\| - \mathbf{m}/\|\mathbf{m}\|)
\rightsquigarrow \mathcal{N}(0, C)$. -/
theorem limiting_cov_form_of_affineEquivariant {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hθhat_meas : ∀ n, Measurable (θhat n))
    (hae : ∀ n, IsSampleAffineEquivariant (θhat n))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂
      (-α₂ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)))
      (α₁ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))) 1 z)
    {H : ℝ} (hH : 0 < H)
    {Λ_z : Matrix (Fin p) (Fin p) ℝ} (hΛ_z : Λ_z.PosSemidef)
    (hlim_z : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (θhat n (fun i : Fin n ↦ z i.1 ω) - H • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z)) :
    let h := μ₂ - μ₁
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂)
    ∃ C : ℝ, 0 < C ∧
      (∀ t : EuclideanSpace ℝ (Fin p), ‖t‖ = 1 → ⟪m, t⟫ = 0 →
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ ⟪t, Real.sqrt n •
            (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
              ‖m‖⁻¹ • m)⟫)
          atTop id (fun _ : ℕ ↦ P) (gaussianReal 0 (Real.toNNReal C))) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ X i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ X i.1 ω) -
            ‖θ‖⁻¹ • θ))
        atTop id (fun _ : ℕ ↦ P)
        (multivariateGaussian 0
          ((C * (τ / ‖θ‖ ^ 2)) •
            (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  obtain ⟨hz_indep, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  set h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
  set τ : ℝ := mahalanobisTau h S
  set θ : EuclideanSpace ℝ (Fin p) := discriminantDir h S
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun k ω ↦ (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂)
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := posDefInvSqrt_ne_zero_ae hh hS
  have hθ : θ ≠ 0 := discriminantDir_ne_zero hh hS
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hθ_norm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have hm_sq : ‖m‖ ^ 2 = τ := norm_sq_posDefInvSqrt_ae h hS
  have hsample_meas (n : ℕ) : AEMeasurable (fun ω (i : Fin n) ↦ z i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable
  have hθz_meas (n : ℕ) : AEMeasurable (fun ω ↦ θhat n (fun i : Fin n ↦ z i.1 ω)) P :=
    (hθhat_meas n).comp_aemeasurable (hsample_meas n)
  set D : Matrix (Fin p) (Fin p) ℝ := (H * ‖m‖)⁻¹ • orthComplProjMatrix m
  set Sigma_u : Matrix (Fin p) (Fin p) ℝ := D * Λ_z * Dᵀ
  have hSigma_u_psd : Sigma_u.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
      change (D * Λ_z * Dᵀ)ᵀ = D * Λ_z * Dᵀ
      rw [transpose_mul, transpose_mul, transpose_transpose,
        (Matrix.isHermitian_iff_isSymm.mp hΛ_z.isHermitian).eq, Matrix.mul_assoc]), fun x ↦ ?_⟩
    dsimp only [Sigma_u]
    have h1 : x ⬝ᵥ ((D * Λ_z * Dᵀ) *ᵥ x) = (Dᵀ *ᵥ x) ⬝ᵥ (Λ_z *ᵥ (Dᵀ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [star_trivial, h1]
    exact hΛ_z.dotProduct_mulVec_nonneg (Dᵀ *ᵥ x)
  have hSigma_u_symm : Sigma_u.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigma_u_psd.isHermitian
  have hu_gauss : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) - ‖m‖⁻¹ • m))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Sigma_u) :=
    norm_inv_smul_tendstoInDistribution_of_smul_sub hθz_meas hm hH hΛ_z hlim_z
  let w : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)), inv_mul_cancel₀ hm_norm]
  have hSigma_u_inv : ∀ O ∈ Matrix.orthogonalGroup (Fin p) ℝ,
      O *ᵥ w.ofLp = w.ofLp → Sigma_u = O * Sigma_u * Oᵀ := by
    intro O hO hOw
    have hOm : O *ᵥ m.ofLp = m.ofLp := by
      have hm_eq : m.ofLp = ‖m‖ • w.ofLp := by
        ext i; change m.ofLp i = ‖m‖ * (‖m‖⁻¹ * m.ofLp i)
        field_simp [hm_norm]
      rw [hm_eq, Matrix.mulVec_smul, hOw]
    have hOm_lin : O.toEuclideanLin m = m := by
      ext i; change (O *ᵥ m.ofLp) i = m.ofLp i; rw [hOm]
    have hz' := hz.map_orthogonal_stabilizer hO hOm
    obtain ⟨_, hz'_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz'
    have hO_unit : IsUnit O := (Matrix.isUnit_iff_isUnit_det O).mpr
      (IsUnit.of_mul_eq_one (Oᵀ.det) (by
        rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO, Matrix.det_one]))
    have hOt_unit : IsUnit Oᵀ := (Matrix.isUnit_iff_isUnit_det Oᵀ).mpr
      (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det O).mp hO_unit)
    have hOt_inv : (Oᵀ)⁻¹ = O :=
      inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO)
    have hae_O (n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin p)) :
        θhat n (fun i ↦ O.toEuclideanLin (y i)) = O.toEuclideanLin (θhat n y) := by
      have h0 := hae n y Oᵀ hOt_unit 0
      simpa only [transpose_transpose, add_zero, hOt_inv] using h0
    let U : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
      fun n y ↦ Real.sqrt n • (‖θhat n y‖⁻¹ • θhat n y - ‖m‖⁻¹ • m)
    have hU_meas (n : ℕ) : Measurable (U n) := by
      have hn : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦ ‖θhat n y‖⁻¹ • θhat n y) :=
        ((continuous_norm.measurable.comp (hθhat_meas n)).inv).smul (hθhat_meas n)
      exact (hn.sub measurable_const).const_smul (Real.sqrt n)
    have hU_orth (n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin p)) :
        U n (fun i ↦ O.toEuclideanLin (y i)) = O.toEuclideanLin (U n y) := by
      dsimp only [U]
      rw [hae_O, norm_orthogonal_toEuclideanLin_eq hO, map_smul, map_sub, map_smul, map_smul,
        hOm_lin]
    have hU_z'_eq : TendstoInDistribution
        (fun (n : ℕ) ω ↦ U n (fun i : Fin n ↦ O.toEuclideanLin (z i.1 ω)))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Sigma_u) := by
      have hsample_O_meas (n : ℕ) :
          AEMeasurable (fun ω (i : Fin n) ↦ O.toEuclideanLin (z i.1 ω)) P :=
        (Measurable.of_eval fun i ↦
          O.toEuclideanLin.toContinuousLinearMap.measurable.comp
            (measurable_pi_apply i)).comp_aemeasurable
          (hsample_meas n)
      refine ⟨fun n ↦ (hU_meas n).comp_aemeasurable (hsample_O_meas n),
        aemeasurable_id, ?_⟩
      have heq_pm (n : ℕ) :
          (⟨Measure.map (fun ω ↦ U n (fun i : Fin n ↦ O.toEuclideanLin (z i.1 ω))) P,
            inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
          ⟨Measure.map (fun ω ↦ U n (fun i : Fin n ↦ z i.1 ω)) P, inferInstance⟩ := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.coe_mk]
        have hm1 : (fun ω ↦ U n (fun i : Fin n ↦ O.toEuclideanLin (z i.1 ω))) =
            U n ∘ (fun ω (i : Fin n) ↦ O.toEuclideanLin (z i.1 ω)) := rfl
        have hm2 : (fun ω ↦ U n (fun i : Fin n ↦ z i.1 ω)) =
            U n ∘ (fun ω (i : Fin n) ↦ z i.1 ω) := rfl
        rw [hm1, hm2,
          ← AEMeasurable.map_map_of_aemeasurable (hU_meas n).aemeasurable (hsample_O_meas n),
          ← AEMeasurable.map_map_of_aemeasurable (hU_meas n).aemeasurable (hsample_meas n),
          hz'.map_fin_eq hα₁ hα₂ hsum hz n]
      have ht := hu_gauss.tendsto
      have hcongr : (fun n : ℕ ↦ (⟨Measure.map (fun ω ↦ U n (fun i : Fin n ↦ O.toEuclideanLin
          (z i.1 ω))) P, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) ) =
          fun n ↦ ⟨Measure.map (fun ω ↦ U n (fun i : Fin n ↦ z i.1 ω)) P, inferInstance⟩ :=
        funext heq_pm
      rw [hcongr]; exact ht
    have hO_Sigma_psd : (O * Sigma_u * Oᵀ).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        change (O * Sigma_u * Oᵀ)ᵀ = O * Sigma_u * Oᵀ
        rw [transpose_mul, transpose_mul, transpose_transpose, hSigma_u_symm.eq]
        dsimp only [Sigma_u]
        simp only [Matrix.mul_assoc]),
        fun x ↦ ?_⟩
      have h1 : x ⬝ᵥ ((O * Sigma_u * Oᵀ) *ᵥ x) = (Oᵀ *ᵥ x) ⬝ᵥ (Sigma_u *ᵥ (Oᵀ *ᵥ x)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      rw [star_trivial, h1]
      exact hSigma_u_psd.dotProduct_mulVec_nonneg (Oᵀ *ᵥ x)
    have hO_U_gauss : TendstoInDistribution
        (fun (n : ℕ) ω ↦ O.toEuclideanLin (U n (fun i : Fin n ↦ z i.1 ω)))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (O * Sigma_u * Oᵀ)) :=
      tendstoInDistribution_toEuclideanLin_multivariateGaussian hSigma_u_psd hu_gauss O
    simp_rw [hU_orth] at hU_z'_eq
    exact tendstoInDistribution_multivariateGaussian_unique_cov hSigma_u_psd hO_Sigma_psd hU_z'_eq
      hO_U_gauss
  obtain ⟨a, C_raw, hSigma_u_form⟩ :=
    eq_smul_lineProj_add_orthComplProj_of_orthogonal_stabilizer hw hSigma_u_symm hSigma_u_inv
  have hw_proj_l : lineProjMatrix w = lineProjMatrix m := by
    rw [lineProjMatrix_of_norm_eq_one hw, lineProjMatrix_def]
    ext i j
    simp only [w, PiLp.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.smul_apply]
    field_simp [hm_norm]
  have hw_proj_q : orthComplProjMatrix w = orthComplProjMatrix m := by
    rw [orthComplProjMatrix_def, orthComplProjMatrix_def, hw_proj_l]
  rw [hw_proj_l, hw_proj_q] at hSigma_u_form
  have hC_ex : ∃ C : ℝ, 0 < C ∧
      Sigma_u = a • lineProjMatrix m + C • orthComplProjMatrix m := by
    by_cases hp : p ≤ 1
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [hSigma_u_form, orthComplProjMatrix_eq_zero_of_le_one hp hm, smul_zero, smul_zero]
    · obtain ⟨t₀, ht₀, hmt₀⟩ := exists_unit_orth_of_two_le (by omega) hm
      have hquad_t₀ : t₀.ofLp ⬝ᵥ (Sigma_u *ᵥ t₀.ofLp) = C_raw := by
        rw [hSigma_u_form, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          lineProjMatrix_mulVec_of_inner_eq_zero hmt₀,
          orthComplProjMatrix_mulVec_of_inner_eq_zero hmt₀,
          dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero,
          ← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq, ht₀]
        simp
      have hC_nn : 0 ≤ C_raw := by
        rw [← hquad_t₀]
        exact hSigma_u_psd.dotProduct_mulVec_nonneg t₀.ofLp
      have hC_ne : C_raw ≠ 0 := by
        intro hC0
        have hLQ : lineProjMatrix m * D = 0 := by
          dsimp only [D]
          rw [Matrix.mul_smul, lineProjMatrix_mul_orthComplProjMatrix, smul_zero]
        have hLP : lineProjMatrix m * Sigma_u = 0 := by
          dsimp only [Sigma_u]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLQ, Matrix.zero_mul, Matrix.zero_mul]
        have ha_proj : a • lineProjMatrix m = 0 := by
          simpa only [hSigma_u_form, Matrix.mul_add, Matrix.mul_smul, lineProjMatrix_mul_self,
            lineProjMatrix_mul_orthComplProjMatrix, smul_zero, add_zero] using hLP
        have hSigma_zero : Sigma_u = 0 := by
          rw [hSigma_u_form, ha_proj, hC0, zero_smul, add_zero]
        have hu_zero : TendstoInDistribution
            (fun (n : ℕ) ω ↦ Real.sqrt n •
              (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
                ‖m‖⁻¹ • m))
            atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 0) := by
          rwa [hSigma_zero] at hu_gauss
        exact not_isLittleOInProb_sqrt_norm_inv_smul_of_sampleAffineEquivariant (by omega)
          hα₁ hα₂ hsum hm hθhat_meas hae hz
          (isLittleOInProb_of_tendstoInDistribution_zero hu_zero)
      exact ⟨C_raw, lt_of_le_of_ne hC_nn hC_ne.symm, hSigma_u_form⟩
  obtain ⟨C, hC_pos, hSigma_u_eq⟩ := hC_ex
  refine ⟨C, hC_pos, ?_, ?_⟩
  · intro t ht hmt
    have hquad_t : t.ofLp ⬝ᵥ (Sigma_u *ᵥ t.ofLp) = C := by
      rw [hSigma_u_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        lineProjMatrix_mulVec_of_inner_eq_zero hmt,
        orthComplProjMatrix_mulVec_of_inner_eq_zero hmt,
        dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero,
        ← inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq, ht]
      simp
    have hcw := ((tendstoInDistribution_multivariateGaussian_iff hSigma_u_psd
      hu_gauss.forall_aemeasurable (HasLaw.id (μ := multivariateGaussian 0 Sigma_u))).mp hu_gauss t)
    have hv_eq :
        NNReal.mk (t.ofLp ⬝ᵥ (Sigma_u *ᵥ t.ofLp))
          (hSigma_u_psd.dotProduct_mulVec_nonneg t.ofLp) =
          Real.toNNReal C := NNReal.coe_injective
            (hquad_t.trans (Real.coe_toNNReal C hC_pos.le).symm)
    have hcomm :
        (fun (n : ℕ) ω ↦ ⟪t, Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
            ‖m‖⁻¹ • m)⟫) =
        fun (n : ℕ) ω ↦ ⟪Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
            ‖m‖⁻¹ • m), t⟫ :=
      funext fun _ ↦ funext fun _ ↦ real_inner_comm _ _
    rw [hcomm]
    rw [inner_zero_left, hv_eq] at hcw
    exact hcw
  · have hae_shift (n : ℕ) (ω : Ω) :
        θhat n (fun i : Fin n ↦ X i.1 ω) =
          θhat n (fun i : Fin n ↦ (covSqrt S).toEuclideanLin (z i.1 ω)) := by
      have h0 := hae n (fun i : Fin n ↦ (covSqrt S).toEuclideanLin (z i.1 ω)) 1 isUnit_one
        (α₁ • μ₁ + α₂ • μ₂)
      simpa only [X, Matrix.transpose_one, inv_one, toEuclideanLin_one_apply] using h0
    have hz_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (θhat n (fun i : Fin n ↦ z i.1 ω) - H • m)) :=
      IsBigOInProb.of_tendstoInDistribution hlim_z
    have hred := ae_standardized_reduction hae hh hS hH hz_bigO
    dsimp only at hred
    let M : Matrix (Fin p) (Fin p) ℝ :=
      (‖m‖ / ‖θ‖) • (orthComplProjMatrix θ * posDefInvSqrt S)
    have hM_gauss : TendstoInDistribution
        (fun (n : ℕ) ω ↦ M.toEuclideanLin
          (Real.sqrt n •
            (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
              ‖m‖⁻¹ • m)))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 (M * Sigma_u * Mᵀ)) :=
      tendstoInDistribution_toEuclideanLin_multivariateGaussian hSigma_u_psd hu_gauss M
    have hM_cov : M * Sigma_u * Mᵀ =
        (C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ) := by
      have hQθ_symm : (orthComplProjMatrix θ)ᵀ = orthComplProjMatrix θ :=
        isSymm_orthComplProjMatrix θ
      have hMT : Mᵀ = (‖m‖ / ‖θ‖) • (posDefInvSqrt S * orthComplProjMatrix θ) := by
        dsimp only [M]
        rw [transpose_smul, transpose_mul, hQθ_symm, hS.isSymm_posDefInvSqrt.eq]
      calc M * Sigma_u * Mᵀ
          = ((‖m‖ / ‖θ‖) ^ 2) •
              ((orthComplProjMatrix θ * posDefInvSqrt S) *
                (a • lineProjMatrix m + C • orthComplProjMatrix m) *
                (posDefInvSqrt S * orthComplProjMatrix θ)) := by
            rw [hSigma_u_eq]; dsimp only [M]; rw [hMT]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        _ = (τ / ‖θ‖ ^ 2) •
              (C • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ)) := by
            rw [div_pow, hm_sq]
            have hcombo := posDef_orthComplProj_posDefInvSqrt_combo_eq hS h a C
            dsimp only [θ, m, discriminantDir_def] at hcombo ⊢
            rw [← Matrix.mul_assoc, hcombo]
        _ = (C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ) := by
            rw [smul_smul, mul_comm C]
    rw [hM_cov] at hM_gauss
    have hX_meas (n : ℕ) : AEMeasurable
        (fun ω ↦ Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ X i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ X i.1 ω) -
            ‖θ‖⁻¹ • θ)) P := by
      have hz_aem : AEMeasurable (fun ω (i : Fin n) ↦ z i.1 ω) P :=
        aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable
      have hXm : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
          fun i : Fin n ↦ (covSqrt S).toEuclideanLin (y i) + (α₁ • μ₁ + α₂ • μ₂)) :=
        Measurable.of_eval fun i ↦
          (((covSqrt S).toEuclideanLin.toContinuousLinearMap.measurable.comp
            (measurable_pi_apply i)).add measurable_const)
      have hn : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦ ‖θhat n y‖⁻¹ • θhat n y) :=
        ((continuous_norm.measurable.comp (hθhat_meas n)).inv).smul (hθhat_meas n)
      exact (((hn.sub measurable_const).const_smul (Real.sqrt n)).comp hXm).comp_aemeasurable
        hz_aem
    refine TendstoInDistribution.of_isLittleOInProb_sub hM_gauss hX_meas ?_
    refine hred.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [X] at hae_shift
    simp_rw [hae_shift]
    have hM_apply : ∀ v : EuclideanSpace ℝ (Fin p),
        M.toEuclideanLin v =
          (‖m‖ / ‖θ‖) • ((orthComplProjMatrix θ * posDefInvSqrt S).toEuclideanLin v) := by
      intro v; dsimp only [M]; ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM_apply]

end LimitingCovForm

/-! ### 2. Whitening Linearization Shortcut -/

section WhiteningShortcut

/-- Under the centered standardized Gaussian location mixture
$\mathbf{z}_i \sim \alpha_1\mathcal{N}_p(-\alpha_2\mathbf{m}, \mathbf{I}_p) +
\alpha_2\mathcal{N}_p(\alpha_1\mathbf{m}, \mathbf{I}_p)$,
$\sqrt{n}(\hat{\mathbf{C}}_2(\mathbf{z}_i) - \mathbf{C}_2(\mathbf{z})) = O_P(1)$ and
$\hat{\mathbf{C}}_2(\mathbf{z}_i) - \mathbf{C}_2(\mathbf{z}) = o_P(1)$. -/
theorem sampleCovMatrix_std_isBigOInProb {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂) := by
  dsimp only
  let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let C₂ := popCovMatrix μ_z
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  let Θ := momJointLimitingCov α₁ α₂ m 1
  have hΘ_psd : Θ.PosSemidef :=
    posSemidef_momJointLimitingCov hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hjoint := joint_limiting_moments hα₁ hα₂ hsum m Matrix.PosSemidef.one hz
    (HasLaw.id (μ := multivariateGaussian 0 Θ))
  have hjoint_O := IsBigOInProb.of_tendstoInDistribution hjoint
  have hcov_O : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂)) := by
    refine hjoint_O.of_norm_le zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
    rw [one_mul]
    set M := Real.sqrt n • (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂)
    set w := Real.sqrt n • packVecPair
      (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂)
      (sampleThirdMomentVec (fun i : Fin n ↦ z i.1 ω) - popThirdMomentVec μ_z)
    have hsq : ‖M‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hM_sq : ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, M i j ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
        simp only [Real.rpow_two, Real.norm_eq_abs]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq_abs (M i j)
      rw [hM_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have heq : w (Sum.inl (j, i)) = M i j := by
        simp [w, M, packVecPair_apply_inl]
      rw [heq, Real.norm_eq_abs, sq_abs]
    exact (sq_le_sq₀ (norm_nonneg M) (norm_nonneg w)).mp hsq
  exact ⟨hcov_O, IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hcov_O⟩

/-- Under the standardized mixture, `posDefInvSqrt Ĉ₂ - posDefInvSqrt C₂ = o_P(1)`. -/
theorem posDefInvSqrt_std_sub_isLittleOInProb {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦
        posDefInvSqrt (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω)) - posDefInvSqrt C₂) := by
  dsimp only
  let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
  have hβ : 0 ≤ mixtureBeta α₁ α₂ := mul_nonneg hα₁ hα₂
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) +
      mixtureBeta α₁ α₂ • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hC₂_pd : C₂.PosDef := hC₂_eq ▸ posDef_one_add_smul_vecMulVec m hβ
  have hcov_o := (sampleCovMatrix_std_isBigOInProb hα₁ hα₂ hsum m hz).2
  obtain ⟨δ, hδ_pos, K, hK_pos, hbound⟩ := posDefInvSqrt_sub_sylvester_bound hC₂_pd
  set S₀ : Matrix (Fin p) (Fin p) ℝ := covSqrt C₂
  set A₀ : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt C₂
  have hS₀_pd : S₀.PosDef := hC₂_pd.posDef_covSqrt
  have hS₀_symm : S₀.IsSymm := isSymm_covSqrt C₂
  let L_syl : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    { toFun := fun X ↦ S₀ * X + X * S₀
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  have hL_inj : Function.Injective L_syl := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro X hX
    have hX0 : S₀ * X + X * S₀ = 0 := hX
    have hcol_zero (j : Fin p) : (fun i ↦ X i j) = 0 := by
      by_contra hcj
      have hpos1 : 0 < (fun i ↦ X i j) ⬝ᵥ (S₀ *ᵥ (fun i ↦ X i j)) := by
        simpa using hS₀_pd.dotProduct_mulVec_pos hcj
      have hnn_col (k : Fin p) : 0 ≤ (fun i ↦ X i k) ⬝ᵥ (S₀ *ᵥ (fun i ↦ X i k)) :=
        hS₀_pd.posSemidef.dotProduct_mulVec_nonneg _
      have hnn_row (i : Fin p) : 0 ≤ (fun k ↦ X i k) ⬝ᵥ (S₀ *ᵥ (fun k ↦ X i k)) :=
        hS₀_pd.posSemidef.dotProduct_mulVec_nonneg _
      have hsum_pos : 0 < ∑ k : Fin p, (fun i ↦ X i k) ⬝ᵥ (S₀ *ᵥ (fun i ↦ X i k)) :=
        Finset.sum_pos' (fun k _ ↦ hnn_col k) ⟨j, Finset.mem_univ j, hpos1⟩
      have hsum_nn : 0 ≤ ∑ i : Fin p, (fun k ↦ X i k) ⬝ᵥ (S₀ *ᵥ (fun k ↦ X i k)) :=
        Finset.sum_nonneg fun i _ ↦ hnn_row i
      have hzero_sum :
          (∑ k : Fin p, (fun i ↦ X i k) ⬝ᵥ (S₀ *ᵥ (fun i ↦ X i k))) +
            (∑ i : Fin p, (fun k ↦ X i k) ⬝ᵥ (S₀ *ᵥ (fun k ↦ X i k))) = 0 := by
        have h1 : ∀ i j : Fin p, (S₀ * X + X * S₀) i j * X i j = 0 := fun i j ↦ by
          rw [hX0]; simp
        have htot : ∑ i : Fin p, ∑ j : Fin p, (S₀ * X + X * S₀) i j * X i j = 0 := by
          simp_rw [h1]; simp
        simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib,
          dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul] at htot ⊢
        have h1_eq :
            (∑ k : Fin p, ∑ i : Fin p, ∑ x : Fin p, X i k * (S₀ i x * X x k)) =
              ∑ i : Fin p, ∑ j : Fin p, ∑ x : Fin p, S₀ i x * X x j * X i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun x _ ↦ by ring
        have h2_eq :
            (∑ i : Fin p, ∑ k : Fin p, ∑ x : Fin p, X i k * (S₀ k x * X i x)) =
              ∑ i : Fin p, ∑ j : Fin p, ∑ x : Fin p, X i x * S₀ x j * X i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            rw [hS₀_symm.apply j x]; ring
        rw [h1_eq, h2_eq]
        exact htot
      linarith
    ext i j; exact congrFun (hcol_zero j) i
  let e_syl : Matrix (Fin p) (Fin p) ℝ ≃ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    LinearEquiv.ofBijective L_syl ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let E_rs (r s : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j ↦ if i = r ∧ j = s then 1 else 0
  let B_inv : ℝ := ∑ r : Fin p, ∑ s : Fin p, ‖e_syl.symm (E_rs r s)‖
  have hB_inv_nn : 0 ≤ B_inv :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hnorm_X (X : Matrix (Fin p) (Fin p) ℝ) : ‖X‖ ≤ B_inv * ‖S₀ * X + X * S₀‖ := by
    set Y : Matrix (Fin p) (Fin p) ℝ := S₀ * X + X * S₀
    have hX_eq : X = e_syl.symm Y := (e_syl.symm_apply_apply X).symm
    have hY_decomp : Y = ∑ r : Fin p, ∑ s : Fin p, Y r s • E_rs r s := by
      ext i j
      simp only [E_rs, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        ite_and, mul_ite, mul_one, mul_zero]
      simp
    have hY_entry (r s : Fin p) : |Y r s| ≤ ‖Y‖ := by
      have h1 : Y r s ^ 2 ≤ ‖Y‖ ^ 2 := by
        have hY_norm_sq : ‖Y‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, ‖Y i j‖ ^ 2 := by
          dsimp only [Y]
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          simp only [Real.rpow_two]
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hsq : Y r s ^ 2 = ‖Y r s‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        rw [hY_norm_sq, hsq]
        exact (Finset.single_le_sum (f := fun j ↦ ‖Y r j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ s)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖Y i j‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg Y)] using Real.sqrt_le_sqrt h1
    rw [hX_eq]
    conv_lhs => rw [hY_decomp, map_sum]
    simp_rw [map_sum, map_smul]
    calc ‖∑ r : Fin p, ∑ s : Fin p, Y r s • e_syl.symm (E_rs r s)‖
        ≤ ∑ r : Fin p, ‖∑ s : Fin p, Y r s • e_syl.symm (E_rs r s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r : Fin p, ∑ s : Fin p, ‖Y r s • e_syl.symm (E_rs r s)‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ = ∑ r : Fin p, ∑ s : Fin p, |Y r s| * ‖e_syl.symm (E_rs r s)‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ r : Fin p, ∑ s : Fin p, ‖Y‖ * ‖e_syl.symm (E_rs r s)‖ :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_right (hY_entry r s) (norm_nonneg _)
      _ = B_inv * ‖Y‖ := by
          dsimp only [B_inv]
          simp_rw [← Finset.mul_sum]
          exact mul_comm _ _
  let K' : ℝ := B_inv * (K * δ + ‖A₀‖ ^ 2) + 1
  have hK'_pos : 0 < K' := by dsimp only [K']; positivity
  have hΔA_le (C : Matrix (Fin p) (Fin p) ℝ) (hC_symm : C.IsSymm) (hdist : ‖C - C₂‖ < δ) :
      ‖posDefInvSqrt C - A₀‖ ≤ K' * ‖C - C₂‖ := by
    have hR := (hbound C hC_symm hdist).2
    set ΔC : Matrix (Fin p) (Fin p) ℝ := C - C₂
    set ΔA : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt C - A₀
    have hA₀CA₀ : ‖A₀ * ΔC * A₀‖ ≤ ‖A₀‖ ^ 2 * ‖ΔC‖ := by
      have h1 : ‖A₀ * ΔC * A₀‖ ≤ ‖A₀ * ΔC‖ * ‖A₀‖ := frobenius_norm_mul (A₀ * ΔC) A₀
      have h2 : ‖A₀ * ΔC‖ ≤ ‖A₀‖ * ‖ΔC‖ := frobenius_norm_mul A₀ ΔC
      have h3 : ‖A₀ * ΔC‖ * ‖A₀‖ ≤ (‖A₀‖ * ‖ΔC‖) * ‖A₀‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg A₀)
      linarith [show (‖A₀‖ * ‖ΔC‖) * ‖A₀‖ = ‖A₀‖ ^ 2 * ‖ΔC‖ by ring]
    have hSΔA_eq : S₀ * ΔA + ΔA * S₀ =
        (S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀) - A₀ * ΔC * A₀ := by abel
    have hSΔA_le : ‖S₀ * ΔA + ΔA * S₀‖ ≤ (K * δ + ‖A₀‖ ^ 2) * ‖ΔC‖ := by
      have htri := norm_sub_le (S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀) (A₀ * ΔC * A₀)
      rw [← hSΔA_eq] at htri
      have hR_lin : K * ‖ΔC‖ ^ 2 ≤ K * δ * ‖ΔC‖ := by
        have h1 : K * ‖ΔC‖ * ‖ΔC‖ ≤ K * δ * ‖ΔC‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdist.le hK_pos.le) (norm_nonneg ΔC)
        linarith [show K * ‖ΔC‖ ^ 2 = K * ‖ΔC‖ * ‖ΔC‖ by ring]
      linarith [show (K * δ + ‖A₀‖ ^ 2) * ‖ΔC‖ = K * δ * ‖ΔC‖ + ‖A₀‖ ^ 2 * ‖ΔC‖ by ring]
    have hX1 := (hnorm_X ΔA).trans (mul_le_mul_of_nonneg_left hSΔA_le hB_inv_nn)
    have hK'_le : B_inv * ((K * δ + ‖A₀‖ ^ 2) * ‖ΔC‖) ≤ K' * ‖ΔC‖ := by
      dsimp only [K']
      nlinarith [norm_nonneg ΔC]
    exact hX1.trans hK'_le
  rw [isLittleOInProb_def] at hcov_o ⊢
  intro ε hε
  have hsum_lim : Tendsto (fun n ↦
      P.real {ω | δ ≤ ‖sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂‖} +
        P.real {ω | ε / K' ≤ ‖sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hcov_o δ hδ_pos).add (hcov_o (ε / K') (div_pos hε hK'_pos))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_lim
  have hsub :
      {ω | ε ≤ ‖posDefInvSqrt (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω)) - A₀‖} ⊆
        {ω | δ ≤ ‖sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂‖} ∪
          {ω | ε / K' ≤ ‖sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hle := hΔA_le (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω))
      (isSymm_sampleCovMatrix _) hnot.1
    have hlt : K' * ‖sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂‖ < ε := by
      calc K' * ‖sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - C₂‖
          < K' * (ε / K') := mul_lt_mul_of_pos_left hnot.2 hK'_pos
        _ = ε := mul_div_cancel₀ ε hK'_pos.ne'
    exact not_le_of_gt (hle.trans_lt hlt) hω
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

private lemma posDefInvSqrt_eq_zero_of_posSemidef_not_posDef {p : ℕ}
    {C : Matrix (Fin p) (Fin p) ℝ} (hC_psd : C.PosSemidef) (hC_npd : ¬ C.PosDef) :
    posDefInvSqrt C = 0 := by
  have hS_psd : (covSqrt C).PosSemidef := posSemidef_covSqrt C
  have hdet0 : (covSqrt C).det = 0 := by
    by_contra hdet
    have hS_pd : (covSqrt C).PosDef :=
      (hS_psd.posDef_iff_det_ne_zero).mpr hdet
    have hS_unit : IsUnit (covSqrt C) := hS_pd.isUnit
    have hS_star : star (covSqrt C) = covSqrt C := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        (isSymm_covSqrt C).eq]
    have hC_eq : C = covSqrt C * (1 : Matrix (Fin p) (Fin p) ℝ) * star (covSqrt C) := by
      rw [Matrix.mul_one, hS_star, hC_psd.covSqrt_mul_self]
    have hC_pd : C.PosDef := by
      rw [hC_eq]
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hS_unit).mpr Matrix.PosDef.one
    exact hC_npd hC_pd
  rw [posDefInvSqrt_def, Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet0])]

private lemma whiteningEstimator_isSampleAffineEquivariant {p n : ℕ}
    {uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat : IsSampleOrthEquivariant uhat) :
    IsSampleAffineEquivariant (whiteningEstimator uhat) := by
  intro x A hA b
  by_cases hC : (sampleCovMatrix x).PosDef
  · exact whiteningEstimator_affineEquivariant huhat x hC hA b
  · have hCx_zero : posDefInvSqrt (sampleCovMatrix x) = 0 :=
      posDefInvSqrt_eq_zero_of_posSemidef_not_posDef (posSemidef_sampleCovMatrix x) hC
    have hcov_aff := sampleCovMatrix_affine x A b
    have hCy_psd : (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)).PosSemidef :=
      posSemidef_sampleCovMatrix _
    have hCy_npd : ¬ (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)).PosDef := by
      intro hCy_pd
      rw [hcov_aff] at hCy_pd
      have hA_inv_unit : IsUnit (A⁻¹)ᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv]
        exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).inv
      have hstar : star ((A⁻¹)ᵀ) = A⁻¹ := by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      have hAt_inv : (A⁻¹)ᵀ * Aᵀ = 1 := by
        rw [← Matrix.transpose_mul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.transpose_one]
      have hCx_eq : sampleCovMatrix x =
          (A⁻¹)ᵀ * (Aᵀ * sampleCovMatrix x * A) * star ((A⁻¹)ᵀ) := by
        rw [hstar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAt_inv, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
          Matrix.mul_one]
      have hCx_pd : (sampleCovMatrix x).PosDef := by
        rw [hCx_eq]
        exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hA_inv_unit).mpr hCy_pd
      exact hC hCx_pd
    have hCy_zero : posDefInvSqrt (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)) = 0 :=
      posDefInvSqrt_eq_zero_of_posSemidef_not_posDef hCy_psd hCy_npd
    rw [whiteningEstimator_def, whiteningEstimator_def, hCx_zero, hCy_zero]
    simp

private lemma measurable_posDefInvSqrt_sampleCovMatrix {p n : ℕ} :
    Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      posDefInvSqrt (sampleCovMatrix x)) := by
  have hcov_cfc : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ covSqrt (sampleCovMatrix x)) =
      fun x ↦ cfc Real.sqrt (sampleCovMatrix x) := by
    funext x
    have hpsd := posSemidef_sampleCovMatrix x
    have hcfc : (cfc Real.sqrt (sampleCovMatrix x)).PosSemidef := by
      rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hpsd.nonneg]
      exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hsq : cfc Real.sqrt (sampleCovMatrix x) * cfc Real.sqrt (sampleCovMatrix x) =
        sampleCovMatrix x := by
      rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ hpsd.nonneg]
      exact CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
    exact ((hpsd.eq_covSqrt_iff hcfc).mpr hsq).symm
  have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ posDefInvSqrt (sampleCovMatrix x)) =
      fun x ↦ (cfc Real.sqrt (sampleCovMatrix x))⁻¹ := by
    funext x
    rw [posDefInvSqrt_def, ← congrFun hcov_cfc x]
  rw [hfun]
  exact TauCeti.measurable_matrix_inv.comp
    ((TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp measurable_sampleCovMatrix)

private lemma measurable_matrix_apply_euclidean {p n : ℕ}
    {M : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ}
    {v : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun x ↦ (M x).toEuclideanLin (v x)) := by
  have hfun : (fun x ↦ (M x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 (fun r ↦ ∑ j : Fin p, M x r j * (v x).ofLp j) := by
    ext x r
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (Measurable.of_eval fun r ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp hM)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp hv)

private lemma measurable_whitenSample {p n : ℕ} :
    Measurable (whitenSample :
      (Fin n → EuclideanSpace ℝ (Fin p)) → Fin n → EuclideanSpace ℝ (Fin p)) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hdiff : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      x i - sampleMeanVec x) :=
    (measurable_pi_apply i).sub measurable_sampleMeanVec
  exact measurable_matrix_apply_euclidean measurable_posDefInvSqrt_sampleCovMatrix hdiff

private lemma measurable_whiteningEstimator {p n : ℕ}
    {uhat : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat : Measurable uhat) :
    Measurable (whiteningEstimator uhat) :=
  measurable_matrix_apply_euclidean measurable_posDefInvSqrt_sampleCovMatrix
    (huhat.comp measurable_whitenSample)

private lemma matrix_toEuclideanLin_clm_eq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v = A.toEuclideanLin v := by
  simp [Matrix.toEuclideanCLM_apply]

private lemma eq_zero_of_const_isLittleOInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    {c : E} (hc : IsLittleOInProb (fun _ : ℕ ↦ P) (fun (_ : ℕ) (_ : Ω) ↦ c)) :
    c = 0 := by
  by_contra hc0
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  rw [isLittleOInProb_def] at hc
  have hlim := hc ‖c‖ hpos
  have h1 : ∀ n : ℕ, P.real {ω : Ω | ‖c‖ ≤ ‖c‖} = 1 := fun _ ↦ by
    have hset : {ω : Ω | ‖c‖ ≤ ‖c‖} = Set.univ := by ext ω; simp
    rw [hset, probReal_univ]
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hlim.congr (fun n ↦ h1 n)
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h10

/-- **Whitening linearization shortcut (`\label{theo:shortcut}`, `main.tex` lines 175–186)**:
for any measurable orthogonally equivariant estimator $\hat{\mathbf{u}}$ that has unit Euclidean
norm almost surely on the whitened mixture sample for sufficiently large $n$, defining
$\hat{\boldsymbol{\theta}}(\mathbf{x}_i) = \hat{\mathbf{C}}_2(\mathbf{x}_i)^{-1/2}
  \hat{\mathbf{u}}(\hat{\mathbf{C}}_2(\mathbf{x}_i)^{-1/2}(\mathbf{x}_i - \bar{\mathbf{x}}))$
such that $\hat{\boldsymbol{\theta}}$ admits a $\sqrt{n}$-Gaussian limit
$\sqrt{n}(\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - H \mathbf{m}) \rightsquigarrow
\mathcal{N}_p(\mathbf{0}, \boldsymbol{\Lambda}_z)$ and
$\hat{\mathbf{r}} := \sqrt{n}\{\hat{\mathbf{u}}(\hat{\mathbf{C}}_2(\mathbf{z}_i)^{-1/2}
(\mathbf{z}_i - \bar{\mathbf{z}})) - \mathbf{m}/\|\mathbf{m}\|\} = O_P(1)$
(which forces $H = ((1 + \beta\tau)^{1/2}\|\mathbf{m}\|)^{-1} > 0$),
there exists $C > 0$ giving both the universal limiting covariance matrix of
Theorem `\label{theo:form_of_the_limiting_cov}` and, for any unit vector $\mathbf{t} \perp
\mathbf{m}$,
$$-\frac{1}{1 + \sqrt{1 + \beta\tau}}
  \left(\frac{\mathbf{m}}{\|\mathbf{m}\|}\right)^\top
  \sqrt{n}\big(\hat{\mathbf{C}}_2(\mathbf{z}_i) - \mathbf{C}_2(\mathbf{z})\big)\mathbf{t}
  + \sqrt{1 + \beta\tau}\,\mathbf{t}^\top\hat{\mathbf{r}}
  \rightsquigarrow \mathcal{N}(0, C).$$ -/
theorem whitening_shortcut_asymptotic_var {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {uhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat_meas : ∀ n, Measurable (uhat n))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂
      (-α₂ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)))
      (α₁ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))) 1 z)
    (huhat_norm : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ‖uhat n (whitenSample (fun i : Fin n ↦ z i.1 ω))‖ = 1)
    (huhat_orth : ∀ n, IsSampleOrthEquivariant (uhat n))
    {H : ℝ} {Λ_z : Matrix (Fin p) (Fin p) ℝ} (hΛ_z : Λ_z.PosSemidef)
    (hlim_z : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (whiteningEstimator (uhat n) (fun i : Fin n ↦ z i.1 ω) -
          H • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z))
    (hrhat : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n •
        (uhat n (whitenSample (fun i : Fin n ↦ z i.1 ω)) -
          ‖(posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)‖⁻¹ •
            ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))) :
    let h := μ₂ - μ₁
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let θ := discriminantDir h S
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂)
    ∃ C : ℝ, 0 < C ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖whiteningEstimator (uhat n) (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
              whiteningEstimator (uhat n) (fun i : Fin n ↦ X i.1 ω) -
            ‖θ‖⁻¹ • θ))
        atTop id (fun _ : ℕ ↦ P)
        (multivariateGaussian 0
          ((C * (τ / ‖θ‖ ^ 2)) •
            (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) ∧
      ∀ t : EuclideanSpace ℝ (Fin p), ‖t‖ = 1 → ⟪m, t⟫ = 0 →
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            -(1 + Real.sqrt (1 + β * τ))⁻¹ *
              ((‖m‖⁻¹ • m).ofLp ⬝ᵥ
                ((Real.sqrt n •
                  (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - popCovMatrix μ_z)) *ᵥ
                  t.ofLp)) +
            Real.sqrt (1 + β * τ) *
              ⟪t, Real.sqrt n •
                (uhat n (whitenSample (fun i : Fin n ↦ z i.1 ω)) - ‖m‖⁻¹ • m)⟫)
          atTop id (fun _ : ℕ ↦ P) (gaussianReal 0 (Real.toNNReal C)) := by
  dsimp only
  set h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
  set β : ℝ := mixtureBeta α₁ α₂
  set τ : ℝ := mahalanobisTau h S
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
  set θ : EuclideanSpace ℝ (Fin p) := discriminantDir h S
  set μ_z : Measure (EuclideanSpace ℝ (Fin p)) :=
    gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun k ω ↦ (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂)
  have hα₁ : 0 ≤ α₁ := (hα₂.trans hα).le
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := posDefInvSqrt_ne_zero_ae hh hS
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hm_sq : ‖m‖ ^ 2 = τ := norm_sq_posDefInvSqrt_ae h hS
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂.le
  have h1βτ : 0 < 1 + β * τ := by nlinarith [mahalanobisTau_pos hh hS]
  set s : ℝ := Real.sqrt (1 + β * τ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1βτ
  have h1s_pos : 0 < 1 + s := by linarith
  set w : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  set C₂ : Matrix (Fin p) (Fin p) ℝ := popCovMatrix μ_z
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂.le hsum m Matrix.PosSemidef.one
  have hC₂_pd : C₂.PosDef := hC₂_eq ▸ posDef_one_add_smul_vecMulVec m hβ
  have hC₂_symm : C₂.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC₂_pd.isHermitian
  set A₀ : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt C₂
  have hA₀_symm : A₀.IsSymm := hC₂_pd.isSymm_posDefInvSqrt
  have hA₀_m : A₀.toEuclideanLin m = s⁻¹ • m := by
    change (posDefInvSqrt C₂).toEuclideanLin m = _
    rw [hC₂_eq, toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_self m hβ, hm_sq]
  have hA₀_w : A₀.toEuclideanLin w = (s * ‖m‖)⁻¹ • m := by
    dsimp only [w]
    rw [map_smul, hA₀_m, smul_smul, mul_inv, mul_comm s⁻¹]
  let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun n ω i ↦ z i.1 ω
  let C_hat : (n : ℕ) → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦ sampleCovMatrix (zFin n ω)
  let A_hat : (n : ℕ) → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦ posDefInvSqrt (C_hat n ω)
  let u_hat : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ uhat n (whitenSample (zFin n ω))
  let θ_hat : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ whiteningEstimator (uhat n) (zFin n ω)
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ u_hat n ω - w) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hsqrt_atTop hrhat
  have hA_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ A_hat n ω - A₀) :=
    posDefInvSqrt_std_sub_isLittleOInProb hα₁ hα₂.le hsum m hz
  have hz_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (θ_hat n ω - H • m)) :=
    IsBigOInProb.of_tendstoInDistribution hlim_z
  have hθ_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ θ_hat n ω - H • m) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hsqrt_atTop hz_bigO
  have hu_bigO : IsBigOInProb (fun _ : ℕ ↦ P) u_hat := by
    rw [isBigOInProb_def]
    intro η hη
    refine ⟨1, zero_lt_one, huhat_norm.mono fun n hn ↦ ?_⟩
    have hzero : P.real {ω | 1 < ‖u_hat n ω‖} = 0 := by
      have hsub : {ω | 1 < ‖u_hat n ω‖} ⊆ {ω | ‖u_hat n ω‖ ≠ 1} :=
        fun _ hω h1 ↦ (ne_of_gt hω) h1
      have hnull : P {ω | 1 < ‖u_hat n ω‖} = 0 :=
        measure_mono_null hsub (ae_iff.mp hn)
      simp [Measure.real, hnull]
    linarith
  let B_act : Matrix (Fin p) (Fin p) ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) M :
          EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
        map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
        map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c M }
  have hB_apply (M : Matrix (Fin p) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
      B_act M v = M.toEuclideanLin v := matrix_toEuclideanLin_clm_eq M v
  have hθ_split (n : ℕ) (ω : Ω) :
      θ_hat n ω - A₀.toEuclideanLin w =
        B_act (A_hat n ω - A₀) (u_hat n ω) + B_act A₀ (u_hat n ω - w) := by
    have hθ_eq : θ_hat n ω = (A_hat n ω).toEuclideanLin (u_hat n ω) := rfl
    rw [hθ_eq, hB_apply, hB_apply]
    ext i
    simp only [Matrix.toEuclideanLin, map_sub, LinearMap.sub_apply, Matrix.toLpLin_apply,
      PiLp.add_apply, PiLp.sub_apply]
    ring
  have hθ_A₀w_o :
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ θ_hat n ω - A₀.toEuclideanLin w) := by
    have h1 := hA_o.clm_comp_of_isBigOInProb_right B_act hu_bigO
    have h2 := hr_o.continuousLinearMap_comp (B_act A₀)
    refine (h1.add h2).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    exact (hθ_split n ω).symm
  have hconst_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun (_ : ℕ) (_ : Ω) ↦ H • m - A₀.toEuclideanLin w) := by
    refine (hθ_A₀w_o.sub hθ_o).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    abel
  have hconst_zero : H • m - A₀.toEuclideanLin w = 0 :=
    eq_zero_of_const_isLittleOInProb hconst_o
  have hH_eq : H • m = (s * ‖m‖)⁻¹ • m := by
    rw [← hA₀_w]
    exact sub_eq_zero.mp hconst_zero
  have hH_scalar : H = (s * ‖m‖)⁻¹ := by
    have h0 : (H - (s * ‖m‖)⁻¹) • m = 0 := by
      rw [sub_smul, hH_eq, sub_self]
    rcases smul_eq_zero.mp h0 with hsub | hm0
    · exact sub_eq_zero.mp hsub
    · exact absurd hm0 hm
  have hH : 0 < H := by
    rw [hH_scalar]
    exact inv_pos.mpr (mul_pos hs_pos (norm_pos_iff.mpr hm))
  have hHm_inv : (H * ‖m‖)⁻¹ = s := by
    rw [hH_scalar, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hm_norm, mul_one]
  have hθhat_meas : ∀ n, Measurable (whiteningEstimator (uhat n)) := fun n ↦
    measurable_whiteningEstimator (huhat_meas n)
  have hae : ∀ n, IsSampleAffineEquivariant (whiteningEstimator (uhat n)) := fun n ↦
    whiteningEstimator_isSampleAffineEquivariant (huhat_orth n)
  obtain ⟨C, hC_pos, hC_t, hC_X⟩ :=
    limiting_cov_form_of_affineEquivariant hα₁ hα₂.le hsum hμ hS hθhat_meas hae hz hH hΛ_z hlim_z
  refine ⟨C, hC_pos, hC_X, fun t ht hmt ↦ ?_⟩
  have hA₀_t : A₀.toEuclideanLin t = t := by
    change (posDefInvSqrt C₂).toEuclideanLin t = t
    rw [hC₂_eq, toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_of_inner_eq_zero hmt hβ]
  have hnorm_lin := isLittleOInProb_sqrt_norm_inv_smul_sub hm hH hz_bigO
  let proj_t : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ t
  have hstep1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ⟪t, Real.sqrt n • (‖θ_hat n ω‖⁻¹ • θ_hat n ω - w)⟫ -
        s * ⟪t, Real.sqrt n • θ_hat n ω⟫) := by
    have hproj := hnorm_lin.continuousLinearMap_comp proj_t
    refine hproj.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [proj_t]
    rw [innerSL_apply_apply, inner_sub_right]
    have hQ_eq : ((1 : Matrix (Fin p) (Fin p) ℝ) -
        (‖m‖ ^ 2)⁻¹ • Matrix.vecMulVec m.ofLp m.ofLp) = orthComplProjMatrix m := rfl
    have hQ_inner :
        ⟪t, (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (θ_hat n ω - H • m))⟫ =
          ⟪t, Real.sqrt n • (θ_hat n ω - H • m)⟫ := by
      calc ⟪t, (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (θ_hat n ω - H • m))⟫
          = ⟪(orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (θ_hat n ω - H • m)), t⟫ :=
            real_inner_comm _ _
        _ = ⟪Real.sqrt n • (θ_hat n ω - H • m), (orthComplProjMatrix m)ᵀ.toEuclideanLin t⟫ :=
            inner_toEuclideanLin_left _ _ _
        _ = ⟪Real.sqrt n • (θ_hat n ω - H • m), t⟫ := by
            rw [(isSymm_orthComplProjMatrix m).eq,
              toEuclideanLin_orthComplProjMatrix_of_inner_eq_zero hmt]
        _ = ⟪t, Real.sqrt n • (θ_hat n ω - H • m)⟫ := real_inner_comm _ _
    have hlast :
        ⟪t, Real.sqrt n • (θ_hat n ω - H • m)⟫ = ⟪t, Real.sqrt n • θ_hat n ω⟫ := by
      rw [smul_sub, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have htm : ⟪t, m⟫ = 0 := by rw [real_inner_comm, hmt]
      rw [htm, mul_zero, mul_zero, sub_zero]
    rw [hQ_eq, hHm_inv, inner_smul_right (r := s), hQ_inner, hlast]
  have hstep2_term1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      s * ⟪t, B_act (A_hat n ω - A₀) (Real.sqrt n • (u_hat n ω - w))⟫) :=
    ((hA_o.clm_comp_of_isBigOInProb_right B_act hrhat).continuousLinearMap_comp proj_t).const_smul
      s
  obtain ⟨δ, hδ_pos, K, hK_pos, h_orth⟩ :=
    posDefInvSqrt_one_add_smul_vecMulVec_orth_linearization_bound m hβ
  have hcov_O := (sampleCovMatrix_std_isBigOInProb hα₁ hα₂.le hsum m hz).1
  have hcov_o := (sampleCovMatrix_std_isBigOInProb hα₁ hα₂.le hsum m hz).2
  rw [isLittleOInProb_def] at hcov_o
  have hquad_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2) :=
    IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb hsqrt_atTop hcov_O
  rw [isLittleOInProb_def] at hquad_o
  have hstep2_term2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      s * ⟪t, Real.sqrt n • (A_hat n ω - A₀).toEuclideanLin w⟫ +
        (1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp))) := by
    rw [isLittleOInProb_def]
    let C_const : ℝ := s * ‖m‖⁻¹ * K * ‖t‖ * ‖m‖ + 1
    have hC_const_pos : 0 < C_const := by dsimp only [C_const]; positivity
    intro ε hε
    have hquad_o' : Tendsto
        (fun n : ℕ ↦ P.real {ω | ε / C_const ≤ Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2})
        atTop (𝓝 0) := by
      have h_eq :
          (fun n : ℕ ↦ P.real {ω | ε / C_const ≤ ‖Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2‖}) =
          (fun n : ℕ ↦ P.real {ω | ε / C_const ≤ Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2}) := by
        ext n
        congr 1 with ω
        simp only [Set.mem_ofPred_eq,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
      rw [← h_eq]
      exact hquad_o (ε / C_const) (div_pos hε hC_const_pos)
    have hsum_lim : Tendsto (fun n ↦
        P.real {ω | δ ≤ ‖C_hat n ω - C₂‖} +
          P.real {ω | ε / C_const ≤ Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (hcov_o δ hδ_pos).add hquad_o'
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_lim
    have hsub :
        {ω | ε ≤ ‖s * ⟪t, Real.sqrt n • (A_hat n ω - A₀).toEuclideanLin w⟫ +
            (1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp))‖} ⊆
          {ω | δ ≤ ‖C_hat n ω - C₂‖} ∪
            {ω | ε / C_const ≤ Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hdist : ‖C_hat n ω - C₂‖ < δ := by simpa only [C_hat, zFin] using hnot.1
      rw [hC₂_eq] at hdist
      have hbd := (h_orth (C_hat n ω) (isSymm_sampleCovMatrix _) hdist).2 t hmt
      rw [← hC₂_eq] at hbd
      have hA_swap :
          t.ofLp ⬝ᵥ ((A_hat n ω - A₀) *ᵥ m.ofLp) =
            ⟪t, (A_hat n ω - A₀).toEuclideanLin m⟫ := by
        rw [inner_eq_dotProduct_ofLp]
        congr 1
      have hC_swap :
          t.ofLp ⬝ᵥ ((C_hat n ω - C₂) *ᵥ m.ofLp) =
            m.ofLp ⬝ᵥ ((C_hat n ω - C₂) *ᵥ t.ofLp) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub,
          (isSymm_sampleCovMatrix _).eq, hC₂_symm.eq, dotProduct_comm]
      have hlin_id :
          s * ⟪t, Real.sqrt n • (A_hat n ω - A₀).toEuclideanLin w⟫ +
              (1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp)) =
            (Real.sqrt n * (s * ‖m‖⁻¹)) *
              (t.ofLp ⬝ᵥ ((A_hat n ω - A₀) *ᵥ m.ofLp) +
                (s * (1 + s))⁻¹ * (t.ofLp ⬝ᵥ ((C_hat n ω - C₂) *ᵥ m.ofLp))) := by
        rw [hA_swap, hC_swap]
        have h1 : ⟪t, Real.sqrt n • (A_hat n ω - A₀).toEuclideanLin w⟫ =
            Real.sqrt n * ‖m‖⁻¹ * ⟪t, (A_hat n ω - A₀).toEuclideanLin m⟫ := by
          dsimp only [w]
          rw [map_smul, inner_smul_right, inner_smul_right]; ring
        have h2 : w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp) =
            Real.sqrt n * ‖m‖⁻¹ * (m.ofLp ⬝ᵥ ((C_hat n ω - C₂) *ᵥ t.ofLp)) := by
          dsimp only [w]
          rw [Matrix.smul_mulVec, dotProduct_smul]
          change Real.sqrt n * ((‖m‖⁻¹ • m.ofLp) ⬝ᵥ ((C_hat n ω - C₂) *ᵥ t.ofLp)) = _
          rw [smul_dotProduct, smul_eq_mul]; ring
        rw [h1, h2, mul_inv]
        field_simp [hs_pos.ne', h1s_pos.ne', hm_norm]
      have hpref_nn : 0 ≤ Real.sqrt n * (s * ‖m‖⁻¹) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hs_pos.le (inv_nonneg.mpr (norm_nonneg m)))
      have habs_le :
          ‖s * ⟪t, Real.sqrt n • (A_hat n ω - A₀).toEuclideanLin w⟫ +
              (1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp))‖ ≤
            C_const * (Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2) := by
        rw [Real.norm_eq_abs, hlin_id, abs_mul, abs_of_nonneg hpref_nn]
        have hm_sq_eq : ‖m‖ ^ 2 = τ := hm_sq
        have hbd' :
            |t.ofLp ⬝ᵥ ((A_hat n ω - A₀) *ᵥ m.ofLp) +
                (s * (1 + s))⁻¹ * (t.ofLp ⬝ᵥ ((C_hat n ω - C₂) *ᵥ m.ofLp))| ≤
              K * ‖t‖ * ‖m‖ * ‖C_hat n ω - C₂‖ ^ 2 := by
          simpa only [A_hat, A₀, ← hC₂_eq, hm_sq_eq, s] using hbd
        calc (Real.sqrt n * (s * ‖m‖⁻¹)) *
              |t.ofLp ⬝ᵥ ((A_hat n ω - A₀) *ᵥ m.ofLp) +
                (s * (1 + s))⁻¹ * (t.ofLp ⬝ᵥ ((C_hat n ω - C₂) *ᵥ m.ofLp))|
            ≤ (Real.sqrt n * (s * ‖m‖⁻¹)) * (K * ‖t‖ * ‖m‖ * ‖C_hat n ω - C₂‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbd' hpref_nn
          _ = (s * ‖m‖⁻¹ * K * ‖t‖ * ‖m‖) * (Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2) := by ring
          _ ≤ C_const * (Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2) := by
              dsimp only [C_const]
              gcongr
              linarith
      have hlt : C_const * (Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2) < ε := by
        calc C_const * (Real.sqrt n * ‖C_hat n ω - C₂‖ ^ 2)
            < C_const * (ε / C_const) := mul_lt_mul_of_pos_left hnot.2 hC_const_pos
          _ = ε := mul_div_cancel₀ ε hC_const_pos.ne'
      exact not_le_of_gt (habs_le.trans_lt hlt) hω
    exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hstep2_alg (n : ℕ) (ω : Ω) :
      s * ⟪t, Real.sqrt n • θ_hat n ω⟫ -
          (-(1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp)) +
            s * ⟪t, Real.sqrt n • (u_hat n ω - w)⟫) =
        s * ⟪t, B_act (A_hat n ω - A₀) (Real.sqrt n • (u_hat n ω - w))⟫ +
          (s * ⟪t, Real.sqrt n • (A_hat n ω - A₀).toEuclideanLin w⟫ +
            (1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp))) := by
    have hθ_decomp :
        θ_hat n ω =
          (A_hat n ω - A₀).toEuclideanLin (u_hat n ω - w) +
            (A_hat n ω - A₀).toEuclideanLin w +
            A₀.toEuclideanLin (u_hat n ω - w) +
            A₀.toEuclideanLin w := by
      have hθ_eq : θ_hat n ω = (A_hat n ω).toEuclideanLin (u_hat n ω) := rfl
      rw [hθ_eq]
      ext i
      simp only [Matrix.toEuclideanLin, map_sub, LinearMap.sub_apply, Matrix.toLpLin_apply,
        PiLp.add_apply, PiLp.sub_apply]
      ring
    have hinner_A₀w : ⟪t, A₀.toEuclideanLin w⟫ = 0 := by
      rw [hA₀_w, inner_smul_right]
      change (s * ‖m‖)⁻¹ * ⟪t, m⟫ = 0
      rw [real_inner_comm, hmt, mul_zero]
    have hinner_A₀r : ⟪t, A₀.toEuclideanLin (u_hat n ω - w)⟫ = ⟪t, u_hat n ω - w⟫ := by
      calc ⟪t, A₀.toEuclideanLin (u_hat n ω - w)⟫
          = ⟪A₀.toEuclideanLin (u_hat n ω - w), t⟫ := real_inner_comm _ _
        _ = ⟪u_hat n ω - w, A₀ᵀ.toEuclideanLin t⟫ := inner_toEuclideanLin_left _ _ _
        _ = ⟪u_hat n ω - w, t⟫ := by rw [hA₀_symm.eq, hA₀_t]
        _ = ⟪t, u_hat n ω - w⟫ := real_inner_comm _ _
    rw [hθ_decomp, smul_add, smul_add, smul_add, inner_add_right, inner_add_right,
      inner_add_right, inner_smul_right (r := Real.sqrt n) (x := t) (y := A₀.toEuclideanLin w),
      hinner_A₀w, mul_zero, add_zero, hB_apply]
    simp only [map_smul, inner_smul_right, hinner_A₀r]
    ring
  have hfinal_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (-(1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp)) +
          s * ⟪t, Real.sqrt n • (u_hat n ω - w)⟫) -
        ⟪t, Real.sqrt n • (‖θ_hat n ω‖⁻¹ • θ_hat n ω - w)⟫) := by
    have hsum_o := (hstep1.add (hstep2_term1.add hstep2_term2)).neg
    refine hsum_o.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have halg := hstep2_alg n ω
    linarith
  have hY_meas (n : ℕ) : AEMeasurable (fun ω ↦
      -(1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (C_hat n ω - C₂)) *ᵥ t.ofLp)) +
        s * ⟪t, Real.sqrt n • (u_hat n ω - w)⟫) P := by
    obtain ⟨_, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
    have hz_aemeas : AEMeasurable (zFin n) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable
    have h1 : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
        -(1 + s)⁻¹ * (w.ofLp ⬝ᵥ ((Real.sqrt n • (sampleCovMatrix y - C₂)) *ᵥ t.ofLp))) := by
      have hrew : (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦ -(1 + s)⁻¹ *
            (w.ofLp ⬝ᵥ ((Real.sqrt n • (sampleCovMatrix y - C₂)) *ᵥ t.ofLp))) =
          fun y ↦ -(1 + s)⁻¹ * ∑ i : Fin p, w.ofLp i *
            ∑ j : Fin p, (Real.sqrt n * (sampleCovMatrix y i j - C₂ i j)) * t.ofLp j := by
        ext y
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [hrew]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
      have hentry : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleCovMatrix y i j) :=
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_sampleCovMatrix)
      exact (measurable_const.mul (hentry.sub measurable_const)).mul measurable_const
    have h2 : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
        s * ⟪t, Real.sqrt n • (uhat n (whitenSample y) - w)⟫) := by
      have hu_m : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
          uhat n (whitenSample y)) :=
        (huhat_meas n).comp measurable_whitenSample
      have hr_m : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
          Real.sqrt n • (uhat n (whitenSample y) - w)) :=
        (hu_m.sub measurable_const).const_smul (Real.sqrt n)
      exact measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp hr_m)
    exact (h1.comp_aemeasurable hz_aemeas).add (h2.comp_aemeasurable hz_aemeas)
  exact TendstoInDistribution.of_isLittleOInProb_sub (hC_t t ht hmt) hY_meas hfinal_o

/-- **Vectorized Kronecker form of the whitening shortcut (`\label{theo:shortcut}`, `main.tex`
lines 182–185)**: expresses the leading covariance perturbation term in
`whitening_shortcut_asymptotic_var` directly via `(‖m‖⁻¹ • m ⊗ t)ᵀ √n vec(Ĉ₂ - C₂)` (`Matrix.vec`).
-/
theorem whitening_shortcut_asymptotic_var_vec {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {uhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (huhat_meas : ∀ n, Measurable (uhat n))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂
      (-α₂ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)))
      (α₁ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))) 1 z)
    (huhat_norm : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ‖uhat n (whitenSample (fun i : Fin n ↦ z i.1 ω))‖ = 1)
    (huhat_orth : ∀ n, IsSampleOrthEquivariant (uhat n))
    {H : ℝ} {Λ_z : Matrix (Fin p) (Fin p) ℝ} (hΛ_z : Λ_z.PosSemidef)
    (hlim_z : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (whiteningEstimator (uhat n) (fun i : Fin n ↦ z i.1 ω) -
          H • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))
      atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z))
    (hrhat : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n •
        (uhat n (whitenSample (fun i : Fin n ↦ z i.1 ω)) -
          ‖(posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)‖⁻¹ •
            ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))))) :
    let h := μ₂ - μ₁
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let θ := discriminantDir h S
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂)
    ∃ C : ℝ, 0 < C ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖whiteningEstimator (uhat n) (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
              whiteningEstimator (uhat n) (fun i : Fin n ↦ X i.1 ω) -
            ‖θ‖⁻¹ • θ))
        atTop id (fun _ : ℕ ↦ P)
        (multivariateGaussian 0
          ((C * (τ / ‖θ‖ ^ 2)) •
            (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) ∧
      ∀ t : EuclideanSpace ℝ (Fin p), ‖t‖ = 1 → ⟪m, t⟫ = 0 →
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            -(1 + Real.sqrt (1 + β * τ))⁻¹ *
              ((fun ij : Fin p × Fin p ↦ (‖m‖⁻¹ • m).ofLp ij.1 * t.ofLp ij.2) ⬝ᵥ
                (Real.sqrt n •
                  (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - popCovMatrix μ_z)).vec) +
            Real.sqrt (1 + β * τ) *
              ⟪t, Real.sqrt n •
                (uhat n (whitenSample (fun i : Fin n ↦ z i.1 ω)) - ‖m‖⁻¹ • m)⟫)
          atTop id (fun _ : ℕ ↦ P) (gaussianReal 0 (Real.toNNReal C)) := by
  dsimp only
  obtain ⟨C, hC_pos, hC_X, hC_t⟩ := whitening_shortcut_asymptotic_var hα₂ hα hsum hμ hS
    huhat_meas hz huhat_norm huhat_orth hΛ_z hlim_z hrhat
  refine ⟨C, hC_pos, hC_X, fun t ht hmt ↦ ?_⟩
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
  set μ_z : Measure (EuclideanSpace ℝ (Fin p)) :=
    gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have hα₁ : 0 ≤ α₁ := (hα₂.trans hα).le
  have hβ : 0 ≤ mixtureBeta α₁ α₂ := mul_nonneg hα₁ hα₂.le
  have hC₂_symm : (popCovMatrix μ_z).IsSymm := by
    have hcov := cov_x hα₁ hα₂.le hsum m Matrix.PosSemidef.one
    exact Matrix.isHermitian_iff_isSymm.mp (hcov ▸ posDef_one_add_smul_vecMulVec m hβ).isHermitian
  have hvec_eq (n : ℕ) (ω : Ω) :
      ((fun ij : Fin p × Fin p ↦ (‖m‖⁻¹ • m).ofLp ij.1 * t.ofLp ij.2) ⬝ᵥ
          (Real.sqrt n •
            (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - popCovMatrix μ_z)).vec) =
        (‖m‖⁻¹ • m).ofLp ⬝ᵥ
          ((Real.sqrt n •
            (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - popCovMatrix μ_z)) *ᵥ t.ofLp) := by
    set M : Matrix (Fin p) (Fin p) ℝ :=
      Real.sqrt n • (sampleCovMatrix (fun i : Fin n ↦ z i.1 ω) - popCovMatrix μ_z)
    have hM_symm : M.IsSymm :=
      ((isSymm_sampleCovMatrix _).sub hC₂_symm).smul (Real.sqrt n)
    change (∑ ij : Fin p × Fin p, (‖m‖⁻¹ • m).ofLp ij.1 * t.ofLp ij.2 * M ij.2 ij.1) = _
    simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_symm.apply j i]; ring
  simp_rw [hvec_eq]
  exact hC_t t ht hmt

end WhiteningShortcut

end Papers.arxiv_2508_02412
