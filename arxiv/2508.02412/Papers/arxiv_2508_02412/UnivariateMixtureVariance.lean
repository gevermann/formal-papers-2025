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

public import Papers.arxiv_2508_02412.GaussianOrthogonalMoments

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Orthogonal-Complement Polynomial Covariance Under Standardized Mixtures

This module proves exact zero-mean and covariance-matrix formulas for orthogonal-complement
polynomial maps
$$G(\mathbf{z}) = \left(a_0 + a_1 \langle \mathbf{w}, \mathbf{z} \rangle +
  a_2 \langle \mathbf{w}, \mathbf{z} \rangle^2 +
  c \|\mathbf{Q}_{\mathbf{m}} \mathbf{z}\|^2\right) \mathbf{Q}_{\mathbf{m}} \mathbf{z}$$
under the standardized two-component Gaussian location mixture
$\mathbf{z} \sim \alpha_1 \mathcal{N}_p(-\alpha_2 \mathbf{m}, \mathbf{I}_p) +
\alpha_2 \mathcal{N}_p(\alpha_1 \mathbf{m}, \mathbf{I}_p)$.

## Main declarations

* `integral_orthComplProj_poly_gaussianLocationMixture_std`: exact mean zero
  $\mathrm{E}[G(\mathbf{z})] = \mathbf{0}$.
* `covMatrix_orthComplProj_poly_gaussianLocationMixture_std`: exact covariance matrix
  `TauCeti.covMatrix (μ_z.map G) = V • orthComplProjMatrix m` expressed via univariate standardized
  mixture expectations.

## Source correspondence

Supports Sections 4, 5, and 6 and Appendix A (`lines 1460–1466`, `1647–1654`, `1933–1938`) of
`main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

private lemma toEuclideanLin_ofLp_var {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma inner_eq_dotProduct_var {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_var {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_var, real_inner_self_eq_norm_sq]

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal m v) := by
  have hLp : MemLp (fun x : ℝ ↦ x) (k : ℝ≥0) (gaussianReal m v) :=
    memLp_id_gaussianReal' (μ := m) (v := v) (k : ℝ≥0) ENNReal.coe_ne_top
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h0 : MemLp (fun x : ℝ ↦ |x| ^ k) (((k : ℝ≥0) : ℝ≥0∞) / k) (gaussianReal m v) := by
      simpa using hLp.norm_rpow_div (k : ℝ≥0)
    have hdiv : (((k : ℝ≥0) : ℝ≥0∞) / k) = 1 :=
      ENNReal.div_self (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)
    rw [hdiv] at h0
    exact (memLp_one_iff_integrable.mp h0).mono (by fun_prop) (.of_forall fun x ↦ by simp)

/-- Exact mean-zero property for any orthogonal-complement polynomial map
$G(\mathbf{z}) = (a_0 + a_1 \langle\mathbf{w},\mathbf{z}\rangle +
a_2 \langle\mathbf{w},\mathbf{z}\rangle^2 + c \|\mathbf{Q}_{\mathbf{m}}\mathbf{z}\|^2)
\mathbf{Q}_{\mathbf{m}}\mathbf{z}$ under the centered standardized two-component Gaussian location
mixture $\mu_z$. -/
theorem integral_orthComplProj_poly_gaussianLocationMixture_std {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (a₀ a₁ a₂ c : ℝ) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let w := ‖m‖⁻¹ • m
    let Q := orthComplProjMatrix m
    let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
        Q.toEuclideanLin z
    ∫ z, G z ∂μ_z = 0 := by
  dsimp only
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set w := ‖m‖⁻¹ • m
  set Q := orthComplProjMatrix m
  let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
      Q.toEuclideanLin z
  by_cases hp : p ≤ 1
  · have hQ0 : Q = 0 := orthComplProjMatrix_eq_zero_of_le_one hp hm
    have hG0 : ∀ z, (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
        Q.toEuclideanLin z = 0 := fun z ↦ by simp [hQ0]
    simp [hG0]
  have hp2 : 2 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  let i₀ : Fin p := ⟨0, hp_pos⟩
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hp_pos hw
  obtain ⟨hO, hOz, hQm_repr, hQz_sq, hOm⟩ := orth_basis_rotation_props hp_pos hm b hb0
  obtain ⟨hG_cont, hG_mem⟩ :=
    integrable_orthComplProj_poly_gaussianLocationMixture hα₁ hα₂ m a₀ a₁ a₂ c
  have hG_mem' : MemLp G 2 μ_z := hG_mem
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have hG_int : Integrable G μ_z := hG_mem'.integrable one_le_two
  let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (b i).ofLp j
  have hOOt : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO
  let m' : EuclideanSpace ℝ (Fin p) := √(‖m‖ ^ 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have hmap_O :
      μ_z.map O.toEuclideanLin = gaussianLocationMixture α₁ α₂ (-α₂ • m') (α₁ • m') 1 := by
    have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) Matrix.PosSemidef.one
      O 0
    dsimp only [μ_z, m'] at h0 ⊢
    simp only [add_zero, map_smul, Matrix.mul_one, hOOt] at h0
    dsimp only [O] at h0
    rw [hOm] at h0
    exact h0
  have hcoord (k : Fin p) : ⟪b k, ∫ z, G z ∂μ_z⟫ = 0 := by
    have hcomm := ((innerSL ℝ (b k)).integral_comp_comm hG_int).symm
    simp only [innerSL_apply_apply] at hcomm
    rw [hcomm]
    have hinner_G (z : EuclideanSpace ℝ (Fin p)) :
        ⟪b k, G z⟫ = (a₀ + a₁ * ⟪b i₀, z⟫ + a₂ * ⟪b i₀, z⟫ ^ 2 +
          c * ∑ j ∈ Finset.univ.erase i₀, ⟪b j, z⟫ ^ 2) *
          (if k = i₀ then (0 : ℝ) else ⟪b k, z⟫) := by
      dsimp only [G]
      rw [inner_smul_right, hb0, hQz_sq z]
      have hQk : ⟪b k, Q.toEuclideanLin z⟫ = if k = i₀ then 0 else ⟪b k, z⟫ := by
        have hQz' : Q.toEuclideanLin z = ∑ j ∈ Finset.univ.erase i₀, ⟪b j, z⟫ • b j := by
          have h' := congrArg (WithLp.toLp 2) (hQm_repr z)
          simpa only [← toEuclideanLin_ofLp_var, WithLp.toLp_ofLp] using h'
        rw [hQz', inner_sum]
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
        by_cases hk : k = i₀
        · subst hk; simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun j hj ↦ by
            have hj' : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hj']
        · simp only [hk, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hm'; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hm'
      rw [hQk, mul_comm]
    by_cases hk : k = i₀
    · simp_rw [hinner_G, hk]; simp
    · let g₀ : ℝ → ℝ := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
      let f_y : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
        (g₀ (y.ofLp i₀) + c * ∑ j ∈ Finset.univ.erase i₀, y.ofLp j ^ 2) * y.ofLp k
      have hG_pull : (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪b k, G z⟫) =
          fun z ↦ f_y (O.toEuclideanLin z) := by
        ext z; dsimp only [f_y, g₀, O]; rw [hinner_G z]
        simp only [hk, ↓reduceIte]
        simp_rw [← hOz]
      have hcont_y : Continuous f_y := by
        have hproj (j : Fin p) : Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ y.ofLp j) :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
        fun_prop
      rw [hG_pull,
        ← integral_map (LinearMap.continuous_of_finiteDimensional O.toEuclideanLin).aemeasurable
          hcont_y.aestronglyMeasurable, hmap_O]
      have hint_comp (v : EuclideanSpace ℝ (Fin p)) :
          Integrable f_y (multivariateGaussian v 1) := by
        refine (memLp_of_norm_le_pow_multivariateGaussian v 1 2 hcont_y.aestronglyMeasurable
          (C := |a₀| + |a₁| + |a₂| + |c| * p + 1) (d := 3) fun y ↦ ?_).integrable one_le_two
        have hp_le (j : Fin p) : |y.ofLp j| ≤ ‖y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y j)
        have hsum_le : ∑ j ∈ Finset.univ.erase i₀, y.ofLp j ^ 2 ≤ p * ‖y‖ ^ 2 := by
          have h1 : ∀ j ∈ Finset.univ.erase i₀, y.ofLp j ^ 2 ≤ ‖y‖ ^ 2 := fun j _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp_le j) 2
          calc ∑ j ∈ Finset.univ.erase i₀, y.ofLp j ^ 2
              ≤ ∑ _j ∈ Finset.univ.erase i₀, ‖y‖ ^ 2 := Finset.sum_le_sum h1
            _ = ((Finset.univ.erase i₀).card : ℝ) * ‖y‖ ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ p * ‖y‖ ^ 2 := by
                  gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
        have htri : |f_y y| ≤
            (|a₀| + |a₁| * ‖y‖ + |a₂| * ‖y‖ ^ 2 + |c| * (p * ‖y‖ ^ 2)) * ‖y‖ := by
          dsimp only [f_y, g₀]
          rw [abs_mul]
          refine mul_le_mul ?_ (hp_le k) (abs_nonneg _) (by positivity)
          have t1 := (abs_add_le (a₀ + a₁ * y.ofLp i₀ + a₂ * y.ofLp i₀ ^ 2)
            (c * ∑ j ∈ Finset.univ.erase i₀, y.ofLp j ^ 2)).trans
            (add_le_add ((abs_add_le (a₀ + a₁ * y.ofLp i₀) (a₂ * y.ofLp i₀ ^ 2)).trans
              (add_le_add (abs_add_le a₀ (a₁ * y.ofLp i₀)) le_rfl)) le_rfl)
          have hsq0 : |y.ofLp i₀| ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hp_le i₀) 2
          have hnn_sum : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, y.ofLp j ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hnn_sum] at t1
          nlinarith [norm_nonneg y, abs_nonneg a₁, abs_nonneg a₂, abs_nonneg c, hp_le i₀]
        rw [Real.norm_eq_abs]
        have hnn_y := norm_nonneg y
        have hnn_c : 0 ≤ |a₂| := abs_nonneg _; have hnn_d : 0 ≤ |c| := abs_nonneg _
        have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        have h1 : ‖y‖ ≤ (1 + ‖y‖) ^ 3 := by nlinarith [sq_nonneg ‖y‖]
        have h2 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 3 := by nlinarith [sq_nonneg ‖y‖]
        have h3 : ‖y‖ ^ 3 ≤ (1 + ‖y‖) ^ 3 := pow_le_pow_left₀ hnn_y (by linarith) 3
        have hcomb : (|a₀| + |a₁| * ‖y‖ + |a₂| * ‖y‖ ^ 2 + |c| * (p * ‖y‖ ^ 2)) * ‖y‖ ≤
            (|a₀| + |a₁| + |a₂| + |c| * p + 1) * (1 + ‖y‖) ^ 3 := by
          calc (|a₀| + |a₁| * ‖y‖ + |a₂| * ‖y‖ ^ 2 + |c| * (p * ‖y‖ ^ 2)) * ‖y‖
              = |a₀| * ‖y‖ + |a₁| * ‖y‖ ^ 2 + (|a₂| + |c| * p) * ‖y‖ ^ 3 := by ring
            _ ≤ |a₀| * (1 + ‖y‖) ^ 3 + |a₁| * (1 + ‖y‖) ^ 3 +
                  (|a₂| + |c| * p) * (1 + ‖y‖) ^ 3 := by gcongr
            _ ≤ (|a₀| + |a₁| + |a₂| + |c| * p + 1) * (1 + ‖y‖) ^ 3 := by
                linarith [show (0 : ℝ) ≤ (1 + ‖y‖) ^ 3 by positivity]
        exact htri.trans hcomb
      rw [integral_gaussianLocationMixture_of_integrable hα₁ hα₂ (hint_comp _) (hint_comp _)]
      have heval_pi (r₀ : ℝ) :
          ∫ y : EuclideanSpace ℝ (Fin p), f_y y
            ∂(multivariateGaussian (r₀ • EuclideanSpace.single i₀ (1 : ℝ)) 1) = 0 := by
        rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
          integral_map (WithLp.measurable_toLp 2 _).aemeasurable hcont_y.aestronglyMeasurable]
        have hpi_eq : (fun i : Fin p ↦
            gaussianReal ((r₀ • EuclideanSpace.single i₀ (1 : ℝ)) i) 1) =
            fun i ↦ gaussianReal (if i = i₀ then r₀ else 0) 1 := by
          ext i
          have hsing : (EuclideanSpace.single i₀ (1 : ℝ)) i = if i = i₀ then 1 else 0 := by
            have h1 := EuclideanSpace.inner_single_left i (1 : ℝ)
              (EuclideanSpace.single i₀ (1 : ℝ))
            simp only [starRingEnd_apply, star_trivial, one_mul] at h1
            rw [← h1, orthonormal_iff_ite.mp
              (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p))]
          simp only [PiLp.smul_apply, hsing, smul_eq_mul]
          split_ifs <;> simp [*]
        rw [hpi_eq]
        have hg₀_int : Integrable g₀ (gaussianReal r₀ 1) :=
          ((integrable_const a₀).add
            ((integrable_pow_gaussianReal r₀ 1 1).const_mul a₁ |>.congr
              (.of_forall fun _ ↦ by simp))).add
            ((integrable_pow_gaussianReal r₀ 1 2).const_mul a₂)
        exact integral_pi_orth_mean_zero r₀ i₀ k hk g₀ hg₀_int c
      have hm1_eq : -α₂ • m' = (-α₂ * √(‖m‖ ^ 2)) • EuclideanSpace.single i₀ (1 : ℝ) := by
        dsimp only [m']; rw [smul_smul]
      have hm2_eq : α₁ • m' = (α₁ * √(‖m‖ ^ 2)) • EuclideanSpace.single i₀ (1 : ℝ) := by
        dsimp only [m']; rw [smul_smul]
      rw [hm1_eq, hm2_eq, heval_pi, heval_pi]; simp
  rw [← b.sum_repr (∫ z, G z ∂μ_z)]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [b.repr_apply_apply, hcoord k, zero_smul]

/-- Exact covariance matrix `TauCeti.covMatrix (μ_z.map G) = V • orthComplProjMatrix m` for
orthogonal-complement polynomial maps $G(\mathbf{z}) = (a_0 + a_1 \langle\mathbf{w},\mathbf{z}
\rangle + a_2 \langle\mathbf{w},\mathbf{z}\rangle^2 + c \|\mathbf{Q}_{\mathbf{m}}\mathbf{z}\|^2)
\mathbf{Q}_{\mathbf{m}}\mathbf{z}$ under the standardized mixture $\mu_z$. -/
theorem covMatrix_orthComplProj_poly_gaussianLocationMixture_std {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (a₀ a₁ a₂ c : ℝ) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let w := ‖m‖⁻¹ • m
    let Q := orthComplProjMatrix m
    let τ := ‖m‖ ^ 2
    let μ_x := gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1
    let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
        Q.toEuclideanLin z
    let V : ℝ :=
      (∫ x : ℝ, (a₀ + a₁ * x + a₂ * x ^ 2) ^ 2 ∂μ_x) +
        2 * c * ((p : ℝ) + 1) * (∫ x : ℝ, a₀ + a₁ * x + a₂ * x ^ 2 ∂μ_x) +
        c ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 3))
    TauCeti.covMatrix (μ_z.map G) = V • Q := by
  dsimp only
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set w := ‖m‖⁻¹ • m
  set Q := orthComplProjMatrix m
  set τ := ‖m‖ ^ 2
  set μ_x := gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1
  let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
      Q.toEuclideanLin z
  let V : ℝ :=
    (∫ x : ℝ, (a₀ + a₁ * x + a₂ * x ^ 2) ^ 2 ∂μ_x) +
      2 * c * ((p : ℝ) + 1) * (∫ x : ℝ, a₀ + a₁ * x + a₂ * x ^ 2 ∂μ_x) +
      c ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 3))
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  obtain ⟨hG_cont, hG_mem⟩ :=
    integrable_orthComplProj_poly_gaussianLocationMixture hα₁ hα₂ m a₀ a₁ a₂ c
  by_cases hp : p ≤ 1
  · have hQ0 : Q = 0 := orthComplProjMatrix_eq_zero_of_le_one hp hm
    have hG0 : ∀ z, G z = 0 := fun z ↦ by simp [G, hQ0]
    have hcov0 : TauCeti.covMatrix (μ_z.map G) = 0 := by
      ext r s
      have hcov := ProbabilityTheory.covMatrix_map_apply hG_mem r s
      dsimp only at hcov
      change TauCeti.covMatrix (μ_z.map G) r s = 0
      have hzero_fun (q : Fin p) :
          (fun ω : EuclideanSpace ℝ (Fin p) ↦
            ((a₀ + a₁ * ⟪‖m‖⁻¹ • m, ω⟫ + a₂ * ⟪‖m‖⁻¹ • m, ω⟫ ^ 2 +
              c * ‖(orthComplProjMatrix m).toEuclideanLin ω‖ ^ 2) •
                (orthComplProjMatrix m).toEuclideanLin ω).ofLp q) = fun _ ↦ 0 := by
        ext ω
        have h := hG0 ω
        dsimp only [G, w, Q] at h
        rw [h, WithLp.ofLp_zero]
        rfl
      rw [hcov, hzero_fun r, ProbabilityTheory.covariance_const_left]
    rw [hcov0, hQ0, smul_zero]
  have hp2 : 2 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  let i₀ : Fin p := ⟨0, hp_pos⟩
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hp_pos hw
  obtain ⟨hO, hOz, hQm_repr, hQz_sq, hOm⟩ := orth_basis_rotation_props hp_pos hm b hb0
  have hG_mem' : MemLp G 2 μ_z := hG_mem
  have hG_int : Integrable G μ_z := hG_mem'.integrable one_le_two
  have hmean0 : ∫ z, G z ∂μ_z = 0 :=
    integral_orthComplProj_poly_gaussianLocationMixture_std hα₁ hα₂ hsum hm a₀ a₁ a₂ c
  have hcoord_mean0 (r : Fin p) : ∫ z, (G z).ofLp r ∂μ_z = 0 := by
    have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hG_int).symm
    change (∫ z, G z ∂μ_z).ofLp r = _ at hproj
    rw [hmean0, WithLp.ofLp_zero] at hproj
    exact hproj.symm
  have hcoord_mem (q : Fin p) : MemLp (fun z ↦ (G z).ofLp q) 2 μ_z :=
    hG_mem'.mono ((EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hG_cont).aestronglyMeasurable
      (.of_forall fun z ↦ PiLp.norm_apply_le (G z) q)
  have hcov_entry (r s : Fin p) :
      TauCeti.covMatrix (μ_z.map G) r s = ∫ z, (G z).ofLp r * (G z).ofLp s ∂μ_z := by
    have hcov := ProbabilityTheory.covMatrix_map_apply hG_mem r s
    dsimp only at hcov
    rw [hcov, ProbabilityTheory.covariance_eq_sub (hcoord_mem r) (hcoord_mem s),
      hcoord_mean0 r, hcoord_mean0 s, mul_zero, sub_zero]
    rfl
  have hint_prod (r s : Fin p) : Integrable (fun z ↦ (G z).ofLp r * (G z).ofLp s) μ_z :=
    (hcoord_mem r).integrable_mul (hcoord_mem s)
  have hquad_cov (u v : EuclideanSpace ℝ (Fin p)) :
      u.ofLp ⬝ᵥ (TauCeti.covMatrix (μ_z.map G) *ᵥ v.ofLp) =
        ∫ z, ⟪u, G z⟫ * ⟪v, G z⟫ ∂μ_z := by
    have hsum_eq : u.ofLp ⬝ᵥ (TauCeti.covMatrix (μ_z.map G) *ᵥ v.ofLp) =
        ∑ r : Fin p, ∑ s : Fin p, (u.ofLp r * v.ofLp s) *
          ∫ z, (G z).ofLp r * (G z).ofLp s ∂μ_z := by
      simp only [dotProduct, Matrix.mulVec, hcov_entry, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have heq_fun : (fun z ↦ ⟪u, G z⟫ * ⟪v, G z⟫) =
        fun z ↦ ∑ r : Fin p, ∑ s : Fin p, (u.ofLp r * v.ofLp s) *
          ((G z).ofLp r * (G z).ofLp s) := by
      ext z
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_eq, heq_fun, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
      (hint_prod r s).const_mul _]
    simp_rw [integral_finsetSum _ fun s _ ↦ (hint_prod _ s).const_mul _, integral_const_mul]
  let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (b i).ofLp j
  have hOOt : O * Oᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hO
  let m' : EuclideanSpace ℝ (Fin p) := √τ • EuclideanSpace.single i₀ (1 : ℝ)
  have hmap_O :
      μ_z.map O.toEuclideanLin = gaussianLocationMixture α₁ α₂ (-α₂ • m') (α₁ • m') 1 := by
    have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) Matrix.PosSemidef.one
      O 0
    dsimp only [μ_z, m'] at h0 ⊢
    simp only [add_zero, map_smul, Matrix.mul_one, hOOt] at h0
    dsimp only [O] at h0
    rw [hOm] at h0
    exact h0
  have hQz' (z : EuclideanSpace ℝ (Fin p)) :
      Q.toEuclideanLin z = ∑ j ∈ Finset.univ.erase i₀, ⟪b j, z⟫ • b j := by
    have h' := congrArg (WithLp.toLp 2) (hQm_repr z)
    simpa only [← toEuclideanLin_ofLp_var, WithLp.toLp_ofLp] using h'
  have hQk (k : Fin p) (z : EuclideanSpace ℝ (Fin p)) :
      ⟪b k, Q.toEuclideanLin z⟫ = if k = i₀ then 0 else ⟪b k, z⟫ := by
    rw [hQz', inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hk : k = i₀
    · subst hk; simp only [↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hm'; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hm'
  have hbasis_match (j l : Fin p) :
      (b j).ofLp ⬝ᵥ (TauCeti.covMatrix (μ_z.map G) *ᵥ (b l).ofLp) =
        (b j).ofLp ⬝ᵥ ((V • Q) *ᵥ (b l).ofLp) := by
    rw [hquad_cov]
    have hrhs : (b j).ofLp ⬝ᵥ ((V • Q) *ᵥ (b l).ofLp) =
        if j = i₀ ∨ l = i₀ then 0 else if j = l then V else 0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← toEuclideanLin_ofLp_var,
        ← inner_eq_dotProduct_var, hQk j (b l), orthonormal_iff_ite.mp b.orthonormal j l]
      by_cases hj : j = i₀ <;> by_cases hl : l = i₀ <;> by_cases hjl : j = l <;>
        simp [hj, hl, hjl]
    rw [hrhs]
    by_cases hjl0 : j = i₀ ∨ l = i₀
    · simp only [hjl0, ↓reduceIte]
      have hzero_int (z : EuclideanSpace ℝ (Fin p)) : ⟪b j, G z⟫ * ⟪b l, G z⟫ = 0 := by
        dsimp only [G]
        rw [inner_smul_right, inner_smul_right, hQk j, hQk l]
        rcases hjl0 with rfl | rfl <;> simp
      simp [hzero_int]
    simp only [hjl0, ↓reduceIte]
    push Not at hjl0
    rcases hjl0 with ⟨hj, hl⟩
    let g₀ : ℝ → ℝ := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
    let f_y : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
      (g₀ (y.ofLp i₀) + c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2) ^ 2 *
        y.ofLp j * y.ofLp l
    have hpull : (fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪b j, G z⟫ * ⟪b l, G z⟫) =
        fun z ↦ f_y (O.toEuclideanLin z) := by
      ext z; dsimp only [f_y, G, g₀, O]
      rw [inner_smul_right, inner_smul_right, hQk j, hQk l]
      simp only [hj, hl, ↓reduceIte]
      dsimp only [w, Q]
      rw [show ‖m‖⁻¹ • m = b i₀ from hb0.symm, hQz_sq z]
      dsimp only [i₀]
      simp_rw [← hOz]
      ring
    have hcont_f : Continuous f_y := by
      have hproj (r : Fin p) : Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ y.ofLp r) :=
        (EuclideanSpace.proj (𝕜 := ℝ) r).continuous
      fun_prop
    have hint_comp (v : EuclideanSpace ℝ (Fin p)) :
        Integrable f_y (multivariateGaussian v 1) := by
      let B : ℝ := |a₀| + |a₁| + |a₂| + |c| * p + 1
      refine (memLp_of_norm_le_pow_multivariateGaussian v 1 2 hcont_f.aestronglyMeasurable
        (C := B ^ 2) (d := 6) fun y ↦ ?_).integrable one_le_two
      have hp_le (r : Fin p) : |y.ofLp r| ≤ ‖y‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y r)
      have hsum_le : ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2 ≤ p * ‖y‖ ^ 2 := by
        have h1 : ∀ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2 ≤ ‖y‖ ^ 2 := fun r _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp_le r) 2
        calc ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2
            ≤ ∑ _r ∈ Finset.univ.erase i₀, ‖y‖ ^ 2 := Finset.sum_le_sum h1
          _ = ((Finset.univ.erase i₀).card : ℝ) * ‖y‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ p * ‖y‖ ^ 2 := by
              gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
      have hlin : |g₀ (y.ofLp i₀) + c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2| ≤
          B * (1 + ‖y‖) ^ 2 := by
        dsimp only [g₀]
        have t1 := (abs_add_le (a₀ + a₁ * y.ofLp i₀ + a₂ * y.ofLp i₀ ^ 2)
          (c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2)).trans
          (add_le_add ((abs_add_le (a₀ + a₁ * y.ofLp i₀) (a₂ * y.ofLp i₀ ^ 2)).trans
            (add_le_add (abs_add_le a₀ (a₁ * y.ofLp i₀)) le_rfl)) le_rfl)
        have hsq0 : |y.ofLp i₀| ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hp_le i₀) 2
        have hnn_sum : 0 ≤ ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hnn_sum] at t1
        calc |a₀ + a₁ * y.ofLp i₀ + a₂ * y.ofLp i₀ ^ 2 +
                c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2|
            ≤ |a₀| + |a₁| * |y.ofLp i₀| + |a₂| * |y.ofLp i₀| ^ 2 +
                |c| * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2 := t1
          _ ≤ |a₀| + |a₁| * ‖y‖ + |a₂| * ‖y‖ ^ 2 + |c| * (p * ‖y‖ ^ 2) := by
                have hc1 : |a₁| * |y.ofLp i₀| ≤ |a₁| * ‖y‖ :=
                  mul_le_mul_of_nonneg_left (hp_le i₀) (abs_nonneg _)
                have hc2 : |a₂| * |y.ofLp i₀| ^ 2 ≤ |a₂| * ‖y‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq0 (abs_nonneg _)
                have hc3 : |c| * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2 ≤ |c| * (p * ‖y‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
                linarith
          _ ≤ |a₀| * (1 + ‖y‖) ^ 2 + |a₁| * (1 + ‖y‖) ^ 2 +
                |a₂| * (1 + ‖y‖) ^ 2 + |c| * p * (1 + ‖y‖) ^ 2 := by
                have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
                have h2 : ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
                have h3 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
                have hcp : 0 ≤ |c| * (p : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg p)
                nlinarith [abs_nonneg a₀, abs_nonneg a₁, abs_nonneg a₂]
          _ ≤ B * (1 + ‖y‖) ^ 2 := by
                dsimp only [B]
                have hp2' : 0 ≤ (1 + ‖y‖) ^ 2 := sq_nonneg _
                linarith
      have hsq : |g₀ (y.ofLp i₀) + c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2| ^ 2 ≤
          B ^ 2 * (1 + ‖y‖) ^ 4 := by
        calc _ ≤ (B * (1 + ‖y‖) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlin 2
          _ = B ^ 2 * (1 + ‖y‖) ^ 4 := by ring
      have hprod_le : |y.ofLp j| * |y.ofLp l| ≤ (1 + ‖y‖) ^ 2 := by
        nlinarith [hp_le j, hp_le l, norm_nonneg y, abs_nonneg (y.ofLp j), abs_nonneg (y.ofLp l)]
      dsimp only [f_y]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      calc (|g₀ (y.ofLp i₀) + c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2| ^ 2 * |y.ofLp j|) *
            |y.ofLp l|
          = |g₀ (y.ofLp i₀) + c * ∑ r ∈ Finset.univ.erase i₀, y.ofLp r ^ 2| ^ 2 *
              (|y.ofLp j| * |y.ofLp l|) := by ring
        _ ≤ (B ^ 2 * (1 + ‖y‖) ^ 4) * (1 + ‖y‖) ^ 2 :=
            mul_le_mul hsq hprod_le (by positivity) (by positivity)
        _ = B ^ 2 * (1 + ‖y‖) ^ 6 := by ring
    rw [hpull,
      ← integral_map (LinearMap.continuous_of_finiteDimensional O.toEuclideanLin).aemeasurable
        hcont_f.aestronglyMeasurable,
      hmap_O,
      integral_gaussianLocationMixture_of_integrable hα₁ hα₂ (hint_comp _) (hint_comp _)]
    have heval_pi (r₀ : ℝ) :
        ∫ y : EuclideanSpace ℝ (Fin p), f_y y
            ∂(multivariateGaussian (r₀ • EuclideanSpace.single i₀ (1 : ℝ)) 1) =
          if j = l then
            (∫ t : ℝ, g₀ t ^ 2 ∂(gaussianReal r₀ 1)) +
              2 * c * ((p : ℝ) + 1) * (∫ t : ℝ, g₀ t ∂(gaussianReal r₀ 1)) +
              c ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 3))
          else 0 := by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        integral_map (WithLp.measurable_toLp 2 _).aemeasurable hcont_f.aestronglyMeasurable]
      have hpi_eq : (fun i : Fin p ↦
          gaussianReal ((r₀ • EuclideanSpace.single i₀ (1 : ℝ)) i) 1) =
          fun i ↦ gaussianReal (if i = i₀ then r₀ else 0) 1 := by
        ext i
        have hsing : (EuclideanSpace.single i₀ (1 : ℝ)) i = if i = i₀ then 1 else 0 := by
          have h1 := EuclideanSpace.inner_single_left i (1 : ℝ) (EuclideanSpace.single i₀ (1 : ℝ))
          simp only [starRingEnd_apply, star_trivial, one_mul] at h1
          rw [← h1, orthonormal_iff_ite.mp
            (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p))]
        simp only [PiLp.smul_apply, hsing, smul_eq_mul]
        split_ifs <;> simp [*]
      rw [hpi_eq]
      have hg₀1 : Integrable g₀ (gaussianReal r₀ 1) :=
        ((integrable_const a₀).add ((integrable_pow_gaussianReal r₀ 1 1).const_mul a₁ |>.congr
          (.of_forall fun _ ↦ by simp))).add ((integrable_pow_gaussianReal r₀ 1 2).const_mul a₂)
      have hg₀2 : Integrable (fun t ↦ g₀ t ^ 2) (gaussianReal r₀ 1) := by
        have hrew : (fun t : ℝ ↦ g₀ t ^ 2) = fun t ↦
            a₀ ^ 2 + 2 * a₀ * a₁ * t ^ 1 + (a₁ ^ 2 + 2 * a₀ * a₂) * t ^ 2 +
            2 * a₁ * a₂ * t ^ 3 + a₂ ^ 2 * t ^ 4 := by ext t; dsimp only [g₀]; ring
        rw [hrew]
        exact (((((integrable_const _).add
          ((integrable_pow_gaussianReal r₀ 1 1).const_mul _)).add
          ((integrable_pow_gaussianReal r₀ 1 2).const_mul _)).add
          ((integrable_pow_gaussianReal r₀ 1 3).const_mul _)).add
          ((integrable_pow_gaussianReal r₀ 1 4).const_mul _))
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte]
        have hsq_eq : (fun x : Fin p → ℝ ↦ f_y (WithLp.toLp 2 x)) =
            fun x ↦ (g₀ (x i₀) + c * ∑ r ∈ Finset.univ.erase i₀, x r ^ 2) ^ 2 * x j ^ 2 := by
          ext x; dsimp only [f_y]; ring
        rw [hsq_eq]
        exact integral_pi_orth_diag hp2 r₀ i₀ j hj g₀ hg₀1 hg₀2 c
      · simp only [hjl, ↓reduceIte]
        have hfun_off : (fun x : Fin p → ℝ ↦ f_y (WithLp.toLp 2 x)) =
            fun x ↦ (g₀ (x i₀) + c * ∑ r ∈ Finset.univ.erase i₀, x r ^ 2) ^ 2 * x j * x l := by
          ext x; rfl
        rw [hfun_off]
        exact integral_pi_orth_offdiag_zero r₀ i₀ j l hj hl hjl g₀ hg₀1 hg₀2 c
    have hm1_eq : -α₂ • m' = (-α₂ * √τ) • EuclideanSpace.single i₀ (1 : ℝ) := by
      dsimp only [m']; rw [smul_smul]
    have hm2_eq : α₁ • m' = (α₁ * √τ) • EuclideanSpace.single i₀ (1 : ℝ) := by
      dsimp only [m']; rw [smul_smul]
    rw [hm1_eq, hm2_eq, heval_pi, heval_pi]
    by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte]
      have hg₁_int (r₀ : ℝ) :
          Integrable (fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2) (gaussianReal r₀ 1) :=
        ((integrable_const a₀).add ((integrable_pow_gaussianReal r₀ 1 1).const_mul a₁ |>.congr
          (.of_forall fun _ ↦ by simp))).add ((integrable_pow_gaussianReal r₀ 1 2).const_mul a₂)
      have hg₂_int (r₀ : ℝ) :
          Integrable (fun t ↦ (a₀ + a₁ * t + a₂ * t ^ 2) ^ 2) (gaussianReal r₀ 1) := by
        have hrew : (fun t : ℝ ↦ (a₀ + a₁ * t + a₂ * t ^ 2) ^ 2) = fun t ↦
            a₀ ^ 2 + 2 * a₀ * a₁ * t ^ 1 + (a₁ ^ 2 + 2 * a₀ * a₂) * t ^ 2 +
            2 * a₁ * a₂ * t ^ 3 + a₂ ^ 2 * t ^ 4 := by ext t; ring
        rw [hrew]
        exact (((((integrable_const _).add
          ((integrable_pow_gaussianReal r₀ 1 1).const_mul _)).add
          ((integrable_pow_gaussianReal r₀ 1 2).const_mul _)).add
          ((integrable_pow_gaussianReal r₀ 1 3).const_mul _)).add
          ((integrable_pow_gaussianReal r₀ 1 4).const_mul _))
      have hx1 : ∫ t : ℝ, a₀ + a₁ * t + a₂ * t ^ 2 ∂μ_x =
          α₁ * (∫ t : ℝ, g₀ t ∂(gaussianReal (-α₂ * √τ) 1)) +
          α₂ * (∫ t : ℝ, g₀ t ∂(gaussianReal (α₁ * √τ) 1)) := by
        dsimp only [μ_x]
        rw [gaussianRealLocationMixture_def,
          integral_add_measure (Integrable.smul_measure (hg₁_int _) ENNReal.ofReal_ne_top)
            (Integrable.smul_measure (hg₁_int _) ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hα₁,
          ENNReal.toReal_ofReal hα₂, smul_eq_mul, smul_eq_mul]
      have hx2 : ∫ t : ℝ, (a₀ + a₁ * t + a₂ * t ^ 2) ^ 2 ∂μ_x =
          α₁ * (∫ t : ℝ, g₀ t ^ 2 ∂(gaussianReal (-α₂ * √τ) 1)) +
          α₂ * (∫ t : ℝ, g₀ t ^ 2 ∂(gaussianReal (α₁ * √τ) 1)) := by
        dsimp only [μ_x]
        rw [gaussianRealLocationMixture_def,
          integral_add_measure (Integrable.smul_measure (hg₂_int _) ENNReal.ofReal_ne_top)
            (Integrable.smul_measure (hg₂_int _) ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hα₁,
          ENNReal.toReal_ofReal hα₂, smul_eq_mul, smul_eq_mul]
      dsimp only [V]
      rw [hx1, hx2]
      linear_combination (c ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 3))) * hsum
    · simp [hjl]
  have hcol_eq (l : Fin p) :
      TauCeti.covMatrix (μ_z.map G) *ᵥ (b l).ofLp = (V • Q) *ᵥ (b l).ofLp := by
    have hvec : WithLp.toLp 2 (TauCeti.covMatrix (μ_z.map G) *ᵥ (b l).ofLp) =
        WithLp.toLp 2 ((V • Q) *ᵥ (b l).ofLp) := by
      rw [← b.sum_repr (WithLp.toLp 2 (TauCeti.covMatrix (μ_z.map G) *ᵥ (b l).ofLp)),
        ← b.sum_repr (WithLp.toLp 2 ((V • Q) *ᵥ (b l).ofLp))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [b.repr_apply_apply, inner_eq_dotProduct_var]
      rw [hbasis_match j l]
    exact congrArg WithLp.ofLp hvec
  ext r s
  have hact (v : EuclideanSpace ℝ (Fin p)) :
      TauCeti.covMatrix (μ_z.map G) *ᵥ v.ofLp = (V • Q) *ᵥ v.ofLp := by
    have hrepr : v = ∑ l : Fin p, b.repr v l • b l := (b.sum_repr v).symm
    conv_lhs => rw [hrepr, WithLp.ofLp_sum, Matrix.mulVec_sum]
    conv_rhs => rw [hrepr, WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hcol_eq l]
  have h1 := congrFun (hact (WithLp.toLp 2 (Pi.single s (1 : ℝ)))) r
  change (TauCeti.covMatrix (μ_z.map G) *ᵥ Pi.single s (1 : ℝ)) r =
    ((V • Q) *ᵥ Pi.single s (1 : ℝ)) r at h1
  simpa [Matrix.mulVec, Pi.single_apply] using h1

end Papers.arxiv_2508_02412
