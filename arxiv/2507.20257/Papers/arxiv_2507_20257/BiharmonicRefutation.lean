module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import Papers.arxiv_2507_20257.BiharmonicSupersolution
public import Papers.arxiv_2507_20257.ConcreteParabolicModel

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Case-2 Refutation of Theorem 3.2 at Higher Order ($m = 2 > 1$, $N = 5 > 2m$)

Joint intended-domain non-vacuity witness and standard-Lean-axioms refutation of Theorem 3.2
(`NODEA_FB_SSG_25.tex:529-539`, `arXiv:2507.20257v1`) for order $m = 2 > 1$ and dimension
$N = 5 > 2m = 4$ on `unitBall5` ($B(0, 1) \subset \mathbb{R}^5$) with `biharmonicEllipticForm`:

1. Orthogonal decomposition in $H_0^2(B(0, 1))$ into the principal eigenspace
   `biharmonicFirstEigenspace` and its $L^2$-orthogonal complement
   `biharmonicOrthogonalSubmodule`, plus strict spectral gap
   `biharmonicPrincipalEigenvalue 5 unitBall5 < biharmonicNextEigenvalue`.
2. Joint non-vacuity witness `exists_theorem32_standing_hypotheses_model` realizing every standing
   Section 1 and Section 3 hypothesis of Theorem 3.2 simultaneously (`m = 2 > 1`, `N = 5 > 4`,
   coercive symmetric `pA`, `lam₀ > 0`, `0 < a₀ ≤ a ≤ a₁`, `Monotone a`, Lipschitz `a`,
   `\eqref{CCondf1}` (`(6)`), `\eqref{CCCCCondf2}` (`(8)`) with
   `0 < firstEigenvalue 5 2 unitBall5 pA C₀` and
   `0 < firstEigenvalue 5 2 unitBall5 pA (lam₀ + C₀)`, `\eqref{Eaaaat}` (`(18)`),
   `\eqref{EDswa}` (`(19)`), `a 0 * μ₁ < c₀`, `IsNormCoercive nonlocalEnergy`, a nontrivial
   global minimizer `u₀ ≠ 0`, and a nontrivial bounded positive weak supersolution
   `u_bar ∈ [0, 1]` satisfying the weak supersolution inequality against all nonnegative test
   functions in `𝓓(unitBall5, ℝ)` and `H_0^2(unitBall5)`).
3. Case-2 refutation theorem `refutes_theorem32_orderInterval_biharmonic` proving under those same
   joint standing and local hypotheses that no nontrivial nonnegative weak solution `u` exists in
   the order interval `[0, u_bar]`.

## Main declarations

- `Papers.arxiv_2507_20257.biharmonicFirstEigenspace`,
  `Papers.arxiv_2507_20257.mem_biharmonicFirstEigenspace_iff`,
  `Papers.arxiv_2507_20257.biharmonicFirstEigenspaceL2`,
  `Papers.arxiv_2507_20257.biharmonicOrthogonalSubmodule`,
  `Papers.arxiv_2507_20257.biharmonicNextEigenvalue`,
  `Papers.arxiv_2507_20257.biharmonicPrincipalEigenvalue_lt_biharmonicNextEigenvalue`
- `Papers.arxiv_2507_20257.exists_theorem32_standing_hypotheses_model`
- `Papers.arxiv_2507_20257.refutes_theorem32_orderInterval_biharmonic`

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1 (`lines 77–184`) and Section 3, Theorem 3.2 (`lines 529–539`): disproof for $m > 1$,
  $N > 2m$ under all standing assumptions.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2507_20257/README.md`
(`## Refuted Key Results`). Theorem 3.2 is false as stated for $m > 1$: even when all standing
hypotheses and a positive bounded weak supersolution $\overline{u} \in H_0^2(\Omega)$ hold, the
nonlocal Kirchhoff factor $a(\langle (A + \lambda_0 I) u, u \rangle)$ can equal $a_1$ on
$\overline{u}$ (making $\overline{u}$ a weak supersolution) while dropping to $a_0$ on the entire
order interval $[0, \overline{u}]$ below the resonance threshold $a_0 \mu_1 < \kappa < a_0 \mu_2$,
forbidding any nontrivial weak solution inside $[0, \overline{u}]$.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace

/-! ### 1. Geometry helpers, principal eigenspace, and strict spectral gap -/

section SpectralGap

private lemma unitBall5_nonempty : (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))).Nonempty := by
  rw [unitBall5_def]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩

private lemma unitBall5_bounded : IsBounded (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))) := by
  rw [unitBall5_def]; exact Metric.isBounded_ball

private lemma unitBall5_subset_ball :
    (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))) ⊆ Metric.ball 0 1 := by
  rw [unitBall5_def]; exact Subset.rfl

private lemma mem_unitBall5_norm_lt {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))) : ‖x‖ < 1 := by
  rw [unitBall5_def] at hx
  change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1 at hx
  rwa [Metric.mem_ball, dist_zero_right] at hx

private lemma biharmonicEllipticForm_smul_left (c : ℝ)
    (u v : TauCeti.Wkp0 volume unitBall5 2 2) :
    biharmonicEllipticForm 5 unitBall5 (c • u) v =
      c * biharmonicEllipticForm 5 unitBall5 u v := by
  simpa only [ellipticForm_apply, zero_mul, add_zero] using
    ellipticForm_smul_left (biharmonicEllipticForm 5 unitBall5) 0 c u v

private lemma biharmonicEllipticForm_smul_right (c : ℝ)
    (u v : TauCeti.Wkp0 volume unitBall5 2 2) :
    biharmonicEllipticForm 5 unitBall5 u (c • v) =
      c * biharmonicEllipticForm 5 unitBall5 u v := by
  simpa only [ellipticForm_apply, zero_mul, add_zero] using
    ellipticForm_smul_right (biharmonicEllipticForm 5 unitBall5) 0 c u v

private noncomputable def biharmonicEigDefect :
    TauCeti.Wkp0 volume unitBall5 2 2 →L[ℝ]
      (TauCeti.Wkp0 volume unitBall5 2 2 →L[ℝ] ℝ) :=
  biharmonicEllipticForm 5 unitBall5 -
    biharmonicPrincipalEigenvalue 5 unitBall5 •
      ((innerSL ℝ).bilinearComp (wkp0ValueL2 5 2 unitBall5) (wkp0ValueL2 5 2 unitBall5) :
        TauCeti.Wkp0 volume unitBall5 2 2 →L[ℝ]
          TauCeti.Wkp0 volume unitBall5 2 2 →L[ℝ] ℝ)

/-- The principal eigenspace $E_1 \subseteq H_0^2(B(0, 1))$ of
`biharmonicEllipticForm 5 unitBall5` associated with
`biharmonicPrincipalEigenvalue 5 unitBall5`. -/
noncomputable def biharmonicFirstEigenspace :
    Submodule ℝ (TauCeti.Wkp0 volume unitBall5 2 2) :=
  LinearMap.ker biharmonicEigDefect.toLinearMap

/-- Membership characterization for `biharmonicFirstEigenspace`: $w \in E_1$ iff
$p_A(w, v) = \mu_0 \langle w, v \rangle_{L^2}$ for all $v \in H_0^2(B(0, 1))$. -/
theorem mem_biharmonicFirstEigenspace_iff {w : TauCeti.Wkp0 volume unitBall5 2 2} :
    w ∈ biharmonicFirstEigenspace ↔
      ∀ v : TauCeti.Wkp0 volume unitBall5 2 2,
        biharmonicEllipticForm 5 unitBall5 w v =
          biharmonicPrincipalEigenvalue 5 unitBall5 *
            ⟪wkp0ValueL2 5 2 unitBall5 w, wkp0ValueL2 5 2 unitBall5 v⟫_ℝ := by
  change w ∈ LinearMap.ker biharmonicEigDefect.toLinearMap ↔ _
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [biharmonicEigDefect, sub_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul, zero_apply, sub_eq_zero]

private lemma isClosed_biharmonicFirstEigenspace :
    IsClosed (biharmonicFirstEigenspace : Set (TauCeti.Wkp0 volume unitBall5 2 2)) := by
  change IsClosed (biharmonicEigDefect ⁻¹' {0})
  exact isClosed_singleton.preimage biharmonicEigDefect.continuous

/-- Image $V_1 \subseteq L^2(B(0, 1))$ of the principal eigenspace `biharmonicFirstEigenspace`
under `wkp0ValueL2 5 2 unitBall5`. -/
noncomputable def biharmonicFirstEigenspaceL2 :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))))) :=
  biharmonicFirstEigenspace.map (wkp0ValueL2 5 2 unitBall5).toLinearMap

private lemma isClosed_biharmonicFirstEigenspaceL2 :
    IsClosed (biharmonicFirstEigenspaceL2 :
      Set (Lp ℝ 2 (volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))))) := by
  refine isSeqClosed_iff_isClosed.mp fun y y_lim hy hy_tend ↦ ?_
  have he_ex : ∀ n : ℕ, ∃ w ∈ biharmonicFirstEigenspace,
      wkp0ValueL2 5 2 unitBall5 w = y n := fun n ↦ Submodule.mem_map.mp (hy n)
  choose e he_mem he_eq using he_ex
  have hy_bdd : IsBounded (range y) := hy_tend.cauchySeq.isBounded_range
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  let μ₀ := biharmonicPrincipalEigenvalue 5 unitBall5
  have hμ₀_nn : 0 ≤ μ₀ := by
    have hp := biharmonicPrincipalEigenvalue_ge_quarter unitBall5_nonempty unitBall5_subset_ball
    linarith
  have he_bdd : IsBounded (range e) := isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (μ₀ + 1) * max R 0, fun w ⟨n, hn⟩ ↦ by
      subst hn
      have hsq : ‖e n‖ ^ 2 ≤ (μ₀ + 1) * ‖y n‖ ^ 2 := by
        have h1 := norm_sq_le_ellipticForm_biharmonic 5 unitBall5 (e n)
        rw [ellipticForm_apply, one_mul, one_mul, real_inner_self_eq_norm_sq,
          (mem_biharmonicFirstEigenspace_iff.mp (he_mem n)) (e n),
          real_inner_self_eq_norm_sq, he_eq n] at h1
        linarith
      have hyn : ‖y n‖ ≤ max R 0 := (hR (y n) (mem_range_self n)).trans (le_max_left R 0)
      have hsq2 : ‖e n‖ ^ 2 ≤ (Real.sqrt (μ₀ + 1) * max R 0) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        exact hsq.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hyn 2) (by linarith))
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (le_max_right R 0))
        (by simpa only [sq] using hsq2)⟩
  obtain ⟨e₀, φ, hφ_mono, he₀_lim⟩ :=
    TauCeti.Wkp0.exists_subseq_tendsto_toWeakSpace (by norm_num) ENNReal.ofNat_ne_top 2 he_bdd
  have he₀_mem : e₀ ∈ biharmonicFirstEigenspace :=
    (TauCeti.isWeakSeqClosed_iff.mp
      (isClosed_biharmonicFirstEigenspace.isWeakSeqClosed_of_convex
        biharmonicFirstEigenspace.convex)) (fun k ↦ he_mem (φ k)) he₀_lim
  have hy_sub_lim : Tendsto (fun k ↦ wkp0ValueL2 5 2 unitBall5 (e (φ k))) atTop
      (𝓝 (wkp0ValueL2 5 2 unitBall5 e₀)) :=
    tendsto_wkp0ValueL2_of_tendsto_toWeakSpace (by norm_num) unitBall5_bounded he₀_lim
  have hy_eq_sub : (fun k ↦ wkp0ValueL2 5 2 unitBall5 (e (φ k))) = fun k ↦ y (φ k) :=
    funext fun k ↦ he_eq (φ k)
  rw [hy_eq_sub] at hy_sub_lim
  have hy_lim_eq : y_lim = wkp0ValueL2 5 2 unitBall5 e₀ :=
    tendsto_nhds_unique (hy_tend.comp hφ_mono.tendsto_atTop) hy_sub_lim
  exact Submodule.mem_map.mpr ⟨e₀, he₀_mem, hy_lim_eq.symm⟩

/-- The $L^2(B(0, 1))$-orthogonal complement $K \subseteq H_0^2(B(0, 1))$ of
`biharmonicFirstEigenspace`. -/
noncomputable def biharmonicOrthogonalSubmodule :
    Submodule ℝ (TauCeti.Wkp0 volume unitBall5 2 2) :=
  biharmonicFirstEigenspaceL2ᗮ.comap (wkp0ValueL2 5 2 unitBall5).toLinearMap

private lemma exists_biharmonicFirstEigenspace_add_orthogonal
    (u : TauCeti.Wkp0 volume unitBall5 2 2) :
    ∃ e₁ ∈ biharmonicFirstEigenspace, ∃ w₂ ∈ biharmonicOrthogonalSubmodule, u = e₁ + w₂ := by
  have : CompleteSpace biharmonicFirstEigenspaceL2 :=
    isClosed_biharmonicFirstEigenspaceL2.completeSpace_coe
  let ι := wkp0ValueL2 5 2 unitBall5
  have hproj : biharmonicFirstEigenspaceL2.starProjection (ι u) ∈
      biharmonicFirstEigenspace.map (wkp0ValueL2 5 2 unitBall5).toLinearMap :=
    biharmonicFirstEigenspaceL2.starProjection_apply_mem (ι u)
  obtain ⟨e₁, he₁_mem, he₁_eq⟩ := Submodule.mem_map.mp hproj
  have he₁_eq' : ι e₁ = biharmonicFirstEigenspaceL2.starProjection (ι u) := he₁_eq
  refine ⟨e₁, he₁_mem, u - e₁, ?_, (add_sub_cancel e₁ u).symm⟩
  change ι (u - e₁) ∈ biharmonicFirstEigenspaceL2ᗮ
  rw [map_sub, he₁_eq']
  exact biharmonicFirstEigenspaceL2.sub_starProjection_mem_orthogonal (ι u)

private lemma inner_eq_zero_of_mem_eigenspace_of_mem_orthogonal
    {e₁ w₂ : TauCeti.Wkp0 volume unitBall5 2 2}
    (he₁ : e₁ ∈ biharmonicFirstEigenspace) (hw₂ : w₂ ∈ biharmonicOrthogonalSubmodule) :
    ⟪wkp0ValueL2 5 2 unitBall5 e₁, wkp0ValueL2 5 2 unitBall5 w₂⟫_ℝ = 0 := by
  have hw₂' : wkp0ValueL2 5 2 unitBall5 w₂ ∈ biharmonicFirstEigenspaceL2ᗮ := hw₂
  rw [Submodule.mem_orthogonal] at hw₂'
  have hmap : wkp0ValueL2 5 2 unitBall5 e₁ ∈ biharmonicFirstEigenspaceL2 :=
    Submodule.mem_map_of_mem he₁
  exact hw₂' (wkp0ValueL2 5 2 unitBall5 e₁) hmap

private lemma biharmonicEllipticForm_eq_zero_of_mem_eigenspace_of_mem_orthogonal
    {e₁ w₂ : TauCeti.Wkp0 volume unitBall5 2 2}
    (he₁ : e₁ ∈ biharmonicFirstEigenspace) (hw₂ : w₂ ∈ biharmonicOrthogonalSubmodule) :
    biharmonicEllipticForm 5 unitBall5 e₁ w₂ = 0 := by
  rw [mem_biharmonicFirstEigenspace_iff.mp he₁ w₂,
    inner_eq_zero_of_mem_eigenspace_of_mem_orthogonal he₁ hw₂, mul_zero]

private lemma biharmonicOrthogonalSphere_nonempty :
    {w : TauCeti.Wkp0 volume unitBall5 2 2 |
      w ∈ biharmonicOrthogonalSubmodule ∧ ‖wkp0ValueL2 5 2 unitBall5 w‖ = 1}.Nonempty := by
  obtain ⟨e₁, he₁, w₂, hw₂, hdecomp⟩ :=
    exists_biharmonicFirstEigenspace_add_orthogonal biharmonicBarrier
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hbar : biharmonicBarrier = e₁ := by rwa [h0, add_zero] at hdecomp
    have heq : biharmonicEllipticForm 5 unitBall5 biharmonicBarrier biharmonicBarrier =
        biharmonicPrincipalEigenvalue 5 unitBall5 *
          ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 := by
      rw [hbar, mem_biharmonicFirstEigenspace_iff.mp he₁ e₁, real_inner_self_eq_norm_sq]
    linarith [biharmonicBarrier_rayleigh_strict]
  have hnorm_pos : 0 < ‖wkp0ValueL2 5 2 unitBall5 w₂‖ := norm_pos_iff.mpr fun h0 ↦
    hw₂_ne (wkp0ValueL2_injective 5 2 unitBall5 (h0.trans (map_zero _).symm))
  refine ⟨‖wkp0ValueL2 5 2 unitBall5 w₂‖⁻¹ • w₂, biharmonicOrthogonalSubmodule.smul_mem _ hw₂, ?_⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    inv_mul_cancel₀ hnorm_pos.ne']

/-- Variational Rayleigh–Ritz eigenvalue $\mu_{\mathrm{next}}$ of `biharmonicEllipticForm 5`
restricted to the $L^2$-orthogonal complement `biharmonicOrthogonalSubmodule` of the principal
eigenspace. -/
noncomputable def biharmonicNextEigenvalue : ℝ :=
  sInf {biharmonicEllipticForm 5 unitBall5 w w |
    (w : TauCeti.Wkp0 volume unitBall5 2 2) (_ : w ∈ biharmonicOrthogonalSubmodule)
    (_ : ‖wkp0ValueL2 5 2 unitBall5 w‖ = 1)}

/-- Variational Rayleigh inequality on `biharmonicOrthogonalSubmodule`:
`biharmonicNextEigenvalue * ‖wkp0ValueL2 5 2 unitBall5 w‖ ^ 2 ≤ ...`
for every `w ∈ biharmonicOrthogonalSubmodule`. -/
theorem biharmonicNextEigenvalue_mul_norm_sq_le
    {w : TauCeti.Wkp0 volume unitBall5 2 2} (hw : w ∈ biharmonicOrthogonalSubmodule) :
    biharmonicNextEigenvalue * ‖wkp0ValueL2 5 2 unitBall5 w‖ ^ 2 ≤
      biharmonicEllipticForm 5 unitBall5 w w := by
  have hnn : ∀ z : TauCeti.Wkp0 volume unitBall5 2 2, 0 ≤ biharmonicEllipticForm 5 unitBall5 z z :=
    fun z ↦ by
      rw [biharmonicEllipticForm_apply]
      exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  let S_K : Set ℝ := {biharmonicEllipticForm 5 unitBall5 z z |
    (z : TauCeti.Wkp0 volume unitBall5 2 2) (_ : z ∈ biharmonicOrthogonalSubmodule)
    (_ : ‖wkp0ValueL2 5 2 unitBall5 z‖ = 1)}
  have hbdd : BddBelow S_K := ⟨0, by rintro _ ⟨z, -, -, rfl⟩; exact hnn z⟩
  rcases eq_or_ne ‖wkp0ValueL2 5 2 unitBall5 w‖ 0 with h0 | hne
  · rw [h0, sq, mul_zero, mul_zero]; exact hnn w
  · have hc_pos : 0 < ‖wkp0ValueL2 5 2 unitBall5 w‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
    let c : ℝ := ‖wkp0ValueL2 5 2 unitBall5 w‖
    let z : TauCeti.Wkp0 volume unitBall5 2 2 := c⁻¹ • w
    have hz_mem : z ∈ biharmonicOrthogonalSubmodule := biharmonicOrthogonalSubmodule.smul_mem _ hw
    have hz_norm : ‖wkp0ValueL2 5 2 unitBall5 z‖ = 1 := by
      dsimp [z]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
        inv_mul_cancel₀ hne]
    have hinf_le : biharmonicNextEigenvalue ≤ biharmonicEllipticForm 5 unitBall5 z z :=
      csInf_le hbdd ⟨z, hz_mem, hz_norm, rfl⟩
    have hz_eval : biharmonicEllipticForm 5 unitBall5 z z =
        (c⁻¹) ^ 2 * biharmonicEllipticForm 5 unitBall5 w w := by
      dsimp [z]
      rw [biharmonicEllipticForm_smul_left, biharmonicEllipticForm_smul_right]; ring
    rw [hz_eval] at hinf_le
    have hmul := mul_le_mul_of_nonneg_right hinf_le (sq_nonneg c)
    have hc_ne : c ≠ 0 := hne
    rwa [show (c⁻¹) ^ 2 * biharmonicEllipticForm 5 unitBall5 w w * c ^ 2 =
      biharmonicEllipticForm 5 unitBall5 w w by field_simp [hc_ne]] at hmul

private lemma exists_minOn_biharmonicOrthogonalSphere :
    ∃ w_star : TauCeti.Wkp0 volume unitBall5 2 2,
      (w_star ∈ biharmonicOrthogonalSubmodule ∧ ‖wkp0ValueL2 5 2 unitBall5 w_star‖ = 1) ∧
      IsMinOn (fun w ↦ (biharmonicEllipticForm 5 unitBall5 w w : EReal))
        {w | w ∈ biharmonicOrthogonalSubmodule ∧ ‖wkp0ValueL2 5 2 unitBall5 w‖ = 1} w_star := by
  let pA := biharmonicEllipticForm 5 unitBall5
  have hpA_nn : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2, 0 ≤ pA w w := fun w ↦ by
    dsimp [pA]; rw [biharmonicEllipticForm_apply]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  have hQ0_nn : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2, 0 ≤ ellipticForm 5 2 unitBall5 pA 0 w w :=
    fun w ↦ by rw [ellipticForm_apply, zero_mul, add_zero]; exact hpA_nn w
  let C_K : Set (TauCeti.Wkp0 volume unitBall5 2 2) :=
    {w | w ∈ biharmonicOrthogonalSubmodule ∧ ‖wkp0ValueL2 5 2 unitBall5 w‖ = 1}
  have hK_closed : IsClosed (biharmonicOrthogonalSubmodule :
      Set (TauCeti.Wkp0 volume unitBall5 2 2)) := by
    change IsClosed ((wkp0ValueL2 5 2 unitBall5) ⁻¹' (biharmonicFirstEigenspaceL2ᗮ : Set _))
    exact biharmonicFirstEigenspaceL2.isClosed_orthogonal.preimage
      (wkp0ValueL2 5 2 unitBall5).continuous
  have hC_K_closed : TauCeti.IsWeakSeqClosed C_K := by
    have h1 : TauCeti.IsWeakSeqClosed (biharmonicOrthogonalSubmodule :
        Set (TauCeti.Wkp0 volume unitBall5 2 2)) :=
      hK_closed.isWeakSeqClosed_of_convex biharmonicOrthogonalSubmodule.convex
    have h2 : TauCeti.IsWeakSeqClosed
        {w : TauCeti.Wkp0 volume unitBall5 2 2 | ‖wkp0ValueL2 5 2 unitBall5 w‖ = 1} := by
      rw [TauCeti.isWeakSeqClosed_iff]
      intro u x hu hlim
      have hstrong := tendsto_wkp0ValueL2_of_tendsto_toWeakSpace (by norm_num)
        unitBall5_bounded hlim
      have hnorm : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
          (𝓝 ‖wkp0ValueL2 5 2 unitBall5 x‖) :=
        ((continuous_norm.tendsto _).comp hstrong).congr fun n ↦ by
          dsimp only [Function.comp_def]; exact hu n
      exact tendsto_nhds_unique hnorm tendsto_const_nhds
    exact h1.inter h2
  let Φ : TauCeti.Wkp0 volume unitBall5 2 2 → EReal := fun w ↦ (pA w w : EReal)
  have hΦ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn Φ C_K := by
    have hconv : ConvexOn ℝ Set.univ (fun w : TauCeti.Wkp0 volume unitBall5 2 2 ↦ pA w w) := by
      simpa only [ellipticForm_apply, zero_mul, add_zero] using
        convexOn_ellipticForm_diag (biharmonicEllipticForm_symm 5 unitBall5) hQ0_nn
    have hcont : Continuous (fun w : TauCeti.Wkp0 volume unitBall5 2 2 ↦ pA w w) := by
      simpa only [ellipticForm_apply, zero_mul, add_zero] using continuous_ellipticForm_diag pA 0
    exact (TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
      hconv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hcont.lowerSemicontinuous.lowerSemicontinuousOn univ)).isWeakSeqLowerSemicontinuousOn C_K
  have hΦ_coerc : TauCeti.IsNormCoerciveOn Φ C_K :=
    TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := 1) (β := 1) (p := 2) zero_lt_one (by norm_num)
      fun w hw ↦ EReal.coe_le_coe_iff.mpr <| by
        have h1 := norm_sq_le_ellipticForm_biharmonic 5 unitBall5 w
        rw [ellipticForm_apply, one_mul, one_mul, real_inner_self_eq_norm_sq, hw.2, one_pow] at h1
        rw [Real.rpow_two]; linarith
  have hrefl : Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (TauCeti.Wkp0 volume unitBall5 2 2)) :=
    TauCeti.Wkp0.surjective_inclusionInDoubleDual (mu := volume) (Omega := unitBall5) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top 2
  obtain ⟨w_star, hw_star_mem, hw_star_min⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      hrefl biharmonicOrthogonalSphere_nonempty hC_K_closed hΦ_lsc (Or.inr hΦ_coerc)
  exact ⟨w_star, hw_star_mem, hw_star_min.1⟩

private lemma biharmonicEllipticForm_nonneg (w : TauCeti.Wkp0 volume unitBall5 2 2) :
    0 ≤ biharmonicEllipticForm 5 unitBall5 w w := by
  rw [biharmonicEllipticForm_apply]
  exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)

private lemma biharmonicPrincipalEigenvalue_mul_norm_sq_le
    (w : TauCeti.Wkp0 volume unitBall5 2 2) :
    biharmonicPrincipalEigenvalue 5 unitBall5 * ‖wkp0ValueL2 5 2 unitBall5 w‖ ^ 2 ≤
      biharmonicEllipticForm 5 unitBall5 w w := by
  have hQ0_nn : ∀ z : TauCeti.Wkp0 volume unitBall5 2 2,
      0 ≤ ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 z z := fun z ↦ by
    rw [ellipticForm_apply, zero_mul, add_zero]; exact biharmonicEllipticForm_nonneg z
  have hp := firstEigenvalue_mul_norm_sq_le hQ0_nn w
  rw [ellipticForm_apply 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 w w,
    zero_mul, add_zero, ← biharmonicPrincipalEigenvalue_def 5 unitBall5] at hp
  exact hp

private lemma mem_biharmonicFirstEigenspace_of_eq
    {w : TauCeti.Wkp0 volume unitBall5 2 2}
    (hw_norm : ‖wkp0ValueL2 5 2 unitBall5 w‖ = 1)
    (hw_val : biharmonicEllipticForm 5 unitBall5 w w =
      biharmonicPrincipalEigenvalue 5 unitBall5) :
    w ∈ biharmonicFirstEigenspace := mem_biharmonicFirstEigenspace_iff.mpr fun v ↦ by
  have hQ0_nn : ∀ z : TauCeti.Wkp0 volume unitBall5 2 2,
      0 ≤ ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 z z := fun z ↦ by
    rw [ellipticForm_apply, zero_mul, add_zero]; exact biharmonicEllipticForm_nonneg z
  have hw_val' :
      ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 w w =
        firstEigenvalue 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 := by
    rw [ellipticForm_apply 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 w w,
      zero_mul, add_zero, ← biharmonicPrincipalEigenvalue_def 5 unitBall5]
    exact hw_val
  have hel := eulerLagrange_of_firstEigenvalue (lam₀ := 0)
    (biharmonicEllipticForm_symm 5 unitBall5) hQ0_nn hw_norm hw_val' v
  rw [ellipticForm_apply 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) 0 w v,
    zero_mul, add_zero, ← biharmonicPrincipalEigenvalue_def 5 unitBall5] at hel
  exact hel

/-- Strict spectral gap above the principal eigenvalue of `biharmonicEllipticForm` on $B(0, 1)
\subset \mathbb{R}^5$: `biharmonicPrincipalEigenvalue 5 unitBall5 < biharmonicNextEigenvalue`. -/
theorem biharmonicPrincipalEigenvalue_lt_biharmonicNextEigenvalue :
    biharmonicPrincipalEigenvalue 5 unitBall5 < biharmonicNextEigenvalue := by
  have hle_mu0 : biharmonicPrincipalEigenvalue 5 unitBall5 ≤ biharmonicNextEigenvalue := by
    obtain ⟨w₀, hw₀_K, hw₀_norm⟩ := biharmonicOrthogonalSphere_nonempty
    refine le_csInf ⟨biharmonicEllipticForm 5 unitBall5 w₀ w₀, w₀, hw₀_K, hw₀_norm, rfl⟩ ?_
    rintro _ ⟨w, -, hw_norm, rfl⟩
    have hp := biharmonicPrincipalEigenvalue_mul_norm_sq_le w
    rwa [hw_norm, one_pow, mul_one] at hp
  refine lt_of_le_of_ne hle_mu0 fun heq ↦ ?_
  obtain ⟨w_star, hw_star_mem, hw_star_min⟩ := exists_minOn_biharmonicOrthogonalSphere
  have hw_star_val :
      biharmonicEllipticForm 5 unitBall5 w_star w_star =
        biharmonicPrincipalEigenvalue 5 unitBall5 := by
    have hle_next :
        biharmonicEllipticForm 5 unitBall5 w_star w_star ≤ biharmonicNextEigenvalue := by
      refine le_csInf ⟨biharmonicEllipticForm 5 unitBall5 w_star w_star,
        w_star, hw_star_mem.1, hw_star_mem.2, rfl⟩ ?_
      rintro _ ⟨w, hw_K, hw_norm, rfl⟩
      exact EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hw_star_min w ⟨hw_K, hw_norm⟩)
    have hge_mu0 :
        biharmonicPrincipalEigenvalue 5 unitBall5 ≤
          biharmonicEllipticForm 5 unitBall5 w_star w_star := by
      have hp := biharmonicPrincipalEigenvalue_mul_norm_sq_le w_star
      rwa [hw_star_mem.2, one_pow, mul_one] at hp
    exact le_antisymm (hle_next.trans_eq heq.symm) hge_mu0
  have hw_star_eig := mem_biharmonicFirstEigenspace_of_eq hw_star_mem.2 hw_star_val
  have hzero_inner : ⟪wkp0ValueL2 5 2 unitBall5 w_star, wkp0ValueL2 5 2 unitBall5 w_star⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_eigenspace_of_mem_orthogonal hw_star_eig hw_star_mem.1
  rw [real_inner_self_eq_norm_sq, hw_star_mem.2, one_pow] at hzero_inner
  norm_num at hzero_inner

end SpectralGap

/-! ### 2. Standing hypotheses model and Case-2 refutation of Theorem 3.2 -/

section Theorem32Refutation

private noncomputable def thm32R : ℝ :=
  min ((biharmonicNextEigenvalue - biharmonicPrincipalEigenvalue 5 unitBall5) /
    (4 * biharmonicPrincipalEigenvalue 5 unitBall5)) (1 / 4)

private lemma thm32R_pos : 0 < thm32R := by
  have hμ₀ : 0 < biharmonicPrincipalEigenvalue 5 unitBall5 := by
    linarith [biharmonicPrincipalEigenvalue_ge_quarter unitBall5_nonempty unitBall5_subset_ball]
  exact lt_min (div_pos (sub_pos.mpr biharmonicPrincipalEigenvalue_lt_biharmonicNextEigenvalue)
    (mul_pos (by norm_num) hμ₀)) (by norm_num)

private lemma thm32R_le_quarter : thm32R ≤ 1 / 4 := min_le_right _ _

private lemma thm32_a_properties (a₀ a₁ s_sol s_bar : ℝ) (ha₀₁ : a₀ < a₁) (hs : s_sol < s_bar) :
    let K_lip : ℝ := (a₁ - a₀) / (s_bar - s_sol)
    let a : ℝ → ℝ := fun s ↦ min a₁ (a₀ + K_lip * max (s - s_sol) 0)
    0 < K_lip ∧
      (∀ s₁ s₂ : ℝ, |a s₁ - a s₂| ≤ K_lip * |s₁ - s₂|) ∧
      Monotone a ∧
      (∀ s : ℝ, a₀ ≤ a s ∧ a s ≤ a₁) ∧
      (∀ s : ℝ, s ≤ s_sol → a s = a₀) ∧
      (∀ s : ℝ, s_bar ≤ s → a s = a₁) := by
  dsimp only
  have hden : 0 < s_bar - s_sol := sub_pos.mpr hs
  have hK : 0 < (a₁ - a₀) / (s_bar - s_sol) := div_pos (sub_pos.mpr ha₀₁) hden
  let K_lip : ℝ := (a₁ - a₀) / (s_bar - s_sol)
  let a : ℝ → ℝ := fun s ↦ min a₁ (a₀ + K_lip * max (s - s_sol) 0)
  refine ⟨hK, fun s₁ s₂ ↦ ?_, fun s₁ s₂ hs₁₂ ↦ ?_, fun s ↦ ?_, fun s hs_le ↦ ?_, fun s hs_ge ↦ ?_⟩
  · have hm : |min a₁ (a₀ + K_lip * max (s₁ - s_sol) 0) -
        min a₁ (a₀ + K_lip * max (s₂ - s_sol) 0)| ≤
        |(a₀ + K_lip * max (s₁ - s_sol) 0) - (a₀ + K_lip * max (s₂ - s_sol) 0)| :=
      (abs_min_sub_min_le_max a₁ (a₀ + K_lip * max (s₁ - s_sol) 0)
        a₁ (a₀ + K_lip * max (s₂ - s_sol) 0)).trans_eq (by simp [sub_self])
    have hmax : |max (s₁ - s_sol) 0 - max (s₂ - s_sol) 0| ≤ |s₁ - s₂| := by
      rcases le_total 0 (s₁ - s_sol) with h1 | h1 <;>
        rcases le_total 0 (s₂ - s_sol) with h2 | h2
      · rw [max_eq_left h1, max_eq_left h2, sub_sub_sub_cancel_right]
      · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
        exact (by linarith : s₁ - s_sol ≤ s₁ - s₂).trans (le_abs_self _)
      · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
        exact (by linarith : s₂ - s_sol ≤ -(s₁ - s₂)).trans (neg_le_abs _)
      · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    calc |min a₁ (a₀ + K_lip * max (s₁ - s_sol) 0) -
            min a₁ (a₀ + K_lip * max (s₂ - s_sol) 0)|
        ≤ |(a₀ + K_lip * max (s₁ - s_sol) 0) - (a₀ + K_lip * max (s₂ - s_sol) 0)| := hm
      _ = K_lip * |max (s₁ - s_sol) 0 - max (s₂ - s_sol) 0| := by
          rw [show (a₀ + K_lip * max (s₁ - s_sol) 0) - (a₀ + K_lip * max (s₂ - s_sol) 0) =
            K_lip * (max (s₁ - s_sol) 0 - max (s₂ - s_sol) 0) by ring, abs_mul, abs_of_pos hK]
      _ ≤ K_lip * |s₁ - s₂| := mul_le_mul_of_nonneg_left hmax hK.le
  · refine min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hK.le))
    exact max_le_max (sub_le_sub_right hs₁₂ s_sol) le_rfl
  · refine ⟨le_min ha₀₁.le ?_, min_le_left _ _⟩
    linarith [mul_nonneg hK.le (le_max_right (s - s_sol) 0)]
  · have hmax : max (s - s_sol) 0 = 0 := max_eq_right (sub_nonpos.mpr hs_le)
    rw [hmax, mul_zero, add_zero]; exact min_eq_right ha₀₁.le
  · have hmax : max (s - s_sol) 0 = s - s_sol := max_eq_left (sub_nonneg.mpr (hs.le.trans hs_ge))
    have hge_a1 : a₁ ≤ a₀ + K_lip * (s - s_sol) := by
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hs_ge s_sol) hK.le
      have hK_eq : K_lip * (s_bar - s_sol) = a₁ - a₀ := by
        dsimp only [K_lip]; exact div_mul_cancel₀ _ hden.ne'
      linarith
    rw [hmax]; exact min_eq_left hge_a1

private lemma biharmonicBarrier_is_weak_supersolution
    {lam₀ a₁ κ : ℝ} (hlam₀ : 0 < lam₀) (ha₁_pos : 0 ≤ a₁) (ha₁ : κ ≤ 272 * a₁)
    {a : ℝ → ℝ} (ha_bar : a (ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀
      biharmonicBarrier biharmonicBarrier) = a₁)
    {v : TauCeti.Wkp0 volume unitBall5 2 2} (hv : 0 ≤ v) :
    0 ≤ a (ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀
        biharmonicBarrier biharmonicBarrier) *
      ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ biharmonicBarrier v -
      ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
        (κ * wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) * wkp0ValueL2 5 2 unitBall5 v x := by
  let E := EuclideanSpace ℝ (Fin 5)
  let μ := volume.restrict (unitBall5 : Set E)
  rw [ha_bar, ellipticForm_apply, biharmonicBarrier_pairing v, L2.inner_def]
  have hint1 : Integrable (fun x : E ↦ (300 - 28 * ‖x‖ ^ 2) * wkp0ValueL2 5 2 unitBall5 v x) μ := by
    have _ : IsFiniteMeasure μ := ⟨by
      rw [Measure.restrict_apply_univ]; exact unitBall5_bounded.measure_lt_top⟩
    have hbm : MemLp (fun x : E ↦ 300 - 28 * ‖x‖ ^ 2) 2 μ := by
      refine MemLp.of_bound
        (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
        328 ?_
      filter_upwards [ae_restrict_mem unitBall5.isOpen.measurableSet] with x hx
      have hnorm : ‖x‖ < 1 := mem_unitBall5_norm_lt hx
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [norm_nonneg x]
    exact (hbm.integrable_mul (Lp.memLp (wkp0ValueL2 5 2 unitBall5 v))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply])
  have hint2 : Integrable (fun x : E ↦
      ⟪wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x, wkp0ValueL2 5 2 unitBall5 v x⟫_ℝ) μ :=
    L2.integrable_inner _ _
  have hint3 : Integrable (fun x : E ↦
      (κ * wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) * wkp0ValueL2 5 2 unitBall5 v x) μ := by
    have hfun : (fun x : E ↦
        (κ * wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) * wkp0ValueL2 5 2 unitBall5 v x) =
        fun x ↦ κ * ⟪wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x,
          wkp0ValueL2 5 2 unitBall5 v x⟫_ℝ := funext fun x ↦ by
      rw [RCLike.inner_apply, conj_trivial]; ring
    rw [hfun]; exact hint2.const_mul κ
  have hint12 : Integrable (fun x : E ↦
      a₁ * ((300 - 28 * ‖x‖ ^ 2) * wkp0ValueL2 5 2 unitBall5 v x) +
        a₁ * lam₀ * ⟪wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x,
          wkp0ValueL2 5 2 unitBall5 v x⟫_ℝ) μ :=
    ((hint1.const_mul a₁).add (hint2.const_mul (a₁ * lam₀))).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  change 0 ≤ a₁ * ((∫ x : E, (300 - 28 * ‖x‖ ^ 2) * wkp0ValueL2 5 2 unitBall5 v x ∂μ) +
      lam₀ * ∫ x : E, ⟪wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x,
        wkp0ValueL2 5 2 unitBall5 v x⟫_ℝ ∂μ) -
      ∫ x : E, (κ * wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) *
        wkp0ValueL2 5 2 unitBall5 v x ∂μ
  rw [mul_add, ← integral_const_mul, ← mul_assoc, ← integral_const_mul,
    ← integral_add (hint1.const_mul a₁) (hint2.const_mul (a₁ * lam₀)),
    ← integral_sub hint12 hint3]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem unitBall5.isOpen.measurableSet, biharmonicBarrier_le_one_ae,
    (Lp.coeFn_nonneg (wkp0ValueL2 5 2 unitBall5 v)).mpr (wkp0ValueL2_nonneg_iff.mp hv)]
    with x hxB hbar hvx
  have hnorm : ‖x‖ < 1 := mem_unitBall5_norm_lt hxB
  have h272 : (272 : ℝ) ≤ 300 - 28 * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hvx' : 0 ≤ wkp0ValueL2 5 2 unitBall5 v x := hvx
  have hbar0 : 0 ≤ wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x := hbar.1
  have hbar1 : wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x ≤ 1 := hbar.2
  rw [RCLike.inner_apply, conj_trivial]
  let B := wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x
  let V := wkp0ValueL2 5 2 unitBall5 v x
  have hmain : κ * B ≤ a₁ * (300 - 28 * ‖x‖ ^ 2) := by
    have h1 : κ * B ≤ 272 * a₁ := by
      rcases le_or_gt 0 κ with hκ0 | hκ0
      · exact ((mul_le_mul_of_nonneg_left hbar1 hκ0).trans_eq (mul_one κ)).trans ha₁
      · exact (mul_nonpos_of_nonpos_of_nonneg hκ0.le hbar0).trans (by positivity)
    linarith [h1, mul_le_mul_of_nonneg_left h272 ha₁_pos]
  change 0 ≤ a₁ * ((300 - 28 * ‖x‖ ^ 2) * V) + a₁ * lam₀ * (V * B) - κ * B * V
  have hdiff : 0 ≤ (a₁ * (300 - 28 * ‖x‖ ^ 2) - κ * B) * V :=
    mul_nonneg (sub_nonneg.mpr hmain) hvx'
  have hpos : 0 ≤ a₁ * lam₀ * (V * B) :=
    mul_nonneg (mul_nonneg ha₁_pos hlam₀.le) (mul_nonneg hvx' hbar0)
  linarith

private lemma thm32_nonlocalEnergy_coercive
    {lam₀ C₁ a₀ a₁ κ s_bar : ℝ} (hC₁_pos : 0 < C₁)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ w w)
    (ha₀_pos : 0 < a₀) (ha₀₁ : a₀ < a₁) (hκ_nn : 0 ≤ κ) (ha₁_coerc : κ < a₁ * C₁)
    (hs_bar_nn : 0 ≤ s_bar) {a : ℝ → ℝ} (ha_cont : Continuous a)
    (ha_bounds : ∀ s : ℝ, a₀ ≤ a s ∧ a s ≤ a₁) (ha_hi : ∀ s : ℝ, s_bar ≤ s → a s = a₁) :
    TauCeti.IsNormCoercive (fun u ↦
      (nonlocalEnergy 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ a
        (fun _ y ↦ (κ / 2) * y ^ 2) u : EReal)) := by
  let pA := biharmonicEllipticForm 5 unitBall5
  let F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2
  have hδ : 0 < (a₁ * C₁ - κ) / 2 := by linarith
  refine TauCeti.isNormCoercive_of_rpow_norm_le hδ (p := 2) (by norm_num)
      (β := (a₁ / 2) * s_bar) fun u ↦ EReal.coe_le_coe_iff.mpr ?_
  let Q := ellipticForm 5 2 unitBall5 pA lam₀ u u
  have hQ_nn : 0 ≤ Q := (mul_nonneg hC₁_pos.le (sq_nonneg ‖u‖)).trans (hcoerc u)
  have hkirch : (a₁ / 2) * Q - (a₁ / 2) * s_bar ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..Q, a s := by
    have ha₁_nn : 0 ≤ a₁ := (ha₀_pos.trans ha₀₁).le
    rcases le_or_gt Q s_bar with hQs | hQs
    · have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..Q, a s :=
        intervalIntegral.integral_nonneg hQ_nn fun s _ ↦ ha₀_pos.le.trans (ha_bounds s).1
      have h1 : (a₁ / 2) * Q ≤ (a₁ / 2) * s_bar := mul_le_mul_of_nonneg_left hQs (by positivity)
      linarith
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (ha_cont.intervalIntegrable (μ := volume) 0 s_bar)
        (ha_cont.intervalIntegrable (μ := volume) s_bar Q)).symm
      have hpart1 : 0 ≤ ∫ s in (0 : ℝ)..s_bar, a s :=
        intervalIntegral.integral_nonneg hs_bar_nn fun s _ ↦ ha₀_pos.le.trans (ha_bounds s).1
      have hpart2 : a₁ * (Q - s_bar) ≤ ∫ s in s_bar..Q, a s := by
        have heq_on : EqOn a (fun _ ↦ a₁) (uIcc s_bar Q) := fun s hs ↦ by
          rw [uIcc_of_le hQs.le] at hs; exact ha_hi s hs.1
        rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const, smul_eq_mul]
        exact le_of_eq (mul_comm _ _)
      linarith
  have hF_eval : ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
      F x (wkp0ValueL2 5 2 unitBall5 u x) = (κ / 2) * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 := by
    let μ := volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))
    have hsq : ∫ x, (wkp0ValueL2 5 2 unitBall5 u x) ^ 2 ∂μ =
        ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 :=
      ((L2.inner_def (wkp0ValueL2 5 2 unitBall5 u) (wkp0ValueL2 5 2 unitBall5 u)).trans
        (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq]))).symm.trans
        (real_inner_self_eq_norm_sq _)
    dsimp only [F]; rw [integral_const_mul, hsq]
  have hnormL2 : ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_wkp0ValueL2_le u) 2
  rw [nonlocalEnergy_apply, Real.rpow_two, hF_eval]
  have ha₁_nn : 0 ≤ a₁ := (ha₀_pos.trans ha₀₁).le
  have h1 : (a₁ / 2) * (C₁ * ‖u‖ ^ 2) ≤ (a₁ / 2) * Q :=
    mul_le_mul_of_nonneg_left (hcoerc u) (by positivity)
  have h2 : (κ / 2) * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 ≤ (κ / 2) * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hnormL2 (by positivity)
  change (a₁ * C₁ - κ) / 2 * ‖u‖ ^ 2 - a₁ / 2 * s_bar ≤
    (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..Q, a s) - κ / 2 * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2
  linarith

private lemma thm32_f_lip {κ : ℝ} (hκ_pos : 0 < κ) (_x : EuclideanSpace ℝ (Fin 5)) (y₁ y₂ : ℝ) :
    |κ * y₁ - κ * y₂| ≤
      κ * |y₁ - y₂| * (|y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1) := by
  rw [← mul_sub, abs_mul, abs_of_pos hκ_pos]
  have h3 : (1 : ℝ) ≤ |y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1 :=
    le_add_of_nonneg_left (add_nonneg (Real.rpow_nonneg (abs_nonneg y₁) _)
      (Real.rpow_nonneg (abs_nonneg y₂) _))
  calc κ * |y₁ - y₂| = (κ * |y₁ - y₂|) * 1 := by ring
    _ ≤ (κ * |y₁ - y₂|) * (|y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ_pos.le (abs_nonneg _))
    _ = κ * |y₁ - y₂| * (|y₁| ^ ((1 : ℝ) - 1) + |y₂| ^ ((1 : ℝ) - 1) + 1) := by ring

private lemma thm32_f_prim (κ : ℝ) (_x : EuclideanSpace ℝ (Fin 5)) (y : ℝ) :
    (κ / 2) * y ^ 2 = ∫ θ in (0 : ℝ)..y, κ * θ := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) y, HasDerivAt (fun s : ℝ ↦ (κ / 2) * s ^ 2) (κ * θ) θ :=
    fun θ _ ↦ ((hasDerivAt_pow 2 θ).const_mul (κ / 2)).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).intervalIntegrable 0 y)]
  ring

private lemma thm32_global_solution_exists
    {lam₀ C₁ κ : ℝ} (hC₁_pos : 0 < C₁) (hκ_pos : 0 < κ)
    (hcoerc : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ w w)
    {a : ℝ → ℝ} (ha_cont : Continuous a) (ha_nn : ∀ s : ℝ, 0 ≤ a s)
    (ha_eig : a 0 * firstEigenvalue 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ < κ)
    (hE_coerc : TauCeti.IsNormCoercive (fun u ↦
      (nonlocalEnergy 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ a
        (fun _ y ↦ (κ / 2) * y ^ 2) u : EReal))) :
    ∃ u₀ : TauCeti.Wkp0 volume unitBall5 2 2,
      IsMinOn (nonlocalEnergy 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ a
        (fun _ y ↦ (κ / 2) * y ^ 2)) Set.univ u₀ ∧
      nonlocalEnergy 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ a
        (fun _ y ↦ (κ / 2) * y ^ 2) u₀ < 0 ∧ u₀ ≠ 0 ∧
      IsAutonomousNonlocalWeakSolution 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ a
        (fun _ y ↦ κ * y) u₀ := by
  let pA := biharmonicEllipticForm 5 unitBall5
  let f : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ κ * y
  let F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2
  let μ := volume.restrict (unitBall5 : Set (EuclideanSpace ℝ (Fin 5)))
  have _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact unitBall5_bounded.measure_lt_top⟩
  have hF_int : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      Integrable (fun x ↦ F x (wkp0ValueL2 5 2 unitBall5 w x)) μ := fun w ↦ by
    simpa only [F, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      ((Lp.memLp (wkp0ValueL2 5 2 unitBall5 w)).integrable_norm_rpow (by norm_num)
        ENNReal.ofNat_ne_top).const_mul (κ / 2)
  have hQ_nn : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      0 ≤ ellipticForm 5 2 unitBall5 pA lam₀ w w :=
    fun w ↦ (mul_nonneg hC₁_pos.le (sq_nonneg ‖w‖)).trans (hcoerc w)
  have hlsc := (isWeakSeqLowerSemicontinuous_nonlocalEnergy (by norm_num)
    unitBall5_bounded (biharmonicEllipticForm_symm 5 unitBall5) hQ_nn ha_cont
    (fun s _ ↦ ha_nn s)
    (Filter.Eventually.of_forall fun _ ↦ continuous_const.mul (continuous_pow 2))
    hF_int (Filter.Eventually.of_forall fun _ y ↦
      le_add_of_nonneg_right (zero_le_one))).isWeakSeqLowerSemicontinuousOn Set.univ
  obtain ⟨u₀, -, hu₀_min, _⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    (TauCeti.Wkp0.surjective_inclusionInDoubleDual (mu := volume) (Omega := unitBall5) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top 2)
    Set.univ_nonempty TauCeti.isWeakSeqClosed_univ hlsc (Or.inr (hE_coerc.isNormCoerciveOn _))
  have hmin : IsMinOn (nonlocalEnergy 5 2 unitBall5 pA lam₀ a F) Set.univ u₀ :=
    fun _ hw ↦ EReal.coe_le_coe_iff.mp (hu₀_min hw)
  obtain ⟨φ₁, _, _, _, δ, _, hneg⟩ := exists_neg_nonlocalEnergy (by norm_num) (by norm_num)
    unitBall5_bounded unitBall5_nonempty (biharmonicEllipticForm_symm 5 unitBall5)
    hC₁_pos hcoerc ha_cont (ρ := 1) (c := κ) (M₀ := 0) le_rfl
    (by rw [sobolevCriticalExp_def]; norm_num)
    (Filter.Eventually.of_forall fun _ ↦ continuous_const.mul continuous_id)
    (fun _ ↦ aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ ↦ by norm_num)
    (Filter.Eventually.of_forall fun x ↦ thm32_f_lip hκ_pos x)
    (Filter.Eventually.of_forall (thm32_f_prim κ)) one_pos
    (Filter.Eventually.of_forall fun _ _ _ ↦ le_rfl) ha_eig
  have hu₀_neg : nonlocalEnergy 5 2 unitBall5 pA lam₀ a F u₀ < 0 :=
    (hmin (Set.mem_univ (δ • φ₁))).trans_lt hneg
  have hF0 : ∀ᵐ x ∂μ, F x 0 = 0 := Filter.Eventually.of_forall fun _ ↦ by dsimp [F]; ring
  have hu₀_ne : u₀ ≠ 0 :=
    fun h0 ↦ lt_irrefl 0 ((h0 ▸ nonlocalEnergy_zero pA lam₀ a hF0).symm.trans_lt hu₀_neg)
  refine ⟨u₀, hmin, hu₀_neg, hu₀_ne, isAutonomousNonlocalWeakSolution_of_isLocalMin
    (biharmonicEllipticForm_symm 5 unitBall5) ha_cont (hmin.isLocalMin Filter.univ_mem)
    (Filter.Eventually.of_forall (thm32_f_prim κ))
    (Filter.Eventually.of_forall fun _ ↦ continuous_const.mul continuous_id)
    (fun w ↦ (hF_int w).aestronglyMeasurable)
    (hF_int u₀) fun v ↦ exists_dominated_line_bound_of_subcritical (by norm_num) (by norm_num)
      unitBall5_bounded (ρ := 1) (c := κ) (M₀ := 0) le_rfl
      (by rw [sobolevCriticalExp_def]; norm_num)
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)
      (Filter.Eventually.of_forall fun x ↦ thm32_f_lip hκ_pos x) u₀ v⟩

private lemma thm32_orth_rhs_eq (κ : ℝ) {u e₁ w₂ : TauCeti.Wkp0 volume unitBall5 2 2}
    (he₁ : e₁ ∈ biharmonicFirstEigenspace) (hw₂ : w₂ ∈ biharmonicOrthogonalSubmodule)
    (hdecomp : u = e₁ + w₂) :
    ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
      (κ * wkp0ValueL2 5 2 unitBall5 u x) * wkp0ValueL2 5 2 unitBall5 w₂ x =
      κ * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 := by
  have hι_inner : ⟪wkp0ValueL2 5 2 unitBall5 e₁, wkp0ValueL2 5 2 unitBall5 w₂⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_eigenspace_of_mem_orthogonal he₁ hw₂
  have hfun : (fun x ↦ (κ * wkp0ValueL2 5 2 unitBall5 u x) * wkp0ValueL2 5 2 unitBall5 w₂ x) =
      fun x ↦ κ * ⟪wkp0ValueL2 5 2 unitBall5 u x, wkp0ValueL2 5 2 unitBall5 w₂ x⟫_ℝ :=
    funext fun x ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
  rw [hfun, integral_const_mul, ← L2.inner_def, hdecomp, map_add, inner_add_left, hι_inner,
    zero_add, real_inner_self_eq_norm_sq]

private lemma thm32_orth_lhs_eq (lam₀ : ℝ) {u e₁ w₂ : TauCeti.Wkp0 volume unitBall5 2 2}
    (he₁ : e₁ ∈ biharmonicFirstEigenspace) (hw₂ : w₂ ∈ biharmonicOrthogonalSubmodule)
    (hdecomp : u = e₁ + w₂) :
    ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ u w₂ =
      biharmonicEllipticForm 5 unitBall5 w₂ w₂ +
        lam₀ * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 := by
  have hι_inner : ⟪wkp0ValueL2 5 2 unitBall5 e₁, wkp0ValueL2 5 2 unitBall5 w₂⟫_ℝ = 0 :=
    inner_eq_zero_of_mem_eigenspace_of_mem_orthogonal he₁ hw₂
  have hpA_cross : biharmonicEllipticForm 5 unitBall5 e₁ w₂ = 0 :=
    biharmonicEllipticForm_eq_zero_of_mem_eigenspace_of_mem_orthogonal he₁ hw₂
  rw [hdecomp, ellipticForm_add_left,
    ellipticForm_apply 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ e₁ w₂,
    ellipticForm_apply 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ w₂ w₂]
  simp only [hpA_cross, hι_inner, real_inner_self_eq_norm_sq]; ring

private lemma thm32_orth_component_eq_zero
    {lam₀ a₀ μ_eff κ : ℝ} (ha₀_pos : 0 < a₀)
    (hμ_eff : μ_eff = biharmonicPrincipalEigenvalue 5 unitBall5 + lam₀) (hμ_eff_nn : 0 ≤ μ_eff)
    {a : ℝ → ℝ} (ha_lb : ∀ s : ℝ, a₀ ≤ a s)
    (ha₀_next_gt : κ < a₀ * (biharmonicNextEigenvalue + lam₀))
    {u e₁ w₂ : TauCeti.Wkp0 volume unitBall5 2 2}
    (he₁ : e₁ ∈ biharmonicFirstEigenspace) (hw₂ : w₂ ∈ biharmonicOrthogonalSubmodule)
    (hdecomp : u = e₁ + w₂)
    (hu_sol : IsAutonomousNonlocalWeakSolution 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5)
      lam₀ a (fun _ y ↦ κ * y) u) :
    w₂ = 0 := by
  by_contra hw₂_ne
  have hw₂_sol := (isAutonomousNonlocalWeakSolution_iff.mp hu_sol w₂).2
  rw [thm32_orth_lhs_eq lam₀ he₁ hw₂ hdecomp, thm32_orth_rhs_eq κ he₁ hw₂ hdecomp] at hw₂_sol
  have hnorm_w₂_pos : 0 < ‖wkp0ValueL2 5 2 unitBall5 w₂‖ := norm_pos_iff.mpr fun h0 ↦
    hw₂_ne (wkp0ValueL2_injective 5 2 unitBall5 (h0.trans (map_zero _).symm))
  have haq_ge :
      a₀ ≤ a (ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ u u) :=
    ha_lb _
  have hlow : a₀ * (biharmonicNextEigenvalue + lam₀) * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 ≤
      a (ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ u u) *
        (biharmonicEllipticForm 5 unitBall5 w₂ w₂ +
          lam₀ * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2) := by
    have hp_next : biharmonicNextEigenvalue * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 ≤
        biharmonicEllipticForm 5 unitBall5 w₂ w₂ :=
      biharmonicNextEigenvalue_mul_norm_sq_le hw₂
    have hsum : (biharmonicNextEigenvalue + lam₀) * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 ≤
        biharmonicEllipticForm 5 unitBall5 w₂ w₂ +
          lam₀ * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 := by
      rw [add_mul]; exact add_le_add hp_next le_rfl
    have hnext_nn : 0 ≤ biharmonicNextEigenvalue + lam₀ := by
      linarith only [biharmonicPrincipalEigenvalue_lt_biharmonicNextEigenvalue, hμ_eff, hμ_eff_nn]
    have haq_mul := mul_le_mul_of_nonneg_left hsum (ha₀_pos.le.trans haq_ge)
    have ha0_mul := mul_le_mul_of_nonneg_right haq_ge
      (mul_nonneg hnext_nn (sq_nonneg ‖wkp0ValueL2 5 2 unitBall5 w₂‖))
    rw [← mul_assoc] at ha0_mul
    exact ha0_mul.trans haq_mul
  have hlt_w₂ : κ * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 <
      a₀ * (biharmonicNextEigenvalue + lam₀) * ‖wkp0ValueL2 5 2 unitBall5 w₂‖ ^ 2 :=
    mul_lt_mul_of_pos_right ha₀_next_gt (sq_pos_of_ne_zero hnorm_w₂_pos.ne')
  linarith only [hlow, hlt_w₂, hw₂_sol]

private lemma thm32_no_orderInterval_solution
    {lam₀ C₁ a₀ μ_eff κ s_sol : ℝ} (_hC₁_pos : 0 < C₁) (ha₀_pos : 0 < a₀)
    (_hcoerc : ∀ w : TauCeti.Wkp0 volume unitBall5 2 2,
      C₁ * ‖w‖ ^ 2 ≤ ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ w w)
    (hμ_eff : μ_eff = biharmonicPrincipalEigenvalue 5 unitBall5 + lam₀)
    (hμ_eff_nn : 0 ≤ μ_eff)
    (hs_sol_eq : s_sol = μ_eff * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2)
    {a : ℝ → ℝ} (ha_lb : ∀ s : ℝ, a₀ ≤ a s) (ha_lo : ∀ s : ℝ, s ≤ s_sol → a s = a₀)
    (ha₀_eff_lt : a₀ * μ_eff < κ) (ha₀_next_gt : κ < a₀ * (biharmonicNextEigenvalue + lam₀)) :
    ¬ ∃ u : TauCeti.Wkp0 volume unitBall5 2 2,
      0 ≤ u ∧ u ≤ biharmonicBarrier ∧ u ≠ 0 ∧
      IsAutonomousNonlocalWeakSolution 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ a
        (fun _ y ↦ κ * y) u := by
  rintro ⟨u, hu_nn, hu_le, hu_ne, hu_sol⟩
  obtain ⟨e₁, he₁, w₂, hw₂, hdecomp⟩ := exists_biharmonicFirstEigenspace_add_orthogonal u
  have hw₂_zero : w₂ = 0 :=
    thm32_orth_component_eq_zero ha₀_pos hμ_eff hμ_eff_nn ha_lb ha₀_next_gt he₁ hw₂ hdecomp hu_sol
  have hu_eig : u = e₁ := by rwa [hw₂_zero, add_zero] at hdecomp
  have hnorm_u_pos : 0 < ‖wkp0ValueL2 5 2 unitBall5 u‖ := norm_pos_iff.mpr fun h0 ↦
    hu_ne (wkp0ValueL2_injective 5 2 unitBall5 (h0.trans (map_zero _).symm))
  have hqu : ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ u u =
      μ_eff * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 := by
    rw [ellipticForm_apply, hu_eig, mem_biharmonicFirstEigenspace_iff.mp he₁ e₁,
      real_inner_self_eq_norm_sq, hμ_eff]
    ring
  have hq_le_sol :
      ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ u u ≤ s_sol := by
    have hnorm_le : ‖wkp0ValueL2 5 2 unitBall5 u‖ ≤ ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ :=
      norm_wkp0ValueL2_le_of_nonneg_of_le hu_nn hu_le
    have hnorm_sq :
        ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 ≤ ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [hqu, hs_sol_eq]
    exact mul_le_mul_of_nonneg_left hnorm_sq hμ_eff_nn
  have haq_eq :
      a (ellipticForm 5 2 unitBall5 (biharmonicEllipticForm 5 unitBall5) lam₀ u u) = a₀ :=
    ha_lo _ hq_le_sol
  have hu_sol_self := (isAutonomousNonlocalWeakSolution_iff.mp hu_sol u).2
  have hrhs_u : ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
      (κ * wkp0ValueL2 5 2 unitBall5 u x) * wkp0ValueL2 5 2 unitBall5 u x =
      κ * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 := by
    have hfun : (fun x ↦ (κ * wkp0ValueL2 5 2 unitBall5 u x) * wkp0ValueL2 5 2 unitBall5 u x) =
        fun x ↦ κ * ⟪wkp0ValueL2 5 2 unitBall5 u x, wkp0ValueL2 5 2 unitBall5 u x⟫_ℝ :=
      funext fun x ↦ by rw [RCLike.inner_apply, conj_trivial]; ring
    rw [hfun, integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
  rw [haq_eq, hqu, hrhs_u] at hu_sol_self
  have hlt_u : a₀ * μ_eff * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 <
      κ * ‖wkp0ValueL2 5 2 unitBall5 u‖ ^ 2 :=
    mul_lt_mul_of_pos_right ha₀_eff_lt (sq_pos_of_ne_zero hnorm_u_pos.ne')
  linarith only [hu_sol_self, hlt_u]

/-- **Joint intended-domain non-vacuity witness for Theorem 3.2** (`NODEA_FB_SSG_25.tex:529-539`) at
higher order $m = 2 > 1$ and dimension $N = 5 > 2m = 4$ on $B(0, 1) \subset \mathbb{R}^5$: exhibits
symmetric coercive `biharmonicEllipticForm`, $\lambda_0 > 0$, Lipschitz monotone $a \in [a_0, a_1]$,
subcritical reaction $f(x, y) = \kappa y$ satisfying `\eqref{CCondf1}`, `\eqref{CCCCCondf2}` (both
$\lambda_1(A + C_0 I) > 0$ and $\lambda_1(A + (\lambda_0 + C_0) I) > 0$), `\eqref{Eaaaat}`,
`\eqref{EDswa}`, $a(0)\mu_1 < c_0$, coercive `nonlocalEnergy`, an unconstrained nontrivial global
minimizer $u_0 \ne 0$, and a nontrivial bounded positive weak supersolution
$\overline{u} \in H_0^2(B(0, 1))$ satisfying the weak supersolution inequality against all
nonnegative test functions in $\mathcal{D}(B(0, 1))$ and $H_0^2(B(0, 1))$. -/
theorem exists_theorem32_standing_hypotheses_model :
    let Ω : Opens (EuclideanSpace ℝ (Fin 5)) := unitBall5
    let pA := biharmonicEllipticForm 5 Ω
    let m : ℕ := 2
    let N : ℕ := 5
    1 < m ∧ 2 * m < N ∧
    (∀ u v, pA u v = pA v u) ∧
    ∃ (lam₀ C₁ σ a₀ a₁ K_lip c ρ C₀ C_diss μ_ar R c₀ r₀ : ℝ)
      (a : ℝ → ℝ) (f F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ)
      (u_bar : TauCeti.Wkp0 volume Ω 2 2),
      0 < lam₀ ∧ 0 < C₁ ∧
      (∀ w, C₁ * ‖w‖ ^ 2 ≤ ellipticForm 5 2 Ω pA lam₀ w w) ∧
      0 < σ ∧ 0 < a₀ ∧ a₀ < a₁ ∧ 0 < K_lip ∧
      Continuous a ∧ Monotone a ∧
      (∀ s₁ s₂ : ℝ, |a s₁ - a s₂| ≤ K_lip * |s₁ - s₂|) ∧
      (∀ s : ℝ, σ ≤ a s ∧ a₀ ≤ a s ∧ a s ≤ a₁) ∧
      0 < c ∧ 1 ≤ ρ ∧ ρ + 1 ≤ sobolevCriticalExp 5 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 5), f x 0 = 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y₁ y₂ : ℝ),
        |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ), F x y = ∫ θ in (0 : ℝ)..y, f x θ) ∧
      0 < firstEigenvalue 5 2 Ω pA C₀ ∧
      0 < firstEigenvalue 5 2 Ω pA (lam₀ + C₀) ∧
      0 ≤ C_diss ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ), y * f x y ≤ -C₀ * y ^ 2 + C_diss * y) ∧
      0 < μ_ar ∧ 0 < R ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ),
        R ≤ |y| → 0 < μ_ar * F x y ∧ μ_ar * F x y ≤ y * f x y) ∧
      0 < r₀ ∧ a 0 * firstEigenvalue 5 2 Ω pA lam₀ < c₀ ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ), |y| ≤ r₀ → (c₀ / 2) * y ^ 2 ≤ F x y) ∧
      TauCeti.IsNormCoercive (fun u ↦ (nonlocalEnergy 5 2 Ω pA lam₀ a F u : EReal)) ∧
      0 < u_bar ∧ u_bar ≠ 0 ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 5))),
        0 ≤ wkp0ValueL2 5 2 Ω u_bar x ∧ wkp0ValueL2 5 2 Ω u_bar x ≤ 1) ∧
      (∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 5) → ℝ) x) →
        0 ≤ a (ellipticForm 5 2 Ω pA lam₀ u_bar u_bar) *
            ellipticForm 5 2 Ω pA lam₀ u_bar (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 5))),
            f x (wkp0ValueL2 5 2 Ω u_bar x) *
              wkp0ValueL2 5 2 Ω (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) x) ∧
      (∀ v : TauCeti.Wkp0 volume Ω 2 2, 0 ≤ v →
        0 ≤ a (ellipticForm 5 2 Ω pA lam₀ u_bar u_bar) *
            ellipticForm 5 2 Ω pA lam₀ u_bar v -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 5))),
            f x (wkp0ValueL2 5 2 Ω u_bar x) * wkp0ValueL2 5 2 Ω v x) ∧
      (∃ u₀ : TauCeti.Wkp0 volume Ω 2 2,
        IsMinOn (nonlocalEnergy 5 2 Ω pA lam₀ a F) Set.univ u₀ ∧
        nonlocalEnergy 5 2 Ω pA lam₀ a F u₀ < 0 ∧ u₀ ≠ 0 ∧
        IsAutonomousNonlocalWeakSolution 5 2 Ω pA lam₀ a f u₀) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, biharmonicEllipticForm_symm 5 unitBall5, ?_⟩
  let pA := biharmonicEllipticForm 5 unitBall5
  let μ₀ := biharmonicPrincipalEigenvalue 5 unitBall5
  have hμ₀_ge : (1 / 4 : ℝ) ≤ μ₀ :=
    biharmonicPrincipalEigenvalue_ge_quarter unitBall5_nonempty unitBall5_subset_ball
  have hμ₀_pos : 0 < μ₀ := by linarith
  let r := thm32R
  have hr_pos : 0 < r := thm32R_pos
  have hr_le : r ≤ 1 / 4 := thm32R_le_quarter
  let lam₀ : ℝ := (r / 4) * μ₀
  have hlam₀_pos : 0 < lam₀ := by positivity
  let μ_eff : ℝ := (1 + r / 4) * μ₀
  have hμ_eff_eq : firstEigenvalue 5 2 unitBall5 pA lam₀ = μ_eff := by
    rw [firstEigenvalue_biharmonic_eq unitBall5_nonempty lam₀]
    dsimp only [μ₀, μ_eff, lam₀]; ring
  let κ : ℝ := (1 - r / 3) * μ₀
  have hκ_pos : 0 < κ := mul_pos (by linarith) hμ₀_pos
  let C₁ : ℝ := min 1 lam₀
  obtain ⟨hC₁_pos, hcoerc⟩ := coercive_biharmonicEllipticForm_shift unitBall5 hlam₀_pos
  let a₀ : ℝ := (1 - r / 2) / (1 + r / 4)
  have ha₀_pos : 0 < a₀ := div_pos (by linarith) (by linarith)
  have ha₀_lt_one : a₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let a₁ : ℝ := max 1 (max (κ / 272) (κ / C₁)) + 1
  have ha₀₁ : a₀ < a₁ :=
    lt_of_lt_of_le ha₀_lt_one (by linarith [le_max_left 1 (max (κ / 272) (κ / C₁))])
  have ha₁_272 : κ ≤ 272 * a₁ := by
    have hlt : κ / 272 ≤ a₁ := by
      linarith [(le_max_left (κ / 272) (κ / C₁)).trans (le_max_right 1 _)]
    linarith
  have ha₁_coerc : κ < a₁ * C₁ := by
    have hlt : κ / C₁ < a₁ := by
      linarith [(le_max_right (κ / 272) (κ / C₁)).trans (le_max_right 1 _)]
    exact (div_lt_iff₀ hC₁_pos).mp hlt
  let s_sol : ℝ := μ_eff * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2
  let s_bar : ℝ := ellipticForm 5 2 unitBall5 pA lam₀ biharmonicBarrier biharmonicBarrier
  have hs_lt : s_sol < s_bar := by
    have hray := biharmonicBarrier_rayleigh_strict
    dsimp only [s_sol, s_bar, μ_eff, pA]
    rw [ellipticForm_apply, real_inner_self_eq_norm_sq]
    change (1 + r / 4) * μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 < _
    change μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 < _ at hray
    have hlam_eq : (1 + r / 4) * μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 =
        μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 +
          lam₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 := by
      dsimp only [lam₀]; ring
    linarith
  let K_lip : ℝ := (a₁ - a₀) / (s_bar - s_sol)
  let a : ℝ → ℝ := fun s ↦ min a₁ (a₀ + K_lip * max (s - s_sol) 0)
  obtain ⟨hK_pos, ha_lip, ha_mono, ha_bounds, ha_lo, ha_hi⟩ :=
    thm32_a_properties a₀ a₁ s_sol s_bar ha₀₁ hs_lt
  let f : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ κ * y
  let F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2
  have hs_sol_nn : 0 ≤ s_sol := mul_nonneg (by dsimp only [μ_eff]; positivity) (sq_nonneg _)
  have ha_eig : a 0 * firstEigenvalue 5 2 unitBall5 pA lam₀ < κ := by
    have ha0 : a 0 = a₀ := ha_lo 0 hs_sol_nn
    rw [ha0, hμ_eff_eq]
    have heq : a₀ * μ_eff = (1 - r / 2) * μ₀ := by
      dsimp only [a₀, μ_eff]; field_simp [(by linarith : 1 + r / 4 ≠ 0)]
    rw [heq]; dsimp only [κ]; nlinarith
  have hEig_C₀ : 0 < firstEigenvalue 5 2 unitBall5 pA (-κ) := by
    rw [firstEigenvalue_biharmonic_eq unitBall5_nonempty (-κ)]
    dsimp only [μ₀, κ]; nlinarith
  have hEig_lam_C₀ : 0 < firstEigenvalue 5 2 unitBall5 pA (lam₀ + -κ) := by
    rw [firstEigenvalue_biharmonic_eq unitBall5_nonempty (lam₀ + -κ)]
    dsimp only [μ₀, κ, lam₀]; nlinarith
  have ha_cont : Continuous a := continuous_const.min (continuous_const.add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)))
  have hE_coerc := thm32_nonlocalEnergy_coercive hC₁_pos hcoerc ha₀_pos ha₀₁ hκ_pos.le
    ha₁_coerc (hs_sol_nn.trans hs_lt.le) ha_cont ha_bounds ha_hi
  have hsuper_wkp0 : ∀ v : TauCeti.Wkp0 volume unitBall5 2 2, 0 ≤ v →
      0 ≤ a s_bar * ellipticForm 5 2 unitBall5 pA lam₀ biharmonicBarrier v -
        ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
          f x (wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) * wkp0ValueL2 5 2 unitBall5 v x :=
    fun v hv ↦ biharmonicBarrier_is_weak_supersolution hlam₀_pos (ha₀_pos.trans ha₀₁).le ha₁_272
      (ha_hi s_bar le_rfl) hv
  have hsuper_test : ∀ φ : 𝓓(unitBall5, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 5) → ℝ) x) →
      0 ≤ a s_bar * ellipticForm 5 2 unitBall5 pA lam₀ biharmonicBarrier
          (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) -
        ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
          f x (wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) *
            wkp0ValueL2 5 2 unitBall5 (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) x := fun φ hφ ↦ by
    refine hsuper_wkp0 (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) ?_
    rw [wkp0ValueL2_nonneg_iff, ← Lp.coeFn_nonneg]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, hx]
    exact hφ x
  have hglobal_sol := thm32_global_solution_exists hC₁_pos hκ_pos hcoerc ha_cont
    (fun s ↦ ha₀_pos.le.trans (ha_bounds s).1) ha_eig hE_coerc
  refine ⟨lam₀, C₁, a₀, a₀, a₁, K_lip, κ, 1, -κ, 0, 2, 1, κ, 1, a, f, F, biharmonicBarrier,
    hlam₀_pos, hC₁_pos, hcoerc, ha₀_pos, ha₀_pos, ha₀₁, hK_pos, ha_cont, ha_mono, ha_lip,
    fun s ↦ ⟨(ha_bounds s).1, (ha_bounds s).1, (ha_bounds s).2⟩, hκ_pos, le_rfl,
    by rw [sobolevCriticalExp_def]; norm_num, fun _ ↦ mul_zero κ, thm32_f_lip hκ_pos,
    thm32_f_prim κ, hEig_C₀, hEig_lam_C₀, le_rfl,
    fun _ y ↦ by dsimp only [f]; ring_nf; exact le_rfl,
    by norm_num, one_pos,
    fun _ y hy ↦ ⟨by
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy; norm_num at hy
      exact mul_pos two_pos (mul_pos (half_pos hκ_pos) (sq_pos_of_ne_zero hy_ne)),
      by dsimp [F, f]; ring_nf; exact le_rfl⟩,
    one_pos, ha_eig, fun _ _ _ ↦ le_rfl, hE_coerc, biharmonicBarrier_pos,
    biharmonicBarrier_pos.ne', biharmonicBarrier_le_one_ae, hsuper_test, hsuper_wkp0, hglobal_sol⟩

/-- **Case-2 refutation of Theorem 3.2** (`NODEA_FB_SSG_25.tex:529-539`, `arXiv:2507.20257v1`) for
order $m = 2 > 1$ and $N = 5 > 2m = 4$ on $B(0, 1) \subset \mathbb{R}^5$: there exist a biharmonic
model `(lam₀, a, f, F, u_bar)` satisfying every standing hypothesis of Sections 1 and 3
(`0 < a₀ ≤ a ≤ a₁`, `Monotone a`, Lipschitz `a`, `\eqref{CCondf1}` (`(6)`), `\eqref{CCCCCondf2}`
(`(8)`) with $\lambda_1(A + C_0 I) > 0$, `\eqref{Eaaaat}` (`(18)`), `\eqref{EDswa}` (`(19)`),
$a(0)\mu_1 < c_0$, coercive `nonlocalEnergy`, and nontrivial bounded positive weak supersolution
`u_bar ∈ H_0^2(B(0, 1))`) for which **no** nontrivial nonnegative weak solution `u` lies in the
order interval `[0, u_bar]`. -/
theorem refutes_theorem32_orderInterval_biharmonic :
    let Ω : Opens (EuclideanSpace ℝ (Fin 5)) := unitBall5
    let pA := biharmonicEllipticForm 5 Ω
    1 < (2 : ℕ) ∧ 2 * 2 < (5 : ℕ) ∧
    (∀ u v, pA u v = pA v u) ∧
    ∃ (lam₀ C₁ σ a₀ a₁ K_lip c ρ C₀ C_diss μ_ar R c₀ r₀ : ℝ)
      (a : ℝ → ℝ) (f F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ)
      (u_bar : TauCeti.Wkp0 volume Ω 2 2),
      0 < lam₀ ∧ 0 < C₁ ∧
      (∀ w, C₁ * ‖w‖ ^ 2 ≤ ellipticForm 5 2 Ω pA lam₀ w w) ∧
      0 < σ ∧ 0 < a₀ ∧ a₀ < a₁ ∧ 0 < K_lip ∧
      Continuous a ∧ Monotone a ∧
      (∀ s₁ s₂ : ℝ, |a s₁ - a s₂| ≤ K_lip * |s₁ - s₂|) ∧
      (∀ s : ℝ, σ ≤ a s ∧ a₀ ≤ a s ∧ a s ≤ a₁) ∧
      0 < c ∧ 1 ≤ ρ ∧ ρ + 1 ≤ sobolevCriticalExp 5 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 5), f x 0 = 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y₁ y₂ : ℝ),
        |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ), F x y = ∫ θ in (0 : ℝ)..y, f x θ) ∧
      0 < firstEigenvalue 5 2 Ω pA C₀ ∧
      0 < firstEigenvalue 5 2 Ω pA (lam₀ + C₀) ∧
      0 ≤ C_diss ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ), y * f x y ≤ -C₀ * y ^ 2 + C_diss * y) ∧
      0 < μ_ar ∧ 0 < R ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ),
        R ≤ |y| → 0 < μ_ar * F x y ∧ μ_ar * F x y ≤ y * f x y) ∧
      0 < r₀ ∧ a 0 * firstEigenvalue 5 2 Ω pA lam₀ < c₀ ∧
      (∀ (x : EuclideanSpace ℝ (Fin 5)) (y : ℝ), |y| ≤ r₀ → (c₀ / 2) * y ^ 2 ≤ F x y) ∧
      TauCeti.IsNormCoercive (fun u ↦ (nonlocalEnergy 5 2 Ω pA lam₀ a F u : EReal)) ∧
      0 < u_bar ∧ u_bar ≠ 0 ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 5))),
        0 ≤ wkp0ValueL2 5 2 Ω u_bar x ∧ wkp0ValueL2 5 2 Ω u_bar x ≤ 1) ∧
      (∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 5) → ℝ) x) →
        0 ≤ a (ellipticForm 5 2 Ω pA lam₀ u_bar u_bar) *
            ellipticForm 5 2 Ω pA lam₀ u_bar (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 5))),
            f x (wkp0ValueL2 5 2 Ω u_bar x) *
              wkp0ValueL2 5 2 Ω (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) x) ∧
      (∀ v : TauCeti.Wkp0 volume Ω 2 2, 0 ≤ v →
        0 ≤ a (ellipticForm 5 2 Ω pA lam₀ u_bar u_bar) *
            ellipticForm 5 2 Ω pA lam₀ u_bar v -
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 5))),
            f x (wkp0ValueL2 5 2 Ω u_bar x) * wkp0ValueL2 5 2 Ω v x) ∧
      ¬ ∃ u : TauCeti.Wkp0 volume Ω 2 2,
        0 ≤ u ∧ u ≤ u_bar ∧ u ≠ 0 ∧
        IsAutonomousNonlocalWeakSolution 5 2 Ω pA lam₀ a f u := by
  dsimp only
  refine ⟨by norm_num, by norm_num, biharmonicEllipticForm_symm 5 unitBall5, ?_⟩
  let pA := biharmonicEllipticForm 5 unitBall5
  let μ₀ := biharmonicPrincipalEigenvalue 5 unitBall5
  let μ_next := biharmonicNextEigenvalue
  have hμ₀_ge : (1 / 4 : ℝ) ≤ μ₀ :=
    biharmonicPrincipalEigenvalue_ge_quarter unitBall5_nonempty unitBall5_subset_ball
  have hμ₀_pos : 0 < μ₀ := by linarith
  let r := thm32R
  have hr_pos : 0 < r := thm32R_pos
  have hr_le : r ≤ 1 / 4 := thm32R_le_quarter
  have hr_gap : r * μ₀ ≤ (μ_next - μ₀) / 4 := by
    have hm : r ≤ (μ_next - μ₀) / (4 * μ₀) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hm hμ₀_pos.le
    have hEq : (μ_next - μ₀) / (4 * μ₀) * μ₀ = (μ_next - μ₀) / 4 := by
      field_simp [hμ₀_pos.ne']
    exact hmul.trans_eq hEq
  let lam₀ : ℝ := (r / 4) * μ₀
  have hlam₀_pos : 0 < lam₀ := by positivity
  let μ_eff : ℝ := (1 + r / 4) * μ₀
  have hμ_eff_eq : firstEigenvalue 5 2 unitBall5 pA lam₀ = μ_eff := by
    rw [firstEigenvalue_biharmonic_eq unitBall5_nonempty lam₀]
    dsimp only [μ₀, μ_eff, lam₀]; ring
  let κ : ℝ := (1 - r / 3) * μ₀
  have hκ_pos : 0 < κ := mul_pos (by linarith) hμ₀_pos
  let C₁ : ℝ := min 1 lam₀
  obtain ⟨hC₁_pos, hcoerc⟩ := coercive_biharmonicEllipticForm_shift unitBall5 hlam₀_pos
  let a₀ : ℝ := (1 - r / 2) / (1 + r / 4)
  have ha₀_pos : 0 < a₀ := div_pos (by linarith) (by linarith)
  have ha₀_lt_one : a₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let a₁ : ℝ := max 1 (max (κ / 272) (κ / C₁)) + 1
  have ha₀₁ : a₀ < a₁ :=
    lt_of_lt_of_le ha₀_lt_one (by linarith [le_max_left 1 (max (κ / 272) (κ / C₁))])
  have ha₁_272 : κ ≤ 272 * a₁ := by
    have hlt : κ / 272 ≤ a₁ := by
      linarith [(le_max_left (κ / 272) (κ / C₁)).trans (le_max_right 1 _)]
    linarith
  have ha₁_coerc : κ < a₁ * C₁ := by
    have hlt : κ / C₁ < a₁ := by
      linarith [(le_max_right (κ / 272) (κ / C₁)).trans (le_max_right 1 _)]
    exact (div_lt_iff₀ hC₁_pos).mp hlt
  let s_sol : ℝ := μ_eff * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2
  let s_bar : ℝ := ellipticForm 5 2 unitBall5 pA lam₀ biharmonicBarrier biharmonicBarrier
  have hs_lt : s_sol < s_bar := by
    have hray := biharmonicBarrier_rayleigh_strict
    dsimp only [s_sol, s_bar, μ_eff, pA]
    rw [ellipticForm_apply, real_inner_self_eq_norm_sq]
    change (1 + r / 4) * μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 < _
    change μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 < _ at hray
    have hlam_eq : (1 + r / 4) * μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 =
        μ₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 +
          lam₀ * ‖wkp0ValueL2 5 2 unitBall5 biharmonicBarrier‖ ^ 2 := by
      dsimp only [lam₀]; ring
    linarith
  let K_lip : ℝ := (a₁ - a₀) / (s_bar - s_sol)
  let a : ℝ → ℝ := fun s ↦ min a₁ (a₀ + K_lip * max (s - s_sol) 0)
  obtain ⟨hK_pos, ha_lip, ha_mono, ha_bounds, ha_lo, ha_hi⟩ :=
    thm32_a_properties a₀ a₁ s_sol s_bar ha₀₁ hs_lt
  let f : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ κ * y
  let F : EuclideanSpace ℝ (Fin 5) → ℝ → ℝ := fun _ y ↦ (κ / 2) * y ^ 2
  have hs_sol_nn : 0 ≤ s_sol := mul_nonneg (by dsimp only [μ_eff]; positivity) (sq_nonneg _)
  have ha₀_eff_lt : a₀ * μ_eff < κ := by
    have heq : a₀ * μ_eff = (1 - r / 2) * μ₀ := by
      dsimp only [a₀, μ_eff]; field_simp [(by linarith : 1 + r / 4 ≠ 0)]
    rw [heq]; dsimp only [κ]; nlinarith
  have ha_eig : a 0 * firstEigenvalue 5 2 unitBall5 pA lam₀ < κ := by
    have ha0 : a 0 = a₀ := ha_lo 0 hs_sol_nn
    rw [ha0, hμ_eff_eq]; exact ha₀_eff_lt
  have ha₀_next_gt : κ < a₀ * (μ_next + lam₀) := by
    have hnext_ge : (1 + 4 * r) * μ₀ ≤ μ_next := by linarith
    have h1 : (1 + 17 / 4 * r) * μ₀ ≤ μ_next + lam₀ := by dsimp only [lam₀]; linarith
    have h2 : a₀ * ((1 + 17 / 4 * r) * μ₀) ≤ a₀ * (μ_next + lam₀) :=
      mul_le_mul_of_nonneg_left h1 ha₀_pos.le
    have hpoly : (1 - r / 3) * (1 + r / 4) < (1 - r / 2) * (1 + 17 / 4 * r) := by nlinarith
    have h3 : κ * (1 + r / 4) < (1 - r / 2) * ((1 + 17 / 4 * r) * μ₀) := by
      dsimp only [κ]; nlinarith
    have h4 : κ < a₀ * ((1 + 17 / 4 * r) * μ₀) := by
      have h14 : 0 < 1 + r / 4 := by linarith
      dsimp only [a₀]
      rwa [div_mul_eq_mul_div, lt_div_iff₀ h14]
    exact lt_of_lt_of_le h4 h2
  have ha_cont : Continuous a := continuous_const.min (continuous_const.add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)))
  have hEig_C₀ : 0 < firstEigenvalue 5 2 unitBall5 pA (-κ) := by
    rw [firstEigenvalue_biharmonic_eq unitBall5_nonempty (-κ)]
    dsimp only [μ₀, κ]; nlinarith
  have hEig_lam_C₀ : 0 < firstEigenvalue 5 2 unitBall5 pA (lam₀ + -κ) := by
    rw [firstEigenvalue_biharmonic_eq unitBall5_nonempty (lam₀ + -κ)]
    dsimp only [μ₀, κ, lam₀]; nlinarith
  have hE_coerc := thm32_nonlocalEnergy_coercive hC₁_pos hcoerc ha₀_pos ha₀₁ hκ_pos.le
    ha₁_coerc (hs_sol_nn.trans hs_lt.le) ha_cont ha_bounds ha_hi
  have hsuper_wkp0 : ∀ v : TauCeti.Wkp0 volume unitBall5 2 2, 0 ≤ v →
      0 ≤ a s_bar * ellipticForm 5 2 unitBall5 pA lam₀ biharmonicBarrier v -
        ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
          f x (wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) * wkp0ValueL2 5 2 unitBall5 v x :=
    fun v hv ↦ biharmonicBarrier_is_weak_supersolution hlam₀_pos (ha₀_pos.trans ha₀₁).le ha₁_272
      (ha_hi s_bar le_rfl) hv
  have hsuper_test : ∀ φ : 𝓓(unitBall5, ℝ),
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin 5) → ℝ) x) →
      0 ≤ a s_bar * ellipticForm 5 2 unitBall5 pA lam₀ biharmonicBarrier
          (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) -
        ∫ x in (unitBall5 : Set (EuclideanSpace ℝ (Fin 5))),
          f x (wkp0ValueL2 5 2 unitBall5 biharmonicBarrier x) *
            wkp0ValueL2 5 2 unitBall5 (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) x := fun φ hφ ↦ by
    refine hsuper_wkp0 (TauCeti.Wkp0.ofTestFunctionₗ 2 φ) ?_
    rw [wkp0ValueL2_nonneg_iff, ← Lp.coeFn_nonneg]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [wkp0ValueL2_apply, TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ, hx]
    exact hφ x
  have hno_sol := thm32_no_orderInterval_solution hC₁_pos ha₀_pos hcoerc
    (show μ_eff = μ₀ + lam₀ by dsimp only [μ_eff, lam₀]; ring)
    (by dsimp only [μ_eff]; positivity) rfl (fun s ↦ (ha_bounds s).1) ha_lo ha₀_eff_lt ha₀_next_gt
  refine ⟨lam₀, C₁, a₀, a₀, a₁, K_lip, κ, 1, -κ, 0, 2, 1, κ, 1, a, f, F, biharmonicBarrier,
    hlam₀_pos, hC₁_pos, hcoerc, ha₀_pos, ha₀_pos, ha₀₁, hK_pos, ha_cont, ha_mono, ha_lip,
    fun s ↦ ⟨(ha_bounds s).1, (ha_bounds s).1, (ha_bounds s).2⟩, hκ_pos, le_rfl,
    by rw [sobolevCriticalExp_def]; norm_num, fun _ ↦ mul_zero κ, thm32_f_lip hκ_pos,
    thm32_f_prim κ, hEig_C₀, hEig_lam_C₀, le_rfl,
    fun _ y ↦ by dsimp only [f]; ring_nf; exact le_rfl,
    by norm_num, one_pos,
    fun _ y hy ↦ ⟨by
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy; norm_num at hy
      exact mul_pos two_pos (mul_pos (half_pos hκ_pos) (sq_pos_of_ne_zero hy_ne)),
      by dsimp [F, f]; ring_nf; exact le_rfl⟩,
    one_pos, ha_eig, fun _ _ _ ↦ le_rfl, hE_coerc, biharmonicBarrier_pos,
    biharmonicBarrier_pos.ne', biharmonicBarrier_le_one_ae, hsuper_test, hsuper_wkp0, hno_sol⟩

end Theorem32Refutation

end Papers.arxiv_2507_20257
