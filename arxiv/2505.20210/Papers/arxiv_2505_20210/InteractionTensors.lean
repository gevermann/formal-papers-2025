module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Huang, Irene M. Gamba, Chi-Wang Shu, "A
   structure-preserving multiscale solver for particle-wave interaction in non-uniform
   magnetized plasmas", arXiv:2505.20210 (v1), https://arxiv.org/abs/2505.20210. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20210.ConservativeScheme
public import Papers.arxiv_2505_20210.TrajectoryBundle
public import Papers.arxiv_2505_20210.TrajectorialAveraging

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interpolated Hamiltonians, Tensor Sparsity, and Element-Wise Diffusion Matrices

This module formalizes Section 6 (Sections 6.1–6.3) of Kun Huang, Irene M. Gamba, and Chi-Wang Shu,
*"A structure-preserving multiscale solver for particle-wave interaction in non-uniform
magnetized plasmas"* (`arXiv:2505.20210v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_20210.HSpace`,
  `Papers.arxiv_2505_20210.interpolatedHamiltonian_trajBundle`: Section 6.1 interpolated
  Hamiltonian space $\mathcal{H}$ (`Q^0(R) × P^1(T)`) and Theorem 6 (`thm_interpolate_traj`)
  proving `{H, 1_{S × R}} = 0` pointwise away from `frontier S` and distributionally.
* `Papers.arxiv_2505_20210.cutoffBundle_invariant`: Section 6.2 persistence of cut-off
  trajectory bundles under restriction to bounded radial domains.
* `Papers.arxiv_2505_20210.particleMassMatrix`, `Papers.arxiv_2505_20210.plasmonMassMatrix`,
  `Papers.arxiv_2505_20210.interactionTensorH`, `Papers.arxiv_2505_20210.sparseTensorB`,
  `Papers.arxiv_2505_20210.interactionTensorH_eq_delta_mul_sparseTensorB`: exact sparsity
  $H_{qsmn} = \delta_{qs} B_{qmn}$ (`Eq. (6.1)`–`(6.2)`).
* `Papers.arxiv_2505_20210.SolvesTensorODESystem`,
  `Papers.arxiv_2505_20210.semiDiscrete_iff_tensorODESystem`,
  `Papers.arxiv_2505_20210.q0BetaVec`, `Papers.arxiv_2505_20210.q0CellDiffusionMatrix`,
  `Papers.arxiv_2505_20210.q0CellDiffusionMatrix_symm_posSemidef`: equivalence between the
  semi-discrete weak scheme and the sparse tensor ODE system (`Eq. (6.3)`), plus symmetry and
  positive semidefiniteness of the element-wise `2 × 2` diffusion matrices `D^{ij}[η_q, λ_ξ]`.

## Source correspondence

* Section 6.1 (`arXiv:2505.20210v1`, lines 787–814): `HSpace`, `interpolatedHamiltonian_trajBundle`
  (Theorem 6).
* Section 6.2 (`arXiv:2505.20210v1`, lines 815–821): `cutoffBundle_invariant`.
* Section 6.3 (`arXiv:2505.20210v1`, lines 823–926): `particleMassMatrix`, `plasmonMassMatrix`,
  `plasmonMassMatrix_eq_delta`, `interactionTensorH`, `sparseTensorB`,
  `interactionTensorH_eq_delta_mul_sparseTensorB`, `SolvesTensorODESystem`,
  `semiDiscrete_iff_tensorODESystem`, `q0BetaVec`, `q0CellDiffusionMatrix`,
  `q0CellDiffusionMatrix_symm_posSemidef`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_20210

/-! ### Section 6.1–6.2: Interpolated Hamiltonian `H` and Trajectory Bundle Theorem -/

/-- Interpolated Hamiltonian space `H`:
on a rectangular partition `M_a` of `Ω_a = ℝ_{q_φ} × ℝ_{k_z}` and a triangular partition `M_b`
of `Ω_b = ℝ_{k_r} × (0, R_max)`, `H ∈ HSpace M_a M_b` means on each `M_a.cell idx`,
`H(·, ·, q_φ, k_z)` agrees with a continuous piecewise-affine (`P^1`) function `H_slice` on `M_b`
(constant in `(q_φ, k_z)`, i.e. `Q^0(R) × P^1(T)`). -/
def HSpace {ι : Type*} [Fintype ι] {Ω_b : Set (EuclideanSpace ℝ (Fin 2))}
    (M_a : RectMesh 2) (M_b : TriangularMesh Ω_b ι)
    (H : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ idx : CellIdx M_a, ∃ H_slice : EuclideanSpace ℝ (Fin 2) → ℝ,
    IsPiecewiseAffineOnMesh M_b H_slice ∧
      ∀ (qphi kz : ℝ), vec2CS qphi kz ∈ M_a.cell idx →
        ∀ kr r : ℝ, vec2CS kr r ∈ Ω_b →
          H kr qphi kz r = H_slice (vec2CS kr r)

theorem HSpace_def {ι : Type*} [Fintype ι] {Ω_b : Set (EuclideanSpace ℝ (Fin 2))}
    (M_a : RectMesh 2) (M_b : TriangularMesh Ω_b ι) (H : ℝ → ℝ → ℝ → ℝ → ℝ) :
    HSpace M_a M_b H ↔
      ∀ idx : CellIdx M_a, ∃ H_slice : EuclideanSpace ℝ (Fin 2) → ℝ,
        IsPiecewiseAffineOnMesh M_b H_slice ∧
          ∀ (qphi kz : ℝ), vec2CS qphi kz ∈ M_a.cell idx →
            ∀ kr r : ℝ, vec2CS kr r ∈ Ω_b →
              H kr qphi kz r = H_slice (vec2CS kr r) :=
  Iff.rfl

private theorem interpolatedHamiltonian_trajBundle_pointwise
    (M_a : RectMesh 2) {idx : CellIdx M_a} {H : ℝ → ℝ → ℝ → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_open : IsOpen S)
    {kr qphi kz r : ℝ} (hz_a : vec2CS qphi kz ∈ M_a.cell idx) (hz_S : vec2CS kr r ∈ S) :
    radialPoissonBracket H
      (fun kr' qphi' kz' r' ↦ by
        classical
        exact if vec2CS kr' r' ∈ S ∧ vec2CS qphi' kz' ∈ M_a.cell idx then (1 : ℝ) else 0)
      kr qphi kz r = 0 := by
  classical
  let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun kr' qphi' kz' r' ↦ by
    classical
    exact if vec2CS kr' r' ∈ S ∧ vec2CS qphi' kz' ∈ M_a.cell idx then 1 else 0
  have h1_kr : (fun kr' ↦ η kr' qphi kz r) =ᶠ[𝓝 kr] fun _ ↦ 1 := by
    have ho : IsOpen {kr' : ℝ | vec2CS kr' r ∈ S} :=
      hS_open.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_id; exact continuous_const]))
    filter_upwards [ho.mem_nhds hz_S] with kr' hkr'
    simp [η, hkr', hz_a]
  have h1_r : (fun r' ↦ η kr qphi kz r') =ᶠ[𝓝 r] fun _ ↦ 1 := by
    have ho : IsOpen {r' : ℝ | vec2CS kr r' ∈ S} :=
      hS_open.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_const; exact continuous_id]))
    filter_upwards [ho.mem_nhds hz_S] with r' hr'
    simp [η, hr', hz_a]
  have hd_kr : deriv (fun kr' ↦ η kr' qphi kz r) kr = 0 := by
    rw [h1_kr.deriv_eq, deriv_const]
  have hd_r : deriv (fun r' ↦ η kr qphi kz r') r = 0 := by
    rw [h1_r.deriv_eq, deriv_const]
  simp only [radialPoissonBracket_def]
  have hkr_eq : (fun kr' ↦ if vec2CS kr' r ∈ S ∧ vec2CS qphi kz ∈ M_a.cell idx
      then (1 : ℝ) else 0) = fun kr' ↦ η kr' qphi kz r := by
    ext kr'; simp only [η]
  have hr_eq : (fun r' ↦ if vec2CS kr r' ∈ S ∧ vec2CS qphi kz ∈ M_a.cell idx
      then (1 : ℝ) else 0) = fun r' ↦ η kr qphi kz r' := by
    ext r'; simp only [η]
  rw [hkr_eq, hr_eq, hd_kr, hd_r]
  ring

/-- Trajectory-bundle invariance for interpolated Hamiltonians:
for `H ∈ HSpace M_a M_b` on `M_a` (`Ω_a = ℝ_{q_φ} × ℝ_{k_z}`) and `M_b`
(`Ω_b = ℝ_{k_r} × (0, R_max)`), let `H_slice` be the `(k_r, r)`-slice of `H` on `R = M_a.cell idx`,
and let `S` be a trajectory bundle of `H_slice` on `Ω_b` (`S ∈ trajectoryBundles Ω_b H_slice I`
for an open interval `I`). Then:
1. At every point `(k_r, q_φ, k_z, r)` off `frontier S` with `(q_φ, k_z) ∈ R` and `(k_r, r) ∈ Ω_b`,
   the pointwise Poisson bracket `{H, 1_{S × R}}` vanishes;
2. On any interior rectangle `[c, d] × [a, b]` (`c ≤ k_r ≤ d`, `a ≤ r ≤ b`) inside `S` where
   `H_slice` is `C²` and for any `C¹` test function `φ(k_r, r)` vanishing on the rectangle boundary,
   the weak pairing `∫_a^b ∫_c^d 1_S {H, φ}` vanishes via 2D integration by parts
   (`radialPoissonBracket_integral_skew`), confirming `{H, 1_{S × R}} = 0` in `D'(Ω_b × R)`. -/
theorem interpolatedHamiltonian_trajBundle {ι : Type*} [Fintype ι]
    {Ω_b : Set (EuclideanSpace ℝ (Fin 2))}
    (M_a : RectMesh 2) (M_b : TriangularMesh Ω_b ι)
    {H : ℝ → ℝ → ℝ → ℝ → ℝ} (hH : HSpace M_a M_b H)
    (idx : CellIdx M_a) {I : Set ℝ} (hI : IsOpen I)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S ∈ trajectoryBundles Ω_b (hH idx).choose I) :
    (∀ kr qphi kz r, vec2CS qphi kz ∈ M_a.cell idx → vec2CS kr r ∈ Ω_b →
      vec2CS kr r ∉ frontier S →
      radialPoissonBracket H
        (fun kr' qphi' kz' r' ↦ by
          classical
          exact if vec2CS kr' r' ∈ S ∧ vec2CS qphi' kz' ∈ M_a.cell idx then (1 : ℝ) else 0)
        kr qphi kz r = 0) ∧
    (∀ (φ : ℝ → ℝ → ℝ) (qphi kz : ℝ), vec2CS qphi kz ∈ M_a.cell idx →
      ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      (Set.Icc c d ×ˢ Set.Icc a b ⊆ {p : ℝ × ℝ | vec2CS p.1 p.2 ∈ S}) →
      ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (hH idx).choose (vec2CS p.1 p.2)) →
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ φ p.1 p.2) →
      (∀ p : ℝ × ℝ, p ∈ Set.Icc c d ×ˢ Set.Icc a b → p ∉ Set.Ioo c d ×ˢ Set.Ioo a b →
        φ p.1 p.2 = 0) →
      (∫ r in a..b, ∫ kr in c..d,
        (by classical exact if vec2CS kr r ∈ S then (1 : ℝ) else 0) *
          radialPoissonBracket H (fun kr' _ _ r' ↦ φ kr' r') kr qphi kz r) = 0) := by
  classical
  let H_slice := (hH idx).choose
  have hspec := (hH idx).choose_spec
  have hS_open : IsOpen S :=
    isOpen_of_mem_trajectoryBundles M_b.isOpen_domain hspec.1.continuousOn_domain hI hS
  have hS_sub : S ⊆ Ω_b := subset_domain_of_mem_trajectoryBundles hS
  refine ⟨fun kr qphi kz r hz_a _ hz_off ↦ ?_, ?_⟩
  · by_cases hzS : vec2CS kr r ∈ S
    · exact interpolatedHamiltonian_trajBundle_pointwise M_a hS_open hz_a hzS
    · have hnot_cl : vec2CS kr r ∉ closure S :=
        fun hcl ↦ hz_off ⟨hcl, fun hi ↦ hzS (interior_subset hi)⟩
      let η : ℝ → ℝ → ℝ → ℝ → ℝ := fun kr' qphi' kz' r' ↦ by
        classical
        exact if vec2CS kr' r' ∈ S ∧ vec2CS qphi' kz' ∈ M_a.cell idx then 1 else 0
      have h0_kr : (fun kr' ↦ η kr' qphi kz r) =ᶠ[𝓝 kr] fun _ ↦ 0 := by
        have ho : IsOpen {kr' : ℝ | vec2CS kr' r ∈ (closure S)ᶜ} :=
          isClosed_closure.isOpen_compl.preimage ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun j ↦ by
              fin_cases j <;> [exact continuous_id; exact continuous_const]))
        filter_upwards [ho.mem_nhds hnot_cl] with kr' hkr'
        have hns : vec2CS kr' r ∉ S := fun hs ↦ hkr' (subset_closure hs)
        simp [η, hns]
      have h0_r : (fun r' ↦ η kr qphi kz r') =ᶠ[𝓝 r] fun _ ↦ 0 := by
        have ho : IsOpen {r' : ℝ | vec2CS kr r' ∈ (closure S)ᶜ} :=
          isClosed_closure.isOpen_compl.preimage ((PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun j ↦ by
              fin_cases j <;> [exact continuous_const; exact continuous_id]))
        filter_upwards [ho.mem_nhds hnot_cl] with r' hr'
        have hns : vec2CS kr r' ∉ S := fun hs ↦ hr' (subset_closure hs)
        simp [η, hns]
      have hd_kr : deriv (fun kr' ↦ η kr' qphi kz r) kr = 0 := by
        rw [h0_kr.deriv_eq, deriv_const]
      have hd_r : deriv (fun r' ↦ η kr qphi kz r') r = 0 := by
        rw [h0_r.deriv_eq, deriv_const]
      simp only [radialPoissonBracket_def]
      have hkr_eq : (fun kr' ↦ if vec2CS kr' r ∈ S ∧ vec2CS qphi kz ∈ M_a.cell idx
          then (1 : ℝ) else 0) = fun kr' ↦ η kr' qphi kz r := by
        ext kr'; simp only [η]
      have hr_eq : (fun r' ↦ if vec2CS kr r' ∈ S ∧ vec2CS qphi kz ∈ M_a.cell idx
          then (1 : ℝ) else 0) = fun r' ↦ η kr qphi kz r' := by
        ext r'; simp only [η]
      rw [hkr_eq, hr_eq, hd_kr, hd_r]
      ring
  · intro φ qphi kz hz_a a b c d hab hcd hsub_S hH_cd hφ_cd hbdry
    let ψ : ℝ → ℝ → ℝ → ℝ → ℝ := fun kr' _ _ r' ↦ φ kr' r'
    let η1 : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
    have hcongr_in : ∀ r ∈ Set.uIcc a b,
        (∫ kr in c..d, (if vec2CS kr r ∈ S then (1 : ℝ) else 0) *
            radialPoissonBracket H ψ kr qphi kz r) =
          ∫ kr in c..d, η1 kr qphi kz r * radialPoissonBracket H ψ kr qphi kz r := by
      intro r hr
      refine intervalIntegral.integral_congr fun kr hkr ↦ ?_
      rw [Set.uIcc_of_le hab] at hr
      rw [Set.uIcc_of_le hcd] at hkr
      have hmemS : vec2CS kr r ∈ S := hsub_S (show (kr, r) ∈ Set.Icc c d ×ˢ Set.Icc a b from
        ⟨hkr, hr⟩)
      simp [η1, hmemS]
    rw [intervalIntegral.integral_congr hcongr_in]
    have hcongr_H : ∀ r ∈ Set.uIcc a b,
        (∫ kr in c..d, η1 kr qphi kz r * radialPoissonBracket H ψ kr qphi kz r) =
          ∫ kr in c..d, η1 kr qphi kz r *
            radialPoissonBracket (fun kr' _ _ r' ↦ H_slice (vec2CS kr' r')) ψ kr qphi kz r := by
      intro r hr
      refine intervalIntegral.integral_congr fun kr hkr ↦ ?_
      rw [Set.uIcc_of_le hab] at hr
      rw [Set.uIcc_of_le hcd] at hkr
      have hmemS : vec2CS kr r ∈ S := hsub_S (show (kr, r) ∈ Set.Icc c d ×ˢ Set.Icc a b from
        ⟨hkr, hr⟩)
      have hmemΩ : vec2CS kr r ∈ Ω_b := hS_sub hmemS
      have heq_kr : (fun kr' ↦ H kr' qphi kz r) =ᶠ[𝓝 kr] fun kr' ↦ H_slice (vec2CS kr' r) := by
        have ho : IsOpen {kr' : ℝ | vec2CS kr' r ∈ Ω_b} :=
          M_b.isOpen_domain.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
            fin_cases j <;> [exact continuous_id; exact continuous_const]))
        filter_upwards [ho.mem_nhds hmemΩ] with kr' hkr'
        exact hspec.2 qphi kz hz_a kr' r hkr'
      have heq_r : (fun r' ↦ H kr qphi kz r') =ᶠ[𝓝 r] fun r' ↦ H_slice (vec2CS kr r') := by
        have ho : IsOpen {r' : ℝ | vec2CS kr r' ∈ Ω_b} :=
          M_b.isOpen_domain.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
            fin_cases j <;> [exact continuous_const; exact continuous_id]))
        filter_upwards [ho.mem_nhds hmemΩ] with r' hr'
        exact hspec.2 qphi kz hz_a kr r' hr'
      simp only [radialPoissonBracket_def, heq_kr.deriv_eq, heq_r.deriv_eq]
    rw [intervalIntegral.integral_congr hcongr_H]
    rw [radialPoissonBracket_integral_skew (disp := fun kr' _ _ r' ↦ H_slice (vec2CS kr' r'))
      (N := ψ) (η := η1)]
    · have h0 : ∀ r ∈ Set.uIcc a b,
          (∫ kr in c..d, ψ kr qphi kz r *
            radialPoissonBracket (fun kr' _ _ r' ↦ H_slice (vec2CS kr' r')) η1 kr qphi kz r) =
            0 := fun r _ ↦ by
        have hpt0 : ∀ kr, ψ kr qphi kz r *
            radialPoissonBracket (fun kr' _ _ r' ↦ H_slice (vec2CS kr' r')) η1 kr qphi kz r =
            0 := fun kr ↦ by
          rw [radialPoissonBracket_const, mul_zero]
        simp [hpt0]
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, neg_zero]
    · exact hH_cd
    · exact hφ_cd
    · exact contDiff_const
    · intro kr hkr
      rw [Set.uIcc_of_le hcd] at hkr
      refine ⟨?_, ?_⟩
      · simp [η1, ψ, hbdry (kr, a) ⟨hkr, Set.left_mem_Icc.mpr hab⟩ (fun h ↦ by linarith [h.2.1])]
      · simp [η1, ψ, hbdry (kr, b) ⟨hkr, Set.right_mem_Icc.mpr hab⟩ (fun h ↦ by linarith [h.2.2])]
    · intro r hr
      rw [Set.uIcc_of_le hab] at hr
      refine ⟨?_, ?_⟩
      · simp [η1, ψ, hbdry (c, r) ⟨Set.left_mem_Icc.mpr hcd, hr⟩ (fun h ↦ by linarith [h.1.1])]
      · simp [η1, ψ, hbdry (d, r) ⟨Set.right_mem_Icc.mpr hcd, hr⟩ (fun h ↦ by linarith [h.1.2])]

/-- Cut-off trajectory bundle persistence:
a trajectory bundle `S` on the unbounded cut-off domain `Ω_b = {z | 0 < z 1}` restricts to a
union of trajectory bundles on any bounded radial sub-domain `Ω_b^L ⊆ Ω_b` and preserves
invariance `{H_slice, 1_S} = 0` on `Ω_b^L`. -/
theorem cutoffBundle_invariant {Ω_b Ω_bL : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_sub : Ω_bL ⊆ Ω_b) (hΩL_open : IsOpen Ω_bL)
    {H_slice : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContinuousOn H_slice Ω_b)
    {I : Set ℝ} (hI : IsOpen I)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S ∈ trajectoryBundles Ω_b H_slice I) :
    (∀ z ∈ Ω_bL ∩ S, connectedComponentIn (Ω_bL ∩ H_slice ⁻¹' I) z ⊆ Ω_bL ∩ S) ∧
    (∀ S' ∈ trajectoryBundles Ω_bL H_slice I, IsOpen S' ∧ (S' ⊆ S ∨ Disjoint S' S)) := by
  have hS_sub_HI : S ⊆ Ω_b ∩ H_slice ⁻¹' I := subset_of_mem_trajectoryBundles hS
  have hsub_dom : Ω_bL ∩ H_slice ⁻¹' I ⊆ Ω_b ∩ H_slice ⁻¹' I :=
    fun z hz ↦ ⟨hΩ_sub hz.1, hz.2⟩
  have hcomp_sub : ∀ z ∈ Ω_bL ∩ S,
      connectedComponentIn (Ω_bL ∩ H_slice ⁻¹' I) z ⊆ Ω_bL ∩ S := by
    intro z ⟨hzL, hzS⟩ w hw
    have hw_sub : w ∈ Ω_bL ∩ H_slice ⁻¹' I := connectedComponentIn_subset _ _ hw
    refine ⟨hw_sub.1, ?_⟩
    have hcomp_mono := connectedComponentIn_mono z hsub_dom hw
    rwa [← eq_connectedComponentIn_of_mem hS hzS] at hcomp_mono
  refine ⟨hcomp_sub, fun S' hS' ↦ ⟨isOpen_of_mem_trajectoryBundles hΩL_open (hH.mono hΩ_sub) hI hS',
    ?_⟩⟩
  rcases mem_trajectoryBundles_iff.mp hS' with ⟨z', hz', rfl⟩
  by_cases hzS : z' ∈ S
  · left
    exact (hcomp_sub z' ⟨hz'.1, hzS⟩).trans Set.inter_subset_right
  · right
    rw [Set.disjoint_left]
    intro w hw' hwS
    have hzw : connectedComponentIn (Ω_b ∩ H_slice ⁻¹' I) z' =
        connectedComponentIn (Ω_b ∩ H_slice ⁻¹' I) w :=
      connectedComponentIn_eq (connectedComponentIn_mono z' hsub_dom hw')
    have hz_in_S : z' ∈ S := by
      rw [eq_connectedComponentIn_of_mem hS hwS, ← hzw]
      exact mem_connectedComponentIn (hsub_dom hz')
    exact hzS hz_in_S

/-! ### Section 6.3: Interaction Tensors `H_{qsmn} = δ_{qs} B_{qmn}`, ODE System, and `D^{ij}` -/

/-- Particle mass matrix `M_{im} = (φ_i, φ_m)_{px}`. -/
noncomputable def particleMassMatrix (D : CutoffDiscretization) {nP : ℕ}
    (φBasis : Fin nP → ParticleTestSpace D) (i m : Fin nP) : ℝ :=
  particleInner D (φBasis i) (φBasis m)

theorem particleMassMatrix_def (D : CutoffDiscretization) {nP : ℕ}
    (φBasis : Fin nP → ParticleTestSpace D) (i m : Fin nP) :
    particleMassMatrix D φBasis i m = particleInner D (φBasis i) (φBasis m) := rfl

/-- Plasmon mass matrix `G_{js} = (η_j, η_s)_{kx}`. -/
noncomputable def plasmonMassMatrix (D : CutoffDiscretization) (j s : Fin D.numBundles) : ℝ :=
  plasmonInner D (PlasmonTestSpace.basis D j) (PlasmonTestSpace.basis D s)

theorem plasmonMassMatrix_def (D : CutoffDiscretization) (j s : Fin D.numBundles) :
    plasmonMassMatrix D j s =
      plasmonInner D (PlasmonTestSpace.basis D j) (PlasmonTestSpace.basis D s) := rfl

/-- Exact diagonality of the plasmon mass matrix:
`G_{js} = δ_{js} G_{ss}` with `G_{ss} = volume(S_s) > 0`. -/
theorem plasmonMassMatrix_eq_delta (D : CutoffDiscretization) (j s : Fin D.numBundles) :
    plasmonMassMatrix D j s = if j = s then (volume (D.bundles s)).toReal else 0 := by
  simp only [plasmonMassMatrix, plasmonInner_def, PlasmonTestSpace.basis_apply]
  by_cases hjs : j = s
  · subst hjs
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp
    · intro q _ hne
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [ite_eq_right hjs]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hqj : q = j
    · subst hqj; simp [hjs]
    · simp [hqj]

theorem plasmonMassMatrix_diag_pos (D : CutoffDiscretization) (s : Fin D.numBundles) :
    0 < plasmonMassMatrix D s s := by
  rw [plasmonMassMatrix_eq_delta, ite_eq_left rfl]
  exact ENNReal.toReal_pos (D.hbundles_posVol s).ne' (D.hbundles_finVol s).ne

/-- 4-index interaction tensor $H_{qsmn}$:
$H_{qsmn} = \iiint_{pkx} \eta_q \eta_s (\mathcal{L}_h \phi_m)
(\mathcal{L}_h \phi_n) \mathcal{B}_\varepsilon$. -/
noncomputable def interactionTensorH (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D)
    (q s : Fin D.numBundles) (m n : Fin nP) : ℝ := by
  classical
  exact ∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0),
    ∫ x in D.pMesh.cell idxP,
      ∫ y in D.bundles q,
        if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
          2 * Real.pi * x 1 * (PlasmonTestSpace.basis D s).eval D y *
            B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
            discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
            discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
        else 0

/-- 3-index sparse interaction tensor $B_{qmn}$:
$B_{qmn} = \iiint_{pkx} \eta_q (\mathcal{L}_h \phi_m)
(\mathcal{L}_h \phi_n) \mathcal{B}_\varepsilon$. -/
noncomputable def sparseTensorB (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D)
    (q : Fin D.numBundles) (m n : Fin nP) : ℝ := by
  classical
  exact ∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0),
    ∫ x in D.pMesh.cell idxP,
      ∫ y in D.bundles q,
        if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
          2 * Real.pi * x 1 *
            B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
            discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
            discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
        else 0

/-- Exact tensor sparsity identity:
because the trajectory-bundle basis functions `η_q = 1_{S_q}` have pairwise disjoint supports,
$H_{qsmn} = \delta_{qs} B_{qmn}$. -/
theorem interactionTensorH_eq_delta_mul_sparseTensorB (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D)
    (E_h : ParticleTestSpace D) (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D)
    (q s : Fin D.numBundles) (m n : Fin nP) :
    interactionTensorH D u B kPar_h omega_h E_h B_eps φBasis q s m n =
      if q = s then sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n else 0 := by
  classical
  by_cases hqs : q = s
  · subst hqs
    rw [ite_eq_left rfl]
    simp only [interactionTensorH, sparseTensorB]
    refine Finset.sum_congr rfl fun idxP _ ↦ Finset.sum_congr rfl fun idxR _ ↦ ?_
    refine setIntegral_congr_fun (D.pMesh.measurableSet_cell idxP) fun x _ ↦ ?_
    refine setIntegral_congr_fun (D.hbundles_meas q) fun y hy ↦ ?_
    rw [PlasmonTestSpace.eval_basis, ite_eq_left hy, mul_one]
  · rw [ite_eq_right hqs]
    simp only [interactionTensorH]
    refine Finset.sum_eq_zero fun idxP _ ↦ Finset.sum_eq_zero fun idxR _ ↦ ?_
    have hx0 : ∀ x : EuclideanSpace ℝ (Fin 2),
        (∫ y in D.bundles q,
          if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * (PlasmonTestSpace.basis D s).eval D y *
              B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) = 0 := by
      intro x
      have hy0 : ∀ y ∈ D.bundles q,
          (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * (PlasmonTestSpace.basis D s).eval D y *
              B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) = 0 := by
        intro y hy
        have hnot : y ∉ D.bundles s := Set.disjoint_left.mp (D.hbundles_disj hqs) hy
        rw [PlasmonTestSpace.eval_basis, ite_eq_right hnot]
        split_ifs <;> ring
      rw [setIntegral_congr_fun (D.hbundles_meas q) hy0, integral_zero]
    simp_rw [hx0, integral_zero]

/-- Sparse tensor ODE system for basis expansion coefficients:
$$\sum_i M_{im} \partial_t a_i = -\sum_n \sum_q a_n N_q \omega_q B_{qmn}, \qquad
  \sum_j G_{js} \partial_t N_j = N_s \sum_n \sum_m a_n E_m B_{smn}.$$ -/
def SolvesTensorODESystem (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {nP : ℕ}
    (φBasis : Fin nP → ParticleTestSpace D)
    (a dt_a E_coeff : Fin nP → ℝ) (N_h dt_N_h : PlasmonTestSpace D) : Prop :=
  (∀ m : Fin nP,
    (∑ i : Fin nP, particleMassMatrix D φBasis i m * dt_a i) =
      -∑ n : Fin nP, ∑ q : Fin D.numBundles,
        a n * N_h q * omega_h q * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n) ∧
  (∀ s : Fin D.numBundles,
    (∑ j : Fin D.numBundles, plasmonMassMatrix D j s * dt_N_h j) =
      N_h s * ∑ n : Fin nP, ∑ m : Fin nP,
        a n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n)

private lemma zero_eq_const_zero (D : CutoffDiscretization) :
    (0 : ParticleTestSpace D) = BrokenQSpace.const D.prMesh D.prDeg 0 := by
  refine BrokenQSpace.ext (funext fun idx ↦ Subtype.ext ?_)
  change (0 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 0
  simp

private lemma discreteDirOpL_finset_sum (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D) (c : Fin nP → ℝ)
    (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) :
    discreteDirOpL D u B kPar_h omega_h E_h
        (∑ m : Fin nP, c m • φBasis m) idxP idxR pPar pPerp y =
      ∑ m : Fin nP, c m *
        discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR pPar pPerp y := by
  classical
  have hsum_gen : ∀ s : Finset (Fin nP),
      discreteDirOpL D u B kPar_h omega_h E_h (∑ m ∈ s, c m • φBasis m) idxP idxR pPar pPerp y =
        ∑ m ∈ s, c m *
          discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR pPar pPerp y := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, zero_eq_const_zero, discreteDirOpL_const]
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, discreteDirOpL_add, discreteDirOpL_smul, ih]
  exact hsum_gen Finset.univ

private lemma particleInner_add_left (D : CutoffDiscretization)
    (φ₁ φ₂ ψ : ParticleTestSpace D) :
    particleInner D (φ₁ + φ₂) ψ = particleInner D φ₁ ψ + particleInner D φ₂ ψ := by
  simp only [particleInner_def, BrokenQSpace.evalCell_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpt : (fun x ↦ 2 * Real.pi * x 1 * (φ₁.evalCell idx x + φ₂.evalCell idx x) *
        ψ.evalCell idx x) =
      fun x ↦ 2 * Real.pi * x 1 * φ₁.evalCell idx x * ψ.evalCell idx x +
        2 * Real.pi * x 1 * φ₂.evalCell idx x * ψ.evalCell idx x := funext fun _ ↦ by ring
  rw [hpt]
  exact integral_add
    (integrableOn_cell_of_continuous D.prMesh idx
      (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
        (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)))
    (integrableOn_cell_of_continuous D.prMesh idx
      (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mul
        (continuous_mvPoly_eval_eucl _)).mul (continuous_mvPoly_eval_eucl _)))

private lemma particleInner_smul_left (D : CutoffDiscretization)
    (c : ℝ) (φ ψ : ParticleTestSpace D) :
    particleInner D (c • φ) ψ = c * particleInner D φ ψ := by
  simp only [particleInner_def, BrokenQSpace.evalCell_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hpt : (fun x ↦ 2 * Real.pi * x 1 * (c * φ.evalCell idx x) * ψ.evalCell idx x) =
      fun x ↦ c * (2 * Real.pi * x 1 * φ.evalCell idx x * ψ.evalCell idx x) :=
    funext fun _ ↦ by ring
  rw [hpt, integral_const_mul]

private lemma particleInner_sum_left (D : CutoffDiscretization) {nP : ℕ}
    (c : Fin nP → ℝ) (φ : Fin nP → ParticleTestSpace D) (ψ : ParticleTestSpace D) :
    particleInner D (∑ m : Fin nP, c m • φ m) ψ =
      ∑ m : Fin nP, c m * particleInner D (φ m) ψ := by
  classical
  have hsum_gen : ∀ s : Finset (Fin nP),
      particleInner D (∑ m ∈ s, c m • φ m) ψ =
        ∑ m ∈ s, c m * particleInner D (φ m) ψ := by
    intro s
    induction s using Finset.induction with
    | empty => simp [particleInner_def]
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, particleInner_add_left,
        particleInner_smul_left, ih]
  exact hsum_gen Finset.univ

private lemma particleInner_sum_right (D : CutoffDiscretization) {nP : ℕ}
    (φ : ParticleTestSpace D) (c : Fin nP → ℝ) (ψ : Fin nP → ParticleTestSpace D) :
    particleInner D φ (∑ i : Fin nP, c i • ψ i) =
      ∑ i : Fin nP, particleInner D φ (ψ i) * c i := by
  have hsym : ∀ a b : ParticleTestSpace D, particleInner D a b = particleInner D b a := by
    intro a b
    simp only [particleInner_def]
    refine Finset.sum_congr rfl fun idx _ ↦
      setIntegral_congr_fun (D.prMesh.measurableSet_cell idx) fun x _ ↦ by ring
  rw [hsym, particleInner_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [hsym, mul_comm]

private lemma plasmonInner_basis_left (D : CutoffDiscretization)
    (s : Fin D.numBundles) (dt_N_h : PlasmonTestSpace D) :
    plasmonInner D (PlasmonTestSpace.basis D s) dt_N_h =
      ∑ j : Fin D.numBundles, plasmonMassMatrix D j s * dt_N_h j := by
  rw [plasmonInner_def]
  simp_rw [plasmonMassMatrix_eq_delta]
  simp only [PlasmonTestSpace.basis_apply]
  rw [Finset.sum_eq_single s (fun q _ hne ↦ by simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single s (fun j _ hne ↦ by simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [mul_comm]

private noncomputable def sparseTensorBCell (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D)
    (E_h : ParticleTestSpace D) (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    {nP : ℕ} (φBasis : Fin nP → ParticleTestSpace D)
    (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (q : Fin D.numBundles) (m n : Fin nP) : ℝ := by
  classical
  exact ∫ x in D.pMesh.cell idxP, ∫ y in D.bundles q,
    if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
      2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
        discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
        discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
    else 0

/-- Basis-expansion equivalence between the semi-discrete weak scheme and the sparse tensor
ODE system:
when `φBasis` spans `ParticleTestSpace D` and `f_h = ∑ a_n φ_n`, `dt_f_h = ∑ dt_a_i φ_i`,
`E_h = ∑ E_m φ_m`, `SolvesSemiDiscreteScheme` holds if and only if `(a, dt_a, N_h, dt_N_h)` solves
`SolvesTensorODESystem`. -/
theorem semiDiscrete_iff_tensorODESystem (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ)
    (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {nP : ℕ}
    (φBasis : Fin nP → ParticleTestSpace D)
    (hspan : ∀ φ : ParticleTestSpace D, ∃ c : Fin nP → ℝ, φ = ∑ m : Fin nP, c m • φBasis m)
    (a dt_a E_coeff : Fin nP → ℝ) (f_h dt_f_h : ParticleTestSpace D)
    (N_h dt_N_h : PlasmonTestSpace D)
    (hf : f_h = ∑ n : Fin nP, a n • φBasis n)
    (hdt_f : dt_f_h = ∑ i : Fin nP, dt_a i • φBasis i)
    (hE : E_h = ∑ m : Fin nP, E_coeff m • φBasis m)
    (hint : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP), IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y in D.bundles q,
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.pMesh.cell idxP))
    (hint_y : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP) (x : EuclideanSpace ℝ (Fin 2)),
        IntegrableOn (fun y : PlasmonAxisymmCoord ↦
          if (D.rMesh.grid 0).lower idxR < y.2.2.2 ∧ y.2.2.2 < (D.rMesh.grid 0).upper idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.bundles q)) :
    SolvesSemiDiscreteScheme D u B kPar_h omega_h E_h B_eps f_h dt_f_h N_h dt_N_h ↔
      SolvesTensorODESystem D u B kPar_h omega_h E_h B_eps φBasis a dt_a E_coeff N_h dt_N_h := by
  classical
  have hmem_iff : ∀ (idxR : Fin (D.rMesh.N 0)) (r : ℝ),
      r ∈ (D.rMesh.grid 0).cell idxR ↔
        (D.rMesh.grid 0).lower idxR < r ∧ r < (D.rMesh.grid 0).upper idxR := fun _ _ ↦ Iff.rfl
  have hint_c : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP), IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y in D.bundles q,
          if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.pMesh.cell idxP) := fun idxP idxR q m n ↦ by
    refine (hint idxP idxR q m n).congr_fun
      (fun x _ ↦ setIntegral_congr_fun (D.hbundles_meas q) fun y _ ↦ ?_)
      (D.pMesh.measurableSet_cell idxP)
    dsimp only
    by_cases hr : y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR
    · have hr' := (hmem_iff idxR y.2.2.2).mp hr
      rw [ite_eq_left hr, ite_eq_left hr']
    · have hr' := mt (hmem_iff idxR y.2.2.2).mpr hr
      rw [ite_eq_right hr, ite_eq_right hr']
  have hint_yc : ∀ (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0)) (q : Fin D.numBundles)
      (m n : Fin nP) (x : EuclideanSpace ℝ (Fin 2)),
        IntegrableOn (fun y : PlasmonAxisymmCoord ↦
          if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
              discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
          else 0) (D.bundles q) := fun idxP idxR q m n x ↦ by
    refine (hint_y idxP idxR q m n x).congr_fun (fun y _ ↦ ?_) (D.hbundles_meas q)
    dsimp only
    by_cases hr : y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR
    · have hr' := (hmem_iff idxR y.2.2.2).mp hr
      rw [ite_eq_left hr, ite_eq_left hr']
    · have hr' := mt (hmem_iff idxR y.2.2.2).mpr hr
      rw [ite_eq_right hr, ite_eq_right hr']
  have hcol_exp : ∀ (cφ : Fin nP → ℝ) (η_h : PlasmonTestSpace D),
      semiDiscreteCollisionPairing D u B kPar_h omega_h E_h B_eps f_h
        (∑ m : Fin nP, cφ m • φBasis m) N_h η_h =
      (∑ s : Fin D.numBundles, η_h s * N_h s * ∑ n : Fin nP, ∑ m : Fin nP,
        a n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n) -
      (∑ m : Fin nP, cφ m * ∑ n : Fin nP, ∑ q : Fin D.numBundles,
        a n * N_h q * omega_h q *
          sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n) := by
    intro cφ η_h
    rw [semiDiscreteCollisionPairing_def]
    have hcell_eq : ∀ idxP idxR q,
        (∫ x in D.pMesh.cell idxP, ∫ y in D.bundles q,
          if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
            2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
              (η_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                omega_h.eval D y * discreteDirOpL D u B kPar_h omega_h E_h
                  (∑ m : Fin nP, cφ m • φBasis m) idxP idxR (x 0) (x 1) y) *
              discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
          else 0) =
        (η_h q * N_h q * ∑ n : Fin nP, ∑ m : Fin nP,
          a n * E_coeff m *
            sparseTensorBCell D u B kPar_h omega_h E_h B_eps φBasis idxP idxR q m n) -
        (N_h q * omega_h q * ∑ m : Fin nP, cφ m * ∑ n : Fin nP,
          a n * sparseTensorBCell D u B kPar_h omega_h E_h B_eps φBasis idxP idxR q m n) := by
      intro idxP idxR q
      have hsub_y : ∀ x ∈ D.pMesh.cell idxP,
          (∫ y in D.bundles q,
            if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (η_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                  omega_h.eval D y * discreteDirOpL D u B kPar_h omega_h E_h
                    (∑ m : Fin nP, cφ m • φBasis m) idxP idxR (x 0) (x 1) y) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0) =
          (η_h q * N_h q * ∑ n : Fin nP, ∑ m : Fin nP, a n * E_coeff m *
            ∫ y in D.bundles q,
              if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0) -
          (N_h q * omega_h q * ∑ m : Fin nP, cφ m * ∑ n : Fin nP, a n *
            ∫ y in D.bundles q,
              if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0) := by
        intro x _
        have hcongr : ∀ y ∈ D.bundles q,
            (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
              2 * Real.pi * x 1 * N_h q * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                (η_h q * discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y -
                  omega_h.eval D y * discreteDirOpL D u B kPar_h omega_h E_h
                    (∑ m : Fin nP, cφ m • φBasis m) idxP idxR (x 0) (x 1) y) *
                discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y
            else 0) =
            (∑ n : Fin nP, ∑ m : Fin nP, (η_h q * N_h q * a n * E_coeff m) *
              (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0)) -
            (∑ m : Fin nP, ∑ n : Fin nP, (N_h q * omega_h q * cφ m * a n) *
              (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0)) := by
          intro y hy
          have hev_o : omega_h.eval D y = omega_h q := by
            rw [PlasmonTestSpace.eval_def]
            rw [Finset.sum_eq_single q (fun s _ hne ↦ by
              rw [ite_eq_right (Set.disjoint_left.mp (D.hbundles_disj hne.symm) hy)])
              (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left hy]
          have hE_exp : discreteDirOpL D u B kPar_h omega_h E_h E_h idxP idxR (x 0) (x 1) y =
              ∑ m : Fin nP, E_coeff m *
                discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y := by
            conv_lhs => rw [show discreteDirOpL D u B kPar_h omega_h E_h E_h =
              discreteDirOpL D u B kPar_h omega_h E_h (∑ m : Fin nP, E_coeff m • φBasis m) by
                congr 1]
            exact discreteDirOpL_finset_sum D u B kPar_h omega_h E_h φBasis E_coeff idxP idxR
              (x 0) (x 1) y
          have hf_exp : discreteDirOpL D u B kPar_h omega_h E_h f_h idxP idxR (x 0) (x 1) y =
              ∑ n : Fin nP, a n *
                discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y := by
            rw [hf]
            exact discreteDirOpL_finset_sum D u B kPar_h omega_h E_h φBasis a idxP idxR
              (x 0) (x 1) y
          rw [hE_exp, hf_exp,
            discreteDirOpL_finset_sum D u B kPar_h omega_h E_h φBasis cφ idxP idxR (x 0) (x 1) y,
            hev_o]
          split_ifs
          · simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
          · simp
        rw [setIntegral_congr_fun (D.hbundles_meas q) hcongr]
        have hint_1 : IntegrableOn (fun y ↦ ∑ n : Fin nP, ∑ m : Fin nP,
            (η_h q * N_h q * a n * E_coeff m) *
              (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0)) (D.bundles q) :=
          integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
            (hint_yc idxP idxR q m n x).const_mul _
        have hint_2 : IntegrableOn (fun y ↦ ∑ m : Fin nP, ∑ n : Fin nP,
            (N_h q * omega_h q * cφ m * a n) *
              (if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0)) (D.bundles q) :=
          integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
            (hint_yc idxP idxR q m n x).const_mul _
        rw [integral_sub hint_1 hint_2]
        rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
            (hint_yc idxP idxR q m n x).const_mul _,
          integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
            (hint_yc idxP idxR q m n x).const_mul _]
        have hinner1 : ∀ n : Fin nP,
            (∫ y in D.bundles q, ∑ m : Fin nP, (η_h q * N_h q * a n * E_coeff m) *
              if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0) =
            ∑ m : Fin nP, (η_h q * N_h q * a n * E_coeff m) *
              ∫ y in D.bundles q,
                if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                  2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                    discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                    discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
                else 0 := fun n ↦ by
          rw [integral_finsetSum _ fun m _ ↦ (hint_yc idxP idxR q m n x).const_mul _]
          refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
        have hinner2 : ∀ m : Fin nP,
            (∫ y in D.bundles q, ∑ n : Fin nP, (N_h q * omega_h q * cφ m * a n) *
              if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0) =
            ∑ n : Fin nP, (N_h q * omega_h q * cφ m * a n) *
              ∫ y in D.bundles q,
                if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                  2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                    discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                    discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
                else 0 := fun m ↦ by
          rw [integral_finsetSum _ fun n _ ↦ (hint_yc idxP idxR q m n x).const_mul _]
          refine Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _
        rw [Finset.sum_congr rfl fun n _ ↦ hinner1 n,
          Finset.sum_congr rfl fun m _ ↦ hinner2 m]
        simp only [Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      rw [setIntegral_congr_fun (D.pMesh.measurableSet_cell idxP) hsub_y]
      have hint_x1 : IntegrableOn (fun x ↦ η_h q * N_h q * ∑ n : Fin nP, ∑ m : Fin nP,
          a n * E_coeff m *
            ∫ y in D.bundles q,
              if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0) (D.pMesh.cell idxP) :=
        (integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
          (hint_c idxP idxR q m n).const_mul _).const_mul _
      have hint_x2 : IntegrableOn (fun x ↦ N_h q * omega_h q * ∑ m : Fin nP, cφ m *
          ∑ n : Fin nP, a n *
            ∫ y in D.bundles q,
              if y.2.2.2 ∈ (D.rMesh.grid 0).cell idxR then
                2 * Real.pi * x 1 * B_eps (x 0) (x 1) y.1 y.2.1 y.2.2.1 y.2.2.2 *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis m) idxP idxR (x 0) (x 1) y *
                  discreteDirOpL D u B kPar_h omega_h E_h (φBasis n) idxP idxR (x 0) (x 1) y
              else 0) (D.pMesh.cell idxP) :=
        (integrable_finsetSum _ fun m _ ↦ (integrable_finsetSum _ fun n _ ↦
          (hint_c idxP idxR q m n).const_mul _).const_mul _).const_mul _
      rw [integral_sub hint_x1 hint_x2, integral_const_mul, integral_const_mul]
      rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
          (hint_c idxP idxR q m n).const_mul _,
        integral_finsetSum _ fun m _ ↦ (integrable_finsetSum _ fun n _ ↦
          (hint_c idxP idxR q m n).const_mul _).const_mul _]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_finsetSum _ fun m _ ↦ (hint_c idxP idxR q m n).const_mul _]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_const_mul]; rfl
      · congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        rw [integral_finsetSum _ fun n _ ↦ (hint_c idxP idxR q m n).const_mul _]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul]; rfl
    simp_rw [hcell_eq]
    simp only [Finset.sum_sub_distrib]
    let Bcell := sparseTensorBCell D u B kPar_h omega_h E_h B_eps φBasis
    change (∑ idxP, ∑ idxR, ∑ q, η_h q * N_h q *
          ∑ n, ∑ m, a n * E_coeff m * Bcell idxP idxR q m n) -
        (∑ idxP, ∑ idxR, ∑ q, N_h q * omega_h q *
          ∑ m, cφ m * ∑ n, a n * Bcell idxP idxR q m n) = _
    have hB_sum : ∀ q m n,
        (∑ idxP : CellIdx D.pMesh, ∑ idxR : Fin (D.rMesh.N 0), Bcell idxP idxR q m n) =
          sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n :=
      fun _ _ _ ↦ rfl
    congr 1
    · calc ∑ idxP, ∑ idxR, ∑ q, η_h q * N_h q *
              ∑ n, ∑ m, a n * E_coeff m * Bcell idxP idxR q m n
          = ∑ idxP, ∑ q, ∑ idxR, η_h q * N_h q *
              ∑ n, ∑ m, a n * E_coeff m * Bcell idxP idxR q m n := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ q, ∑ idxP, ∑ idxR, η_h q * N_h q *
              ∑ n, ∑ m, a n * E_coeff m * Bcell idxP idxR q m n := Finset.sum_comm
        _ = ∑ q, η_h q * N_h q * ∑ n, ∑ m, a n * E_coeff m *
              sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            calc ∑ idxR, ∑ idxP, ∑ n, ∑ m,
                    η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n)
                = ∑ idxR, ∑ n, ∑ idxP, ∑ m,
                    η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n) := by
                  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ n, ∑ idxR, ∑ idxP, ∑ m,
                    η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n) := Finset.sum_comm
              _ = ∑ n, ∑ m, ∑ idxP, ∑ idxR,
                    η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n) := by
                  refine Finset.sum_congr rfl fun n _ ↦ ?_
                  calc ∑ idxR, ∑ idxP, ∑ m,
                          η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n)
                      = ∑ idxR, ∑ m, ∑ idxP,
                          η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n) := by
                        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                    _ = ∑ m, ∑ idxR, ∑ idxP,
                          η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n) :=
                        Finset.sum_comm
                    _ = ∑ m, ∑ idxP, ∑ idxR,
                          η_h q * N_h q * (a n * E_coeff m * Bcell idxP idxR q m n) := by
                        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
              _ = ∑ n, ∑ m, η_h q * N_h q * (a n * E_coeff m *
                    sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n) := by
                  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
                  simp only [← hB_sum q m n, Finset.mul_sum]
    · simp only [Finset.mul_sum]
      calc ∑ idxP, ∑ idxR, ∑ q, ∑ m, ∑ n,
              N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n))
          = ∑ idxP, ∑ idxR, ∑ m, ∑ q, ∑ n,
              N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ idxP, ∑ m, ∑ idxR, ∑ q, ∑ n,
              N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m, ∑ idxP, ∑ idxR, ∑ q, ∑ n,
              N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := Finset.sum_comm
        _ = ∑ m, ∑ n, ∑ q, ∑ idxP, ∑ idxR,
              cφ m * (a n * N_h q * omega_h q * Bcell idxP idxR q m n) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            calc ∑ idxP, ∑ idxR, ∑ q, ∑ n,
                    N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n))
                = ∑ idxP, ∑ idxR, ∑ n, ∑ q,
                    N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := by
                  refine Finset.sum_congr rfl fun _ _ ↦
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ idxP, ∑ n, ∑ idxR, ∑ q,
                    N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := by
                  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ n, ∑ idxP, ∑ idxR, ∑ q,
                    N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := Finset.sum_comm
              _ = ∑ n, ∑ idxP, ∑ q, ∑ idxR,
                    N_h q * omega_h q * (cφ m * (a n * Bcell idxP idxR q m n)) := by
                  refine Finset.sum_congr rfl fun n _ ↦
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ n, ∑ q, ∑ idxP, ∑ idxR,
                    cφ m * (a n * N_h q * omega_h q * Bcell idxP idxR q m n) := by
                  refine Finset.sum_congr rfl fun n _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun q _ ↦
                    Finset.sum_congr rfl fun idxP _ ↦
                      Finset.sum_congr rfl fun idxR _ ↦ by ring
        _ = ∑ m, ∑ n, ∑ q, cφ m * (a n * N_h q * omega_h q *
              sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n) := by
            refine Finset.sum_congr rfl fun m _ ↦
              Finset.sum_congr rfl fun n _ ↦
                Finset.sum_congr rfl fun q _ ↦ by
                  simp only [← hB_sum q m n, Finset.mul_sum]
  constructor
  · intro hsol
    refine ⟨fun m ↦ ?_, fun s ↦ ?_⟩
    · have h1 := hsol (φBasis m) 0
      have h0_pls : plasmonInner D 0 dt_N_h = 0 := by simp [plasmonInner_def]
      have hφ_eq : φBasis m = ∑ k : Fin nP, (if k = m then (1 : ℝ) else 0) • φBasis k := by
        rw [Finset.sum_eq_single m (fun k _ hne ↦ by simp [hne])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      rw [hφ_eq, hcol_exp _ 0] at h1
      rw [← hφ_eq, h0_pls, add_zero, hdt_f, particleInner_sum_right] at h1
      have hlhs : (∑ i : Fin nP, particleInner D (φBasis m) (φBasis i) * dt_a i) =
          ∑ i : Fin nP, particleMassMatrix D φBasis i m * dt_a i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : particleInner D (φBasis m) (φBasis i) =
            particleInner D (φBasis i) (φBasis m) := by
          simp only [particleInner_def]
          refine Finset.sum_congr rfl fun idx _ ↦
            setIntegral_congr_fun (D.prMesh.measurableSet_cell idx) fun x _ ↦ by ring
        rw [hsym, particleMassMatrix]
      have hrhs1 : (∑ s : Fin D.numBundles, (0 : PlasmonTestSpace D) s * N_h s *
          ∑ n, ∑ k, a n * E_coeff k * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s k n) =
          0 := by simp
      have hrhs2 : (∑ k : Fin nP, (if k = m then (1 : ℝ) else 0) * ∑ n : Fin nP,
          ∑ q : Fin D.numBundles, a n * N_h q * omega_h q *
            sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q k n) =
          ∑ n : Fin nP, ∑ q : Fin D.numBundles, a n * N_h q * omega_h q *
            sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n := by
        rw [Finset.sum_eq_single m (fun k _ hne ↦ by simp [hne])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      rw [hlhs, hrhs1, hrhs2, zero_sub] at h1
      exact h1
    · have h2 := hsol 0 (PlasmonTestSpace.basis D s)
      have h0_prt : particleInner D 0 dt_f_h = 0 := by simp [particleInner_def]
      have h0_eq : (0 : ParticleTestSpace D) = ∑ m : Fin nP, (0 : ℝ) • φBasis m := by simp
      rw [h0_eq, hcol_exp _ (PlasmonTestSpace.basis D s)] at h2
      rw [← h0_eq, h0_prt, zero_add, plasmonInner_basis_left] at h2
      have hrhs2 : (∑ m : Fin nP, (0 : ℝ) * ∑ n : Fin nP, ∑ q : Fin D.numBundles,
          a n * N_h q * omega_h q *
            sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n) = 0 := by simp
      have hrhs1 : (∑ q : Fin D.numBundles, (PlasmonTestSpace.basis D s) q * N_h q *
          ∑ n, ∑ m, a n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n) =
          N_h s * ∑ n, ∑ m, a n * E_coeff m *
            sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n := by
        rw [Finset.sum_eq_single s (fun q _ hne ↦ by simp [PlasmonTestSpace.basis_apply, hne])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [PlasmonTestSpace.basis_apply]
      rw [hrhs2, hrhs1, sub_zero] at h2
      exact h2
  · rintro ⟨hpart, hplas⟩ φ_h η_h
    rcases hspan φ_h with ⟨cφ, rfl⟩
    rw [hcol_exp, hdt_f, particleInner_sum_left]
    have hlhs_p : (∑ m : Fin nP, cφ m *
        particleInner D (φBasis m) (∑ i : Fin nP, dt_a i • φBasis i)) =
        -∑ m : Fin nP, cφ m * ∑ n : Fin nP, ∑ q : Fin D.numBundles,
          a n * N_h q * omega_h q * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis q m n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [particleInner_sum_right]
      have hsym : (∑ i : Fin nP, particleInner D (φBasis m) (φBasis i) * dt_a i) =
          ∑ i : Fin nP, particleMassMatrix D φBasis i m * dt_a i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs : particleInner D (φBasis m) (φBasis i) =
            particleInner D (φBasis i) (φBasis m) := by
          simp only [particleInner_def]
          refine Finset.sum_congr rfl fun idx _ ↦
            setIntegral_congr_fun (D.prMesh.measurableSet_cell idx) fun x _ ↦ by ring
        rw [hs, particleMassMatrix]
      rw [hsym, hpart m]
      ring
    have hlhs_k : plasmonInner D η_h dt_N_h =
        ∑ s : Fin D.numBundles, η_h s * N_h s * ∑ n : Fin nP, ∑ m : Fin nP,
          a n * E_coeff m * sparseTensorB D u B kPar_h omega_h E_h B_eps φBasis s m n := by
      have hlin : plasmonInner D η_h dt_N_h =
          ∑ s : Fin D.numBundles, η_h s * plasmonInner D (PlasmonTestSpace.basis D s) dt_N_h := by
        rw [plasmonInner_def]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [plasmonInner_def, PlasmonTestSpace.basis_apply]
        rw [Finset.sum_eq_single s (fun q _ hne ↦ by simp [hne])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [mul_assoc]
      rw [hlin]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [plasmonInner_basis_left, hplas s]
      ring
    rw [hlhs_p, hlhs_k]
    ring

/-- Element-wise `Q^0` diffusion vector `β_h^{ij}`. -/
noncomputable def q0BetaVec (D : CutoffDiscretization) (u : EuclideanSpace ℝ (Fin 2))
    (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D) (E_h : ParticleTestSpace D)
    (idxP : CellIdx D.pMesh) (idxR : Fin (D.rMesh.N 0))
    (pPar pPerp : ℝ) (y : PlasmonAxisymmCoord) : Fin 2 → ℝ
  | ⟨0, _⟩ => kPar_h.eval D y * discreteDPerp D u E_h idxP idxR pPar pPerp y.2.2.2 *
      (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp)
  | ⟨1, _⟩ => (omega_h.eval D y -
      kPar_h.eval D y * discreteDPar D u B E_h idxP idxR pPar pPerp y.2.2.2) *
      (Real.sqrt (pPar ^ 2 + pPerp ^ 2) / pPerp)

/-- Element-wise `2 × 2` diffusion matrix `D^{ij}[η_q, λ_ξ]` evaluated at momentum cell
midpoint `(p_∥^i, p_⊥^j)`. -/
noncomputable def q0CellDiffusionMatrix (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D)
    (E_h : ParticleTestSpace D) (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (q : Fin D.numBundles) (lambda_xi : ℝ → ℝ)
    (i : Fin (D.pMesh.N 0)) (j : Fin (D.pMesh.N 1)) (idxR : Fin (D.rMesh.N 0)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let pPar := (D.pMesh.grid 0).midpoint i
  let pPerp := (D.pMesh.grid 1).midpoint j
  let idxP : CellIdx D.pMesh := cellIdx2D D.pMesh i j
  fun α γ ↦ ∫ y in D.bundles q,
    lambda_xi y.2.2.2 *
      q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y α *
      q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y γ *
      B_eps pPar pPerp y.1 y.2.1 y.2.2.1 y.2.2.2

/-- Symmetry of the `2 × 2` diffusion matrix `D^{ij}[η_q, λ_ξ]` and positive semidefiniteness for
`λ_ξ ≥ 0`, `B_ε ≥ 0`. -/
theorem q0CellDiffusionMatrix_symm_posSemidef (D : CutoffDiscretization)
    (u : EuclideanSpace ℝ (Fin 2)) (B : ℝ → ℝ) (kPar_h omega_h : PlasmonTestSpace D)
    (E_h : ParticleTestSpace D) (B_eps : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (q : Fin D.numBundles) (lambda_xi : ℝ → ℝ)
    (i : Fin (D.pMesh.N 0)) (j : Fin (D.pMesh.N 1)) (idxR : Fin (D.rMesh.N 0))
    (hlam : ∀ r, 0 ≤ lambda_xi r) (hB : ∀ a b c d e f, 0 ≤ B_eps a b c d e f)
    (hint : ∀ α γ : Fin 2, IntegrableOn (fun y : PlasmonAxisymmCoord ↦
      lambda_xi y.2.2.2 *
        q0BetaVec D u B kPar_h omega_h E_h (cellIdx2D D.pMesh i j) idxR
          ((D.pMesh.grid 0).midpoint i) ((D.pMesh.grid 1).midpoint j) y α *
        q0BetaVec D u B kPar_h omega_h E_h (cellIdx2D D.pMesh i j) idxR
          ((D.pMesh.grid 0).midpoint i) ((D.pMesh.grid 1).midpoint j) y γ *
        B_eps ((D.pMesh.grid 0).midpoint i) ((D.pMesh.grid 1).midpoint j)
          y.1 y.2.1 y.2.2.1 y.2.2.2) (D.bundles q)) :
    (q0CellDiffusionMatrix D u B kPar_h omega_h E_h B_eps q lambda_xi i j idxR).IsSymm ∧
    ∀ v : Fin 2 → ℝ,
      0 ≤ ∑ α : Fin 2, ∑ γ : Fin 2,
        v α * q0CellDiffusionMatrix D u B kPar_h omega_h E_h B_eps q lambda_xi i j idxR α γ *
          v γ := by
  refine ⟨?_, ?_⟩
  · ext α γ
    simp only [q0CellDiffusionMatrix]
    refine setIntegral_congr_fun (D.hbundles_meas q) fun y _ ↦ ?_
    ring
  · intro v
    let pPar := (D.pMesh.grid 0).midpoint i
    let pPerp := (D.pMesh.grid 1).midpoint j
    let idxP := cellIdx2D D.pMesh i j
    have hsum_int :
        (∑ α : Fin 2, ∑ γ : Fin 2,
          v α * q0CellDiffusionMatrix D u B kPar_h omega_h E_h B_eps q lambda_xi i j idxR α γ *
            v γ) =
          ∫ y in D.bundles q,
            lambda_xi y.2.2.2 * B_eps pPar pPerp y.1 y.2.1 y.2.2.1 y.2.2.2 *
              (∑ α : Fin 2, v α * q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y α) ^
                2 := by
      have h1 : ∀ α : Fin 2,
          (∑ γ : Fin 2,
            v α * q0CellDiffusionMatrix D u B kPar_h omega_h E_h B_eps q lambda_xi i j idxR α γ *
              v γ) =
            ∫ y in D.bundles q,
              ∑ γ : Fin 2,
                v α * (lambda_xi y.2.2.2 *
                  q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y α *
                  q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y γ *
                  B_eps pPar pPerp y.1 y.2.1 y.2.2.1 y.2.2.2) * v γ := by
        intro α
        have hmul : ∀ γ : Fin 2,
            v α * q0CellDiffusionMatrix D u B kPar_h omega_h E_h B_eps q lambda_xi i j idxR α γ *
              v γ =
            ∫ y in D.bundles q,
              v α * (lambda_xi y.2.2.2 *
                q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y α *
                q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y γ *
                B_eps pPar pPerp y.1 y.2.1 y.2.2.1 y.2.2.2) * v γ := by
          intro γ
          simp only [q0CellDiffusionMatrix]
          have hpull : (fun y ↦ v α * (lambda_xi y.2.2.2 *
                q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y α *
                q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y γ *
                B_eps pPar pPerp y.1 y.2.1 y.2.2.1 y.2.2.2) * v γ) =
              fun y ↦ (v α * v γ) * (lambda_xi y.2.2.2 *
                q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y α *
                q0BetaVec D u B kPar_h omega_h E_h idxP idxR pPar pPerp y γ *
                B_eps pPar pPerp y.1 y.2.1 y.2.2.1 y.2.2.2) := funext fun _ ↦ by ring
          rw [hpull, integral_const_mul]
          ring
        rw [Finset.sum_congr rfl fun γ _ ↦ hmul γ]
        symm
        exact integral_finsetSum Finset.univ fun γ _ ↦
          ((hint α γ).const_mul (v α)).mul_const (v γ)
      rw [Finset.sum_congr rfl fun α _ ↦ h1 α]
      rw [← integral_finsetSum]
      · refine setIntegral_congr_fun (D.hbundles_meas q) fun y _ ↦ ?_
        simp only [Fin.sum_univ_two]
        ring
      · intro α _
        exact integrable_finsetSum Finset.univ fun γ _ ↦
          ((hint α γ).const_mul (v α)).mul_const (v γ)
    rw [hsum_int]
    refine setIntegral_nonneg (D.hbundles_meas q) fun y _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hlam _) (hB _ _ _ _ _ _)) (sq_nonneg _)

end Papers.arxiv_2505_20210
