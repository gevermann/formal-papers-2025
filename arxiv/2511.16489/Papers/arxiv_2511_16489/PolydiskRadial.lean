module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_16489.PolydiskDefs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Polydisk Poisson Kernel Density and Radial-Dilation Formula on $\mathbb{D}^n$

First half of the polydisk boundary theory (Remark, lines 285--287 of `arXiv:2511.16489v1`):

* `topologicalClosure_span_polydiskPoissonKernelL1_eq_top` and
  `eq_of_integral_polydiskPoissonKernelCircle_mul_eq`: density of
  $\mathrm{span}\{P_z\}_{z \in \mathbb{D}^n}$ in $L^1(\mathbb{T}^n)$ via Hahn--Banach duality
  $(L^1(\mathbb{T}^n))^* \cong L^\infty(\mathbb{T}^n)$ and the $L^1(\mathbb{T}^n)$ approximate
  identity, yielding uniqueness of $L^\infty(\mathbb{T}^n)$ representatives with given polydisk
  Poisson integrals.
* `polydisk_harmonic_radial_dilation_integral`, `polydiskRadialSliceContinuousMap`,
  `polydiskRadialSliceLinfty`, `norm_polydiskRadialSliceLinfty_le`, and
  `coeFn_polydiskRadialSliceLinfty`: radial-dilation Poisson integral formula for
  $u \in h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ proved by coordinate-by-coordinate induction,
  together with radial slices $u_r \in L^\infty(\mathbb{T}^n)$ satisfying
  $\|u_r\|_{L^\infty(\mathbb{T}^n)} \le \|u\|$.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTopPolydiskRadial : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

local instance instFactOneNeTopPolydiskRadial : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

/-! ### 1. Density of $\mathrm{span}\{P_z\}_{z \in \mathbb{D}^n}$ in $L^1(\mathbb{T}^n)$ -/

private lemma mem_polydisk_iff_radial {n : ℕ} {z : Fin n → ℂ} :
    z ∈ ball (0 : Fin n → ℂ) 1 ↔ ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]

/-- Scaling an $n$-torus point $\zeta \in \mathbb{T}^n$ by a real scalar $r$ with $|r| < 1$
lands in the unit polydisk $\mathbb{D}^n$. -/
theorem real_smul_circle_mem_polydisk {n : ℕ} {r : ℝ} (hr : |r| < 1)
    (ζ : Fin n → Circle) :
    (r : ℂ) • (fun i : Fin n ↦ (ζ i : ℂ)) ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_polydisk_iff_radial]
  intro i
  rw [Pi.smul_apply, smul_eq_mul, mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Circle.norm_coe, mul_one]
  exact hr

private lemma polydiskPoissonKernelCircle_eq_prod_disk {n : ℕ} (z : Fin n → ℂ)
    (ζ : Fin n → Circle) :
    polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) =
      ∏ i : Fin n, diskPoissonKernelCircle (z i) (ζ i) := by
  have hdef := polydiskPoissonKernelCircle_def n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
  rw [hdef]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (diskPoissonKernelCircle_eq_poissonKernel (z i) (ζ i)).symm

private lemma eq_top_of_isClosed_of_forall_dual_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (K : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (hdual : ∀ φ : StrongDual ℂ E, (∀ x ∈ K, φ x = 0) → φ = 0) :
    K = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ K := by
    by_contra hall
    push Not at hall
    exact hne (Submodule.eq_top_iff'.mpr hall)
  have hq_ne : ‖(Submodule.Quotient.mk x : E ⧸ K)‖ ≠ 0 := by
    have hcl : closure (K.toAddSubgroup : Set E) = (K : Set E) := hK.closure_eq
    change ‖(QuotientAddGroup.mk x : E ⧸ K.toAddSubgroup)‖ ≠ 0
    rwa [ne_eq, QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure, hcl, SetLike.mem_coe]
  obtain ⟨g, -, hgx⟩ := exists_dual_vector (𝕜 := ℂ) (Submodule.Quotient.mk x : E ⧸ K) hq_ne
  let φ : StrongDual ℂ E := g.comp K.mkQL
  have hφ0 : ∀ y ∈ K, φ y = 0 := fun y hy ↦ by
    simp [φ, Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero K).mpr hy]
  have hφ_eq : φ = 0 := hdual φ hφ0
  have hφx : φ x = 0 := by rw [hφ_eq]; rfl
  have hgx_ne : g (Submodule.Quotient.mk x : E ⧸ K) ≠ 0 := by
    rw [hgx]
    exact Complex.ofReal_ne_zero.mpr hq_ne
  exact hgx_ne hφx

private def linftyToL1Torus (n : ℕ) (f : Lp ℂ ∞ (torusCircleMeasure n)) :
    Lp ℂ 1 (torusCircleMeasure n) :=
  ((Lp.memLp f).mono_exponent le_top).toLp f

private lemma coeFn_linftyToL1Torus (n : ℕ) (f : Lp ℂ ∞ (torusCircleMeasure n)) :
    ⇑(linftyToL1Torus n f) =ᵐ[torusCircleMeasure n] ⇑f :=
  MemLp.coeFn_toLp _

private lemma linftyToL1Torus_eq_zero_iff {n : ℕ} {f : Lp ℂ ∞ (torusCircleMeasure n)} :
    linftyToL1Torus n f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [coeFn_linftyToL1Torus n f,
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n),
      Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := torusCircleMeasure n)] with ζ h1 h2 h3
    have hval : linftyToL1Torus n f ζ = (0 : Lp ℂ 1 (torusCircleMeasure n)) ζ := by rw [h]
    rw [h1, h2] at hval
    exact hval.trans h3.symm
  · rintro rfl
    apply Lp.ext
    filter_upwards [coeFn_linftyToL1Torus n 0,
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n),
      Lp.coeFn_zero (E := ℂ) (p := ∞) (μ := torusCircleMeasure n)] with ζ h1 h2 h3
    rw [h1, h3, h2]

/-- **Density of polydisk Poisson kernels in $L^1(\mathbb{T}^n)$**: the closed linear span of
$\{P_z\}_{z \in \mathbb{D}^n}$ is all of $L^1(\mathbb{T}^n)$. -/
theorem topologicalClosure_span_polydiskPoissonKernelL1_eq_top (n : ℕ) :
    (Submodule.span ℂ (Set.range (polydiskPoissonKernelL1 n))).topologicalClosure = ⊤ := by
  set S : Submodule ℂ (Lp ℂ 1 (torusCircleMeasure n)) :=
    Submodule.span ℂ (Set.range (polydiskPoissonKernelL1 n))
  refine eq_top_of_isClosed_of_forall_dual_eq_zero S.topologicalClosure
    S.isClosed_topologicalClosure fun φ hφ ↦ ?_
  let Φ := Lp.dualEquivOfHolderConjugate ℂ (torusCircleMeasure n) ∞ 1 ENNReal.one_ne_top
  set f : Lp ℂ ∞ (torusCircleMeasure n) := Φ.symm φ
  have hf_ker : ∀ z : ball (0 : Fin n → ℂ) 1,
      ∫ ζ : Fin n → Circle,
        f ζ * (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)
        ∂(torusCircleMeasure n) = 0 := by
    intro z
    have hzS : polydiskPoissonKernelL1 n z ∈ S.topologicalClosure :=
      Submodule.le_topologicalClosure S (Submodule.subset_span ⟨z, rfl⟩)
    have hφz : φ (polydiskPoissonKernelL1 n z) = 0 := hφ _ hzS
    have hdual_z :
        ∫ ζ : Fin n → Circle, f ζ * polydiskPoissonKernelL1 n z ζ
          ∂(torusCircleMeasure n) = 0 := by
      change ∫ ζ, Φ.symm φ ζ * polydiskPoissonKernelL1 n z ζ ∂(torusCircleMeasure n) = 0
      rw [Lp.integral_dualEquivOfHolderConjugate_symm_mul]
      exact hφz
    refine Eq.trans ?_ hdual_z
    refine integral_congr_ae ?_
    filter_upwards [coeFn_polydiskPoissonKernelL1 n z] with ζ hζ
    have hζ' : polydiskPoissonKernelL1 n z ζ =
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := hζ
    rw [hζ']
  have hconv_zero : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      polydiskPoissonConvL1 n r (linftyToL1Torus n f) = 0 := by
    intro r hr0 hr1
    apply Lp.ext
    filter_upwards [coeFn_polydiskPoissonConvL1 n r (linftyToL1Torus n f),
      Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n)] with ζ h1 h2
    have h1' : polydiskPoissonConvL1 n r (linftyToL1Torus n f) ζ =
        polydiskPoissonConv n r (fun ξ : Fin n → Circle ↦ linftyToL1Torus n f ξ) ζ := h1
    have h2' : (0 : Lp ℂ 1 (torusCircleMeasure n)) ζ = 0 := h2
    rw [h1', h2', polydiskPoissonConv_def]
    have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
    simp only [habs, ↓reduceIte]
    have hz : (fun i : Fin n ↦ (r : ℂ) * (ζ i : ℂ)) ∈ ball (0 : Fin n → ℂ) 1 :=
      real_smul_circle_mem_polydisk habs ζ
    have hint_eq :
        (∫ ξ : Fin n → Circle, linftyToL1Torus n f ξ *
            (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) ∂(torusCircleMeasure n)) =
          ∫ ξ : Fin n → Circle, f ξ *
            (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) ∂(torusCircleMeasure n) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_linftyToL1Torus n f] with ξ hξ
      have hξ' : linftyToL1Torus n f ξ = f ξ := hξ
      rw [hξ']
    rw [hint_eq]
    exact hf_ker ⟨fun i ↦ (r : ℂ) * (ζ i : ℂ), hz⟩
  have hnorm_lim0 :
      Tendsto (fun r : ℝ ↦ ‖polydiskPoissonConvL1 n r (linftyToL1Torus n f) -
        linftyToL1Torus n f‖) (𝓝[<] 1) (𝓝 ‖linftyToL1Torus n f‖) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [hconv_zero hr.1.le hr.2, zero_sub, norm_neg]
  have hnorm_eq : ‖linftyToL1Torus n f‖ = 0 :=
    tendsto_nhds_unique hnorm_lim0 (tendsto_norm_polydiskPoissonConvL1_sub n (linftyToL1Torus n f))
  have hf1_zero : linftyToL1Torus n f = 0 := norm_eq_zero.mp hnorm_eq
  have hf_zero : f = 0 := linftyToL1Torus_eq_zero_iff.mp hf1_zero
  exact Φ.symm.injective (hf_zero.trans (map_zero Φ.symm).symm)

private lemma integrable_polydiskPoissonKernelCircle_mul_radial {n : ℕ}
    (z : ball (0 : Fin n → ℂ) 1) (g : Lp ℂ ∞ (torusCircleMeasure n)) :
    Integrable (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ)
      (torusCircleMeasure n) := by
  have hmem : MemLp (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)) 1
      (torusCircleMeasure n) :=
    (Lp.memLp (polydiskPoissonKernelL1 n z)).ae_eq (coeFn_polydiskPoissonKernelL1 n z)
  exact ((Lp.memLp g).integrable_mul hmem).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Uniqueness of $L^\infty(\mathbb{T}^n)$ boundary functions from polydisk Poisson integrals on
$\mathbb{D}^n$: if two $L^\infty(\mathbb{T}^n)$ classes have identical Poisson integrals on
$\mathbb{D}^n$, they are equal. -/
theorem eq_of_integral_polydiskPoissonKernelCircle_mul_eq {n : ℕ}
    {g₁ g₂ : Lp ℂ ∞ (torusCircleMeasure n)}
    (h : ∀ z : ball (0 : Fin n → ℂ) 1,
      (∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g₁ ζ
          ∂(torusCircleMeasure n)) =
        ∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g₂ ζ
          ∂(torusCircleMeasure n)) :
    g₁ = g₂ := by
  let Φ := Lp.dualEquivOfHolderConjugate ℂ (torusCircleMeasure n) ∞ 1 ENNReal.one_ne_top
  apply sub_eq_zero.mp
  apply Φ.injective
  rw [map_zero]
  ext f
  rw [zero_apply]
  have hf_mem :
      f ∈ (Submodule.span ℂ (Set.range (polydiskPoissonKernelL1 n))).topologicalClosure := by
    rw [topologicalClosure_span_polydiskPoissonKernelL1_eq_top]
    trivial
  have hker_vanish : ∀ x ∈ Submodule.span ℂ (Set.range (polydiskPoissonKernelL1 n)),
      Φ (g₁ - g₂) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [Lp.dualEquivOfHolderConjugate_apply]
      have hae : (fun ζ : Fin n → Circle ↦ (g₁ - g₂) ζ * polydiskPoissonKernelL1 n z ζ)
          =ᵐ[torusCircleMeasure n]
          fun ζ : Fin n → Circle ↦
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g₁ ζ -
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                g₂ ζ := by
        filter_upwards [Lp.coeFn_sub g₁ g₂, coeFn_polydiskPoissonKernelL1 n z] with ζ hsub hζ
        have hsub' : (g₁ - g₂) ζ = g₁ ζ - g₂ ζ := hsub
        have hζ' : polydiskPoissonKernelL1 n z ζ =
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := hζ
        rw [hsub', hζ']
        ring
      have hint1 := integrable_polydiskPoissonKernelCircle_mul_radial z g₁
      have hint2 := integrable_polydiskPoissonKernelCircle_mul_radial z g₂
      refine Eq.trans (integral_congr_ae hae) ?_
      have hsub : (∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g₁ ζ -
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
                g₂ ζ
            ∂(torusCircleMeasure n)) =
          (∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g₁ ζ
              ∂(torusCircleMeasure n)) -
            ∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g₂ ζ
              ∂(torusCircleMeasure n) :=
        integral_sub hint1 hint2
      exact Eq.trans hsub (sub_eq_zero.mpr (h z))
    | zero => simp
    | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
  have hclosed_ker : IsClosed ((LinearMap.ker (Φ (g₁ - g₂)).toLinearMap :
      Submodule ℂ (Lp ℂ 1 (torusCircleMeasure n))) : Set (Lp ℂ 1 (torusCircleMeasure n))) :=
    (Φ (g₁ - g₂)).isClosed_ker
  have hsub_ker :
      (Submodule.span ℂ (Set.range (polydiskPoissonKernelL1 n))).topologicalClosure ≤
        LinearMap.ker (Φ (g₁ - g₂)).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (fun x hx ↦ hker_vanish x hx) hclosed_ker
  exact hsub_ker hf_mem

/-! ### 2. Radial-Dilation Poisson Formula and Radial Slices $u_r \in L^\infty(\mathbb{T}^n)$ -/

private def polydiskHybrid {n : ℕ} (z : Fin n → ℂ) (ρ : ℝ) (k : ℕ)
    (ζ : Fin n → Circle) : Fin n → ℂ :=
  fun i ↦ if (i : ℕ) < k then (ρ : ℂ) * (ζ i : ℂ) else z i

private lemma polydiskHybrid_mem {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) {ρ : ℝ}
    (hρ_lo : ‖z.1‖ < ρ) (hρ_hi : ρ < 1) (k : ℕ) (ζ : Fin n → Circle) :
    polydiskHybrid z.1 ρ k ζ ∈ ball (0 : Fin n → ℂ) 1 := by
  have hρ_pos : 0 < ρ := (norm_nonneg z.1).trans_lt hρ_lo
  rw [mem_polydisk_iff_radial]
  intro i
  dsimp only [polydiskHybrid]
  split_ifs
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      Circle.norm_coe, mul_one]
    exact hρ_hi
  · exact mem_polydisk_iff_radial.mp z.2 i

private lemma continuous_polydiskHybrid {n : ℕ} (z : Fin n → ℂ) (ρ : ℝ) (k : ℕ) :
    Continuous (polydiskHybrid z ρ k) := by
  rw [continuous_pi_iff]
  intro i
  dsimp only [polydiskHybrid]
  split_ifs
  · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  · exact continuous_const

private def polydiskPartialKernel {n : ℕ} (z : Fin n → ℂ) (ρ : ℝ) (k : ℕ)
    (ζ : Fin n → Circle) : ℂ :=
  ∏ i : Fin n,
    if (i : ℕ) < k then (diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z i) (ζ i) : ℂ) else 1

private lemma continuous_polydiskPartialKernel {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) {ρ : ℝ}
    (hρ_lo : ‖z.1‖ < ρ) (k : ℕ) :
    Continuous (polydiskPartialKernel z.1 ρ k) := by
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  split_ifs
  · have hzi : ‖((ρ⁻¹ : ℝ) : ℂ) * z.1 i‖ < 1 := by
      have hρ_pos : 0 < ρ := (norm_nonneg z.1).trans_lt hρ_lo
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm z.1 i)
        (inv_nonneg.mpr hρ_pos.le)).trans_lt ((inv_mul_lt_one₀ hρ_pos).mpr hρ_lo)
    exact continuous_ofReal.comp
      ((continuous_diskPoissonKernelCircle hzi).comp (continuous_apply i))
  · exact continuous_const

private lemma integral_polydiskPartialKernel_piFinSuccAbove {m : ℕ}
    (u : BoundedNHarmonicPolydisk (m + 1)) (z : ball (0 : Fin (m + 1) → ℂ) 1) {ρ : ℝ}
    (hρ_lo : ‖z.1‖ < ρ) (hρ_hi : ρ < 1) (i₀ : Fin (m + 1)) (j : ℕ) :
    (∫ ζ : Fin (m + 1) → Circle,
        polydiskPartialKernel z.1 ρ j ζ *
          u.1 ⟨polydiskHybrid z.1 ρ j ζ, polydiskHybrid_mem z hρ_lo hρ_hi j ζ⟩
        ∂(torusCircleMeasure (m + 1))) =
      ∫ ζ' : Fin m → Circle, ∫ η : Circle,
        polydiskPartialKernel z.1 ρ j (i₀.insertNth η ζ') *
          u.1 ⟨polydiskHybrid z.1 ρ j (i₀.insertNth η ζ'),
            polydiskHybrid_mem z hρ_lo hρ_hi j (i₀.insertNth η ζ')⟩
        ∂(uniformSphereMeasure ℂ) ∂(torusCircleMeasure m) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Circle) i₀
  have hmp : MeasurePreserving e (torusCircleMeasure (m + 1))
      ((uniformSphereMeasure ℂ : Measure Circle).prod (torusCircleMeasure m)) := by
    rw [torusCircleMeasure_def (m + 1), torusCircleMeasure_def m]
    exact measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ (uniformSphereMeasure ℂ : Measure Circle)) i₀
  let F : (Fin (m + 1) → Circle) → ℂ := fun ζ ↦
    polydiskPartialKernel z.1 ρ j ζ *
      u.1 ⟨polydiskHybrid z.1 ρ j ζ, polydiskHybrid_mem z hρ_lo hρ_hi j ζ⟩
  have hF_cont : Continuous F :=
    (continuous_polydiskPartialKernel z hρ_lo j).mul
      (u.1.continuous.comp ((continuous_polydiskHybrid z.1 ρ j).subtype_mk _))
  have hF_int : Integrable F (torusCircleMeasure (m + 1)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp_int : Integrable (F ∘ e.symm)
      ((uniformSphereMeasure ℂ : Measure Circle).prod (torusCircleMeasure m)) :=
    hmp.symm.integrable_comp_of_integrable hF_int
  have hsfin : SFinite (uniformSphereMeasure ℂ : Measure Circle) :=
    (inferInstance : SFinite (uniformSphereMeasure ℂ))
  have hswap := @MeasureTheory.integral_prod_symm Circle (Fin m → Circle) ℂ _ _
    (uniformSphereMeasure ℂ : Measure Circle) (torusCircleMeasure m) _ _ _ hsfin
    (F ∘ e.symm) hcomp_int
  exact (hmp.symm.integral_comp' F).symm.trans hswap

private lemma polydiskHybrid_insertNth_eq {m : ℕ} (z : Fin (m + 1) → ℂ) (ρ : ℝ)
    (k : ℕ) {i₀ : Fin (m + 1)} {hk_lt : k < m + 1} (hk : i₀ = ⟨k, hk_lt⟩)
    (η : Circle) (ζ' : Fin m → Circle) :
    polydiskHybrid z ρ k (i₀.insertNth η ζ') =
      polydiskHybrid z ρ k (i₀.insertNth 1 ζ') := by
  refine funext ((i₀.forall_iff_succAbove).mpr ⟨?_, fun j ↦ ?_⟩)
  · dsimp only [polydiskHybrid]
    have hi₀ : ¬ ((i₀ : ℕ) < k) := by rw [hk]; exact lt_irrefl k
    simp only [hi₀, ↓reduceIte]
  · dsimp only [polydiskHybrid]
    simp only [Fin.insertNth_apply_succAbove]

private lemma polydiskHybrid_succ_insertNth_eq {m : ℕ} (z : Fin (m + 1) → ℂ) (ρ : ℝ)
    (k : ℕ) {i₀ : Fin (m + 1)} {hk_lt : k < m + 1} (hk : i₀ = ⟨k, hk_lt⟩)
    (η : Circle) (ζ' : Fin m → Circle) :
    polydiskHybrid z ρ (k + 1) (i₀.insertNth η ζ') =
      Function.update (polydiskHybrid z ρ k (i₀.insertNth 1 ζ')) i₀ ((ρ : ℂ) * (η : ℂ)) := by
  refine funext ((i₀.forall_iff_succAbove).mpr ⟨?_, fun j ↦ ?_⟩)
  · dsimp only [polydiskHybrid]
    have hi₀ : (i₀ : ℕ) < k + 1 := by rw [hk]; exact Nat.lt_succ_self k
    simp only [hi₀, ↓reduceIte, Fin.insertNth_apply_same, Function.update_self]
  · refine Eq.trans ?_ (Function.update_of_ne (i₀.succAbove_ne j)
      ((ρ : ℂ) * (η : ℂ)) (polydiskHybrid z ρ k (i₀.insertNth 1 ζ'))).symm
    dsimp only [polydiskHybrid]
    have hne : (i₀.succAbove j : ℕ) ≠ k := by
      intro heq
      apply i₀.succAbove_ne j
      exact Fin.ext (heq.trans (congrArg Fin.val hk.symm))
    have hlt_iff : (i₀.succAbove j : ℕ) < k + 1 ↔ (i₀.succAbove j : ℕ) < k := by omega
    simp only [hlt_iff, Fin.insertNth_apply_succAbove]

private lemma polydisk_harmonic_radial_dilation_induction {n : ℕ}
    (u : BoundedNHarmonicPolydisk n) (z : ball (0 : Fin n → ℂ) 1) {ρ : ℝ}
    (hρ_lo : ‖z.1‖ < ρ) (hρ_hi : ρ < 1) (k : ℕ) (hk : k ≤ n) :
    u.1 z =
      ∫ ζ : Fin n → Circle,
        polydiskPartialKernel z.1 ρ k ζ *
          u.1 ⟨polydiskHybrid z.1 ρ k ζ, polydiskHybrid_mem z hρ_lo hρ_hi k ζ⟩
        ∂(torusCircleMeasure n) := by
  induction k with
  | zero =>
    have hker : ∀ ζ : Fin n → Circle, polydiskPartialKernel z.1 ρ 0 ζ = 1 := fun ζ ↦ by
      simp [polydiskPartialKernel]
    have hhyb : ∀ ζ : Fin n → Circle,
        (⟨polydiskHybrid z.1 ρ 0 ζ, polydiskHybrid_mem z hρ_lo hρ_hi 0 ζ⟩ :
          ball (0 : Fin n → ℂ) 1) = z := fun ζ ↦ by
      ext i
      simp [polydiskHybrid]
    simp_rw [hker, one_mul, hhyb]
    rw [integral_const, probReal_univ, one_smul]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    rw [ih hk_le]
    have hk_lt : k < n := hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let i₀ : Fin (m + 1) := ⟨k, hk_lt⟩
    rw [integral_polydiskPartialKernel_piFinSuccAbove u z hρ_lo hρ_hi i₀ k,
      integral_polydiskPartialKernel_piFinSuccAbove u z hρ_lo hρ_hi i₀ (k + 1)]
    refine integral_congr_ae (Eventually.of_forall fun ζ' ↦ ?_)
    let restKer : ℂ := ∏ j : Fin m,
      if (i₀.succAbove j : ℕ) < k then
        (diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 (i₀.succAbove j)) (ζ' j) : ℂ)
      else 1
    have hker_k : ∀ η : Circle, polydiskPartialKernel z.1 ρ k (i₀.insertNth η ζ') = restKer :=
      fun η ↦ by
        dsimp only [polydiskPartialKernel]
        rw [Fin.prod_univ_succAbove _ i₀]
        have hi₀ : ¬ ((i₀ : ℕ) < k) := by dsimp [i₀]; exact lt_irrefl k
        simp only [hi₀, ↓reduceIte, one_mul, Fin.insertNth_apply_succAbove, restKer]
    have hker_succ : ∀ η : Circle,
        polydiskPartialKernel z.1 ρ (k + 1) (i₀.insertNth η ζ') =
          (diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀) η : ℂ) * restKer :=
      fun η ↦ by
        dsimp only [polydiskPartialKernel]
        rw [Fin.prod_univ_succAbove _ i₀]
        have hi₀ : (i₀ : ℕ) < k + 1 := by dsimp [i₀]; exact Nat.lt_succ_self k
        simp only [hi₀, ↓reduceIte, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne : (i₀.succAbove j : ℕ) ≠ k := by
          intro heq
          apply i₀.succAbove_ne j
          exact Fin.ext heq
        have hlt_iff : (i₀.succAbove j : ℕ) < k + 1 ↔ (i₀.succAbove j : ℕ) < k := by omega
        simp only [hlt_iff]
    let w₀B : ball (0 : Fin (m + 1) → ℂ) 1 :=
      ⟨polydiskHybrid z.1 ρ k (i₀.insertNth 1 ζ'),
        polydiskHybrid_mem z hρ_lo hρ_hi k (i₀.insertNth 1 ζ')⟩
    have hhyb_k : ∀ η : Circle,
        (⟨polydiskHybrid z.1 ρ k (i₀.insertNth η ζ'),
          polydiskHybrid_mem z hρ_lo hρ_hi k (i₀.insertNth η ζ')⟩ :
          ball (0 : Fin (m + 1) → ℂ) 1) = w₀B :=
      fun η ↦ Subtype.ext (polydiskHybrid_insertNth_eq z.1 ρ k rfl η ζ')
    simp_rw [hker_k, hhyb_k]
    have hconst :
        (∫ _ : Circle, restKer * u.1 w₀B ∂(uniformSphereMeasure ℂ)) = restKer * u.1 w₀B := by
      have : IsProbabilityMeasure (uniformSphereMeasure ℂ : Measure Circle) :=
        (inferInstance : IsProbabilityMeasure (uniformSphereMeasure ℂ))
      exact (integral_const (μ := (uniformSphereMeasure ℂ : Measure Circle))
        (restKer * u.1 w₀B)).trans (by rw [probReal_univ, one_smul])
    refine hconst.trans ?_
    let r₀ : ℝ := ‖z.1 i₀‖
    let σ₀ : ℝ := Complex.arg (z.1 i₀)
    have hr₀_nn : 0 ≤ r₀ := norm_nonneg (z.1 i₀)
    have hr₀_lt : r₀ < ρ := (norm_le_pi_norm z.1 i₀).trans_lt hρ_lo
    have hz_polar : (r₀ : ℂ) * exp ((σ₀ : ℂ) * I) = z.1 i₀ := norm_mul_exp_arg_mul_I (z.1 i₀)
    have hu_slice : HarmonicOnNhd
        (fun t : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin (m + 1) → ℂ) 1) u.1 (Function.update w₀B.1 i₀ t))
        (ball 0 1) :=
      mem_BoundedNHarmonicPolydisk_iff.mp u.2 i₀ w₀B
    have hform := harmonicOnNhd_unitDisk_poissonIntegral_radial_dilation
      hu_slice hr₀_nn hr₀_lt hρ_hi σ₀
    have hw₀B_i₀ : w₀B.1 i₀ = z.1 i₀ := by
      dsimp only [w₀B, polydiskHybrid]
      have hi₀ : ¬ ((i₀ : ℕ) < k) := by dsimp [i₀]; exact lt_irrefl k
      simp only [hi₀, ↓reduceIte]
    have hlhs_eq :
        bcfZeroExtendOn (ball (0 : Fin (m + 1) → ℂ) 1) u.1
            (Function.update w₀B.1 i₀ ((r₀ : ℂ) * exp ((σ₀ : ℂ) * I))) =
          u.1 w₀B := by
      rw [hz_polar, ← hw₀B_i₀, Function.update_eq_self, bcfZeroExtendOn_of_mem _ _ w₀B.2]
    have hρ_pos : 0 < ρ := hr₀_nn.trans_lt hr₀_lt
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have harg_eq : ((r₀ / ρ : ℝ) : ℂ) * exp ((σ₀ : ℂ) * I) = ((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀ := by
      rw [← hz_polar]
      push_cast
      field_simp [hρ_ne]
    have hrhs_eq :
        ((1 / (2 * Real.pi)) * ∫ t in -Real.pi..Real.pi,
            bcfZeroExtendOn (ball (0 : Fin (m + 1) → ℂ) 1) u.1
              (Function.update w₀B.1 i₀ ((ρ : ℂ) * exp ((t : ℂ) * I))) *
              (unitDiskPoissonKernel (r₀ / ρ) (σ₀ - t) : ℂ)) =
          ∫ η : Circle,
            (diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀) η : ℂ) *
              u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩
            ∂(uniformSphereMeasure ℂ) := by
      rw [integral_uniformSphereMeasure_eq_intervalIntegral_complex]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hupd :
          Function.update w₀B.1 i₀ ((ρ : ℂ) * exp ((t : ℂ) * I)) =
            polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth (Circle.exp t) ζ') := by
        rw [← Circle.coe_exp t]
        exact (polydiskHybrid_succ_insertNth_eq z.1 ρ k rfl (Circle.exp t) ζ').symm
      rw [hupd, bcfZeroExtendOn_of_mem _ _
        (polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth (Circle.exp t) ζ')),
        ← diskPoissonKernelCircle_exp_eq_unitDiskPoissonKernel (r₀ / ρ) σ₀ t, harg_eq, mul_comm]
    have h1d :
        u.1 w₀B =
          ∫ η : Circle,
            (diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀) η : ℂ) *
              u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩
            ∂(uniformSphereMeasure ℂ) :=
      hlhs_eq.symm.trans (hform.trans hrhs_eq)
    calc restKer * u.1 w₀B
        = restKer * ∫ η : Circle,
            (diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀) η : ℂ) *
              u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩
            ∂(uniformSphereMeasure ℂ) := by rw [h1d]
      _ = ∫ η : Circle,
            restKer * ((diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀) η : ℂ) *
              u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩)
            ∂(uniformSphereMeasure ℂ) := (integral_const_mul _ _).symm
      _ = ∫ η : Circle,
            polydiskPartialKernel z.1 ρ (k + 1) (i₀.insertNth η ζ') *
              u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩
            ∂(uniformSphereMeasure ℂ) := by
          have hfun :
              (fun η : Circle ↦
                restKer * ((diskPoissonKernelCircle (((ρ⁻¹ : ℝ) : ℂ) * z.1 i₀) η : ℂ) *
                  u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                    polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩)) =
              fun η : Circle ↦
                polydiskPartialKernel z.1 ρ (k + 1) (i₀.insertNth η ζ') *
                  u.1 ⟨polydiskHybrid z.1 ρ (k + 1) (i₀.insertNth η ζ'),
                    polydiskHybrid_mem z hρ_lo hρ_hi (k + 1) (i₀.insertNth η ζ')⟩ := by
            ext η
            rw [hker_succ η]
            ring
          exact congrArg (fun g : Circle → ℂ ↦ ∫ η : Circle, g η ∂(uniformSphereMeasure ℂ)) hfun

/-- **Radial-dilation Poisson integral formula for $u \in h^\infty_{\mathbb{C}}(\mathbb{D}^n)$**:
for $z \in \mathbb{D}^n$ and $\|z\| < \rho < 1$,
$u(z) = \int_{\mathbb{T}^n} P_{\rho^{-1} z}(\zeta)\, u(\rho \zeta)\, d\sigma_n(\zeta)$. -/
theorem polydisk_harmonic_radial_dilation_integral {n : ℕ} (u : BoundedNHarmonicPolydisk n)
    (z : ball (0 : Fin n → ℂ) 1) {ρ : ℝ} (hρ_lo : ‖z.1‖ < ρ) (hρ_hi : ρ < 1) :
    u.1 z =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
          (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          u.1 ⟨(ρ : ℂ) • (fun i ↦ (ζ i : ℂ)),
            real_smul_circle_mem_polydisk
              (abs_lt.mpr ⟨by linarith [norm_nonneg z.1], hρ_hi⟩) ζ⟩
        ∂(torusCircleMeasure n) := by
  have hmain := polydisk_harmonic_radial_dilation_induction u z hρ_lo hρ_hi n le_rfl
  refine hmain.trans (integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_))
  have hker : polydiskPartialKernel z.1 ρ n ζ =
      (polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
        (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := by
    rw [polydiskPartialKernel, polydiskPoissonKernelCircle_eq_prod_disk, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  have hhyb :
      (⟨polydiskHybrid z.1 ρ n ζ, polydiskHybrid_mem z hρ_lo hρ_hi n ζ⟩ :
        ball (0 : Fin n → ℂ) 1) =
      ⟨(ρ : ℂ) • (fun i ↦ (ζ i : ℂ)),
        real_smul_circle_mem_polydisk
          (abs_lt.mpr ⟨by linarith [norm_nonneg z.1], hρ_hi⟩) ζ⟩ := by
    ext i
    simp only [polydiskHybrid, i.isLt, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  dsimp only
  exact congrArg₂ (· * u.1 ·) hker hhyb

/-- **Radial-dilation Poisson integral formula for holomorphic functions on $\mathbb{D}^n$**:
for $f \in H^\infty(\mathbb{D}^n)$, $z \in \mathbb{D}^n$, and $\|z\| < \rho < 1$,
$f(z) = \int_{\mathbb{T}^n} P_{\rho^{-1} z}(\zeta)\, f(\rho \zeta)\, d\sigma_n(\zeta)$. -/
theorem polydisk_hInfty_radial_dilation_integral {n : ℕ}
    (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) (z : ball (0 : Fin n → ℂ) 1) {ρ : ℝ}
    (hρ_lo : ‖z.1‖ < ρ) (hρ_hi : ρ < 1) :
    f.1 z =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n (((ρ⁻¹ : ℝ) : ℂ) • z.1)
          (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          f.1 ⟨(ρ : ℂ) • (fun i ↦ (ζ i : ℂ)),
            real_smul_circle_mem_polydisk
              (abs_lt.mpr ⟨by linarith [norm_nonneg z.1], hρ_hi⟩) ζ⟩
        ∂(torusCircleMeasure n) := by
  simpa only [coe_hInftyPolydiskToBoundedNHarmonic] using
    polydisk_harmonic_radial_dilation_integral (hInftyPolydiskToBoundedNHarmonic n f) z hρ_lo hρ_hi

/-- Continuous radial dilation slice $\zeta \mapsto u(r\zeta)$ on `Fin n → Circle` for $|r| < 1$
(and `0` otherwise). -/
def polydiskRadialSliceContinuousMap (n : ℕ) (u : BoundedNHarmonicPolydisk n) (r : ℝ) :
    C(Fin n → Circle, ℂ) := by
  classical
  exact if hr : |r| < 1 then
    ⟨fun ζ : Fin n → Circle ↦
        u.1 ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk hr ζ⟩,
      u.1.continuous.comp (show Continuous (fun ζ : Fin n → Circle ↦
          (⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk hr ζ⟩ :
            ball (0 : Fin n → ℂ) 1)) from
        Continuous.subtype_mk ((continuous_const (y := (r : ℂ))).smul
          (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _)⟩
  else 0

/-- Explicit definition of `polydiskRadialSliceContinuousMap`. -/
theorem polydiskRadialSliceContinuousMap_def (n : ℕ) (u : BoundedNHarmonicPolydisk n) (r : ℝ) :
    polydiskRadialSliceContinuousMap n u r = by
      classical
      exact if hr : |r| < 1 then
        ⟨fun ζ : Fin n → Circle ↦
            u.1 ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk hr ζ⟩,
          u.1.continuous.comp (show Continuous (fun ζ : Fin n → Circle ↦
              (⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk hr ζ⟩ :
                ball (0 : Fin n → ℂ) 1)) from
            Continuous.subtype_mk ((continuous_const (y := (r : ℂ))).smul
              (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _)⟩
      else 0 := by
  rw [polydiskRadialSliceContinuousMap]

@[simp, grind =]
theorem polydiskRadialSliceContinuousMap_apply (n : ℕ) (u : BoundedNHarmonicPolydisk n)
    {r : ℝ} (hr : |r| < 1) (ζ : Fin n → Circle) :
    polydiskRadialSliceContinuousMap n u r ζ =
      u.1 ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk hr ζ⟩ := by
  classical
  rw [polydiskRadialSliceContinuousMap_def, dite_eq_left hr]
  rfl

private lemma norm_torusToLp_top_le (n : ℕ) (F : C(Fin n → Circle, ℂ)) :
    ‖ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ F‖ ≤ ‖F‖ := by
  have hbound : ∀ᵐ ζ ∂(torusCircleMeasure n),
      ‖ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ F ζ‖ ≤ ‖F‖ := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (torusCircleMeasure n) F]
      with ζ hζ
    have hζ' : ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ F ζ = F ζ := hζ
    rw [hζ']
    exact F.norm_coe_le_norm _
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg F) hbound

/-- Radial dilation $u_r \in L^\infty(\mathbb{T}^n)$ of
$u \in h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ for $|r| < 1$ (and $0$ otherwise). -/
def polydiskRadialSliceLinfty (n : ℕ) (u : BoundedNHarmonicPolydisk n) (r : ℝ) :
    Lp ℂ ∞ (torusCircleMeasure n) :=
  ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ (polydiskRadialSliceContinuousMap n u r)

/-- Explicit definition of `polydiskRadialSliceLinfty`. -/
theorem polydiskRadialSliceLinfty_def (n : ℕ) (u : BoundedNHarmonicPolydisk n) (r : ℝ) :
    polydiskRadialSliceLinfty n u r =
      ContinuousMap.toLp ∞ (torusCircleMeasure n) ℂ (polydiskRadialSliceContinuousMap n u r) := by
  rw [polydiskRadialSliceLinfty]

/-- Uniform $L^\infty(\mathbb{T}^n)$ norm bound
$\|u_r\|_{L^\infty(\mathbb{T}^n)} \le \|u\|$. -/
theorem norm_polydiskRadialSliceLinfty_le (n : ℕ) (u : BoundedNHarmonicPolydisk n) (r : ℝ) :
    ‖polydiskRadialSliceLinfty n u r‖ ≤ ‖u‖ := by
  rw [polydiskRadialSliceLinfty_def]
  refine (norm_torusToLp_top_le n _).trans ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun ζ ↦ ?_
  by_cases hr : |r| < 1
  · rw [polydiskRadialSliceContinuousMap_apply n u hr ζ]
    exact BoundedContinuousFunction.norm_coe_le_norm u.1 _
  · classical
    rw [polydiskRadialSliceContinuousMap_def, dite_eq_right hr]
    simp [norm_nonneg]

/-- Almost-everywhere evaluation of `polydiskRadialSliceLinfty n u r` on `Fin n → Circle` for
`|r| < 1`. -/
theorem coeFn_polydiskRadialSliceLinfty (n : ℕ) (u : BoundedNHarmonicPolydisk n) {r : ℝ}
    (hr : |r| < 1) :
    ⇑(polydiskRadialSliceLinfty n u r) =ᵐ[torusCircleMeasure n]
      fun ζ : Fin n → Circle ↦
        u.1 ⟨(r : ℂ) • (fun i ↦ (ζ i : ℂ)), real_smul_circle_mem_polydisk hr ζ⟩ := by
  rw [polydiskRadialSliceLinfty_def]
  refine (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (torusCircleMeasure n)
    (polydiskRadialSliceContinuousMap n u r)).trans ?_
  exact Eventually.of_forall fun ζ ↦ polydiskRadialSliceContinuousMap_apply n u hr ζ

end Papers.arxiv_2511_16489
