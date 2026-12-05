module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2502_03644.Keister
public import Papers.arxiv_2502_03644.Lattice
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reproducing Kernel Discrepancy, Shift-Invariant Filtering, and Randomized Error

Formalization of Sections 5.1, 5.3 (null-set and i.i.d. root mean squared discrepancy), 5.4
(general shift-invariant kernel filtering and rank-$1$ lattice collapse), and 5.5 (randomized
worst-case error `RERR`) of Fred J. Hickernell, Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte
Carlo Methods: What, Why, and How?* (`arXiv:2502.03644`), proved under standard Lean axioms.

## Main declarations

* `IsStrictlyPosDefKernel`, `IsStrictlyPosDefKernel.posSemidef_restrict`,
  `IsStrictlyPosDefKernel.posSemidef_univ`, `rieszRepresenter`, `inner_rieszRepresenter`,
  `rieszRepresenter_apply`, `norm_rieszRepresenter_eq`, `norm_rieszRepresenter_sq`.
* `rkhsCubatureErrorCLM`, `rkhsDiscrepancy`, `rkhsVariation`, `rkhsVariation_eq_norm_sub_proj`,
  `abs_rkhsCubatureError_le_mul_norm`, `rkhsCubatureError_const_eq_zero`,
  `abs_rkhsCubatureError_le_discrepancy_mul_variation`, `abs_rkhsCubatureError_representer`,
  `kernelDiscrepancySq`, `kernelNullDiscrepancy`, `integrable_kolmogorovFeature_uniformCubeMeasure`,
  `inner_kernelMeanEmbedding_eq_integral`, `rkhsDiscrepancy_sq_eq_kernelDiscrepancySq`,
  `kernelDiscrepancySq_nonneg`, `norm_kernelMeanEmbedding_eq_kernelNullDiscrepancy`.
* `integral_kernelDiscrepancySq_uniformCubeSeqMeasure`,
  `sqrt_integral_kernelDiscrepancySq_uniformCubeSeqMeasure`.
* `filteredKernel`, `shiftInvariantKernel`, `shiftInvariantKernel_shift`,
  `shiftInvariantKernel_eq_integral`, `shiftInvariantKernel_symm`,
  `posSemidef_shiftInvariantKernel`, `isStrictlyPosDefKernel_shiftInvariantKernel`,
  `integral_filteredKernel_eq`, `kernelDiscrepancySq_shiftInvariantKernel`,
  `integral_kernelDiscrepancySq_modOneAdd`,
  `integral_kernelDiscrepancySq_modOneAdd_eq_shiftInvariant`,
  `kernelDiscrepancySq_shiftInvariantKernel_lattice`,
  `integral_kernelDiscrepancySq_shiftedLattice`,
  `integral_kernelDiscrepancySq_shiftedLattice_eq_shiftInvariant`.
* `cubatureRMSE`, `randomizedWorstCaseError`, `randomizedWorstCaseError_le_rms_discrepancy`,
  `cubatureRMSE_le_rerr_mul_variation`, `cubatureRMSE_eq_sqrt_variance_of_unbiased`,
  `cubatureRMSE_uniformCubeSeqMeasure_eq_std_div_sqrt`.

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* `\label{sec:kerdisc}` (`\eqref{eq:Kcond}`, `\eqref{eq:sqnormL}`, `\eqref{eq:cuberrbd}`,
  `\eqref{eq:sqdisc}`): `IsStrictlyPosDefKernel`, `rieszRepresenter`, `rkhsCubatureErrorCLM`,
  `rkhsDiscrepancy`, `rkhsVariation`, `abs_rkhsCubatureError_le_discrepancy_mul_variation`,
  `abs_rkhsCubatureError_representer`, `kernelDiscrepancySq`,
  `rkhsDiscrepancy_sq_eq_kernelDiscrepancySq`.
* `\label{sec:coordwts}` (null-set discrepancy and `\eqref{eq:discIID}`): `kernelNullDiscrepancy`,
  `norm_kernelMeanEmbedding_eq_kernelNullDiscrepancy`,
  `integral_kernelDiscrepancySq_uniformCubeSeqMeasure`,
  `sqrt_integral_kernelDiscrepancySq_uniformCubeSeqMeasure`.
* `\label{sec:latticenetdis}` (`\eqref{eq:shinvK}` and rank-$1$ lattice collapse):
  `filteredKernel`, `shiftInvariantKernel`, `isStrictlyPosDefKernel_shiftInvariantKernel`,
  `integral_kernelDiscrepancySq_modOneAdd`, `integral_kernelDiscrepancySq_shiftedLattice`.
* `\label{sec:randBayes}`: `cubatureRMSE`, `randomizedWorstCaseError`,
  `cubatureRMSE_le_rerr_mul_variation`, `randomizedWorstCaseError_le_rms_discrepancy`,
  `cubatureRMSE_eq_sqrt_variance_of_unbiased`,
  `cubatureRMSE_uniformCubeSeqMeasure_eq_std_div_sqrt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Function PaperLib
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2502_03644

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hmp : MeasurePreserving φ μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ a, g (φ a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

/-! ### 1. Reproducing Kernels, Riesz Representers, and Worst-Case RKHS Error Bound -/

/-- A real kernel $K : X \times X \to \mathbb{R}$ is symmetric and strictly positive definite on
$S \subseteq X$ if $K(t, x) = K(x, t)$ on $S \times S$ and every Gram matrix on distinct nodes in
$S$ has strictly positive quadratic form for nonzero coefficient vectors. -/
def IsStrictlyPosDefKernel {X : Type*} (S : Set X) (K : X → X → ℝ) : Prop :=
  (∀ t ∈ S, ∀ x ∈ S, K t x = K x t) ∧
    ∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ S) → Function.Injective x →
      ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * K (x i) (x j) * c j

theorem isStrictlyPosDefKernel_def {X : Type*} (S : Set X) (K : X → X → ℝ) :
    IsStrictlyPosDefKernel S K =
      ((∀ t ∈ S, ∀ x ∈ S, K t x = K x t) ∧
        ∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ S) → Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * K (x i) (x j) * c j) := by rfl

@[simp, grind =] theorem isStrictlyPosDefKernel_iff {X : Type*} {S : Set X} {K : X → X → ℝ} :
    IsStrictlyPosDefKernel S K ↔
      (∀ t ∈ S, ∀ x ∈ S, K t x = K x t) ∧
        ∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ S) → Function.Injective x →
          ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * K (x i) (x j) * c j := by rfl

/-- Restricting a strictly positive-definite kernel on $S$ yields a positive-semidefinite matrix
on $S$, inducing the canonical Moore–Aronszajn RKHS `Matrix.PosSemidef.rkhs`. -/
theorem IsStrictlyPosDefKernel.posSemidef_restrict {X : Type*} {S : Set X} {K : X → X → ℝ}
    (hK : IsStrictlyPosDefKernel S K) : Matrix.PosSemidef (fun a b : S ↦ K a.1 b.1) := by
  classical
  refine ⟨by ext a b; exact hK.1 b.1 b.2 a.1 a.2, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · let s := v.support; let e : Fin s.card ≃ s := s.equivFin.symm
    let x : Fin s.card → X := fun i ↦ (e i).1.1; let c : Fin s.card → ℝ := fun i ↦ v (e i).1
    have hc_ne : c ≠ 0 := by
      obtain ⟨a, ha⟩ : s.Nonempty := Finsupp.support_nonempty_iff.mpr hv
      intro hc0; have h0 : c (e.symm ⟨a, ha⟩) = 0 := congrFun hc0 _
      simp only [c, Equiv.apply_symm_apply] at h0; exact Finsupp.mem_support_iff.mp ha h0
    have hpos := hK.2 s.card x (fun i ↦ (e i).1.2)
      (fun _ _ hij ↦ e.injective (Subtype.ext (Subtype.ext hij))) c hc_ne
    have hsum : (v.sum fun a va ↦ v.sum fun b vb ↦ star va * K a.1 b.1 * vb) =
        ∑ i : Fin s.card, ∑ j : Fin s.card, c i * K (x i) (x j) * c j := by
      simp only [Finsupp.sum, star_trivial]; rw [← Finset.sum_coe_sort s]
      refine (Fintype.sum_equiv e (fun i ↦ ∑ j : Fin s.card, c i * K (x i) (x j) * c j)
        (fun a : s ↦ ∑ b ∈ s, v a.1 * K a.1.1 b.1 * v b) fun i ↦ ?_).symm
      rw [← Finset.sum_coe_sort s]
      exact Fintype.sum_equiv e (fun j ↦ c i * K (x i) (x j) * c j)
        (fun b : s ↦ v (e i).1 * K (e i).1.1 b.1.1 * v b.1) fun _ ↦ rfl
    exact hsum.symm ▸ hpos.le

/-- A strictly positive-definite kernel on `Set.univ` is `Matrix.PosSemidef`. -/
theorem IsStrictlyPosDefKernel.posSemidef_univ {X : Type*} {K : X → X → ℝ}
    (hK : IsStrictlyPosDefKernel Set.univ K) : Matrix.PosSemidef K :=
  hK.posSemidef_restrict.submatrix fun x : X ↦ (⟨x, trivial⟩ : (Set.univ : Set X))

section RieszRepresenter

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz representer $\eta_L \in \mathcal{H}$ of a bounded linear functional
$L : \mathcal{H} \to \mathbb{R}$. -/
noncomputable def rieszRepresenter (L : H →L[ℝ] ℝ) : H := (InnerProductSpace.toDual ℝ H).symm L

theorem rieszRepresenter_def (L : H →L[ℝ] ℝ) :
    rieszRepresenter L = (InnerProductSpace.toDual ℝ H).symm L := by rfl

/-- Defining inner-product identity $\langle \eta_L, f \rangle_{\mathcal{H}} = L(f)$. -/
@[simp, grind =] theorem inner_rieszRepresenter (L : H →L[ℝ] ℝ) (f : H) :
    ⟪rieszRepresenter L, f⟫_ℝ = L f := InnerProductSpace.toDual_symm_apply

/-- Point evaluation of the Riesz representer in an RKHS: $\eta_L(x) = L(K(\cdot, x))$. -/
theorem rieszRepresenter_apply [RKHS ℝ H X ℝ] (L : H →L[ℝ] ℝ) (x : X) :
    rieszRepresenter L x = L (RKHS.kerFun H x 1) := by
  have hrep : rieszRepresenter L x = ⟪RKHS.kerFun H x 1, rieszRepresenter L⟫_ℝ := by
    simp [RKHS.kerFun_inner]
  rw [hrep, real_inner_comm, inner_rieszRepresenter]

/-- The Hilbert norm of the Riesz representer equals the operator norm of $L$. -/
theorem norm_rieszRepresenter_eq (L : H →L[ℝ] ℝ) : ‖rieszRepresenter L‖ = ‖L‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map L

/-- Squared-norm identity $\lVert \eta_L \rVert_{\mathcal{H}}^2 = L(\eta_L)$. -/
theorem norm_rieszRepresenter_sq (L : H →L[ℝ] ℝ) :
    ‖rieszRepresenter L‖ ^ 2 = L (rieszRepresenter L) := by
  rw [← real_inner_self_eq_norm_sq, inner_rieszRepresenter]

end RieszRepresenter

section RKHSDiscrepancy

variable {d n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equal-weight $n$-node cubature error functional
$f \mapsto \langle f, h_\mu \rangle_{\mathcal{H}} - n^{-1} \sum_{i=0}^{n-1} f(\boldsymbol{x}_i)$
in a real RKHS on $\mathbb{R}^d$. -/
noncomputable def rkhsCubatureErrorCLM [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hμ : H) (P : Fin n → Fin d → ℝ) : H →L[ℝ] ℝ :=
  RKHS.quadratureErrorCLM hμ P (fun _ ↦ (n : ℝ)⁻¹)

theorem rkhsCubatureErrorCLM_def [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ) :
    rkhsCubatureErrorCLM hμ P = RKHS.quadratureErrorCLM hμ P (fun _ ↦ (n : ℝ)⁻¹) := by rfl

@[simp, grind =] theorem rkhsCubatureErrorCLM_apply [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hμ : H) (P : Fin n → Fin d → ℝ) (f : H) :
    rkhsCubatureErrorCLM hμ P f = ⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i) := by
  rw [rkhsCubatureErrorCLM_def, RKHS.quadratureErrorCLM_apply, ← Finset.mul_sum]

/-- Connection between `rkhsCubatureErrorCLM` on the first $n$ nodes of a sequence and
`cubatureMean`. -/
theorem rkhsCubatureErrorCLM_apply_seq [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hμ : H) (x : ℕ → Fin d → ℝ) (f : H) :
    rkhsCubatureErrorCLM hμ (fun i : Fin n ↦ x i.val) f = ⟪f, hμ⟫_ℝ - cubatureMean n f x := by
  rw [rkhsCubatureErrorCLM_apply, cubatureMean_apply, Fin.sum_univ_eq_sum_range (fun i ↦ f (x i)) n]

/-- Worst-case RKHS discrepancy $\lVert \mu(\cdot) - \hat{\mu}_n(\cdot) \rVert_{\mathcal{H}^*}$
of a node set $P$ relative to the mean embedding $h_\mu$. -/
noncomputable def rkhsDiscrepancy [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hμ : H) (P : Fin n → Fin d → ℝ) : ℝ := ‖rkhsCubatureErrorCLM hμ P‖

theorem rkhsDiscrepancy_def [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ) :
    rkhsDiscrepancy hμ P = ‖rkhsCubatureErrorCLM hμ P‖ := by rfl

theorem rkhsDiscrepancy_nonneg [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ) :
    0 ≤ rkhsDiscrepancy hμ P := norm_nonneg _

/-- RKHS variation $\inf_{c \in \mathbb{R}} \lVert f - c \cdot \mathbf{1}_{\mathcal{H}}
\rVert_{\mathcal{H}}$ of $f \in \mathcal{H}$ relative to a constant element `oneH`. -/
noncomputable def rkhsVariation (oneH f : H) : ℝ :=
  sInf ((fun c : ℝ ↦ ‖f - c • oneH‖) '' Set.univ)

theorem rkhsVariation_def (oneH f : H) :
    rkhsVariation oneH f = sInf ((fun c : ℝ ↦ ‖f - c • oneH‖) '' Set.univ) := by rfl

theorem rkhsVariation_nonneg (oneH f : H) : 0 ≤ rkhsVariation oneH f :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem rkhsVariation_le_norm_sub (oneH f : H) (c : ℝ) : rkhsVariation oneH f ≤ ‖f - c • oneH‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨c, trivial, rfl⟩

theorem rkhsVariation_le_norm (oneH f : H) : rkhsVariation oneH f ≤ ‖f‖ := by
  simpa using rkhsVariation_le_norm_sub oneH f 0

@[simp, grind =] theorem rkhsVariation_smul_oneH (oneH : H) (c : ℝ) :
    rkhsVariation oneH (c • oneH) = 0 :=
  le_antisymm ((rkhsVariation_le_norm_sub oneH (c • oneH) c).trans_eq (by simp))
    (rkhsVariation_nonneg oneH _)

@[simp, grind =] theorem rkhsVariation_zero_left (f : H) : rkhsVariation (0 : H) f = ‖f‖ := by
  have himg : (fun c : ℝ ↦ ‖f - c • (0 : H)‖) '' Set.univ = {‖f‖} := by ext r; simp
  rw [rkhsVariation_def, himg, csInf_singleton]

@[simp, grind =] theorem rkhsVariation_sub_smul_oneH (oneH f : H) (c : ℝ) :
    rkhsVariation oneH (f - c • oneH) = rkhsVariation oneH f := by
  rw [rkhsVariation_def, rkhsVariation_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨c + t, by rwa [add_smul, ← sub_sub]⟩,
    fun ⟨s, hs⟩ ↦ ⟨s - c, by rwa [sub_sub, ← add_smul, add_sub_cancel]⟩⟩

/-- When `oneH ≠ 0`, `rkhsVariation oneH f` is attained at the orthogonal projection scalar
$c = \langle f, \mathbf{1}_{\mathcal{H}} \rangle / \lVert \mathbf{1}_{\mathcal{H}} \rVert^2$. -/
theorem rkhsVariation_eq_norm_sub_proj {oneH : H} (hone : oneH ≠ 0) (f : H) :
    rkhsVariation oneH f = ‖f - (⟪f, oneH⟫_ℝ / ‖oneH‖ ^ 2) • oneH‖ := by
  let c₀ : ℝ := ⟪f, oneH⟫_ℝ / ‖oneH‖ ^ 2
  have hnorm_sq : ‖oneH‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hone)
  have horth : ⟪f - c₀ • oneH, oneH⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp [c₀, div_mul_cancel₀ _ hnorm_sq]
  refine le_antisymm (rkhsVariation_le_norm_sub oneH f c₀)
    (le_csInf ⟨‖f‖, 0, trivial, by simp⟩ ?_)
  rintro _ ⟨c, -, rfl⟩
  have hsplit : f - c • oneH = (f - c₀ • oneH) + (c₀ - c) • oneH := by rw [sub_smul]; abel
  have hsq : ‖f - c₀ • oneH‖ ^ 2 ≤ ‖f - c • oneH‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖(c₀ - c) • oneH‖]
  nlinarith [norm_nonneg (f - c₀ • oneH), norm_nonneg (f - c • oneH)]

/-- Absolute homogeneity: $\mathrm{variation}(a f) = |a| \, \mathrm{variation}(f)$. -/
theorem rkhsVariation_smul (oneH f : H) (a : ℝ) :
    rkhsVariation oneH (a • f) = |a| * rkhsVariation oneH f := by
  by_cases hone : oneH = 0
  · subst hone; simp [norm_smul]
  · rw [rkhsVariation_eq_norm_sub_proj hone, rkhsVariation_eq_norm_sub_proj hone,
      real_inner_smul_left, mul_div_assoc, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

/-- `rkhsVariation oneH f = 0` if and only if $f$ is a scalar multiple of `oneH`. -/
theorem rkhsVariation_eq_zero_iff {oneH : H} (hone : oneH ≠ 0) (f : H) :
    rkhsVariation oneH f = 0 ↔ ∃ c : ℝ, f = c • oneH :=
  ⟨fun h ↦ ⟨_, by rwa [rkhsVariation_eq_norm_sub_proj hone, norm_eq_zero, sub_eq_zero] at h⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ rkhsVariation_smul_oneH oneH c⟩

/-- Cauchy–Schwarz worst-case RKHS cubature error bound in terms of the full RKHS norm. -/
theorem abs_rkhsCubatureError_le_mul_norm [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hμ : H) (P : Fin n → Fin d → ℝ) (f : H) :
    |⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)| ≤ rkhsDiscrepancy hμ P * ‖f‖ := by
  rw [← rkhsCubatureErrorCLM_apply hμ P f, rkhsDiscrepancy_def, ← Real.norm_eq_abs]
  exact (rkhsCubatureErrorCLM hμ P).le_opNorm f

/-- Equal-weight cubature with $n \ge 1$ nodes is exact on constant functions in $\mathcal{H}$. -/
theorem rkhsCubatureError_const_eq_zero [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hn : 1 ≤ n) {hμ oneH : H} (hone : ∀ x, oneH x = 1) (hμ_one : ⟪oneH, hμ⟫_ℝ = 1)
    (P : Fin n → Fin d → ℝ) (c : ℝ) : rkhsCubatureErrorCLM hμ P (c • oneH) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [map_smul, smul_eq_mul, rkhsCubatureErrorCLM_apply, hμ_one]
  simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hn0, sub_self, mul_zero]

/-- Tight worst-case RKHS cubature error bound in terms of RKHS discrepancy and variation. -/
theorem abs_rkhsCubatureError_le_discrepancy_mul_variation [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hn : 1 ≤ n) {hμ oneH : H} (hone : ∀ x, oneH x = 1) (hμ_one : ⟪oneH, hμ⟫_ℝ = 1)
    (P : Fin n → Fin d → ℝ) (f : H) :
    |⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)| ≤
      rkhsDiscrepancy hμ P * rkhsVariation oneH f := by
  have hone_ne : oneH ≠ 0 := fun h ↦ by
    have h0 := hone 0; rw [h, RKHS.coe_zero, Pi.zero_apply] at h0; norm_num at h0
  let c : ℝ := ⟪f, oneH⟫_ℝ / ‖oneH‖ ^ 2
  have hshift : rkhsCubatureErrorCLM hμ P f = rkhsCubatureErrorCLM hμ P (f - c • oneH) := by
    rw [map_sub, rkhsCubatureError_const_eq_zero hn hone hμ_one P c, sub_zero]
  rw [← rkhsCubatureErrorCLM_apply hμ P f, hshift, rkhsVariation_eq_norm_sub_proj hone_ne f,
    rkhsDiscrepancy_def, ← Real.norm_eq_abs]
  exact (rkhsCubatureErrorCLM hμ P).le_opNorm (f - c • oneH)

/-- Tightness of the worst-case RKHS cubature error bound: the Riesz representer attains
equality. -/
theorem abs_rkhsCubatureError_representer [CompleteSpace H] [RKHS ℝ H (Fin d → ℝ) ℝ]
    (hμ : H) (P : Fin n → Fin d → ℝ) :
    let η := RKHS.quadratureRepresenter hμ P (fun _ ↦ (n : ℝ)⁻¹)
    |⟪η, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, η (P i)| = rkhsDiscrepancy hμ P * ‖η‖ := by
  intro η
  have herr : ⟪η, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, η (P i) = ‖η‖ ^ 2 := by
    rw [← rkhsCubatureErrorCLM_apply, rkhsCubatureErrorCLM_def,
      ← RKHS.inner_quadratureRepresenter, real_inner_self_eq_norm_sq]
  rw [herr, abs_of_nonneg (sq_nonneg _), rkhsDiscrepancy_def, rkhsCubatureErrorCLM_def,
    RKHS.norm_quadratureErrorCLM_eq, sq]

end RKHSDiscrepancy

section KernelFormulas

variable {d : ℕ} (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)

/-- Explicit squared kernel discrepancy formula for a kernel $K$ and $n$-node configuration $P$
with respect to `ProbabilityTheory.uniformCubeMeasure d`. -/
noncomputable def kernelDiscrepancySq (n : ℕ) (P : Fin n → Fin d → ℝ) : ℝ :=
  (∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) -
    (2 / (n : ℝ)) * ∑ i : Fin n, ∫ t, K t (P i) ∂uniformCubeMeasure d +
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, K (P i) (P j)

theorem kernelDiscrepancySq_def (n : ℕ) (P : Fin n → Fin d → ℝ) :
    kernelDiscrepancySq K n P =
      (∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) -
        (2 / (n : ℝ)) * ∑ i : Fin n, ∫ t, K t (P i) ∂uniformCubeMeasure d +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, K (P i) (P j) := by rfl

/-- Discrepancy of the null node set (the RKHS norm of the integration functional). -/
noncomputable def kernelNullDiscrepancy : ℝ :=
  √(∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d)

theorem kernelNullDiscrepancy_def :
    kernelNullDiscrepancy K =
      √(∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) := by rfl

variable {K}

/-- If a real positive-semidefinite kernel $K$ is jointly continuous on $[0, 1]^d \times [0, 1]^d$,
its canonical Kolmogorov feature map is Bochner integrable under `uniformCubeMeasure d`. -/
theorem integrable_kolmogorovFeature_uniformCubeMeasure (hk : Matrix.PosSemidef K)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    Integrable hk.kolmogorovFeature (uniformCubeMeasure d) := by
  let S : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1
  have hcont : ContinuousOn hk.kolmogorovFeature S := fun x₀ hx₀ ↦ by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hdiag : Filter.Tendsto (fun x ↦ K x x) (𝓝[S] x₀) (𝓝 (K x₀ x₀)) :=
      (hKcont.comp (continuous_id.prodMk continuous_id).continuousOn
        fun _ hx ↦ ⟨hx, hx⟩).continuousWithinAt hx₀
    have hcross : Filter.Tendsto (fun x ↦ K x x₀) (𝓝[S] x₀) (𝓝 (K x₀ x₀)) :=
      (hKcont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, hx₀⟩).continuousWithinAt hx₀
    have hsq : Filter.Tendsto (fun x ↦ K x x - 2 * K x x₀ + K x₀ x₀) (𝓝[S] x₀) (𝓝 0) := by
      simpa [show K x₀ x₀ - 2 * K x₀ x₀ + K x₀ x₀ = 0 by ring] using
        (hdiag.sub (hcross.const_mul 2)).add (tendsto_const_nhds (x := K x₀ x₀))
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    have hnorm := hk.norm_kolmogorovFeature_sub_sq x x₀
    simp only [RCLike.re_to_real] at hnorm
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  rw [uniformCubeMeasure_eq_restrict_Icc]
  exact hcont.integrableOn_compact isCompact_Icc

/-- In the canonical Kolmogorov RKHS `hk.rkhs`, the inner product of `f` with the kernel mean
embedding `hk.kernelMeanEmbedding μ` equals the Bochner integral `∫ x, f x ∂μ`. -/
theorem inner_kernelMeanEmbedding_eq_integral {Ω : Type*} [MeasurableSpace Ω] {K : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef K) {μ : Measure Ω} (hInt : Integrable hk.kolmogorovFeature μ)
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    ⟪f, hk.kernelMeanEmbedding μ⟫_ℝ = ∫ x, f x ∂μ := by
  intro
  rw [hk.kernelMeanEmbedding_def]
  change (innerSL ℝ f) (∫ x, hk.kolmogorovFeature x ∂μ) = ∫ x, f x ∂μ
  rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ f) hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change ⟪f, hk.kolmogorovFeature x⟫_ℝ = f x
  rw [real_inner_comm, hk.rkhs_apply f x]

/-- In the canonical Kolmogorov RKHS `hk.rkhs`, the squared RKHS discrepancy of the uniform cube
mean embedding equals `kernelDiscrepancySq K n P`. -/
theorem rkhsDiscrepancy_sq_eq_kernelDiscrepancySq {n : ℕ} (hk : Matrix.PosSemidef K)
    (hInt : Integrable hk.kolmogorovFeature (uniformCubeMeasure d)) (P : Fin n → Fin d → ℝ) :
    let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    rkhsDiscrepancy (hk.kernelMeanEmbedding (uniformCubeMeasure d)) P ^ 2 =
      kernelDiscrepancySq K n P := by
  intro
  have hsymm : ∀ t x, K x t = K t x := fun t x ↦ hk.isHermitian.apply t x
  rw [rkhsDiscrepancy_def, rkhsCubatureErrorCLM_def,
    hk.norm_quadratureErrorCLM_kernelMeanEmbedding_sq hInt P (fun _ ↦ (n : ℝ)⁻¹),
    kernelDiscrepancySq_def]
  have h1 : (∫ y, ∫ z, K z y ∂uniformCubeMeasure d ∂uniformCubeMeasure d) =
      ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ hsymm y z))
  have h2 : 2 * ∑ j : Fin n, (n : ℝ)⁻¹ * (∫ y, K (P j) y ∂uniformCubeMeasure d) =
      (2 / (n : ℝ)) * ∑ i : Fin n, ∫ t, K t (P i) ∂uniformCubeMeasure d := by
    rw [← Finset.mul_sum, ← mul_assoc, div_eq_mul_inv]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun t ↦ hsymm t (P j)))
  have h3 : (∑ j : Fin n, ∑ l : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * K (P j) (P l)) =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, K (P i) (P j) := by
    rw [one_div, sq, mul_inv]; simp_rw [← Finset.mul_sum]
  rw [h1, h2, h3]

/-- Nonnegativity of `kernelDiscrepancySq` for positive-semidefinite kernels with integrable
Kolmogorov feature map. -/
theorem kernelDiscrepancySq_nonneg {n : ℕ} (hk : Matrix.PosSemidef K)
    (hInt : Integrable hk.kolmogorovFeature (uniformCubeMeasure d))
    (P : Fin n → Fin d → ℝ) : 0 ≤ kernelDiscrepancySq K n P := by
  let : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
  rw [← rkhsDiscrepancy_sq_eq_kernelDiscrepancySq hk hInt P]; exact sq_nonneg _

/-- The RKHS norm of the uniform-cube kernel mean embedding equals `kernelNullDiscrepancy K`. -/
theorem norm_kernelMeanEmbedding_eq_kernelNullDiscrepancy (hk : Matrix.PosSemidef K)
    (hInt : Integrable hk.kolmogorovFeature (uniformCubeMeasure d)) :
    ‖hk.kernelMeanEmbedding (uniformCubeMeasure d)‖ = kernelNullDiscrepancy K := by
  rw [kernelNullDiscrepancy_def, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    hk.inner_kernelMeanEmbedding hInt hInt]
  exact congrArg Real.sqrt (integral_congr_ae (Filter.Eventually.of_forall fun t ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hk.isHermitian.apply t x)))

/-! ### 2. IID Root Mean Squared Discrepancy -/

private lemma integral_kernelDiscrepancySq_eq {Ω : Type*} [MeasurableSpace Ω] {μΩ : Measure Ω}
    [IsProbabilityMeasure μΩ] {n : ℕ} {Q : Ω → Fin n → Fin d → ℝ}
    (h2 : ∀ i : Fin n, Integrable (fun ω ↦ ∫ t, K t (Q ω i) ∂uniformCubeMeasure d) μΩ)
    (h3 : ∀ i j : Fin n, Integrable (fun ω ↦ K (Q ω i) (Q ω j)) μΩ) :
    ∫ ω, kernelDiscrepancySq K n (Q ω) ∂μΩ =
      (∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) -
        (2 / (n : ℝ)) * ∑ i : Fin n, (∫ ω, ∫ t, K t (Q ω i) ∂uniformCubeMeasure d ∂μΩ) +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∫ ω, K (Q ω i) (Q ω j) ∂μΩ := by
  simp_rw [kernelDiscrepancySq_def]
  have h2s : Integrable (fun ω ↦ (2 / (n : ℝ)) *
      ∑ i : Fin n, ∫ t, K t (Q ω i) ∂uniformCubeMeasure d) μΩ :=
    (integrable_finsetSum _ fun i _ ↦ h2 i).const_mul _
  have h3s : Integrable (fun ω ↦ (1 / (n : ℝ) ^ 2) *
      ∑ i : Fin n, ∑ j : Fin n, K (Q ω i) (Q ω j)) μΩ :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h3 i j).const_mul _
  have hsub : Integrable (fun ω ↦
      (∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) -
        (2 / (n : ℝ)) * ∑ i : Fin n, ∫ t, K t (Q ω i) ∂uniformCubeMeasure d) μΩ :=
    (integrable_const _).sub h2s
  rw [integral_add hsub h3s, integral_sub (integrable_const _) h2s,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ h2 i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h3 i j]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ h3 i j

private lemma integrable_kernel_comp {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} [IsFiniteMeasure ρ]
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1))
    {φ : α → (Fin d → ℝ) × (Fin d → ℝ)} (hφ : Measurable φ)
    (hmem : ∀ a, φ a ∈ Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1) :
    Integrable (fun a ↦ K (φ a).1 (φ a).2) ρ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKcont
  exact Integrable.of_bound
    (hKcont.domRestrict.measurable.comp (hφ.subtype_mk (h := hmem))).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun a ↦ hC (φ a) (hmem a))

private lemma integrable_uncurry_cube
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    Integrable (Function.uncurry K) ((uniformCubeMeasure d).prod (uniformCubeMeasure d)) := by
  rw [uniformCubeMeasure_eq_restrict_Icc, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hKcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma integrable_diag_cube
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    Integrable (fun x ↦ K x x) (uniformCubeMeasure d) := by
  rw [uniformCubeMeasure_eq_restrict_Icc]
  exact (hKcont.comp (continuous_id.prodMk continuous_id).continuousOn
    fun _ hx ↦ ⟨hx, hx⟩).integrableOn_compact isCompact_Icc

/-- Expected squared kernel discrepancy of $n \ge 1$ i.i.d. uniform nodes on $[0, 1]^d$. -/
theorem integral_kernelDiscrepancySq_uniformCubeSeqMeasure {n : ℕ} (hn : 1 ≤ n)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    ∫ ω, kernelDiscrepancySq K n (fun i : Fin n ↦ ω i.val) ∂uniformCubeSeqMeasure d =
      (n : ℝ)⁻¹ * ((∫ x, K x x ∂uniformCubeMeasure d) -
        ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hprod := integrable_uncurry_cube hKcont
  have hdiag := integrable_diag_cube hKcont
  have hmarg : Integrable (fun x ↦ ∫ t, K t x ∂uniformCubeMeasure d) (uniformCubeMeasure d) :=
    hprod.integral_prod_right
  have hswap := (integral_integral_swap hprod).symm
  have hpair : ∀ {i j : Fin n}, i ≠ j →
      MeasurePreserving (fun ω : ℕ → Fin d → ℝ ↦ (ω i.val, ω j.val))
        (uniformCubeSeqMeasure d) ((uniformCubeMeasure d).prod (uniformCubeMeasure d)) := by
    intro i j hij
    have hφ : Function.Injective (![i.val, j.val] : Fin 2 → ℕ) := fun u v huv ↦ by
      have hne := Fin.val_ne_of_ne hij
      fin_cases u <;> fin_cases v <;> simp [hne, hne.symm] at huv ⊢
    exact (measurePreserving_finTwoArrow (uniformCubeMeasure d)).comp
      (measurePreserving_comp_uniformCubeSeqMeasure d hφ)
  have h2i : ∀ i : Fin n,
      Integrable (fun ω ↦ ∫ t, K t (ω i.val) ∂uniformCubeMeasure d) (uniformCubeSeqMeasure d) :=
    fun i ↦ (measurePreserving_eval_uniformCubeSeqMeasure d i.val).integrable_comp_of_integrable
      hmarg
  have h3i : ∀ i j : Fin n,
      Integrable (fun ω ↦ K (ω i.val) (ω j.val)) (uniformCubeSeqMeasure d) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      exact (measurePreserving_eval_uniformCubeSeqMeasure d i.val).integrable_comp_of_integrable
        hdiag
    · exact (hpair hij).integrable_comp_of_integrable hprod
  rw [integral_kernelDiscrepancySq_eq h2i h3i]
  have h2v : ∀ i : Fin n,
      (∫ ω, ∫ t, K t (ω i.val) ∂uniformCubeMeasure d ∂uniformCubeSeqMeasure d) =
        ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d := fun i ↦
    (integral_comp_mp (measurePreserving_eval_uniformCubeSeqMeasure d i.val)
      hmarg.aestronglyMeasurable).trans hswap
  have h3v : ∀ i j : Fin n, (∫ ω, K (ω i.val) (ω j.val) ∂uniformCubeSeqMeasure d) =
      if i = j then ∫ x, K x x ∂uniformCubeMeasure d
      else ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact integral_comp_mp (measurePreserving_eval_uniformCubeSeqMeasure d i.val)
        hdiag.aestronglyMeasurable
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact (integral_comp_mp (hpair hij) hprod.aestronglyMeasurable).trans (integral_prod _ hprod)
  simp_rw [h2v, h3v, Finset.sum_ite, Finset.sum_const, Finset.filter_eq Finset.univ]
  have hcard : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ ¬i = j).card = n - 1 := fun i ↦ by
    rw [show (Finset.univ.filter fun j : Fin n ↦ ¬i = j) = Finset.univ.erase i by
      ext j; simp [eq_comm], Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  simp_rw [ite_eq_left (Finset.mem_univ _), Finset.card_singleton, one_smul, hcard, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn0]; ring

/-- Root mean squared kernel discrepancy for $n \ge 1$ i.i.d. uniform nodes on $[0, 1]^d$. -/
theorem sqrt_integral_kernelDiscrepancySq_uniformCubeSeqMeasure {n : ℕ} (hn : 1 ≤ n)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    √(∫ ω, kernelDiscrepancySq K n (fun i : Fin n ↦ ω i.val) ∂uniformCubeSeqMeasure d) =
      (√(n : ℝ))⁻¹ * √((∫ x, K x x ∂uniformCubeMeasure d) -
        ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d) := by
  rw [integral_kernelDiscrepancySq_uniformCubeSeqMeasure hn hKcont,
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg n)), Real.sqrt_inv]

/-! ### 3. Shift-Invariant Kernel Filtering and Randomly Shifted Lattices -/

private lemma fract_sub_one_of_mem {u : ℝ} (h1 : 1 ≤ u) (h2 : u < 2) : Int.fract u = u - 1 := by
  have hf : ⌊u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [Int.fract, hf]; simp

private lemma fract_add_one_of_mem {u : ℝ} (h1 : -1 ≤ u) (h2 : u < 0) : Int.fract u = u + 1 := by
  have hf : ⌊u⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [Int.fract, hf]; simp [sub_neg_eq_add]

private lemma measurePreserving_Icc_fract_add_left (c : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ Int.fract (c + u))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [show (fun u : ℝ ↦ Int.fract (c + u)) = fun u ↦ Int.fract (u + Int.fract c) from
      funext fun u ↦ by rw [add_comm, Int.fract_add_fract],
    ← Measure.restrict_congr_set Ico_ae_eq_Icc]
  set r := Int.fract c
  have hr : r ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg c, Int.fract_lt_one c⟩
  have hf : Measurable fun u : ℝ ↦ Int.fract (u + r) := (measurable_id.add_const r).fract
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hA : ((fun u : ℝ ↦ Int.fract (u + r)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - r) =
      (· + r) ⁻¹' (s ∩ Set.Ico r 1) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hr.1], by linarith⟩] at h,
      by linarith, by linarith⟩,
      fun ⟨h, h1, h2⟩ ↦ ⟨by rwa [Int.fract_eq_self.mpr ⟨by linarith [hr.1], by linarith⟩],
        by linarith [hr.1], by linarith⟩⟩
  have hB : ((fun u : ℝ ↦ Int.fract (u + r)) ⁻¹' s) ∩ Set.Ico (1 - r) 1 =
      (· + (r - 1)) ⁻¹' (s ∩ Set.Ico 0 r) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨h, h1, h2⟩
    · rw [fract_sub_one_of_mem (by linarith) (by linarith [hr.2])] at h
      exact ⟨by convert h using 1; ring, by linarith, by linarith [hr.2]⟩
    · rw [fract_sub_one_of_mem (by linarith) (by linarith [hr.2])]
      exact ⟨by convert h using 1; ring, by linarith, by linarith [hr.2]⟩
  have hd1 : Disjoint (((fun u : ℝ ↦ Int.fract (u + r)) ⁻¹' s) ∩ Set.Ico (0 : ℝ) (1 - r))
      (((fun u : ℝ ↦ Int.fract (u + r)) ⁻¹' s) ∩ Set.Ico (1 - r) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  have hd2 : Disjoint (s ∩ Set.Ico 0 r) (s ∩ Set.Ico r 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h1.2.2 h2.2.1
  conv_lhs => rw [← Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hr.2.le) (by linarith [hr.1])]
  rw [Set.inter_union_distrib_left, measure_union hd1 ((hf hs).inter measurableSet_Ico), hA, hB,
    measure_preimage_add_right, measure_preimage_add_right, add_comm,
    ← measure_union hd2 (hs.inter measurableSet_Ico), ← Set.inter_union_distrib_left,
    Set.Ico_union_Ico_eq_Ico hr.1 hr.2.le]

private lemma measurePreserving_Icc_fract_neg :
    MeasurePreserving (fun u : ℝ ↦ Int.fract (-u))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hf : Measurable fun u : ℝ ↦ Int.fract (-u) := measurable_neg.fract
  refine ⟨hf, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf hs, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hEq : ((fun u : ℝ ↦ Int.fract (-u)) ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 =
      ((-1 : ℝ) * ·) ⁻¹' ((· + (1 : ℝ)) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1)) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h, h1, h2⟩
    · rw [fract_add_one_of_mem (by linarith) (by linarith)] at h
      exact ⟨by convert h using 1; ring, by linarith, by linarith⟩
    · rw [fract_add_one_of_mem (by linarith) (by linarith)]
      exact ⟨by convert h using 1; ring, by linarith, by linarith⟩
  rw [hEq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), measure_preimage_add_right]
  norm_num

private lemma measurePreserving_modOneAdd_left (c : Fin d → ℝ) :
    MeasurePreserving (fun t : Fin d → ℝ ↦ modOneAdd c t)
      (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  rw [show (fun t : Fin d → ℝ ↦ modOneAdd c t) = fun t j ↦ Int.fract (c j + t j) from
    funext fun t ↦ modOneAdd_def c t, uniformCubeMeasure_def]
  exact measurePreserving_pi _ _ fun j ↦ measurePreserving_Icc_fract_add_left (c j)

private lemma measurePreserving_modOneAdd_right (c : Fin d → ℝ) :
    MeasurePreserving (fun t : Fin d → ℝ ↦ modOneAdd t c)
      (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  simpa only [modOneAdd_comm] using measurePreserving_modOneAdd_left c

private lemma measurePreserving_modOneNeg :
    MeasurePreserving (fun t : Fin d → ℝ ↦ modOneNeg t)
      (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  rw [show (fun t : Fin d → ℝ ↦ modOneNeg t) = fun t j ↦ Int.fract (-t j) from
    funext fun t ↦ modOneNeg_def t, uniformCubeMeasure_def]
  exact measurePreserving_pi (fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun _ : Fin d ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) fun _ ↦ measurePreserving_Icc_fract_neg

private lemma measurePreserving_modOneSub_right (c : Fin d → ℝ) :
    MeasurePreserving (fun t : Fin d → ℝ ↦ modOneSub t c)
      (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  rw [show (fun t : Fin d → ℝ ↦ modOneSub t c) = fun t ↦ modOneAdd (modOneNeg c) t from
    funext fun t ↦ by rw [modOneSub_eq_modOneAdd_modOneNeg, modOneAdd_comm]]
  exact measurePreserving_modOneAdd_left (modOneNeg c)

private lemma measurePreserving_modOneSub_left (c : Fin d → ℝ) :
    MeasurePreserving (fun t : Fin d → ℝ ↦ modOneSub c t)
      (uniformCubeMeasure d) (uniformCubeMeasure d) := by
  rw [show (fun t : Fin d → ℝ ↦ modOneSub c t) = (fun u ↦ modOneAdd c u) ∘ modOneNeg from
    funext fun t ↦ modOneSub_eq_modOneAdd_modOneNeg c t]
  exact (measurePreserving_modOneAdd_left c).comp measurePreserving_modOneNeg

private lemma measurable_modOneVec : Measurable (modOneVec (d := d)) :=
  Measurable.of_eval fun j ↦ by simp_rw [modOneVec_apply]; exact (measurable_pi_apply j).fract

private lemma measurable_modOneAdd :
    Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ modOneAdd p.1 p.2 :=
  Measurable.of_eval fun j ↦ by
    simp_rw [modOneAdd_apply]
    exact (((measurable_pi_apply j).comp measurable_fst).add
      ((measurable_pi_apply j).comp measurable_snd)).fract

private lemma modOneVec_mem_Icc (x : Fin d → ℝ) : modOneVec x ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun j ↦ by rw [modOneVec_apply]; exact Int.fract_nonneg (x j),
   fun j ↦ by rw [modOneVec_apply]; exact (Int.fract_lt_one (x j)).le⟩

private lemma modOneAdd_mem_Icc (x y : Fin d → ℝ) : modOneAdd x y ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun j ↦ by rw [modOneAdd_apply]; exact Int.fract_nonneg (x j + y j),
   fun j ↦ by rw [modOneAdd_apply]; exact (Int.fract_lt_one (x j + y j)).le⟩

private lemma integrable_kernel_modOneAdd_pair
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (a b : Fin d → ℝ) :
    Integrable (fun Δ ↦ K (modOneAdd a Δ) (modOneAdd b Δ)) (uniformCubeMeasure d) :=
  integrable_kernel_comp hKcont
    ((measurable_modOneAdd.comp (measurable_const.prodMk measurable_id)).prodMk
      (measurable_modOneAdd.comp (measurable_const.prodMk measurable_id)))
    fun Δ ↦ ⟨modOneAdd_mem_Icc a Δ, modOneAdd_mem_Icc b Δ⟩

/-- Shift-filtered kernel $\widetilde{K}(\boldsymbol{x}) =
\int_{[0, 1]^d} K(\boldsymbol{x} + \boldsymbol{t} \bmod \boldsymbol{1}, \boldsymbol{t})\,
\mathrm{d}\boldsymbol{t}$. -/
noncomputable def filteredKernel (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ t, K (modOneAdd x t) t ∂uniformCubeMeasure d

theorem filteredKernel_def (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :
    filteredKernel K = fun x ↦ ∫ t, K (modOneAdd x t) t ∂uniformCubeMeasure d := by rfl

@[simp, grind =] theorem filteredKernel_apply (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : filteredKernel K x = ∫ t, K (modOneAdd x t) t ∂uniformCubeMeasure d := by rfl

/-- Shift-invariant reproducing kernel $K^{\mathrm{shift}}(\boldsymbol{t}, \boldsymbol{x}) =
\widetilde{K}(\boldsymbol{t} - \boldsymbol{x} \bmod \boldsymbol{1})$. -/
noncomputable def shiftInvariantKernel (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (t x : Fin d → ℝ) : ℝ := filteredKernel K (modOneSub t x)

theorem shiftInvariantKernel_def (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :
    shiftInvariantKernel K = fun t x ↦ filteredKernel K (modOneSub t x) := by rfl

@[simp, grind =] theorem shiftInvariantKernel_apply (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (t x : Fin d → ℝ) : shiftInvariantKernel K t x = filteredKernel K (modOneSub t x) := by rfl

/-- Shift invariance of `shiftInvariantKernel` under modulo-$1$ translation of both arguments. -/
theorem shiftInvariantKernel_shift (K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (t x Δ : Fin d → ℝ) :
    shiftInvariantKernel K (modOneAdd t Δ) (modOneAdd x Δ) = shiftInvariantKernel K t x := by
  rw [shiftInvariantKernel_apply, shiftInvariantKernel_apply, modOneSub_modOneAdd_right]

private lemma integrable_kernel_modOneAdd_self
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (a : Fin d → ℝ) :
    Integrable (fun u ↦ K (modOneAdd a u) u) (uniformCubeMeasure d) := by
  refine (integrable_kernel_comp hKcont
    ((measurable_modOneAdd.comp (measurable_const.prodMk measurable_id)).prodMk
      measurable_modOneVec)
    fun u ↦ ⟨modOneAdd_mem_Icc a u, modOneVec_mem_Icc u⟩).congr ?_
  filter_upwards [ae_mem_unitCube_uniformCubeMeasure d] with u hu
  dsimp only [Function.comp_apply, id_eq]; rw [modOneVec_eq_self hu]

/-- Integral representation of `shiftInvariantKernel` as the shift-averaged kernel. -/
theorem shiftInvariantKernel_eq_integral
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (t x : Fin d → ℝ) :
    shiftInvariantKernel K t x =
      ∫ Δ, K (modOneAdd t Δ) (modOneAdd x Δ) ∂uniformCubeMeasure d := by
  rw [shiftInvariantKernel_apply, filteredKernel_apply,
    ← integral_comp_mp (measurePreserving_modOneAdd_left x)
      (integrable_kernel_modOneAdd_self hKcont (modOneSub t x)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Δ ↦ ?_); dsimp only
  rw [← modOneAdd_assoc, modOneAdd_modOneSub_cancel, modOneAdd_modOneVec_left]

/-- Symmetry of `shiftInvariantKernel K` whenever $K$ is symmetric on $[0, 1)^d$. -/
theorem shiftInvariantKernel_symm
    (hKsymm : ∀ t ∈ MeasureTheory.unitCube d, ∀ x ∈ MeasureTheory.unitCube d, K t x = K x t)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (t x : Fin d → ℝ) :
    shiftInvariantKernel K t x = shiftInvariantKernel K x t := by
  rw [shiftInvariantKernel_eq_integral hKcont t x, shiftInvariantKernel_eq_integral hKcont x t]
  exact integral_congr_ae (Filter.Eventually.of_forall fun Δ ↦
    hKsymm _ (modOneAdd_mem_unitCube t Δ) _ (modOneAdd_mem_unitCube x Δ))

/-- Shift-averaging preserves positive semidefiniteness of kernels. -/
theorem posSemidef_shiftInvariantKernel (hk : Matrix.PosSemidef K)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    Matrix.PosSemidef (shiftInvariantKernel K) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext t x; exact shiftInvariantKernel_symm (fun a _ b _ ↦ hk.isHermitian.apply b a) hKcont x t
  · have hsum : (v.sum fun t vt ↦ v.sum fun x vx ↦ star vt * shiftInvariantKernel K t x * vx) =
        ∫ Δ, (v.sum fun t vt ↦ v.sum fun x vx ↦
          star vt * K (modOneAdd t Δ) (modOneAdd x Δ) * vx) ∂uniformCubeMeasure d := by
      simp only [Finsupp.sum, star_trivial]
      rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun x _ ↦
        ((integrable_kernel_modOneAdd_pair hKcont t x).const_mul (v t)).mul_const (v x)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_finsetSum _ fun x _ ↦
        ((integrable_kernel_modOneAdd_pair hKcont t x).const_mul (v t)).mul_const (v x)]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [integral_mul_const, integral_const_mul, shiftInvariantKernel_eq_integral hKcont t x]
    rw [hsum]; exact integral_nonneg fun Δ ↦ (hk.submatrix fun u ↦ modOneAdd u Δ).2 v

/-- Shift-averaging preserves strict positive definiteness on the unit cube $[0, 1)^d$. -/
theorem isStrictlyPosDefKernel_shiftInvariantKernel
    (hK : IsStrictlyPosDefKernel (MeasureTheory.unitCube d) K)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    IsStrictlyPosDefKernel (MeasureTheory.unitCube d) (shiftInvariantKernel K) := by
  refine ⟨fun t _ x _ ↦ shiftInvariantKernel_symm hK.1 hKcont t x, fun n x hx_mem hx_inj c hc ↦ ?_⟩
  have hint : ∀ i j : Fin n,
      Integrable (fun Δ ↦ c i * K (modOneAdd (x i) Δ) (modOneAdd (x j) Δ) * c j)
        (uniformCubeMeasure d) := fun i j ↦
    ((integrable_kernel_modOneAdd_pair hKcont (x i) (x j)).const_mul (c i)).mul_const (c j)
  let F : (Fin d → ℝ) → ℝ := fun Δ ↦
    ∑ i : Fin n, ∑ j : Fin n, c i * K (modOneAdd (x i) Δ) (modOneAdd (x j) Δ) * c j
  have hF_int : Integrable F (uniformCubeMeasure d) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
  have hF_eq : (∑ i : Fin n, ∑ j : Fin n, c i * shiftInvariantKernel K (x i) (x j) * c j) =
      ∫ Δ, F Δ ∂uniformCubeMeasure d := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_mul_const, integral_const_mul, shiftInvariantKernel_eq_integral hKcont]
  have hF_pos : ∀ Δ, 0 < F Δ := fun Δ ↦ by
    refine hK.2 n (fun i ↦ modOneAdd (x i) Δ) (fun i ↦ modOneAdd_mem_unitCube (x i) Δ) ?_ c hc
    intro i j hij; dsimp only at hij
    have hvec : modOneVec (x i) = modOneVec (x j) := by
      rw [← modOneSub_modOneAdd_cancel (x i) Δ, ← modOneSub_modOneAdd_cancel (x j) Δ, hij]
    rw [modOneVec_eq_self (hx_mem i), modOneVec_eq_self (hx_mem j)] at hvec; exact hx_inj hvec
  have hsupp : Function.support F = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun Δ ↦ (hF_pos Δ).ne'
  rw [hF_eq, integral_pos_iff_support_of_nonneg (fun Δ ↦ (hF_pos Δ).le) hF_int, hsupp, measure_univ]
  exact zero_lt_one

private lemma integrable_kernel_modOneAdd_prod
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ K (modOneAdd p.1 p.2) p.2)
      ((uniformCubeMeasure d).prod (uniformCubeMeasure d)) := by
  refine (integrable_kernel_comp hKcont
    (measurable_modOneAdd.prodMk (measurable_modOneVec.comp measurable_snd))
    fun p ↦ ⟨modOneAdd_mem_Icc p.1 p.2, modOneVec_mem_Icc p.2⟩).congr ?_
  filter_upwards [MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_mem_unitCube_uniformCubeMeasure d)] with p hp
  dsimp only [Function.comp_apply]; rw [modOneVec_eq_self hp]

/-- The integral of the filtered kernel $\widetilde{K}$ over $[0, 1]^d$ equals the double integral
of $K$ over $[0, 1]^d \times [0, 1]^d$. -/
theorem integral_filteredKernel_eq
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    ∫ x, filteredKernel K x ∂uniformCubeMeasure d =
      ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d := by
  calc
    ∫ x, filteredKernel K x ∂uniformCubeMeasure d
      = ∫ t, ∫ x, K (modOneAdd x t) t ∂uniformCubeMeasure d ∂uniformCubeMeasure d :=
        integral_integral_swap (integrable_kernel_modOneAdd_prod hKcont)
    _ = ∫ t, ∫ u, K u t ∂uniformCubeMeasure d ∂uniformCubeMeasure d := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_Icc_uniformCubeMeasure d] with t ht
        exact integral_comp_mp (measurePreserving_modOneAdd_right t) (by
          rw [uniformCubeMeasure_eq_restrict_Icc]
          exact (hKcont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun _ hu ↦ ⟨hu, ht⟩).aestronglyMeasurable measurableSet_Icc)
    _ = ∫ u, ∫ t, K u t ∂uniformCubeMeasure d ∂uniformCubeMeasure d :=
        (integral_integral_swap (integrable_uncurry_cube hKcont)).symm

/-- Squared discrepancy of a node set $P$ under `shiftInvariantKernel K`. -/
theorem kernelDiscrepancySq_shiftInvariantKernel {n : ℕ} (hn : 1 ≤ n)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (P : Fin n → Fin d → ℝ) :
    kernelDiscrepancySq (shiftInvariantKernel K) n P =
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, ∑ j : Fin n, filteredKernel K (modOneSub (P i) (P j))) -
        ∫ x, filteredKernel K x ∂uniformCubeMeasure d := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hf_ae := (integrable_kernel_modOneAdd_prod hKcont).integral_prod_left.aestronglyMeasurable
  have hL : ∀ x, (∫ t, shiftInvariantKernel K t x ∂uniformCubeMeasure d) =
      ∫ u, filteredKernel K u ∂uniformCubeMeasure d :=
    fun x ↦ integral_comp_mp (measurePreserving_modOneSub_right x) hf_ae
  have hR : ∀ t, (∫ x, shiftInvariantKernel K t x ∂uniformCubeMeasure d) =
      ∫ u, filteredKernel K u ∂uniformCubeMeasure d :=
    fun t ↦ integral_comp_mp (measurePreserving_modOneSub_left t) hf_ae
  rw [kernelDiscrepancySq_def]
  simp_rw [hR, hL, shiftInvariantKernel_apply, integral_const, probReal_univ, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]; ring

/-- Mean squared discrepancy of a randomly shifted point set expressed via `filteredKernel K`. -/
theorem integral_kernelDiscrepancySq_modOneAdd {n : ℕ} (hn : 1 ≤ n)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (P : Fin n → Fin d → ℝ) :
    ∫ Δ, kernelDiscrepancySq K n (fun i ↦ modOneAdd (P i) Δ) ∂uniformCubeMeasure d =
      (1 / (n : ℝ) ^ 2) * (∑ i : Fin n, ∑ j : Fin n, filteredKernel K (modOneSub (P i) (P j))) -
        ∫ x, filteredKernel K x ∂uniformCubeMeasure d := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hprod := integrable_uncurry_cube hKcont
  have hmarg : Integrable (fun x ↦ ∫ t, K t x ∂uniformCubeMeasure d) (uniformCubeMeasure d) :=
    hprod.integral_prod_right
  rw [integral_kernelDiscrepancySq_eq
    (fun i ↦ (measurePreserving_modOneAdd_left (P i)).integrable_comp_of_integrable hmarg)
    (fun i j ↦ integrable_kernel_modOneAdd_pair hKcont (P i) (P j))]
  have h2v : ∀ i : Fin n,
      (∫ Δ, ∫ t, K t (modOneAdd (P i) Δ) ∂uniformCubeMeasure d ∂uniformCubeMeasure d) =
        ∫ t, ∫ x, K t x ∂uniformCubeMeasure d ∂uniformCubeMeasure d := fun i ↦
    (integral_comp_mp (measurePreserving_modOneAdd_left (P i))
      hmarg.aestronglyMeasurable).trans (integral_integral_swap hprod).symm
  have h3v : ∀ i j : Fin n,
      (∫ Δ, K (modOneAdd (P i) Δ) (modOneAdd (P j) Δ) ∂uniformCubeMeasure d) =
        filteredKernel K (modOneSub (P i) (P j)) := fun i j ↦ by
    rw [← shiftInvariantKernel_eq_integral hKcont, shiftInvariantKernel_apply]
  simp_rw [h2v, h3v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_filteredKernel_eq hKcont]
  field_simp [hn0]; ring

/-- Mean squared discrepancy of a randomly shifted point set equals the deterministic squared
discrepancy of the unshifted point set under `shiftInvariantKernel K`. -/
theorem integral_kernelDiscrepancySq_modOneAdd_eq_shiftInvariant {n : ℕ} (hn : 1 ≤ n)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) (P : Fin n → Fin d → ℝ) :
    ∫ Δ, kernelDiscrepancySq K n (fun i ↦ modOneAdd (P i) Δ) ∂uniformCubeMeasure d =
      kernelDiscrepancySq (shiftInvariantKernel K) n P := by
  rw [integral_kernelDiscrepancySq_modOneAdd hn hKcont P,
    kernelDiscrepancySq_shiftInvariantKernel hn hKcont P]

private lemma sum_latticeNode_sub {n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) (g : (Fin d → ℝ) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, g (modOneSub (latticeNode n h i.val) (latticeNode n h j.val))) =
      (n : ℝ) * ∑ i : Fin n, g (latticeNode n h i.val) := by
  have hn_pos : 0 < n := by omega
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ i : Fin n, g (modOneSub (latticeNode n h i.val) (latticeNode n h j.val))) =
        ∑ k : Fin n, g (latticeNode n h k.val) := fun j ↦ by
    let e : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨(i.val + n - j.val) % n, Nat.mod_lt _ hn_pos⟩
        invFun := fun k ↦ ⟨(k.val + j.val) % n, Nat.mod_lt _ hn_pos⟩
        left_inv := fun i ↦ Fin.ext <| by
          dsimp only; rw [Nat.mod_add_mod, show i.val + n - j.val + j.val = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun k ↦ Fin.ext <| by
          dsimp only; by_cases hlt : k.val + j.val < n
          · rw [Nat.mod_eq_of_lt hlt, show k.val + j.val + n - j.val = k.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have hmod : (k.val + j.val) % n = k.val + j.val - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod, show k.val + j.val - n + n - j.val = k.val by omega,
              Nat.mod_eq_of_lt k.isLt] }
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [latticeNode_sub hn h i.val j.val, Nat.mod_eq_of_lt j.isLt]; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Rank-$1$ lattice single-sum collapse for the shift-invariant kernel discrepancy. -/
theorem kernelDiscrepancySq_shiftInvariantKernel_lattice {n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    kernelDiscrepancySq (shiftInvariantKernel K) n (fun i : Fin n ↦ latticeNode n h i.val) =
      (1 / (n : ℝ)) * (∑ i : Fin n, filteredKernel K (latticeNode n h i.val)) -
        ∫ x, filteredKernel K x ∂uniformCubeMeasure d := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [kernelDiscrepancySq_shiftInvariantKernel hn hKcont, sum_latticeNode_sub hn h]
  field_simp [hn0]

/-- Mean squared discrepancy of a randomly shifted rank-$1$ lattice collapses to a single sum over
the $n$ lattice nodes. -/
theorem integral_kernelDiscrepancySq_shiftedLattice {n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    ∫ Δ, kernelDiscrepancySq K n (fun i : Fin n ↦ modOneAdd (latticeNode n h i.val) Δ)
        ∂uniformCubeMeasure d =
      (1 / (n : ℝ)) * (∑ i : Fin n, filteredKernel K (latticeNode n h i.val)) -
        ∫ x, filteredKernel K x ∂uniformCubeMeasure d := by
  rw [integral_kernelDiscrepancySq_modOneAdd_eq_shiftInvariant hn hKcont,
    kernelDiscrepancySq_shiftInvariantKernel_lattice hn h hKcont]

/-- Equivalence between the mean squared discrepancy of a randomly shifted rank-$1$ lattice under
$K$ and the deterministic squared discrepancy of the unshifted lattice under
`shiftInvariantKernel K`. -/
theorem integral_kernelDiscrepancySq_shiftedLattice_eq_shiftInvariant {n : ℕ} (hn : 1 ≤ n)
    (h : Fin d → ℤ) (hKcont : ContinuousOn (Function.uncurry K)
      (Set.Icc (0 : Fin d → ℝ) 1 ×ˢ Set.Icc (0 : Fin d → ℝ) 1)) :
    ∫ Δ, kernelDiscrepancySq K n (fun i : Fin n ↦ modOneAdd (latticeNode n h i.val) Δ)
        ∂uniformCubeMeasure d =
      kernelDiscrepancySq (shiftInvariantKernel K) n (fun i : Fin n ↦ latticeNode n h i.val) :=
  integral_kernelDiscrepancySq_modOneAdd_eq_shiftInvariant hn hKcont _

end KernelFormulas

/-! ### 4. Randomized Error (`RERR`) and Comparison with RMS Discrepancy -/

section RandomizedError

variable {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω)

/-- Root mean squared error $\mathrm{RMSE}(\hat{\mu}_n(f)) =
\sqrt{\mathbb{E}[(\mu - \hat{\mu}_n(f))^2]}$ of a randomized $n$-node cubature rule `X`. -/
noncomputable def cubatureRMSE {d : ℕ} (n : ℕ) (X : Ω → Fin n → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (trueMean : ℝ) : ℝ :=
  √(∫ ω, (trueMean - (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) ^ 2 ∂μΩ)

theorem cubatureRMSE_def {d : ℕ} (n : ℕ) (X : Ω → Fin n → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (trueMean : ℝ) :
    cubatureRMSE μΩ n X f trueMean =
      √(∫ ω, (trueMean - (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) ^ 2 ∂μΩ) := by rfl

theorem cubatureRMSE_nonneg {d : ℕ} (n : ℕ) (X : Ω → Fin n → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (trueMean : ℝ) : 0 ≤ cubatureRMSE μΩ n X f trueMean :=
  Real.sqrt_nonneg _

variable {d n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (Fin d → ℝ) ℝ]

/-- Worst-case randomized error $\mathrm{RERR}(\{\boldsymbol{X}_i\}_{i=0}^{n-1}, K) =
\sup_{\mathrm{variation}(f, K) \le 1} \mathrm{RMSE}(\hat{\mu}_n(f))$ in a real RKHS. -/
noncomputable def randomizedWorstCaseError (hμ oneH : H) (X : Ω → Fin n → Fin d → ℝ) : ℝ :=
  sSup ((fun f : H ↦ cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ) '' {f : H | rkhsVariation oneH f ≤ 1})

theorem randomizedWorstCaseError_def (hμ oneH : H) (X : Ω → Fin n → Fin d → ℝ) :
    randomizedWorstCaseError μΩ hμ oneH X =
      sSup ((fun f : H ↦ cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ) ''
        {f : H | rkhsVariation oneH f ≤ 1}) := by rfl

theorem randomizedWorstCaseError_nonneg (hμ oneH : H) (X : Ω → Fin n → Fin d → ℝ) :
    0 ≤ randomizedWorstCaseError μΩ hμ oneH X :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ cubatureRMSE_nonneg ..

private lemma cubatureRMSE_le_rms_discrepancy_mul_variation (hn : 1 ≤ n) {hμ oneH : H}
    (hone : ∀ x, oneH x = 1) (hμ_one : ⟪oneH, hμ⟫_ℝ = 1) {X : Ω → Fin n → Fin d → ℝ}
    (hInt : Integrable (fun ω ↦ rkhsDiscrepancy hμ (X ω) ^ 2) μΩ) (f : H) :
    cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ ≤
      √(∫ ω, rkhsDiscrepancy hμ (X ω) ^ 2 ∂μΩ) * rkhsVariation oneH f := by
  let g : Ω → ℝ := fun ω ↦ (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) ^ 2
  have hle : (∫ ω, g ω ∂μΩ) ≤
      (∫ ω, rkhsDiscrepancy hμ (X ω) ^ 2 ∂μΩ) * rkhsVariation oneH f ^ 2 := by
    by_cases hg : Integrable g μΩ
    · rw [← integral_mul_const]
      refine integral_mono hg (hInt.mul_const _) fun ω ↦ ?_
      simpa only [g, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_rkhsCubatureError_le_discrepancy_mul_variation hn hone hμ_one (X ω) f) 2
    · rw [integral_undef hg]; exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  calc
    cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ
      ≤ √((∫ ω, rkhsDiscrepancy hμ (X ω) ^ 2 ∂μΩ) * rkhsVariation oneH f ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = √(∫ ω, rkhsDiscrepancy hμ (X ω) ^ 2 ∂μΩ) * rkhsVariation oneH f := by
        rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sqrt_sq (rkhsVariation_nonneg oneH f)]

/-- Comparison between randomized worst-case error and root mean squared RKHS discrepancy. -/
theorem randomizedWorstCaseError_le_rms_discrepancy (hn : 1 ≤ n) {hμ oneH : H}
    (hone : ∀ x, oneH x = 1) (hμ_one : ⟪oneH, hμ⟫_ℝ = 1) {X : Ω → Fin n → Fin d → ℝ}
    (hInt : Integrable (fun ω ↦ rkhsDiscrepancy hμ (X ω) ^ 2) μΩ) :
    randomizedWorstCaseError μΩ hμ oneH X ≤ √(∫ ω, rkhsDiscrepancy hμ (X ω) ^ 2 ∂μΩ) := by
  have hne : ((fun f : H ↦ cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ) ''
      {f : H | rkhsVariation oneH f ≤ 1}).Nonempty :=
    ⟨cubatureRMSE μΩ n X ⇑(0 : H) ⟪(0 : H), hμ⟫_ℝ, 0,
      by simpa [zero_smul] using (rkhsVariation_smul_oneH oneH 0).le.trans zero_le_one, rfl⟩
  refine csSup_le hne ?_; rintro _ ⟨f, hf, rfl⟩
  exact (cubatureRMSE_le_rms_discrepancy_mul_variation μΩ hn hone hμ_one hInt f).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hf)

/-- Randomized cubature error bound:
$\mathrm{RMSE}(\hat{\mu}_n(f)) \le \mathrm{RERR}(\{\boldsymbol{X}_i\}_{i=0}^{n-1}, K) \cdot
\mathrm{variation}(f, K)$. -/
theorem cubatureRMSE_le_rerr_mul_variation (hn : 1 ≤ n) {hμ oneH : H}
    (hone : ∀ x, oneH x = 1) (hμ_one : ⟪oneH, hμ⟫_ℝ = 1) {X : Ω → Fin n → Fin d → ℝ}
    (hInt : Integrable (fun ω ↦ rkhsDiscrepancy hμ (X ω) ^ 2) μΩ) (f : H) :
    cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ ≤
      randomizedWorstCaseError μΩ hμ oneH X * rkhsVariation oneH f := by
  have hone_ne : oneH ≠ 0 := fun h ↦ by
    have h0 := hone 0; rw [h, RKHS.coe_zero, Pi.zero_apply] at h0; norm_num at h0
  rcases eq_or_lt_of_le (rkhsVariation_nonneg oneH f) with hv0 | hvpos
  · obtain ⟨c, rfl⟩ := (rkhsVariation_eq_zero_iff hone_ne f).mp hv0.symm
    have hfun : (fun ω ↦
        (⟪c • oneH, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, (⇑(c • oneH)) (X ω i)) ^ 2) = fun _ ↦ 0 :=
      funext fun ω ↦ by
        rw [← rkhsCubatureErrorCLM_apply hμ (X ω) (c • oneH),
          rkhsCubatureError_const_eq_zero hn hone hμ_one (X ω) c]; ring
    rw [cubatureRMSE_def, hfun, integral_zero, Real.sqrt_zero, ← hv0, mul_zero]
  · let v := rkhsVariation oneH f; let g : H := v⁻¹ • f
    have hg_var : rkhsVariation oneH g ≤ 1 := by
      rw [rkhsVariation_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
    have hbdd : BddAbove ((fun u : H ↦ cubatureRMSE μΩ n X u ⟪u, hμ⟫_ℝ) ''
        {u : H | rkhsVariation oneH u ≤ 1}) :=
      ⟨√(∫ ω, rkhsDiscrepancy hμ (X ω) ^ 2 ∂μΩ), by
        rintro _ ⟨u, hu, rfl⟩
        exact (cubatureRMSE_le_rms_discrepancy_mul_variation μΩ hn hone hμ_one hInt u).trans
          (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu)⟩
    have hle : cubatureRMSE μΩ n X g ⟪g, hμ⟫_ℝ ≤ randomizedWorstCaseError μΩ hμ oneH X :=
      le_csSup hbdd ⟨g, hg_var, rfl⟩
    have hscale : cubatureRMSE μΩ n X g ⟪g, hμ⟫_ℝ = v⁻¹ * cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ := by
      rw [cubatureRMSE_def, cubatureRMSE_def]
      have hsq : (fun ω ↦ (⟪g, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, g (X ω i)) ^ 2) =
          fun ω ↦ (v⁻¹) ^ 2 * (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) ^ 2 :=
        funext fun ω ↦ by
          have hlin : ⟪g, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, g (X ω i) =
              v⁻¹ * (⟪f, hμ⟫_ℝ - (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) := by
            simp only [g, real_inner_smul_left, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum]; ring
          rw [hlin, mul_pow]
      rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hvpos).le]
    rw [hscale] at hle
    calc
      cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ
        = v * (v⁻¹ * cubatureRMSE μΩ n X f ⟪f, hμ⟫_ℝ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul]
      _ ≤ v * randomizedWorstCaseError μΩ hμ oneH X := mul_le_mul_of_nonneg_left hle hvpos.le
      _ = randomizedWorstCaseError μΩ hμ oneH X * rkhsVariation oneH f := mul_comm _ _

/-- For an unbiased square-integrable randomized cubature estimator, the root mean squared error
equals its standard deviation $\sqrt{\mathrm{Var}(\hat{\mu}_n(f))}$. -/
theorem cubatureRMSE_eq_sqrt_variance_of_unbiased [IsProbabilityMeasure μΩ]
    (X : Ω → Fin n → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (trueMean : ℝ)
    (hmem : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) 2 μΩ)
    (hunbiased : ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i) ∂μΩ = trueMean) :
    cubatureRMSE μΩ n X f trueMean =
      √(variance (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)) μΩ) := by
  let Y : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (X ω i)
  have hmse : cubatureRMSE μΩ n X f trueMean = √(meanSquaredError Y trueMean μΩ) := by
    rw [cubatureRMSE_def, meanSquaredError_apply]
    exact congrArg Real.sqrt (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  rw [hmse, meanSquaredError_eq_variance_add_estimatorBias_sq hmem trueMean,
    estimatorBias_apply, hunbiased, sub_self, sq, mul_zero, add_zero]

end RandomizedError

/-- For $n \ge 1$ i.i.d. uniform nodes on $[0, 1]^d$ and $f \in L^2(\mathcal{U}[0, 1]^d)$,
`cubatureRMSE` equals $\sqrt{\mathrm{Var}(f(\boldsymbol{X}))} / \sqrt{n}$. -/
theorem cubatureRMSE_uniformCubeSeqMeasure_eq_std_div_sqrt {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d)) :
    cubatureRMSE (uniformCubeSeqMeasure d) n (fun ω i ↦ ω i.val) f
        (∫ x, f x ∂uniformCubeMeasure d) =
      √(variance f (uniformCubeMeasure d)) / √(n : ℝ) := by
  rw [← sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure hn hf,
    cubatureRMSE_def, meanSquaredError_apply]
  refine congrArg Real.sqrt (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only; rw [cubatureMean_apply, ← Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) n]; ring

end Papers.arxiv_2502_03644
