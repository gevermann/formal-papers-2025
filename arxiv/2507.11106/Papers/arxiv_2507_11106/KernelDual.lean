module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Inmaculada Espejo, Raúl
   Páez, Antonio M. Rodríguez-Chía, "A Mathematical Optimization Approach to Multisphere
   Support Vector Data Description", arXiv:2507.11106, https://arxiv.org/abs/2507.11106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11106.Dual
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Canonical Kolmogorov RKHS Bridge for Kernelized MSVDD (`arXiv:2507.11106`, Section 3.1)

This module bridges the kernelized dual MSVDD formulation $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ and
classical dual SVDD formulation $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$ directly to the canonical
Kolmogorov / Aronszajn reproducing kernel Hilbert space `hK.KolmogorovSpace` and canonical feature
map `hK.kolmogorovFeature : X → hK.KolmogorovSpace` for any positive semidefinite kernel
`hK : Matrix.PosSemidef K` (`K : X → X → ℝ`), eliminating any external Hilbert space or feature-map
assumption.

## Main declarations

- `Papers.«arxiv-2507.11106».norm_sub_weightedSum_sq_eq_kernelQuadForm_of_posSemidef`,
  `Papers.«arxiv-2507.11106».kernelQuadForm_nonneg_of_posSemidef`: canonical Kolmogorov RKHS
  representation and nonnegativity of the kernel quadratic form `kernelQuadForm K x α y`.
- `Papers.«arxiv-2507.11106».kernel_msvdd_dual_equivalence_of_posSemidef`: Theorem 3.1 for any
  positive semidefinite kernel `hK : Matrix.PosSemidef K` at the sign-corrected big-$M$ constant
  `kernelBigM K C x`, giving explicit primal-to-dual and dual-to-primal optimal solution
  constructions in `hK.KolmogorovSpace` as well as existence equivalence.
- `Papers.«arxiv-2507.11106».kernelMsvddDecisionRule_eq_kolmogorov` and
  `kernelMsvddDecisionRule_eq_regular_iff_mem_iUnion_closedBall_of_posSemidef`:
  Remark 3.2 identifying the kernelized dual decision rule with the primal feature-space decision
  rule and closed-ball union in `hK.KolmogorovSpace`.
- `Papers.«arxiv-2507.11106».single_sphere_kernel_msvdd_equiv_classical_dual_of_posSemidef`,
  `Papers.«arxiv-2507.11106».exists_isKernelMSVDDOptimal_fin1_of_posSemidef`: Proposition 3.4 for
  any positive semidefinite kernel `hK : Matrix.PosSemidef K` and existence of single-sphere
  optimal solutions.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_11106

section KolmogorovRKHS

variable {X ι κ : Type*}

/-! ### Canonical Kolmogorov RKHS Representation and Quadratic Form -/

/-- Any kernel `K : X → X → ℝ` realized as inner products `K a b = ⟪Φ a, Φ b⟫_ℝ` in a real
inner product space `H` is positive semidefinite (`Matrix.PosSemidef K`). -/
theorem posSemidef_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : X → H} {K : X → X → ℝ} (hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ) :
    Matrix.PosSemidef K := by
  refine ⟨funext fun a ↦ funext fun b ↦ ?_, fun f ↦ ?_⟩
  · change star (K b a) = K a b
    simp [hK, real_inner_comm]
  have hid : (f.sum fun a xa ↦ f.sum fun b xb ↦ star xa * K a b * xb) =
      ‖f.sum fun a xa ↦ xa • Φ a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Finsupp.sum_inner]
    refine Finsupp.sum_congr fun a _ ↦ ?_
    rw [Finsupp.inner_sum]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, hK a b]
    simp only [star_trivial]
    ring
  rw [hid]
  exact sq_nonneg _

/-- A real symmetric kernel `K : X → X → ℝ` (`X : Type u`) is positive semidefinite if and only if
it is represented as `K a b = ⟪Φ a, Φ b⟫_ℝ` in some real inner product space `H : Type u` (witnessed
canonically by `hK.KolmogorovSpace` and `hK.kolmogorovFeature`). -/
theorem posSemidef_iff_exists_inner.{u} {X : Type u} (K : X → X → ℝ) :
    Matrix.PosSemidef K ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (Φ : X → H),
        ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ :=
  ⟨fun hK ↦ ⟨hK.KolmogorovSpace, inferInstance, inferInstance, hK.kolmogorovFeature,
      fun a b ↦ (hK.inner_kolmogorovFeature a b).symm⟩,
    fun ⟨_, _, _, _, hK⟩ ↦ posSemidef_of_inner hK⟩

/-- For any positive semidefinite kernel `hK : Matrix.PosSemidef K`, the kernel quadratic form
`kernelQuadForm K x α y` equals the squared norm of
`hK.kolmogorovFeature y - ∑ k : ι, α k • hK.kolmogorovFeature (x k)` in the canonical Kolmogorov
reproducing kernel Hilbert space `hK.KolmogorovSpace`. -/
theorem norm_sub_weightedSum_sq_eq_kernelQuadForm_of_posSemidef [Fintype ι]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (x : ι → X) (α : ι → ℝ) (y : X) :
    ‖hK.kolmogorovFeature y - ∑ k : ι, α k • hK.kolmogorovFeature (x k)‖ ^ 2 =
      kernelQuadForm K x α y :=
  norm_sub_weightedSum_sq_eq_kernelQuadForm
    (fun a b ↦ (hK.inner_kolmogorovFeature a b).symm) x α y

/-- For any positive semidefinite kernel `hK : Matrix.PosSemidef K`, the kernel quadratic form
`kernelQuadForm K x α y` is everywhere nonnegative. -/
theorem kernelQuadForm_nonneg_of_posSemidef [Fintype ι]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K) (x : ι → X) (α : ι → ℝ) (y : X) :
    0 ≤ kernelQuadForm K x α y := by
  rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm_of_posSemidef hK x α y]
  exact sq_nonneg _

/-! ### Theorem 3.1 for Positive Semidefinite Kernels via `KolmogorovSpace` -/

/-- Any feasible solution `(R, ξ, α, z)` of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ for a positive
semidefinite kernel `hK : Matrix.PosSemidef K` induces a feasible solution of
$\mathrm{(F^{\Phi}_{MSVDD})}$ in the canonical Kolmogorov space `hK.KolmogorovSpace` with feature
map `hK.kolmogorovFeature` and centers
`c j = ∑ i : ι, α i j • hK.kolmogorovFeature (x i)`. -/
theorem isFeatureMSVDDFeasible_kolmogorov_of_isKernelMSVDDFeasible [Fintype ι] [Fintype κ]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} {R : κ → ℝ} {ξ : ι → ℝ} {α : ι → κ → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsKernelMSVDDFeasible K x Δ C R ξ α z) :
    IsFeatureMSVDDFeasible hK.kolmogorovFeature x Δ C R
      (fun j : κ ↦ ∑ i : ι, α i j • hK.kolmogorovFeature (x i)) ξ z := by
  rcases hfeas with ⟨hξ, hzbin, hzsum, hdual, hαbox, hαsum⟩
  refine ⟨hξ, hzbin, hzsum, fun i j ↦ ?_, fun j ↦ ?_⟩
  · rw [norm_sub_weightedSum_sq_eq_kernelQuadForm_of_posSemidef hK]
    exact hdual i j
  · calc
      (1 : ℝ) = ∑ i : ι, α i j := (hαsum j).symm
      _ ≤ ∑ i : ι, C * z i j := Finset.sum_le_sum fun i _ ↦ (hαbox i j).2

/-- Optimal solution transfer from $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ to
$\mathrm{(F^{\Phi}_{MSVDD})}$ in `hK.KolmogorovSpace` at `Δ := kernelBigM K C x`. -/
theorem isFeatureMSVDDOptimal_kolmogorov_of_isKernelMSVDDOptimal [Fintype ι] [Fintype κ]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {ξ : ι → ℝ} {α : ι → κ → ℝ} {z : ι → κ → ℝ}
    (hopt : IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z) :
    IsFeatureMSVDDOptimal hK.kolmogorovFeature x (kernelBigM K C x) C R
      (fun j : κ ↦ ∑ i : ι, α i j • hK.kolmogorovFeature (x i)) ξ z :=
  isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal
    (fun a b ↦ (hK.inner_kolmogorovFeature a b).symm) hC hopt
    fun i _ hαj ↦ kernelQuadForm_le_kernelBigM K hC.le x hαj i

/-- Optimal solution transfer from $\mathrm{(F^{\Phi}_{MSVDD})}$ in `hK.KolmogorovSpace` to
$\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ at `Δ := kernelBigM K C x`, with explicit center
reconstruction `c j = ∑ i : ι, α i j • hK.kolmogorovFeature (x i)`. -/
theorem isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal_kolmogorov [Fintype ι] [Fintype κ]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {C : ℝ} (hC : 0 < C)
    {R : κ → ℝ} {c : κ → hK.KolmogorovSpace} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hopt : IsFeatureMSVDDOptimal hK.kolmogorovFeature x (kernelBigM K C x) C R c ξ z) :
    ∃ α : ι → κ → ℝ,
      (∀ j : κ, c j = ∑ i : ι, α i j • hK.kolmogorovFeature (x i)) ∧
      IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z :=
  isKernelMSVDDOptimal_of_isFeatureMSVDDOptimal
    (fun a b ↦ (hK.inner_kolmogorovFeature a b).symm) hC hopt
    fun i _ hαj ↦ kernelQuadForm_le_kernelBigM K hC.le x hαj i

/-- **Theorem 3.1 (canonical Kolmogorov RKHS equivalence)**: given only a positive semidefinite
kernel `K : X → X → ℝ` (`hK : Matrix.PosSemidef K`), sample `x : ι → X`, and regularization
parameter `C > 0` (`hC : 0 < C`), with sign-corrected big-$M$ constant `Δ := kernelBigM K C x`,
using the canonical Kolmogorov/Aronszajn RKHS `hK.KolmogorovSpace` and feature map
`hK.kolmogorovFeature`:
1. Every optimal solution `(R, c, ξ, z)` of $\mathrm{(F^{\Phi}_{MSVDD})}$ induces an optimal
   solution `(R, ξ, α, z)` of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ with identical `(R, ξ, z)` and
   objective value.
2. Every optimal solution `(R, ξ, α, z)` of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ induces an optimal
   solution `(R, c, ξ, z)` of $\mathrm{(F^{\Phi}_{MSVDD})}$ with centers
   `c j = ∑ i : ι, α i j • hK.kolmogorovFeature (x i)`.
3. $\mathrm{(F^{\Phi}_{MSVDD})}$ admits a global optimal solution if and only if
   $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ admits a global optimal solution. -/
theorem kernel_msvdd_dual_equivalence_of_posSemidef [Fintype ι] [Fintype κ]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {C : ℝ} (hC : 0 < C) :
    (∀ R c ξ z, IsFeatureMSVDDOptimal hK.kolmogorovFeature x (kernelBigM K C x) C R c ξ z →
      ∃ α : ι → κ → ℝ, IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z) ∧
    (∀ R ξ α z, IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z →
      IsFeatureMSVDDOptimal hK.kolmogorovFeature x (kernelBigM K C x) C R
        (fun j : κ ↦ ∑ i : ι, α i j • hK.kolmogorovFeature (x i)) ξ z) ∧
    ((∃ R c ξ z,
        IsFeatureMSVDDOptimal (κ := κ) hK.kolmogorovFeature x (kernelBigM K C x) C R c ξ z) ↔
      (∃ R ξ α z, IsKernelMSVDDOptimal (κ := κ) K x (kernelBigM K C x) C R ξ α z)) := by
  have hinner : ∀ a b : X, K a b = ⟪hK.kolmogorovFeature a, hK.kolmogorovFeature b⟫_ℝ :=
    fun a b ↦ (hK.inner_kolmogorovFeature a b).symm
  obtain ⟨h1, h2⟩ := feature_msvdd_dual_equivalence_kernelBigM (κ := κ) hinner (x := x) hC
  exact ⟨h1, h2, feature_msvdd_exists_optimal_iff_kernel_exists_optimal_kernelBigM hinner hC⟩

/-- Any global optimal solution of $\mathrm{(F^{\Phi}_{MSVDD})}$ in `hK.KolmogorovSpace` and any
global optimal solution of $\mathrm{(F^{\mathcal{K}}_{MSVDD})}$ at `Δ := kernelBigM K C x` attain
the exact same optimal objective value. -/
theorem msvddPrimalObj_eq_of_isFeatureMSVDDOptimal_kolmogorov [Fintype ι] [Fintype κ]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {C : ℝ} (hC : 0 < C)
    {R₁ : κ → ℝ} {c₁ : κ → hK.KolmogorovSpace} {ξ₁ : ι → ℝ} {z₁ : ι → κ → ℝ}
    (hopt₁ : IsFeatureMSVDDOptimal hK.kolmogorovFeature x (kernelBigM K C x) C R₁ c₁ ξ₁ z₁)
    {R₂ : κ → ℝ} {ξ₂ : ι → ℝ} {α₂ : ι → κ → ℝ} {z₂ : ι → κ → ℝ}
    (hopt₂ : IsKernelMSVDDOptimal K x (kernelBigM K C x) C R₂ ξ₂ α₂ z₂) :
    msvddPrimalObj C R₁ ξ₁ = msvddPrimalObj C R₂ ξ₂ :=
  msvddPrimalObj_eq_of_isFeatureMSVDDOptimal_of_isKernelMSVDDOptimal
    (fun a b ↦ (hK.inner_kolmogorovFeature a b).symm) hC
    (fun i _ hαj ↦ kernelQuadForm_le_kernelBigM K hC.le x hαj i) hopt₁ hopt₂

/-! ### Remark 3.2: Kernelized Decision Rule in `KolmogorovSpace` -/

/-- **Remark 3.2 (canonical RKHS decision rule)**: for any positive semidefinite kernel
`hK : Matrix.PosSemidef K`, the kernelized dual decision rule `kernelMsvddDecisionRule K x α R y`
agrees identically with the primal feature-space decision rule in `hK.KolmogorovSpace` under the
canonical feature map `hK.kolmogorovFeature` and centers
`c j = ∑ i : ι, α i j • hK.kolmogorovFeature (x i)`. -/
theorem kernelMsvddDecisionRule_eq_kolmogorov [Fintype ι]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : ι → X) (α : ι → κ → ℝ) (R : κ → ℝ) (y : X) :
    kernelMsvddDecisionRule K x α R y =
      msvddDecisionRule (fun j : κ ↦ ∑ i : ι, α i j • hK.kolmogorovFeature (x i)) R
        (hK.kolmogorovFeature y) :=
  kernelMsvddDecisionRule_eq_primal
    (fun a b ↦ (hK.inner_kolmogorovFeature a b).symm) x α R y

/-- Geometric ball-union characterization of `kernelMsvddDecisionRule` in `hK.KolmogorovSpace`
for nonnegative squared radii `∀ j : κ, 0 ≤ R j`. -/
theorem kernelMsvddDecisionRule_eq_regular_iff_mem_iUnion_closedBall_of_posSemidef [Fintype ι]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : ι → X) (α : ι → κ → ℝ) {R : κ → ℝ} (hR : ∀ j : κ, 0 ≤ R j) (y : X) :
    kernelMsvddDecisionRule K x α R y = DetectionLabel.regular ↔
      hK.kolmogorovFeature y ∈
        ⋃ j : κ, Metric.closedBall (∑ i : ι, α i j • hK.kolmogorovFeature (x i))
          (Real.sqrt (R j)) := by
  rw [kernelMsvddDecisionRule_eq_kolmogorov hK x α R y]
  exact msvddDecisionRule_eq_regular_iff_mem_iUnion_closedBall hR (hK.kolmogorovFeature y)

/-! ### Proposition 3.4: Single-Sphere Equivalence with Classical Dual SVDD -/

/-- **Proposition 3.4 (single-sphere equivalence with classical dual SVDD for PSD kernels)**:
for any positive semidefinite kernel `hK : Matrix.PosSemidef K` with `0 < C` and
`1 ≤ ∑ _i : ι, C * (1 : ℝ)`, the single-sphere formulation $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$
(`κ = Fin 1`) and Tax–Duin's classical dual SVDD problem $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$
attain the exact same optimal objective value via the canonical Kolmogorov RKHS realization
`hK.KolmogorovSpace` and `hK.kolmogorovFeature`. -/
theorem single_sphere_kernel_msvdd_equiv_classical_dual_of_posSemidef [Fintype ι]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {Δ : ι → ℝ} {C : ℝ} (hC : 0 < C) (hwC : 1 ≤ ∑ _i : ι, C * (1 : ℝ)) :
    (∀ (R : Fin 1 → ℝ) (ξ : ι → ℝ) (α : ι → Fin 1 → ℝ) (z : ι → Fin 1 → ℝ),
      IsKernelMSVDDOptimal K x Δ C R ξ α z →
        IsClassicalDualSVDDFeasible C (fun i ↦ α i 0) ∧
          (∀ α' : ι → ℝ, IsClassicalDualSVDDFeasible C α' →
            classicalDualSVDDObj K x α' ≤ msvddPrimalObj C R ξ) ∧
          (IsClassicalDualSVDDOptimal K x C (fun i ↦ α i 0) ↔
            classicalDualSVDDObj K x (fun i ↦ α i 0) = msvddPrimalObj C R ξ)) ∧
    (∀ αhat : ι → ℝ, IsClassicalDualSVDDOptimal K x C αhat →
      ∃ (Rhat : Fin 1 → ℝ) (ξhat : ι → ℝ),
        IsKernelMSVDDOptimal K x Δ C Rhat ξhat (fun i _ ↦ αhat i) (fun _ _ ↦ 1) ∧
          msvddPrimalObj C Rhat ξhat = classicalDualSVDDObj K x αhat ∧ 0 ≤ Rhat 0) :=
  single_sphere_kernel_msvdd_equiv_classical_dual (x := x) (Δ := Δ)
    (fun a b ↦ (hK.inner_kolmogorovFeature a b).symm) hC hwC

private lemma exists_isClassicalDualSVDDOptimal [Fintype ι]
    (K : X → X → ℝ) (x : ι → X) {C : ℝ} (hC : 0 < C) (hwC : 1 ≤ ∑ _i : ι, C * (1 : ℝ)) :
    ∃ αhat : ι → ℝ, IsClassicalDualSVDDOptimal K x C αhat := by
  let Y : Set (ι → ℝ) := {α : ι → ℝ | IsClassicalDualSVDDFeasible C α}
  have hY_ne : Y.Nonempty := by
    let S : ℝ := ∑ _i : ι, C
    have hSpos : 0 < S := zero_lt_one.trans_le (by simpa only [mul_one] using hwC)
    refine ⟨fun _ ↦ C / S, fun _ ↦ ⟨div_nonneg hC.le hSpos.le,
      div_le_self hC.le (by simpa only [mul_one] using hwC)⟩, ?_⟩
    rw [← Finset.sum_div, div_self hSpos.ne']
  have hY_comp : IsCompact Y := by
    have heq : Y = (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) C) ∩
        {α : ι → ℝ | ∑ k : ι, α k = 1} := by
      ext α
      simp only [Y, Set.mem_ofPred_eq, isClassicalDualSVDDFeasible_def, Set.mem_inter_iff,
        Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hcont : Continuous (fun α : ι → ℝ ↦ classicalDualSVDDObj K x α) := by
    simp only [classicalDualSVDDObj_def]
    fun_prop
  obtain ⟨αhat, hαhat_mem, hαhat_max⟩ := hY_comp.exists_isMaxOn hY_ne hcont.continuousOn
  exact ⟨αhat, hαhat_mem, fun α' hα' ↦ hαhat_max hα'⟩

/-- Unconditional attainment of global optima for single-sphere
$\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ and $\mathrm{(F_1^{\Phi}_{MSVDD})}$ in
`hK.KolmogorovSpace` for any positive semidefinite kernel `hK : Matrix.PosSemidef K` with
`0 < C` and `1 ≤ ∑ _i : ι, C * (1 : ℝ)`. -/
theorem exists_isKernelMSVDDOptimal_fin1_of_posSemidef [Fintype ι]
    {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {x : ι → X} {C : ℝ} (hC : 0 < C) (hwC : 1 ≤ ∑ _i : ι, C * (1 : ℝ)) :
    (∃ (R : Fin 1 → ℝ) (ξ : ι → ℝ) (α : ι → Fin 1 → ℝ) (z : ι → Fin 1 → ℝ),
      IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z) ∧
    (∃ (R : Fin 1 → ℝ) (c : Fin 1 → hK.KolmogorovSpace) (ξ : ι → ℝ) (z : ι → Fin 1 → ℝ),
      IsFeatureMSVDDOptimal hK.kolmogorovFeature x (kernelBigM K C x) C R c ξ z) := by
  obtain ⟨αhat, hαhat⟩ := exists_isClassicalDualSVDDOptimal K x hC hwC
  obtain ⟨Rhat, ξhat, hopt, _⟩ :=
    (single_sphere_kernel_msvdd_equiv_classical_dual_of_posSemidef hK
      (Δ := kernelBigM K C x) hC hwC).2 αhat hαhat
  exact ⟨⟨Rhat, ξhat, fun i _ ↦ αhat i, fun _ _ ↦ 1, hopt⟩,
    ⟨Rhat, _, ξhat, fun _ _ ↦ 1,
      (kernel_msvdd_dual_equivalence_of_posSemidef hK hC).2.1
        Rhat ξhat (fun i _ ↦ αhat i) (fun _ _ ↦ 1) hopt⟩⟩

end KolmogorovRKHS

end Papers.arxiv_2507_11106
