module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2512_04707.Projections
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-!
# Spectral Decomposition of Compact Octonionic Self-Adjoint Operators

This module formalizes Subsections 10.1 and 10.2 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms. Finite-rank spectral decomposition (Subsection 10.3) and finite-rank
counterexamples appear in `Papers.«arxiv-2512.04707».FiniteRankSpectral`.

## Main declarations

- `Papers.«arxiv-2512.04707».octEigenspace`: right eigenspace `{x : H | T x = x ◃ μ}`, identified
  with the real `Module.End` eigenspace for `μ = r • 1` (`octEigenspace_smul_one_eq`) and proved
  finite-dimensional over `ℝ` when `T` is compact and `r ≠ 0`.
- `Papers.«arxiv-2512.04707».IsStandardStrongEigenvalue`, `AllEigenvaluesStandardStrong`:
  Definition 10.1 standard strong eigenvalues and global spectral condition on `T`, proved
  equivalent to algebraic `octSpan` containment when `octEigenspace T (r • 1)` is
  finite-dimensional (`isStandardStrongEigenvalue_iff_octSpan_of_finiteDimensional`) and
  illustrated by `isStandardStrongEigenvalue_zero_closure_counterexample` for
  infinite-dimensional kernels.
- `Papers.«arxiv-2512.04707».hilbert_schmidt_spectral_decomp`: Theorem 10.2 octonionic
  Hilbert–Schmidt spectral decomposition producing a countable nonzero slice eigenbasis
  `vPos` (`T (vPos i) = lam i • vPos i`, `lam i ≠ 0`, `Tendsto lam cofinite (𝓝 0)`), a kernel
  slice family `vKer` (`T (vKer α) = 0`), a combined weak associative orthonormal basis
  `Sum.elim vPos vKer`, operator-norm convergence
  `HasSum (fun i ↦ lam i • sliceProj (vPos i) (hvPos_slice i)) T`, and pointwise convergence in
  `H`.
- `Papers.«arxiv-2512.04707».isStrongEigenpair_of_hasSum_sliceProj`: Remark 10.3 converse showing
  that any operator-norm series `∑ λ_i P_{z_i}` over an octonionically orthonormal slice family
  forces each `(z_i, λ_i • 1)` with `λ_i ≠ 0` to be a strong eigenpair of `T`.
- `Papers.«arxiv-2512.04707».allEigenvaluesStandardStrong_hermitianMat2Op`,
  `Papers.«arxiv-2512.04707».allEigenvaluesStandardStrong_sliceProj`: non-vacuity verifications on
  `EuclideanOctSpace 2` and `lp (fun _ : ℕ ↦ DivisionOctonionReal) 2`.

## Source correspondence (`arXiv:2512.04707v1`)

- Section 10 (`251103Oselfadjoint.tex:1794-1880`, `\label{sec:spectral}`):
  - Subsection 10.1 (`:1799-1814`): `octEigenspace`, `IsStandardStrongEigenvalue`,
    `AllEigenvaluesStandardStrong` (Definition 10.1 `\label{def:ssEngen}`).
  - Subsection 10.2 (`:1816-1880`): `hilbert_schmidt_spectral_decomp` (Theorem 10.2
    `\label{thm:hilbert-schmidt}`) and `isStrongEigenpair_of_hasSum_sliceProj` (Remark 10.3).
  - Subsection 10.4 (`:1913-1925`): orthogonality relation Eq. (10.1) in `Projections.lean`.

## Source discrepancies (`arXiv:2512.04707v1`)

- **Erratum #9a (`251103Oselfadjoint.tex:1810`, Definition 10.1)**: Requiring algebraic containment
  `E_λ(T) ⊆ octSpan z` fails at `λ = 0` when `ker T` is infinite-dimensional even for `T = 0` on
  `ℓ²(ℕ, 𝕆)` (`isStandardStrongEigenvalue_zero_closure_counterexample`), because finite right
  `𝕆`-linear combinations cannot realize infinite-support `ℓ²` sequences. Using the topological
  closure `(octSpan z).topologicalClosure` restores validity for arbitrary Hilbert `𝕆`-bimodules
  while agreeing with `octSpan z` on every finite-dimensional real eigenspace (`λ = r • 1`).
-/

public section

namespace Papers.arxiv_2512_04707

open Filter TauCeti
open scoped InnerProductSpace Topology

/-! ### Subsection 10.1: Octonionic Eigenspaces and Standard Strong Eigenvalues -/

section Eigenspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [OctBimodule H]

/-- Right octonionic eigenspace `E_μ(T) := {x : H | T x = x ◃ μ}` as a real `Submodule ℝ H`. -/
@[expose]
def octEigenspace (T : ContinuousRightParaLinearMap H H) (μ : DivisionOctonionReal) :
    Submodule ℝ H where
  carrier := {x : H | T x = x ◃ μ}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change T (x + y) = (x + y) ◃ μ
    rw [map_add, octSMulRight_add_left, hx, hy]
  smul_mem' r {x} hx := by
    change T (r • x) = (r • x) ◃ μ
    rw [map_smul, octSMulRight_smul_left, hx]

theorem octEigenspace_def (T : ContinuousRightParaLinearMap H H) (μ : DivisionOctonionReal) :
    (octEigenspace T μ : Set H) = {x : H | T x = x ◃ μ} := rfl

@[simp]
theorem mem_octEigenspace_iff {T : ContinuousRightParaLinearMap H H}
    {μ : DivisionOctonionReal} {x : H} :
    x ∈ octEigenspace T μ ↔ T x = x ◃ μ := Iff.rfl

/-- For a real octonion `μ = r • 1`, `octEigenspace T (r • 1)` coincides with the real linear
eigenspace `Module.End.eigenspace T.toContinuousLinearMap.toLinearMap r`. -/
theorem octEigenspace_smul_one_eq (T : ContinuousRightParaLinearMap H H) (r : ℝ) :
    octEigenspace T (r • (1 : DivisionOctonionReal)) =
      Module.End.eigenspace T.toContinuousLinearMap.toLinearMap r := by
  ext x
  rw [mem_octEigenspace_iff, Module.End.mem_eigenspace_iff, octSMulRight_smul_one]
  rfl

/-- `octEigenspace T 0` equals the kernel `LinearMap.ker (T : H →ₗ[ℝ] H)`. -/
theorem octEigenspace_zero_eq (T : ContinuousRightParaLinearMap H H) :
    octEigenspace T 0 = LinearMap.ker (T.toContinuousLinearMap : H →ₗ[ℝ] H) := by
  ext x
  simp [mem_octEigenspace_iff]

/-- Every nonzero slice paravector in `octEigenspace T μ` forms a strong eigenpair of `T`. -/
theorem isStrongEigenpair_of_mem_octEigenspace {H' : Type*} [NormedAddCommGroup H']
    [NormedSpace ℝ H'] [OctBimodule H'] {T : ContinuousRightParaLinearMap H' H'}
    {μ : DivisionOctonionReal} {z : H'} (hz_slice : z ∈ sliceCone H')
    (hz_mem : T z = z ◃ μ) (hz0 : z ≠ 0) :
    IsStrongEigenpair T z μ :=
  (isStrongEigenpair_iff).mpr ⟨hz_slice, hz0, hz_mem⟩

/-- When `T` is a compact operator on a complete space and `r ≠ 0`, `octEigenspace T (r • 1)` is
finite-dimensional over `ℝ`. -/
theorem finiteDimensional_octEigenspace_smul_one [CompleteSpace H]
    {T : ContinuousRightParaLinearMap H H}
    (hT : IsCompactOperator T.toContinuousLinearMap) {r : ℝ} (hr : r ≠ 0) :
    FiniteDimensional ℝ (octEigenspace T (r • (1 : DivisionOctonionReal))) := by
  rw [octEigenspace_smul_one_eq]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hT r hr

end Eigenspaces

section StandardStrongEigenvalues

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- Every octonionic eigenspace `octEigenspace T μ` is closed in `H`. -/
theorem isClosed_octEigenspace (T : ContinuousRightParaLinearMap H H) (μ : DivisionOctonionReal) :
    IsClosed (octEigenspace T μ : Set H) := by
  have hset : (octEigenspace T μ : Set H) = {x : H | T x = x ◃ μ} := rfl
  rw [hset]
  exact isClosed_eq T.toContinuousLinearMap.continuous (continuous_octSMulRight μ)

/-- Definition 10.1 (`251103Oselfadjoint.tex:1806-1812`, `\label{def:ssEngen}`):
a strong eigenvalue `μ` of `T` is a *standard strong eigenvalue* if there exists an octonionically
orthonormal subset `s ⊆ sliceCone H` of strong eigenvectors (`T z = z ◃ μ`) whose right
octonionic span `octSpan (Subtype.val : s → H)` has closure containing `octEigenspace T μ`. -/
def IsStandardStrongEigenvalue (T : ContinuousRightParaLinearMap H H)
    (μ : DivisionOctonionReal) : Prop :=
  IsStrongEigenvalue T μ ∧
    ∃ s : Set H,
      (∀ z ∈ s, z ∈ sliceCone H ∧ T z = z ◃ μ) ∧
      IsOctOrthonormal (Subtype.val : s → H) ∧
      octEigenspace T μ ≤ (octSpan (Subtype.val : s → H)).topologicalClosure

theorem isStandardStrongEigenvalue_def (T : ContinuousRightParaLinearMap H H)
    (μ : DivisionOctonionReal) :
    IsStandardStrongEigenvalue T μ ↔
      IsStrongEigenvalue T μ ∧
        ∃ s : Set H,
          (∀ z ∈ s, z ∈ sliceCone H ∧ T z = z ◃ μ) ∧
          IsOctOrthonormal (Subtype.val : s → H) ∧
          octEigenspace T μ ≤ (octSpan (Subtype.val : s → H)).topologicalClosure :=
  Iff.rfl

/-- Global Definition 10.1 hypothesis: every real eigenvalue of `T` is a standard strong
eigenvalue. -/
def AllEigenvaluesStandardStrong (T : ContinuousRightParaLinearMap H H) : Prop :=
  ∀ r : ℝ, Module.End.HasEigenvalue T.toContinuousLinearMap.toLinearMap r →
    IsStandardStrongEigenvalue T (r • (1 : DivisionOctonionReal))

theorem allEigenvaluesStandardStrong_def (T : ContinuousRightParaLinearMap H H) :
    AllEigenvaluesStandardStrong T ↔
      ∀ r : ℝ, Module.End.HasEigenvalue T.toContinuousLinearMap.toLinearMap r →
        IsStandardStrongEigenvalue T (r • (1 : DivisionOctonionReal)) :=
  Iff.rfl

/-- For a finite-dimensional real eigenspace `octEigenspace T (r • 1)` (such as any nonzero
eigenspace of a compact operator), Definition 10.1 with topological closure reduces to algebraic
containment `octEigenspace T (r • 1) ≤ octSpan (Subtype.val : s → H)` with finite `s`. -/
theorem isStandardStrongEigenvalue_iff_octSpan_of_finiteDimensional
    {T : ContinuousRightParaLinearMap H H} {r : ℝ}
    [FiniteDimensional ℝ (octEigenspace T (r • (1 : DivisionOctonionReal)))] :
    IsStandardStrongEigenvalue T (r • (1 : DivisionOctonionReal)) ↔
      IsStrongEigenvalue T (r • (1 : DivisionOctonionReal)) ∧
        ∃ s : Set H, s.Finite ∧
          (∀ z ∈ s, z ∈ sliceCone H ∧ T z = r • z) ∧
          IsOctOrthonormal (Subtype.val : s → H) ∧
          octEigenspace T (r • (1 : DivisionOctonionReal)) ≤
            octSpan (Subtype.val : s → H) := by
  constructor
  · rintro ⟨hEig, s, hs_mem, hs_orth, hle⟩
    refine ⟨hEig, ?_⟩
    have hli_s : LinearIndependent ℝ (Subtype.val : s → H) :=
      hs_orth.orthonormal_real.linearIndependent
    have hs_sub : ∀ z : s, (z : H) ∈ octEigenspace T (r • (1 : DivisionOctonionReal)) :=
      fun z ↦ (hs_mem z.1 z.2).2
    have hfin_s : Finite s := by
      let f : s → octEigenspace T (r • (1 : DivisionOctonionReal)) :=
        fun z ↦ ⟨z.1, hs_sub z⟩
      have hli_f : LinearIndependent ℝ f :=
        LinearIndependent.of_comp
          (octEigenspace T (r • (1 : DivisionOctonionReal))).subtype hli_s
      exact hli_f.finite
    have hs_fin : s.Finite := Set.finite_coe_iff.mp hfin_s
    have : Fintype s := hs_fin.fintype
    have : FiniteDimensional ℝ (octSpan (Subtype.val : s → H)) := by
      rw [octSpan_eq_span_octBasis]
      exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hclosed : IsClosed (octSpan (Subtype.val : s → H) : Set H) :=
      (octSpan (Subtype.val : s → H)).isClosed_of_finiteDimensional
    rw [hclosed.submodule_topologicalClosure_eq] at hle
    refine ⟨s, hs_fin, fun z hz ↦ ?_, hs_orth, hle⟩
    have hzm := hs_mem z hz
    rw [octSMulRight_smul_one] at hzm
    exact hzm
  · rintro ⟨hEig, s, _, hs_mem, hs_orth, hle⟩
    refine ⟨hEig, s, fun z hz ↦ ?_, hs_orth, hle.trans (Submodule.le_topologicalClosure _)⟩
    have hzm := hs_mem z hz
    rw [← octSMulRight_smul_one (M := H) r z] at hzm
    exact hzm

end StandardStrongEigenvalues

/-! ### Erratum #9a Counterexample: Infinite-Dimensional Kernel Requires Closure in Def 10.1 -/

section Erratum9a

/-- On `H = lp (fun _ : ℕ ↦ DivisionOctonionReal) 2` (`ℓ²(ℕ, 𝕆)`) with `T = 0`, the standard
basis `{lp.single 2 n 1}` satisfies the repaired Definition 10.1 at `λ = 0`, whereas the
infinite-support kernel vector `x = (1 / (n + 1)) • 1` satisfies `x ∈ octEigenspace 0 0` while
`x ∉ octSpan e` (even though `x ∈ (octSpan e).topologicalClosure`). -/
theorem isStandardStrongEigenvalue_zero_closure_counterexample :
    let H := lp (fun _ : ℕ ↦ DivisionOctonionReal) 2
    let e : ℕ → H := fun n ↦ lp.single 2 n (1 : DivisionOctonionReal)
    let x : H := ⟨fun n ↦ ((n + 1 : ℝ)⁻¹) • (1 : DivisionOctonionReal), by
      have hs :
          Summable fun n : ℕ ↦ ‖((n + 1 : ℝ)⁻¹) • (1 : DivisionOctonionReal)‖ ^ (2 : ℝ) := by
        have h2 : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
          have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
            Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
          simpa [Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
        refine h2.congr fun n ↦ ?_
        have hpos : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
        rw [norm_smul, Real.norm_of_nonneg hpos, ← octBasis_zero, norm_octBasis, mul_one,
          Real.rpow_two, inv_pow]
      exact memℓp_gen hs⟩
    IsStandardStrongEigenvalue (0 : ContinuousRightParaLinearMap H H) 0 ∧
      x ∈ octEigenspace (0 : ContinuousRightParaLinearMap H H) 0 ∧
      x ∉ octSpan e := by
  intro H e x
  have hre : ∀ n, e n ∈ reSubmodule H := fun n ↦ by
    rw [lp2_mem_reSubmodule_iff]
    intro i
    by_cases hin : i = n
    · subst hin; simpa [e] using one_mem_reSubmodule_oct
    · simp only [e, lp.coeFn_single, Pi.single_eq_of_ne hin]
      exact Submodule.zero_mem (reSubmodule DivisionOctonionReal)
  have he_orth : IsWeakAssocOrthonormal e := by
    rw [isWeakAssocOrthonormal_def, isOctOrthonormal_def]
    refine ⟨⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩, fun p n m ↦ ?_⟩
    · have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
      rw [show e n = lp.single 2 n (1 : DivisionOctonionReal) from rfl,
        lp.norm_single (by norm_num : (0 : ENNReal) < 2), h1]
    · dsimp only
      rw [octInner_eq_real_inner_smul_one (hre n) (hre m),
        show e n = lp.single 2 n (1 : DivisionOctonionReal) from rfl, lp.inner_single_left]
      simp [e, hnm.symm]
    · exact octInnerAssoc_eq_zero_of_mem_reSubmodule_right (hre m) p (e n)
  have he_basis : IsWeakAssocOrthonormalBasis e := by
    rw [isWeakAssocOrthonormalBasis_iff_forall_octInner_eq_zero]
    refine ⟨he_orth, fun y hy ↦ ?_⟩
    refine lp.ext (funext fun n ↦ ?_)
    have hn := hy n
    rw [octInner_lp2_apply] at hn
    have hterm : ∀ k : ℕ, star (e n k) * y k = if k = n then y n else 0 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; simp [e]
      · simp [e, hkn]
    have hsum_ite : (∑' k : ℕ, star (e n k) * y k) = ∑' k : ℕ, (if k = n then y n else 0) :=
      tsum_congr hterm
    rw [hsum_ite, tsum_ite_eq] at hn
    exact hn
  have hstd : IsStandardStrongEigenvalue (0 : ContinuousRightParaLinearMap H H) 0 := by
    refine ⟨(isStrongEigenvalue_iff).mpr ⟨e 0, (isStrongEigenpair_iff).mpr
      ⟨reSubmodule_subset_sliceCone (hre 0), he_orth.isOctOrthonormal.ne_zero 0, by simp⟩⟩,
      Set.range e, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨reSubmodule_subset_sliceCone (hre n), by simp⟩
    · rw [isOctOrthonormal_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, n, rfl⟩; exact he_orth.isOctOrthonormal.norm_eq_one n
      · rintro ⟨_, n, rfl⟩ ⟨_, m, rfl⟩ hne
        have hnm : n ≠ m := fun h ↦ hne (Subtype.ext (congrArg e h))
        exact he_orth.isOctOrthonormal.octInner_eq_zero hnm
    · have hspan : octSpan (Subtype.val : Set.range e → H) = octSpan e := by
        rw [octSpan_def, octSpan_def]
        refine le_antisymm ?_ ?_ <;> refine Submodule.span_le.mpr ?_
        · rintro _ ⟨⟨_, n, rfl⟩, p, rfl⟩
          rw [← octSpan_def]
          exact v_octSMulRight_mem_octSpan e n p
        · rintro _ ⟨n, p, rfl⟩
          rw [← octSpan_def]
          exact v_octSMulRight_mem_octSpan (Subtype.val : Set.range e → H) ⟨e n, n, rfl⟩ p
      rw [hspan, he_basis.dense_octSpan]
      exact le_top
  refine ⟨hstd, by simp, fun hx ↦ ?_⟩
  rw [mem_octSpan_iff_exists_fin_sum] at hx
  rcases hx with ⟨N, idx, p, hx_eq⟩
  let S : Finset ℕ := Finset.univ.image idx
  have hfresh : ∃ m : ℕ, m ∉ S := Infinite.exists_notMem_finset S
  rcases hfresh with ⟨m, hm⟩
  have hxm := congr_arg (fun w : H ↦ w m) hx_eq
  have hx_val : x m = ((m + 1 : ℝ)⁻¹) • (1 : DivisionOctonionReal) := rfl
  have hsum_zero : (∑ k : Fin N, e (idx k) ◃ p k) m = 0 := by
    change (lp.coeFnAddMonoidHom (fun _ : ℕ ↦ DivisionOctonionReal) 2)
      (∑ k : Fin N, e (idx k) ◃ p k) m = 0
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : m ≠ idx k := fun h ↦ hm (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)
    change (e (idx k) ◃ p k) m = 0
    rw [lp2_octSMulRight_apply]
    have h0 : e (idx k) m = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ ↦ DivisionOctonionReal) 2 (idx k) 1 hne
    rw [h0, zero_mul]
  rw [hx_val, hsum_zero] at hxm
  have hre := congr_arg octRe hxm
  rw [octRe_smul_one, map_zero] at hre
  exact absurd hre (inv_ne_zero (by positivity))

end Erratum9a

/-! ### Subsection 10.2: Theorem 10.2 (Hilbert–Schmidt Spectral Decomposition) & Remark 10.3 -/

section HilbertSchmidt

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

private theorem isWeakAssocOrthonormal_of_sliceCone_eigenpairs
    {T : ContinuousRightParaLinearMap H H} (hT : IsParaSelfAdjoint T)
    {ι : Type*} {v : ι → H} {μ : ι → ℝ}
    (hslice : ∀ i, v i ∈ sliceCone H)
    (hTeig : ∀ i, T (v i) = μ i • v i)
    (horth_same : ∀ {i j : ι}, i ≠ j → μ i = μ j → octInner (v i) (v j) = 0)
    (hnorm : ∀ i, ‖v i‖ = 1) :
    IsWeakAssocOrthonormal v := by
  have hv_ne : ∀ i, v i ≠ 0 := fun i h ↦ by
    have hn := hnorm i; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hpair : ∀ i, IsStrongEigenpair T (v i) (μ i • (1 : DivisionOctonionReal)) := fun i ↦
    (isStrongEigenpair_iff).mpr ⟨hslice i, hv_ne i, by rw [hTeig i, octSMulRight_smul_one]⟩
  have horth_all : ∀ {i j : ι}, i ≠ j → octInner (v i) (v j) = 0 := by
    intro i j hij
    by_cases hμ : μ i = μ j
    · exact horth_same hij hμ
    · refine eigenpair_octInner_eq_zero hT (hpair i) (hpair j) ?_
      intro heq
      have hre := congr_arg octRe heq
      rw [octRe_smul_one, octRe_smul_one] at hre
      exact hμ hre
  rw [isWeakAssocOrthonormal_iff, isOctOrthonormal_def]
  refine ⟨⟨hnorm, fun i j hij ↦ horth_all hij⟩, fun p i j hij ↦ ?_⟩
  exact octInnerAssoc_eq_zero_of_mem_sliceCone_ortho (hslice i) (hslice j) (horth_all hij) p

omit [PreHilbertRightOctModule H] [CompleteSpace H] in
private theorem countable_of_orthonormal_compact_nonzero
    {T : ContinuousRightParaLinearMap H H} (hTcpt : IsCompactOperator T.toContinuousLinearMap)
    {ι : Type*} {v : ι → H} {lam : ι → ℝ}
    (hv : Orthonormal ℝ v) (hTv : ∀ i, T (v i) = lam i • v i) (hne : ∀ i, lam i ≠ 0) :
    Countable ι := by
  have hcov : (Set.univ : Set ι) = ⋃ n : ℕ, {i : ι | (1 / (n + 1 : ℝ)) ≤ ‖lam i‖} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    have hpos : 0 < ‖lam i‖ := norm_pos_iff.mpr (hne i)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ⟨n, hn.le⟩
  have hfin : ∀ n : ℕ, ({i : ι | (1 / (n + 1 : ℝ)) ≤ ‖lam i‖} : Set ι).Countable := fun n ↦
    (hTcpt.finite_setOf_le_norm_of_orthonormal hv hTv (δ := 1 / (n + 1 : ℝ))
      (by positivity)).countable
  have huniv : (Set.univ : Set ι).Countable := by
    rw [hcov]
    exact Set.countable_iUnion hfin
  exact Set.countable_univ_iff.mp huniv

omit [CompleteSpace H] in
private theorem real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal
    {ι : Type*} {v : ι → H} (hv : IsWeakAssocOrthonormal v)
    {i j : ι} (hij : i ≠ j) (p q : DivisionOctonionReal) :
    ⟪v i ◃ p, v j ◃ q⟫_ℝ = 0 := by
  have horth := orthonormal_real_of_isWeakAssocOrthonormal hv
  conv_lhs => rw [oct_eq_sum_octBasis p, map_sum, oct_eq_sum_octBasis q, map_sum]
  simp only [octSMulRight_smul_right, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hne : (i, l) ≠ (j, k) := fun h ↦ hij (congr_arg Prod.fst h)
  have hinner : ⟪v i ◃ octBasis l, v j ◃ octBasis k⟫_ℝ = 0 := horth.2 hne
  rw [hinner, mul_zero, mul_zero]

private theorem hasSum_sliceProj_op
    (T : ContinuousRightParaLinearMap H H) (hT : IsParaSelfAdjoint T)
    {ι κ : Type*} {v : ι → H} (hslice : ∀ i, v i ∈ sliceCone H)
    {lam : ι → ℝ} (hTv : ∀ i, T (v i) = lam i • v i)
    (htend : Tendsto lam cofinite (𝓝 0))
    {w : κ → H} (hw_slice : ∀ a, w a ∈ sliceCone H)
    (hw_basis : IsWeakAssocOrthonormalBasis (Sum.elim v w)) (hw_ker : ∀ a, T (w a) = 0) :
    HasSum (fun i : ι ↦ lam i • sliceProj (v i) (hslice i)) T := by
  classical
  have hu_orth : IsWeakAssocOrthonormal (Sum.elim v w) := hw_basis.isWeakAssocOrthonormal
  have hv_orth : IsWeakAssocOrthonormal v := hu_orth.comp Sum.inl Sum.inl_injective
  have hv_pair : ∀ i, IsStrongEigenpair T (v i) (lam i • (1 : DivisionOctonionReal)) := fun i ↦
    (isStrongEigenpair_iff).mpr
      ⟨hslice i, hv_orth.isOctOrthonormal.ne_zero i, by rw [hTv i, octSMulRight_smul_one]⟩
  have hw_pair : ∀ a, IsStrongEigenpair T (w a) 0 := fun a ↦
    (isStrongEigenpair_iff).mpr
      ⟨hw_slice a, hu_orth.isOctOrthonormal.ne_zero (Sum.inr a),
        by rw [hw_ker a, octSMulRight_zero_right]⟩
  have hT_v : ∀ (i : ι) {u : H}, u ∈ reSubmodule H →
      T (sliceProj (v i) (hslice i) u) = lam i • sliceProj (v i) (hslice i) u := by
    intro i u hu
    have hcomm := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (hT.regComp_sliceProj_eq_smul (hv_pair i))
    simpa [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      octRe_smul_one] using hcomm
  have hT_w : ∀ (a : κ) {u : H}, u ∈ reSubmodule H →
      T (w a ◃ octInner (w a) u) = 0 := by
    intro a u hu
    have hcomm := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (hT.regComp_sliceProj_eq_smul (hw_pair a))
    simpa [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      map_zero] using hcomm
  have hHasSum_re : ∀ {u : H}, u ∈ reSubmodule H →
      HasSum (fun i : ι ↦ lam i • sliceProj (v i) (hslice i) u) (T u) := by
    intro u hu
    have hsum_all := hw_basis.hasSum_octInner u
    have hT_all : HasSum (fun x : ι ⊕ κ ↦
        T (Sum.elim v w x ◃ octInner (Sum.elim v w x) u)) (T u) :=
      T.toContinuousLinearMap.hasSum hsum_all
    have hsum_inr : HasSum (fun a : κ ↦ T (w a ◃ octInner (w a) u)) 0 := by
      have h0 : (fun a : κ ↦ T (w a ◃ octInner (w a) u)) = 0 := funext fun a ↦ hT_w a hu
      rw [h0]
      exact hasSum_zero
    have hsum_in : HasSum (fun i : ι ↦ T (v i ◃ octInner (v i) u)) (T u) := by
      have hsub := hT_all.summable
      have hinl : HasSum (fun i : ι ↦ T (v i ◃ octInner (v i) u))
          (∑' i : ι, T (v i ◃ octInner (v i) u)) :=
        (hsub.comp_injective Sum.inl_injective).hasSum
      have hsplit : HasSum (fun x : ι ⊕ κ ↦
          Sum.elim (fun i ↦ T (v i ◃ octInner (v i) u))
            (fun a ↦ T (w a ◃ octInner (w a) u)) x)
          ((∑' i : ι, T (v i ◃ octInner (v i) u)) + 0) :=
        HasSum.sum hinl hsum_inr
      have hcomb : (fun x : ι ⊕ κ ↦
          Sum.elim (fun i ↦ T (v i ◃ octInner (v i) u))
            (fun a ↦ T (w a ◃ octInner (w a) u)) x) =
          fun x ↦ T (Sum.elim v w x ◃ octInner (Sum.elim v w x) u) := by
        funext x; cases x <;> rfl
      rw [hcomb, add_zero] at hsplit
      rw [hsplit.unique hT_all] at hinl
      exact hinl
    exact hsum_in.congr_fun fun i ↦ by
      rw [← hT_v i hu, sliceProj_apply]
  have hpair_orth : ∀ i j : ι, i ≠ j → ∀ y : H,
      ⟪lam i • sliceProj (v i) (hslice i) y, lam j • sliceProj (v j) (hslice j) y⟫_ℝ = 0 := by
    intro i j hij y
    rw [real_inner_smul_left, real_inner_smul_right, sliceProj_apply, sliceProj_apply,
      real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal hv_orth hij, mul_zero, mul_zero]
  have hnorm_tail_re : ∀ (s : Finset ι) {u : H}, u ∈ reSubmodule H →
      ∀ {ε : ℝ}, 0 ≤ ε → (∀ i ∉ s, |lam i| ≤ ε) →
      ‖(T - ∑ i ∈ s, lam i • sliceProj (v i) (hslice i)) u‖ ≤ ε * ‖u‖ := by
    intro s u hu ε hε hsε
    have hsum_compl : HasSum
        (fun i : {i : ι // i ∉ s} ↦ lam i.1 • sliceProj (v i.1) (hslice i.1) u)
        ((T - ∑ i ∈ s, lam i • sliceProj (v i) (hslice i)) u) := by
      have hfin : (∑ i ∈ s, lam i • sliceProj (v i) (hslice i)) u =
          ∑ i ∈ s, lam i • sliceProj (v i) (hslice i) u := by
        let ev : ContinuousRightParaLinearMap H H →+ H :=
          { toFun S := S u
            map_zero' := rfl
            map_add' _ _ := rfl }
        exact map_sum ev _ s
      rw [ContinuousRightParaLinearMap.sub_apply, hfin]
      exact (Finset.hasSum_iff_compl s).mp (hHasSum_re hu)
    have horth_c : Pairwise fun a b : {i : ι // i ∉ s} ↦
        ⟪lam a.1 • sliceProj (v a.1) (hslice a.1) u,
          lam b.1 • sliceProj (v b.1) (hslice b.1) u⟫_ℝ = 0 := by
      intro a b hab
      exact hpair_orth a.1 b.1 (fun h ↦ hab (Subtype.ext h)) u
    have hsq := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth_c hsum_compl
    have hbessel : Summable fun i : {i : ι // i ∉ s} ↦ ‖octInner (v i.1) u‖ ^ 2 :=
      (hv_orth.summable_norm_octInner_sq u).comp_injective Subtype.coe_injective
    have hle_dom : ∀ i : {i : ι // i ∉ s},
        ‖lam i.1 • sliceProj (v i.1) (hslice i.1) u‖ ^ 2 ≤ ε ^ 2 * ‖octInner (v i.1) u‖ ^ 2 := by
      intro i
      rw [norm_smul, Real.norm_eq_abs, sliceProj_apply, norm_octSMulRight,
        hv_orth.isOctOrthonormal.norm_eq_one i.1, one_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (lam i.1), hsε i.1 i.2]) (hsε i.1 i.2))
        (sq_nonneg _)
    have htsum_le : ‖(T - ∑ i ∈ s, lam i • sliceProj (v i) (hslice i)) u‖ ^ 2 ≤
        (ε * ‖u‖) ^ 2 := by
      calc ‖(T - ∑ i ∈ s, lam i • sliceProj (v i) (hslice i)) u‖ ^ 2
          = ∑' i : {i : ι // i ∉ s}, ‖lam i.1 • sliceProj (v i.1) (hslice i.1) u‖ ^ 2 :=
              hsq.tsum_eq.symm
        _ ≤ ∑' i : {i : ι // i ∉ s}, ε ^ 2 * ‖octInner (v i.1) u‖ ^ 2 :=
              hsq.summable.tsum_le_tsum hle_dom (hbessel.const_smul (ε ^ 2))
        _ = ε ^ 2 * ∑' i : {i : ι // i ∉ s}, ‖octInner (v i.1) u‖ ^ 2 :=
              hbessel.tsum_const_smul (ε ^ 2)
        _ ≤ ε ^ 2 * ∑' i : ι, ‖octInner (v i) u‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
              have hcomp :=
                (Finset.hasSum_iff_compl s).mp (hv_orth.summable_norm_octInner_sq u).hasSum
              have hnonneg : ∀ i, 0 ≤ ‖octInner (v i) u‖ ^ 2 := fun i ↦ sq_nonneg _
              linarith [hcomp.tsum_eq,
                Finset.sum_nonneg fun i (_ : i ∈ s) ↦ hnonneg i]
        _ ≤ ε ^ 2 * ‖u‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (hv_orth.tsum_norm_octInner_sq_le u) (sq_nonneg ε)
        _ = (ε * ‖u‖) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' htsum_le (mul_nonneg hε (norm_nonneg u))).2
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, lam i • sliceProj (v i) (hslice i)) atTop (𝓝 T)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 9
  have hδ : 0 < δ := by positivity
  have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  have hev : ∀ᶠ i in cofinite, |lam i| < δ := by
    filter_upwards [htend hball] with i hi
    simpa [Metric.mem_ball, Real.dist_eq] using hi
  have hfin : ({i : ι | δ ≤ |lam i|} : Set ι).Finite := by
    have hsub : {i : ι | δ ≤ |lam i|} ⊆ {i : ι | ¬ |lam i| < δ} := fun _ h ↦ not_lt.mpr h
    exact (Filter.eventually_cofinite.mp hev).subset hsub
  refine Filter.eventually_atTop.mpr ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hs_le : ∀ i ∉ s, |lam i| ≤ δ := fun i hi ↦ by
    by_contra hlt
    exact hi (hs (hfin.mem_toFinset.mpr (lt_of_not_ge hlt).le))
  set D : ContinuousRightParaLinearMap H H := T - ∑ i ∈ s, lam i • sliceProj (v i) (hslice i)
  have hnorm_D : ‖D‖ ≤ 8 * δ := by
    refine D.opNorm_le_bound (by positivity) fun x ↦ ?_
    have hx_decomp := eq_sum_reProj_octBasis x
    have hDx : D x = ∑ j : Fin 8, D (reProj (x ◃ star (octBasis j))) ◃ octBasis j := by
      conv_lhs => rw [hx_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← D.coe_toRightParaLinearMap_apply]
      rw [D.toRightParaLinearMap.map_octSMulRight_of_mem_reSubmodule (reProj_mem _) _,
        D.coe_toRightParaLinearMap_apply]
    calc ‖D x‖
        = ‖∑ j : Fin 8, D (reProj (x ◃ star (octBasis j))) ◃ octBasis j‖ := by rw [hDx]
      _ ≤ ∑ j : Fin 8, ‖D (reProj (x ◃ star (octBasis j))) ◃ octBasis j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 8, ‖D (reProj (x ◃ star (octBasis j)))‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_octSMulRight, norm_octBasis, mul_one]
      _ ≤ ∑ j : Fin 8, δ * ‖reProj (x ◃ star (octBasis j))‖ := by
          refine Finset.sum_le_sum fun j _ ↦ hnorm_tail_re s (reProj_mem _) hδ.le hs_le
      _ ≤ ∑ _j : Fin 8, δ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ hδ.le
          calc ‖reProj (x ◃ star (octBasis j))‖
              ≤ ‖x ◃ star (octBasis j)‖ := norm_reProj_le _
            _ = ‖x‖ := by rw [norm_octSMulRight, norm_star, norm_octBasis, mul_one]
      _ = (8 * δ) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          norm_num; ring
  calc ‖D‖ ≤ 8 * δ := hnorm_D
    _ = (8 / 9) * ε := by dsimp only [δ]; ring
    _ < ε := by linarith

/-- **Theorem 10.2** (`251103Oselfadjoint.tex:1820-1874`, `\label{thm:hilbert-schmidt}`):
*Octonionic Hilbert–Schmidt Spectral Decomposition*.
Let `T` be a compact, para-linear self-adjoint operator on a complete Hilbert `𝕆`-bimodule `H`
such that every real eigenvalue of `T` is a standard strong eigenvalue
(`AllEigenvaluesStandardStrong T`). Then there exist:
- a countable index type `κPos` (`Countable κPos`), unit slice eigenvectors `vPos : κPos → H` with
  nonzero real eigenvalues `lam : κPos → ℝ` (`lam i ≠ 0`, `T (vPos i) = lam i • vPos i`, and
  `Tendsto lam cofinite (𝓝 0)`),
- a kernel index type `κKer` and unit slice eigenvectors `vKer : κKer → H` (`T (vKer α) = 0`),
such that `Sum.elim vPos vKer` is a weak associative orthonormal basis of `H`,
`T = ∑' i, lam i • P_{vPos i}` in the operator-norm topology, and `T x = ∑' i, lam i • P_{vPos i} x`
for every `x ∈ H`. -/
theorem hilbert_schmidt_spectral_decomp (T : ContinuousRightParaLinearMap H H)
    (hT_sa : IsParaSelfAdjoint T)
    (hT_cpt : IsCompactOperator T.toContinuousLinearMap)
    (hT_std : AllEigenvaluesStandardStrong T) :
    ∃ (κPos : Type u) (κKer : Type u) (_ : Countable κPos)
      (vPos : κPos → H) (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
      (vKer : κKer → H),
      (∀ α, vKer α ∈ sliceCone H) ∧
      (∀ i, lam i ≠ 0) ∧
      (∀ i, T (vPos i) = lam i • vPos i) ∧
      Tendsto lam cofinite (𝓝 0) ∧
      (∀ α, T (vKer α) = 0) ∧
      IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer) ∧
      HasSum (fun i ↦ lam i • sliceProj (vPos i) (hvPos_slice i)) T ∧
      (∀ x : H, HasSum (fun i ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x)) := by
  classical
  let L : H →ₗ[ℝ] H := T.toContinuousLinearMap.toLinearMap
  have hSymm : L.IsSymmetric := isParaSelfAdjoint_iff_real_isSymmetric.mp hT_sa
  have hEigData : ∀ r : ℝ,
      ∃ (s : Set H),
        (∀ z ∈ s, z ∈ sliceCone H ∧ T z = r • z) ∧
        IsOctOrthonormal (Subtype.val : s → H) ∧
        Module.End.eigenspace L r ≤ (octSpan (Subtype.val : s → H)).topologicalClosure := by
    intro r
    by_cases hE : Module.End.HasEigenvalue L r
    · rcases hT_std r hE with ⟨_, s, hs_mem, hs_orth, hs_le⟩
      refine ⟨s, fun z hz ↦ ?_, hs_orth, ?_⟩
      · have hzm := hs_mem z hz
        rw [octSMulRight_smul_one] at hzm
        exact hzm
      · rwa [← octEigenspace_smul_one_eq T r]
    · refine ⟨∅, fun _ hx ↦ hx.elim,
        (isOctOrthonormal_def _).mpr ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩, ?_⟩
      rw [Module.End.hasEigenvalue_iff] at hE
      push Not at hE
      rw [hE]
      exact bot_le
  choose s_of hs_mem hs_orth hs_le using hEigData
  let κPos : Type _ := Σ r : {r : ℝ // r ≠ 0}, s_of r.1
  let κKer : Type _ := s_of 0
  let vPos : κPos → H := fun p ↦ p.2.1
  let lam : κPos → ℝ := fun p ↦ p.1.1
  let vKer : κKer → H := fun a ↦ a.1
  have hvPos_slice : ∀ i, vPos i ∈ sliceCone H := fun p ↦ (hs_mem p.1.1 p.2.1 p.2.2).1
  have hvKer_slice : ∀ α, vKer α ∈ sliceCone H := fun α ↦ (hs_mem 0 α.1 α.2).1
  have hvPos_eig : ∀ i, T (vPos i) = lam i • vPos i := fun p ↦ (hs_mem p.1.1 p.2.1 p.2.2).2
  have hvKer_eig : ∀ α, T (vKer α) = 0 := fun α ↦ by
    have h := (hs_mem 0 α.1 α.2).2
    simpa [vKer] using h
  have hlam_ne : ∀ i, lam i ≠ 0 := fun p ↦ p.1.2
  let μ : κPos ⊕ κKer → ℝ := Sum.elim lam (fun _ ↦ 0)
  have hu_slice : ∀ x, Sum.elim vPos vKer x ∈ sliceCone H := by
    rintro (i | α)
    · exact hvPos_slice i
    · exact hvKer_slice α
  have hu_eig : ∀ x, T (Sum.elim vPos vKer x) = μ x • Sum.elim vPos vKer x := by
    rintro (i | α)
    · exact hvPos_eig i
    · simp [μ, hvKer_eig α]
  have hu_norm : ∀ x, ‖Sum.elim vPos vKer x‖ = 1 := by
    rintro (i | α)
    · exact (hs_orth i.1.1).norm_eq_one i.2
    · exact (hs_orth 0).norm_eq_one α
  have hu_orth_same : ∀ {x y : κPos ⊕ κKer}, x ≠ y → μ x = μ y →
      octInner (Sum.elim vPos vKer x) (Sum.elim vPos vKer y) = 0 := by
    rintro (i | α) (j | β) hxy hμ
    · have hij_r : i.1 = j.1 := Subtype.ext hμ
      rcases i with ⟨r₁, z₁⟩
      rcases j with ⟨r₂, z₂⟩
      dsimp only at hij_r
      subst hij_r
      have hzne : z₁ ≠ z₂ := fun hz ↦ hxy (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq hz)))
      exact (hs_orth r₁.1).octInner_eq_zero hzne
    · exact absurd hμ (hlam_ne i)
    · exact absurd hμ.symm (hlam_ne j)
    · have hne : α ≠ β := fun h ↦ hxy (congrArg Sum.inr h)
      exact (hs_orth 0).octInner_eq_zero hne
  have hu_wao : IsWeakAssocOrthonormal (Sum.elim vPos vKer) :=
    isWeakAssocOrthonormal_of_sliceCone_eigenpairs hT_sa hu_slice hu_eig hu_orth_same hu_norm
  have hvPos_wao : IsWeakAssocOrthonormal vPos := hu_wao.comp Sum.inl Sum.inl_injective
  have hCount : Countable κPos :=
    countable_of_orthonormal_compact_nonzero hT_cpt hvPos_wao.isOctOrthonormal.orthonormal_real
      hvPos_eig hlam_ne
  have htend : Tendsto lam cofinite (𝓝 0) :=
    hT_cpt.tendsto_cofinite_of_orthonormal hvPos_wao.isOctOrthonormal.orthonormal_real hvPos_eig
  have hu_basis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer) := by
    refine (isWeakAssocOrthonormalBasis_def _).mpr ⟨hu_wao, ?_⟩
    rw [← top_le_iff]
    have hclosed : IsClosed ((octSpan (Sum.elim vPos vKer)).topologicalClosure : Set H) :=
      Submodule.isClosed_topologicalClosure _
    have hiSup : (⨆ r : ℝ, Module.End.eigenspace L r) ≤
        (octSpan (Sum.elim vPos vKer)).topologicalClosure := by
      refine iSup_le fun r ↦ (hs_le r).trans ?_
      refine Submodule.topologicalClosure_mono ?_
      rw [octSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨z, hz⟩, p, rfl⟩
      by_cases hr : r = 0
      · subst hr
        exact v_octSMulRight_mem_octSpan (Sum.elim vPos vKer) (Sum.inr ⟨z, hz⟩) p
      · exact v_octSMulRight_mem_octSpan (Sum.elim vPos vKer)
          (Sum.inl ⟨⟨r, hr⟩, ⟨z, hz⟩⟩) p
    have horth_bot : (octSpan (Sum.elim vPos vKer)).topologicalClosureᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      have hy' : y ∈ (⨆ r : ℝ, Module.End.eigenspace L r)ᗮ :=
        (Submodule.orthogonal_le hiSup) hy
      rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT_cpt hSymm] at hy'
    have hcl_bot : ((octSpan (Sum.elim vPos vKer)).topologicalClosure)ᗮᗮ =
        ((octSpan (Sum.elim vPos vKer)).topologicalClosure).topologicalClosure :=
      Submodule.orthogonal_orthogonal_eq_closure _
    rw [horth_bot, Submodule.bot_orthogonal_eq_top, hclosed.submodule_topologicalClosure_eq]
      at hcl_bot
    exact le_of_eq hcl_bot
  have hOpSum : HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i)) T :=
    hasSum_sliceProj_op T hT_sa hvPos_slice hvPos_eig htend hvKer_slice hu_basis hvKer_eig
  have hPtSum : ∀ x : H,
      HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x) := fun x ↦ by
    let ev : ContinuousRightParaLinearMap H H →L[ℝ] H :=
      LinearMap.mkContinuous
        { toFun S := S x
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        ‖x‖
        fun S ↦ by simpa [mul_comm] using S.le_opNorm x
    exact ev.hasSum hOpSum
  exact ⟨κPos, κKer, hCount, vPos, hvPos_slice, lam, vKer, hvKer_slice, hlam_ne, hvPos_eig,
    htend, hvKer_eig, hu_basis, hOpSum, hPtSum⟩

omit [CompleteSpace H] in
/-- **Remark 10.3** (`251103Oselfadjoint.tex:1875-1880`):
if a bounded right para-linear operator `T` expands in the operator-norm topology as
`∑ i, lam i • P_{z i}` for an octonionically orthonormal slice family `z : ι → H`, then every
`z i` satisfies `T (z i) = lam i • z i`, and every `(z i, lam i • 1)` with `lam i ≠ 0` is a strong
eigenpair of `T` (so `lam i • 1` is a standard strong eigenvalue when it spans `E_{λ_i}(T)`). -/
theorem isStrongEigenpair_of_hasSum_sliceProj (T : ContinuousRightParaLinearMap H H)
    {ι : Type*} {z : ι → H} (hz_slice : ∀ i, z i ∈ sliceCone H)
    (hz_orth : IsOctOrthonormal z) (lam : ι → ℝ)
    (hsum : HasSum (fun i : ι ↦ lam i • sliceProj (z i) (hz_slice i)) T) :
    (∀ i, T (z i) = lam i • z i) ∧
      (∀ i, lam i ≠ 0 → IsStrongEigenpair T (z i) (lam i • (1 : DivisionOctonionReal))) := by
  classical
  have hTz : ∀ i, T (z i) = lam i • z i := by
    intro i
    let evi : ContinuousRightParaLinearMap H H →L[ℝ] H :=
      LinearMap.mkContinuous
        { toFun S := S (z i)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        ‖z i‖
        fun S ↦ by simpa [mul_comm] using S.le_opNorm (z i)
    have hevi := evi.hasSum hsum
    have hterm : (fun j : ι ↦ evi (lam j • sliceProj (z j) (hz_slice j))) =
        fun j : ι ↦ if j = i then lam i • z i else 0 := by
      funext j
      change (lam j • sliceProj (z j) (hz_slice j)) (z i) = if j = i then lam i • z i else 0
      rw [ContinuousRightParaLinearMap.smul_apply, sliceProj_apply]
      split_ifs with hij
      · subst hij
        rw [hz_orth.octInner_self j, octSMulRight_one]
      · rw [hz_orth.octInner_eq_zero hij, octSMulRight_zero_right, smul_zero]
    rw [hterm] at hevi
    exact hevi.unique (hasSum_ite_eq i (lam i • z i))
  refine ⟨hTz, fun i _ ↦ ?_⟩
  exact (isStrongEigenpair_iff).mpr
    ⟨hz_slice i, hz_orth.ne_zero i, by rw [hTz i, octSMulRight_smul_one]⟩

end HilbertSchmidt

/-! ### Non-Vacuity Examples (`hermitianMat2Op` on `𝕆^2` and `sliceProj` on `ℓ²`) -/

section NonVacuity

private theorem hermitianMat2Op_octSMulRight_of_quad (t s : ℝ) {p : DivisionOctonionReal}
    {r : ℝ} (hquad : (r - t) * (r - s) = ‖p‖ ^ 2) (q : DivisionOctonionReal) :
    let z : EuclideanOctSpace 2 := WithLp.toLp 2 ![p, (r - t) • (1 : DivisionOctonionReal)]
    hermitianMat2Op t s p (z ◃ q) = r • (z ◃ q) := by
  intro z
  have hp_mem : p ∈ Submodule.span ℝ ({1, sliceUnitOfOct p} : Set DivisionOctonionReal) :=
    oct_mem_span_one_sliceUnitOfOct p
  set J := sliceUnitOfOct p
  have hJ : J ∈ unitImaginarySphere := sliceUnitOfOct_mem_unitImaginarySphere p
  obtain ⟨a, b, hp_eq⟩ : ∃ a b : ℝ, p = a • (1 : DivisionOctonionReal) + b • J := by
    refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hp_mem
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxJ
      · exact ⟨1, 0, by simp⟩
      · rw [Set.mem_singleton_iff.mp hxJ]; exact ⟨0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by rw [add_smul, add_smul]; abel⟩
    · rintro r₀ _ _ ⟨a, b, rfl⟩
      exact ⟨r₀ * a, r₀ * b, by rw [smul_add, mul_smul, mul_smul]⟩
  have hstar_J : star J = -J := star_eq_neg_of_mem_unitImaginarySphere hJ
  have hJ_sq : J * J = -1 := sq_eq_neg_one_of_mem_unitImaginarySphere hJ
  have hnorm_sq : ‖p‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hp_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    have h1 : ⟪(1 : DivisionOctonionReal), 1⟫_ℝ = 1 := by
      rw [← octBasis_zero, inner_octBasis]; simp
    have h1J : ⟪(1 : DivisionOctonionReal), J⟫_ℝ = 0 := by
      rw [← octRe_eq_real_inner_one, (mem_unitImaginarySphere_iff.mp hJ).1]
    have hJ1 : ⟪J, (1 : DivisionOctonionReal)⟫_ℝ = 0 := by rw [real_inner_comm, h1J]
    have hJJ : ⟪J, J⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (mem_unitImaginarySphere_iff.mp hJ).2, one_pow]
    simp only [real_inner_smul_left, real_inner_smul_right, h1, h1J, hJ1, hJJ]
    ring
  have hassoc2 : star p * (p * q) = (a ^ 2 + b ^ 2) • q := by
    have hstar_p : star p = a • (1 : DivisionOctonionReal) - b • J := by
      rw [hp_eq, star_add, CayleyDickson.star_smul, star_one, CayleyDickson.star_smul, hstar_J,
        smul_neg, sub_eq_add_neg]
    calc star p * (p * q)
        = (a • (1 : DivisionOctonionReal) - b • J) *
            ((a • (1 : DivisionOctonionReal) + b • J) * q) := by rw [hstar_p, hp_eq]
      _ = (a • (1 : DivisionOctonionReal) - b • J) * (a • q + b • (J * q)) := by
            rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
      _ = (a • (a • q + b • (J * q)) - b • (J * (a • q + b • (J * q)))) := by
            rw [sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
      _ = (a * a) • q + (a * b) • (J * q) - (b * a) • (J * q) - (b * b) • (-q) := by
            rw [mul_add, mul_smul_comm, mul_smul_comm, ← CayleyDickson.left_alternative, hJ_sq,
              neg_mul, one_mul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            abel
      _ = (a ^ 2 + b ^ 2) • q := by
            rw [smul_neg, sub_neg_eq_add, mul_comm b a]
            simp only [sq, add_smul]
            abel
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, hermitianMat2Op_apply_zero, piLp2_octSMulRight_apply, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_mul_assoc, one_mul]
    rw [mul_smul_comm, ← add_smul]
    congr 1; ring
  · simp only [Fin.mk_one, hermitianMat2Op_apply_one, piLp2_octSMulRight_apply, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_mul_assoc, one_mul]
    rw [hassoc2, ← hnorm_sq, ← hquad, smul_smul, smul_smul]
    have hsm : ((r - t) * (r - s)) • q + (s * (r - t)) • q = (r * (r - t)) • q := by
      rw [← add_smul]
      congr 1
      ring
    exact hsm

/-- Non-vacuity check: for `p ≠ 0` and real `t, s`, the `2 × 2` Hermitian matrix operator
`hermitianMat2Op t s p` on `EuclideanOctSpace 2` satisfies `AllEigenvaluesStandardStrong` (together
with `IsParaSelfAdjoint` and `IsCompactOperator`), so `hilbert_schmidt_spectral_decomp` applies
nontrivially. -/
theorem allEigenvaluesStandardStrong_hermitianMat2Op (t s : ℝ) {p : DivisionOctonionReal}
    (hp : p ≠ 0) :
    IsParaSelfAdjoint (hermitianMat2Op t s p) ∧
      IsCompactOperator (hermitianMat2Op t s p).toContinuousLinearMap ∧
      AllEigenvaluesStandardStrong (hermitianMat2Op t s p) := by
  classical
  have hsa := isParaSelfAdjoint_hermitianMat2Op t s p
  have hfin_dom : FiniteDimensional ℝ (EuclideanOctSpace 2) := by
    have : Module.Finite ℝ DivisionOctonionReal :=
      Module.Finite.of_basis octOrthonormalBasis.toBasis
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → DivisionOctonionReal)).symm.finiteDimensional
  have hcpt : IsCompactOperator (hermitianMat2Op t s p).toContinuousLinearMap :=
    isCompactOperator_of_locallyCompactSpace_dom _
  refine ⟨hsa, hcpt, fun r hr ↦ ?_⟩
  set zPlus := hermitianMat2EigenvectorPlus t s p
  set zMinus := hermitianMat2EigenvectorMinus t s p
  set rPlus := hermitianMat2EigenvalPlus t s p
  set rMinus := hermitianMat2EigenvalMinus t s p
  have hPlus := isStrongEigenpair_hermitianMat2Op_plus t s hp
    (sliceUnitOfOct_mem_unitImaginarySphere p) (oct_mem_span_one_sliceUnitOfOct p)
  have hMinus := isStrongEigenpair_hermitianMat2Op_minus t s hp
    (sliceUnitOfOct_mem_unitImaginarySphere p) (oct_mem_span_one_sliceUnitOfOct p)
  have hlt : rMinus < rPlus := hermitianMat2EigenvalMinus_lt_plus t s hp
  have hne_eig : rPlus • (1 : DivisionOctonionReal) ≠ rMinus • (1 : DivisionOctonionReal) := by
    intro h
    have hre := congr_arg octRe h
    rw [octRe_smul_one, octRe_smul_one] at hre
    linarith
  let uPlus : EuclideanOctSpace 2 := ‖zPlus‖⁻¹ • zPlus
  let uMinus : EuclideanOctSpace 2 := ‖zMinus‖⁻¹ • zMinus
  have huPlus_eig : IsStrongEigenpair (hermitianMat2Op t s p) uPlus
      (rPlus • (1 : DivisionOctonionReal)) := hPlus.2.norm_inv_smul.1
  have huMinus_eig : IsStrongEigenpair (hermitianMat2Op t s p) uMinus
      (rMinus • (1 : DivisionOctonionReal)) := hMinus.2.norm_inv_smul.1
  have huPlus_norm : ‖uPlus‖ = 1 := hPlus.2.norm_inv_smul.2
  have huMinus_norm : ‖uMinus‖ = 1 := hMinus.2.norm_inv_smul.2
  have horth_pm : octInner uPlus uMinus = 0 :=
    eigenpair_octInner_eq_zero hsa huPlus_eig huMinus_eig hne_eig
  have hassoc_pm : ∀ q, octInnerAssoc q uPlus uMinus = 0 :=
    eigenpair_octInnerAssoc_eq_zero hsa huPlus_eig huMinus_eig hne_eig
  have hpair_wao : IsWeakAssocOrthonormal ![uPlus, uMinus] := by
    rw [isWeakAssocOrthonormal_iff, isOctOrthonormal_def]
    refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun q i j hij ↦ ?_⟩
    · fin_cases i
      · exact huPlus_norm
      · exact huMinus_norm
    · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
      · exact horth_pm
      · change octInner uMinus uPlus = 0
        rw [octInner_symm, horth_pm, star_zero]
    · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
      · exact hassoc_pm q
      · change octInnerAssoc q uMinus uPlus = 0
        rw [octInnerAssoc_skew, hassoc_pm q, neg_zero]
  have hbasis_full : IsWeakAssocOrthonormalBasis ![uPlus, uMinus] := by
    have hli : LinearIndependent ℝ
        (fun q : Fin 2 × Fin 8 ↦ ![uPlus, uMinus] q.1 ◃ octBasis q.2) :=
      (orthonormal_real_of_isWeakAssocOrthonormal hpair_wao).linearIndependent
    have hdim_dom : Module.finrank ℝ (EuclideanOctSpace 2) = 16 := by
      have h8 : Module.finrank ℝ DivisionOctonionReal = 8 := by
        rw [DivisionOctonionReal.linearIsometryEquivTuple.toLinearEquiv.finrank_eq,
          finrank_euclideanSpace_fin]
      rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → DivisionOctonionReal)).finrank_eq,
        Module.finrank_pi_fintype, h8]
      simp
    have hspan_top : Submodule.span ℝ
        (Set.range fun q : Fin 2 × Fin 8 ↦ ![uPlus, uMinus] q.1 ◃ octBasis q.2) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        hdim_dom]
    refine (isWeakAssocOrthonormalBasis_def _).mpr ⟨hpair_wao, ?_⟩
    rw [octSpan_eq_span_octBasis, hspan_top, isClosed_univ.submodule_topologicalClosure_eq]
  have hquad_plus : (rPlus - t) * (rPlus - s) = ‖p‖ ^ 2 := by
    have hΔ : 0 ≤ (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := by positivity
    have hsq := Real.sq_sqrt hΔ
    have hr_def : rPlus = ((t + s) + √((t - s) ^ 2 + 4 * ‖p‖ ^ 2)) / 2 :=
      hermitianMat2EigenvalPlus_def t s p
    rw [hr_def]
    nlinarith
  have hquad_minus : (rMinus - t) * (rMinus - s) = ‖p‖ ^ 2 := by
    have hΔ : 0 ≤ (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := by positivity
    have hsq := Real.sq_sqrt hΔ
    have hr_def : rMinus = ((t + s) - √((t - s) ^ 2 + 4 * ‖p‖ ^ 2)) / 2 :=
      hermitianMat2EigenvalMinus_def t s p
    rw [hr_def]
    nlinarith
  have huPlus_oct : ∀ q : DivisionOctonionReal,
      hermitianMat2Op t s p (uPlus ◃ q) = rPlus • (uPlus ◃ q) := fun q ↦ by
    have hu_eq : uPlus = ‖zPlus‖⁻¹ • zPlus := rfl
    rw [hu_eq, octSMulRight_smul_left, map_smul]
    have hz_eq : zPlus = WithLp.toLp 2 ![p, (rPlus - t) • (1 : DivisionOctonionReal)] :=
      hermitianMat2EigenvectorPlus_def t s p
    rw [hz_eq, hermitianMat2Op_octSMulRight_of_quad t s hquad_plus q, smul_comm]
  have huMinus_oct : ∀ q : DivisionOctonionReal,
      hermitianMat2Op t s p (uMinus ◃ q) = rMinus • (uMinus ◃ q) := fun q ↦ by
    have hu_eq : uMinus = ‖zMinus‖⁻¹ • zMinus := rfl
    rw [hu_eq, octSMulRight_smul_left, map_smul]
    have hz_eq : zMinus = WithLp.toLp 2 ![p, (rMinus - t) • (1 : DivisionOctonionReal)] :=
      hermitianMat2EigenvectorMinus_def t s p
    rw [hz_eq, hermitianMat2Op_octSMulRight_of_quad t s hquad_minus q, smul_comm]
  obtain ⟨v, hv_eig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hr
  have hv_ne : v ≠ 0 := hv_eig.right
  have hv_T : hermitianMat2Op t s p v = r • v := hv_eig.apply_eq_smul
  have hsum_v := hbasis_full.hasSum_octInner v
  have hv_decomp : v = uPlus ◃ octInner uPlus v + uMinus ◃ octInner uMinus v := by
    have h0 := hsum_v.unique (hasSum_fintype _)
    simpa [Fin.sum_univ_two] using h0
  have hT_decomp : hermitianMat2Op t s p v =
      rPlus • (uPlus ◃ octInner uPlus v) + rMinus • (uMinus ◃ octInner uMinus v) := by
    conv_lhs => rw [hv_decomp]
    rw [map_add, huPlus_oct, huMinus_oct]
  have horth_uv : octInner uPlus (uMinus ◃ octInner uMinus v) = 0 := by
    have h0 := hpair_wao.octInner_octSMulRight_right 0 1 (octInner uMinus v)
    simpa [horth_pm] using h0
  have hrv : (r - rPlus) • (uPlus ◃ octInner uPlus v) +
      (r - rMinus) • (uMinus ◃ octInner uMinus v) = 0 := by
    have heq : r • v = rPlus • (uPlus ◃ octInner uPlus v) +
        rMinus • (uMinus ◃ octInner uMinus v) := by
      rw [← hv_T, hT_decomp]
    have hsm : r • (uPlus ◃ octInner uPlus v) + r • (uMinus ◃ octInner uMinus v) =
        rPlus • (uPlus ◃ octInner uPlus v) + rMinus • (uMinus ◃ octInner uMinus v) := by
      rw [← smul_add, ← hv_decomp]; exact heq
    simp only [sub_smul]
    calc (r • (uPlus ◃ octInner uPlus v) - rPlus • (uPlus ◃ octInner uPlus v)) +
          (r • (uMinus ◃ octInner uMinus v) - rMinus • (uMinus ◃ octInner uMinus v))
        = (r • (uPlus ◃ octInner uPlus v) + r • (uMinus ◃ octInner uMinus v)) -
            (rPlus • (uPlus ◃ octInner uPlus v) + rMinus • (uMinus ◃ octInner uMinus v)) := by abel
      _ = 0 := sub_eq_zero.mpr hsm
  have h_uP_zero : (r - rPlus) • (uPlus ◃ octInner uPlus v) = 0 := by
    have hin := congr_arg (octInner uPlus) hrv
    have hself : octInner uPlus (uPlus ◃ octInner uPlus v) = octInner uPlus v := by
      have h0 := hpair_wao.octInner_octSMulRight_right 0 0 (octInner uPlus v)
      have h1 := hpair_wao.isOctOrthonormal.octInner_self 0
      dsimp only [Matrix.cons_val_zero] at h0 h1
      rw [h0, h1, one_mul]
    rw [map_add (octInner uPlus), map_smul (octInner uPlus),
      map_smul (octInner uPlus), map_zero] at hin
    rw [hself, horth_uv, smul_zero, add_zero] at hin
    rw [← octSMulRight_smul_right, hin, octSMulRight_zero_right]
  have h_uM_zero : (r - rMinus) • (uMinus ◃ octInner uMinus v) = 0 := by
    rw [h_uP_zero, zero_add] at hrv; exact hrv
  rcases eq_or_ne r rPlus with rfl | hrP
  · refine ⟨(isStrongEigenvalue_iff).mpr ⟨uPlus, huPlus_eig⟩, {uPlus}, fun z hz ↦ ?_, ?_, ?_⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨huPlus_eig.mem_sliceCone, huPlus_eig.map_eq⟩
    · rw [isOctOrthonormal_def]
      exact ⟨fun z ↦ by rw [z.2]; exact huPlus_norm, fun a b hab ↦
        absurd (Subtype.ext (a.2.trans b.2.symm)) hab⟩
    · intro x hx
      rw [mem_octEigenspace_iff] at hx
      have hx_sum := hbasis_full.hasSum_octInner x
      have hx_dec : x = uPlus ◃ octInner uPlus x + uMinus ◃ octInner uMinus x := by
        have h0 := hx_sum.unique (hasSum_fintype _)
        simpa [Fin.sum_univ_two] using h0
      have hTx_dec : hermitianMat2Op t s p x =
          rPlus • (uPlus ◃ octInner uPlus x) + rMinus • (uMinus ◃ octInner uMinus x) := by
        conv_lhs => rw [hx_dec]
        rw [map_add, huPlus_oct, huMinus_oct]
      rw [hx, octSMulRight_smul_one] at hTx_dec
      have hdiff : (rPlus - rMinus) • (uMinus ◃ octInner uMinus x) = 0 := by
        conv_lhs => rw [sub_smul]
        have heq1 : rPlus • x = rPlus • (uPlus ◃ octInner uPlus x) +
            rPlus • (uMinus ◃ octInner uMinus x) := by rw [← smul_add, ← hx_dec]
        rw [hTx_dec] at heq1
        calc rPlus • (uMinus ◃ octInner uMinus x) - rMinus • (uMinus ◃ octInner uMinus x)
            = (rPlus • (uPlus ◃ octInner uPlus x) + rPlus • (uMinus ◃ octInner uMinus x)) -
                (rPlus • (uPlus ◃ octInner uPlus x) +
                  rMinus • (uMinus ◃ octInner uMinus x)) := by abel
          _ = 0 := sub_eq_zero.mpr heq1.symm
      have hxM0 : uMinus ◃ octInner uMinus x = 0 :=
        (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlt.ne')
      have hx_eq : x = uPlus ◃ octInner uPlus x :=
        calc x = uPlus ◃ octInner uPlus x + uMinus ◃ octInner uMinus x := hx_dec
          _ = uPlus ◃ octInner uPlus x + 0 := by rw [hxM0]
          _ = uPlus ◃ octInner uPlus x := add_zero _
      rw [hx_eq]
      exact Submodule.le_topologicalClosure _
        (v_octSMulRight_mem_octSpan (Subtype.val : ({uPlus} : Set (EuclideanOctSpace 2)) → _)
          ⟨uPlus, Set.mem_singleton _⟩ (octInner uPlus x))
  · have huP_val0 : uPlus ◃ octInner uPlus v = 0 :=
      (smul_eq_zero.mp h_uP_zero).resolve_left (sub_ne_zero.mpr hrP)
    rcases eq_or_ne r rMinus with rfl | hrM
    · refine ⟨(isStrongEigenvalue_iff).mpr ⟨uMinus, huMinus_eig⟩,
        {uMinus}, fun z hz ↦ ?_, ?_, ?_⟩
      · rw [Set.mem_singleton_iff.mp hz]
        exact ⟨huMinus_eig.mem_sliceCone, huMinus_eig.map_eq⟩
      · rw [isOctOrthonormal_def]
        exact ⟨fun z ↦ by rw [z.2]; exact huMinus_norm, fun a b hab ↦
          absurd (Subtype.ext (a.2.trans b.2.symm)) hab⟩
      · intro x hx
        rw [mem_octEigenspace_iff] at hx
        have hx_sum := hbasis_full.hasSum_octInner x
        have hx_dec : x = uPlus ◃ octInner uPlus x + uMinus ◃ octInner uMinus x := by
          have h0 := hx_sum.unique (hasSum_fintype _)
          simpa [Fin.sum_univ_two] using h0
        have hTx_dec : hermitianMat2Op t s p x =
            rPlus • (uPlus ◃ octInner uPlus x) + rMinus • (uMinus ◃ octInner uMinus x) := by
          conv_lhs => rw [hx_dec]
          rw [map_add, huPlus_oct, huMinus_oct]
        rw [hx, octSMulRight_smul_one] at hTx_dec
        have hdiff : (rMinus - rPlus) • (uPlus ◃ octInner uPlus x) = 0 := by
          conv_lhs => rw [sub_smul]
          have heq1 : rMinus • x = rMinus • (uPlus ◃ octInner uPlus x) +
              rMinus • (uMinus ◃ octInner uMinus x) := by rw [← smul_add, ← hx_dec]
          rw [hTx_dec] at heq1
          calc rMinus • (uPlus ◃ octInner uPlus x) - rPlus • (uPlus ◃ octInner uPlus x)
              = (rMinus • (uPlus ◃ octInner uPlus x) + rMinus • (uMinus ◃ octInner uMinus x)) -
                  (rPlus • (uPlus ◃ octInner uPlus x) +
                    rMinus • (uMinus ◃ octInner uMinus x)) := by abel
            _ = 0 := sub_eq_zero.mpr heq1.symm
        have hxP0 : uPlus ◃ octInner uPlus x = 0 :=
          (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlt.ne)
        have hx_eq : x = uMinus ◃ octInner uMinus x :=
          calc x = uPlus ◃ octInner uPlus x + uMinus ◃ octInner uMinus x := hx_dec
            _ = 0 + uMinus ◃ octInner uMinus x := by rw [hxP0]
            _ = uMinus ◃ octInner uMinus x := zero_add _
        rw [hx_eq]
        exact Submodule.le_topologicalClosure _
          (v_octSMulRight_mem_octSpan (Subtype.val : ({uMinus} : Set (EuclideanOctSpace 2)) → _)
            ⟨uMinus, Set.mem_singleton _⟩ (octInner uMinus x))
    · have huM_val0 : uMinus ◃ octInner uMinus v = 0 :=
        (smul_eq_zero.mp h_uM_zero).resolve_left (sub_ne_zero.mpr hrM)
      exact absurd (by rw [hv_decomp, huP_val0, huM_val0, add_zero]) hv_ne

theorem lp2_single_one_mem_reSubmodule (n : ℕ) :
    (lp.single 2 n (1 : DivisionOctonionReal) : lp (fun _ : ℕ ↦ DivisionOctonionReal) 2) ∈
      reSubmodule (lp (fun _ : ℕ ↦ DivisionOctonionReal) 2) := by
  rw [lp2_mem_reSubmodule_iff]
  intro i
  by_cases hin : i = n
  · subst hin; simp only [lp.coeFn_single, Pi.single_eq_same]; exact one_mem_reSubmodule_oct
  · simp only [lp.coeFn_single, Pi.single_eq_of_ne hin]
    exact Submodule.zero_mem (reSubmodule DivisionOctonionReal)

/-- Infinite-dimensional non-vacuity check on `H = lp (fun _ : ℕ ↦ DivisionOctonionReal) 2`:
for `z = lp.single 2 0 1`, the rank-one slice projection `sliceProj z hz` is compact, para-linear
self-adjoint, and satisfies `AllEigenvaluesStandardStrong`, with `r = 1` and `r = 0` as its exact
standard strong eigenvalues. -/
theorem allEigenvaluesStandardStrong_sliceProj :
    let H := lp (fun _ : ℕ ↦ DivisionOctonionReal) 2
    let e : ℕ → H := fun n ↦ lp.single 2 n (1 : DivisionOctonionReal)
    have he0 : e 0 ∈ sliceCone H :=
      reSubmodule_subset_sliceCone (lp2_single_one_mem_reSubmodule 0)
    let P := sliceProj (e 0) he0
    IsParaSelfAdjoint P ∧
      IsCompactOperator P.toContinuousLinearMap ∧
      AllEigenvaluesStandardStrong P := by
  classical
  intro H e he0 P
  have hre : ∀ n, e n ∈ reSubmodule H := lp2_single_one_mem_reSubmodule
  have he_orth : IsWeakAssocOrthonormal e := by
    rw [isWeakAssocOrthonormal_def, isOctOrthonormal_def]
    refine ⟨⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩, fun p n m ↦ ?_⟩
    · have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
      rw [show e n = lp.single 2 n (1 : DivisionOctonionReal) from rfl,
        lp.norm_single (by norm_num : (0 : ENNReal) < 2), h1]
    · dsimp only
      rw [octInner_eq_real_inner_smul_one (hre n) (hre m),
        show e n = lp.single 2 n (1 : DivisionOctonionReal) from rfl, lp.inner_single_left]
      simp [e, hnm.symm]
    · exact octInnerAssoc_eq_zero_of_mem_reSubmodule_right (hre m) p (e n)
  have he_basis : IsWeakAssocOrthonormalBasis e := by
    rw [isWeakAssocOrthonormalBasis_iff_forall_octInner_eq_zero]
    refine ⟨he_orth, fun y hy ↦ ?_⟩
    refine lp.ext (funext fun n ↦ ?_)
    have hn := hy n
    rw [octInner_lp2_apply] at hn
    have hterm : ∀ k : ℕ, star (e n k) * y k = if k = n then y n else 0 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; simp [e]
      · simp [e, hkn]
    have hsum_ite : (∑' k : ℕ, star (e n k) * y k) = ∑' k : ℕ, (if k = n then y n else 0) :=
      tsum_congr hterm
    rw [hsum_ite, tsum_ite_eq] at hn
    exact hn
  have hP_sa : IsParaSelfAdjoint P := isParaSelfAdjoint_sliceProj (e 0) he0
  have : Module.Finite ℝ DivisionOctonionReal :=
    Module.Finite.of_basis octOrthonormalBasis.toBasis
  have hrange_fin :
      FiniteDimensional ℝ (LinearMap.range (P.toContinuousLinearMap : H →ₗ[ℝ] H)) := by
    have hle :
        LinearMap.range (P.toContinuousLinearMap : H →ₗ[ℝ] H) ≤ octSpan (fun _ : Unit ↦ e 0) := by
      rintro _ ⟨x, rfl⟩
      change P x ∈ octSpan (fun _ : Unit ↦ e 0)
      rw [sliceProj_apply]
      exact v_octSMulRight_mem_octSpan (fun _ : Unit ↦ e 0) () (octInner (e 0) x)
    have : FiniteDimensional ℝ (octSpan (fun _ : Unit ↦ e 0)) := by
      rw [octSpan_eq_span_octBasis]
      exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    exact Submodule.finiteDimensional_of_le hle
  have hP_finrange : (P.toContinuousLinearMap : H →ₗ[ℝ] H).HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr ((Submodule.fg_iff_finiteDimensional _).mpr hrange_fin)
  have hP_cpt : IsCompactOperator P.toContinuousLinearMap :=
    LinearMap.HasFiniteRange.isCompactOperator hP_finrange
  refine ⟨hP_sa, hP_cpt, fun r hr ↦ ?_⟩
  obtain ⟨v, hv_eig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hr
  have hv_ne : v ≠ 0 := hv_eig.right
  have hv_P : P v = r • v := hv_eig.apply_eq_smul
  have hP_eq : P v = e 0 ◃ octInner (e 0) v := sliceProj_apply (e 0) he0 v
  have hin0 : octInner (e 0) (P v) = octInner (e 0) v := by
    rw [hP_eq, octInner_octSMulRight_right, octInnerAssoc_self, sub_zero,
      he_orth.isOctOrthonormal.octInner_self 0, one_mul]
  rw [hv_P, map_smul] at hin0
  by_cases h0 : octInner (e 0) v = 0
  · have hrv : r • v = 0 := by rw [← hv_P, hP_eq, h0, octSMulRight_zero_right]
    have hr0 : r = 0 := (smul_eq_zero.mp hrv).resolve_right hv_ne
    subst hr0
    let sKer : Set H := e '' {n : ℕ | n ≠ 0}
    refine ⟨(isStrongEigenvalue_iff).mpr ⟨e 1, (isStrongEigenpair_iff).mpr
      ⟨reSubmodule_subset_sliceCone (hre 1), he_orth.isOctOrthonormal.ne_zero 1, ?_⟩⟩,
      sKer, ?_, ?_, ?_⟩
    · rw [zero_smul, octSMulRight_zero_right]
      change P (e 1) = 0
      rw [sliceProj_apply, he_orth.isOctOrthonormal.octInner_eq_zero (by decide : (0 : ℕ) ≠ 1),
        octSMulRight_zero_right]
    · rintro _ ⟨n, hn0, rfl⟩
      refine ⟨reSubmodule_subset_sliceCone (hre n), ?_⟩
      rw [zero_smul, octSMulRight_zero_right]
      change P (e n) = 0
      rw [sliceProj_apply, he_orth.isOctOrthonormal.octInner_eq_zero (Ne.symm hn0),
        octSMulRight_zero_right]
    · rw [isOctOrthonormal_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, n, _, rfl⟩; exact he_orth.isOctOrthonormal.norm_eq_one n
      · rintro ⟨_, n, _, rfl⟩ ⟨_, m, _, rfl⟩ hnm
        exact he_orth.isOctOrthonormal.octInner_eq_zero (fun h ↦ hnm (Subtype.ext (congrArg e h)))
    · intro x hx
      rw [mem_octEigenspace_iff, zero_smul, octSMulRight_zero_right] at hx
      have hx0 : octInner (e 0) x = 0 := by
        have hxP : e 0 ◃ octInner (e 0) x = 0 := by simpa [P] using hx
        have hnorm := congr_arg norm hxP
        rw [norm_octSMulRight, he_orth.isOctOrthonormal.norm_eq_one 0, one_mul, norm_zero,
          norm_eq_zero] at hnorm
        exact hnorm
      have hsub : octSpan (Subtype.val : sKer → H) =
          octSpan (fun n : {n : ℕ // n ≠ 0} ↦ e n.1) := by
        rw [octSpan_def, octSpan_def]
        refine le_antisymm ?_ ?_ <;> refine Submodule.span_le.mpr ?_
        · rintro _ ⟨⟨_, n, hn0, rfl⟩, p, rfl⟩
          rw [← octSpan_def]
          exact v_octSMulRight_mem_octSpan (fun n : {n : ℕ // n ≠ 0} ↦ e n.1) ⟨n, hn0⟩ p
        · rintro _ ⟨⟨n, hn0⟩, p, rfl⟩
          rw [← octSpan_def]
          exact v_octSMulRight_mem_octSpan (Subtype.val : sKer → H) ⟨e n, ⟨n, hn0, rfl⟩⟩ p
      rw [hsub]
      have hhasSum := he_basis.hasSum_octInner x
      have hzero0 : e 0 ◃ octInner (e 0) x = 0 := by rw [hx0, octSMulRight_zero_right]
      have hsum_pos : HasSum (fun n : {n : ℕ // n ≠ 0} ↦ e n.1 ◃ octInner (e n.1) x) x := by
        have hsplit := (Finset.hasSum_iff_compl ({0} : Finset ℕ)).mp hhasSum
        have hsplit' : HasSum (fun n : {n : ℕ // n ∉ ({0} : Finset ℕ)} ↦
            e n.1 ◃ octInner (e n.1) x) x := by
          simpa [hzero0] using hsplit
        exact (Equiv.subtypeEquivRight fun n ↦ by simp).hasSum_iff.mp hsplit'
      change Tendsto (fun s : Finset {n : ℕ // n ≠ 0} ↦
          ∑ n ∈ s, e n.1 ◃ octInner (e n.1) x) atTop (𝓝 x) at hsum_pos
      refine mem_closure_of_tendsto hsum_pos ?_
      refine Filter.Eventually.of_forall fun s ↦ ?_
      exact Submodule.sum_mem _ fun n _ ↦ v_octSMulRight_mem_octSpan _ n _
  · have hsub : (r - 1) • octInner (e 0) v = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; exact hin0
    have hr1 : r = 1 := by
      have h := (smul_eq_zero.mp hsub).resolve_right h0
      linarith
    subst hr1
    refine ⟨(isStrongEigenvalue_iff).mpr ⟨e 0, (isStrongEigenpair_iff).mpr
      ⟨he0, he_orth.isOctOrthonormal.ne_zero 0, ?_⟩⟩, {e 0}, fun z hz ↦ ?_, ?_, ?_⟩
    · rw [one_smul, octSMulRight_one,
        sliceProj_apply_of_norm_eq_one he0 (he_orth.isOctOrthonormal.norm_eq_one 0)]
    · rw [Set.mem_singleton_iff.mp hz]
      refine ⟨he0, ?_⟩
      rw [one_smul, octSMulRight_one,
        sliceProj_apply_of_norm_eq_one he0 (he_orth.isOctOrthonormal.norm_eq_one 0)]
    · rw [isOctOrthonormal_def]
      exact ⟨fun z ↦ by rw [z.2]; exact he_orth.isOctOrthonormal.norm_eq_one 0, fun a b hab ↦
        absurd (Subtype.ext (a.2.trans b.2.symm)) hab⟩
    · intro x hx
      rw [mem_octEigenspace_iff, one_smul, octSMulRight_one] at hx
      have hx_eq : x = e 0 ◃ octInner (e 0) x := by simpa [P] using hx.symm
      rw [hx_eq]
      exact Submodule.le_topologicalClosure _
        (v_octSMulRight_mem_octSpan (Subtype.val : ({e 0} : Set H) → H)
          ⟨e 0, Set.mem_singleton _⟩ (octInner (e 0) x))

end NonVacuity

end Papers.arxiv_2512_04707
