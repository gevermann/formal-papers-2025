module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Extensions of Operator-Valued
   Kernels on $\mathbb{F}^{+}_{d}$", arXiv:2510.10935v3, https://arxiv.org/abs/2510.10935v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.RowContraction
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2510_10935.Preliminaries

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Kolmogorov Model, Compressed Shifts, and Shift Consistency

This file formalizes Section 2 of James Tian's preprint *Extensions of Operator-Valued Kernels
on $\mathbb{F}^{+}_{d}$* (`arXiv:2510.10935v3`):

* Construction of the truncated Kolmogorov (reproducing kernel Hilbert) space
  $H^{(N)}_{K}$ (`KolmogorovSpace`) and canonical evaluation embeddings
  $V_{\alpha} : H \to H^{(N)}_{K}$ (`canonVec`) satisfying
  $V^{*}_{\alpha} V_{\beta} = K(\alpha, \beta)$.
* Closed graded subspaces $H^{(N-1)}_{K}$ (`interiorSpace`) and $H^{(N-2)}_{K}$
  (`doubleInteriorSpace`, and `doubleInteriorSubmodule` inside $H^{(N-1)}_{K}$), together with
  the orthogonal projection $P_{N-2}$ (`doubleInteriorProj`).
* Construction of the compressed shifts $B_i := C_i P_{N-2}$ on $H^{(N-1)}_{K}$
  (`interiorShiftOnDouble`, `interiorShift`) as a column contraction under one-step shift
  dominance $K_{\Sigma} \le K$ on $\Lambda_{N-2}$ (and a fortiori on $\Lambda_{N-1}$),
  matching Lemma 2.2 of `arXiv:2510.10935v3`.
* The interior Radon–Nikodym density $A_{N-1} = \sum_{i=1}^{d} B^{*}_{i} B_{i}$
  (`interiorDensity`) satisfying $0 \le A_{N-1} \le I$ and
  $K_{\Sigma}(\alpha, \beta) = V^{*}_{\alpha} A_{N-1} V_{\beta}$ for
  $\alpha, \beta \in \Lambda_{N-2}$ (Corollary 2.3).
* Level-$N$ shift consistency (`IsShiftConsistent`, `IsShiftConsistentFor`), its implication
  $K_{\Sigma} \le K$ on $\Lambda_{N-1}$, the compression identity
  $P_{N-2} (\sum_{i=1}^{d} T^{*}_{i} T_{i}) P_{N-2} = A_{N-1}$, uniqueness under the
  interior–boundary pairing, and standalone derivations of the compression identity from either
  the interior–boundary or boundary–boundary pairing (Definition 2.4 and Remark 2.5).
* A remark (`piecewise_interiorShift_not_well_defined`) illustrating why Lemma 2.2 defines
  $B_i := C_i P_{N-2}$ via the orthogonal projection onto $H^{(N-2)}_{K}$ rather than via a
  piecewise generator rule on the algebraic span $D_{N-1}$.

## Main declarations

* `Papers.arxiv_2510_10935.ballKernelMatrix`, `posSemidef_ballKernelMatrix`,
  `KolmogorovH0`, `KolmogorovSpace`, `canonVec`, `inner_canonVec`,
  `adjoint_canonVec_comp_canonVec`
* `Papers.arxiv_2510_10935.interiorSpan`, `interiorSpace`, `doubleInteriorSpan`,
  `doubleInteriorSpace`, `interiorCanonVec`, `interiorDenseSpan`,
  `doubleInteriorSubmodule`, `doubleInteriorCanonVec`, `doubleInteriorProj`
* `Papers.arxiv_2510_10935.interiorShiftOnDouble`, `interiorShift`,
  `interiorShift_apply_canonVec_of_mem_doubleInterior`,
  `interiorShift_apply_eq_zero_of_mem_orthogonal`, `isColumnContraction_interiorShift`
* `Papers.arxiv_2510_10935.interiorDensity`, `interiorDensity_nonneg`,
  `interiorDensity_le_one`, `shiftedKernel_eq_interiorCanonVec_adjoint_comp_interiorDensity`
* `Papers.arxiv_2510_10935.IsShiftConsistentFor`, `IsShiftConsistent`,
  `isShiftDominatedOn_of_isShiftConsistent`, `interior_step_of_interior_boundary_pairing`,
  `eq_of_interior_boundary_pairing`,
  `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity`,
  `doubleInteriorProj_apply_sum_adjoint_comp_eq_interiorDensity`,
  `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_pairing`,
  `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_bb`
* `Papers.arxiv_2510_10935.piecewise_interiorShift_not_well_defined`

## Source correspondence

* Section 2 of `arXiv:2510.10935v3`:
  - Lemma 2.2: `KolmogorovSpace`, `canonVec`, `interiorSpace`, `doubleInteriorSpace`,
    `doubleInteriorProj`, `interiorShiftOnDouble`, `interiorShift`,
    `isColumnContraction_interiorShift`.
  - Corollary 2.3: `interiorDensity`, `interiorDensity_nonneg`,
    `interiorDensity_le_one`, `shiftedKernel_eq_interiorCanonVec_adjoint_comp_interiorDensity`.
  - Definition 2.4: `IsShiftConsistentFor`, `IsShiftConsistent`,
    `isShiftDominatedOn_of_isShiftConsistent`,
    `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity`,
    `doubleInteriorProj_apply_sum_adjoint_comp_eq_interiorDensity`.
  - Remark 2.5: `interior_step_of_interior_boundary_pairing`, `eq_of_interior_boundary_pairing`,
    `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_pairing`,
    `doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_bb`.
-/

@[expose] public section

namespace Papers.arxiv_2510_10935

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ComplexConjugate InnerProduct InnerProductSpace

/-! ### Truncated Kolmogorov space and canonical vectors -/

section BallKernelMatrix

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator matrix of a kernel `K` restricted to the truncated word ball `ballWords d N`. -/
noncomputable def ballKernelMatrix (d N : ℕ) (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    Matrix (ballWords d N) (ballWords d N) (H →L[ℂ] H) :=
  Matrix.of fun a b : ballWords d N ↦ K a.1 b.1

lemma ballKernelMatrix_def (d N : ℕ) (K : FreeWord d → FreeWord d → (H →L[ℂ] H)) :
    ballKernelMatrix d N K = Matrix.of fun a b : ballWords d N ↦ K a.1 b.1 :=
  rfl

@[simp, grind =]
theorem ballKernelMatrix_apply (d N : ℕ) (K : FreeWord d → FreeWord d → (H →L[ℂ] H))
    (a b : ballWords d N) :
    ballKernelMatrix d N K a b = K a.1 b.1 :=
  rfl

end BallKernelMatrix

section KolmogorovSpace

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive definiteness of `K` on `ballWords d N` gives positive semidefiniteness of the
truncated operator matrix `ballKernelMatrix d N K`. -/
theorem posSemidef_ballKernelMatrix {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn (ballWords d N) K) :
    (ballKernelMatrix d N K).PosSemidef :=
  (isPosDefKernelOn_iff_matrixPosSemidef (ballWords d N) K).mp hK

/-- Pre-Hilbert kernel space underlying the truncated Kolmogorov space $H^{(N)}_{K}$. -/
noncomputable def KolmogorovH0 {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (_hK : IsPosDefKernelOn (ballWords d N) K) : Type _ :=
  RKHS.H₀ (ballKernelMatrix d N K)

/-- Wrap an element of `RKHS.H₀ (ballKernelMatrix d N K)` as an element of `KolmogorovH0 hK`. -/
noncomputable def mkKolmogorovH0 {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (_hK : IsPosDefKernelOn (ballWords d N) K)
    (f : RKHS.H₀ (ballKernelMatrix d N K)) : KolmogorovH0 _hK :=
  f

/-- Unwrap an element of `KolmogorovH0 hK` to `RKHS.H₀ (ballKernelMatrix d N K)`. -/
noncomputable def ofKolmogorovH0 {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (_hK : IsPosDefKernelOn (ballWords d N) K)
    (f : KolmogorovH0 _hK) : RKHS.H₀ (ballKernelMatrix d N K) :=
  f

section KolmogorovInstances

variable {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}

noncomputable instance instSeminormedAddCommGroupKolmogorovH0
    (hK : IsPosDefKernelOn (ballWords d N) K) :
    SeminormedAddCommGroup (KolmogorovH0 hK) :=
  let _ : Fact (ballKernelMatrix d N K).PosSemidef := ⟨posSemidef_ballKernelMatrix hK⟩
  RKHS.instSeminormedAddCommGroupH₀ (𝕜 := ℂ) (X := ballWords d N) (V := H)
    (K := ballKernelMatrix d N K)

noncomputable instance instInnerProductSpaceKolmogorovH0
    (hK : IsPosDefKernelOn (ballWords d N) K) :
    InnerProductSpace ℂ (KolmogorovH0 hK) :=
  let _ : Fact (ballKernelMatrix d N K).PosSemidef := ⟨posSemidef_ballKernelMatrix hK⟩
  RKHS.instInnerProductSpaceH₀ (𝕜 := ℂ) (X := ballWords d N) (V := H)
    (K := ballKernelMatrix d N K)

end KolmogorovInstances

/-- The truncated Kolmogorov (reproducing kernel Hilbert) space $H^{(N)}_{K}$ associated with a
positive-definite kernel `K` on `ballWords d N`. -/
noncomputable abbrev KolmogorovSpace {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
    (hK : IsPosDefKernelOn (ballWords d N) K) :=
  UniformSpace.Completion (KolmogorovH0 hK)

section CanonVec

variable {K : FreeWord d → FreeWord d → (H →L[ℂ] H)}
  (hK : IsPosDefKernelOn (ballWords d N) K)

private lemma inner_kolmogorovH0_def (f g : KolmogorovH0 hK) :
    ⟪f, g⟫_ℂ = (ofKolmogorovH0 hK f).sum fun ⟨y, u⟩ z ↦
      (ofKolmogorovH0 hK g).sum fun ⟨x, v⟩ w ↦
        star z * w * ⟪K x.1 y.1 u, v⟫_ℂ :=
  rfl

private lemma inner_canonH0_left (α : FreeWord d) (hα : α ∈ ballWords d N) (u : H)
    (g : KolmogorovH0 hK) :
    ⟪mkKolmogorovH0 hK (Finsupp.single (⟨α, hα⟩, u) 1), g⟫_ℂ =
      (ofKolmogorovH0 hK g).sum fun ⟨x, v⟩ w ↦ w * ⟪K x.1 α u, v⟫_ℂ := by
  rw [inner_kolmogorovH0_def]
  dsimp only [ofKolmogorovH0, mkKolmogorovH0]
  rw [Finsupp.sum_single_index]
  · simp
  · simp [Finsupp.sum]

private lemma inner_canonH0 (α : FreeWord d) (hα : α ∈ ballWords d N)
    (β : FreeWord d) (hβ : β ∈ ballWords d N) (u v : H) :
    ⟪mkKolmogorovH0 hK (Finsupp.single (⟨α, hα⟩, u) 1),
      mkKolmogorovH0 hK (Finsupp.single (⟨β, hβ⟩, v) 1)⟫_ℂ = ⟪u, K α β v⟫_ℂ := by
  rw [inner_canonH0_left]
  dsimp only [ofKolmogorovH0, mkKolmogorovH0]
  rw [Finsupp.sum_single_index]
  · rw [one_mul, ← hK.isHermitian_apply hβ hα, adjoint_inner_right]
  · simp

/-- The canonical evaluation embedding $V_{\alpha} : H \to H^{(N)}_{K}$ for
$\alpha \in \Lambda_N$. -/
noncomputable def canonVec (α : FreeWord d) (hα : α ∈ ballWords d N) :
    H →L[ℂ] KolmogorovSpace hK :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (mkKolmogorovH0 hK (Finsupp.single (⟨α, hα⟩, u) 1) : KolmogorovSpace hK)
      map_add' := by
        intro u₁ u₂
        refine UniformSpace.Completion.denseRange_coe.eq_of_inner_left ℂ fun g ↦ ?_
        rw [inner_add_left, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
          UniformSpace.Completion.inner_coe, inner_canonH0_left, inner_canonH0_left,
          inner_canonH0_left, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun ⟨x, v⟩ w ↦ ?_
        simp [inner_add_left, mul_add]
      map_smul' := by
        intro c u
        refine UniformSpace.Completion.denseRange_coe.eq_of_inner_left ℂ fun g ↦ ?_
        rw [RingHom.id_apply, inner_smul_left, UniformSpace.Completion.inner_coe,
          UniformSpace.Completion.inner_coe, inner_canonH0_left, inner_canonH0_left,
          Finsupp.mul_sum]
        refine Finsupp.sum_congr fun ⟨x, v⟩ w ↦ ?_
        simp only [map_smul, inner_smul_left]
        ring }
    (√‖K α α‖)
    (by
      intro u
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      have hnorm :
          ‖(mkKolmogorovH0 hK (Finsupp.single (⟨α, hα⟩, u) 1) : KolmogorovSpace hK)‖ ^ 2 =
            (⟪u, K α α u⟫_ℂ).re := by
        rw [UniformSpace.Completion.norm_coe, norm_sq_eq_re_inner (𝕜 := ℂ), inner_canonH0]
        rfl
      change ‖(mkKolmogorovH0 hK (Finsupp.single (⟨α, hα⟩, u) 1) : KolmogorovSpace hK)‖ ^ 2 ≤
        (√‖K α α‖ * ‖u‖) ^ 2
      rw [hnorm]
      calc
        (⟪u, K α α u⟫_ℂ).re ≤ ‖⟪u, K α α u⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖K α α u‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖K α α‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((K α α).le_opNorm u) (norm_nonneg u)
        _ = ‖K α α‖ * ‖u‖ ^ 2 := by ring
        _ = (√‖K α α‖ * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)])

theorem canonVec_apply (α : FreeWord d) (hα : α ∈ ballWords d N) (u : H) :
    canonVec hK α hα u =
      (mkKolmogorovH0 hK (Finsupp.single (⟨α, hα⟩, u) 1) : KolmogorovSpace hK) :=
  rfl

/-- Reproducing inner product formula
$\langle V_{\alpha} u, V_{\beta} v \rangle_{H^{(N)}_{K}} =
\langle u, K(\alpha, \beta) v \rangle_{H}$. -/
@[simp, grind =]
theorem inner_canonVec {α : FreeWord d} (hα : α ∈ ballWords d N)
    {β : FreeWord d} (hβ : β ∈ ballWords d N) (u v : H) :
    ⟪canonVec hK α hα u, canonVec hK β hβ v⟫_ℂ = ⟪u, K α β v⟫_ℂ := by
  rw [canonVec_apply, canonVec_apply, UniformSpace.Completion.inner_coe, inner_canonH0]

/-- Adjoint factorization $V_{\alpha}^{*} V_{\beta} = K(\alpha, \beta)$ on `ballWords d N`. -/
@[simp]
theorem adjoint_canonVec_comp_canonVec {α : FreeWord d} (hα : α ∈ ballWords d N)
    {β : FreeWord d} (hβ : β ∈ ballWords d N) :
    ((canonVec hK α hα)†) ∘L canonVec hK β hβ = K α β := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_canonVec]

theorem canonVec_proof_irrel (α : FreeWord d) (hα₁ hα₂ : α ∈ ballWords d N) :
    canonVec hK α hα₁ = canonVec hK α hα₂ :=
  rfl

/-- The linear span of the canonical vectors $\{ V_{\alpha} u : \alpha \in \Lambda_N, u \in H \}$
inside $H^{(N)}_{K}$. -/
noncomputable def canonVecSpan : Submodule ℂ (KolmogorovSpace hK) :=
  Submodule.span ℂ
    { x | ∃ (α : FreeWord d) (hα : α ∈ ballWords d N) (u : H), canonVec hK α hα u = x }

theorem canonVec_mem_canonVecSpan {α : FreeWord d} (hα : α ∈ ballWords d N) (u : H) :
    canonVec hK α hα u ∈ canonVecSpan hK :=
  Submodule.subset_span ⟨α, hα, u, rfl⟩

/-- The canonical vectors span a dense subspace of $H^{(N)}_{K}$. -/
theorem canonVecSpan_topologicalClosure_eq_top :
    (canonVecSpan hK).topologicalClosure = ⊤ := by
  have hcoe : ∀ f : KolmogorovH0 hK, (f : KolmogorovSpace hK) ∈ canonVecSpan hK := by
    intro f
    have hf : ∀ g : RKHS.H₀ (ballKernelMatrix d N K),
        (mkKolmogorovH0 hK g : KolmogorovSpace hK) ∈ canonVecSpan hK := by
      intro g
      induction g using Finsupp.induction with
      | zero =>
        have hz : mkKolmogorovH0 hK (0 : RKHS.H₀ (ballKernelMatrix d N K)) = 0 := rfl
        rw [hz, UniformSpace.Completion.coe_zero]
        exact (canonVecSpan hK).zero_mem
      | single_add p c s _ _ ih =>
        have hsum :
            (mkKolmogorovH0 hK (Finsupp.single p c + s) : KolmogorovSpace hK) =
              c • canonVec hK p.1.1 p.1.2 p.2 +
                (mkKolmogorovH0 hK s : KolmogorovSpace hK) := by
          have hsingle : Finsupp.single p c = c • Finsupp.single p (1 : ℂ) := by
            ext q
            by_cases hq : p = q
            · subst hq; simp
            · simp [hq]
          have hmk : mkKolmogorovH0 hK (Finsupp.single p c + s) =
              c • mkKolmogorovH0 hK (Finsupp.single p (1 : ℂ)) + mkKolmogorovH0 hK s := by
            change (Finsupp.single p c + s : RKHS.H₀ (ballKernelMatrix d N K)) =
              c • Finsupp.single p (1 : ℂ) + s
            rw [hsingle]
          rw [hmk, UniformSpace.Completion.coe_add, UniformSpace.Completion.coe_smul]
          rfl
        rw [hsum]
        exact (canonVecSpan hK).add_mem
          ((canonVecSpan hK).smul_mem c (canonVec_mem_canonVecSpan hK p.1.2 p.2)) ih
    exact hf (ofKolmogorovH0 hK f)
  have hd : DenseRange ((↑) : KolmogorovH0 hK → KolmogorovSpace hK) :=
    UniformSpace.Completion.denseRange_coe
  have hsub : Set.range ((↑) : KolmogorovH0 hK → KolmogorovSpace hK) ⊆
      (canonVecSpan hK : Set (KolmogorovSpace hK)) := by
    rintro _ ⟨f, rfl⟩
    exact hcoe f
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp (hd.mono hsub)

end CanonVec

end KolmogorovSpace

/-! ### Graded subspaces `H_K^(N-1)` and `H_K^(N-2)` -/

section GradedSubspaces

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hK : IsPosDefKernelOn (ballWords d N) K)

/-- The algebraic linear span $D_{N-1} = \mathrm{span}\{ V_{\alpha} u : \alpha \in \Lambda_{N-1},
u \in H \}$ inside $H^{(N)}_{K}$. -/
noncomputable def interiorSpan : Submodule ℂ (KolmogorovSpace hK) :=
  Submodule.span ℂ
    { x | ∃ (α : FreeWord d) (hα : α ∈ interiorWords d N) (u : H),
      canonVec hK α (interiorWords_subset_ballWords d N hα) u = x }

/-- The closed interior Kolmogorov subspace
$H^{(N-1)}_{K} = \overline{\mathrm{span}}\{ V_{\alpha} u : \alpha \in \Lambda_{N-1}, u \in H \}$
inside $H^{(N)}_{K}$. -/
noncomputable def interiorSpace : Submodule ℂ (KolmogorovSpace hK) :=
  (interiorSpan hK).topologicalClosure

/-- The algebraic linear span of canonical vectors at words in $\Lambda_{N-2}$ inside
$H^{(N)}_{K}$. -/
noncomputable def doubleInteriorSpan : Submodule ℂ (KolmogorovSpace hK) :=
  Submodule.span ℂ
    { x | ∃ (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      canonVec hK α
        (interiorWords_subset_ballWords d N
          (doubleInteriorWords_subset_interiorWords d N hα)) u = x }

/-- The closed double-interior Kolmogorov subspace
$H^{(N-2)}_{K} = \overline{\mathrm{span}}\{ V_{\alpha} u : \alpha \in \Lambda_{N-2}, u \in H \}$
inside $H^{(N)}_{K}$. -/
noncomputable def doubleInteriorSpace : Submodule ℂ (KolmogorovSpace hK) :=
  (doubleInteriorSpan hK).topologicalClosure

theorem isClosed_interiorSpace : IsClosed (interiorSpace hK : Set (KolmogorovSpace hK)) :=
  (interiorSpan hK).isClosed_topologicalClosure

theorem isClosed_doubleInteriorSpace :
    IsClosed (doubleInteriorSpace hK : Set (KolmogorovSpace hK)) :=
  (doubleInteriorSpan hK).isClosed_topologicalClosure

noncomputable instance instCompleteSpaceInteriorSpace : CompleteSpace (interiorSpace hK) :=
  (isClosed_interiorSpace hK).completeSpace_coe

noncomputable instance instCompleteSpaceDoubleInteriorSpace :
    CompleteSpace (doubleInteriorSpace hK) :=
  (isClosed_doubleInteriorSpace hK).completeSpace_coe

theorem doubleInteriorSpan_le_interiorSpan : doubleInteriorSpan hK ≤ interiorSpan hK := by
  refine Submodule.span_mono ?_
  rintro _ ⟨α, hα, u, rfl⟩
  exact ⟨α, doubleInteriorWords_subset_interiorWords d N hα, u, rfl⟩

theorem doubleInteriorSpace_le_interiorSpace : doubleInteriorSpace hK ≤ interiorSpace hK :=
  Submodule.topologicalClosure_mono (doubleInteriorSpan_le_interiorSpan hK)

theorem canonVec_mem_interiorSpan {α : FreeWord d} (hα : α ∈ interiorWords d N) (u : H) :
    canonVec hK α (interiorWords_subset_ballWords d N hα) u ∈ interiorSpan hK :=
  Submodule.subset_span ⟨α, hα, u, rfl⟩

theorem canonVec_mem_interiorSpace {α : FreeWord d} (hα : α ∈ interiorWords d N) (u : H) :
    canonVec hK α (interiorWords_subset_ballWords d N hα) u ∈ interiorSpace hK :=
  Submodule.le_topologicalClosure (interiorSpan hK) (canonVec_mem_interiorSpan hK hα u)

theorem canonVec_mem_doubleInteriorSpan {α : FreeWord d} (hα : α ∈ doubleInteriorWords d N)
    (u : H) :
    canonVec hK α
      (interiorWords_subset_ballWords d N
        (doubleInteriorWords_subset_interiorWords d N hα)) u ∈ doubleInteriorSpan hK :=
  Submodule.subset_span ⟨α, hα, u, rfl⟩

theorem canonVec_mem_doubleInteriorSpace {α : FreeWord d} (hα : α ∈ doubleInteriorWords d N)
    (u : H) :
    canonVec hK α
      (interiorWords_subset_ballWords d N
        (doubleInteriorWords_subset_interiorWords d N hα)) u ∈ doubleInteriorSpace hK :=
  Submodule.le_topologicalClosure (doubleInteriorSpan hK)
    (canonVec_mem_doubleInteriorSpan hK hα u)

/-- The canonical evaluation embedding $V_{\alpha} : H \to H^{(N-1)}_{K}$ for
$\alpha \in \Lambda_{N-1}$. -/
noncomputable def interiorCanonVec (α : FreeWord d) (hα : α ∈ interiorWords d N) :
    H →L[ℂ] interiorSpace hK :=
  (canonVec hK α (interiorWords_subset_ballWords d N hα)).codRestrict
    (interiorSpace hK) (canonVec_mem_interiorSpace hK hα)

@[simp]
theorem coe_interiorCanonVec_apply (α : FreeWord d) (hα : α ∈ interiorWords d N) (u : H) :
    (interiorCanonVec hK α hα u : KolmogorovSpace hK) =
      canonVec hK α (interiorWords_subset_ballWords d N hα) u :=
  rfl

@[grind =]
theorem inner_interiorCanonVec {α : FreeWord d} (hα : α ∈ interiorWords d N)
    {β : FreeWord d} (hβ : β ∈ interiorWords d N) (u v : H) :
    ⟪interiorCanonVec hK α hα u, interiorCanonVec hK β hβ v⟫_ℂ = ⟪u, K α β v⟫_ℂ :=
  inner_canonVec hK (interiorWords_subset_ballWords d N hα)
    (interiorWords_subset_ballWords d N hβ) u v

@[simp]
theorem adjoint_interiorCanonVec_comp_interiorCanonVec {α : FreeWord d}
    (hα : α ∈ interiorWords d N) {β : FreeWord d} (hβ : β ∈ interiorWords d N) :
    ((interiorCanonVec hK α hα)†) ∘L interiorCanonVec hK β hβ = K α β := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_interiorCanonVec]

/-- The dense linear span $D_{N-1}$ regarded as a submodule of $H^{(N-1)}_{K}$. -/
noncomputable def interiorDenseSpan : Submodule ℂ (interiorSpace hK) :=
  Submodule.span ℂ
    { x | ∃ (α : FreeWord d) (hα : α ∈ interiorWords d N) (u : H),
      interiorCanonVec hK α hα u = x }

theorem interiorCanonVec_mem_interiorDenseSpan {α : FreeWord d} (hα : α ∈ interiorWords d N)
    (u : H) :
    interiorCanonVec hK α hα u ∈ interiorDenseSpan hK :=
  Submodule.subset_span ⟨α, hα, u, rfl⟩

theorem interiorDenseSpan_map_subtype :
    (interiorDenseSpan hK).map (interiorSpace hK).subtype = interiorSpan hK := by
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨α, hα, u, rfl⟩
    exact canonVec_mem_interiorSpan hK hα u
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, u, rfl⟩
    exact ⟨interiorCanonVec hK α hα u, interiorCanonVec_mem_interiorDenseSpan hK hα u, rfl⟩

theorem interiorDenseSpan_topologicalClosure_eq_top :
    (interiorDenseSpan hK).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro x hx
  have hx_orth_span : ∀ y ∈ interiorSpan hK, ⟪y, (x : KolmogorovSpace hK)⟫_ℂ = 0 := by
    rw [← interiorDenseSpan_map_subtype]
    rintro _ ⟨y, hy, rfl⟩
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hx y hy)
  let Z : Submodule ℂ (KolmogorovSpace hK) :=
    { carrier := { y | ⟪y, (x : KolmogorovSpace hK)⟫_ℂ = 0 }
      zero_mem' := inner_zero_left _
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, inner_add_left] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, inner_smul_left] at ha ⊢
        rw [ha, mul_zero] }
  have hZ : IsClosed (Z : Set (KolmogorovSpace hK)) :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hle : interiorSpace hK ≤ Z :=
    (interiorSpan hK).topologicalClosure_minimal hx_orth_span hZ
  have hxx : ⟪(x : KolmogorovSpace hK), (x : KolmogorovSpace hK)⟫_ℂ = 0 := hle x.2
  exact Subtype.ext (inner_self_eq_zero.mp hxx)

/-- The subspace $H^{(N-2)}_{K}$ regarded as a closed submodule of $H^{(N-1)}_{K}$. -/
noncomputable def doubleInteriorSubmodule : Submodule ℂ (interiorSpace hK) :=
  (doubleInteriorSpace hK).comap (interiorSpace hK).subtype

theorem mem_doubleInteriorSubmodule_iff {x : interiorSpace hK} :
    x ∈ doubleInteriorSubmodule hK ↔ (x : KolmogorovSpace hK) ∈ doubleInteriorSpace hK :=
  Iff.rfl

theorem isClosed_doubleInteriorSubmodule :
    IsClosed (doubleInteriorSubmodule hK : Set (interiorSpace hK)) :=
  (isClosed_doubleInteriorSpace hK).preimage (interiorSpace hK).subtypeL.continuous

noncomputable instance instCompleteSpaceDoubleInteriorSubmodule :
    CompleteSpace (doubleInteriorSubmodule hK) :=
  (isClosed_doubleInteriorSubmodule hK).completeSpace_coe

theorem interiorCanonVec_mem_doubleInteriorSubmodule {α : FreeWord d}
    (hα : α ∈ doubleInteriorWords d N) (u : H) :
    interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u ∈
      doubleInteriorSubmodule hK :=
  canonVec_mem_doubleInteriorSpace hK hα u

/-- The canonical evaluation embedding $V_{\alpha} : H \to H^{(N-2)}_{K}$ for
$\alpha \in \Lambda_{N-2}$, with codomain `doubleInteriorSubmodule hK`. -/
noncomputable def doubleInteriorCanonVec (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) :
    H →L[ℂ] doubleInteriorSubmodule hK :=
  (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα)).codRestrict
    (doubleInteriorSubmodule hK) (interiorCanonVec_mem_doubleInteriorSubmodule hK hα)

@[simp]
theorem coe_doubleInteriorCanonVec_apply (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N)
    (u : H) :
    (doubleInteriorCanonVec hK α hα u : interiorSpace hK) =
      interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u :=
  rfl

/-- The orthogonal projection $P_{N-2} : H^{(N-1)}_{K} \to H^{(N-1)}_{K}$ onto
$H^{(N-2)}_{K}$. -/
noncomputable def doubleInteriorProj : interiorSpace hK →L[ℂ] interiorSpace hK :=
  (doubleInteriorSubmodule hK).starProjection

lemma doubleInteriorProj_def :
    doubleInteriorProj hK = (doubleInteriorSubmodule hK).starProjection :=
  rfl

theorem doubleInteriorProj_apply (x : interiorSpace hK) :
    doubleInteriorProj hK x = (doubleInteriorSubmodule hK).starProjection x :=
  rfl

end GradedSubspaces

/-! ### Compressed shifts on `H_K^(N-1)` -/

section CompressedShift

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hK : IsPosDefKernelOn (ballWords d N) K)

private noncomputable def doubleInteriorEvalMap :
    (doubleInteriorWords d N →₀ H) →ₗ[ℂ] doubleInteriorSubmodule hK :=
  Finsupp.lsum ℂ fun α : doubleInteriorWords d N ↦
    (doubleInteriorCanonVec hK α.1 α.2).toLinearMap

private noncomputable def shiftedInteriorEvalMap (i : Fin d) :
    (doubleInteriorWords d N →₀ H) →ₗ[ℂ] interiorSpace hK :=
  Finsupp.lsum ℂ fun α : doubleInteriorWords d N ↦
    (interiorCanonVec hK (α.1 * FreeMonoid.of i)
      (mem_interiorWords_mul_of_mem_doubleInteriorWords α.2 i)).toLinearMap

private lemma denseRange_doubleInteriorEvalMap :
    DenseRange (doubleInteriorEvalMap hK) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  let ι : doubleInteriorSubmodule hK →ₗᵢ[ℂ] KolmogorovSpace hK :=
    (interiorSpace hK).subtypeₗᵢ.comp (doubleInteriorSubmodule hK).subtypeₗᵢ
  have hx : (ι x : KolmogorovSpace hK) ∈ ((doubleInteriorSpan hK).topologicalClosure :
      Set (KolmogorovSpace hK)) := x.2
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
  obtain ⟨y, hy_span, hy_dist⟩ := hx ε hε
  have hspan_le : doubleInteriorSpan hK ≤
      (doubleInteriorEvalMap hK).range.map ι.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, u, rfl⟩
    refine ⟨doubleInteriorCanonVec hK α hα u, ?_, rfl⟩
    exact ⟨Finsupp.single ⟨α, hα⟩ u, by simp [doubleInteriorEvalMap]⟩
  obtain ⟨z, ⟨g, rfl⟩, rfl⟩ := hspan_le hy_span
  refine ⟨g, ?_⟩
  rwa [← ι.isometry.dist_eq]

private lemma sum_norm_sq_shiftedInteriorEvalMap_le
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    (g : doubleInteriorWords d N →₀ H) :
    ∑ i : Fin d, ‖shiftedInteriorEvalMap hK i g‖ ^ 2 ≤ ‖doubleInteriorEvalMap hK g‖ ^ 2 := by
  let s : Finset (doubleInteriorWords d N) := g.support
  let m : ℕ := s.card
  let eqv : Fin m ≃ s := s.equivFin.symm
  let α : Fin m → FreeWord d := fun j ↦ (eqv j).1.1
  let hα : ∀ j, α j ∈ doubleInteriorWords d N := fun j ↦ (eqv j).1.2
  let u : Fin m → H := fun j ↦ g (eqv j).1
  have he : doubleInteriorEvalMap hK g =
      ∑ j : Fin m, doubleInteriorCanonVec hK (α j) (hα j) (u j) := by
    change (g.sum fun a w ↦ doubleInteriorCanonVec hK a.1 a.2 w) = _
    rw [Finsupp.sum, ← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp eqv (fun x : s ↦
      doubleInteriorCanonVec hK x.1.1 x.1.2 (g x.1))).symm
  have hf : ∀ i : Fin d, shiftedInteriorEvalMap hK i g =
      ∑ j : Fin m, interiorCanonVec hK (α j * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords (hα j) i) (u j) := by
    intro i
    change (g.sum fun a w ↦ interiorCanonVec hK (a.1 * FreeMonoid.of i)
      (mem_interiorWords_mul_of_mem_doubleInteriorWords a.2 i) w) = _
    rw [Finsupp.sum, ← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp eqv (fun x : s ↦ interiorCanonVec hK (x.1.1 * FreeMonoid.of i)
      (mem_interiorWords_mul_of_mem_doubleInteriorWords x.1.2 i) (g x.1))).symm
  have hnorm_e : ‖doubleInteriorEvalMap hK g‖ ^ 2 =
      (∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), he, sum_inner, RCLike.re_to_complex]
    simp only [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    change (⟪(doubleInteriorCanonVec hK (α j) (hα j) (u j) : KolmogorovSpace hK),
      (doubleInteriorCanonVec hK (α k) (hα k) (u k) : KolmogorovSpace hK)⟫_ℂ) = _
    exact inner_interiorCanonVec hK (doubleInteriorWords_subset_interiorWords d N (hα j))
      (doubleInteriorWords_subset_interiorWords d N (hα k)) (u j) (u k)
  have hnorm_f : ∀ i : Fin d, ‖shiftedInteriorEvalMap hK i g‖ ^ 2 =
      (∑ j : Fin m, ∑ k : Fin m,
        ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ).re := by
    intro i
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hf i, sum_inner, RCLike.re_to_complex]
    simp only [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact inner_interiorCanonVec hK
      (mem_interiorWords_mul_of_mem_doubleInteriorWords (hα j) i)
      (mem_interiorWords_mul_of_mem_doubleInteriorWords (hα k) i) (u j) (u k)
  have hsum_f : ∑ i : Fin d, ‖shiftedInteriorEvalMap hK i g‖ ^ 2 =
      (∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel K (α j) (α k) (u k)⟫_ℂ).re := by
    simp_rw [hnorm_f, ← Complex.re_sum]
    congr 1
    calc
      ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
          ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ
        = ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ :=
          Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel K (α j) (α k) (u k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_shiftedKernel_right]
  rw [hsum_f, hnorm_e]
  exact hdom.re_inner_sum_le hα u

private lemma norm_shiftedInteriorEvalMap_le
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d)
    (g : doubleInteriorWords d N →₀ H) :
    ‖shiftedInteriorEvalMap hK i g‖ ≤ ‖doubleInteriorEvalMap hK g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc
    ‖shiftedInteriorEvalMap hK i g‖ ^ 2 ≤
        ∑ j : Fin d, ‖shiftedInteriorEvalMap hK j g‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖shiftedInteriorEvalMap hK j g‖)
        (Finset.mem_univ i)
    _ ≤ ‖doubleInteriorEvalMap hK g‖ ^ 2 :=
      sum_norm_sq_shiftedInteriorEvalMap_le hK hdom g

private lemma ker_doubleInteriorEvalMap_le_ker_shiftedInteriorEvalMap
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d) :
    LinearMap.ker (doubleInteriorEvalMap hK) ≤ LinearMap.ker (shiftedInteriorEvalMap hK i) := by
  intro g hg
  rw [LinearMap.mem_ker] at hg ⊢
  have hnorm : ‖shiftedInteriorEvalMap hK i g‖ ≤ 0 := by
    simpa [hg] using norm_shiftedInteriorEvalMap_le hK hdom i g
  exact norm_le_zero_iff.mp hnorm

/-- The well-defined bounded shift operator $B^{(0)}_{i} : H^{(N-2)}_{K} \to H^{(N-1)}_{K}$
sending $V_{\alpha} u \mapsto V_{\alpha i} u$ for $\alpha \in \Lambda_{N-2}$, constructed under
shift dominance on $\Lambda_{N-2}$. -/
@[no_expose]
noncomputable def interiorShiftOnDouble
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d) :
    doubleInteriorSubmodule hK →L[ℂ] interiorSpace hK :=
  let e := doubleInteriorEvalMap hK
  let f := shiftedInteriorEvalMap hK i
  let hker := ker_doubleInteriorEvalMap_le_ker_shiftedInteriorEvalMap hK hdom i
  let q : e.range →L[ℂ] interiorSpace hK :=
    (((LinearMap.ker e).liftQ f hker).comp
      e.quotKerEquivRange.symm.toLinearMap).mkContinuous 1 (by
        rintro ⟨_, g, rfl⟩
        rw [one_mul]
        have hq : e.quotKerEquivRange.symm ⟨e g, LinearMap.mem_range_self e g⟩ = e.ker.mkQ g :=
          e.quotKerEquivRange.symm_apply_apply (e.ker.mkQ g)
        change ‖(e.ker.liftQ f hker) (e.quotKerEquivRange.symm ⟨e g, _⟩)‖ ≤ ‖e g‖
        rw [hq, Submodule.mkQ_apply, Submodule.liftQ_apply]
        exact norm_shiftedInteriorEvalMap_le hK hdom i g)
  q.extend e.range.subtypeL

private lemma denseRange_doubleInteriorEvalMap_subtypeL :
    DenseRange (doubleInteriorEvalMap hK).range.subtypeL := by
  rw [DenseRange]
  have hset : Set.range ((doubleInteriorEvalMap hK).range.subtypeL) =
      Set.range (doubleInteriorEvalMap hK) := by
    ext z
    simp
  rw [hset]
  exact denseRange_doubleInteriorEvalMap hK

private lemma interiorShiftOnDouble_apply_evalMap
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d)
    (g : doubleInteriorWords d N →₀ H) :
    interiorShiftOnDouble hK hdom i (doubleInteriorEvalMap hK g) =
      shiftedInteriorEvalMap hK i g := by
  let e := doubleInteriorEvalMap hK
  let f := shiftedInteriorEvalMap hK i
  let hker := ker_doubleInteriorEvalMap_le_ker_shiftedInteriorEvalMap hK hdom i
  change (ContinuousLinearMap.extend _ e.range.subtypeL) (e g) = f g
  have hsub : e g = e.range.subtypeL ⟨e g, LinearMap.mem_range_self e g⟩ := rfl
  rw [hsub, ContinuousLinearMap.extend_eq _ (denseRange_doubleInteriorEvalMap_subtypeL hK)
    isUniformEmbedding_subtype_val.isUniformInducing]
  have hq : e.quotKerEquivRange.symm ⟨e g, LinearMap.mem_range_self e g⟩ = e.ker.mkQ g :=
    e.quotKerEquivRange.symm_apply_apply (e.ker.mkQ g)
  change (e.ker.liftQ f hker) (e.quotKerEquivRange.symm ⟨e g, _⟩) = f g
  rw [hq, Submodule.mkQ_apply, Submodule.liftQ_apply]

@[simp]
theorem interiorShiftOnDouble_apply_doubleInteriorCanonVec
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d)
    {α : FreeWord d} (hα : α ∈ doubleInteriorWords d N) (u : H) :
    interiorShiftOnDouble hK hdom i (doubleInteriorCanonVec hK α hα u) =
      interiorCanonVec hK (α * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u := by
  have he : doubleInteriorEvalMap hK (Finsupp.single ⟨α, hα⟩ u) =
      doubleInteriorCanonVec hK α hα u := by
    simp [doubleInteriorEvalMap]
  have hf : shiftedInteriorEvalMap hK i (Finsupp.single ⟨α, hα⟩ u) =
      interiorCanonVec hK (α * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u := by
    simp [shiftedInteriorEvalMap]
  rw [← he, ← hf]
  exact interiorShiftOnDouble_apply_evalMap hK hdom i (Finsupp.single ⟨α, hα⟩ u)

theorem sum_norm_sq_interiorShiftOnDouble_le
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    (y : doubleInteriorSubmodule hK) :
    ∑ i : Fin d, ‖interiorShiftOnDouble hK hdom i y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  refine (denseRange_doubleInteriorEvalMap hK).induction_on y ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro g
    simp_rw [interiorShiftOnDouble_apply_evalMap hK hdom]
    exact sum_norm_sq_shiftedInteriorEvalMap_le hK hdom g

/-- The compressed shift $B_i := B^{(0)}_{i} \circ P_{N-2} : H^{(N-1)}_{K} \to H^{(N-1)}_{K}$
for $i = 1, \dots, d$. -/
noncomputable def interiorShift
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d) :
    interiorSpace hK →L[ℂ] interiorSpace hK :=
  (interiorShiftOnDouble hK hdom i) ∘L (doubleInteriorSubmodule hK).orthogonalProjectionOnto

lemma interiorShift_def
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d) :
    interiorShift hK hdom i =
      (interiorShiftOnDouble hK hdom i) ∘L (doubleInteriorSubmodule hK).orthogonalProjectionOnto :=
  rfl

theorem interiorShift_apply_canonVec_of_mem_doubleInterior
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d)
    {α : FreeWord d} (hα : α ∈ doubleInteriorWords d N) (u : H) :
    interiorShift hK hdom i
        (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
      interiorCanonVec hK (α * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u := by
  rw [interiorShift, comp_apply]
  change interiorShiftOnDouble hK hdom i
    ((doubleInteriorSubmodule hK).orthogonalProjectionOnto
      ((doubleInteriorCanonVec hK α hα u : interiorSpace hK))) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact interiorShiftOnDouble_apply_doubleInteriorCanonVec hK hdom i hα u

theorem interiorShift_apply_eq_zero_of_mem_orthogonal
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d)
    {z : interiorSpace hK} (hz : z ∈ (doubleInteriorSubmodule hK)ᗮ) :
    interiorShift hK hdom i z = 0 := by
  rw [interiorShift, comp_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hz, map_zero]

@[simp]
theorem interiorShift_apply_doubleInteriorProj
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (i : Fin d)
    (x : interiorSpace hK) :
    interiorShift hK hdom i (doubleInteriorProj hK x) = interiorShift hK hdom i x := by
  rw [interiorShift, comp_apply, comp_apply, doubleInteriorProj, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem sum_norm_sq_interiorShift_le
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) (x : interiorSpace hK) :
    ∑ i : Fin d, ‖interiorShift hK hdom i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  calc
    ∑ i : Fin d, ‖interiorShift hK hdom i x‖ ^ 2 =
        ∑ i : Fin d, ‖interiorShiftOnDouble hK hdom i
          ((doubleInteriorSubmodule hK).orthogonalProjectionOnto x)‖ ^ 2 := rfl
    _ ≤ ‖(doubleInteriorSubmodule hK).orthogonalProjectionOnto x‖ ^ 2 :=
      sum_norm_sq_interiorShiftOnDouble_le hK hdom _
    _ ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((doubleInteriorSubmodule hK).norm_orthogonalProjectionOnto_apply_le x) 2

/-- **Contractivity of the compressed shift model**: under $K_{\Sigma} \le K$ on
$\Lambda_{N-2}$ (in particular when $K_{\Sigma} \le K$ on $\Lambda_{N-1}$), the compressed shift
tuple $B = (B_1, \dots, B_d)$ is a column contraction on $H^{(N-1)}_{K}$, i.e.
$\sum_{i=1}^{d} B^{*}_{i} B_{i} \le I_{H^{(N-1)}_{K}}$. -/
theorem isColumnContraction_interiorShift
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) :
    OperatorDilation.IsColumnContraction (interiorShift hK hdom) :=
  (OperatorDilation.isColumnContraction_iff_sum_norm_sq_le _).mpr
    (sum_norm_sq_interiorShift_le hK hdom)

end CompressedShift

/-! ### Interior Radon-Nikodym density `A_{N-1}` -/

section InteriorDensity

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hK : IsPosDefKernelOn (ballWords d N) K)

/-- The interior Radon–Nikodym density
$A_{N-1} := \sum_{i=1}^{d} B^{*}_{i} B_{i} \in \mathcal{L}(H^{(N-1)}_{K})$. -/
noncomputable def interiorDensity
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) :
    interiorSpace hK →L[ℂ] interiorSpace hK :=
  ∑ i : Fin d, ((interiorShift hK hdom i)†) ∘L interiorShift hK hdom i

lemma interiorDensity_def
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) :
    interiorDensity hK hdom =
      ∑ i : Fin d, ((interiorShift hK hdom i)†) ∘L interiorShift hK hdom i :=
  rfl

/-- Positivity $0 \le A_{N-1}$. -/
theorem interiorDensity_nonneg
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) :
    0 ≤ interiorDensity hK hdom := by
  rw [interiorDensity_def]
  exact Finset.sum_nonneg fun i _ ↦
    (nonneg_iff_isPositive).mpr (isPositive_adjoint_comp_self (interiorShift hK hdom i))

/-- Upper bound $A_{N-1} \le I_{H^{(N-1)}_{K}}$. -/
theorem interiorDensity_le_one
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K) :
    interiorDensity hK hdom ≤ 1 :=
  (OperatorDilation.isColumnContraction_iff _).mp (isColumnContraction_interiorShift hK hdom)

/-- **Interior density formula**: for all $\alpha, \beta \in \Lambda_{N-2}$,
$K_{\Sigma}(\alpha, \beta) = V^{*}_{\alpha} A_{N-1} V_{\beta}$. -/
theorem shiftedKernel_eq_interiorCanonVec_adjoint_comp_interiorDensity
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {α : FreeWord d} (hα : α ∈ doubleInteriorWords d N)
    {β : FreeWord d} (hβ : β ∈ doubleInteriorWords d N) :
    shiftedKernel K α β =
      ((interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα))†) ∘L
        interiorDensity hK hdom ∘L
        interiorCanonVec hK β (doubleInteriorWords_subset_interiorWords d N hβ) := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_right, interiorDensity_def, sum_apply,
    inner_sum, inner_shiftedKernel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, adjoint_inner_right,
    interiorShift_apply_canonVec_of_mem_doubleInterior hK hdom i hα u,
    interiorShift_apply_canonVec_of_mem_doubleInterior hK hdom i hβ v,
    inner_interiorCanonVec]

end InteriorDensity

/-! ### Level-N shift consistency and compression identity -/

section ShiftConsistency

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hK : IsPosDefKernelOn (ballWords d N) K)

/-- Witness predicate stating that a tuple $T = (T_1, \dots, T_d)$ on $H^{(N-1)}_{K}$
satisfies the level-$N$ shift-consistency conditions. -/
def IsShiftConsistentFor (T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK) : Prop :=
  OperatorDilation.IsColumnContraction T ∧
    (∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
        interiorCanonVec hK (α * FreeMonoid.of i)
          (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u) ∧
    (∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
        (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK),
        (T i (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K α (β * FreeMonoid.of i) v⟫_ℂ) ∧
    (∀ (i j : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
        (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
      ⟪(T i (interiorCanonVec hK α hα u) : KolmogorovSpace hK),
        (T j (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K (α * FreeMonoid.of i) (β * FreeMonoid.of j) v⟫_ℂ)

/-- **Shift consistency**: the boundary data of `K` at level $N$ are shift
consistent if there exists a column contraction $T = (T_1, \dots, T_d)$ on $H^{(N-1)}_{K}$
extending the interior action on $\Lambda_{N-2}$ and matching the interior–boundary and
boundary–boundary pairings on $\Lambda_{N-1}$. -/
def IsShiftConsistent : Prop :=
  ∃ T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK, IsShiftConsistentFor hK T

lemma isShiftConsistentFor_def (T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK) :
    IsShiftConsistentFor hK T ↔
      OperatorDilation.IsColumnContraction T ∧
        (∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
          T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
            interiorCanonVec hK (α * FreeMonoid.of i)
              (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u) ∧
        (∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
            (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
          ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK),
            (T i (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
            ⟪u, K α (β * FreeMonoid.of i) v⟫_ℂ) ∧
        (∀ (i j : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
            (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
          ⟪(T i (interiorCanonVec hK α hα u) : KolmogorovSpace hK),
            (T j (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
            ⟪u, K (α * FreeMonoid.of i) (β * FreeMonoid.of j) v⟫_ℂ) :=
  Iff.rfl

lemma isShiftConsistent_def :
    IsShiftConsistent hK ↔
      ∃ T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK, IsShiftConsistentFor hK T :=
  Iff.rfl

/-- Shift consistency at level $N$ automatically implies one-step shift dominance
$K_{\Sigma} \le K$ on $\Lambda_{N-1}$. -/
theorem isShiftDominatedOn_of_isShiftConsistent (hsc : IsShiftConsistent hK) :
    IsShiftDominatedOn (interiorWords d N) K := by
  obtain ⟨T, hT_col, _, _, hT_bb⟩ := hsc
  intro m α hα u
  let x : interiorSpace hK := ∑ j : Fin m, interiorCanonVec hK (α j) (hα j) (u j)
  have hKsum : ∑ j : Fin m, ∑ k : Fin m, ⟪u j, K (α j) (α k) (u k)⟫_ℂ = ⟪x, x⟫_ℂ := by
    dsimp only [x]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (inner_interiorCanonVec hK (hα j) (hα k) (u j) (u k)).symm
  have hSsum :
      ∑ j : Fin m, ∑ k : Fin m, ⟪u j, shiftedKernel K (α j) (α k) (u k)⟫_ℂ =
        ∑ i : Fin d, ⟪T i x, T i x⟫_ℂ := by
    simp_rw [inner_shiftedKernel_right]
    calc
      ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin d,
          ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ
        = ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
            ⟪u j, K (α j * FreeMonoid.of i) (α k * FreeMonoid.of i) (u k)⟫_ℂ :=
          Finset.sum_comm
      _ = ∑ i : Fin d, ∑ j : Fin m, ∑ k : Fin m,
            ⟪T i (interiorCanonVec hK (α j) (hα j) (u j)),
              T i (interiorCanonVec hK (α k) (hα k) (u k))⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          exact (hT_bb i i (α j) (hα j) (α k) (hα k) (u j) (u k)).symm
      _ = ∑ i : Fin d, ⟪T i x, T i x⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [x]
          simp_rw [map_sum, sum_inner, inner_sum]
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib, hKsum, hSsum,
    inner_self_eq_norm_sq_to_K]
  have hle : ∑ i : Fin d, ‖T i x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    (OperatorDilation.isColumnContraction_iff_sum_norm_sq_le T).mp hT_col x
  have hleC : ((∑ i : Fin d, ‖T i x‖ ^ 2 : ℝ) : ℂ) ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) :=
    Complex.real_le_real.mpr hle
  push_cast at hleC
  exact sub_nonneg.mpr hleC

private lemma eq_zero_of_inner_interiorCanonVec_eq_zero {w : interiorSpace hK}
    (hw : ∀ (α : FreeWord d) (hα : α ∈ interiorWords d N) (u : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK), (w : KolmogorovSpace hK)⟫_ℂ = 0) :
    w = 0 := by
  let Z : Submodule ℂ (interiorSpace hK) :=
    { carrier := { y | ⟪y, w⟫_ℂ = 0 }
      zero_mem' := inner_zero_left _
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, inner_add_left] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, inner_smul_left] at ha ⊢
        rw [ha, mul_zero] }
  have hle_span : interiorDenseSpan hK ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, u, rfl⟩
    exact hw α hα u
  have hZ : IsClosed (Z : Set (interiorSpace hK)) :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have htop : ⊤ ≤ Z := by
    rw [← interiorDenseSpan_topologicalClosure_eq_top hK]
    exact (interiorDenseSpan hK).topologicalClosure_minimal hle_span hZ
  exact inner_self_eq_zero.mp (htop trivial)

/-- Any operator tuple $T = (T_1, \dots, T_d)$ on $H^{(N-1)}_{K}$ matching the
interior–boundary pairing on $\Lambda_{N-1}$ automatically extends the forward shift action
$T_i V_{\alpha} u = V_{\alpha i} u$ for all $\alpha \in \Lambda_{N-2}$ and $u \in H$. -/
theorem interior_step_of_interior_boundary_pairing
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT_ib : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
      (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK),
        (T i (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K α (β * FreeMonoid.of i) v⟫_ℂ)
    (i : Fin d) {α : FreeWord d} (hα : α ∈ doubleInteriorWords d N) (u : H) :
    T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
      interiorCanonVec hK (α * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u := by
  refine eq_of_sub_eq_zero (eq_zero_of_inner_interiorCanonVec_eq_zero hK fun γ hγ w ↦ ?_)
  have h1 : ⟪(interiorCanonVec hK γ hγ w : KolmogorovSpace hK),
      (T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) :
        KolmogorovSpace hK)⟫_ℂ =
      ⟪w, K γ (α * FreeMonoid.of i) u⟫_ℂ :=
    hT_ib i γ hγ α (doubleInteriorWords_subset_interiorWords d N hα) w u
  have h2 : ⟪(interiorCanonVec hK γ hγ w : KolmogorovSpace hK),
      (interiorCanonVec hK (α * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u :
        KolmogorovSpace hK)⟫_ℂ =
      ⟪w, K γ (α * FreeMonoid.of i) u⟫_ℂ :=
    inner_interiorCanonVec hK hγ (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) w u
  change ⟪interiorCanonVec hK γ hγ w,
    T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) -
      interiorCanonVec hK (α * FreeMonoid.of i)
        (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u⟫_ℂ = 0
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (h1.trans h2.symm)

/-- **Uniqueness under the interior–boundary pairing**: any two operator tuples
$T_1, T_2$ on $H^{(N-1)}_{K}$ satisfying the same interior–boundary inner-product identity on
$\Lambda_{N-1}$ coincide. -/
theorem eq_of_interior_boundary_pairing
    {T₁ T₂ : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT₁ : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
      (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK),
        (T₁ i (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K α (β * FreeMonoid.of i) v⟫_ℂ)
    (hT₂ : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
      (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK),
        (T₂ i (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K α (β * FreeMonoid.of i) v⟫_ℂ) :
    T₁ = T₂ := by
  funext i
  ext1 x
  have hgen : ∀ (β : FreeWord d) (hβ : β ∈ interiorWords d N) (v : H),
      T₁ i (interiorCanonVec hK β hβ v) = T₂ i (interiorCanonVec hK β hβ v) := by
    intro β hβ v
    refine eq_of_sub_eq_zero (eq_zero_of_inner_interiorCanonVec_eq_zero hK fun α hα u ↦ ?_)
    change ⟪interiorCanonVec hK α hα u,
      T₁ i (interiorCanonVec hK β hβ v) - T₂ i (interiorCanonVec hK β hβ v)⟫_ℂ = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr ((hT₁ i α hα β hβ u v).trans (hT₂ i α hα β hβ u v).symm)
  let E : Submodule ℂ (interiorSpace hK) :=
    { carrier := { z | T₁ i z = T₂ i z }
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        rw [ha, hb]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
        rw [ha] }
  have hle_span : interiorDenseSpan hK ≤ E := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨β, hβ, v, rfl⟩
    exact hgen β hβ v
  have hE : IsClosed (E : Set (interiorSpace hK)) :=
    isClosed_eq (T₁ i).continuous (T₂ i).continuous
  have htop : ⊤ ≤ E := by
    rw [← interiorDenseSpan_topologicalClosure_eq_top hK]
    exact (interiorDenseSpan hK).topologicalClosure_minimal hle_span hE
  exact htop trivial

private lemma eq_interiorShift_on_doubleInterior_of_step
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT_step : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
        interiorCanonVec hK (α * FreeMonoid.of i)
          (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u)
    (i : Fin d) (y : doubleInteriorSubmodule hK) :
    T i y = interiorShift hK hdom i y := by
  have hcont : Continuous (fun z : doubleInteriorSubmodule hK ↦ T i (z : interiorSpace hK)) :=
    (T i).continuous.comp (doubleInteriorSubmodule hK).subtypeL.continuous
  have hcont' : Continuous
      (fun z : doubleInteriorSubmodule hK ↦ interiorShift hK hdom i (z : interiorSpace hK)) :=
    (interiorShift hK hdom i).continuous.comp (doubleInteriorSubmodule hK).subtypeL.continuous
  refine (denseRange_doubleInteriorEvalMap hK).induction_on y (isClosed_eq hcont hcont') ?_
  intro g
  change T i (doubleInteriorEvalMap hK g : interiorSpace hK) =
    interiorShift hK hdom i (doubleInteriorEvalMap hK g : interiorSpace hK)
  have hsum : (doubleInteriorEvalMap hK g : interiorSpace hK) =
      g.sum fun a u ↦
        interiorCanonVec hK a.1 (doubleInteriorWords_subset_interiorWords d N a.2) u := by
    change ((g.sum fun a u ↦ doubleInteriorCanonVec hK a.1 a.2 u : doubleInteriorSubmodule hK) :
      interiorSpace hK) = _
    rw [Finsupp.sum, Finsupp.sum, Submodule.coe_sum]
    rfl
  rw [hsum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun a _ ↦ ?_
  rw [hT_step i a.1 a.2 (g a),
    interiorShift_apply_canonVec_of_mem_doubleInterior hK hdom i a.2 (g a)]

private lemma doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_step
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT_step : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N) (u : H),
      T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) =
        interiorCanonVec hK (α * FreeMonoid.of i)
          (mem_interiorWords_mul_of_mem_doubleInteriorWords hα i) u) :
    doubleInteriorProj hK ∘L (∑ i : Fin d, ((T i)†) ∘L T i) ∘L doubleInteriorProj hK =
      interiorDensity hK hdom := by
  ext1
  refine ext_inner_left ℂ fun x ↦ ?_
  rename_i y
  rw [comp_apply, comp_apply, doubleInteriorProj, ← Submodule.inner_starProjection_left_eq_right,
    sum_apply, inner_sum, interiorDensity_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, adjoint_inner_right, comp_apply, adjoint_inner_right]
  have hx : (doubleInteriorSubmodule hK).starProjection x ∈ doubleInteriorSubmodule hK :=
    Submodule.starProjection_apply_mem _ x
  have hy : (doubleInteriorSubmodule hK).starProjection y ∈ doubleInteriorSubmodule hK :=
    Submodule.starProjection_apply_mem _ y
  change ⟪T i ((⟨(doubleInteriorSubmodule hK).starProjection x, hx⟩ :
      doubleInteriorSubmodule hK) : interiorSpace hK),
    T i ((⟨(doubleInteriorSubmodule hK).starProjection y, hy⟩ :
      doubleInteriorSubmodule hK) : interiorSpace hK)⟫_ℂ = _
  rw [eq_interiorShift_on_doubleInterior_of_step hK hdom hT_step i
      ⟨(doubleInteriorSubmodule hK).starProjection x, hx⟩,
    eq_interiorShift_on_doubleInterior_of_step hK hdom hT_step i
      ⟨(doubleInteriorSubmodule hK).starProjection y, hy⟩]
  change ⟪interiorShift hK hdom i (doubleInteriorProj hK x),
    interiorShift hK hdom i (doubleInteriorProj hK y)⟫_ℂ = _
  rw [interiorShift_apply_doubleInteriorProj, interiorShift_apply_doubleInteriorProj]

/-- **Compression identity**: for any shift-consistent tuple $T = (T_1, \dots, T_d)$ on
$H^{(N-1)}_{K}$, the compression of $\sum_{i=1}^{d} T^{*}_{i} T_{i}$ to $H^{(N-2)}_{K}$
coincides with the interior density $A_{N-1} = \sum_{i=1}^{d} B^{*}_{i} B_{i}$. -/
theorem doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT : IsShiftConsistentFor hK T) :
    doubleInteriorProj hK ∘L (∑ i : Fin d, ((T i)†) ∘L T i) ∘L doubleInteriorProj hK =
      interiorDensity hK hdom :=
  doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_step hK hdom hT.2.1

/-- Pointwise compression identity on elements of $H^{(N-2)}_{K}$: for every
$x \in H^{(N-2)}_{K}$, $P_{N-2} (\sum_{i=1}^{d} T^{*}_{i} T_{i}) x = A_{N-1} x$. -/
theorem doubleInteriorProj_apply_sum_adjoint_comp_eq_interiorDensity
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT : IsShiftConsistentFor hK T) {x : interiorSpace hK}
    (hx : x ∈ doubleInteriorSubmodule hK) :
    doubleInteriorProj hK ((∑ i : Fin d, ((T i)†) ∘L T i) x) =
      interiorDensity hK hdom x := by
  have hcomp := congrArg (fun L : interiorSpace hK →L[ℂ] interiorSpace hK ↦ L x)
    (doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity hK hdom hT)
  have hpx : doubleInteriorProj hK x = x :=
    (Submodule.starProjection_eq_self_iff).mpr hx
  simpa only [comp_apply, hpx] using hcomp

/-- **Compression identity from the interior–boundary pairing**: any operator tuple
$T = (T_1, \dots, T_d)$ on $H^{(N-1)}_{K}$ matching the interior–boundary pairing on
$\Lambda_{N-1}$ satisfies
$P_{N-2} (\sum_{i=1}^{d} T^{*}_{i} T_{i}) P_{N-2} = A_{N-1}$, without assuming
contractivity of $T$ or the boundary–boundary pairing. -/
theorem doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_pairing
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT_ib : ∀ (i : Fin d) (α : FreeWord d) (hα : α ∈ interiorWords d N)
      (β : FreeWord d) (hβ : β ∈ interiorWords d N) (u v : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK),
        (T i (interiorCanonVec hK β hβ v) : KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K α (β * FreeMonoid.of i) v⟫_ℂ) :
    doubleInteriorProj hK ∘L (∑ i : Fin d, ((T i)†) ∘L T i) ∘L doubleInteriorProj hK =
      interiorDensity hK hdom :=
  doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_step hK hdom
    (fun i _ hα u ↦ interior_step_of_interior_boundary_pairing hK hT_ib i hα u)

/-- **Compression identity from the boundary–boundary pairing**: any operator tuple
$T = (T_1, \dots, T_d)$ on $H^{(N-1)}_{K}$ matching the boundary–boundary inner-product identity
on $\Lambda_{N-2}$ satisfies
$P_{N-2} (\sum_{i=1}^{d} T^{*}_{i} T_{i}) P_{N-2} = A_{N-1}$ via the interior density formula for
$K_{\Sigma}$. -/
theorem doubleInteriorProj_comp_sum_adjoint_comp_eq_interiorDensity_of_bb
    (hdom : IsShiftDominatedOn (doubleInteriorWords d N) K)
    {T : Fin d → interiorSpace hK →L[ℂ] interiorSpace hK}
    (hT_bb : ∀ (i j : Fin d) (α : FreeWord d) (hα : α ∈ doubleInteriorWords d N)
      (β : FreeWord d) (hβ : β ∈ doubleInteriorWords d N) (u v : H),
      ⟪(T i (interiorCanonVec hK α (doubleInteriorWords_subset_interiorWords d N hα) u) :
          KolmogorovSpace hK),
        (T j (interiorCanonVec hK β (doubleInteriorWords_subset_interiorWords d N hβ) v) :
          KolmogorovSpace hK)⟫_ℂ =
        ⟪u, K (α * FreeMonoid.of i) (β * FreeMonoid.of j) v⟫_ℂ) :
    doubleInteriorProj hK ∘L (∑ i : Fin d, ((T i)†) ∘L T i) ∘L doubleInteriorProj hK =
      interiorDensity hK hdom := by
  have hsum_eval : ∀ g : doubleInteriorWords d N →₀ H,
      (doubleInteriorEvalMap hK g : interiorSpace hK) =
        g.sum fun a u ↦
          interiorCanonVec hK a.1 (doubleInteriorWords_subset_interiorWords d N a.2) u := by
    intro g
    change ((g.sum fun a u ↦ doubleInteriorCanonVec hK a.1 a.2 u : doubleInteriorSubmodule hK) :
      interiorSpace hK) = _
    rw [Finsupp.sum, Finsupp.sum, Submodule.coe_sum]
    rfl
  have hpair : ∀ z₁ z₂ : doubleInteriorSubmodule hK,
      ∑ i : Fin d, ⟪T i (z₁ : interiorSpace hK), T i (z₂ : interiorSpace hK)⟫_ℂ =
        ⟪(z₁ : interiorSpace hK), interiorDensity hK hdom (z₂ : interiorSpace hK)⟫_ℂ := by
    intro z₁ z₂
    refine (denseRange_doubleInteriorEvalMap hK).induction_on z₂ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro g₂
      refine (denseRange_doubleInteriorEvalMap hK).induction_on z₁ ?_ ?_
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · intro g₁
        have hterm : ∀ i : Fin d,
            ⟪T i (doubleInteriorEvalMap hK g₁ : interiorSpace hK),
              T i (doubleInteriorEvalMap hK g₂ : interiorSpace hK)⟫_ℂ =
              ∑ a ∈ g₁.support, ∑ b ∈ g₂.support,
                ⟪g₁ a, K (a.1 * FreeMonoid.of i) (b.1 * FreeMonoid.of i) (g₂ b)⟫_ℂ := by
          intro i
          rw [hsum_eval g₁, hsum_eval g₂, Finsupp.sum, Finsupp.sum, map_sum, map_sum, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact hT_bb i i a.1 a.2 b.1 b.2 (g₁ a) (g₂ b)
        have hrhs_eval :
            ⟪(doubleInteriorEvalMap hK g₁ : interiorSpace hK),
              interiorDensity hK hdom (doubleInteriorEvalMap hK g₂ : interiorSpace hK)⟫_ℂ =
              ∑ a ∈ g₁.support, ∑ b ∈ g₂.support,
                ⟪g₁ a, shiftedKernel K a.1 b.1 (g₂ b)⟫_ℂ := by
          rw [hsum_eval g₁, hsum_eval g₂, Finsupp.sum, Finsupp.sum, map_sum, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [shiftedKernel_eq_interiorCanonVec_adjoint_comp_interiorDensity hK hdom a.2 b.2,
            comp_apply, comp_apply, adjoint_inner_right]
        simp_rw [hterm, hrhs_eval]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        exact (inner_shiftedKernel_right K a.1 b.1 (g₁ a) (g₂ b)).symm
  ext1
  refine ext_inner_left ℂ fun x ↦ ?_
  rename_i y
  have hx : (doubleInteriorSubmodule hK).starProjection x ∈ doubleInteriorSubmodule hK :=
    Submodule.starProjection_apply_mem _ x
  have hy : (doubleInteriorSubmodule hK).starProjection y ∈ doubleInteriorSubmodule hK :=
    Submodule.starProjection_apply_mem _ y
  have hlhs :
      ⟪x, (doubleInteriorProj hK ∘L (∑ i : Fin d, ((T i)†) ∘L T i) ∘L
          doubleInteriorProj hK) y⟫_ℂ =
        ∑ i : Fin d,
          ⟪T i ((⟨(doubleInteriorSubmodule hK).starProjection x, hx⟩ :
              doubleInteriorSubmodule hK) : interiorSpace hK),
            T i ((⟨(doubleInteriorSubmodule hK).starProjection y, hy⟩ :
              doubleInteriorSubmodule hK) : interiorSpace hK)⟫_ℂ := by
    rw [comp_apply, comp_apply, doubleInteriorProj,
      ← Submodule.inner_starProjection_left_eq_right, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [comp_apply, adjoint_inner_right]
  have hrhs :
      ⟪x, interiorDensity hK hdom y⟫_ℂ =
        ⟪((⟨(doubleInteriorSubmodule hK).starProjection x, hx⟩ :
            doubleInteriorSubmodule hK) : interiorSpace hK),
          interiorDensity hK hdom ((⟨(doubleInteriorSubmodule hK).starProjection y, hy⟩ :
            doubleInteriorSubmodule hK) : interiorSpace hK)⟫_ℂ := by
    simp only [interiorDensity_def, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [comp_apply, adjoint_inner_right, comp_apply, adjoint_inner_right]
    change ⟪interiorShift hK hdom i x, interiorShift hK hdom i y⟫_ℂ =
      ⟪interiorShift hK hdom i (doubleInteriorProj hK x),
        interiorShift hK hdom i (doubleInteriorProj hK y)⟫_ℂ
    rw [interiorShift_apply_doubleInteriorProj, interiorShift_apply_doubleInteriorProj]
  rw [hlhs, hrhs]
  exact hpair ⟨(doubleInteriorSubmodule hK).starProjection x, hx⟩
    ⟨(doubleInteriorSubmodule hK).starProjection y, hy⟩

end ShiftConsistency

/-! ### Remark motivating the projection-based definition `B_i := C_i P_{N-2}` -/

section PiecewiseShiftObstruction

private noncomputable def constOneKernel (_ _ : FreeWord 1) : ℂ →L[ℂ] ℂ :=
  ContinuousLinearMap.id ℂ ℂ

private lemma isPosDefKernelOn_constOneKernel :
    IsPosDefKernelOn (ballWords 1 2) constOneKernel := by
  intro m α _ u
  have hsum : ∑ j : Fin m, ∑ k : Fin m, ⟪u j, constOneKernel (α j) (α k) (u k)⟫_ℂ =
      ((‖∑ j : Fin m, u j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [constOneKernel, ContinuousLinearMap.id_apply, RCLike.inner_apply']
    calc
      ∑ j : Fin m, ∑ k : Fin m, star (u j) * u k
        = (∑ j : Fin m, star (u j)) * (∑ k : Fin m, u k) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = star (∑ j : Fin m, u j) * (∑ j : Fin m, u j) := by
        simp only [Complex.star_def, map_sum]
      _ = ((‖∑ j : Fin m, u j‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.zero_le_real]
  exact sq_nonneg _

private lemma isShiftDominatedOn_constOneKernel :
    IsShiftDominatedOn (interiorWords 1 2) constOneKernel := by
  intro m α _ u
  have hzero : ∀ j k : Fin m,
      (constOneKernel (α j) (α k) - shiftedKernel constOneKernel (α j) (α k)) (u k) = 0 := by
    intro j k
    simp [constOneKernel, shiftedKernel_apply]
  simp only [hzero, inner_zero_right, Finset.sum_const_zero, le_refl]

/-- Remark motivating the projection-based construction $B_i := C_i P_{N-2}$ of Lemma 2.2:
defining $B_i$ directly on the algebraic span $D_{N-1}$ by the naive piecewise generator rule
$V_\alpha u \mapsto V_{\alpha i} u$ for $\alpha \in \Lambda_{N-2}$ and
$V_\alpha u \mapsto 0$ for $\alpha \in \partial\Lambda_{N-1}$ is not well-defined in general,
even when $K$ is positive definite on $\Lambda_N$ and $K_{\Sigma} \le K$ on $\Lambda_{N-1}$:
for $d = 1$, $N = 2$, $H = \mathbb{C}$, and the constant identity kernel $K \equiv I_{\mathbb{C}}$,
one has $V_{\emptyset}(1) = V_0(1)$ in $D_1$ while $V_0(1) \ne 0$. Defining $C_i$ first on
$D_{N-2}$ and setting $B_i := C_i P_{N-2}$ (as in Lemma 2.2 of `arXiv:2510.10935v3`) avoids this
obstruction. -/
theorem piecewise_interiorShift_not_well_defined :
    ∃ (K : FreeWord 1 → FreeWord 1 → (ℂ →L[ℂ] ℂ))
      (hK : IsPosDefKernelOn (ballWords 1 2) K),
      IsShiftDominatedOn (interiorWords 1 2) K ∧
      ¬ ∃ B : interiorDenseSpan hK →ₗ[ℂ] interiorSpace hK,
        (∀ (α : FreeWord 1) (hα : α ∈ doubleInteriorWords 1 2) (u : ℂ),
          B ⟨interiorCanonVec hK α
              (doubleInteriorWords_subset_interiorWords 1 2 hα) u,
            interiorCanonVec_mem_interiorDenseSpan hK _ u⟩ =
            interiorCanonVec hK (α * FreeMonoid.of 0)
              (mem_interiorWords_mul_of_mem_doubleInteriorWords hα 0) u) ∧
        (∀ (α : FreeWord 1) (hα : α ∈ sphereWords 1 1) (u : ℂ),
          B ⟨interiorCanonVec hK α
              (by simp only [mem_sphereWords_iff] at hα; simp [hα]) u,
            interiorCanonVec_mem_interiorDenseSpan hK _ u⟩ = 0) := by
  refine ⟨constOneKernel, isPosDefKernelOn_constOneKernel, isShiftDominatedOn_constOneKernel, ?_⟩
  rintro ⟨B, hdbl, hsph⟩
  have h1_dbl : (1 : FreeWord 1) ∈ doubleInteriorWords 1 2 :=
    one_mem_doubleInteriorWords (by decide)
  have h0_sph : FreeMonoid.of (0 : Fin 1) ∈ sphereWords 1 1 := by simp
  have h0_int : FreeMonoid.of (0 : Fin 1) ∈ interiorWords 1 2 := by simp
  let vEmpty : interiorSpace isPosDefKernelOn_constOneKernel :=
    interiorCanonVec isPosDefKernelOn_constOneKernel 1
      (doubleInteriorWords_subset_interiorWords 1 2 h1_dbl) (1 : ℂ)
  let vOf0 : interiorSpace isPosDefKernelOn_constOneKernel :=
    interiorCanonVec isPosDefKernelOn_constOneKernel (FreeMonoid.of 0) h0_int (1 : ℂ)
  have hv_eq : vEmpty = vOf0 := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hdiff : ⟪vEmpty - vOf0, vEmpty - vOf0⟫_ℂ = 0 := by
      simp only [inner_sub_left, inner_sub_right, vEmpty, vOf0, inner_interiorCanonVec]
      simp [constOneKernel]
    rw [hdiff, map_zero]
  have hv_ne : vOf0 ≠ 0 := by
    intro hzero
    have hnorm : ⟪vOf0, vOf0⟫_ℂ = 0 := by rw [hzero, inner_zero_left]
    have hone : ⟪vOf0, vOf0⟫_ℂ = 1 := by
      dsimp only [vOf0]
      rw [inner_interiorCanonVec]
      simp [constOneKernel]
    rw [hone] at hnorm
    exact one_ne_zero hnorm
  have hB1 : B ⟨vEmpty, interiorCanonVec_mem_interiorDenseSpan _ _ 1⟩ = vOf0 := by
    simpa [vEmpty, vOf0, one_mul] using hdbl 1 h1_dbl 1
  have hB2 : B ⟨vOf0, interiorCanonVec_mem_interiorDenseSpan _ _ 1⟩ = 0 :=
    hsph (FreeMonoid.of 0) h0_sph 1
  have hsub : (⟨vEmpty, interiorCanonVec_mem_interiorDenseSpan _ _ 1⟩ :
      interiorDenseSpan isPosDefKernelOn_constOneKernel) =
      ⟨vOf0, interiorCanonVec_mem_interiorDenseSpan _ _ 1⟩ := by
    ext1
    exact hv_eq
  rw [hsub, hB2] at hB1
  exact hv_ne hB1.symm

end PiecewiseShiftObstruction

end Papers.arxiv_2510_10935
