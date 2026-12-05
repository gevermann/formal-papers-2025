module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia, "From
   Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing",
   arXiv:2511.00611, https://arxiv.org/abs/2511.00611. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Definitions for Prior-Driven Optimal Sparse Transformation (POST / HOT)

This module defines the core objects, sparsity metrics, and single- and multi-reference Householder
Optimal Transformation (HOT) constructions from Zhihan Zhu, Yanhao Zhang, and Yong Xia,
*From Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing*
(`arXiv:2511.00611`).

All definitions are built on canonical `Mathlib` and `PaperLib` carriers:
- complex and real signal vectors in `EuclideanSpace 𝕜 (Fin N)`,
- unitary transform domains in `Matrix.unitaryGroup (Fin N) 𝕜`,
- Householder reflections via `Matrix.householder`,
- matrix rank via `Matrix.rank`, and Frobenius norm via `Matrix.Norms.Frobenius`.
-/

namespace Papers.arxiv_2511_00611

open scoped Matrix ComplexOrder
open Matrix

public section

variable {𝕜 : Type*} [RCLike 𝕜] {N K : ℕ}

/-- The $\ell_0$ sparsity count of a vector `a : EuclideanSpace 𝕜 (Fin N)`, equal to the
number of nonzero entries. -/
noncomputable def l0Norm (a : EuclideanSpace 𝕜 (Fin N)) : ℕ :=
  (@Finset.filter (Fin N) (fun i ↦ a.ofLp i ≠ 0) (Classical.decPred _) Finset.univ).card

/-- Definitional characterization of `l0Norm`. -/
theorem l0Norm_def (a : EuclideanSpace 𝕜 (Fin N)) [DecidablePred (fun i : Fin N ↦ a.ofLp i ≠ 0)] :
    l0Norm a = (Finset.univ.filter fun i : Fin N ↦ a.ofLp i ≠ 0).card := by
  unfold l0Norm
  congr 1
  ext i
  simp

/-- The support of a vector `a : EuclideanSpace 𝕜 (Fin N)` as a `Finset (Fin N)`. -/
noncomputable def vecSupp (a : EuclideanSpace 𝕜 (Fin N)) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun i ↦ a.ofLp i ≠ 0) (Classical.decPred _) Finset.univ

/-- Membership in `vecSupp`. -/
@[simp]
theorem mem_vecSupp {a : EuclideanSpace 𝕜 (Fin N)} {i : Fin N} :
    i ∈ vecSupp a ↔ a.ofLp i ≠ 0 := by
  unfold vecSupp
  simp

/-- `l0Norm a` is the cardinality of `vecSupp a`. -/
theorem l0Norm_eq_card_vecSupp (a : EuclideanSpace 𝕜 (Fin N)) :
    l0Norm a = (vecSupp a).card := by
  unfold l0Norm vecSupp
  rfl

/-- `l0Norm` is monotone under support inclusion. -/
theorem l0Norm_le_of_vecSupp_subset {a b : EuclideanSpace 𝕜 (Fin N)}
    (h : vecSupp a ⊆ vecSupp b) : l0Norm a ≤ l0Norm b := by
  rw [l0Norm_eq_card_vecSupp, l0Norm_eq_card_vecSupp]
  exact Finset.card_le_card h

/-- The $\ell_1$-norm of a vector `a : EuclideanSpace 𝕜 (Fin N)`. -/
noncomputable def l1Norm (a : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  ∑ i : Fin N, ‖a.ofLp i‖

/-- Definitional formula for `l1Norm`. -/
theorem l1Norm_def (a : EuclideanSpace 𝕜 (Fin N)) :
    l1Norm a = ∑ i : Fin N, ‖a.ofLp i‖ := by
  rfl

/-- `l1Norm` is always nonnegative. -/
theorem l1Norm_nonneg (a : EuclideanSpace 𝕜 (Fin N)) : 0 ≤ l1Norm a :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The numerical sparsity (`odd`) of a vector `a : EuclideanSpace 𝕜 (Fin N)`, defined as
`‖a‖₁ / ‖a‖₂`. -/
noncomputable def priorSparsityOdd (a : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  l1Norm a / ‖a‖

/-- Definitional formula for `priorSparsityOdd`. -/
theorem priorSparsityOdd_def (a : EuclideanSpace 𝕜 (Fin N)) :
    priorSparsityOdd a = l1Norm a / ‖a‖ := by
  rfl

/-- The coordinate restriction `a_S` of a vector `a : EuclideanSpace 𝕜 (Fin N)` to a subset
`S : Finset (Fin N)`, setting entries outside `S` to `0`. -/
noncomputable def restrictVec (S : Finset (Fin N)) (a : EuclideanSpace 𝕜 (Fin N)) :
    EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if i ∈ S then a.ofLp i else 0

/-- Coordinate evaluation of `restrictVec`. -/
@[simp]
theorem restrictVec_apply (S : Finset (Fin N)) (a : EuclideanSpace 𝕜 (Fin N)) (i : Fin N) :
    (restrictVec S a).ofLp i = if i ∈ S then a.ofLp i else 0 := by
  rfl

/-- Support of `restrictVec S a` is contained in `S`. -/
theorem vecSupp_restrictVec_subset (S : Finset (Fin N)) (a : EuclideanSpace 𝕜 (Fin N)) :
    vecSupp (restrictVec S a) ⊆ S := by
  intro i hi
  rw [mem_vecSupp, restrictVec_apply] at hi
  by_contra h
  simp [h] at hi

/-- The energy concentration
$\gamma(\mathbf{a}) = \frac{\max_{1 \le i \le N} |a_i|^2}{\|\mathbf{a}\|_2^2}$
of a vector `a : EuclideanSpace 𝕜 (Fin N)` (totalized to `0` when `N = 0`). -/
noncomputable def energyConc (a : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then
    (Finset.univ.sup' h fun i : Fin N ↦ ‖a.ofLp i‖ ^ 2) / ‖a‖ ^ 2
  else 0

/-- Definitional formula for `energyConc` when `0 < N`. -/
theorem energyConc_eq {a : EuclideanSpace 𝕜 (Fin N)} (hN : 0 < N) :
    energyConc a =
      (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        fun i : Fin N ↦ ‖a.ofLp i‖ ^ 2) / ‖a‖ ^ 2 := by
  unfold energyConc
  have h : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp [h]

/-- The $K$-energy concentration $\gamma_K(\mathbf{a})$, equal to the maximum of
$\sum_{i \in S} |a_i|^2 / \|\mathbf{a}\|_2^2$ over all subsets $S \subseteq \{1,\dots,N\}$ of
cardinality $K$ (which equals the sum of the $K$ largest squared magnitudes divided by
$\|\mathbf{a}\|_2^2$ when $K \le N$). -/
noncomputable def kEnergyConc (K : ℕ) (a : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  if h : (Finset.powersetCard K (Finset.univ : Finset (Fin N))).Nonempty then
    ((Finset.powersetCard K (Finset.univ : Finset (Fin N))).sup' h
      fun S ↦ ∑ i ∈ S, ‖a.ofLp i‖ ^ 2) / ‖a‖ ^ 2
  else 0

/-- Definitional characterization of `kEnergyConc` for `K ≤ N`. -/
theorem kEnergyConc_eq {a : EuclideanSpace 𝕜 (Fin N)} (hK : K ≤ N) :
    ∃ h : (Finset.powersetCard K (Finset.univ : Finset (Fin N))).Nonempty,
      kEnergyConc K a =
        ((Finset.powersetCard K (Finset.univ : Finset (Fin N))).sup' h
          fun S ↦ ∑ i ∈ S, ‖a.ofLp i‖ ^ 2) / ‖a‖ ^ 2 := by
  have hne : (Finset.powersetCard K (Finset.univ : Finset (Fin N))).Nonempty := by
    obtain ⟨S, _, hScard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (by simpa using hK)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩
  exact ⟨hne, by unfold kEnergyConc; simp [hne]⟩

/-- Lower bound on `kEnergyConc K a` from any `K`-element subset `S`. -/
theorem div_sum_sq_le_kEnergyConc {a : EuclideanSpace 𝕜 (Fin N)} {S : Finset (Fin N)}
    (hS : S.card = K) :
    (∑ i ∈ S, ‖a.ofLp i‖ ^ 2) / ‖a‖ ^ 2 ≤ kEnergyConc K a := by
  have hmem : S ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)) := by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ S, hS⟩
  have hne : (Finset.powersetCard K (Finset.univ : Finset (Fin N))).Nonempty := ⟨S, hmem⟩
  unfold kEnergyConc
  simp only [hne, ↓reduceDIte]
  exact div_le_div_of_nonneg_right (Finset.le_sup' (fun T ↦ ∑ i ∈ T, ‖a.ofLp i‖ ^ 2) hmem)
    (sq_nonneg _)

/-- For `K = 1` and `0 < N`, `kEnergyConc 1 a = energyConc a`. -/
theorem kEnergyConc_one_eq_energyConc {a : EuclideanSpace 𝕜 (Fin N)} (hN : 0 < N) :
    kEnergyConc 1 a = energyConc a := by
  have hK : 1 ≤ N := hN
  obtain ⟨hne, hEq⟩ := kEnergyConc_eq (a := a) hK
  rw [hEq, energyConc_eq hN]
  congr 1
  apply le_antisymm
  · refine Finset.sup'_le hne _ fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS.2
    simpa using Finset.le_sup' (fun j : Fin N ↦ ‖a.ofLp j‖ ^ 2) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hmem : ({i} : Finset (Fin N)) ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin N)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_singleton i⟩
    have hle := Finset.le_sup' (fun T : Finset (Fin N) ↦ ∑ j ∈ T, ‖a.ofLp j‖ ^ 2) hmem
    simpa only [Finset.sum_singleton] using hle

/-- Relative Frobenius error
$\mathcal{E}(\mathbf{D}_{\mathrm{post}}, \mathbf{D}_{\mathrm{prior}}) =
\|\mathbf{D}_{\mathrm{post}} - \mathbf{D}_{\mathrm{prior}}\|_F /
\|\mathbf{D}_{\mathrm{prior}}\|_F$. -/
noncomputable def relativeError (Dpost Dprior : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) (Dpost - Dprior) /
    @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) Dprior

/-- Definitional formula for `relativeError` using the Frobenius norm. -/
theorem relativeError_def (Dpost Dprior : Matrix (Fin N) (Fin N) 𝕜) :
    relativeError Dpost Dprior =
      @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) (Dpost - Dprior) /
      @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup.toNorm) Dprior := by
  unfold relativeError; rfl

/-- Column $j$ of a matrix `D : Matrix (Fin N) (Fin N) 𝕜` as a vector in
`EuclideanSpace 𝕜 (Fin N)`. -/
noncomputable def colVec (D : Matrix (Fin N) (Fin N) 𝕜) (j : Fin N) :
    EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ D i j

omit [RCLike 𝕜] in
/-- Coordinate evaluation of `colVec`. -/
@[simp]
theorem colVec_apply (D : Matrix (Fin N) (Fin N) 𝕜) (j i : Fin N) :
    (colVec D j).ofLp i = D i j := by
  unfold colVec; rfl

/-- Average columnwise correlation between two transform domains
$\rho(\mathbf{D}_{\mathrm{post}}, \mathbf{D}_{\mathrm{prior}}) =
\frac{1}{N} \sum_{j=1}^N \frac{|\mathbf{D}_{\mathrm{post}, j}^H \mathbf{D}_{\mathrm{prior}, j}|}
{\|\mathbf{D}_{\mathrm{post}, j}\| \|\mathbf{D}_{\mathrm{prior}, j}\|}$. -/
noncomputable def domainCorrelation (Dpost Dprior : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N,
    ‖@inner 𝕜 _ _ (colVec Dpost j) (colVec Dprior j)‖ /
      (‖colVec Dpost j‖ * ‖colVec Dprior j‖)

/-- Definitional formula for `domainCorrelation`. -/
theorem domainCorrelation_def (Dpost Dprior : Matrix (Fin N) (Fin N) 𝕜) :
    domainCorrelation Dpost Dprior =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        ‖@inner 𝕜 _ _ (colVec Dpost j) (colVec Dprior j)‖ /
          (‖colVec Dpost j‖ * ‖colVec Dprior j‖) := by
  rfl

/-- Correlation between a reference vector `r` and true signal `x`:
$\rho = |\mathbf{r}^H \mathbf{x}| / (\|\mathbf{r}\| \|\mathbf{x}\|)$. -/
noncomputable def signalCorrelation (r x : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  ‖@inner 𝕜 _ _ r x‖ / (‖r‖ * ‖x‖)

/-- Definitional formula for `signalCorrelation`. -/
theorem signalCorrelation_def (r x : EuclideanSpace 𝕜 (Fin N)) :
    signalCorrelation r x = ‖@inner 𝕜 _ _ r x‖ / (‖r‖ * ‖x‖) := by
  rfl

/-- `signalCorrelation` is nonnegative. -/
theorem signalCorrelation_nonneg (r x : EuclideanSpace 𝕜 (Fin N)) :
    0 ≤ signalCorrelation r x :=
  div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- `signalCorrelation` is at most `1` by Cauchy–Schwarz. -/
theorem signalCorrelation_le_one (r x : EuclideanSpace 𝕜 (Fin N)) :
    signalCorrelation r x ≤ 1 := by
  unfold signalCorrelation
  by_cases h : ‖r‖ * ‖x‖ = 0
  · rw [h, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h))]
    exact norm_inner_le_norm r x

/-- Standard basis vector $\mathbf{e}_j \in \mathbb{K}^N$. -/
noncomputable def stdBasis (j : Fin N) : EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ if i = j then (1 : 𝕜) else 0

/-- Coordinate evaluation of `stdBasis`. -/
@[simp]
theorem stdBasis_apply (j i : Fin N) :
    (stdBasis (𝕜 := 𝕜) j).ofLp i = if i = j then 1 else 0 := by
  rfl

/-- Relation between `stdBasis` and `EuclideanSpace.single`. -/
theorem stdBasis_eq_single (j : Fin N) :
    stdBasis (𝕜 := 𝕜) j = EuclideanSpace.single j (1 : 𝕜) := by
  ext i
  simp [stdBasis_apply, EuclideanSpace.single, eq_comm]

/-- Norm of `stdBasis j` is `1`. -/
@[simp]
theorem norm_stdBasis (j : Fin N) : ‖stdBasis (𝕜 := 𝕜) j‖ = 1 := by
  rw [stdBasis_eq_single]
  simp

/-- Feasibility predicate for the single-reference POST problem:
$\mathbf{D}_{\mathrm{post}}^H \mathbf{r} = \alpha \mathbf{e}_j$ and
$\mathbf{D}_{\mathrm{post}}^H \mathbf{D}_{\mathrm{post}} = \mathbf{I}$. -/
def PostFeasible (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) (α : 𝕜)
    (Dpost : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  Dpostᴴ.toEuclideanLin r = α • stdBasis j ∧ Dpost ∈ Matrix.unitaryGroup (Fin N) 𝕜

/-- Definitional characterization of `PostFeasible`. -/
theorem postFeasible_iff {r : EuclideanSpace 𝕜 (Fin N)} {j : Fin N} {α : 𝕜}
    {Dpost : Matrix (Fin N) (Fin N) 𝕜} :
    PostFeasible r j α Dpost ↔
      Dpostᴴ.toEuclideanLin r = α • stdBasis j ∧ Dpost ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
  Iff.rfl

/-- Phase compatibility condition for the scalar $\alpha$ in single-reference HOT:
$|\alpha| = \|\mathbf{r}\|_2$ and $\alpha \mathbf{w}^H \mathbf{e}_j \in \mathbb{R}$,
where $\mathbf{w} = \mathbf{D}_{\mathrm{prior}}^H \mathbf{r}$. -/
def ValidHotAlpha (Dprior : Matrix (Fin N) (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) : Prop :=
  ‖α‖ = ‖r‖ ∧ RCLike.im (α * star ((Dpriorᴴ.toEuclideanLin r).ofLp j)) = 0

/-- Definitional characterization of `ValidHotAlpha`. -/
theorem validHotAlpha_iff {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} :
    ValidHotAlpha Dprior r j α ↔
      ‖α‖ = ‖r‖ ∧ RCLike.im (α * star ((Dpriorᴴ.toEuclideanLin r).ofLp j)) = 0 :=
  Iff.rfl

/-- The explicit single-reference HOT posterior transform matrix:
equals `Dprior` when `r = α • D_{prior, j}`, and
`Dprior - (2 / ‖w - α e_j‖^2) (r - α D_{prior, j}) (w - α e_j)ᴴ` otherwise. -/
noncomputable def hotMatrix (Dprior : Matrix (Fin N) (Fin N) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (j : Fin N) (α : 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  let w := Dpriorᴴ.toEuclideanLin r
  let u := w - α • stdBasis j
  @ite _ (r = α • colVec Dprior j) (Classical.propDecidable _)
    Dprior
    (Dprior - ((2 / ‖u‖ ^ 2 : ℝ) •
      Matrix.vecMulVec (r - α • colVec Dprior j).ofLp (star u.ofLp)))

/-- Case (a) evaluation of `hotMatrix`. -/
theorem hotMatrix_of_eq {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} (h : r = α • colVec Dprior j) :
    hotMatrix Dprior r j α = Dprior := by
  unfold hotMatrix
  simp [h]

/-- Case (b) evaluation of `hotMatrix`. -/
theorem hotMatrix_of_ne {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} (h : r ≠ α • colVec Dprior j) :
    hotMatrix Dprior r j α =
      Dprior - ((2 / ‖Dpriorᴴ.toEuclideanLin r - α • stdBasis j‖ ^ 2 : ℝ) •
        Matrix.vecMulVec (r - α • colVec Dprior j).ofLp
          (star (Dpriorᴴ.toEuclideanLin r - α • stdBasis j).ofLp)) := by
  unfold hotMatrix
  simp [h]

/-- The positive-phase scalar $\alpha_j$ for index $j$ satisfying $|\alpha_j| = \|\mathbf{r}\|_2$
and $\alpha_j \mathbf{w}^H \mathbf{e}_j = \|\mathbf{r}\|_2 |\mathbf{w}_j| \ge 0$. -/
noncomputable def posPhaseAlpha (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) : 𝕜 :=
  Matrix.householderPhase ((Dpriorᴴ.toEuclideanLin r).ofLp j) * (‖r‖ : 𝕜)

/-- Definitional formula for `posPhaseAlpha`. -/
theorem posPhaseAlpha_def (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    posPhaseAlpha Dprior r j =
      Matrix.householderPhase ((Dpriorᴴ.toEuclideanLin r).ofLp j) * (‖r‖ : 𝕜) := by
  unfold posPhaseAlpha; rfl

/-- `posPhaseAlpha` always satisfies `ValidHotAlpha`. -/
theorem validHotAlpha_posPhaseAlpha (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    ValidHotAlpha Dprior r j (posPhaseAlpha Dprior r j) := by
  constructor
  · rw [posPhaseAlpha_def, norm_mul, Matrix.norm_householderPhase, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg r)]
  · rw [posPhaseAlpha_def]
    have hmul : Matrix.householderPhase ((Dpriorᴴ.toEuclideanLin r).ofLp j) * (‖r‖ : 𝕜) *
        star ((Dpriorᴴ.toEuclideanLin r).ofLp j) =
        ((‖(Dpriorᴴ.toEuclideanLin r).ofLp j‖ * ‖r‖ : ℝ) : 𝕜) := by
      have hs := Matrix.star_mul_householderPhase ((Dpriorᴴ.toEuclideanLin r).ofLp j)
      calc
        Matrix.householderPhase ((Dpriorᴴ.toEuclideanLin r).ofLp j) * (‖r‖ : 𝕜) *
            star ((Dpriorᴴ.toEuclideanLin r).ofLp j)
            = (star ((Dpriorᴴ.toEuclideanLin r).ofLp j) *
                Matrix.householderPhase ((Dpriorᴴ.toEuclideanLin r).ofLp j)) * (‖r‖ : 𝕜) := by
              ring
        _ = (‖(Dpriorᴴ.toEuclideanLin r).ofLp j‖ : 𝕜) * (‖r‖ : 𝕜) := by rw [hs]
        _ = ((‖(Dpriorᴴ.toEuclideanLin r).ofLp j‖ * ‖r‖ : ℝ) : 𝕜) := by push_cast; rfl
    rw [hmul, RCLike.ofReal_im]

/-- Feasibility predicate for the multi-reference POST problem:
$\|\mathbf{D}_{\mathrm{post}}^H \mathbf{r}_i\|_0 \le i + 1$ for all $i \in \mathrm{Fin}\,K$
(corresponding to 1-indexed sparsity levels $1, \dots, K$), and
$\mathbf{D}_{\mathrm{post}}^H \mathbf{D}_{\mathrm{post}} = \mathbf{I}$. -/
def MultiPostFeasible (rs : Fin K → EuclideanSpace 𝕜 (Fin N))
    (Dpost : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  (∀ i : Fin K, l0Norm (Dpostᴴ.toEuclideanLin (rs i)) ≤ i.1 + 1) ∧
    Dpost ∈ Matrix.unitaryGroup (Fin N) 𝕜

/-- Definitional characterization of `MultiPostFeasible`. -/
theorem multiPostFeasible_iff {rs : Fin K → EuclideanSpace 𝕜 (Fin N)}
    {Dpost : Matrix (Fin N) (Fin N) 𝕜} :
    MultiPostFeasible rs Dpost ↔
      (∀ i : Fin K, l0Norm (Dpostᴴ.toEuclideanLin (rs i)) ≤ i.1 + 1) ∧
        Dpost ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
  Iff.rfl

/-- The set of indices `{j_0, ..., j_{k-1}}` already processed before step `k`. -/
def prevIndexSet (js : Fin K → Fin N) (k : ℕ) : Finset (Fin N) :=
  (Finset.univ.filter fun m : Fin K ↦ m.1 < k).image js

/-- Complement of `prevIndexSet js k` in `Fin N`, matching
$\Omega \setminus \{j_1,\dots,j_{i-1}\}$. -/
def remIndexSet (js : Fin K → Fin N) (k : ℕ) : Finset (Fin N) :=
  (prevIndexSet js k)ᶜ

/-- Membership in `prevIndexSet`. -/
@[simp]
theorem mem_prevIndexSet {js : Fin K → Fin N} {k : ℕ} {x : Fin N} :
    x ∈ prevIndexSet js k ↔ ∃ m : Fin K, m.1 < k ∧ js m = x := by
  unfold prevIndexSet
  simp

/-- Definitional formula for `prevIndexSet`. -/
theorem prevIndexSet_def (js : Fin K → Fin N) (k : ℕ) :
    prevIndexSet js k = (Finset.univ.filter fun m : Fin K ↦ m.1 < k).image js := by
  unfold prevIndexSet; rfl

/-- Cardinality bound `(prevIndexSet js k).card ≤ k`. -/
theorem prevIndexSet_card_le (js : Fin K → Fin N) (k : ℕ) :
    (prevIndexSet js k).card ≤ k := by
  classical
  rw [prevIndexSet_def]
  refine Finset.card_image_le.trans ?_
  have hcard : ((Finset.univ : Finset (Fin K)).filter fun m : Fin K ↦ m.1 < k).card ≤
      (Finset.range k).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun m hm ↦ ?_) (fun _ _ _ _ hab ↦ Fin.ext hab)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hm)
  simpa using hcard

/-- Membership in `remIndexSet`. -/
@[simp]
theorem mem_remIndexSet {js : Fin K → Fin N} {k : ℕ} {x : Fin N} :
    x ∈ remIndexSet js k ↔ ∀ m : Fin K, m.1 < k → js m ≠ x := by
  unfold remIndexSet
  simp

/-- Sequential multi-reference Householder cumulative product
$\mathbf{Q}_k = \mathbf{H}_k \cdots \mathbf{H}_1$ (with $\mathbf{Q}_0 = \mathbf{I}$).
At step `k < K` (0-indexed), given $\mathbf{z}_k = \mathbf{Q}_k \mathbf{w}_k$,
the Householder vector is the restricted vector
$\mathbf{u}_k =
(\mathbf{z}_k - \alpha_k \mathbf{e}_{j_k})_{\Omega \setminus \{j_0,\dots,j_{k-1}\}}$,
and $\mathbf{H}_{k+1} = \mathrm{Matrix.householder}(\mathbf{u}_k)$ (which equals $\mathbf{I}$ when
$\mathbf{u}_k = 0$). -/
noncomputable def multiHotState (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N)
    (alphas : Fin K → 𝕜) : ℕ → Matrix (Fin N) (Fin N) 𝕜
  | 0 => 1
  | k + 1 =>
    if hk : k < K then
      let Qprev := multiHotState Dprior rs js alphas k
      let z := Qprev.toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs ⟨k, hk⟩))
      let u := restrictVec (remIndexSet js k) (z - alphas ⟨k, hk⟩ • stdBasis (js ⟨k, hk⟩))
      Matrix.householder u * Qprev
    else
      multiHotState Dprior rs js alphas k

/-- Base case `multiHotState ... 0 = 1`. -/
@[simp]
theorem multiHotState_zero (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    multiHotState Dprior rs js alphas 0 = 1 := by
  unfold multiHotState; rfl

/-- Step stability of `multiHotState` past `K`. -/
theorem multiHotState_succ_of_ge (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    {k : ℕ} (hk : K ≤ k) :
    multiHotState Dprior rs js alphas (k + 1) = multiHotState Dprior rs js alphas k := by
  have hnot : ¬ k < K := not_lt.mpr hk
  simp [multiHotState, hnot]

/-- The `k`-th unnormalized Householder vector $\mathbf{u}_k$ in the sequential construction. -/
noncomputable def multiHotVec (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) : EuclideanSpace 𝕜 (Fin N) :=
  let Qprev := multiHotState Dprior rs js alphas k.1
  let z := Qprev.toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k))
  restrictVec (remIndexSet js k.1) (z - alphas k • stdBasis (js k))

/-- Definitional formula for `multiHotVec`. -/
theorem multiHotVec_def (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) :
    multiHotVec Dprior rs js alphas k =
      restrictVec (remIndexSet js k.1)
        ((multiHotState Dprior rs js alphas k.1).toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs k)) -
          alphas k • stdBasis (js k)) := by
  unfold multiHotVec; rfl

/-- The `k`-th Householder matrix $\mathbf{H}_{k+1} = \mathrm{Matrix.householder}(\mathbf{u}_k)$. -/
noncomputable def multiHotFactor (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) : Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.householder (multiHotVec Dprior rs js alphas k)

/-- Definitional formula for `multiHotFactor`. -/
theorem multiHotFactor_def (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) :
    multiHotFactor Dprior rs js alphas k =
      Matrix.householder (multiHotVec Dprior rs js alphas k) := by
  unfold multiHotFactor; rfl

/-- Step recursion for `multiHotState` in terms of `multiHotFactor`. -/
theorem multiHotState_succ (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜)
    (k : Fin K) :
    multiHotState Dprior rs js alphas (k.1 + 1) =
      multiHotFactor Dprior rs js alphas k * multiHotState Dprior rs js alphas k.1 := by
  simp [multiHotState, multiHotFactor, multiHotVec, k.2]

/-- Phase compatibility of `alphas` at every step of the sequential multi-reference HOT
construction. -/
def ValidMultiHotAlphas (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) : Prop :=
  ∀ k : Fin K,
    let z := (multiHotState Dprior rs js alphas k.1).toEuclideanLin
      (Dpriorᴴ.toEuclideanLin (rs k))
    ‖alphas k‖ = ‖restrictVec (remIndexSet js k.1) z‖ ∧
      RCLike.im (alphas k * star (z.ofLp (js k))) = 0

/-- Definitional characterization of `ValidMultiHotAlphas`. -/
theorem validMultiHotAlphas_iff {Dprior : Matrix (Fin N) (Fin N) 𝕜}
    {rs : Fin K → EuclideanSpace 𝕜 (Fin N)} {js : Fin K → Fin N} {alphas : Fin K → 𝕜} :
    ValidMultiHotAlphas Dprior rs js alphas ↔
      ∀ k : Fin K,
        let z := (multiHotState Dprior rs js alphas k.1).toEuclideanLin
          (Dpriorᴴ.toEuclideanLin (rs k))
        ‖alphas k‖ = ‖restrictVec (remIndexSet js k.1) z‖ ∧
          RCLike.im (alphas k * star (z.ofLp (js k))) = 0 :=
  Iff.rfl

/-- The multi-reference HOT posterior transform matrix
$\mathbf{D}_{\mathrm{post}} = \mathbf{D}_{\mathrm{prior}} \mathbf{H}_1 \cdots \mathbf{H}_K =
\mathbf{D}_{\mathrm{prior}} (\mathbf{H}_K \cdots \mathbf{H}_1)^H$. -/
noncomputable def multiHotMatrix (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N)
    (alphas : Fin K → 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  Dprior * (multiHotState Dprior rs js alphas K)ᴴ

/-- Definitional formula for `multiHotMatrix`. -/
theorem multiHotMatrix_def (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) (alphas : Fin K → 𝕜) :
    multiHotMatrix Dprior rs js alphas =
      Dprior * (multiHotState Dprior rs js alphas K)ᴴ := by
  unfold multiHotMatrix; rfl

/-- Reference matrix $\mathbf{R} = (\mathbf{r}_1, \dots, \mathbf{r}_K) \in \mathbb{K}^{N \times K}$
whose columns are the reference vectors `rs`. -/
noncomputable def refMatrix (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) : Matrix (Fin N) (Fin K) 𝕜 :=
  Matrix.of fun i k ↦ (rs k).ofLp i

omit [RCLike 𝕜] in
/-- Entry evaluation of `refMatrix`. -/
@[simp]
theorem refMatrix_apply (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (i : Fin N) (k : Fin K) :
    refMatrix rs i k = (rs k).ofLp i := by
  unfold refMatrix; rfl

/-- The orthogonal projection matrix $\mathbf{R} (\mathbf{R}^H \mathbf{R})^{-1} \mathbf{R}^H$
onto the column space of $\mathbf{R}$. -/
noncomputable def refProjMatrix (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  let R := refMatrix rs
  R * (Rᴴ * R)⁻¹ * Rᴴ

/-- Definitional formula for `refProjMatrix`. -/
theorem refProjMatrix_def (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) :
    refProjMatrix rs =
      refMatrix rs * ((refMatrix rs)ᴴ * refMatrix rs)⁻¹ * (refMatrix rs)ᴴ := by
  unfold refProjMatrix; rfl

/-- Representational fidelity of true signal $\mathbf{x}$ with respect to multi-reference
knowledge $\mathbf{R}$:
$\rho = \|\mathbf{R}(\mathbf{R}^H \mathbf{R})^{-1}\mathbf{R}^H \mathbf{x}\|_2 / \|\mathbf{x}\|_2$.
-/
noncomputable def multiSignalFidelity (rs : Fin K → EuclideanSpace 𝕜 (Fin N))
    (x : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  ‖(refProjMatrix rs).toEuclideanLin x‖ / ‖x‖

/-- Definitional formula for `multiSignalFidelity`. -/
theorem multiSignalFidelity_def (rs : Fin K → EuclideanSpace 𝕜 (Fin N))
    (x : EuclideanSpace 𝕜 (Fin N)) :
    multiSignalFidelity rs x = ‖(refProjMatrix rs).toEuclideanLin x‖ / ‖x‖ := by
  unfold multiSignalFidelity; rfl

/-- Canonical sequential choice of positive-phase scalars `alphas` for multi-reference HOT. -/
noncomputable def canonicalMultiHotAlphasAux (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) :
    ∀ n : ℕ, (Fin n → 𝕜) × Matrix (Fin N) (Fin N) 𝕜
  | 0 => (Fin.elim0, 1)
  | n + 1 =>
    let prev := canonicalMultiHotAlphasAux Dprior rs js n
    if hn : n < K then
      let z := prev.2.toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs ⟨n, hn⟩))
      let α := Matrix.householderPhase (z.ofLp (js ⟨n, hn⟩)) *
        (‖restrictVec (remIndexSet js n) z‖ : 𝕜)
      let u := restrictVec (remIndexSet js n) (z - α • stdBasis (js ⟨n, hn⟩))
      (Fin.snoc prev.1 α, Matrix.householder u * prev.2)
    else
      (Fin.snoc prev.1 0, prev.2)

/-- Base case `canonicalMultiHotAlphasAux ... 0 = (Fin.elim0, 1)`. -/
@[simp]
theorem canonicalMultiHotAlphasAux_zero (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) :
    canonicalMultiHotAlphasAux Dprior rs js 0 = (Fin.elim0, 1) := by
  unfold canonicalMultiHotAlphasAux; rfl

/-- Recursive step of `canonicalMultiHotAlphasAux` for `n < K`. -/
theorem canonicalMultiHotAlphasAux_succ_of_lt (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) {n : ℕ} (hn : n < K) :
    canonicalMultiHotAlphasAux Dprior rs js (n + 1) =
      let prev := canonicalMultiHotAlphasAux Dprior rs js n
      let z := prev.2.toEuclideanLin (Dpriorᴴ.toEuclideanLin (rs ⟨n, hn⟩))
      let α := Matrix.householderPhase (z.ofLp (js ⟨n, hn⟩)) *
        (‖restrictVec (remIndexSet js n) z‖ : 𝕜)
      let u := restrictVec (remIndexSet js n) (z - α • stdBasis (js ⟨n, hn⟩))
      (Fin.snoc prev.1 α, Matrix.householder u * prev.2) := by
  simp [canonicalMultiHotAlphasAux, hn]

/-- Recursive step of `canonicalMultiHotAlphasAux` for `K ≤ n`. -/
theorem canonicalMultiHotAlphasAux_succ_of_ge (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) {n : ℕ} (hn : K ≤ n) :
    canonicalMultiHotAlphasAux Dprior rs js (n + 1) =
      (Fin.snoc (canonicalMultiHotAlphasAux Dprior rs js n).1 0,
        (canonicalMultiHotAlphasAux Dprior rs js n).2) := by
  have hnot : ¬ n < K := not_lt.mpr hn
  simp [canonicalMultiHotAlphasAux, hnot]

/-- Canonical choice of valid multi-reference phase scalars `Fin K → 𝕜`. -/
noncomputable def canonicalMultiHotAlphas (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) : Fin K → 𝕜 :=
  (canonicalMultiHotAlphasAux Dprior rs js K).1

/-- Definitional formula for `canonicalMultiHotAlphas`. -/
theorem canonicalMultiHotAlphas_def (Dprior : Matrix (Fin N) (Fin N) 𝕜)
    (rs : Fin K → EuclideanSpace 𝕜 (Fin N)) (js : Fin K → Fin N) :
    canonicalMultiHotAlphas Dprior rs js =
      (canonicalMultiHotAlphasAux Dprior rs js K).1 := by
  unfold canonicalMultiHotAlphas; rfl

end

end Papers.arxiv_2511_00611
