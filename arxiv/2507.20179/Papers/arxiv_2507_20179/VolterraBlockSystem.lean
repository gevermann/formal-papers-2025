module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2507_20179.BackCalculation

/-!
# Chronological Volterra Block-Lower-Triangular Structure of the Back-Calculation Matrix

This module formalizes the chronological year-major reindexing of the rectangular back-calculation
matrix $A$ and proves its causal block-lower-triangular Volterra decomposition
$$A_{j, s} = \begin{cases} \boldsymbol{\Gamma}_{j - s} \boldsymbol{U}_s & \text{if } s \le j, \\
0 & \text{if } j < s, \end{cases}$$
on a uniform annual cohort mesh (`Section 3`, following `\label{linearSys}`
in `arXiv:2507.20179v1`).

## Main declarations

* `Papers.arxiv_2507_20179.chronologicalBackcalcMatrix`,
  `Papers.arxiv_2507_20179.chronologicalBackcalcMatrix_mulVec`,
  `Papers.arxiv_2507_20179.chronologicalBackcalcMatrix_mulVec_eq_aggregatedDeaths`:
  year-major chronological block ordering and linear-system equivalence.
* `Papers.arxiv_2507_20179.backcalcMatrix_eq_zero_of_le_time`,
  `Papers.arxiv_2507_20179.chronologicalBackcalcMatrix_eq_zero_of_lt_epoch`: causality vanishing
  of superdiagonal blocks.
* `Papers.arxiv_2507_20179.uniformAgeGrid`, `Papers.arxiv_2507_20179.annualTimeGrid`,
  `Papers.arxiv_2507_20179.annualReportTimes`, `Papers.arxiv_2507_20179.annualPopDiag`,
  `Papers.arxiv_2507_20179.annualDelayKernelBlock`,
  `Papers.arxiv_2507_20179.submatrix_chronologicalBackcalcMatrix_annual`: uniform annual cohort
  mesh, diagonal population age-structure blocks $\boldsymbol{U}_s$, lag-dependent delay-kernel
  blocks $\boldsymbol{\Gamma}_{j - s}$, and complete chronological block factorization.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), Section 3
  (`\label{sec:incidence}`, Eq. (8) following `\label{linearSys}`, lines 228–238).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

noncomputable section

open MeasureTheory
open scoped Matrix

/-! ### Chronological Reindexing and Causal Vanishing -/

/-- Year-major chronological reindexing of `backcalcMatrix` with row index `(j, k) : Fin J × Fin K`
and column index `(s, r) : Fin J' × Fin K'`, matching the temporal block stacking
$\boldsymbol{\lambda} = [\lambda_1; \dots; \lambda_{J'}]$ and $\mathbf{d} = [d_1; \dots; d_J]$. -/
def chronologicalBackcalcMatrix {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ)
    (tPts : Fin J → ℝ) (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    Matrix (Fin J × Fin K) (Fin J' × Fin K') ℝ :=
  (backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u).reindex
    (Equiv.prodComm (Fin K) (Fin J)) (Equiv.prodComm (Fin K') (Fin J'))

/-- Defining equation for `chronologicalBackcalcMatrix`. -/
theorem chronologicalBackcalcMatrix_def {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ)
    (tPts : Fin J → ℝ) (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u =
      (backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u).reindex
        (Equiv.prodComm (Fin K) (Fin J)) (Equiv.prodComm (Fin K') (Fin J')) :=
  rfl

@[simp, grind =]
theorem chronologicalBackcalcMatrix_apply {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p : Fin J × Fin K) (q : Fin J' × Fin K') :
    chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p q =
      backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p.swap q.swap :=
  rfl

/-- Entrywise nonnegativity of `chronologicalBackcalcMatrix` under ordered age bins, nonnegative
observation times, and nonnegative delay kernel and population density. -/
theorem chronologicalBackcalcMatrix_apply_nonneg {K J K' J' : ℕ}
    {aGrid : Fin (K + 1) → ℝ} {tPts : Fin J → ℝ}
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    {γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p : Fin J × Fin K} (q : Fin J' × Fin K')
    (ha : aGrid p.2.castSucc ≤ aGrid p.2.succ) (ht : 0 ≤ tPts p.1)
    (hγ : ∀ τ, 0 ≤ γ τ) (hu : ∀ x y, 0 ≤ u x y) :
    0 ≤ chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p q := by
  rw [chronologicalBackcalcMatrix_apply]
  exact backcalcMatrix_apply_nonneg aBasisGrid tBasisGrid q.swap ha ht hγ hu

/-- Compatibility of matrix-vector multiplication between `chronologicalBackcalcMatrix` and
`backcalcMatrix` under coordinate swapping `Prod.swap`. -/
theorem chronologicalBackcalcMatrix_mulVec {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (lamChrono : Fin J' × Fin K' → ℝ) :
    chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u *ᵥ lamChrono =
      (backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u *ᵥ (lamChrono ∘ Prod.swap)) ∘
        Prod.swap := by
  funext p
  simp only [Matrix.mulVec_apply_eq_sum, chronologicalBackcalcMatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp (Equiv.prodComm (Fin J') (Fin K')) fun q ↦
    backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p.swap q * lamChrono q.swap

/-- Year-major chronological counterpart of `aggregatedDeaths_piecewiseConstIncidence_eq_mulVec`. -/
theorem chronologicalBackcalcMatrix_mulVec_eq_aggregatedDeaths {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (lamChrono : Fin J' × Fin K' → ℝ)
    (hInner : ∀ (p : Fin K × Fin J) (q : Fin K' × Fin J'),
      ∀ a ∈ Set.uIoc (aGrid p.1.castSucc) (aGrid p.1.succ),
        IntervalIntegrable
          (fun τ ↦ γ τ * u (a - τ) (tPts p.2 - τ) *
            incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ))
          volume 0 (tPts p.2))
    (hOuter : ∀ (p : Fin K × Fin J) (q : Fin K' × Fin J'),
      IntervalIntegrable
        (fun a ↦ ∫ τ in (0 : ℝ)..tPts p.2,
          γ τ * u (a - τ) (tPts p.2 - τ) *
            incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ))
        volume (aGrid p.1.castSucc) (aGrid p.1.succ)) :
    chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u *ᵥ lamChrono =
      (aggregatedDeaths aGrid tPts γ u
        (piecewiseConstIncidence aBasisGrid tBasisGrid (lamChrono ∘ Prod.swap))) ∘ Prod.swap := by
  rw [chronologicalBackcalcMatrix_mulVec,
    aggregatedDeaths_piecewiseConstIncidence_eq_mulVec aGrid tPts aBasisGrid tBasisGrid γ u
      (lamChrono ∘ Prod.swap) hInner hOuter]

/-- Chronological year-major counterpart of
`aggregatedDeaths_piecewiseConstIncidence_onsetToDeathDensity_eq_mulVec` for the Weibull
onset-to-death density and a jointly continuous population surface. -/
theorem chronologicalBackcalcMatrix_onsetToDeathDensity_mulVec_eq_aggregatedDeaths {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (lamChrono : Fin J' × Fin K' → ℝ) :
    chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid
        (onsetToDeathDensity k ϑ) u *ᵥ lamChrono =
      (aggregatedDeaths aGrid tPts (onsetToDeathDensity k ϑ) u
        (piecewiseConstIncidence aBasisGrid tBasisGrid (lamChrono ∘ Prod.swap))) ∘ Prod.swap := by
  rw [chronologicalBackcalcMatrix_mulVec,
    aggregatedDeaths_piecewiseConstIncidence_onsetToDeathDensity_eq_mulVec
      aGrid tPts aBasisGrid tBasisGrid k ϑ hu (lamChrono ∘ Prod.swap)]

/-- Causality of the discretized forward operator: if observation time `tPts p.2` is nonnegative
and precedes or equals the start `tBasisGrid q.2.castSucc` of incidence epoch `q.2`, then
`backcalcMatrix` vanishes at `(p, q)`. -/
theorem backcalcMatrix_eq_zero_of_le_time {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) {p : Fin K × Fin J} {q : Fin K' × Fin J'}
    (ht₀ : 0 ≤ tPts p.2) (hle : tPts p.2 ≤ tBasisGrid q.2.castSucc) :
    backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p q = 0 := by
  rw [backcalcMatrix_apply]
  have hInnerZero : ∀ a : ℝ,
      (∫ τ in (0 : ℝ)..tPts p.2,
        γ τ * u (a - τ) (tPts p.2 - τ) *
          incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ)) = 0 := by
    intro a
    have hae : ∀ τ ∈ Set.uIoc (0 : ℝ) (tPts p.2),
        γ τ * u (a - τ) (tPts p.2 - τ) *
          incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ) = 0 := by
      intro τ hτ
      rw [Set.uIoc_of_le ht₀] at hτ
      have hlt : tPts p.2 - τ < tBasisGrid q.2.castSucc := by linarith [hτ.1]
      have hnot : ¬ (a - τ ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
          tPts p.2 - τ ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ)) :=
        fun hmem ↦ not_le_of_gt hlt hmem.2.1
      rw [incidenceBasis_of_notMem hnot, mul_zero]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae),
      intervalIntegral.integral_zero]
  simp only [hInnerZero, intervalIntegral.integral_zero]

/-- Block-lower-triangular causality of `chronologicalBackcalcMatrix`: whenever observation times
satisfy `tPts j' ≤ tBasisGrid s'.castSucc` for `j'.1 < s'.1`, every superdiagonal epoch entry
`(j, k), (s, r)` with `j.1 < s.1` vanishes. -/
theorem chronologicalBackcalcMatrix_eq_zero_of_lt_epoch {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) {j : Fin J} (k : Fin K) {s : Fin J'} (r : Fin K')
    (ht₀ : 0 ≤ tPts j)
    (hcausal : ∀ (j' : Fin J) (s' : Fin J'), j'.1 < s'.1 → tPts j' ≤ tBasisGrid s'.castSucc)
    (hlt : j.1 < s.1) :
    chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u (j, k) (s, r) = 0 := by
  rw [chronologicalBackcalcMatrix_apply]
  exact backcalcMatrix_eq_zero_of_le_time aGrid tPts aBasisGrid tBasisGrid γ u ht₀
    (hcausal j s hlt)

/-! ### Uniform Annual Cohort Mesh and Volterra Block Factorization -/

/-- Uniform unit-step age grid $m \mapsto a_0 + m$ starting at minimum age `a₀`. -/
def uniformAgeGrid (a₀ : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  fun m ↦ a₀ + (m.1 : ℝ)

/-- Defining equation for `uniformAgeGrid`. -/
theorem uniformAgeGrid_def (a₀ : ℝ) (M : ℕ) :
    uniformAgeGrid a₀ M = fun m ↦ a₀ + (m.1 : ℝ) :=
  rfl

@[simp, grind =]
theorem uniformAgeGrid_apply (a₀ : ℝ) (M : ℕ) (m : Fin (M + 1)) :
    uniformAgeGrid a₀ M m = a₀ + (m.1 : ℝ) :=
  rfl

/-- Strict monotonicity of `uniformAgeGrid`. -/
theorem strictMono_uniformAgeGrid (a₀ : ℝ) (M : ℕ) :
    StrictMono (uniformAgeGrid a₀ M) := by
  intro i j hij
  simp only [uniformAgeGrid_apply, add_lt_add_iff_left]
  exact Nat.cast_lt.mpr hij

/-- Uniform annual calendar-time basis grid $s \mapsto s$ partitioning $[0, J')$ into unit-year
epochs $[s, s + 1)$. -/
def annualTimeGrid (J' : ℕ) : Fin (J' + 1) → ℝ :=
  fun s ↦ (s.1 : ℝ)

/-- Defining equation for `annualTimeGrid`. -/
theorem annualTimeGrid_def (J' : ℕ) :
    annualTimeGrid J' = fun s ↦ (s.1 : ℝ) :=
  rfl

@[simp, grind =]
theorem annualTimeGrid_apply (J' : ℕ) (s : Fin (J' + 1)) :
    annualTimeGrid J' s = (s.1 : ℝ) :=
  rfl

/-- Strict monotonicity of `annualTimeGrid`. -/
theorem strictMono_annualTimeGrid (J' : ℕ) :
    StrictMono (annualTimeGrid J') := by
  intro i j hij
  exact Nat.cast_lt.mpr hij

/-- End-of-year mortality reporting times $j \mapsto j + 1$ for annual epochs
$j \in \{0, \dots, J - 1\}$. -/
def annualReportTimes (J : ℕ) : Fin J → ℝ :=
  fun j ↦ (j.1 : ℝ) + 1

/-- Defining equation for `annualReportTimes`. -/
theorem annualReportTimes_def (J : ℕ) :
    annualReportTimes J = fun j ↦ (j.1 : ℝ) + 1 :=
  rfl

@[simp, grind =]
theorem annualReportTimes_apply (J : ℕ) (j : Fin J) :
    annualReportTimes J j = (j.1 : ℝ) + 1 :=
  rfl

/-- Every annual reporting time $j + 1$ is strictly positive (hence nonnegative). -/
theorem annualReportTimes_nonneg (J : ℕ) (j : Fin J) :
    0 ≤ annualReportTimes J j := by
  rw [annualReportTimes_apply]
  positivity

/-- Causal alignment between `annualReportTimes` and `annualTimeGrid`: for `j.1 < s.1`,
the end of year `j` satisfies $j + 1 \le s$. -/
theorem annualReportTimes_le_annualTimeGrid_of_lt {J J' : ℕ}
    (j : Fin J) (s : Fin J') (hlt : j.1 < s.1) :
    annualReportTimes J j ≤ annualTimeGrid J' s.castSucc := by
  simp only [annualReportTimes_apply, annualTimeGrid_apply, Fin.val_castSucc]
  exact_mod_cast Nat.succ_le_of_lt hlt

/-- Diagonal population age-structure matrix $\boldsymbol{U}_s = \mathrm{diag}(U_s)$ for year
epoch `s`. -/
def annualPopDiag {J' K' : ℕ} (U : Fin J' → Fin K' → ℝ) (s : Fin J') :
    Matrix (Fin K') (Fin K') ℝ :=
  Matrix.diagonal (U s)

/-- Defining equation for `annualPopDiag`. -/
theorem annualPopDiag_def {J' K' : ℕ} (U : Fin J' → Fin K' → ℝ) (s : Fin J') :
    annualPopDiag U s = Matrix.diagonal (U s) :=
  rfl

@[simp, grind =]
theorem annualPopDiag_apply_self {J' K' : ℕ} (U : Fin J' → Fin K' → ℝ) (s : Fin J') (r : Fin K') :
    annualPopDiag U s r r = U s r := by
  simp [annualPopDiag_def]

/-- Off-diagonal entries of `annualPopDiag` vanish. -/
theorem annualPopDiag_apply_of_ne {J' K' : ℕ} (U : Fin J' → Fin K' → ℝ) (s : Fin J')
    {r r' : Fin K'} (hne : r ≠ r') :
    annualPopDiag U s r r' = 0 := by
  simp [annualPopDiag_def, hne]

/-- Right-multiplying a cohort kernel matrix by `annualPopDiag U s` scales column `r` by `U s r`. -/
theorem mul_annualPopDiag_apply {K J' K' : ℕ} (M : Matrix (Fin K) (Fin K') ℝ)
    (U : Fin J' → Fin K' → ℝ) (s : Fin J') (k : Fin K) (r : Fin K') :
    (M * annualPopDiag U s) k r = M k r * U s r := by
  rw [annualPopDiag_def, Matrix.mul_diagonal]

/-- Annual cohort delay-kernel block $\boldsymbol{\Gamma}_{\ell} \in \mathbb{R}^{K \times K'}$
associated with integer epoch lag $\ell = j - s \ge 0$, integrating onset-to-death transitions over
$\tau \in (\ell, \ell + 1]$ from onset age bin $[a_0 + r, a_0 + r + 1)$ to death age bin
$[a_0 + k, a_0 + k + 1)$. -/
def annualDelayKernelBlock {K K' : ℕ} (γ : ℝ → ℝ) (a₀ : ℝ) (ℓ : ℕ) :
    Matrix (Fin K) (Fin K') ℝ :=
  Matrix.of fun k r ↦
    ∫ a in (a₀ + (k.1 : ℝ))..(a₀ + (k.1 : ℝ) + 1),
      ∫ τ in (ℓ : ℝ)..((ℓ : ℝ) + 1),
        if a - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1) then γ τ else 0

/-- Defining equation for `annualDelayKernelBlock`. -/
theorem annualDelayKernelBlock_def {K K' : ℕ} (γ : ℝ → ℝ) (a₀ : ℝ) (ℓ : ℕ) :
    (annualDelayKernelBlock γ a₀ ℓ : Matrix (Fin K) (Fin K') ℝ) =
      Matrix.of fun k r ↦
        ∫ a in (a₀ + (k.1 : ℝ))..(a₀ + (k.1 : ℝ) + 1),
          ∫ τ in (ℓ : ℝ)..((ℓ : ℝ) + 1),
            if a - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1) then γ τ else 0 :=
  rfl

@[simp, grind =]
theorem annualDelayKernelBlock_apply {K K' : ℕ} (γ : ℝ → ℝ) (a₀ : ℝ) (ℓ : ℕ)
    (k : Fin K) (r : Fin K') :
    annualDelayKernelBlock γ a₀ ℓ k r =
      ∫ a in (a₀ + (k.1 : ℝ))..(a₀ + (k.1 : ℝ) + 1),
        ∫ τ in (ℓ : ℝ)..((ℓ : ℝ) + 1),
          if a - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1) then γ τ else 0 :=
  rfl

/-- Entrywise nonnegativity of `annualDelayKernelBlock` for nonnegative delay densities `γ`. -/
theorem annualDelayKernelBlock_apply_nonneg {K K' : ℕ} {γ : ℝ → ℝ} (hγ : ∀ τ, 0 ≤ γ τ)
    (a₀ : ℝ) (ℓ : ℕ) (k : Fin K) (r : Fin K') :
    0 ≤ annualDelayKernelBlock γ a₀ ℓ k r := by
  rw [annualDelayKernelBlock_apply]
  refine intervalIntegral.integral_nonneg (by linarith) fun a _ ↦ ?_
  refine intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ ?_
  split_ifs
  · exact hγ τ
  · exact le_rfl

/-- Origin shift invariance: `annualDelayKernelBlock γ a₀ ℓ` is independent of the minimum-age
origin `a₀`. -/
theorem annualDelayKernelBlock_eq_zero_origin {K K' : ℕ} (γ : ℝ → ℝ) (a₀ : ℝ) (ℓ : ℕ) :
    (annualDelayKernelBlock γ a₀ ℓ : Matrix (Fin K) (Fin K') ℝ) =
      annualDelayKernelBlock γ 0 ℓ := by
  ext k r
  simp only [annualDelayKernelBlock_apply, zero_add]
  have hshift :
      (∫ a in (k.1 : ℝ)..((k.1 : ℝ) + 1),
        ∫ τ in (ℓ : ℝ)..((ℓ : ℝ) + 1),
          if (a₀ + a) - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1) then γ τ else 0) =
      ∫ a in (a₀ + (k.1 : ℝ))..(a₀ + (k.1 : ℝ) + 1),
        ∫ τ in (ℓ : ℝ)..((ℓ : ℝ) + 1),
          if a - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1) then γ τ else 0 := by
    simpa only [add_assoc] using
      (intervalIntegral.integral_comp_add_left
        (a := (k.1 : ℝ)) (b := (k.1 : ℝ) + 1)
        (fun a ↦ ∫ τ in (ℓ : ℝ)..((ℓ : ℝ) + 1),
          if a - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1) then γ τ else 0) a₀)
  rw [← hshift]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hmem : ((a₀ + a) - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1)) ↔
      (a - τ ∈ Set.Ico (r.1 : ℝ) ((r.1 : ℝ) + 1)) := by
    simp only [Set.mem_Ico]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [hmem]

/-- Entrywise factorization of `chronologicalBackcalcMatrix` on the uniform unit-step annual
cohort mesh: for any epochs `s.1 ≤ j.1`, the `(j, k), (s, r)` entry equals the `(k, r)` entry of
`annualDelayKernelBlock γ a₀ (j.1 - s.1) * annualPopDiag U s`. -/
theorem chronologicalBackcalcMatrix_annual_apply_of_le {K J K' J' : ℕ}
    (γ : ℝ → ℝ) (a₀ : ℝ) (U : Fin J' → Fin K' → ℝ)
    {j : Fin J} (k : Fin K) {s : Fin J'} (r : Fin K') (hsj : s.1 ≤ j.1) :
    chronologicalBackcalcMatrix
        (uniformAgeGrid a₀ K) (annualReportTimes J)
        (uniformAgeGrid a₀ K') (annualTimeGrid J') γ
        (piecewiseConstIncidence (uniformAgeGrid a₀ K') (annualTimeGrid J')
          (fun q ↦ U q.2 q.1))
        (j, k) (s, r) =
      ((annualDelayKernelBlock γ a₀ (j.1 - s.1) * annualPopDiag U s :
        Matrix (Fin K) (Fin K') ℝ)) k r := by
  rw [chronologicalBackcalcMatrix_apply, Prod.swap_prod_mk, Prod.swap_prod_mk,
    backcalcMatrix_apply, mul_annualPopDiag_apply, annualDelayKernelBlock_apply]
  have haMono : StrictMono (uniformAgeGrid a₀ K') := strictMono_uniformAgeGrid a₀ K'
  have htMono : StrictMono (annualTimeGrid J') := strictMono_annualTimeGrid J'
  have hPullPop :
      (∫ a in uniformAgeGrid a₀ K k.castSucc..uniformAgeGrid a₀ K k.succ,
        ∫ τ in (0 : ℝ)..annualReportTimes J j,
          γ τ *
            piecewiseConstIncidence (uniformAgeGrid a₀ K') (annualTimeGrid J')
              (fun q ↦ U q.2 q.1) (a - τ) (annualReportTimes J j - τ) *
            incidenceBasis (uniformAgeGrid a₀ K') (annualTimeGrid J') (r, s)
              (a - τ) (annualReportTimes J j - τ)) =
      (∫ a in uniformAgeGrid a₀ K k.castSucc..uniformAgeGrid a₀ K k.succ,
        ∫ τ in (0 : ℝ)..annualReportTimes J j,
          γ τ * incidenceBasis (uniformAgeGrid a₀ K') (annualTimeGrid J') (r, s)
            (a - τ) (annualReportTimes J j - τ)) * U s r := by
    have hPoint : ∀ a τ : ℝ,
        γ τ *
          piecewiseConstIncidence (uniformAgeGrid a₀ K') (annualTimeGrid J')
            (fun q ↦ U q.2 q.1) (a - τ) (annualReportTimes J j - τ) *
          incidenceBasis (uniformAgeGrid a₀ K') (annualTimeGrid J') (r, s)
            (a - τ) (annualReportTimes J j - τ) =
        (γ τ * incidenceBasis (uniformAgeGrid a₀ K') (annualTimeGrid J') (r, s)
            (a - τ) (annualReportTimes J j - τ)) * U s r := by
      intro a τ
      rw [mul_assoc, piecewiseConstIncidence_mul_incidenceBasis haMono htMono
        (fun q ↦ U q.2 q.1) (r, s)]
      ring
    simp_rw [hPoint, intervalIntegral.integral_mul_const]
  rw [hPullPop]
  congr 1
  have hkLo : uniformAgeGrid a₀ K k.castSucc = a₀ + (k.1 : ℝ) := by
    simp [uniformAgeGrid_apply, Fin.val_castSucc]
  have hkHi : uniformAgeGrid a₀ K k.succ = a₀ + (k.1 : ℝ) + 1 := by
    simp [uniformAgeGrid_apply, Nat.cast_add, add_assoc]
  rw [hkLo, hkHi]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  let ℓ : ℕ := j.1 - s.1
  have hℓ_cast : (ℓ : ℝ) = (j.1 : ℝ) - (s.1 : ℝ) := Nat.cast_sub hsj
  have hjHi : annualReportTimes J j = (j.1 : ℝ) + 1 := rfl
  have h0j : (0 : ℝ) ≤ (j.1 : ℝ) + 1 := by positivity
  have hℓ_le : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
  rw [hjHi, intervalIntegral.integral_of_le h0j, intervalIntegral.integral_of_le hℓ_le]
  have hsub : Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1) ⊆ Set.Ioc 0 ((j.1 : ℝ) + 1) := by
    intro τ ⟨hτ₁, hτ₂⟩
    have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    have hs_nonneg : (0 : ℝ) ≤ (s.1 : ℝ) := Nat.cast_nonneg s.1
    exact ⟨hℓ_nonneg.trans_lt hτ₁, by linarith⟩
  have hTimeIff : ∀ τ : ℝ,
      ((j.1 : ℝ) + 1 - τ ∈
        Set.Ico (annualTimeGrid J' s.castSucc) (annualTimeGrid J' s.succ)) ↔
      τ ∈ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1) := by
    intro τ
    simp only [annualTimeGrid_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Set.mem_Ico, Set.mem_Ioc, hℓ_cast]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hsdiff : ∀ τ ∈ Set.Ioc 0 ((j.1 : ℝ) + 1) \ Set.Ioc (ℓ : ℝ) ((ℓ : ℝ) + 1),
      γ τ * incidenceBasis (uniformAgeGrid a₀ K') (annualTimeGrid J') (r, s)
        (a - τ) ((j.1 : ℝ) + 1 - τ) = 0 := by
    intro τ hτ
    have hnot : ¬ (a - τ ∈ Set.Ico (uniformAgeGrid a₀ K' r.castSucc) (uniformAgeGrid a₀ K' r.succ) ∧
        (j.1 : ℝ) + 1 - τ ∈ Set.Ico (annualTimeGrid J' s.castSucc) (annualTimeGrid J' s.succ)) :=
      fun hmem ↦ hτ.2 ((hTimeIff τ).mp hmem.2)
    rw [incidenceBasis_of_notMem hnot, mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub hsdiff]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have htMem : (j.1 : ℝ) + 1 - τ ∈
      Set.Ico (annualTimeGrid J' s.castSucc) (annualTimeGrid J' s.succ) :=
    (hTimeIff τ).mpr hτ
  have hrLo : uniformAgeGrid a₀ K' r.castSucc = a₀ + (r.1 : ℝ) := by
    simp [uniformAgeGrid_apply, Fin.val_castSucc]
  have hrHi : uniformAgeGrid a₀ K' r.succ = a₀ + (r.1 : ℝ) + 1 := by
    simp [uniformAgeGrid_apply, Nat.cast_add, add_assoc]
  by_cases haMem : a - τ ∈ Set.Ico (a₀ + (r.1 : ℝ)) (a₀ + (r.1 : ℝ) + 1)
  · have haMem' :
        a - τ ∈ Set.Ico (uniformAgeGrid a₀ K' r.castSucc) (uniformAgeGrid a₀ K' r.succ) := by
      rwa [hrLo, hrHi]
    rw [incidenceBasis_of_mem haMem' htMem, mul_one]
    simp only [haMem, ↓reduceIte]
  · have hnot : ¬ (a - τ ∈ Set.Ico (uniformAgeGrid a₀ K' r.castSucc) (uniformAgeGrid a₀ K' r.succ) ∧
        (j.1 : ℝ) + 1 - τ ∈ Set.Ico (annualTimeGrid J' s.castSucc) (annualTimeGrid J' s.succ)) := by
      rw [hrLo, hrHi]
      exact fun h ↦ haMem h.1
    rw [incidenceBasis_of_notMem hnot, mul_zero]
    simp only [haMem, ↓reduceIte]

/-- Lower-triangular block factorization on the uniform annual cohort mesh: for every epoch pair
`s.1 ≤ j.1`, the `(j, s)` block of `chronologicalBackcalcMatrix` equals
`annualDelayKernelBlock γ a₀ (j.1 - s.1) * annualPopDiag U s`. -/
theorem submatrix_chronologicalBackcalcMatrix_annual_of_le {K J K' J' : ℕ}
    (γ : ℝ → ℝ) (a₀ : ℝ) (U : Fin J' → Fin K' → ℝ)
    {j : Fin J} {s : Fin J'} (hsj : s.1 ≤ j.1) :
    (chronologicalBackcalcMatrix
        (uniformAgeGrid a₀ K) (annualReportTimes J)
        (uniformAgeGrid a₀ K') (annualTimeGrid J') γ
        (piecewiseConstIncidence (uniformAgeGrid a₀ K') (annualTimeGrid J')
          (fun q ↦ U q.2 q.1))).submatrix (Prod.mk j) (Prod.mk s) =
      annualDelayKernelBlock γ a₀ (j.1 - s.1) * annualPopDiag U s := by
  ext k r
  exact chronologicalBackcalcMatrix_annual_apply_of_le γ a₀ U k r hsj

/-- Superdiagonal block vanishing on the uniform annual cohort mesh: for `j.1 < s.1`, the `(j, s)`
block of `chronologicalBackcalcMatrix` is the zero matrix. -/
theorem submatrix_chronologicalBackcalcMatrix_annual_of_lt {K J K' J' : ℕ}
    (γ : ℝ → ℝ) (a₀ : ℝ) (U : Fin J' → Fin K' → ℝ)
    {j : Fin J} {s : Fin J'} (hlt : j.1 < s.1) :
    (chronologicalBackcalcMatrix
        (uniformAgeGrid a₀ K) (annualReportTimes J)
        (uniformAgeGrid a₀ K') (annualTimeGrid J') γ
        (piecewiseConstIncidence (uniformAgeGrid a₀ K') (annualTimeGrid J')
          (fun q ↦ U q.2 q.1))).submatrix (Prod.mk j) (Prod.mk s) = 0 := by
  ext k r
  exact chronologicalBackcalcMatrix_eq_zero_of_lt_epoch
    (uniformAgeGrid a₀ K) (annualReportTimes J)
    (uniformAgeGrid a₀ K') (annualTimeGrid J') γ _ k r
    (annualReportTimes_nonneg J j)
    (fun j' s' hlt' ↦ annualReportTimes_le_annualTimeGrid_of_lt j' s' hlt') hlt

/-- Complete chronological block decomposition on the uniform annual cohort mesh: the `(j, s)`
block of `chronologicalBackcalcMatrix` equals $\boldsymbol{\Gamma}_{j - s} \boldsymbol{U}_s$ for
$s \le j$ and $0$ for $j < s$. -/
theorem submatrix_chronologicalBackcalcMatrix_annual {K J K' J' : ℕ}
    (γ : ℝ → ℝ) (a₀ : ℝ) (U : Fin J' → Fin K' → ℝ)
    (j : Fin J) (s : Fin J') :
    (chronologicalBackcalcMatrix
        (uniformAgeGrid a₀ K) (annualReportTimes J)
        (uniformAgeGrid a₀ K') (annualTimeGrid J') γ
        (piecewiseConstIncidence (uniformAgeGrid a₀ K') (annualTimeGrid J')
          (fun q ↦ U q.2 q.1))).submatrix (Prod.mk j) (Prod.mk s) =
      if s.1 ≤ j.1 then annualDelayKernelBlock γ a₀ (j.1 - s.1) * annualPopDiag U s else 0 := by
  split_ifs with hsj
  · exact submatrix_chronologicalBackcalcMatrix_annual_of_le γ a₀ U hsj
  · exact submatrix_chronologicalBackcalcMatrix_annual_of_lt γ a₀ U (not_le.mp hsj)

end

end Papers.arxiv_2507_20179
