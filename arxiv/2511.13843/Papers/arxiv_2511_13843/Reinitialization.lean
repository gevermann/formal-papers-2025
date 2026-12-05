module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian G. Soltes, "QUASAR: An Evolutionary
   Algorithm to Accelerate High-Dimensional Numerical Optimization", arXiv:2511.13843,
   https://arxiv.org/abs/2511.13843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianSum
public import PaperLib.Statistics.SampleCovariance.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_13843.CrossoverSelection

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUASAR Asymptotic Reinitialization and Generational Evolution

Formalization of Section 2.5 ("Asymptotic Reinitialization") and the complete generational
evolution loop of Julian G. Soltes, "QUASAR: An Evolutionary Algorithm to Accelerate
High-Dimensional Numerical Optimization" (`arXiv:2511.13843`,
`QUASAR.tex:214–266`), under standard Lean axioms.

## Main declarations

- **Asymptotic reinitialization schedule (§2.5, eq. 220)**: `defaultPFinal`, `defaultGFinal`,
  `defaultRidgeEps`, `reinitCount`, `reinitRankThreshold`, `eliteCount`, `reinitProb`, and exact
  value, positivity, unit-interval, strict-antitonicity, and zero-limit theorems
  (`reinitProb_zero`, `reinitProb_target`, `reinitProb_pos`, `reinitProb_le_one`,
  `reinitProb_lt_one`, `reinitProb_strictAnti`, `reinitProb_tendsto_zero`,
  `reinitProb_gMax_lt_pFinal`).
- **Top-`M` elite slice, mean, and ridge-regularized covariance (§2.5, eq. 228–235)**:
  `topEliteSlice`, `topEliteMean`, `topEliteSampleCov`, `topEliteCov`, box-feasibility of
  `topEliteSlice` and `topEliteMean` (`topEliteSlice_mem_boxSet`, `topEliteMean_mem_boxSet`),
  symmetry, Hermitian structure, positive semidefiniteness, strict positive definiteness,
  determinant positivity, eigenvalue lower bounds (`eigenvalues₀_topEliteCov_ge`), and
  small-sample singularity of the unregularized sample covariance when `M ≤ D`
  (`det_topEliteSampleCov_eq_zero_of_le`, `not_posDef_topEliteSampleCov_of_le`).
- **Exploration noise, Gaussian convolution, and box clipping (§2.5, eq. 240–252)**:
  `reinitNoiseDiag`, `reinitNoiseCov`, `reinitTotalCov`, positive definiteness and determinant
  positivity of `reinitTotalCov`, convolution law `hasLaw_reinitNoisySample`, and Euclidean box
  clipping `clipToBox` with feasibility, idempotence, `Set.projIcc` representation,
  `1`-Lipschitz continuity, and `GameTheory.hilbertProjection` identification.
- **Full QUASAR generational step and trajectory**: `quasarIndivStep`, `quasarGenStep`,
  `quasarTrajectory`, search-box preservation (`quasarGenStep_mem_boxSet`,
  `quasarTrajectory_mem_boxSet`), bypass of reinitialization when `N < D`
  (`quasarGenStep_eq_crossover_of_lt_dim`), protection of the best-ranked individual
  (`quasarGenStep_best_eq_greedySelect`), single-step minimum-cost descent
  (`popMinCost_quasarGenStep_le`), and trajectory-level antitone minimum cost
  (`antitone_popMinCost_quasarTrajectory`).
- **Non-degenerate benchmark witness (`D = 2, N = 8, M = 2`)**: quadratic sphere objective
  `sphereObj` on `[-5, 5]²` with `8` pairwise distinct individuals verifying `eliteCount 8 = 2`,
  `reinitRankThreshold 8 = 6`, singularity of `topEliteSampleCov` alongside strict positive
  definiteness of `topEliteCov (10⁻¹²)` and `reinitTotalCov`, boundary clipping of `!₂[8, -7]` to
  `!₂[5, -5]`, reinitialization of worst-33% individuals, protection of rank `0`, and strict
  `popMinCost` decrease in one `quasarGenStep`.

## Source correspondence

- `QUASAR.tex:214–224` (§2.5): `defaultPFinal`, `defaultGFinal`, `reinitCount`,
  `reinitRankThreshold`, `reinitProb`, and its decay properties.
- `QUASAR.tex:225–236` (§2.5): `eliteCount`, `defaultRidgeEps`, `topEliteSlice`, `topEliteMean`,
  `topEliteSampleCov`, `topEliteCov`, small-sample singularity, and `N < D` bypass.
- `QUASAR.tex:237–256` (§2.5): `reinitNoiseDiag`, `reinitNoiseCov`, `reinitTotalCov`,
  `hasLaw_reinitNoisySample`, and `clipToBox`.
- `QUASAR.tex:208–266` (§2.4–§2.5, generational workflow): `quasarIndivStep`, `quasarGenStep`,
  `quasarTrajectory`, and elitist minimum-cost monotonicity.

## Formalization Notes

- Section 2.5 (`QUASAR.tex:235`, `406`, `455`) states that reinitialization is bypassed when
  $N < D$ and cites the $N = 100$ sample-variant trials (`D = 100`, `QUASAR.tex:296`, `308–309`)
  as an instance where reinitialization is skipped; at $N = D = 100$, the strict inequality
  $N < D$ does not hold (`¬ (100 < 100)`), whereas `eliteCount 100 = 25 ≤ 100 = D` still makes
  the unregularized sample covariance singular (`det_topEliteSampleCov_eq_zero_of_le`).
  `quasarIndivStep` implements the explicit condition `D ≤ N` (`¬ N < D`) stated at
  `QUASAR.tex:235, 257`.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2511_13843

/-! ### 1. Asymptotic Reinitialization Schedule (§2.5, eq. 220) -/

section Schedule

/-- Default final reinitialization probability `P_final = 0.33` (`QUASAR.tex:223`). -/
noncomputable def defaultPFinal : ℝ := 33 / 100

/-- Definitional equality for `defaultPFinal`. -/
theorem defaultPFinal_def : defaultPFinal = 33 / 100 := rfl

/-- Default target generation fraction `g_final = 0.33` (`QUASAR.tex:223`). -/
noncomputable def defaultGFinal : ℝ := 33 / 100

/-- Definitional equality for `defaultGFinal`. -/
theorem defaultGFinal_def : defaultGFinal = 33 / 100 := rfl

/-- Default diagonal ridge regularization scalar `ε = 10⁻¹²` (`QUASAR.tex:235`). -/
noncomputable def defaultRidgeEps : ℝ := (10 : ℝ) ^ (-12 : ℤ)

/-- Definitional equality for `defaultRidgeEps`. -/
theorem defaultRidgeEps_def : defaultRidgeEps = (10 : ℝ) ^ (-12 : ℤ) := rfl

/-- Positivity of `defaultPFinal`. -/
theorem defaultPFinal_pos : 0 < defaultPFinal := by
  rw [defaultPFinal_def]
  norm_num

/-- `defaultPFinal < 1`. -/
theorem defaultPFinal_lt_one : defaultPFinal < 1 := by
  rw [defaultPFinal_def]
  norm_num

/-- Positivity of `defaultGFinal`. -/
theorem defaultGFinal_pos : 0 < defaultGFinal := by
  rw [defaultGFinal_def]
  norm_num

/-- `defaultGFinal < 1`. -/
theorem defaultGFinal_lt_one : defaultGFinal < 1 := by
  rw [defaultGFinal_def]
  norm_num

/-- Positivity of `defaultRidgeEps`. -/
theorem defaultRidgeEps_pos : 0 < defaultRidgeEps := by
  rw [defaultRidgeEps_def]
  positivity

/-- Number of worst-ranked individuals eligible for reinitialization (`33%` of `N`, rounded down;
`QUASAR.tex:215`). -/
def reinitCount (N : ℕ) : ℕ := (33 * N) / 100

/-- Definitional equality for `reinitCount`. -/
theorem reinitCount_def (N : ℕ) : reinitCount N = (33 * N) / 100 := rfl

/-- `reinitCount N ≤ N`. -/
theorem reinitCount_le (N : ℕ) : reinitCount N ≤ N := by
  rw [reinitCount_def]
  omega

/-- For any nonempty population (`1 ≤ N`), strictly fewer than `N` individuals are reinitialized. -/
theorem reinitCount_lt {N : ℕ} (hN : 1 ≤ N) : reinitCount N < N := by
  rw [reinitCount_def]
  omega

/-- Zero-based rank threshold `N - reinitCount N`: individuals with `reinitRankThreshold N ≤ rank`
belong to the worst `33%` tail eligible for reinitialization. -/
def reinitRankThreshold (N : ℕ) : ℕ := N - reinitCount N

/-- Definitional equality for `reinitRankThreshold`. -/
theorem reinitRankThreshold_def (N : ℕ) : reinitRankThreshold N = N - reinitCount N := rfl

/-- `reinitRankThreshold N ≤ N`. -/
theorem reinitRankThreshold_le (N : ℕ) : reinitRankThreshold N ≤ N := by
  rw [reinitRankThreshold_def]
  exact Nat.sub_le N _

/-- For any nonempty population (`1 ≤ N`), `1 ≤ reinitRankThreshold N`, so the best-ranked
individual (`rank = 0`) is never eligible for reinitialization. -/
theorem reinitRankThreshold_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ reinitRankThreshold N := by
  rw [reinitRankThreshold_def, reinitCount_def]
  omega

/-- Number of top-performing individuals (`25%` of `N`, rounded down) used to estimate the elite
mean and covariance (`QUASAR.tex:225`). -/
def eliteCount (N : ℕ) : ℕ := N / 4

/-- Definitional equality for `eliteCount`. -/
theorem eliteCount_def (N : ℕ) : eliteCount N = N / 4 := rfl

/-- `eliteCount N ≤ N`. -/
theorem eliteCount_le (N : ℕ) : eliteCount N ≤ N := by
  rw [eliteCount_def]
  exact Nat.div_le_self N 4

/-- Asymptotic reinitialization probability at generation `g` (`QUASAR.tex:220`):
`P_reinit(g) = exp ((log pFinal / (gFinal * gMax)) * g)`. -/
noncomputable def reinitProb (pFinal gFinal gMax g : ℝ) : ℝ :=
  Real.exp (Real.log pFinal / (gFinal * gMax) * g)

/-- Definitional equality for `reinitProb`. -/
theorem reinitProb_def (pFinal gFinal gMax g : ℝ) :
    reinitProb pFinal gFinal gMax g = Real.exp (Real.log pFinal / (gFinal * gMax) * g) := rfl

/-- At generation `g = 0`, the reinitialization probability equals `1`. -/
@[simp]
theorem reinitProb_zero (pFinal gFinal gMax : ℝ) :
    reinitProb pFinal gFinal gMax 0 = 1 := by
  simp [reinitProb_def]

/-- At generation `g = gFinal * gMax`, the reinitialization probability reaches `pFinal`
(`QUASAR.tex:223`). -/
theorem reinitProb_target {pFinal gFinal gMax : ℝ} (hp0 : 0 < pFinal)
    (hgF : 0 < gFinal) (hgM : 0 < gMax) :
    reinitProb pFinal gFinal gMax (gFinal * gMax) = pFinal := by
  have hprod : gFinal * gMax ≠ 0 := (mul_pos hgF hgM).ne'
  rw [reinitProb_def, div_mul_cancel₀ _ hprod, Real.exp_log hp0]

/-- `reinitProb` is strictly positive for all inputs. -/
theorem reinitProb_pos (pFinal gFinal gMax g : ℝ) :
    0 < reinitProb pFinal gFinal gMax g :=
  Real.exp_pos _

/-- For `0 < pFinal ≤ 1`, `0 < gFinal`, `0 < gMax`, and `0 ≤ g`, `reinitProb` is at most `1`. -/
theorem reinitProb_le_one {pFinal gFinal gMax g : ℝ} (hp0 : 0 < pFinal) (hp1 : pFinal ≤ 1)
    (hgF : 0 < gFinal) (hgM : 0 < gMax) (hg : 0 ≤ g) :
    reinitProb pFinal gFinal gMax g ≤ 1 := by
  have hlog : Real.log pFinal ≤ 0 := Real.log_nonpos hp0.le hp1
  have hprod : 0 < gFinal * gMax := mul_pos hgF hgM
  have hexp : Real.log pFinal / (gFinal * gMax) * g ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hlog hprod.le) hg
  exact Real.exp_le_one_iff.mpr hexp

/-- For `0 < pFinal < 1`, `0 < gFinal`, `0 < gMax`, and `0 < g`, `reinitProb` is strictly below
`1`. -/
theorem reinitProb_lt_one {pFinal gFinal gMax g : ℝ} (hp0 : 0 < pFinal) (hp1 : pFinal < 1)
    (hgF : 0 < gFinal) (hgM : 0 < gMax) (hg : 0 < g) :
    reinitProb pFinal gFinal gMax g < 1 := by
  have hlog : Real.log pFinal < 0 := Real.log_neg hp0 hp1
  have hprod : 0 < gFinal * gMax := mul_pos hgF hgM
  have hexp : Real.log pFinal / (gFinal * gMax) * g < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hlog hprod) hg
  exact Real.exp_lt_one_iff.mpr hexp

/-- For `0 < pFinal < 1`, `0 < gFinal`, and `0 < gMax`, `reinitProb` is strictly decreasing in `g`.
-/
theorem reinitProb_strictAnti {pFinal gFinal gMax : ℝ} (hp0 : 0 < pFinal) (hp1 : pFinal < 1)
    (hgF : 0 < gFinal) (hgM : 0 < gMax) :
    StrictAnti (reinitProb pFinal gFinal gMax) := by
  intro g₁ g₂ hg
  have hslope : Real.log pFinal / (gFinal * gMax) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hp0 hp1) (mul_pos hgF hgM)
  exact Real.exp_strictMono (mul_lt_mul_of_neg_left hg hslope)

/-- As `g → ∞`, `reinitProb` decays asymptotically to `0`. -/
theorem reinitProb_tendsto_zero {pFinal gFinal gMax : ℝ} (hp0 : 0 < pFinal) (hp1 : pFinal < 1)
    (hgF : 0 < gFinal) (hgM : 0 < gMax) :
    Filter.Tendsto (reinitProb pFinal gFinal gMax) Filter.atTop (nhds 0) := by
  have hslope : Real.log pFinal / (gFinal * gMax) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg hp0 hp1) (mul_pos hgF hgM)
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hslope)

/-- When `gFinal < 1`, the reinitialization probability at the final generation `gMax` is strictly
smaller than `pFinal`. -/
theorem reinitProb_gMax_lt_pFinal {pFinal gFinal gMax : ℝ} (hp0 : 0 < pFinal) (hp1 : pFinal < 1)
    (hgF : 0 < gFinal) (hgF1 : gFinal < 1) (hgM : 0 < gMax) :
    reinitProb pFinal gFinal gMax gMax < pFinal := by
  have hlt : gFinal * gMax < gMax := (mul_lt_iff_lt_one_left hgM).mpr hgF1
  calc
    reinitProb pFinal gFinal gMax gMax
      < reinitProb pFinal gFinal gMax (gFinal * gMax) :=
        reinitProb_strictAnti hp0 hp1 hgF hgM hlt
    _ = pFinal := reinitProb_target hp0 hgF hgM

end Schedule

/-! ### 2. Top-`M` Elite Slice, Mean, and Regularized Covariance (§2.5, eq. 228–235) -/

section TopEliteCovariance

/-- Top `M` lowest-cost individuals of `pop` under objective `f`, indexed by rank `0, ..., M - 1`
(`M ≤ N`). -/
noncomputable def topEliteSlice {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    Fin M → EuclideanSpace ℝ (Fin D) :=
  fun i ↦ Optimization.Biogeography.sortedPop f pop ⟨i.val, Nat.lt_of_lt_of_le i.isLt hMN⟩

/-- Definitional equality for `topEliteSlice`. -/
theorem topEliteSlice_def {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    topEliteSlice M hMN f pop =
      fun i ↦ Optimization.Biogeography.sortedPop f pop ⟨i.val, Nat.lt_of_lt_of_le i.isLt hMN⟩ :=
  rfl

/-- Pointwise evaluation of `topEliteSlice`. -/
@[simp, grind =]
theorem topEliteSlice_apply {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin M) :
    topEliteSlice M hMN f pop i =
      Optimization.Biogeography.sortedPop f pop ⟨i.val, Nat.lt_of_lt_of_le i.isLt hMN⟩ :=
  rfl

/-- Objective values along `topEliteSlice` are monotone nondecreasing. -/
theorem monotone_obj_topEliteSlice {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    Monotone (fun i ↦ f (topEliteSlice M hMN f pop i)) :=
  fun _ _ hij ↦ Optimization.Biogeography.monotone_cost_sortedPop f pop hij

/-- Every entry of `topEliteSlice` belongs to `pop`. -/
theorem topEliteSlice_mem_range {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin M) :
    ∃ j : Fin N, topEliteSlice M hMN f pop i = pop j :=
  Optimization.Biogeography.sortedPop_mem_range f pop _

/-- Every entry of `topEliteSlice` remains inside `boxSet bLow bHigh` whenever `pop` does. -/
theorem topEliteSlice_mem_boxSet {D N : ℕ} {bLow bHigh : Fin D → ℝ} (M : ℕ) (hMN : M ≤ N)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {pop : Fin N → EuclideanSpace ℝ (Fin D)}
    (hpop : ∀ j, pop j ∈ boxSet bLow bHigh) (i : Fin M) :
    topEliteSlice M hMN f pop i ∈ boxSet bLow bHigh :=
  Optimization.Biogeography.sortedPop_preserves f hpop _

/-- Empirical mean `μ` of the top `M` elite individuals (`QUASAR.tex:228`). -/
noncomputable def topEliteMean {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  TauCeti.finiteMean ℝ (topEliteSlice M hMN f pop)

/-- Definitional equality for `topEliteMean`. -/
theorem topEliteMean_def {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    topEliteMean M hMN f pop = TauCeti.finiteMean ℝ (topEliteSlice M hMN f pop) := rfl

/-- Explicit `M⁻¹ • ∑ i, topEliteSlice ... i` formula for `topEliteMean` (`QUASAR.tex:228`). -/
theorem topEliteMean_eq_inv_smul_sum {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    topEliteMean M hMN f pop = (M : ℝ)⁻¹ • ∑ i : Fin M, topEliteSlice M hMN f pop i := by
  rw [topEliteMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]

/-- For `0 < M`, the elite mean `topEliteMean` lies in `boxSet bLow bHigh` whenever every member
of `pop` does (by convexity of `boxSet bLow bHigh`). -/
theorem topEliteMean_mem_boxSet {D N : ℕ} {bLow bHigh : Fin D → ℝ} (M : ℕ) (hMN : M ≤ N)
    (hM : 0 < M) {f : EuclideanSpace ℝ (Fin D) → ℝ} {pop : Fin N → EuclideanSpace ℝ (Fin D)}
    (hpop : ∀ j, pop j ∈ boxSet bLow bHigh) :
    topEliteMean M hMN f pop ∈ boxSet bLow bHigh := by
  rw [topEliteMean_def, TauCeti.finiteMean_def]
  refine (convex_boxSet bLow bHigh).centerMass_mem (fun _ _ ↦ zero_le_one) ?_
    fun i _ ↦ topEliteSlice_mem_boxSet M hMN hpop i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_pos.mpr hM

/-- Unregularized Bessel-corrected sample covariance matrix of the top `M` elite individuals. -/
noncomputable def topEliteSampleCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  ProbabilityTheory.besselSampleCov (topEliteSlice M hMN f pop)

/-- Definitional equality for `topEliteSampleCov`. -/
theorem topEliteSampleCov_def {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    topEliteSampleCov M hMN f pop =
      ProbabilityTheory.besselSampleCov (topEliteSlice M hMN f pop) := rfl

/-- Entrywise evaluation of `topEliteSampleCov`. -/
theorem topEliteSampleCov_apply {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (j k : Fin D) :
    topEliteSampleCov M hMN f pop j k =
      ((M : ℝ) - 1)⁻¹ *
        ∑ i : Fin M,
          (topEliteSlice M hMN f pop i - topEliteMean M hMN f pop) j *
            (topEliteSlice M hMN f pop i - topEliteMean M hMN f pop) k := by
  simp [topEliteSampleCov_def, topEliteMean_def, ProbabilityTheory.besselSampleCov_apply]

/-- `topEliteSampleCov` is symmetric. -/
theorem isSymm_topEliteSampleCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    (topEliteSampleCov M hMN f pop).IsSymm :=
  ProbabilityTheory.isSymm_besselSampleCov _

/-- `topEliteSampleCov` is Hermitian (real symmetric). -/
theorem isHermitian_topEliteSampleCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    (topEliteSampleCov M hMN f pop).IsHermitian :=
  ProbabilityTheory.isHermitian_besselSampleCov _

/-- `topEliteSampleCov` is positive semidefinite. -/
theorem posSemidef_topEliteSampleCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) :
    (topEliteSampleCov M hMN f pop).PosSemidef :=
  ProbabilityTheory.posSemidef_besselSampleCov _

/-- Diagonal-ridge-regularized elite covariance matrix `Σ = topEliteSampleCov + ε I`
(`QUASAR.tex:232`). -/
noncomputable def topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (ε : ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  ProbabilityTheory.diagRidgeCov ε (topEliteSampleCov M hMN f pop)

/-- Definitional equality for `topEliteCov`. -/
theorem topEliteCov_def {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (ε : ℝ) :
    topEliteCov M hMN f pop ε =
      ProbabilityTheory.diagRidgeCov ε (topEliteSampleCov M hMN f pop) := rfl

/-- Entrywise evaluation of `topEliteCov`. -/
@[simp, grind =]
theorem topEliteCov_apply {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (ε : ℝ)
    (j k : Fin D) :
    topEliteCov M hMN f pop ε j k =
      topEliteSampleCov M hMN f pop j k + if j = k then ε else 0 :=
  ProbabilityTheory.diagRidgeCov_apply ε (topEliteSampleCov M hMN f pop) j k

/-- `topEliteCov` is symmetric. -/
theorem isSymm_topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (ε : ℝ) :
    (topEliteCov M hMN f pop ε).IsSymm :=
  ProbabilityTheory.isSymm_diagRidgeCov ε (isSymm_topEliteSampleCov M hMN f pop)

/-- `topEliteCov` is Hermitian (real symmetric). -/
theorem isHermitian_topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D)) (ε : ℝ) :
    (topEliteCov M hMN f pop ε).IsHermitian :=
  ProbabilityTheory.isHermitian_diagRidgeCov ε (isHermitian_topEliteSampleCov M hMN f pop)

/-- For `0 ≤ ε`, `topEliteCov` is positive semidefinite. -/
theorem posSemidef_topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (topEliteCov M hMN f pop ε).PosSemidef :=
  ProbabilityTheory.posSemidef_diagRidgeCov hε (posSemidef_topEliteSampleCov M hMN f pop)

/-- For `0 < ε`, `topEliteCov` is strictly positive definite (`QUASAR.tex:235`). -/
theorem posDef_topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 < ε) :
    (topEliteCov M hMN f pop ε).PosDef :=
  ProbabilityTheory.posDef_diagRidgeCov hε (posSemidef_topEliteSampleCov M hMN f pop)

/-- For `0 < ε`, `topEliteCov` has strictly positive determinant. -/
theorem det_pos_topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 < ε) :
    0 < (topEliteCov M hMN f pop ε).det :=
  ProbabilityTheory.det_pos_diagRidgeCov hε (posSemidef_topEliteSampleCov M hMN f pop)

/-- For `0 < ε`, the determinant of `topEliteCov` is a unit. -/
theorem isUnit_det_topEliteCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 < ε) :
    IsUnit (topEliteCov M hMN f pop ε).det :=
  ProbabilityTheory.isUnit_det_diagRidgeCov hε (posSemidef_topEliteSampleCov M hMN f pop)

/-- For every `ε : ℝ`, every sorted eigenvalue of `topEliteCov` is at least `ε`. -/
theorem eigenvalues₀_topEliteCov_ge {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (k : Fin (Fintype.card (Fin D))) :
    ε ≤ (isHermitian_topEliteCov M hMN f pop ε).eigenvalues₀ k :=
  ProbabilityTheory.eigenvalues₀_diagRidgeCov_ge ε (posSemidef_topEliteSampleCov M hMN f pop) k

/-- Small-sample singularity: whenever `1 ≤ D` and `M ≤ D`, the unregularized sample covariance
`topEliteSampleCov` has determinant `0`. -/
theorem det_topEliteSampleCov_eq_zero_of_le {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (hD : 1 ≤ D) (hMD : M ≤ D) :
    (topEliteSampleCov M hMN f pop).det = 0 :=
  ProbabilityTheory.det_besselSampleCov_eq_zero_of_card_le (topEliteSlice M hMN f pop)
    (by simpa using hD) (by simpa using hMD)

/-- Whenever `1 ≤ D` and `M ≤ D`, the unregularized sample covariance `topEliteSampleCov` is never
positive definite, motivating the ridge term `ε I` (`QUASAR.tex:235`). -/
theorem not_posDef_topEliteSampleCov_of_le {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (hD : 1 ≤ D) (hMD : M ≤ D) :
    ¬ (topEliteSampleCov M hMN f pop).PosDef :=
  ProbabilityTheory.not_posDef_besselSampleCov_of_card_le (topEliteSlice M hMN f pop)
    (by simpa using hD) (by simpa using hMD)

end TopEliteCovariance

/-! ### 3. Exploration Noise, Gaussian Convolution, and Box Clipping (§2.5, eq. 240–252) -/

section ExplorationNoiseAndClipping

/-- Coordinatewise exploration noise variance `((bHigh n - bLow n) / 20) ^ 2`
(`QUASAR.tex:246`). -/
noncomputable def reinitNoiseDiag {D : ℕ} (bLow bHigh : Fin D → ℝ) : Fin D → ℝ :=
  fun n ↦ ((bHigh n - bLow n) / 20) ^ 2

/-- Definitional equality for `reinitNoiseDiag`. -/
theorem reinitNoiseDiag_def {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    reinitNoiseDiag bLow bHigh = fun n ↦ ((bHigh n - bLow n) / 20) ^ 2 := rfl

/-- Pointwise evaluation of `reinitNoiseDiag`. -/
@[simp, grind =]
theorem reinitNoiseDiag_apply {D : ℕ} (bLow bHigh : Fin D → ℝ) (n : Fin D) :
    reinitNoiseDiag bLow bHigh n = ((bHigh n - bLow n) / 20) ^ 2 := rfl

/-- Every coordinate entry of `reinitNoiseDiag` is nonnegative. -/
theorem reinitNoiseDiag_nonneg {D : ℕ} (bLow bHigh : Fin D → ℝ) (n : Fin D) :
    0 ≤ reinitNoiseDiag bLow bHigh n :=
  sq_nonneg _

/-- Diagonal covariance matrix of the additive exploration noise `δ` (`QUASAR.tex:246`). -/
noncomputable def reinitNoiseCov {D : ℕ} (bLow bHigh : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (reinitNoiseDiag bLow bHigh)

/-- Definitional equality for `reinitNoiseCov`. -/
theorem reinitNoiseCov_def {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    reinitNoiseCov bLow bHigh = Matrix.diagonal (reinitNoiseDiag bLow bHigh) := rfl

/-- Entrywise evaluation of `reinitNoiseCov`. -/
@[simp, grind =]
theorem reinitNoiseCov_apply {D : ℕ} (bLow bHigh : Fin D → ℝ) (j k : Fin D) :
    reinitNoiseCov bLow bHigh j k = if j = k then reinitNoiseDiag bLow bHigh j else 0 := by
  simp [reinitNoiseCov_def, Matrix.diagonal_apply]

/-- `reinitNoiseCov` is symmetric. -/
theorem isSymm_reinitNoiseCov {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    (reinitNoiseCov bLow bHigh).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `reinitNoiseCov` is Hermitian (real symmetric). -/
theorem isHermitian_reinitNoiseCov {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    (reinitNoiseCov bLow bHigh).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- `reinitNoiseCov` is positive semidefinite. -/
theorem posSemidef_reinitNoiseCov {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    (reinitNoiseCov bLow bHigh).PosSemidef :=
  Matrix.PosSemidef.diagonal (reinitNoiseDiag_nonneg bLow bHigh)

/-- Total covariance `topEliteCov + reinitNoiseCov` of the noisy reinitialization sample
`Z + Δ` (`QUASAR.tex:240`). -/
noncomputable def reinitTotalCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (bLow bHigh : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  topEliteCov M hMN f pop ε + reinitNoiseCov bLow bHigh

/-- Definitional equality for `reinitTotalCov`. -/
theorem reinitTotalCov_def {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (bLow bHigh : Fin D → ℝ) :
    reinitTotalCov M hMN f pop ε bLow bHigh =
      topEliteCov M hMN f pop ε + reinitNoiseCov bLow bHigh := rfl

/-- `reinitTotalCov` is symmetric. -/
theorem isSymm_reinitTotalCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (bLow bHigh : Fin D → ℝ) :
    (reinitTotalCov M hMN f pop ε bLow bHigh).IsSymm :=
  (isSymm_topEliteCov M hMN f pop ε).add (isSymm_reinitNoiseCov bLow bHigh)

/-- `reinitTotalCov` is Hermitian (real symmetric). -/
theorem isHermitian_reinitTotalCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (ε : ℝ) (bLow bHigh : Fin D → ℝ) :
    (reinitTotalCov M hMN f pop ε bLow bHigh).IsHermitian :=
  (isHermitian_topEliteCov M hMN f pop ε).add (isHermitian_reinitNoiseCov bLow bHigh)

/-- For `0 ≤ ε`, `reinitTotalCov` is positive semidefinite. -/
theorem posSemidef_reinitTotalCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 ≤ ε) (bLow bHigh : Fin D → ℝ) :
    (reinitTotalCov M hMN f pop ε bLow bHigh).PosSemidef :=
  (posSemidef_topEliteCov M hMN f pop hε).add (posSemidef_reinitNoiseCov bLow bHigh)

/-- For `0 < ε`, `reinitTotalCov` is strictly positive definite. -/
theorem posDef_reinitTotalCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 < ε) (bLow bHigh : Fin D → ℝ) :
    (reinitTotalCov M hMN f pop ε bLow bHigh).PosDef :=
  (posDef_topEliteCov M hMN f pop hε).add_posSemidef (posSemidef_reinitNoiseCov bLow bHigh)

/-- For `0 < ε`, `reinitTotalCov` has strictly positive determinant. -/
theorem det_pos_reinitTotalCov {D N : ℕ} (M : ℕ) (hMN : M ≤ N)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    {ε : ℝ} (hε : 0 < ε) (bLow bHigh : Fin D → ℝ) :
    0 < (reinitTotalCov M hMN f pop ε bLow bHigh).det :=
  (posDef_reinitTotalCov M hMN f pop hε bLow bHigh).det_pos

/-- Multivariate Gaussian convolution law for reinitialization sampling (`QUASAR.tex:240`):
if `Z ~ N(topEliteMean, topEliteCov)` and `Δ ~ N(0, reinitNoiseCov)` are independent with
`0 ≤ ε`, then `Z + Δ ~ N(topEliteMean, reinitTotalCov)`. -/
theorem hasLaw_reinitNoisySample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D N : ℕ} (M : ℕ) (hMN : M ≤ N) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop : Fin N → EuclideanSpace ℝ (Fin D)) {ε : ℝ} (hε : 0 ≤ ε)
    (bLow bHigh : Fin D → ℝ) {Z Δ : Ω → EuclideanSpace ℝ (Fin D)}
    (hIndep : IndepFun Z Δ P)
    (hZ : HasLaw Z (multivariateGaussian (topEliteMean M hMN f pop)
      (topEliteCov M hMN f pop ε)) P)
    (hΔ : HasLaw Δ (multivariateGaussian 0 (reinitNoiseCov bLow bHigh)) P) :
    HasLaw (Z + Δ) (multivariateGaussian (topEliteMean M hMN f pop)
      (reinitTotalCov M hMN f pop ε bLow bHigh)) P := by
  simpa only [add_zero, reinitTotalCov_def] using
    hIndep.hasLaw_add_multivariateGaussian hZ hΔ
      (posSemidef_topEliteCov M hMN f pop hε) (posSemidef_reinitNoiseCov bLow bHigh)

/-- Coordinatewise clipping of a candidate vector `y` onto the finite search box
`boxSet bLow bHigh` via `BoxProjection.extendedEuclideanBoxProj` (`QUASAR.tex:252`). -/
def clipToBox {D : ℕ} (bLow bHigh : Fin D → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  BoxProjection.extendedEuclideanBoxProj (fun n ↦ (bLow n : EReal))
    (fun n ↦ (bHigh n : EReal)) y

/-- Definitional equality for `clipToBox`. -/
theorem clipToBox_def {D : ℕ} (bLow bHigh : Fin D → ℝ) (y : EuclideanSpace ℝ (Fin D)) :
    clipToBox bLow bHigh y =
      BoxProjection.extendedEuclideanBoxProj (fun n ↦ (bLow n : EReal))
        (fun n ↦ (bHigh n : EReal)) y := rfl

/-- Coordinatewise evaluation of `clipToBox`. -/
@[simp, grind =]
theorem clipToBox_apply {D : ℕ} (bLow bHigh : Fin D → ℝ) (y : EuclideanSpace ℝ (Fin D))
    (n : Fin D) :
    clipToBox bLow bHigh y n =
      BoxProjection.extendedScalarBoxProj (bLow n : EReal) (bHigh n : EReal) (y n) := rfl

private lemma isExtendedBox_of_le {D : ℕ} {bLow bHigh : Fin D → ℝ}
    (hb : ∀ n, bLow n ≤ bHigh n) :
    BoxProjection.IsExtendedBox (fun n ↦ (bLow n : EReal)) (fun n ↦ (bHigh n : EReal)) :=
  fun n ↦ ⟨EReal.coe_le_coe_iff.mpr (hb n), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Whenever `∀ n, bLow n ≤ bHigh n`, `clipToBox bLow bHigh y` lies in `boxSet bLow bHigh`. -/
theorem clipToBox_mem_boxSet {D : ℕ} {bLow bHigh : Fin D → ℝ} (hb : ∀ n, bLow n ≤ bHigh n)
    (y : EuclideanSpace ℝ (Fin D)) :
    clipToBox bLow bHigh y ∈ boxSet bLow bHigh :=
  BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_of_le hb) y

/-- Points already in `boxSet bLow bHigh` are fixed by `clipToBox bLow bHigh`. -/
@[simp]
theorem clipToBox_eq_self {D : ℕ} {bLow bHigh : Fin D → ℝ} {y : EuclideanSpace ℝ (Fin D)}
    (hy : y ∈ boxSet bLow bHigh) :
    clipToBox bLow bHigh y = y :=
  BoxProjection.extendedEuclideanBoxProj_eq_self hy

/-- Idempotence of `clipToBox` whenever `∀ n, bLow n ≤ bHigh n`. -/
theorem clipToBox_idem {D : ℕ} {bLow bHigh : Fin D → ℝ} (hb : ∀ n, bLow n ≤ bHigh n)
    (y : EuclideanSpace ℝ (Fin D)) :
    clipToBox bLow bHigh (clipToBox bLow bHigh y) = clipToBox bLow bHigh y :=
  clipToBox_eq_self (clipToBox_mem_boxSet hb y)

/-- Coordinatewise identification of `clipToBox bLow bHigh y n` with `Set.projIcc`. -/
theorem clipToBox_coord_eq_projIcc {D : ℕ} {bLow bHigh : Fin D → ℝ}
    (hb : ∀ n, bLow n ≤ bHigh n) (y : EuclideanSpace ℝ (Fin D)) (n : Fin D) :
    clipToBox bLow bHigh y n = (Set.projIcc (bLow n) (bHigh n) (hb n) (y n) : ℝ) := by
  rw [clipToBox_apply, BoxProjection.extendedScalarBoxProj_coe_coe_eq_projIcc (hb n)]

/-- Global `1`-Lipschitz continuity of `clipToBox bLow bHigh` on `EuclideanSpace ℝ (Fin D)`. -/
theorem lipschitzWith_one_clipToBox {D : ℕ} (bLow bHigh : Fin D → ℝ) :
    LipschitzWith 1 (clipToBox bLow bHigh) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _

/-- Identification of `clipToBox bLow bHigh` with the Hilbert metric projection onto
`boxSet bLow bHigh`. -/
theorem clipToBox_eq_hilbertProjection {D : ℕ} {bLow bHigh : Fin D → ℝ}
    (hb : ∀ n, bLow n ≤ bHigh n) (y : EuclideanSpace ℝ (Fin D)) :
    clipToBox bLow bHigh y =
      GameTheory.hilbertProjection (boxSet bLow bHigh) (nonempty_boxSet_iff.mpr hb)
        (isClosed_boxSet bLow bHigh).isComplete (convex_boxSet bLow bHigh) y :=
  BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection (isExtendedBox_of_le hb) y

end ExplorationNoiseAndClipping

/-! ### 4. Full QUASAR Generational Step and Trajectory (§2.3–§2.5) -/

section GenerationalStepAndTrajectory

/-- Single-individual generational update in QUASAR: when `D ≤ N`, `i` lies in the worst `33%`
tail (`reinitRankThreshold N ≤ indivRank f pop i`), and `doReinit = true`, `i` is replaced by
`clipToBox bLow bHigh reinitDraw` bypassing crossover and selection (`QUASAR.tex:209, 215, 235,
255`); otherwise `i` undergoes rank-based binomial crossover with `mutant` and greedy elitist
selection (`QUASAR.tex:190–212`). -/
noncomputable def quasarIndivStep {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (i : Fin N) (mutant : EuclideanSpace ℝ (Fin D)) (uCross : Fin D → ℝ)
    (reinitDraw : EuclideanSpace ℝ (Fin D)) (doReinit : Bool) : EuclideanSpace ℝ (Fin D) :=
  if D ≤ N ∧ reinitRankThreshold N ≤ (indivRank f pop i).val ∧ doReinit = true then
    clipToBox bLow bHigh reinitDraw
  else
    let cr := indivCrossoverRate f pop i
    let trial := binomialCrossover (pop i) mutant cr uCross
    greedySelect f (pop i) trial

/-- Definitional equality for `quasarIndivStep`. -/
theorem quasarIndivStep_def {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (i : Fin N) (mutant : EuclideanSpace ℝ (Fin D)) (uCross : Fin D → ℝ)
    (reinitDraw : EuclideanSpace ℝ (Fin D)) (doReinit : Bool) :
    quasarIndivStep bLow bHigh f pop i mutant uCross reinitDraw doReinit =
      if D ≤ N ∧ reinitRankThreshold N ≤ (indivRank f pop i).val ∧ doReinit = true then
        clipToBox bLow bHigh reinitDraw
      else
        let cr := indivCrossoverRate f pop i
        let trial := binomialCrossover (pop i) mutant cr uCross
        greedySelect f (pop i) trial := rfl

/-- Evaluation of `quasarIndivStep` in the active reinitialization regime. -/
theorem quasarIndivStep_apply_reinit {D N : ℕ} {bLow bHigh : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {pop : Fin N → EuclideanSpace ℝ (Fin D)}
    {i : Fin N} {mutant : EuclideanSpace ℝ (Fin D)} {uCross : Fin D → ℝ}
    {reinitDraw : EuclideanSpace ℝ (Fin D)} {doReinit : Bool}
    (hDN : D ≤ N) (hRank : reinitRankThreshold N ≤ (indivRank f pop i).val)
    (hDo : doReinit = true) :
    quasarIndivStep bLow bHigh f pop i mutant uCross reinitDraw doReinit =
      clipToBox bLow bHigh reinitDraw := by
  rw [quasarIndivStep_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hDN, hRank, hDo⟩ h

/-- Evaluation of `quasarIndivStep` when reinitialization does not trigger. -/
theorem quasarIndivStep_apply_crossover {D N : ℕ} {bLow bHigh : Fin D → ℝ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {pop : Fin N → EuclideanSpace ℝ (Fin D)}
    {i : Fin N} {mutant : EuclideanSpace ℝ (Fin D)} {uCross : Fin D → ℝ}
    {reinitDraw : EuclideanSpace ℝ (Fin D)} {doReinit : Bool}
    (hNot : ¬ (D ≤ N ∧ reinitRankThreshold N ≤ (indivRank f pop i).val ∧ doReinit = true)) :
    quasarIndivStep bLow bHigh f pop i mutant uCross reinitDraw doReinit =
      greedySelect f (pop i)
        (binomialCrossover (pop i) mutant (indivCrossoverRate f pop i) uCross) := by
  rw [quasarIndivStep_def]
  split_ifs
  rfl

/-- Full-population QUASAR generational update. -/
noncomputable def quasarGenStep {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : Fin N → EuclideanSpace ℝ (Fin D)) (uCross : Fin N → Fin D → ℝ)
    (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : Fin N → Bool) :
    Fin N → EuclideanSpace ℝ (Fin D) :=
  fun i ↦ quasarIndivStep bLow bHigh f pop i (mutants i) (uCross i) (reinitDraws i) (doReinit i)

/-- Definitional equality for `quasarGenStep`. -/
theorem quasarGenStep_def {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : Fin N → EuclideanSpace ℝ (Fin D)) (uCross : Fin N → Fin D → ℝ)
    (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : Fin N → Bool) :
    quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit =
      fun i ↦ quasarIndivStep bLow bHigh f pop i (mutants i) (uCross i) (reinitDraws i)
        (doReinit i) := rfl

/-- Pointwise evaluation of `quasarGenStep`. -/
@[simp, grind =]
theorem quasarGenStep_apply {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : Fin N → EuclideanSpace ℝ (Fin D)) (uCross : Fin N → Fin D → ℝ)
    (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : Fin N → Bool) (i : Fin N) :
    quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit i =
      quasarIndivStep bLow bHigh f pop i (mutants i) (uCross i) (reinitDraws i)
        (doReinit i) := rfl

/-- Multi-generation QUASAR population trajectory starting at `pop₀`, defined recursively over
generation `g : ℕ` with generation-indexed schedules `mutants`, `uCross`, `reinitDraws`, and
`doReinit`. -/
noncomputable def quasarTrajectory {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (uCross : ℕ → Fin N → Fin D → ℝ)
    (reinitDraws : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : ℕ → Fin N → Bool) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin D)
  | 0 => pop₀
  | g + 1 =>
    quasarGenStep bLow bHigh f
      (quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit g)
      (mutants g) (uCross g) (reinitDraws g) (doReinit g)

/-- Generation `0` of `quasarTrajectory` is `pop₀`. -/
@[simp, grind =]
theorem quasarTrajectory_zero {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (uCross : ℕ → Fin N → Fin D → ℝ)
    (reinitDraws : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : ℕ → Fin N → Bool) :
    quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit 0 = pop₀ := rfl

/-- Generation `g + 1` of `quasarTrajectory` applies `quasarGenStep` to generation `g`. -/
@[simp, grind =]
theorem quasarTrajectory_succ {D N : ℕ} (bLow bHigh : Fin D → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (pop₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (uCross : ℕ → Fin N → Fin D → ℝ)
    (reinitDraws : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : ℕ → Fin N → Bool)
    (g : ℕ) :
    quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit (g + 1) =
      quasarGenStep bLow bHigh f
        (quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit g)
        (mutants g) (uCross g) (reinitDraws g) (doReinit g) := rfl

/-- A full QUASAR generational step preserves search-box feasibility whenever all current
individuals and mutant vectors lie in `boxSet bLow bHigh` (with `bLow ≤ bHigh`). -/
theorem quasarGenStep_mem_boxSet {D N : ℕ} {bLow bHigh : Fin D → ℝ}
    (hb : ∀ n, bLow n ≤ bHigh n) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {pop mutants : Fin N → EuclideanSpace ℝ (Fin D)}
    (hpop : ∀ i, pop i ∈ boxSet bLow bHigh)
    (hmut : ∀ i, mutants i ∈ boxSet bLow bHigh)
    (uCross : Fin N → Fin D → ℝ) (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D))
    (doReinit : Fin N → Bool) (i : Fin N) :
    quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit i ∈
      boxSet bLow bHigh := by
  rw [quasarGenStep_apply, quasarIndivStep_def]
  split_ifs
  · exact clipToBox_mem_boxSet hb (reinitDraws i)
  · exact greedySelect_mem_boxSet f (hpop i)
      (binomialCrossover_mem_boxSet (hpop i) (hmut i) _ _)

/-- Every generation of `quasarTrajectory` remains in `boxSet bLow bHigh` whenever `pop₀` and
all scheduled mutant vectors do. -/
theorem quasarTrajectory_mem_boxSet {D N : ℕ} {bLow bHigh : Fin D → ℝ}
    (hb : ∀ n, bLow n ≤ bHigh n) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    {pop₀ : Fin N → EuclideanSpace ℝ (Fin D)}
    (hpop₀ : ∀ i, pop₀ i ∈ boxSet bLow bHigh)
    {mutants : ℕ → Fin N → EuclideanSpace ℝ (Fin D)}
    (hmut : ∀ g i, mutants g i ∈ boxSet bLow bHigh)
    (uCross : ℕ → Fin N → Fin D → ℝ) (reinitDraws : ℕ → Fin N → EuclideanSpace ℝ (Fin D))
    (doReinit : ℕ → Fin N → Bool) (g : ℕ) (i : Fin N) :
    quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit g i ∈
      boxSet bLow bHigh := by
  induction g generalizing i with
  | zero => exact hpop₀ i
  | succ g ih => exact quasarGenStep_mem_boxSet hb f ih (hmut g) _ _ _ i

/-- When `N < D`, reinitialization is bypassed across the entire population (`QUASAR.tex:235`),
so every individual reduces to rank-based binomial crossover followed by greedy selection. -/
theorem quasarGenStep_eq_crossover_of_lt_dim {D N : ℕ} (hND : N < D)
    (bLow bHigh : Fin D → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop mutants : Fin N → EuclideanSpace ℝ (Fin D))
    (uCross : Fin N → Fin D → ℝ) (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D))
    (doReinit : Fin N → Bool) (i : Fin N) :
    quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit i =
      greedySelect f (pop i)
        (binomialCrossover (pop i) (mutants i) (indivCrossoverRate f pop i) (uCross i)) := by
  rw [quasarGenStep_apply]
  refine quasarIndivStep_apply_crossover ?_
  intro h
  exact (not_le_of_gt hND) h.1

/-- For any nonempty population (`[NeZero N]`), the best-ranked individual
`bestIdx := rankPerm f pop 0` never undergoes reinitialization (since its rank is `0 < 1 ≤
reinitRankThreshold N`), so its update is always `greedySelect`. -/
theorem quasarGenStep_best_eq_greedySelect {D N : ℕ} [NeZero N]
    (bLow bHigh : Fin D → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop mutants : Fin N → EuclideanSpace ℝ (Fin D))
    (uCross : Fin N → Fin D → ℝ) (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D))
    (doReinit : Fin N → Bool) :
    let bestIdx := Optimization.Biogeography.rankPerm f pop 0
    quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit bestIdx =
      greedySelect f (pop bestIdx)
        (binomialCrossover (pop bestIdx) (mutants bestIdx)
          (indivCrossoverRate f pop bestIdx) (uCross bestIdx)) := by
  intro bestIdx
  rw [quasarGenStep_apply]
  refine quasarIndivStep_apply_crossover ?_
  intro ⟨_, hThresh, _⟩
  have hRank0 : indivRank f pop bestIdx = 0 := indivRank_sortedPop_zero_index f pop
  have h1 : 1 ≤ reinitRankThreshold N := reinitRankThreshold_pos (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [hRank0, Fin.val_zero] at hThresh
  omega

/-- Because the rank-`0` individual always undergoes greedy elitist selection and never
reinitialization, a single QUASAR generational step never increases `popMinCost`. -/
theorem popMinCost_quasarGenStep_le {D N : ℕ} [NeZero N]
    (bLow bHigh : Fin D → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop mutants : Fin N → EuclideanSpace ℝ (Fin D))
    (uCross : Fin N → Fin D → ℝ) (reinitDraws : Fin N → EuclideanSpace ℝ (Fin D))
    (doReinit : Fin N → Bool) :
    Optimization.Biogeography.popMinCost f
        (quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit) ≤
      Optimization.Biogeography.popMinCost f pop := by
  let bestIdx := Optimization.Biogeography.rankPerm f pop 0
  calc
    Optimization.Biogeography.popMinCost f
        (quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit)
      ≤ f (quasarGenStep bLow bHigh f pop mutants uCross reinitDraws doReinit bestIdx) :=
        Optimization.Biogeography.popMinCost_le f _ bestIdx
    _ = f (greedySelect f (pop bestIdx)
          (binomialCrossover (pop bestIdx) (mutants bestIdx)
            (indivCrossoverRate f pop bestIdx) (uCross bestIdx))) := by
        rw [quasarGenStep_best_eq_greedySelect]
    _ ≤ f (pop bestIdx) := obj_greedySelect_le_left f _ _
    _ = Optimization.Biogeography.popMinCost f pop :=
        Optimization.Biogeography.cost_sortedPop_zero_eq_popMinCost f pop

/-- Along any QUASAR trajectory with nonempty population (`[NeZero N]`), `popMinCost` is
monotonically nonincreasing (`Antitone`) in the generation index `g : ℕ`. -/
theorem antitone_popMinCost_quasarTrajectory {D N : ℕ} [NeZero N]
    (bLow bHigh : Fin D → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (uCross : ℕ → Fin N → Fin D → ℝ)
    (reinitDraws : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : ℕ → Fin N → Bool) :
    Antitone fun g ↦
      Optimization.Biogeography.popMinCost f
        (quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit g) :=
  antitone_nat_of_succ_le fun _ ↦ popMinCost_quasarGenStep_le bLow bHigh f _ _ _ _ _

/-- At every generation `g`, `popMinCost` along `quasarTrajectory` is at most the initial
`popMinCost f pop₀`. -/
theorem popMinCost_quasarTrajectory_le_init {D N : ℕ} [NeZero N]
    (bLow bHigh : Fin D → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (pop₀ : Fin N → EuclideanSpace ℝ (Fin D))
    (mutants : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (uCross : ℕ → Fin N → Fin D → ℝ)
    (reinitDraws : ℕ → Fin N → EuclideanSpace ℝ (Fin D)) (doReinit : ℕ → Fin N → Bool)
    (g : ℕ) :
    Optimization.Biogeography.popMinCost f
        (quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit g) ≤
      Optimization.Biogeography.popMinCost f pop₀ :=
  antitone_popMinCost_quasarTrajectory bLow bHigh f pop₀ mutants uCross reinitDraws doReinit
    (Nat.zero_le g)

end GenerationalStepAndTrajectory

/-! ### 5. Non-Degenerate Intended-Domain Witness (`D = 2, N = 8, M = 2`) -/

section NonDegenerateWitness

/-- Quadratic sphere objective `f(x) = x₀² + x₁²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sphereObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2

/-- Symmetric coordinate lower bound `-5` on `Fin 2`. -/
noncomputable def witness8BLow : Fin 2 → ℝ := fun _ ↦ -5

/-- Symmetric coordinate upper bound `5` on `Fin 2`. -/
noncomputable def witness8BHigh : Fin 2 → ℝ := fun _ ↦ 5

/-- Scrambled 8-individual population in `[-5, 5]²` with strictly distinct sphere objective values
`16, 1, 10, 2, 4, 13, 5, 9`. -/
noncomputable def witness8Pop : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, -4]
  | 1 => !₂[1, 0]
  | 2 => !₂[3, 1]
  | 3 => !₂[-1, 1]
  | 4 => !₂[0, 2]
  | 5 => !₂[-2, 3]
  | 6 => !₂[2, -1]
  | 7 => !₂[-3, 0]

private def witness8OrderPerm : Equiv.Perm (Fin 8) where
  toFun := ![1, 3, 4, 6, 7, 2, 5, 0]
  invFun := ![7, 0, 5, 1, 2, 6, 3, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def witness8SortedNatCost : Fin 8 → ℕ :=
  ![1, 2, 4, 5, 9, 10, 13, 16]

private lemma witness8_sorted_obj_eq (k : Fin 8) :
    sphereObj (witness8Pop (witness8OrderPerm k)) = (witness8SortedNatCost k : ℝ) := by
  fin_cases k <;>
    simp [sphereObj, witness8Pop, witness8OrderPerm, witness8SortedNatCost] <;>
    norm_num

private lemma witness8RankPerm_eq :
    Optimization.Biogeography.rankPerm sphereObj witness8Pop = witness8OrderPerm := by
  refine Optimization.Biogeography.rankPerm_eq_of_strictMono ?_
  have hnat : StrictMono witness8SortedNatCost := by decide
  intro a b hab
  dsimp only
  rw [witness8_sorted_obj_eq a, witness8_sorted_obj_eq b]
  exact Nat.cast_lt.mpr (hnat hab)

/-- All 8 individuals of `witness8Pop` are pairwise distinct. -/
theorem witness8Pop_injective : Function.Injective witness8Pop := by
  intro i j hij
  have hobj : sphereObj (witness8Pop i) = sphereObj (witness8Pop j) := congrArg sphereObj hij
  have hnat : StrictMono witness8SortedNatCost := by decide
  let a := witness8OrderPerm.symm i
  let b := witness8OrderPerm.symm j
  have ha : witness8OrderPerm a = i := witness8OrderPerm.apply_symm_apply i
  have hb : witness8OrderPerm b = j := witness8OrderPerm.apply_symm_apply j
  have hcast : (witness8SortedNatCost a : ℝ) = (witness8SortedNatCost b : ℝ) := by
    rw [← witness8_sorted_obj_eq a, ← witness8_sorted_obj_eq b, ha, hb, hobj]
  have hab : a = b := hnat.injective (Nat.cast_injective hcast)
  rw [← ha, ← hb, hab]

/-- Every individual of `witness8Pop` lies inside `boxSet witness8BLow witness8BHigh` (`[-5, 5]²`).
-/
theorem witness8Pop_mem_boxSet :
    ∀ i : Fin 8, witness8Pop i ∈ boxSet witness8BLow witness8BHigh := by
  intro i
  rw [mem_boxSet_iff]
  intro k
  fin_cases i <;> fin_cases k <;>
    simp [witness8Pop, witness8BLow, witness8BHigh] <;> norm_num

/-- Exact elite count (`eliteCount 8 = 2`) and reinitialization rank threshold
(`reinitRankThreshold 8 = 6`) for `N = 8`. -/
theorem witness8_counts : eliteCount 8 = 2 ∧ reinitRankThreshold 8 = 6 := by
  decide

private lemma witness8_topEliteSlice_eq :
    topEliteSlice 2 (by decide) sphereObj witness8Pop =
      fun i : Fin 2 ↦ if i = 0 then !₂[1, 0] else !₂[-1, 1] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [topEliteSlice_apply, Optimization.Biogeography.sortedPop_apply,
      witness8RankPerm_eq, witness8OrderPerm, witness8Pop]

private lemma witness8_topEliteMean_eq :
    topEliteMean 2 (by decide) sphereObj witness8Pop = !₂[0, 1 / 2] := by
  ext k
  rw [topEliteMean_eq_inv_smul_sum, witness8_topEliteSlice_eq]
  fin_cases k
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-- On `D = 2, N = 8, M = 2`, the unregularized elite sample covariance is nonzero yet singular
(`det = 0`, `¬ PosDef`), whereas `topEliteCov defaultRidgeEps` is strictly positive definite with
positive determinant and all sorted eigenvalues at least `10⁻¹²`, and `reinitTotalCov` is
strictly positive definite. -/
theorem witness8_covariance_properties :
    topEliteSampleCov 2 (by decide) sphereObj witness8Pop ≠ 0 ∧
      (topEliteSampleCov 2 (by decide) sphereObj witness8Pop).det = 0 ∧
      ¬ (topEliteSampleCov 2 (by decide) sphereObj witness8Pop).PosDef ∧
      (topEliteCov 2 (by decide) sphereObj witness8Pop defaultRidgeEps).PosDef ∧
      0 < (topEliteCov 2 (by decide) sphereObj witness8Pop defaultRidgeEps).det ∧
      (∀ k : Fin (Fintype.card (Fin 2)),
        defaultRidgeEps ≤
          (isHermitian_topEliteCov 2 (by decide) sphereObj witness8Pop
            defaultRidgeEps).eigenvalues₀ k) ∧
      (reinitTotalCov 2 (by decide) sphereObj witness8Pop defaultRidgeEps
        witness8BLow witness8BHigh).PosDef := by
  have hcov00 : topEliteSampleCov 2 (by decide) sphereObj witness8Pop 0 0 = 2 := by
    rw [topEliteSampleCov_apply, witness8_topEliteSlice_eq, witness8_topEliteMean_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hne0 : topEliteSampleCov 2 (by decide) sphereObj witness8Pop ≠ 0 := by
    intro h0
    have h00 := congrArg (fun S : Matrix (Fin 2) (Fin 2) ℝ ↦ S 0 0) h0
    rw [hcov00, Matrix.zero_apply] at h00
    norm_num at h00
  have hdet0 : (topEliteSampleCov 2 (by decide) sphereObj witness8Pop).det = 0 :=
    det_topEliteSampleCov_eq_zero_of_le 2 (by decide) sphereObj witness8Pop (by decide) (by decide)
  have hnotpd : ¬ (topEliteSampleCov 2 (by decide) sphereObj witness8Pop).PosDef :=
    not_posDef_topEliteSampleCov_of_le 2 (by decide) sphereObj witness8Pop (by decide) (by decide)
  exact ⟨hne0, hdet0, hnotpd,
    posDef_topEliteCov 2 (by decide) sphereObj witness8Pop defaultRidgeEps_pos,
    det_pos_topEliteCov 2 (by decide) sphereObj witness8Pop defaultRidgeEps_pos,
    eigenvalues₀_topEliteCov_ge 2 (by decide) sphereObj witness8Pop defaultRidgeEps,
    posDef_reinitTotalCov 2 (by decide) sphereObj witness8Pop defaultRidgeEps_pos
      witness8BLow witness8BHigh⟩

/-- Out-of-box draw `!₂[8, -7]` for the `D = 2` witness. -/
noncomputable def witness8OutOfBoxDraw : EuclideanSpace ℝ (Fin 2) := !₂[8, -7]

/-- Boundary-clipping witness: `witness8OutOfBoxDraw = !₂[8, -7]` lies outside `[-5, 5]²`, while
`clipToBox` maps it exactly to `!₂[5, -5] ∈ boxSet witness8BLow witness8BHigh`. -/
theorem witness8_clipToBox_outOfBox :
    witness8OutOfBoxDraw ∉ boxSet witness8BLow witness8BHigh ∧
      clipToBox witness8BLow witness8BHigh witness8OutOfBoxDraw = !₂[5, -5] ∧
      clipToBox witness8BLow witness8BHigh witness8OutOfBoxDraw ∈
        boxSet witness8BLow witness8BHigh := by
  have hout : witness8OutOfBoxDraw ∉ boxSet witness8BLow witness8BHigh := by
    intro hmem
    have h0 := (mem_boxSet_iff.mp hmem 0).2
    simp [witness8OutOfBoxDraw, witness8BHigh] at h0
    norm_num at h0
  have hclip : clipToBox witness8BLow witness8BHigh witness8OutOfBoxDraw = !₂[5, -5] := by
    ext k
    fin_cases k
    · change BoxProjection.extendedScalarBoxProj ((-5 : ℝ) : EReal) ((5 : ℝ) : EReal) 8 = 5
      rw [BoxProjection.extendedScalarBoxProj_coe_coe]
      norm_num
    · change BoxProjection.extendedScalarBoxProj ((-5 : ℝ) : EReal) ((5 : ℝ) : EReal) (-7) = -5
      rw [BoxProjection.extendedScalarBoxProj_coe_coe]
      norm_num
  have hmem :
      clipToBox witness8BLow witness8BHigh witness8OutOfBoxDraw ∈
        boxSet witness8BLow witness8BHigh :=
    clipToBox_mem_boxSet (fun n ↦ by simp [witness8BLow, witness8BHigh]) _
  exact ⟨hout, hclip, hmem⟩

/-- Mutant vectors for the `N = 8, D = 2` generational witness, formed via `spookyRandomMutant`
with donor `witness8Pop 3 = !₂[-1, 1]` and scale `1 / 2`. -/
noncomputable def witness8Mutants : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ spookyRandomMutant (witness8Pop i) (witness8Pop 3) (1 / 2)

/-- Uniform crossover draws for the `N = 8, D = 2` witness (`1 / 2` across all coordinates). -/
noncomputable def witness8UCross : Fin 8 → Fin 2 → ℝ :=
  fun _ _ ↦ 1 / 2

/-- Out-of-box reinitialization draws `!₂[8, -7]` for the `N = 8, D = 2` witness. -/
noncomputable def witness8ReinitDraws : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ witness8OutOfBoxDraw

/-- Reinitialization trigger vector enabling reinitialization on worst-33% slots `0` and `5` as
well as on best-ranked slot `1` (demonstrating that rank `0` remains protected). -/
def witness8DoReinit : Fin 8 → Bool
  | 0 => true
  | 1 => true
  | 5 => true
  | _ => false

/-- Next-generation population after one `quasarGenStep` on `witness8Pop`. -/
noncomputable def witness8NextPop : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  quasarGenStep witness8BLow witness8BHigh sphereObj witness8Pop
    witness8Mutants witness8UCross witness8ReinitDraws witness8DoReinit

/-- One full `quasarGenStep` on the `D = 2, N = 8` witness preserves box feasibility, clips
reinitialized worst-33% individuals `0` and `5` to `!₂[5, -5]`, updates best individual `1` to
`!₂[0, 1 / 2]` (cost `1 / 4`), and strictly decreases `popMinCost` from `1` to `≤ 1 / 4`. -/
theorem witness8_quasarGenStep_strict_descent :
    (∀ i, witness8NextPop i ∈ boxSet witness8BLow witness8BHigh) ∧
      witness8NextPop 0 = !₂[5, -5] ∧
      witness8NextPop 5 = !₂[5, -5] ∧
      witness8NextPop 1 = !₂[0, 1 / 2] ∧
      Optimization.Biogeography.popMinCost sphereObj witness8Pop = 1 ∧
      Optimization.Biogeography.popMinCost sphereObj witness8NextPop <
        Optimization.Biogeography.popMinCost sphereObj witness8Pop := by
  have hb : ∀ n : Fin 2, witness8BLow n ≤ witness8BHigh n := by
    intro n; simp [witness8BLow, witness8BHigh]
  have hmut : ∀ i : Fin 8, witness8Mutants i ∈ boxSet witness8BLow witness8BHigh := fun i ↦
    spookyRandomMutant_mem_boxSet (witness8Pop_mem_boxSet i) (witness8Pop_mem_boxSet 3)
      ⟨by norm_num, by norm_num⟩
  have hbox : ∀ i, witness8NextPop i ∈ boxSet witness8BLow witness8BHigh :=
    quasarGenStep_mem_boxSet hb sphereObj witness8Pop_mem_boxSet hmut
      witness8UCross witness8ReinitDraws witness8DoReinit
  have hr0 : indivRank sphereObj witness8Pop 0 = 7 := by
    rw [indivRank_apply, witness8RankPerm_eq]
    decide
  have hr5 : indivRank sphereObj witness8Pop 5 = 6 := by
    rw [indivRank_apply, witness8RankPerm_eq]
    decide
  have hr1 : indivRank sphereObj witness8Pop 1 = 0 := by
    rw [indivRank_apply, witness8RankPerm_eq]
    decide
  have hnext0 : witness8NextPop 0 = !₂[5, -5] := by
    rw [witness8NextPop, quasarGenStep_apply, quasarIndivStep_apply_reinit]
    · exact witness8_clipToBox_outOfBox.2.1
    · decide
    · rw [hr0]; decide
    · rfl
  have hnext5 : witness8NextPop 5 = !₂[5, -5] := by
    rw [witness8NextPop, quasarGenStep_apply, quasarIndivStep_apply_reinit]
    · exact witness8_clipToBox_outOfBox.2.1
    · decide
    · rw [hr5]; decide
    · rfl
  have hcr1 : indivCrossoverRate sphereObj witness8Pop 1 = 1 := by
    rw [indivCrossoverRate_apply, hr1, Fin.val_zero]
    exact crossoverRate_zero (by decide)
  have hmut1 : witness8Mutants 1 = !₂[0, 1 / 2] := by
    ext k
    fin_cases k <;> simp [witness8Mutants, witness8Pop] <;> norm_num
  have htrial1 :
      binomialCrossover (witness8Pop 1) (witness8Mutants 1)
        (indivCrossoverRate sphereObj witness8Pop 1) (witness8UCross 1) = !₂[0, 1 / 2] := by
    rw [hcr1, binomialCrossover_one (fun _ ↦ by simp [witness8UCross]; norm_num), hmut1]
  have hnot1 :
      ¬ (2 ≤ 8 ∧ reinitRankThreshold 8 ≤ (indivRank sphereObj witness8Pop 1).val ∧
        witness8DoReinit 1 = true) := by
    rw [hr1]
    decide
  have hnext1 : witness8NextPop 1 = !₂[0, 1 / 2] := by
    rw [witness8NextPop, quasarGenStep_apply, quasarIndivStep_apply_crossover hnot1, htrial1]
    refine greedySelect_apply_lt ?_
    simp [sphereObj, witness8Pop]
    norm_num
  have hminInit : Optimization.Biogeography.popMinCost sphereObj witness8Pop = 1 := by
    rw [← Optimization.Biogeography.cost_sortedPop_zero_eq_popMinCost sphereObj witness8Pop,
      Optimization.Biogeography.sortedPop_apply, witness8RankPerm_eq]
    simp [witness8OrderPerm, sphereObj, witness8Pop]
  have hminNextLe : Optimization.Biogeography.popMinCost sphereObj witness8NextPop ≤ 1 / 4 := by
    calc
      Optimization.Biogeography.popMinCost sphereObj witness8NextPop
        ≤ sphereObj (witness8NextPop 1) := Optimization.Biogeography.popMinCost_le _ _ 1
      _ = 1 / 4 := by rw [hnext1]; simp [sphereObj]; norm_num
  refine ⟨hbox, hnext0, hnext5, hnext1, hminInit, ?_⟩
  linarith

end NonDegenerateWitness

end Papers.arxiv_2511_13843
