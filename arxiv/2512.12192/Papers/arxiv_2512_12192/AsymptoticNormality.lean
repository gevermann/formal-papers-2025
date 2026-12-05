module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import Papers.arxiv_2512_12192.QuadraticExpansion

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Local Asymptotic Normality for Multi-Armed Bandits (Proposition 2)

Formalizes Section 3.2 (`\label{sec:LAN}`) and Proposition 2 (`\label{prop:LAN}`, Equations (4)
and (5)) of van den Akker, Werker, and Zhou (`arXiv:2512.12192`):

1. **Empirical Fisher information convergence (`eqn:convFI`, Eq. (4))**:
   `tendsto_measureReal_armQuadVar_entrywise` shows
   $\boldsymbol{\mathcal{Q}}_{k,T} \xrightarrow{p} C_k(\theta) \boldsymbol{J}_{\theta, k}$
   entrywise under $\mathrm{P}^{(T)}_{\theta, 0}$.
2. **Joint central sequence CLT (`eqn:convCS`, Eq. (5))**:
   `tendstoInDistribution_jointCentralSeq` shows
   $(\boldsymbol{\Delta}_{1,T}, \dots, \boldsymbol{\Delta}_{K,T}) \xrightarrow{d}
   \mathcal{N}(0, \mathrm{diag}(C_1(\theta) \boldsymbol{J}_{\theta, 1}, \dots,
   C_K(\theta) \boldsymbol{J}_{\theta, K}))$.
3. **Total central sequence and repaired limit Fisher information**:
   `totalCentralSeq` and `limitFisherInfoMatrix` formalize the unnumbered Section 3.2 displays
   (`banditlimit_LAN.tex`, lines 562–579) used in `LocalAsymptoticNormality.lean` to prove
   Proposition 2, Equation (6) (`\label{eqn:LAN}`).

## Main declarations

* `Papers.«arxiv-2512.12192».totalCentralSeq` (Section 3.2 display, lines 562–569)
* `Papers.«arxiv-2512.12192».limitFisherInfoMatrix`,
  `Papers.«arxiv-2512.12192».posSemidef_limitFisherInfoMatrix` (Section 3.2 display, lines 571–579)
* `Papers.«arxiv-2512.12192».jointCentralSeq`, `Papers.«arxiv-2512.12192».blockFisherInfoMatrix`
* `Papers.«arxiv-2512.12192».tendsto_measureReal_armQuadVar_entrywise` (Proposition 2, Eq. (4))
* `Papers.«arxiv-2512.12192».tendstoInDistribution_jointCentralSeq` (Proposition 2, Eq. (5))

## Source correspondence

Corresponds to `banditlimit_LAN.tex` (Section 3.2, lines 557–609):
* Total central sequence display (lines 562–569): `totalCentralSeq`.
* Limit Fisher information display (lines 571–579): `limitFisherInfoMatrix`.
* Proposition 2 (`\label{prop:LAN}`, Eqs. (4)–(5)): `tendsto_measureReal_armQuadVar_entrywise`,
  `tendstoInDistribution_jointCentralSeq`.

## Formalization notes

In the limit Fisher information display (`banditlimit_LAN.tex`, line 575), the paper omits the
asymptotic allocation factors $C_k(\theta)$ inside
$\sum_{k \neq k^*} C_k(\theta)\boldsymbol{J}_{\theta, k}[\ell, m]$ and writes
$\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[\ell, m] = 0\}}$ instead of the diagonal indicator
product $\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[\ell, \ell] = 0\}}
\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[m, m] = 0\}}$ used in $\boldsymbol{\Delta}_T$ and the
proof; `limitFisherInfoMatrix` formalizes the corrected limit matrix.
See `## Formalization Notes` in `Papers/arxiv_2512_12192/README.md` and
`Papers/arxiv_2512_12192/LogBanditWitness.lean`.
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Total Central Sequence $\boldsymbol{\Delta}_T$ and
Limit Fisher Information $\boldsymbol{\mathcal{J}}$ -/

section CentralSeqAndLimitInfo

/-- **Total $p$-dimensional central sequence $\boldsymbol{\Delta}_T$
(Section 3.2 display, `banditlimit_LAN.tex:562–569`)**:
under Assumption 2($b^*$) (`.linear`), $\boldsymbol{\Delta}_T = \sum_{k} \boldsymbol{\Delta}_{k,T}$;
under Assumption 2(b) (`.logarithmic`),
$\boldsymbol{\Delta}_T[j] = \boldsymbol{\Delta}_{k^*,T}[j] +
\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[j, j] = 0\}} \sum_{k \neq k^*}
\boldsymbol{\Delta}_{k,T}[j]$. -/
@[expose] noncomputable def totalCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (ω : Fin T → Fin K × ℝ) : EuclideanSpace ℝ (Fin p) :=
  match regime with
  | .linear => ∑ k : Fin K, armCentralSeq M θ score kStar .linear T k ω
  | .logarithmic =>
    WithLp.toLp 2 fun j : Fin p ↦
      armCentralSeq M θ score kStar .logarithmic T kStar ω j +
        if fisherInfoMatrix M θ score kStar j j = 0 then
          ∑ k ∈ Finset.univ.erase kStar, armCentralSeq M θ score kStar .logarithmic T k ω j
        else 0

/-- **Limit $p \times p$ Fisher information matrix $\boldsymbol{\mathcal{J}}$
(Section 3.2 display, `banditlimit_LAN.tex:571–579`, repaired)**:
under `.linear`, $\boldsymbol{\mathcal{J}}[\ell, m] = \sum_{k} C_k(\theta)
\boldsymbol{J}_{\theta, k}[\ell, m]$; under `.logarithmic`,
$\boldsymbol{\mathcal{J}}[\ell, m] = \boldsymbol{J}_{\theta, k^*}[\ell, m] +
\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[\ell, \ell] = 0\}}
\mathbf{1}_{\{\boldsymbol{J}_{\theta, k^*}[m, m] = 0\}}
\sum_{k \neq k^*} C_k(\theta) \boldsymbol{J}_{\theta, k}[\ell, m]$. -/
@[expose] noncomputable def limitFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (C : Fin K → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  match regime with
  | .linear =>
    Matrix.of fun l m : Fin p ↦ ∑ k : Fin K, C k * fisherInfoMatrix M θ score k l m
  | .logarithmic =>
    Matrix.of fun l m : Fin p ↦
      fisherInfoMatrix M θ score kStar l m +
        (if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
          (if fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
          ∑ k ∈ Finset.univ.erase kStar, C k * fisherInfoMatrix M θ score k l m

/-- Symmetry (`IsHermitian`) of `limitFisherInfoMatrix`. -/
theorem isHermitian_limitFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (C : Fin K → ℝ) :
    (limitFisherInfoMatrix M θ score kStar regime C).IsHermitian := by
  cases regime with
  | linear =>
    ext l m
    simp [limitFisherInfoMatrix, mul_comm]
  | logarithmic =>
    ext l m
    simp only [limitFisherInfoMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.star_def, conj_trivial]
    have hsym (k : Fin K) :
        fisherInfoMatrix M θ score k m l = fisherInfoMatrix M θ score k l m := by
      simpa using congrFun (congrFun (isHermitian_fisherInfoMatrix M θ score k) l) m
    rw [hsym kStar]
    have hsum : ∑ k ∈ Finset.univ.erase kStar, C k * fisherInfoMatrix M θ score k m l =
        ∑ k ∈ Finset.univ.erase kStar, C k * fisherInfoMatrix M θ score k l m :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hsym k]
    rw [hsum]
    ring

private lemma dotProduct_mulVec_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ A.mulVec x = ∑ l : ι, ∑ m : ι, x l * (A l m * x m) := by
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Positive semidefiniteness of `limitFisherInfoMatrix` under Assumptions 1–2. -/
theorem posSemidef_limitFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) :
    (limitFisherInfoMatrix M θ score kStar regime C).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_limitFisherInfoMatrix M θ score kStar regime C, fun x ↦ ?_⟩
  rw [star_trivial]
  cases regime with
  | linear =>
    have hdot : x ⬝ᵥ (limitFisherInfoMatrix M θ score kStar .linear C).mulVec x =
        ∑ k : Fin K, C k * (x ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec x) := by
      simp_rw [dotProduct_mulVec_apply]
      simp only [limitFisherInfoMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      have hswap1 : ∑ l : Fin p, ∑ m : Fin p,
          ∑ k : Fin K, x l * (C k * fisherInfoMatrix M θ score k l m * x m) =
          ∑ l : Fin p, ∑ k : Fin K,
            ∑ m : Fin p, x l * (C k * fisherInfoMatrix M θ score k l m * x m) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdot]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hS k).1.le ?_
    simpa using (posSemidef_fisherInfoMatrix M hDQM k).dotProduct_mulVec_nonneg x
  | logarithmic =>
    let y : Fin p → ℝ := fun l ↦
      (if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) * x l
    have hdot : x ⬝ᵥ (limitFisherInfoMatrix M θ score kStar .logarithmic C).mulVec x =
        (x ⬝ᵥ (fisherInfoMatrix M θ score kStar).mulVec x) +
          ∑ k ∈ Finset.univ.erase kStar, C k * (y ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec y) := by
      simp_rw [dotProduct_mulVec_apply]
      simp only [limitFisherInfoMatrix, Matrix.of_apply, Finset.mul_sum, y]
      have hdist (l : Fin p) :
          ∑ m : Fin p, x l * ((fisherInfoMatrix M θ score kStar l m +
            ∑ k ∈ Finset.univ.erase kStar,
              ((if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
                if fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
              (C k * fisherInfoMatrix M θ score k l m)) * x m) =
          (∑ m : Fin p, x l * (fisherInfoMatrix M θ score kStar l m * x m)) +
            ∑ m : Fin p, ∑ k ∈ Finset.univ.erase kStar,
              x l * (((if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
                if fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
                (C k * fisherInfoMatrix M θ score k l m) * x m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
      simp_rw [hdist]
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      · have hswap1 : ∑ l : Fin p, ∑ m : Fin p, ∑ k ∈ Finset.univ.erase kStar,
            x l * (((if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
              if fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
              (C k * fisherInfoMatrix M θ score k l m) * x m) =
            ∑ l : Fin p, ∑ k ∈ Finset.univ.erase kStar, ∑ m : Fin p,
              x l * (((if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
                if fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
                (C k * fisherInfoMatrix M θ score k l m) * x m) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdot]
    have h0 : 0 ≤ x ⬝ᵥ (fisherInfoMatrix M θ score kStar).mulVec x := by
      simpa using (posSemidef_fisherInfoMatrix M hDQM kStar).dotProduct_mulVec_nonneg x
    refine add_nonneg h0 (Finset.sum_nonneg fun k hk ↦ ?_)
    have hCk : 0 < C k := (hS.2 k (Finset.ne_of_mem_erase hk)).1
    have hk_nn : 0 ≤ y ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec y := by
      simpa using (posSemidef_fisherInfoMatrix M hDQM k).dotProduct_mulVec_nonneg y
    exact mul_nonneg hCk.le hk_nn

/-- Stacked $(K \cdot p)$-dimensional central sequence
$(\boldsymbol{\Delta}_{1,T}, \dots, \boldsymbol{\Delta}_{K,T})$ in
`EuclideanSpace ℝ (Fin K × Fin p)`. -/
@[expose] noncomputable def jointCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (ω : Fin T → Fin K × ℝ) : EuclideanSpace ℝ (Fin K × Fin p) :=
  WithLp.toLp 2 fun q : Fin K × Fin p ↦ armCentralSeq M θ score kStar regime T q.1 ω q.2

/-- Block-diagonal $(K \cdot p) \times (K \cdot p)$ limiting covariance matrix
$\mathrm{diag}(C_1(\theta) \boldsymbol{J}_{\theta, 1}, \dots,
C_K(\theta) \boldsymbol{J}_{\theta, K})$. -/
@[expose] noncomputable def blockFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (C : Fin K → ℝ) : Matrix (Fin K × Fin p) (Fin K × Fin p) ℝ :=
  Matrix.of fun q₁ q₂ : Fin K × Fin p ↦
    if q₁.1 = q₂.1 then C q₁.1 * fisherInfoMatrix M θ score q₁.1 q₁.2 q₂.2 else 0

/-- Definitional unfolding of `totalCentralSeq`. -/
theorem totalCentralSeq_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (ω : Fin T → Fin K × ℝ) :
    totalCentralSeq M θ score kStar regime T ω =
      match regime with
      | .linear => ∑ k : Fin K, armCentralSeq M θ score kStar .linear T k ω
      | .logarithmic =>
        WithLp.toLp 2 fun j : Fin p ↦
          armCentralSeq M θ score kStar .logarithmic T kStar ω j +
            if fisherInfoMatrix M θ score kStar j j = 0 then
              ∑ k ∈ Finset.univ.erase kStar, armCentralSeq M θ score kStar .logarithmic T k ω j
            else 0 := rfl

/-- Definitional unfolding of `limitFisherInfoMatrix`. -/
theorem limitFisherInfoMatrix_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (C : Fin K → ℝ) :
    limitFisherInfoMatrix M θ score kStar regime C =
      match regime with
      | .linear =>
        Matrix.of fun l m : Fin p ↦ ∑ k : Fin K, C k * fisherInfoMatrix M θ score k l m
      | .logarithmic =>
        Matrix.of fun l m : Fin p ↦
          fisherInfoMatrix M θ score kStar l m +
            (if fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
              (if fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
              ∑ k ∈ Finset.univ.erase kStar, C k * fisherInfoMatrix M θ score k l m := rfl

/-- Definitional unfolding of `jointCentralSeq`. -/
theorem jointCentralSeq_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (ω : Fin T → Fin K × ℝ) :
    jointCentralSeq M θ score kStar regime T ω =
      WithLp.toLp 2 fun q : Fin K × Fin p ↦
        armCentralSeq M θ score kStar regime T q.1 ω q.2 := rfl

/-- Definitional unfolding of `blockFisherInfoMatrix`. -/
theorem blockFisherInfoMatrix_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (C : Fin K → ℝ) :
    blockFisherInfoMatrix M θ score C =
      Matrix.of fun q₁ q₂ : Fin K × Fin p ↦
        if q₁.1 = q₂.1 then C q₁.1 * fisherInfoMatrix M θ score q₁.1 q₁.2 q₂.2 else 0 := rfl

/-- Symmetry (`IsHermitian`) of `blockFisherInfoMatrix`. -/
theorem isHermitian_blockFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (C : Fin K → ℝ) :
    (blockFisherInfoMatrix M θ score C).IsHermitian := by
  ext ⟨k₁, l⟩ ⟨k₂, m⟩
  simp only [blockFisherInfoMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
    RCLike.star_def, conj_trivial]
  by_cases hk : k₂ = k₁
  · have hsym : fisherInfoMatrix M θ score k₁ m l = fisherInfoMatrix M θ score k₁ l m := by
      simpa using congrFun (congrFun (isHermitian_fisherInfoMatrix M θ score k₁) l) m
    rw [hk, ite_eq_left rfl, ite_eq_left rfl, hsym]
  · simp [hk, Ne.symm hk]

/-- Positive semidefiniteness of `blockFisherInfoMatrix` under Assumptions 1–2. -/
theorem posSemidef_blockFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) :
    (blockFisherInfoMatrix M θ score C).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_blockFisherInfoMatrix M θ score C, fun x ↦ ?_⟩
  rw [star_trivial]
  have hdot : x ⬝ᵥ (blockFisherInfoMatrix M θ score C).mulVec x =
      ∑ k : Fin K, C k * ((fun j ↦ x (k, j)) ⬝ᵥ
        (fisherInfoMatrix M θ score k).mulVec (fun j ↦ x (k, j))) := by
    simp_rw [dotProduct_mulVec_apply]
    simp only [blockFisherInfoMatrix, Matrix.of_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro k₂ _ hne; simp [Ne.symm hne]
    · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
  rw [hdot]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hCk : 0 ≤ C k := by
    cases regime with
    | linear => exact (hS k).1.le
    | logarithmic =>
      by_cases hk : k = kStar
      · subst hk; linarith [hS.1]
      · exact (hS.2 k hk).1.le
  have hk_nn : 0 ≤ (fun j ↦ x (k, j)) ⬝ᵥ
      (fisherInfoMatrix M θ score k).mulVec (fun j ↦ x (k, j)) := by
    simpa using (posSemidef_fisherInfoMatrix M hDQM k).dotProduct_mulVec_nonneg _
  exact mul_nonneg hCk hk_nn

end CentralSeqAndLimitInfo

/-! ### 2. Empirical Fisher Information Convergence and Joint Central Sequence CLT (Eqs. (4)–(5)) -/

section PropositionTwoParts

/-- **Proposition 2, Equation (4) (`eqn:convFI`)**:
under Assumption 2 (`IsValidSamplingScheme`), for every arm $k \in \mathrm{Fin}\,K$,
$\boldsymbol{\mathcal{Q}}_{k,T} \xrightarrow{p} C_k(\theta) \boldsymbol{J}_{\theta, k}$
entrywise under $\mathrm{P}^{(T)}_{\theta, 0}$. -/
theorem tendsto_measureReal_armQuadVar_entrywise {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C)
    (k : Fin K) (l m : Fin p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | ε ≤
      |armQuadVar M θ score kStar regime T k ω l m -
        C k * fisherInfoMatrix M θ score k l m|})
      atTop (𝓝 0) := by
  have : ∀ T : ℕ, IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
    fun T ↦ isProbabilityMeasure_banditPathMeasure M π hθ T
  let J_lm : ℝ := |fisherInfoMatrix M θ score k l m| + 1
  have hJ_pos : 0 < J_lm := by positivity
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_)
    (tendsto_measureReal_pathPullCount_div_armRate_sq M π hθ kStar hS k (div_pos hε hJ_pos))
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, armQuadVar_def, Matrix.smul_apply, smul_eq_mul] at hω ⊢
  rw [← sub_mul, abs_mul] at hω
  by_contra hlt
  push Not at hlt
  have hprod : |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k| *
      |fisherInfoMatrix M θ score k l m| < ε := by
    calc |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k| *
            |fisherInfoMatrix M θ score k l m|
        ≤ (ε / J_lm) * |fisherInfoMatrix M θ score k l m| :=
          mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
      _ < (ε / J_lm) * J_lm := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hJ_pos)
      _ = ε := div_mul_cancel₀ ε hJ_pos.ne'
  linarith

/-- **Proposition 2, Equation (5) (`eqn:convCS`)**:
under Assumptions 1–2, the stacked vector of central sequences
$(\boldsymbol{\Delta}_{1,T}, \dots, \boldsymbol{\Delta}_{K,T})$ converges in distribution
under $\mathrm{P}^{(T)}_{\theta, 0}$ to
$\mathcal{N}(0, \mathrm{diag}(C_1(\theta)\boldsymbol{J}_{\theta, 1}, \dots,
C_K(\theta)\boldsymbol{J}_{\theta, K}))$. -/
theorem tendstoInDistribution_jointCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) :
    TendstoInDistribution (jointCentralSeq M θ score kStar regime) atTop
      (id : EuclideanSpace ℝ (Fin K × Fin p) → EuclideanSpace ℝ (Fin K × Fin p))
      (fun T ↦ banditPathMeasure M π hθ T)
      (multivariateGaussian 0 (blockFisherInfoMatrix M θ score C)) := by
  have : ∀ T : ℕ, IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
    fun T ↦ isProbabilityMeasure_banditPathMeasure M π hθ T
  have : ∀ k : Fin K, IsProbabilityMeasure (armMeasure M k θ) :=
    fun k ↦ isProbabilityMeasure_armMeasure M k hθ
  let Ω : ℕ → Type _ := fun T ↦ Fin T → Fin K × ℝ
  let P : (T : ℕ) → Measure (Ω T) := fun T ↦ banditPathMeasure M π hθ T
  have hjoint_meas (T : ℕ) : Measurable (jointCentralSeq M θ score kStar regime T) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin K × Fin p ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun q ↦ ?_)
    have hsum_eq : (fun ω : Fin T → Fin K × ℝ ↦
        armCentralSeq M θ score kStar regime T q.1 ω q.2) = fun ω ↦
        (armRate kStar regime q.1 T)⁻¹ *
          ∑ t : Fin T, (if pathArm t ω = q.1 then score q.1 (pathReward t ω) q.2 else 0) := by
      ext ω
      simp only [armCentralSeq_def, PiLp.smul_apply, smul_eq_mul, Finset.sum_filter,
        WithLp.ofLp_sum, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have hcoord_meas : Measurable (fun z : ℝ ↦ score q.1 z q.2) :=
      (show (fun z : ℝ ↦ score q.1 z q.2) =
          ⇑(innerSL ℝ (EuclideanSpace.single q.2 1)) ∘ score q.1 by
        ext z; simp [EuclideanSpace.inner_single_left]) ▸
        ((innerSL ℝ (EuclideanSpace.single q.2 1)).measurable.comp (hDQM q.1).1)
    rw [hsum_eq]
    refine Measurable.mul measurable_const (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
    exact Measurable.ite
      ((MeasurableSet.singleton q.1).preimage (measurable_fst.comp (measurable_pi_apply t)))
      (hcoord_meas.comp (measurable_snd.comp (measurable_pi_apply t)))
      measurable_const
  have hB_psd := posSemidef_blockFisherInfoMatrix M π hθ hDQM kStar hS
  have hiff := @ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff
    (Fin K × Fin p) _ _ ℕ (EuclideanSpace ℝ (Fin K × Fin p))
    (fun T ↦ Fin T → Fin K × ℝ) (fun _ ↦ inferInstance)
    (fun T ↦ banditPathMeasure M π hθ T)
    (fun T ↦ isProbabilityMeasure_banditPathMeasure M π hθ T)
    _ (multivariateGaussian 0 (blockFisherInfoMatrix M θ score C)) inferInstance
    atTop inferInstance (jointCentralSeq M θ score kStar regime)
    (id : EuclideanSpace ℝ (Fin K × Fin p) → EuclideanSpace ℝ (Fin K × Fin p))
    0 (blockFisherInfoMatrix M θ score C)
    hB_psd (fun T ↦ (hjoint_meas T).aemeasurable)
    ⟨aemeasurable_id, Measure.map_id⟩
  refine hiff.mpr fun w ↦ ?_
  let wk : Fin K → EuclideanSpace ℝ (Fin p) :=
    fun k ↦ WithLp.toLp 2 (fun j : Fin p ↦ w.ofLp (k, j))
  let ℱ : (T : ℕ) → MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (Ω T)) := fun T ↦
    { seq := fun j ↦ if hj : j < T then pathPreFiltration K T ⟨j, hj⟩ else inferInstance
      mono' := fun i j hij ↦ by
        change (if hi : i < T then pathPreFiltration K T ⟨i, hi⟩ else inferInstance) ≤
          if hj : j < T then pathPreFiltration K T ⟨j, hj⟩ else inferInstance
        split_ifs with hi hj hj
        · exact pathPreFiltration_mono (Fin.mk_le_mk.mpr hij)
        · exact pathPreFiltration_le ⟨i, hi⟩
        · omega
        · exact le_rfl
      le' := fun j ↦ by
        change (if hj : j < T then pathPreFiltration K T ⟨j, hj⟩ else inferInstance) ≤
          (inferInstance : MeasurableSpace (Ω T))
        split_ifs with hj
        · exact pathPreFiltration_le ⟨j, hj⟩
        · exact le_rfl }
  let ξ : (T : ℕ) → ℕ → Ω T → ℝ := fun T j ω ↦
    if hj : j < T then
      ∑ k : Fin K, (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) *
        ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj⟩ ω)⟫)
    else 0
  have hscore_lp (k : Fin K) : MemLp (fun z ↦ ⟪wk k, score k z⟫) 2 (armMeasure M k θ) :=
    (show (fun z ↦ ⟪wk k, score k z⟫) = ⇑(innerSL ℝ (wk k)) ∘ score k by rfl) ▸
      (innerSL ℝ (wk k)).comp_memLp' (hDQM k).2.2.1
  have hscore_int (k : Fin K) : Integrable (fun z ↦ ⟪wk k, score k z⟫) (armMeasure M k θ) :=
    (hscore_lp k).integrable one_le_two
  have hscore_mean (k : Fin K) : ∫ z, ⟪wk k, score k z⟫ ∂(armMeasure M k θ) = 0 := by
    have hcomm := (innerSL ℝ (wk k)).integral_comp_comm ((hDQM k).2.2.1.integrable one_le_two)
    have hzero := integral_score_eq_zero M hθ hDQM k
    have happ : ∫ z, (innerSL ℝ (wk k)) (score k z) ∂(armMeasure M k θ) = 0 := by
      rw [hcomm, hzero, map_zero]
    exact happ
  have hscore_var (k : Fin K) :
      ∫ z, ⟪wk k, score k z⟫ ^ 2 ∂(armMeasure M k θ) =
        (wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp := by
    have hcoord_lp (k : Fin K) (a : Fin p) : MemLp (fun z ↦ score k z a) 2 (armMeasure M k θ) :=
      (show (fun z ↦ score k z a) = ⇑(innerSL ℝ (EuclideanSpace.single a 1)) ∘ score k by
        ext z; simp [EuclideanSpace.inner_single_left]) ▸
        (innerSL ℝ (EuclideanSpace.single a 1)).comp_memLp' (hDQM k).2.2.1
    have hprod_int (a b : Fin p) :
        Integrable (fun z ↦ score k z a * score k z b) (armMeasure M k θ) :=
      (hcoord_lp k a).integrable_mul (hcoord_lp k b)
    have hpt (z : ℝ) : ⟪wk k, score k z⟫ ^ 2 =
        ∑ a : Fin p, ∑ b : Fin p, (wk k).ofLp a * (wk k).ofLp b * (score k z a * score k z b) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hprod_int a b).const_mul _]
    simp only [dotProduct, Matrix.mulVec, fisherInfoMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ (hprod_int a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul]
    ring
  have hmda : IsMartingaleDiffArray ξ ℱ id P :=
    isMartingaleDiffArray_iff.mpr fun T j hj ↦ by
      have hj' : j < T := hj
      have hξ_sm : StronglyMeasurable[ℱ T (j + 1)] (ξ T j) := by
        dsimp only [ξ]
        simp_rw [dite_eq_left hj']
        have hFj : pathFiltration K T (j + 1) ≤ (ℱ T) (j + 1) := by
          dsimp only [ℱ]
          split_ifs with hj1
          · exact pathFiltration_le_pathPreFiltration ⟨j + 1, hj1⟩
          · exact (pathFiltration K T).le (j + 1)
        let g_step : Fin K × ℝ → ℝ := fun q ↦
          ∑ k : Fin K, (if q.1 = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k q.2⟫)
        have hg_step : Measurable g_step := by
          refine Finset.measurable_sum _ fun k _ ↦ ?_
          have hind : Measurable
              ({q : Fin K × ℝ | q.1 = k}.indicator (1 : Fin K × ℝ → ℝ)) :=
            Measurable.indicator (measurable_const (a := (1 : ℝ)))
              ((MeasurableSet.singleton k).preimage measurable_fst)
          have hind_pt (q : Fin K × ℝ) : (if q.1 = k then (1 : ℝ) else 0) =
              {q : Fin K × ℝ | q.1 = k}.indicator 1 q := by
            simp [Set.indicator_apply]
          simp_rw [hind_pt]
          exact hind.mul (Measurable.mul measurable_const
            ((continuous_const.inner continuous_id).measurable.comp
              ((hDQM k).1.comp measurable_snd)))
        have hfac : (fun ω : Ω T ↦ ∑ k : Fin K,
            (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
              ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫)) =
            (g_step ∘ (fun x : {s : Fin T // s.1 < j + 1} → Fin K × ℝ ↦
              x ⟨⟨j, hj'⟩, Nat.lt_succ_self j⟩)) ∘ pathPrefix T (j + 1) := rfl
        have hcomp : StronglyMeasurable[pathFiltration K T (j + 1)]
            ((g_step ∘ (fun x : {s : Fin T // s.1 < j + 1} → Fin K × ℝ ↦
              x ⟨⟨j, hj'⟩, Nat.lt_succ_self j⟩)) ∘ pathPrefix T (j + 1)) :=
          (hg_step.comp (measurable_pi_apply _)).stronglyMeasurable.comp_measurable
            (Measurable.of_comap_le le_rfl)
        rw [hfac]
        exact hcomp.mono hFj
      have hterm_mem (k : Fin K) : MemLp (fun ω : Ω T ↦
          (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫)) 2 (P T) := by
        have hsm : StronglyMeasurable (fun ω : Ω T ↦
            (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
              ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫)) := by
          let idx : Fin T := ⟨j, hj'⟩
          have hind : Measurable ({ω : Ω T | pathArm idx ω = k}.indicator (1 : Ω T → ℝ)) :=
            Measurable.indicator (measurable_const (a := (1 : ℝ)))
              ((MeasurableSet.singleton k).preimage (measurable_fst.comp (measurable_pi_apply idx)))
          have hind_pt (ω : Ω T) : (if pathArm idx ω = k then (1 : ℝ) else 0) =
              {ω : Ω T | pathArm idx ω = k}.indicator 1 ω := by
            simp [Set.indicator_apply]
          change StronglyMeasurable (fun ω : Ω T ↦ (if pathArm idx ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward idx ω)⟫))
          simp_rw [hind_pt]
          exact (hind.mul (Measurable.mul measurable_const
            ((continuous_const.inner continuous_id).measurable.comp
              ((hDQM k).1.comp
                (measurable_snd.comp (measurable_pi_apply idx)))))).stronglyMeasurable
        refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
        have hsq_eq : (fun ω : Ω T ↦ ((if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫)) ^ 2) =
            fun ω ↦ (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
              (((armRate kStar regime k T)⁻¹) ^ 2 *
                ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫ ^ 2) := by
          ext ω; by_cases hk : pathArm ⟨j, hj'⟩ ω = k <;> simp [hk, mul_pow]
        rw [hsq_eq]
        exact integrable_indicator_pathArm_mul_pathReward M π hθ ⟨j, hj'⟩ k
          (Measurable.mul measurable_const
            (((continuous_const.inner continuous_id).measurable.comp (hDQM k).1).pow_const 2))
          (((hscore_lp k).integrable_sq).const_mul _)
      have hξ_mem : MemLp (ξ T j) 2 (P T) := by
        have heq : ξ T j = fun ω ↦ ∑ k : Fin K,
            (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
              ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫) := by
          ext ω; dsimp only [ξ]; exact dite_eq_left hj'
        rw [heq]
        classical
        suffices h_ind : ∀ s : Finset (Fin K),
            MemLp (fun ω ↦ ∑ k ∈ s,
              (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
                ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫))
              2 (P T) from h_ind Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact MemLp.zero
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm_mem a).add ih
      refine ⟨hξ_sm, hξ_mem, hξ_mem.integrable one_le_two, ?_⟩
      have hsum_cond : (P T)[fun ω ↦ ∑ k : Fin K,
          (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫) |
          ℱ T j] =ᵐ[P T] fun ω ↦ ∑ k : Fin K,
            ((P T)[fun ω' ↦ (if pathArm ⟨j, hj'⟩ ω' = k then (1 : ℝ) else 0) *
              ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω')⟫) |
              ℱ T j]) ω := by
        classical
        suffices h_ind : ∀ s : Finset (Fin K),
            Integrable (fun ω ↦ ∑ k ∈ s,
              (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
                ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫))
              (P T) ∧
            ((P T)[fun ω ↦ ∑ k ∈ s,
              (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
                ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫) |
              ℱ T j] =ᵐ[P T] fun ω ↦ ∑ k ∈ s,
                ((P T)[fun ω' ↦ (if pathArm ⟨j, hj'⟩ ω' = k then (1 : ℝ) else 0) *
                  ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω')⟫) |
                  ℱ T j]) ω) from (h_ind Finset.univ).2
        intro s
        induction s using Finset.induction_on with
        | empty =>
          refine ⟨by simp only [Finset.sum_empty]; exact integrable_zero (Ω T) ℝ (P T), ?_⟩
          simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hadd_fn : (fun ω ↦
              (if pathArm ⟨j, hj'⟩ ω = a then (1 : ℝ) else 0) *
                ((armRate kStar regime a T)⁻¹ * ⟪wk a, score a (pathReward ⟨j, hj'⟩ ω)⟫) +
              ∑ k ∈ s, (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
                ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫)) =
              (fun ω ↦ (if pathArm ⟨j, hj'⟩ ω = a then (1 : ℝ) else 0) *
                ((armRate kStar regime a T)⁻¹ * ⟪wk a, score a (pathReward ⟨j, hj'⟩ ω)⟫)) +
              (fun ω ↦ ∑ k ∈ s, (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
                ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫)) := rfl
          refine ⟨?_, ?_⟩
          · rw [hadd_fn]
            exact ((hterm_mem a).integrable one_le_two).add ih.1
          · filter_upwards [condExp_add ((hterm_mem a).integrable one_le_two) ih.1 (ℱ T j), ih.2]
              with ω h1 h2
            rw [hadd_fn, h1, Pi.add_apply, h2]
      have hterm_cond (k : Fin K) : ∀ᵐ ω ∂P T,
          ((P T)[fun ω' ↦ (if pathArm ⟨j, hj'⟩ ω' = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ *
              ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω')⟫) | ℱ T j]) ω = 0 := by
        have hpull := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ ⟨j, hj'⟩ k
          (g := fun z : ℝ ↦ (armRate kStar regime k T)⁻¹ * ⟪wk k, score k z⟫)
          (Measurable.mul measurable_const
            ((continuous_const.inner continuous_id).measurable.comp (hDQM k).1))
          ((hscore_int k).const_mul (armRate kStar regime k T)⁻¹)
        have hℱj : ℱ T j = pathPreFiltration K T ⟨j, hj'⟩ := dite_eq_left hj'
        rw [hℱj]
        filter_upwards [hpull] with ω hω
        rw [hω, integral_const_mul, hscore_mean k, mul_zero, mul_zero]
      have hξ_eq : ξ T j = fun ω : Ω T ↦ ∑ k : Fin K,
          (if pathArm ⟨j, hj'⟩ ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward ⟨j, hj'⟩ ω)⟫) := by
        ext ω; dsimp only [ξ]; exact dite_eq_left hj'
      rw [hξ_eq]
      filter_upwards [hsum_cond, eventually_all.mpr hterm_cond] with ω hs ht
      rw [hs]
      exact Finset.sum_eq_zero fun k _ ↦ ht k
  let v : ℝ≥0 :=
    ⟨w.ofLp ⬝ᵥ (blockFisherInfoMatrix M θ score C).mulVec w.ofLp,
      hB_psd.dotProduct_mulVec_nonneg w.ofLp⟩
  have hv_eq : (v : ℝ) = ∑ k : Fin K, C k *
      ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) := by
    change w.ofLp ⬝ᵥ (blockFisherInfoMatrix M θ score C).mulVec w.ofLp = _
    simp only [dotProduct, Matrix.mulVec, blockFisherInfoMatrix, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.mul_sum, wk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro k₂ _ hne; simp [Ne.symm hne]
    · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ (P T).real {ω | ε ≤ |rowPredictableQuadVar ξ ℱ id P T ω - (v : ℝ)|})
        atTop (𝓝 0) := by
    intro ε hε
    have hV_ae (T : ℕ) : rowPredictableQuadVar ξ ℱ id P T =ᵐ[P T] fun ω ↦
        ∑ k : Fin K, ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
          ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) := by
      have hterm (j : Fin T) : ∀ᵐ ω ∂P T,
          ((P T)[fun ω' ↦ ξ T j.1 ω' ^ 2 | ℱ T j.1]) ω =
            ∑ k : Fin K, (if pathArm j ω = k then (1 : ℝ) else 0) *
              (((armRate kStar regime k T)⁻¹) ^ 2 *
                ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp)) := by
        have hsq_sum : (fun ω' : Ω T ↦ ξ T j.1 ω' ^ 2) =
            ∑ k : Fin K, fun ω' : Ω T ↦ (if pathArm j ω' = k then (1 : ℝ) else 0) *
              (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2) := by
          ext ω'
          simp only [ξ, dite_eq_left j.2, Finset.sum_apply]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single k]
          · by_cases hk : pathArm j ω' = k <;> simp [hk]; ring
          · intro k' _ hne
            by_cases hk : pathArm j ω' = k <;> simp [hk, Ne.symm hne]
          · intro hk_abs; exact absurd (Finset.mem_univ k) hk_abs
        have hterm_int (k : Fin K) : Integrable (fun ω' : Ω T ↦
            (if pathArm j ω' = k then (1 : ℝ) else 0) *
              (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2)) (P T) :=
          integrable_indicator_pathArm_mul_pathReward M π hθ j k
            (Measurable.mul measurable_const
              (((continuous_const.inner continuous_id).measurable.comp (hDQM k).1).pow_const 2))
            (((hscore_lp k).integrable_sq).const_mul _)
        have hpull (k : Fin K) := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ j k
          (g := fun z : ℝ ↦ ((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k z⟫ ^ 2)
          (Measurable.mul measurable_const
            (((continuous_const.inner continuous_id).measurable.comp (hDQM k).1).pow_const 2))
          (((hscore_lp k).integrable_sq).const_mul (((armRate kStar regime k T)⁻¹) ^ 2))
        have hℱj : ℱ T j.1 = pathPreFiltration K T j := dite_eq_left j.2
        have hsq_sum' : (fun ω' : Ω T ↦ ξ T j.1 ω' ^ 2) =
            fun ω' : Ω T ↦ ∑ k : Fin K, (if pathArm j ω' = k then (1 : ℝ) else 0) *
              (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2) := by
          rw [hsq_sum]
          funext ω'
          exact Finset.sum_apply ω' Finset.univ _
        have hce_sum : (P T)[fun ω' : Ω T ↦ ∑ k : Fin K, (if pathArm j ω' = k then (1 : ℝ) else 0) *
            (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2) |
            ℱ T j.1] =ᵐ[P T] fun ω ↦ ∑ k : Fin K,
              ((P T)[fun ω' : Ω T ↦ (if pathArm j ω' = k then (1 : ℝ) else 0) *
                (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2) |
                ℱ T j.1]) ω := by
          classical
          suffices h_ind : ∀ s : Finset (Fin K),
              Integrable (fun ω' : Ω T ↦ ∑ k ∈ s, (if pathArm j ω' = k then (1 : ℝ) else 0) *
                (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2))
                (P T) ∧
              ((P T)[fun ω' : Ω T ↦ ∑ k ∈ s, (if pathArm j ω' = k then (1 : ℝ) else 0) *
                (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2) |
                ℱ T j.1] =ᵐ[P T] fun ω ↦ ∑ k ∈ s,
                  ((P T)[fun ω' : Ω T ↦ (if pathArm j ω' = k then (1 : ℝ) else 0) *
                    (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2) |
                    ℱ T j.1]) ω) from
            (h_ind Finset.univ).2
          intro s
          induction s using Finset.induction_on with
          | empty =>
            refine ⟨by simp, ?_⟩
            simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hadd_fn : (fun ω' : Ω T ↦
                (if pathArm j ω' = a then (1 : ℝ) else 0) *
                  (((armRate kStar regime a T)⁻¹) ^ 2 * ⟪wk a, score a (pathReward j ω')⟫ ^ 2) +
                ∑ k ∈ s, (if pathArm j ω' = k then (1 : ℝ) else 0) *
                  (((armRate kStar regime k T)⁻¹) ^ 2 * ⟪wk k, score k (pathReward j ω')⟫ ^ 2)) =
                (fun ω' : Ω T ↦ (if pathArm j ω' = a then (1 : ℝ) else 0) *
                  (((armRate kStar regime a T)⁻¹) ^ 2 *
                    ⟪wk a, score a (pathReward j ω')⟫ ^ 2)) +
                (fun ω' : Ω T ↦ ∑ k ∈ s, (if pathArm j ω' = k then (1 : ℝ) else 0) *
                  (((armRate kStar regime k T)⁻¹) ^ 2 *
                    ⟪wk k, score k (pathReward j ω')⟫ ^ 2)) := rfl
            refine ⟨?_, ?_⟩
            · rw [hadd_fn]
              exact (hterm_int a).add ih.1
            · filter_upwards [condExp_add (hterm_int a) ih.1 (ℱ T j.1), ih.2] with ω h1 h2
              rw [hadd_fn, h1, Pi.add_apply, h2]
        rw [hsq_sum']
        filter_upwards [hce_sum, eventually_all.mpr fun k ↦ hℱj ▸ hpull k] with ω hs hp
        rw [hs]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hp k, integral_const_mul, hscore_var k]
      filter_upwards [eventually_all.mpr hterm] with ω hω
      rw [rowPredictableQuadVar_def]
      calc ∑ j ∈ Finset.range T, ((P T)[fun ω' ↦ ξ T j ω' ^ 2 | ℱ T j]) ω
          = ∑ j ∈ Finset.range T, ∑ k : Fin K,
              (if hj : j < T then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) *
                (((armRate kStar regime k T)⁻¹) ^ 2 *
                  ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' : j < T := Finset.mem_range.mp hj
            simp only [dite_eq_left hj']
            exact hω ⟨j, hj'⟩
        _ = ∑ k : Fin K, (∑ j ∈ Finset.range T,
              (if hj : j < T then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0)) *
                (((armRate kStar regime k T)⁻¹) ^ 2 *
                  ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ k : Fin K, ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
              ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcnt : ∑ j ∈ Finset.range T,
                (if hj : j < T then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) =
                (pathPullCount k ω : ℝ) := by
              rw [← Fin.sum_univ_eq_sum_range, pathPullCount_def, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp only [dite_eq_left t.2]
              by_cases hk : pathArm t ω = k <;> simp [hk]
            rw [hcnt, inv_pow, div_eq_mul_inv]
            ring
    rcases eq_or_ne K 0 with rfl | hK_ne
    · refine tendsto_const_nhds.congr fun T ↦ ?_
      symm
      have hemp : {ω : Ω T | ε ≤ |rowPredictableQuadVar ξ ℱ id P T ω - (v : ℝ)|}
          =ᵐ[P T] (∅ : Set (Ω T)) := by
        filter_upwards [hV_ae T] with ω hω
        simp [hω, hv_eq, not_le.mpr hε]
      rw [measureReal_congr hemp, measureReal_empty]
    · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK_ne
      have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK_pos
      let denom : Fin K → ℝ := fun k ↦
        (K : ℝ) * (((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) + 1)
      have hdenom_pos (k : Fin K) : 0 < denom k := by
        have hk_nn : 0 ≤ (wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp := by
          simpa using (posSemidef_fisherInfoMatrix M hDQM k).dotProduct_mulVec_nonneg _
        positivity
      rw [Metric.tendsto_nhds]
      intro ζ hζ
      simp_rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have hk_ev (k : Fin K) : ∀ᶠ T in atTop,
          (P T).real {ω | ε / denom k ≤
            |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|} ≤
            (ζ / 2) / (K : ℝ) := by
        dsimp only [P]
        exact (tendsto_measureReal_pathPullCount_div_armRate_sq M π hθ kStar hS k
          (div_pos hε (hdenom_pos k))).eventually
          (Iic_mem_nhds (div_pos (half_pos hζ) (Nat.cast_pos.mpr hK_pos)))
      filter_upwards [eventually_all.mpr hk_ev] with T hT
      have hsub : {ω : Ω T | ε ≤ |rowPredictableQuadVar ξ ℱ id P T ω - (v : ℝ)|} ≤ᵐ[P T]
          ⋃ k : Fin K, {ω : Ω T | ε / denom k ≤
            |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|} := by
        filter_upwards [hV_ae T] with ω hω hle
        change ε ≤ |rowPredictableQuadVar ξ ℱ id P T ω - (v : ℝ)| at hle
        rw [hω, hv_eq, ← Finset.sum_sub_distrib] at hle
        rw [Set.mem_iUnion]
        by_contra hnot
        push Not at hnot
        have hsum_lt : |∑ k : Fin K,
            (((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
              ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) -
              C k * ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp))| < ε := by
          calc |∑ k : Fin K,
                  (((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                    ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) -
                    C k * ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp))|
              ≤ ∑ k : Fin K,
                  |((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k) *
                    ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
                rw [sub_mul]
            _ < ∑ _ : Fin K, ε / (K : ℝ) := by
                refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
                have hlt_k : |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k| <
                    ε / denom k := not_le.mp (hnot k)
                have hk_nn :
                    0 ≤ (wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp := by
                  simpa using (posSemidef_fisherInfoMatrix M hDQM k).dotProduct_mulVec_nonneg _
                rw [abs_mul, abs_of_nonneg hk_nn]
                calc |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k| *
                        ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp)
                    ≤ (ε / denom k) *
                        ((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) :=
                      mul_le_mul_of_nonneg_right hlt_k.le hk_nn
                  _ < (ε / denom k) *
                        (((wk k).ofLp ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec (wk k).ofLp) + 1) :=
                      mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (hdenom_pos k))
                  _ = ε / (K : ℝ) := by
                      dsimp only [denom]
                      field_simp [Nat.cast_ne_zero.mpr hK_ne]
            _ = ε := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hK_ne)
        linarith
      calc (P T).real {ω : Ω T | ε ≤ |rowPredictableQuadVar ξ ℱ id P T ω - (v : ℝ)|}
          ≤ (P T).real (⋃ k : Fin K, {ω : Ω T | ε / denom k ≤
              |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|}) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
        _ ≤ ∑ k : Fin K, (P T).real {ω : Ω T | ε / denom k ≤
              |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin K, (ζ / 2) / (K : ℝ) := Finset.sum_le_sum fun k _ ↦ hT k
        _ = ζ / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ (ζ / 2) (Nat.cast_ne_zero.mpr hK_ne)
        _ < ζ := half_lt_self hζ
  have hL_cond : IsCondLindebergArray ξ ℱ id P :=
    isCondLindebergArray_iff.mpr fun ε hε δ hδ ↦ by
      rcases eq_or_ne K 0 with rfl | hK_ne
      · refine tendsto_const_nhds.congr fun T ↦ ?_
        symm
        have hemp : {ω : Ω T | δ ≤ ∑ j ∈ Finset.range T,
            ((P T)[fun ω' ↦ ξ T j ω' ^ 2 *
              {ω'' | ε < |ξ T j ω''|}.indicator 1 ω' | ℱ T j]) ω} = ∅ := by
          ext ω; simp [ξ, not_le.mpr hδ]
        rw [id_eq, hemp, measureReal_empty]
      · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK_ne
        let g_L : Fin K → ℕ → ℝ → ℝ := fun k T z ↦
          ((armRate kStar regime k T)⁻¹) ^ 2 *
            (⟪wk k, score k z⟫ ^ 2 *
              (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0))
        have hg_L_meas (k : Fin K) (T : ℕ) : Measurable (g_L k T) := by
          have hin : Measurable (fun z : ℝ ↦ ⟪wk k, score k z⟫) :=
            (continuous_const.inner continuous_id).measurable.comp (hDQM k).1
          have hind : Measurable
              ({z : ℝ | armRate kStar regime k T * ε < |⟪wk k, score k z⟫|}.indicator
                (1 : ℝ → ℝ)) :=
            Measurable.indicator (measurable_const (a := (1 : ℝ)))
              (measurableSet_Ioi.preimage (continuous_abs.measurable.comp hin))
          have hind_pt (z : ℝ) :
              (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0) =
              {z : ℝ | armRate kStar regime k T * ε < |⟪wk k, score k z⟫|}.indicator 1 z := by
            simp [Set.indicator_apply]
          dsimp only [g_L]
          simp_rw [hind_pt]
          exact Measurable.mul measurable_const ((hin.pow_const 2).mul hind)
        have hg_L_int (k : Fin K) (T : ℕ) : Integrable (g_L k T) (armMeasure M k θ) := by
          refine (((hscore_lp k).integrable_sq).const_mul
              (((armRate kStar regime k T)⁻¹) ^ 2)).mono'
            (hg_L_meas k T).aestronglyMeasurable (.of_forall fun z ↦ ?_)
          dsimp only [g_L]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)))]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hind_le : (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫|
              then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          nlinarith [sq_nonneg ⟪wk k, score k z⟫]
        have hdom_lim (k : Fin K) :
            Tendsto (fun T : ℕ ↦ ∫ z, ⟪wk k, score k z⟫ ^ 2 *
              (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
              ∂(armMeasure M k θ)) atTop (𝓝 0) := by
          let dom : ℝ → ℝ := fun z ↦ ⟪wk k, score k z⟫ ^ 2
          have hdom_int : Integrable dom (armMeasure M k θ) := (hscore_lp k).integrable_sq
          have h := tendsto_integral_of_dominated_convergence dom
            (F := fun T z ↦ ⟪wk k, score k z⟫ ^ 2 *
              (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0))
            (fun T ↦ by
              have hin : Measurable (fun z : ℝ ↦ ⟪wk k, score k z⟫) :=
                (continuous_const.inner continuous_id).measurable.comp (hDQM k).1
              have hind : Measurable
                  ({z : ℝ | armRate kStar regime k T * ε < |⟪wk k, score k z⟫|}.indicator
                    (1 : ℝ → ℝ)) :=
                Measurable.indicator (measurable_const (a := (1 : ℝ)))
                  (measurableSet_Ioi.preimage (continuous_abs.measurable.comp hin))
              have hind_pt (z : ℝ) :
                  (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0) =
                  {z : ℝ | armRate kStar regime k T * ε < |⟪wk k, score k z⟫|}.indicator 1 z := by
                simp [Set.indicator_apply]
              simp_rw [hind_pt]
              exact ((hin.pow_const 2).mul hind).aestronglyMeasurable)
            hdom_int
            (fun T ↦ .of_forall fun z ↦ by
              rw [Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))]
              have hind_le : (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫|
                  then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
              nlinarith [sq_nonneg ⟪wk k, score k z⟫])
            (.of_forall fun z ↦ by
              have had : Tendsto (fun T : ℕ ↦ armRate kStar regime k T * ε) atTop atTop :=
                (tendsto_armRate_atTop kStar regime k).atTop_mul_const hε
              have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
              refine Tendsto.congr' ?_ hzero
              filter_upwards [had.eventually (eventually_ge_atTop |⟪wk k, score k z⟫|)] with T hT
              simp [not_lt.mpr hT])
          rwa [integral_zero] at h
        rw [Metric.tendsto_nhds]
        intro ζ hζ
        simp_rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        have hk_bound (k : Fin K) : ∀ᶠ T in atTop,
            (P T).real {ω : Ω T | δ / (K : ℝ) ≤
              ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                  (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                  ∂(armMeasure M k θ)} ≤ (ζ / 2) / (K : ℝ) := by
          obtain ⟨B_k, hBk_pos, hBk_ev⟩ := tight_pathPullCount_div_armRate_sq M π hθ kStar hS k
            (div_pos (half_pos hζ) (Nat.cast_pos.mpr hK_pos))
          have hlim_ev := (hdom_lim k).eventually
            (gt_mem_nhds (div_pos (div_pos hδ (Nat.cast_pos.mpr hK_pos)) hBk_pos))
          filter_upwards [hBk_ev, hlim_ev] with T hTB hTl
          refine (measureReal_mono fun ω hω ↦ ?_).trans hTB
          simp only [Set.mem_ofPred_eq] at hω ⊢
          by_contra hlt
          have hlt' : |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2| < B_k :=
            not_le.mp hlt
          have hq_nn : 0 ≤ (pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 := by positivity
          rw [abs_of_nonneg hq_nn] at hlt'
          have hint_nn : 0 ≤ ∫ z, ⟪wk k, score k z⟫ ^ 2 *
              (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
              ∂(armMeasure M k θ) :=
            integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
          have hprod : ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
              ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                ∂(armMeasure M k θ) < δ / (K : ℝ) := by
            calc ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                    ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                      (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                      ∂(armMeasure M k θ)
                ≤ B_k * ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                      (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                      ∂(armMeasure M k θ) :=
                  mul_le_mul_of_nonneg_right hlt'.le hint_nn
              _ < B_k * ((δ / (K : ℝ)) / B_k) := mul_lt_mul_of_pos_left hTl hBk_pos
              _ = δ / (K : ℝ) := mul_div_cancel₀ _ hBk_pos.ne'
          linarith
        filter_upwards [eventually_ge_atTop 3, eventually_all.mpr hk_bound] with T hT3 hTk
        have hsum_ae : ∀ᵐ ω ∂P T,
            ∑ j ∈ Finset.range T,
              ((P T)[fun ω' ↦ ξ T j ω' ^ 2 * {ω'' | ε < |ξ T j ω''|}.indicator 1 ω' | ℱ T j]) ω =
              ∑ k : Fin K, ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                  (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                  ∂(armMeasure M k θ) := by
          have hall_j : ∀ j : Fin T, ∀ᵐ ω ∂P T,
              ((P T)[fun ω' ↦ ξ T j.1 ω' ^ 2 *
                {ω'' | ε < |ξ T j.1 ω''|}.indicator 1 ω' | ℱ T j.1]) ω =
                ∑ k : Fin K, (if pathArm j ω = k then (1 : ℝ) else 0) *
                  (((armRate kStar regime k T)⁻¹) ^ 2 *
                    ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                      (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                      ∂(armMeasure M k θ)) := fun j ↦ by
            have hdecomp :
                (fun ω' : Ω T ↦ ξ T j.1 ω' ^ 2 * {ω'' | ε < |ξ T j.1 ω''|}.indicator 1 ω') =
                ∑ k : Fin K, fun ω' : Ω T ↦
                  (if pathArm j ω' = k then (1 : ℝ) else 0) * g_L k T (pathReward j ω') := by
              ext ω'
              have hsum_arm (ω'' : Ω T) : ∑ k : Fin K, (if pathArm j ω'' = k then (1 : ℝ) else 0) *
                  ((armRate kStar regime k T)⁻¹ * ⟪wk k, score k (pathReward j ω'')⟫) =
                  (armRate kStar regime (pathArm j ω'') T)⁻¹ *
                    ⟪wk (pathArm j ω''), score (pathArm j ω'') (pathReward j ω'')⟫ := by
                rw [Finset.sum_eq_single (pathArm j ω'')]
                · simp
                · intro k' _ hne; simp [Ne.symm hne]
                · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
              simp only [ξ, dite_eq_left j.2, Fin.eta, Finset.sum_apply, g_L, hsum_arm]
              rw [Finset.sum_eq_single (pathArm j ω')]
              · simp only [↓reduceIte, one_mul]
                have ha_pos := armRate_pos kStar regime (pathArm j ω') hT3
                have hiff : ε < |(armRate kStar regime (pathArm j ω') T)⁻¹ *
                      ⟪wk (pathArm j ω'), score (pathArm j ω') (pathReward j ω')⟫| ↔
                    armRate kStar regime (pathArm j ω') T * ε <
                      |⟪wk (pathArm j ω'), score (pathArm j ω') (pathReward j ω')⟫| := by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos), inv_mul_eq_div, lt_div_iff₀' ha_pos]
                by_cases hbig : armRate kStar regime (pathArm j ω') T * ε <
                    |⟪wk (pathArm j ω'), score (pathArm j ω') (pathReward j ω')⟫|
                · have hbig' : ω' ∈ {ω'' | ε < |(armRate kStar regime (pathArm j ω'') T)⁻¹ *
                      ⟪wk (pathArm j ω''), score (pathArm j ω'') (pathReward j ω'')⟫|} :=
                    hiff.mpr hbig
                  rw [Set.indicator_of_mem hbig']
                  simp [hbig, mul_pow]
                · have hbig' : ω' ∉ {ω'' | ε < |(armRate kStar regime (pathArm j ω'') T)⁻¹ *
                      ⟪wk (pathArm j ω''), score (pathArm j ω'') (pathReward j ω'')⟫|} :=
                    mt hiff.mp hbig
                  rw [Set.indicator_of_notMem hbig']
                  simp [hbig]
              · intro k' _ hne; simp [Ne.symm hne]
              · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
            have hterm_int (k : Fin K) : Integrable (fun ω' : Ω T ↦
                (if pathArm j ω' = k then (1 : ℝ) else 0) * g_L k T (pathReward j ω')) (P T) :=
              integrable_indicator_pathArm_mul_pathReward M π hθ j k (hg_L_meas k T) (hg_L_int k T)
            have hpull (k : Fin K) :=
              condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ j k
                (hg_L_meas k T) (hg_L_int k T)
            have hℱj : ℱ T j.1 = pathPreFiltration K T j := by simp [ℱ, j.2]
            have hce_sum : (P T)[fun ω' ↦ ∑ k : Fin K,
                (if pathArm j ω' = k then (1 : ℝ) else 0) * g_L k T (pathReward j ω') |
                ℱ T j.1] =ᵐ[P T] fun ω ↦ ∑ k : Fin K,
                  ((P T)[fun ω' ↦ (if pathArm j ω' = k then (1 : ℝ) else 0) *
                    g_L k T (pathReward j ω') | ℱ T j.1]) ω := by
              classical
              suffices h_ind : ∀ s : Finset (Fin K),
                  Integrable (fun ω' ↦ ∑ k ∈ s,
                    (if pathArm j ω' = k then (1 : ℝ) else 0) * g_L k T (pathReward j ω')) (P T) ∧
                  ((P T)[fun ω' ↦ ∑ k ∈ s,
                    (if pathArm j ω' = k then (1 : ℝ) else 0) * g_L k T (pathReward j ω') |
                    ℱ T j.1] =ᵐ[P T] fun ω ↦ ∑ k ∈ s,
                      ((P T)[fun ω' ↦ (if pathArm j ω' = k then (1 : ℝ) else 0) *
                        g_L k T (pathReward j ω') | ℱ T j.1]) ω) from
                (h_ind Finset.univ).2
              intro s
              induction s using Finset.induction_on with
              | empty =>
                refine ⟨by simp, ?_⟩
                simp
              | insert a s ha ih =>
                simp_rw [Finset.sum_insert ha]
                have hadd_fn : (fun ω' ↦
                    (if pathArm j ω' = a then (1 : ℝ) else 0) * g_L a T (pathReward j ω') +
                      ∑ k ∈ s, (if pathArm j ω' = k then (1 : ℝ) else 0) *
                        g_L k T (pathReward j ω')) =
                    (fun ω' ↦ (if pathArm j ω' = a then (1 : ℝ) else 0) *
                      g_L a T (pathReward j ω')) +
                    (fun ω' ↦ ∑ k ∈ s, (if pathArm j ω' = k then (1 : ℝ) else 0) *
                      g_L k T (pathReward j ω')) := rfl
                refine ⟨?_, ?_⟩
                · rw [hadd_fn]
                  exact (hterm_int a).add ih.1
                · filter_upwards [condExp_add (hterm_int a) ih.1 (ℱ T j.1), ih.2] with ω h1 h2
                  rw [hadd_fn, h1, Pi.add_apply, h2]
            have hdecomp' : (fun ω' ↦ ξ T j.1 ω' ^ 2 * {ω'' | ε < |ξ T j.1 ω''|}.indicator 1 ω') =
                fun ω' ↦ ∑ k : Fin K,
                  (if pathArm j ω' = k then (1 : ℝ) else 0) * g_L k T (pathReward j ω') := by
              rw [hdecomp]
              funext ω'
              exact Finset.sum_apply ω' Finset.univ _
            rw [hdecomp']
            filter_upwards [hce_sum, eventually_all.mpr fun k ↦ hℱj ▸ hpull k] with ω hs hp
            rw [hs]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hp k]
            dsimp only [g_L]
            rw [integral_const_mul]
          filter_upwards [eventually_all.mpr hall_j] with ω hω
          calc ∑ j ∈ Finset.range T,
                  ((P T)[fun ω' ↦ ξ T j ω' ^ 2 * {ω'' | ε < |ξ T j ω''|}.indicator 1 ω' | ℱ T j]) ω
              = ∑ j ∈ Finset.range T, ∑ k : Fin K,
                  (if hj : j < T then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) *
                    (((armRate kStar regime k T)⁻¹) ^ 2 *
                      ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                        (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                        ∂(armMeasure M k θ)) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hj' : j < T := Finset.mem_range.mp hj
                have h1 := hω ⟨j, hj'⟩
                simp [hj', h1]
            _ = ∑ k : Fin K, ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                  ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                    (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                    ∂(armMeasure M k θ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [← Finset.sum_mul]
                have hcnt : ∑ j ∈ Finset.range T,
                    (if hj : j < T then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) =
                    (pathPullCount k ω : ℝ) := by
                  rw [← Fin.sum_univ_eq_sum_range, pathPullCount_def, Finset.card_filter,
                    Nat.cast_sum]
                  refine Finset.sum_congr rfl fun t _ ↦ ?_
                  rw [dite_eq_left t.2]
                  by_cases hk : pathArm t ω = k <;> simp [hk]
                have ha_ne : (armRate kStar regime k T) ^ 2 ≠ 0 :=
                  pow_ne_zero 2 (armRate_pos kStar regime k hT3).ne'
                rw [hcnt, inv_pow]
                field_simp [ha_ne]
        have hsub : {ω : Ω T | δ ≤ ∑ j ∈ Finset.range T,
            ((P T)[fun ω' ↦ ξ T j ω' ^ 2 *
              {ω'' | ε < |ξ T j ω''|}.indicator 1 ω' | ℱ T j]) ω} ≤ᵐ[P T]
            ⋃ k : Fin K, {ω : Ω T | δ / (K : ℝ) ≤
              ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                  (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                  ∂(armMeasure M k θ)} := by
          have : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
          filter_upwards [hsum_ae] with ω hω hle
          change δ ≤ ∑ j ∈ Finset.range T,
            ((P T)[fun ω' ↦ ξ T j ω' ^ 2 * {ω'' | ε < |ξ T j ω''|}.indicator 1 ω' | ℱ T j]) ω at hle
          rw [hω] at hle
          rw [Set.mem_iUnion]
          by_contra hnot
          push Not at hnot
          simp only [Set.mem_ofPred_eq, not_le] at hnot
          have hsum_lt : ∑ k : Fin K,
              ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                  (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                  ∂(armMeasure M k θ) < δ := by
            calc ∑ k : Fin K,
                    ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                      ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                        (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                        ∂(armMeasure M k θ)
                < ∑ _ : Fin K, δ / (K : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hnot k
              _ = δ := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  exact mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hK_ne)
          linarith
        calc (P T).real {ω : Ω T | δ ≤ ∑ j ∈ Finset.range T,
              ((P T)[fun ω' ↦ ξ T j ω' ^ 2 * {ω'' | ε < |ξ T j ω''|}.indicator 1 ω' | ℱ T j]) ω}
            ≤ (P T).real (⋃ k : Fin K, {ω : Ω T | δ / (K : ℝ) ≤
                ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                  ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                    (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                    ∂(armMeasure M k θ)}) :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
          _ ≤ ∑ k : Fin K, (P T).real {ω : Ω T | δ / (K : ℝ) ≤
                ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) *
                  ∫ z, ⟪wk k, score k z⟫ ^ 2 *
                    (if armRate kStar regime k T * ε < |⟪wk k, score k z⟫| then (1 : ℝ) else 0)
                    ∂(armMeasure M k θ)} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _ : Fin K, (ζ / 2) / (K : ℝ) := Finset.sum_le_sum fun k _ ↦ hTk k
          _ = ζ / 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact mul_div_cancel₀ (ζ / 2) (Nat.cast_ne_zero.mpr hK_ne)
          _ < ζ := half_lt_self hζ
  have hclt := hmda.tendstoInDistribution_sum_of_condLindeberg hV_prob hL_cond
    ⟨aemeasurable_id, Measure.map_id⟩
  simp only [inner_zero_left]
  refine hclt.congr (fun T ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  simp only [id_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    jointCentralSeq, armCentralSeq_def, PiLp.smul_apply, smul_eq_mul, wk, ξ]
  calc ∑ j ∈ Finset.range T, (if hj : j < T then ∑ k : Fin K,
          (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ *
              ∑ a : Fin p, score k (pathReward ⟨j, hj⟩ ω) a * w.ofLp (k, a)) else 0)
      = ∑ t : Fin T, ∑ k : Fin K,
          (if pathArm t ω = k then (1 : ℝ) else 0) *
            ((armRate kStar regime k T)⁻¹ *
              ∑ a : Fin p, score k (pathReward t ω) a * w.ofLp (k, a)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ ↦ dite_eq_left t.2
    _ = ∑ k : Fin K, ∑ a : Fin p,
          ((armRate kStar regime k T)⁻¹ *
            ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = k),
              score k (pathReward t ω) a) * w.ofLp (k, a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hk : pathArm t ω = k <;> simp [hk]; ring
    _ = ∑ k : Fin K, ∑ a : Fin p,
          w.ofLp (k, a) * ((armRate kStar regime k T)⁻¹ *
            (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = k),
              score k (pathReward t ω)).ofLp a) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [WithLp.ofLp_sum, Finset.sum_apply, mul_comm]

end PropositionTwoParts

end Papers.arxiv_2512_12192
