module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_18439.Dirichlet
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Spherical 2-Spin Model, Semicircular Law, and Spectral Diagonalization

This module formalizes the definitions of Section 2 (`\label{def:uni}`–`\label{def:ourint}`) and
the orthogonal spectral diagonalization step (`(i) Diagonalization`) of Banerjee and Jana
(`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.hamiltonian`, `Papers.arxiv_2511_18439.partitionFun`,
  `Papers.arxiv_2511_18439.freeEnergy`, `Papers.arxiv_2511_18439.gibbsMeasure`,
  `Papers.arxiv_2511_18439.isProbabilityMeasure_gibbsMeasure`:
  spherical 2-spin Hamiltonian $H_n(\sigma) = \frac{n}{2} \sigma' X_n \sigma$, partition function
  $Z_n(\beta)$, free energy $F_n(\beta) = \log Z_n(\beta)$, and Gibbs measure
  $\mu_{n,\beta}^{\mathrm{Gibbs}}$ (`\label{def:uni}`–`\label{def:gibbs}`).
- `Papers.arxiv_2511_18439.overlap`, `Papers.arxiv_2511_18439.overlapLaw`,
  `Papers.arxiv_2511_18439.IsReplicaSymmetric`, `Papers.arxiv_2511_18439.IsKRSB`,
  `Papers.arxiv_2511_18439.IsFullRSB`, `Papers.arxiv_2511_18439.isFullRSB_of_tendsto_noAtoms`:
  two-replica overlap distribution in `ProbabilityMeasure ℝ` and replica-symmetry / $k$-RSB /
  full-RSB classification.
- `Papers.arxiv_2511_18439.semicircleLaw`, `Papers.arxiv_2511_18439.semicircleDensity`,
  `Papers.arxiv_2511_18439.semicircleLaw_eq_withDensity`:
  standard semicircular probability measure $\mu_{\mathrm{sc}}$ on $[-2, 2]$.
- `Papers.arxiv_2511_18439.diagHamiltonian`, `Papers.arxiv_2511_18439.diagPartitionFun`,
  `Papers.arxiv_2511_18439.diagFreeEnergy`, `Papers.arxiv_2511_18439.diagGibbsMeasure`,
  `Papers.arxiv_2511_18439.diagOverlapLaw`,
  `Papers.arxiv_2511_18439.partitionFun_eq_diagPartitionFun`,
  `Papers.arxiv_2511_18439.freeEnergy_eq_diagFreeEnergy`,
  `Papers.arxiv_2511_18439.overlapLaw_eq_diagOverlapLaw`:
  reduction of partition function, free energy, and overlap distribution to the diagonal
  eigenvalue representation (`(i) Diagonalization`).
- `Papers.arxiv_2511_18439.IsGOEMatrix`, `Papers.arxiv_2511_18439.IsSpikedMatrix`,
  `Papers.arxiv_2511_18439.curieWeissSpikeMatrix`,
  `Papers.arxiv_2511_18439.IsSemicircleQuantileGrid`,
  `Papers.arxiv_2511_18439.HasTwoSpikeSemicircleRigidity`,
  `Papers.arxiv_2511_18439.twoSpikeQuantileMatrix`,
  `Papers.arxiv_2511_18439.hasTwoSpikeSemicircleRigidity_twoSpikeQuantileMatrix`:
  GOE and spiked random matrix definitions, two-spike interaction matrix hypothesis, and an
  explicit deterministic witness sequence for every `J > 1` and
  `0 ≤ c`.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 2 (`\label{def:uni}`–`\label{def:ourint}`, lines 119–179):
  `hamiltonian`, `partitionFun`, `freeEnergy`, `gibbsMeasure`, `overlap`, `overlapLaw`,
  `IsReplicaSymmetric`, `IsKRSB`, `IsFullRSB`, `IsGOEMatrix`, `semicircleLaw`,
  `semicircleDensity`, `IsSpikedMatrix`, `curieWeissSpikeMatrix`, `HasTwoSpikeSemicircleRigidity`.
- Section 4 (`(i) Diagonalization`, lines 224–232):
  `diagHamiltonian`, `partitionFun_eq_diagPartitionFun`, `freeEnergy_eq_diagFreeEnergy`,
  `overlapLaw_eq_diagOverlapLaw`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_18439

/-! ### 1. Spherical 2-Spin Hamiltonian, Partition Function, Free Energy, and Gibbs Measure -/

section SphericalModel

/-- Spherical 2-spin Hamiltonian $H_n(\sigma) = \frac{n}{2} \sigma' X_n \sigma$ on
`EuclideanSpace ℝ (Fin n)`. -/
def hamiltonian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) / 2) * dotProduct σ.ofLp (X.mulVec σ.ofLp)

/-- Unfolding identity for `hamiltonian`. -/
theorem hamiltonian_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (σ : EuclideanSpace ℝ (Fin n)) :
    hamiltonian X σ = ((n : ℝ) / 2) * dotProduct σ.ofLp (X.mulVec σ.ofLp) := rfl

/-- `hamiltonian X` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_hamiltonian {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (hamiltonian X) := by
  unfold hamiltonian dotProduct Matrix.mulVec
  fun_prop

/-- Partition function
$Z_n(\beta) = \int_{\mathbb{S}_{n-1}} \exp(\beta H_n(\sigma))\,d\mu_n(\sigma)$. -/
def partitionFun {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : ℝ :=
  ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Real.exp (β * hamiltonian X σ.val) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Unfolding identity for `partitionFun`. -/
theorem partitionFun_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    partitionFun X β =
      ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (β * hamiltonian X σ.val) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := rfl

/-- Free energy $F_n(\beta) = \log Z_n(\beta)$. -/
def freeEnergy {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : ℝ :=
  Real.log (partitionFun X β)

/-- Unfolding identity for `freeEnergy`. -/
theorem freeEnergy_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    freeEnergy X β = Real.log (partitionFun X β) := rfl

/-- Gibbs measure $d\mu_{n,\beta}^{\mathrm{Gibbs}}(\sigma) =
\frac{\exp(\beta H_n(\sigma))}{Z_n(\beta)} d\mu_n(\sigma)$ on $\mathbb{S}_{n-1}$. -/
def gibbsMeasure {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).tilted (fun σ ↦ β * hamiltonian X σ.val)

/-- Unfolding identity for `gibbsMeasure`. -/
theorem gibbsMeasure_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    gibbsMeasure X β =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).tilted
        (fun σ ↦ β * hamiltonian X σ.val) := rfl

private theorem nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

/-- On the compact unit sphere `Metric.sphere 0 1`, `exp (β * hamiltonian X σ)` is integrable
against `uniformSphereMeasure` for `1 ≤ n`. -/
theorem integrable_exp_hamiltonian {n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    Integrable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * hamiltonian X σ.val)) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hcont : Continuous (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * hamiltonian X σ.val)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_hamiltonian X).comp continuous_subtype_val))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `partitionFun X β` is strictly positive for `1 ≤ n`. -/
theorem partitionFun_pos {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    0 < partitionFun X β := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact integral_exp_pos (integrable_exp_hamiltonian hn X β)

/-- `gibbsMeasure X β` is a probability measure for `1 ≤ n`. -/
theorem isProbabilityMeasure_gibbsMeasure {n : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    IsProbabilityMeasure (gibbsMeasure X β) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact isProbabilityMeasure_tilted (integrable_exp_hamiltonian hn X β)

end SphericalModel

/-! ### 2. Replica Overlap Distribution and RS / k-RSB / Full-RSB Classification -/

section OverlapAndRSB

/-- Two-replica overlap $\mathrm{Ov}(\sigma^{(1)}, \sigma^{(2)}) =
\langle \sigma^{(1)}, \sigma^{(2)} \rangle$. -/
def overlap {n : ℕ} (σ₁ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ⟪σ₁.val, σ₂.val⟫_ℝ

/-- Unfolding identity for `overlap`. -/
theorem overlap_def {n : ℕ} (σ₁ σ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    overlap σ₁ σ₂ = ⟪σ₁.val, σ₂.val⟫_ℝ := rfl

/-- `overlap` is continuous on the product of unit spheres. -/
@[fun_prop]
theorem continuous_overlap {n : ℕ} :
    Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ overlap p.1 p.2) := by
  unfold overlap
  fun_prop

/-- `overlap` is measurable on the product of unit spheres. -/
@[fun_prop]
theorem measurable_overlap {n : ℕ} :
    Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ overlap p.1 p.2) :=
  continuous_overlap.measurable

/-- Distribution of $\mathrm{Ov}(\sigma^{(1)}, \sigma^{(2)})$ for two independent samples
$\sigma^{(1)}, \sigma^{(2)} \sim \mu_{n,\beta}^{\mathrm{Gibbs}}$. -/
def overlapLaw {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    ProbabilityMeasure ℝ :=
  have : IsProbabilityMeasure (gibbsMeasure X β) := isProbabilityMeasure_gibbsMeasure hn X β
  ⟨((gibbsMeasure X β).prod (gibbsMeasure X β)).map (fun p ↦ overlap p.1 p.2),
    (Measure.isProbabilityMeasure_map_iff measurable_overlap.aemeasurable).2 inferInstance⟩

/-- Unfolding identity for `overlapLaw`. -/
theorem overlapLaw_def {n : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    (overlapLaw hn X β : Measure ℝ) =
      ((gibbsMeasure X β).prod (gibbsMeasure X β)).map (fun p ↦ overlap p.1 p.2) := rfl

/-- A sequence of overlap distributions `ν` is **replica symmetric** if it
converges weakly to a limit `ν₀` whose absolute-value pushforward is a single Dirac mass. -/
def IsReplicaSymmetric (ν : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ∃ (ν₀ : ProbabilityMeasure ℝ) (q₀ : ℝ),
    0 ≤ q₀ ∧ Tendsto ν atTop (𝓝 ν₀) ∧ (ν₀ : Measure ℝ).map abs = Measure.dirac q₀

/-- A sequence of overlap distributions `ν` exhibits **$k$-step replica symmetry breaking**
(`k`-RSB) if it converges weakly to a limit `ν₀` whose absolute-value
pushforward is supported on a `(k + 1)`-element finite set. -/
def IsKRSB (ν : ℕ → ProbabilityMeasure ℝ) (k : ℕ) : Prop :=
  ∃ (ν₀ : ProbabilityMeasure ℝ) (S : Finset ℝ),
    S.card = k + 1 ∧ (∀ x ∈ S, 0 ≤ x) ∧ Tendsto ν atTop (𝓝 ν₀) ∧
      ((ν₀ : Measure ℝ).map abs) (S : Set ℝ) = 1

/-- A sequence of overlap distributions `ν` exhibits **full replica symmetry breaking**
(full-RSB) if it is neither replica symmetric nor `k`-RSB for any `k : ℕ`. -/
def IsFullRSB (ν : ℕ → ProbabilityMeasure ℝ) : Prop :=
  ¬ IsReplicaSymmetric ν ∧ ∀ k : ℕ, ¬ IsKRSB ν k

/-- Any sequence of overlap distributions converging weakly to an atomless probability measure `ν₀`
is full-RSB. -/
theorem isFullRSB_of_tendsto_noAtoms {ν : ℕ → ProbabilityMeasure ℝ} {ν₀ : ProbabilityMeasure ℝ}
    (htend : Tendsto ν atTop (𝓝 ν₀)) (hatom : NullSingletonClass (ν₀ : Measure ℝ)) :
    IsFullRSB ν := by
  have hfin_zero : ∀ S : Finset ℝ, ((ν₀ : Measure ℝ).map abs) (S : Set ℝ) = 0 := by
    intro S
    rw [Measure.map_apply continuous_abs.measurable S.measurableSet]
    have hpre : abs ⁻¹' (S : Set ℝ) ⊆ (S ∪ S.image Neg.neg : Finset ℝ) := by
      intro x hx
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hx ⊢
      rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; rwa [← h1]
      · right; refine ⟨-x, ?_, neg_neg x⟩; rwa [← h1]
    exact measure_mono_null hpre ((S ∪ S.image Neg.neg).finite_toSet.measure_zero _)
  refine ⟨?_, ?_⟩
  · rintro ⟨ν₁, q₀, _, htend₁, hdir⟩
    have heq : ν₀ = ν₁ := tendsto_nhds_unique htend htend₁
    subst heq
    have h0 := hfin_zero {q₀}
    rw [hdir, Finset.coe_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton q₀)] at h0
    exact one_ne_zero h0
  · rintro k ⟨ν₁, S, _, _, htend₁, hmass⟩
    have heq : ν₀ = ν₁ := tendsto_nhds_unique htend htend₁
    subst heq
    rw [hfin_zero S] at hmass
    exact zero_ne_one hmass

end OverlapAndRSB

/-! ### 3. Standard Semicircular Law and Spectral Diagonalization -/

section SemicircleAndDiagonalization

/-- Standard semicircular probability measure $\mu_{\mathrm{sc}}$ on $[-2, 2]$. -/
def semicircleLaw : Measure ℝ := semicircleReal 0 1

/-- Unfolding identity for `semicircleLaw`. -/
theorem semicircleLaw_def : semicircleLaw = semicircleReal 0 1 := rfl

/-- `semicircleLaw` is a probability measure. -/
instance isProbabilityMeasure_semicircleLaw : IsProbabilityMeasure semicircleLaw := by
  rw [semicircleLaw_def]
  infer_instance

/-- Probability density function $f(x) = \frac{1}{2\pi}\sqrt{4 - x^2}\mathbf{1}_{|x| \le 2}$ of
the semicircular law. -/
def semicircleDensity (x : ℝ) : ℝ :=
  if |x| ≤ 2 then (1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) else 0

/-- `semicircleLaw` equals Lebesgue measure weighted by `semicircleDensity`. -/
theorem semicircleLaw_eq_withDensity :
    semicircleLaw = volume.withDensity fun x ↦ ENNReal.ofReal (semicircleDensity x) := by
  rw [semicircleLaw_def, semicircleReal_zero_one_eq_withDensity]
  congr 1
  funext x
  congr 1
  simp only [semicircleDensity, stdSemicircleDensity_def, one_div, mul_inv_rev]
  split_ifs with hx
  · ring
  · push Not at hx
    have hneg : 4 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x]
    rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]

/-- Diagonalized Hamiltonian $\frac{n}{2} \sum_{i=0}^{n-1} \lambda_i \eta_i^2$. -/
def diagHamiltonian {n : ℕ} (lam : Fin n → ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) / 2) * ∑ i, lam i * (η.ofLp i) ^ 2

/-- Unfolding identity for `diagHamiltonian`. -/
theorem diagHamiltonian_def {n : ℕ} (lam : Fin n → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    diagHamiltonian lam η = ((n : ℝ) / 2) * ∑ i, lam i * (η.ofLp i) ^ 2 := rfl

/-- `diagHamiltonian lam` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_diagHamiltonian {n : ℕ} (lam : Fin n → ℝ) :
    Continuous (diagHamiltonian lam) := by
  unfold diagHamiltonian
  fun_prop

/-- Diagonalized partition function $\int_{\mathbb{S}_{n-1}}
\exp(\frac{n\beta}{2}\sum_i \lambda_i \eta_i^2)\,d\mu_n(\eta)$ (`(i) Diagonalization`). -/
def diagPartitionFun {n : ℕ} (lam : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Real.exp (β * diagHamiltonian lam η.val) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Unfolding identity for `diagPartitionFun`. -/
theorem diagPartitionFun_def {n : ℕ} (lam : Fin n → ℝ) (β : ℝ) :
    diagPartitionFun lam β =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.exp (β * diagHamiltonian lam η.val)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := rfl

/-- Diagonalized free energy $\log Z_n^{\mathrm{diag}}(\beta)$. -/
def diagFreeEnergy {n : ℕ} (lam : Fin n → ℝ) (β : ℝ) : ℝ :=
  Real.log (diagPartitionFun lam β)

/-- Unfolding identity for `diagFreeEnergy`. -/
theorem diagFreeEnergy_def {n : ℕ} (lam : Fin n → ℝ) (β : ℝ) :
    diagFreeEnergy lam β = Real.log (diagPartitionFun lam β) := rfl

/-- Diagonalized Gibbs measure on $\mathbb{S}_{n-1}$. -/
def diagGibbsMeasure {n : ℕ} (lam : Fin n → ℝ) (β : ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).tilted
    (fun η ↦ β * diagHamiltonian lam η.val)

/-- Unfolding identity for `diagGibbsMeasure`. -/
theorem diagGibbsMeasure_def {n : ℕ} (lam : Fin n → ℝ) (β : ℝ) :
    diagGibbsMeasure lam β =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).tilted
        (fun η ↦ β * diagHamiltonian lam η.val) := rfl

/-- On the compact unit sphere, `exp (β * diagHamiltonian lam η)` is integrable for `1 ≤ n`. -/
theorem integrable_exp_diagHamiltonian {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) (β : ℝ) :
    Integrable (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * diagHamiltonian lam η.val))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have hcont : Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * diagHamiltonian lam η.val)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_diagHamiltonian lam).comp continuous_subtype_val))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `diagPartitionFun lam β` is strictly positive for `1 ≤ n`. -/
theorem diagPartitionFun_pos {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) (β : ℝ) :
    0 < diagPartitionFun lam β := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact integral_exp_pos (integrable_exp_diagHamiltonian hn lam β)

/-- `diagGibbsMeasure lam β` is a probability measure for `1 ≤ n`. -/
theorem isProbabilityMeasure_diagGibbsMeasure {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin n → ℝ) (β : ℝ) :
    IsProbabilityMeasure (diagGibbsMeasure lam β) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  exact isProbabilityMeasure_tilted (integrable_exp_diagHamiltonian hn lam β)

/-- Overlap distribution under the diagonalized Gibbs measure. -/
def diagOverlapLaw {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) (β : ℝ) : ProbabilityMeasure ℝ :=
  have : IsProbabilityMeasure (diagGibbsMeasure lam β) :=
    isProbabilityMeasure_diagGibbsMeasure hn lam β
  ⟨((diagGibbsMeasure lam β).prod (diagGibbsMeasure lam β)).map (fun p ↦ overlap p.1 p.2),
    (Measure.isProbabilityMeasure_map_iff measurable_overlap.aemeasurable).2 inferInstance⟩

/-- Unfolding identity for `diagOverlapLaw`. -/
theorem diagOverlapLaw_def {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) (β : ℝ) :
    (diagOverlapLaw hn lam β : Measure ℝ) =
      ((diagGibbsMeasure lam β).prod (diagGibbsMeasure lam β)).map (fun p ↦ overlap p.1 p.2) := rfl

/-- Spectral identity for the quadratic form of a real symmetric matrix `X` in its orthonormal
eigenbasis `hX.eigenvectorBasis` (`(i) Diagonalization`). -/
theorem hamiltonian_eq_diagHamiltonian_eigenvectorBasis {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (σ : EuclideanSpace ℝ (Fin n)) :
    hamiltonian X σ = diagHamiltonian hX.eigenvalues (hX.eigenvectorBasis.repr σ) := by
  rw [hamiltonian_def, diagHamiltonian]
  congr 1
  have hinner : dotProduct σ.ofLp (X.mulVec σ.ofLp) =
      ⟪σ, Matrix.toEuclideanLin X σ⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      Matrix.toLpLin_apply, mul_comm]
  rw [hinner, ← hX.eigenvectorBasis.sum_repr σ,
    hX.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX.eigenvectorBasis.sum_repr σ]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]

/-- Orthogonal spectral diagonalization of the partition function (`(i) Diagonalization`). -/
theorem partitionFun_eq_diagPartitionFun {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (β : ℝ) :
    partitionFun X β = diagPartitionFun hX.eigenvalues β := by
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := hX.eigenvectorBasis.repr
  let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.subtype (U.toHomeomorph) (fun σ ↦ by simp [U.norm_map])).toMeasurableEquiv
  have hmp : MeasurePreserving eS
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ⟨eS.measurable, LinearIsometryEquiv.map_uniformSphereMeasure U⟩
  rw [diagPartitionFun, ← hmp.integral_comp'
    (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * diagHamiltonian hX.eigenvalues η.val)), partitionFun_def]
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  dsimp only
  have heS : (eS σ).val = U σ.val := rfl
  rw [heS, hamiltonian_eq_diagHamiltonian_eigenvectorBasis hX σ.val]

/-- Orthogonal spectral diagonalization of the free energy (`(i) Diagonalization`). -/
theorem freeEnergy_eq_diagFreeEnergy {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (β : ℝ) :
    freeEnergy X β = diagFreeEnergy hX.eigenvalues β := by
  rw [freeEnergy_def, partitionFun_eq_diagPartitionFun hX β, diagFreeEnergy]

/-- Orthogonal spectral diagonalization of the two-replica overlap distribution
(`(i) Diagonalization`). -/
theorem overlapLaw_eq_diagOverlapLaw {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (β : ℝ) :
    overlapLaw hn X β = diagOverlapLaw hn hX.eigenvalues β := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have : IsProbabilityMeasure (gibbsMeasure X β) := isProbabilityMeasure_gibbsMeasure hn X β
  have : IsProbabilityMeasure (diagGibbsMeasure hX.eigenvalues β) :=
    isProbabilityMeasure_diagGibbsMeasure hn hX.eigenvalues β
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := hX.eigenvectorBasis.repr
  let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.subtype (U.toHomeomorph) (fun σ ↦ by simp [U.norm_map])).toMeasurableEquiv
  have hmp : MeasurePreserving eS
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ⟨eS.measurable, LinearIsometryEquiv.map_uniformSphereMeasure U⟩
  have hpot : (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      β * hamiltonian X σ.val) =
      (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        β * diagHamiltonian hX.eigenvalues η.val) ∘ eS := by
    funext σ
    have heS : (eS σ).val = U σ.val := rfl
    simp only [Function.comp_apply, heS, hamiltonian_eq_diagHamiltonian_eigenvectorBasis hX σ.val]
    rfl
  have hgibbs_map : (gibbsMeasure X β).map eS = diagGibbsMeasure hX.eigenvalues β := by
    rw [gibbsMeasure_def, diagGibbsMeasure, hpot, Measure.map_tilted _ eS.measurable (by fun_prop),
      hmp.map_eq]
  apply ProbabilityMeasure.toMeasure_injective
  rw [overlapLaw_def]
  change ((gibbsMeasure X β).prod (gibbsMeasure X β)).map (fun p ↦ overlap p.1 p.2) =
    ((diagGibbsMeasure hX.eigenvalues β).prod (diagGibbsMeasure hX.eigenvalues β)).map
      (fun p ↦ overlap p.1 p.2)
  rw [← hgibbs_map, Measure.map_prod_map (gibbsMeasure X β) (gibbsMeasure X β)
      eS.measurable eS.measurable,
    Measure.map_map measurable_overlap (eS.measurable.prodMap eS.measurable)]
  congr 1
  funext p
  simp only [Function.comp_apply, overlap_def]
  exact (U.inner_map_map p.1.val p.2.val).symm

/-- Sorted eigenvalues `λ_0 ≥ λ_1 ≥ ... ≥ λ_{n-1}` of a real symmetric `n × n` matrix, indexed
canonically by `Fin n`. -/
def sortedEigenvalues {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hX.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)

/-- The sorted eigenvalues `sortedEigenvalues hX` are antitone (`λ_0 ≥ λ_1 ≥ ... ≥ λ_{n-1}`). -/
theorem antitone_sortedEigenvalues {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) :
    Antitone (sortedEigenvalues hX) := by
  intro i j hij
  exact hX.eigenvalues₀_antitone hij

private def sortedEigenvaluesPerm {n : ℕ} : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq
      (by simp : Fintype.card (Fin (Fintype.card (Fin n))) = Fintype.card (Fin n)))

private def sortedEigenvaluesIsometry {n : ℕ} :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans
      ((LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) sortedEigenvaluesPerm).trans
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [← sortedEigenvaluesPerm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans
        ((LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) sortedEigenvaluesPerm).trans
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)) x).ofLp (sortedEigenvaluesPerm i) =
        x.ofLp i := by
      simp [LinearEquiv.piCongrLeft]
    rw [hcoord]

/-- Reindexing `diagPartitionFun` along the canonical permutation between `hX.eigenvalues` and
`sortedEigenvalues hX`. -/
theorem diagPartitionFun_eigenvalues_eq_sortedEigenvalues {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (β : ℝ) :
    diagPartitionFun hX.eigenvalues β = diagPartitionFun (sortedEigenvalues hX) β := by
  let e : Fin n ≃ Fin n := sortedEigenvaluesPerm
  let eU : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := sortedEigenvaluesIsometry
  let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.subtype (eU.toHomeomorph) (fun σ ↦ by simp [eU.norm_map])).toMeasurableEquiv
  have hmp : MeasurePreserving eS
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ⟨eS.measurable, LinearIsometryEquiv.map_uniformSphereMeasure eU⟩
  rw [diagPartitionFun, ← hmp.integral_comp'
    (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.exp (β * diagHamiltonian hX.eigenvalues η.val)), diagPartitionFun]
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  dsimp only
  congr 2
  rw [diagHamiltonian, diagHamiltonian]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (eS σ).val.ofLp (e i) = σ.val.ofLp i := by
    change (eU σ.val).ofLp (e i) = σ.val.ofLp i
    simp [eU, e, sortedEigenvaluesIsometry, LinearEquiv.piCongrLeft]
  have heig : hX.eigenvalues (e i) = sortedEigenvalues hX i := by
    change hX.eigenvalues₀ ((Fintype.equivOfCardEq (by simp)).symm (e i)) =
      hX.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)
    simp [e, sortedEigenvaluesPerm]
  rw [hcoord, heig]

/-- Orthogonal spectral diagonalization of the free energy in terms of `sortedEigenvalues hX`
(`(i) Diagonalization`). -/
theorem freeEnergy_eq_diagFreeEnergy_sortedEigenvalues {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (β : ℝ) :
    freeEnergy X β = diagFreeEnergy (sortedEigenvalues hX) β := by
  rw [freeEnergy_eq_diagFreeEnergy hX β, diagFreeEnergy,
    diagPartitionFun_eigenvalues_eq_sortedEigenvalues hX β, diagFreeEnergy]

/-- Orthogonal spectral diagonalization of the overlap distribution in terms of
`sortedEigenvalues hX` (`(i) Diagonalization`). -/
theorem overlapLaw_eq_diagOverlapLaw_sortedEigenvalues {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (β : ℝ) :
    overlapLaw hn X β = diagOverlapLaw hn (sortedEigenvalues hX) β := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have : IsProbabilityMeasure (diagGibbsMeasure hX.eigenvalues β) :=
    isProbabilityMeasure_diagGibbsMeasure hn hX.eigenvalues β
  have : IsProbabilityMeasure (diagGibbsMeasure (sortedEigenvalues hX) β) :=
    isProbabilityMeasure_diagGibbsMeasure hn (sortedEigenvalues hX) β
  let e : Fin n ≃ Fin n := sortedEigenvaluesPerm
  let eU : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := sortedEigenvaluesIsometry
  let eS : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Homeomorph.subtype (eU.toHomeomorph) (fun σ ↦ by simp [eU.norm_map])).toMeasurableEquiv
  have hmp : MeasurePreserving eS
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ⟨eS.measurable, LinearIsometryEquiv.map_uniformSphereMeasure eU⟩
  have hpot : (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      β * diagHamiltonian (sortedEigenvalues hX) σ.val) =
      (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        β * diagHamiltonian hX.eigenvalues η.val) ∘ eS := by
    funext σ
    simp only [Function.comp_apply]
    congr 1
    rw [diagHamiltonian, diagHamiltonian]
    congr 1
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (eS σ).val.ofLp (e i) = σ.val.ofLp i := by
      change (eU σ.val).ofLp (e i) = σ.val.ofLp i
      simp [eU, e, sortedEigenvaluesIsometry, LinearEquiv.piCongrLeft]
    have heig : hX.eigenvalues (e i) = sortedEigenvalues hX i := by
      change hX.eigenvalues₀ ((Fintype.equivOfCardEq (by simp)).symm (e i)) =
        hX.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)
      simp [e, sortedEigenvaluesPerm]
    rw [hcoord, heig]
  have hgibbs_map :
      (diagGibbsMeasure (sortedEigenvalues hX) β).map eS = diagGibbsMeasure hX.eigenvalues β := by
    rw [diagGibbsMeasure, diagGibbsMeasure, hpot, Measure.map_tilted _ eS.measurable (by fun_prop),
      hmp.map_eq]
  rw [overlapLaw_eq_diagOverlapLaw hn hX β]
  apply ProbabilityMeasure.toMeasure_injective
  rw [diagOverlapLaw]
  change ((diagGibbsMeasure hX.eigenvalues β).prod (diagGibbsMeasure hX.eigenvalues β)).map
      (fun p ↦ overlap p.1 p.2) =
    ((diagGibbsMeasure (sortedEigenvalues hX) β).prod
      (diagGibbsMeasure (sortedEigenvalues hX) β)).map (fun p ↦ overlap p.1 p.2)
  rw [← hgibbs_map, Measure.map_prod_map (diagGibbsMeasure (sortedEigenvalues hX) β)
      (diagGibbsMeasure (sortedEigenvalues hX) β) eS.measurable eS.measurable,
    Measure.map_map measurable_overlap (eS.measurable.prodMap eS.measurable)]
  congr 1
  funext p
  simp only [Function.comp_apply, overlap_def]
  exact eU.inner_map_map p.1.val p.2.val

end SemicircleAndDiagonalization

/-! ### 4. Two-Spike Interaction Matrix Rigidity Hypothesis and Deterministic Witness -/

section InteractionMatrixRigidity

/-- Gaussian Orthogonal Ensemble (GOE) matrix `W = n⁻¹/² (x_{i,j})` (Definition 7, lines 156–158):
`W ω` is real symmetric (`IsHermitian`), the upper-triangular scaled entries
`Real.sqrt n * W ω i j` (`i ≤ j`) are mutually independent, off-diagonal entries (`i < j`)
follow `gaussianReal 0 1`, and diagonal entries (`i = j`) follow `gaussianReal 0 2`. -/
def IsGOEMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ ω, (W ω).IsHermitian) ∧
  iIndepFun (fun (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (ω : Ω) ↦
    Real.sqrt (n : ℝ) * W ω p.1.1 p.1.2) P ∧
  ∀ i j : Fin n, i ≤ j →
    HasLaw (fun ω ↦ Real.sqrt (n : ℝ) * W ω i j)
      (gaussianReal 0 (if i = j then 2 else 1)) P

/-- Spiked random matrix `X = W + V` (Definition 9, lines 171–173): `W` is a GOE matrix under `P`
and `V` is a deterministic real symmetric matrix of rank `r`. -/
def IsSpikedMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Ω → Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ (W : Ω → Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
    IsGOEMatrix P W ∧ V.IsHermitian ∧ V.rank = r ∧ ∀ ω, X ω = W ω + V

/-- Curie–Weiss rank-1 spike perturbation `(J / n) 1 1'` (Definition 9, line 172). -/
def curieWeissSpikeMatrix (J : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ : Fin n ↦ J / (n : ℝ)

/-- Decreasing `K`-quantile grid `2 ≥ lamTilde 0 ≥ ... ≥ lamTilde K = -2` of the standard
semicircular law `semicircleLaw`, where the `i`-th interval
`Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc)` carries semicircular probability `1 / K`. -/
def IsSemicircleQuantileGrid (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) : Prop :=
  0 < K ∧ Antitone lamTilde ∧ lamTilde 0 ≤ 2 ∧ lamTilde (Fin.last K) = -2 ∧
    ∀ i : Fin K, semicircleLaw.real (Set.Ioc (lamTilde i.succ) (lamTilde i.castSucc)) =
      1 / (K : ℝ)

/-- Interaction matrix spectral condition:
for `n ≥ 2`, `X n` is real symmetric (`IsHermitian`), its sorted eigenvalues `sortedEigenvalues hX`
satisfy `λ₀ = J + J⁻¹` and `λ₁ = J + J⁻¹ - c / n`, and for every `ε > 0` and target grid
resolution `K₀ : ℕ` there is a `K`-quantile grid (`K₀ ≤ K`) of `semicircleLaw` approximating all
bulk eigenvalues `λ_{r + 2}` (`0 ≤ r < n - 2`) within `ε` for all sufficiently large `n`. -/
def HasTwoSpikeSemicircleRigidity (X : ∀ n, Matrix (Fin n) (Fin n) ℝ) (J c : ℝ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → (X n).IsHermitian) ∧
  (∀ (n : ℕ) (hn : 2 ≤ n) (hX : (X n).IsHermitian),
    sortedEigenvalues hX ⟨0, by omega⟩ = J + J⁻¹ ∧
    sortedEigenvalues hX ⟨1, by omega⟩ = J + J⁻¹ - c / (n : ℝ)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ K₀ : ℕ,
    ∃ (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) (hgrid : IsSemicircleQuantileGrid K lamTilde),
      K₀ ≤ K ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (hn : K + 2 ≤ n) (hX : (X n).IsHermitian) (r : Fin (n - 2)),
          |sortedEigenvalues hX ⟨r.val + 2, by omega⟩ -
            lamTilde (spikeBlockAssign n K hgrid.1 r).castSucc| ≤ ε

/-- Explicit `K`-quantile grid `i ↦ semicircleQuantile (1 - i / K)` (with endpoint `2` at `0` and
`-2` at `K`) satisfying `IsSemicircleQuantileGrid K` for every `0 < K`. -/
def stdSemicircleQuantileGrid (K : ℕ) (i : Fin (K + 1)) : ℝ :=
  if i = 0 then 2 else if i = Fin.last K then -2
  else semicircleQuantile (((K - i.val : ℕ) : ℝ) / (K : ℝ))

private theorem stdSemicircleQuantileGrid_mem_Icc {K : ℕ} (hK : 0 < K) (i : Fin (K + 1)) :
    stdSemicircleQuantileGrid K i ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold stdSemicircleQuantileGrid
  split_ifs with h0 hlast
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
    have hi_lt : i.val < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h ↦ hlast (Fin.ext h))
    have hu : (((K - i.val : ℕ) : ℝ) / (K : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hK), ?_⟩
      rw [div_lt_one (Nat.cast_pos.mpr hK)]
      exact Nat.cast_lt.mpr (by omega)
    exact Set.Ioo_subset_Icc_self (semicircleQuantile_mem_Ioo hu)

private theorem cdf_stdSemicircleQuantileGrid_eq {K : ℕ} (hK : 0 < K) (i : Fin (K + 1)) :
    cdf semicircleLaw (stdSemicircleQuantileGrid K i) =
      ((K - i.val : ℕ) : ℝ) / (K : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [semicircleLaw_def]
  unfold stdSemicircleQuantileGrid
  split_ifs with h0 hlast
  · subst h0
    simp [div_self hKne]
  · subst hlast
    simp
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
    have hi_lt : i.val < K := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h ↦ hlast (Fin.ext h))
    have hu : (((K - i.val : ℕ) : ℝ) / (K : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hK), ?_⟩
      rw [div_lt_one (Nat.cast_pos.mpr hK)]
      exact Nat.cast_lt.mpr (by omega)
    exact cdf_semicircleQuantile hu

/-- `stdSemicircleQuantileGrid K` is a valid `K`-quantile grid of `semicircleLaw` for every
`0 < K`. -/
theorem isSemicircleQuantileGrid_stdSemicircleQuantileGrid {K : ℕ} (hK : 0 < K) :
    IsSemicircleQuantileGrid K (stdSemicircleQuantileGrid K) := by
  have hanti : Antitone (stdSemicircleQuantileGrid K) := by
    intro i j hij
    by_cases h_eq : i = j
    · subst h_eq; exact le_rfl
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (Fin.val_ne_of_ne h_eq)
      have hi_mem := stdSemicircleQuantileGrid_mem_Icc hK i
      have hj_mem := stdSemicircleQuantileGrid_mem_Icc hK j
      by_contra hnot
      push Not at hnot
      have hcdf_lt : cdf (semicircleReal 0 1) (stdSemicircleQuantileGrid K i) <
          cdf (semicircleReal 0 1) (stdSemicircleQuantileGrid K j) :=
        strictMonoOn_cdf_semicircleReal_zero_one hi_mem hj_mem hnot
      rw [← semicircleLaw_def, cdf_stdSemicircleQuantileGrid_eq hK i,
        cdf_stdSemicircleQuantileGrid_eq hK j,
        div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hK)] at hcdf_lt
      have hnat : K - j.val ≤ K - i.val := by omega
      have hcast : ((K - j.val : ℕ) : ℝ) ≤ ((K - i.val : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      linarith
  refine ⟨hK, hanti, ?_, ?_, fun i ↦ ?_⟩
  · simp [stdSemicircleQuantileGrid]
  · simp [stdSemicircleQuantileGrid, Fin.last, hK.ne']
  · have hle : stdSemicircleQuantileGrid K i.succ ≤ stdSemicircleQuantileGrid K i.castSucc :=
      hanti (Fin.castSucc_le_succ i)
    rw [Measure.real, ← measure_cdf semicircleLaw, (cdf semicircleLaw).measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf semicircleLaw).mono hle)),
      cdf_stdSemicircleQuantileGrid_eq hK i.castSucc,
      cdf_stdSemicircleQuantileGrid_eq hK i.succ]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hsub : ((K - i.val : ℕ) : ℝ) - ((K - (i.val + 1) : ℕ) : ℝ) = 1 := by
      have hi : i.val + 1 ≤ K := i.isLt
      have hnat : (K - i.val) = (K - (i.val + 1)) + 1 := by omega
      have hcast : ((K - i.val : ℕ) : ℝ) = ((K - (i.val + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    rw [← sub_div, hsub]

private theorem sub_sq_le_sixteen_pi_mul_semicircleLaw {a b : ℝ}
    (ha : -2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (b - a) ^ 2 ≤ 16 * Real.pi * semicircleLaw.real (Set.Ioc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let a' : ℝ := a + (b - a) / 4
  let b' : ℝ := b - (b - a) / 4
  have hab' : a' < b' := by dsimp [a', b']; linarith
  have hsub_set : Set.Ioc a' b' ⊆ Set.Ioc a b := fun x hx ↦
    ⟨by dsimp [a'] at hx; linarith [hx.1], by dsimp [b'] at hx; linarith [hx.2]⟩
  have hmono_meas : semicircleLaw.real (Set.Ioc a' b') ≤ semicircleLaw.real (Set.Ioc a b) :=
    measureReal_mono hsub_set
  have hdens_lo : ∀ x ∈ Set.Ioc a' b', (b - a) / (8 * Real.pi) ≤ semicircleDensity x := by
    intro x hx
    have hx_abs : |x| ≤ 2 := abs_le.mpr
      ⟨by dsimp [a'] at hx; linarith [hx.1], by dsimp [b'] at hx; linarith [hx.2]⟩
    unfold semicircleDensity
    rw [ite_eq_left hx_abs]
    have h1 : (b - a) / 4 ≤ 2 - x := by dsimp [b'] at hx; linarith [hx.2]
    have h2 : (b - a) / 4 ≤ 2 + x := by dsimp [a'] at hx; linarith [hx.1]
    have h4 : ((b - a) / 4) ^ 2 ≤ 4 - x ^ 2 := by
      have hmul : ((b - a) / 4) * ((b - a) / 4) ≤ (2 - x) * (2 + x) :=
        mul_le_mul h1 h2 (by positivity) (by linarith [hx.2, hb])
      linarith [show (2 - x) * (2 + x) = 4 - x ^ 2 by ring]
    have hsqrt : (b - a) / 4 ≤ Real.sqrt (4 - x ^ 2) := by
      calc (b - a) / 4 = Real.sqrt (((b - a) / 4) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (4 - x ^ 2) := Real.sqrt_le_sqrt h4
    calc (b - a) / (8 * Real.pi) = (1 / (2 * Real.pi)) * ((b - a) / 4) := by ring
      _ ≤ (1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hdens_int : IntegrableOn semicircleDensity (Set.Ioc a' b') := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · unfold semicircleDensity
      exact (Measurable.ite (measurableSet_Iic.preimage measurable_norm) (by fun_prop)
        measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold semicircleDensity; split_ifs <;> positivity)]
      unfold semicircleDensity
      split_ifs with hx
      · have hsq : Real.sqrt (4 - x ^ 2) ≤ 2 := by
          calc Real.sqrt (4 - x ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        calc (1 / (2 * Real.pi)) * Real.sqrt (4 - x ^ 2)
            ≤ (1 / (2 * Real.pi)) * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 2 / (2 * Real.pi) := one_div_mul_eq_div _ _
          _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.two_le_pi])
      · norm_num
  have hint_eq : semicircleLaw.real (Set.Ioc a' b') =
      ∫ x in Set.Ioc a' b', semicircleDensity x := by
    rw [Measure.real, semicircleLaw_eq_withDensity,
      withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hdens_int
        (ae_of_all _ fun x ↦ by unfold semicircleDensity; split_ifs <;> positivity)]
    exact ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ by
      unfold semicircleDensity; split_ifs <;> positivity)
  have h_int_lo := setIntegral_mono_on
    (integrableOn_const (C := (b - a) / (8 * Real.pi)) (hs := measure_Ioc_lt_top.ne))
    hdens_int measurableSet_Ioc hdens_lo
  rw [setIntegral_const, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab'.le), smul_eq_mul, ← hint_eq] at h_int_lo
  have hlen : b' - a' = (b - a) / 2 := by dsimp [a', b']; ring
  rw [hlen] at h_int_lo
  have hprod : (b - a) ^ 2 ≤ 16 * Real.pi * semicircleLaw.real (Set.Ioc a' b') := by
    have hmul := mul_le_mul_of_nonneg_left h_int_lo (by positivity : 0 ≤ 16 * Real.pi)
    have hid : 16 * Real.pi * ((b - a) / 2 * ((b - a) / (8 * Real.pi))) = (b - a) ^ 2 := by
      field_simp [Real.pi_pos.ne']
      ring
    linarith
  exact hprod.trans (mul_le_mul_of_nonneg_left hmono_meas (by positivity))

/-- Explicit diagonal eigenvalue profile with two outlier eigenvalues `J + J⁻¹`,
`J + J⁻¹ - c / n` and `n - 2` semicircular quantile bulk eigenvalues. -/
def twoSpikeQuantileEigenvalues (J c : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  if i.val = 0 then J + J⁻¹
  else if i.val = 1 then J + J⁻¹ - c / (n : ℝ)
  else if J + J⁻¹ - c / (n : ℝ) < 2 then J + J⁻¹ - c / (n : ℝ) - (i.val : ℝ)
  else stdSemicircleQuantileGrid (n - 2) ⟨i.val - 2, by omega⟩

/-- Explicit deterministic diagonal interaction matrix sequence witnessing
`HasTwoSpikeSemicircleRigidity`. -/
def twoSpikeQuantileMatrix (J c : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (twoSpikeQuantileEigenvalues J c n)

private theorem antitone_twoSpikeQuantileEigenvalues {J c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    Antitone (twoSpikeQuantileEigenvalues J c n) := by
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  have hc_div : 0 ≤ c / (n : ℝ) := div_nonneg hc (Nat.cast_nonneg n)
  have h_one_le_zero : J + J⁻¹ - c / (n : ℝ) ≤ J + J⁻¹ := by linarith
  have h_bulk_le_one : ∀ (k : ℕ) (hk : 2 ≤ k) (hk_lt : k < n),
      twoSpikeQuantileEigenvalues J c n ⟨k, hk_lt⟩ ≤ J + J⁻¹ - c / (n : ℝ) := by
    intro k hk hk_lt
    unfold twoSpikeQuantileEigenvalues
    simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceIte]
    split_ifs with hlt
    · have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    · have hmem := stdSemicircleQuantileGrid_mem_Icc (by omega : 0 < n - 2)
        ⟨k - 2, by omega⟩
      have h2 : 2 ≤ J + J⁻¹ - c / (n : ℝ) := not_lt.mp hlt
      linarith [hmem.2]
  rcases i with ⟨_ | _ | i', hi⟩ <;> rcases j with ⟨_ | _ | j', hj⟩
  · simp [twoSpikeQuantileEigenvalues]
  · simp [twoSpikeQuantileEigenvalues, h_one_le_zero]
  · exact (h_bulk_le_one (j' + 2) (by omega) hj).trans h_one_le_zero
  · dsimp only at hij_val; omega
  · simp [twoSpikeQuantileEigenvalues]
  · exact h_bulk_le_one (j' + 2) (by omega) hj
  · dsimp only at hij_val; omega
  · dsimp only at hij_val; omega
  · dsimp only at hij_val
    unfold twoSpikeQuantileEigenvalues
    simp only [show i' + 2 ≠ 0 by omega, show i' + 2 ≠ 1 by omega,
      show j' + 2 ≠ 0 by omega, show j' + 2 ≠ 1 by omega, ↓reduceIte]
    split_ifs with hlt
    · have hle : ((i' + 2 : ℕ) : ℝ) ≤ ((j' + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hij_val
      linarith
    · exact (isSemicircleQuantileGrid_stdSemicircleQuantileGrid (by omega : 0 < n - 2)).2.1
        (Fin.mk_le_mk.mpr (by omega))

private theorem sortedEigenvalues_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d) :
    sortedEigenvalues (Matrix.isHermitian_diagonal d) = d := by
  let w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.basisFun (Fin n) ℝ
  have hw : ∀ i : Fin n,
      Matrix.toEuclideanLin (Matrix.diagonal d) (w i) = (d i : ℝ) • w i := by
    intro i
    ext j
    simp [w, Matrix.toLpLin_apply]
  have hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_diagonal d)
  have heig₀ := hSym.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin w hd hw
  funext i
  have hcongr : sortedEigenvalues (Matrix.isHermitian_diagonal d) i =
      hSym.eigenvalues finrank_euclideanSpace_fin i := by
    unfold sortedEigenvalues Matrix.IsHermitian.eigenvalues₀
    rw [LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner,
      LinearMap.IsSymmetric.eigenvalues_eq_iSup_iInf_re_inner]
    rfl
  rw [hcongr]
  exact congr_fun heig₀ i

/-- For every `J > 1` and `0 ≤ c`, `twoSpikeQuantileMatrix J c` satisfies
`HasTwoSpikeSemicircleRigidity`. -/
theorem hasTwoSpikeSemicircleRigidity_twoSpikeQuantileMatrix {J c : ℝ} (hJ : 1 < J) (hc : 0 ≤ c) :
    HasTwoSpikeSemicircleRigidity (twoSpikeQuantileMatrix J c) J c := by
  have heig : ∀ n : ℕ, (hX : (twoSpikeQuantileMatrix J c n).IsHermitian) →
      sortedEigenvalues hX = twoSpikeQuantileEigenvalues J c n := by
    intro n hX
    have hdiag : (twoSpikeQuantileMatrix J c n).IsHermitian :=
      Matrix.isHermitian_diagonal (twoSpikeQuantileEigenvalues J c n)
    have hsub : hX = hdiag := Subsingleton.elim _ _
    rw [hsub]
    exact sortedEigenvalues_diagonal_of_antitone (antitone_twoSpikeQuantileEigenvalues hc n)
  refine ⟨fun n _ ↦ Matrix.isHermitian_diagonal _, fun n hn hX ↦ ?_, fun ε hε K₀ ↦ ?_⟩
  · rw [heig n hX]
    refine ⟨?_, ?_⟩
    · simp [twoSpikeQuantileEigenvalues]
    · simp [twoSpikeQuantileEigenvalues]
  · obtain ⟨K, hK_gt⟩ := exists_nat_gt (max (16 * Real.pi / ε ^ 2) (K₀ : ℝ))
    have hK_gt1 : 16 * Real.pi / ε ^ 2 < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK_gt
    have hK₀_le : K₀ ≤ K := Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_right _ _) hK_gt))
    have hK : 0 < K := by
      by_contra h0
      push Not at h0
      have h0' : K = 0 := Nat.eq_zero_of_le_zero h0
      subst h0'
      have : (0 : ℝ) < 16 * Real.pi / ε ^ 2 := by positivity
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hgridK := isSemicircleQuantileGrid_stdSemicircleQuantileGrid hK
    have hmesh : ∀ i : Fin K,
        stdSemicircleQuantileGrid K i.castSucc - stdSemicircleQuantileGrid K i.succ ≤ ε := by
      intro i
      have hmem1 := stdSemicircleQuantileGrid_mem_Icc hK i.succ
      have hmem2 := stdSemicircleQuantileGrid_mem_Icc hK i.castSucc
      have hle : stdSemicircleQuantileGrid K i.succ ≤ stdSemicircleQuantileGrid K i.castSucc :=
        hgridK.2.1 (Fin.castSucc_le_succ i)
      have hsq := sub_sq_le_sixteen_pi_mul_semicircleLaw hmem1.1 hle hmem2.2
      rw [hgridK.2.2.2.2 i] at hsq
      have hsq_le : (stdSemicircleQuantileGrid K i.castSucc -
          stdSemicircleQuantileGrid K i.succ) ^ 2 ≤ ε ^ 2 := by
        have h1 : 16 * Real.pi * (1 / (K : ℝ)) ≤ ε ^ 2 := by
          have h2 : 16 * Real.pi < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hK_gt1
          rw [mul_one_div, div_le_iff₀ hK_pos]
          linarith
        linarith
      nlinarith [sub_nonneg.mpr hle]
    refine ⟨K, stdSemicircleQuantileGrid K, hgridK, hK₀_le, ?_⟩
    have hJ_gt2 : 2 < J + J⁻¹ := by
      have hJ0 : 0 < J := zero_lt_one.trans hJ
      have hid : J + J⁻¹ - 2 = (J - 1) ^ 2 / J := by field_simp [hJ0.ne']; ring
      have hpos : 0 < (J - 1) ^ 2 / J := div_pos (sq_pos_of_pos (sub_pos.mpr hJ)) hJ0
      linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (c / (J + J⁻¹ - 2))
    rw [eventually_atTop]
    refine ⟨max N₀ (K + 2), fun n hn_ge hn hX r ↦ ?_⟩
    rw [heig n hX]
    have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hspike_ge2 : 2 ≤ J + J⁻¹ - c / (n : ℝ) := by
      have hcn : c / (n : ℝ) ≤ J + J⁻¹ - 2 := by
        rw [div_le_iff₀ hn_pos]
        have h1 : c < (N₀ : ℝ) * (J + J⁻¹ - 2) := (div_lt_iff₀ (sub_pos.mpr hJ_gt2)).mp hN₀
        have h2 : (J + J⁻¹ - 2) * (N₀ : ℝ) ≤ (J + J⁻¹ - 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn_N₀) (sub_nonneg.mpr hJ_gt2.le)
        linarith
      linarith
    have hval_eq : twoSpikeQuantileEigenvalues J c n ⟨r.val + 2, by omega⟩ =
        stdSemicircleQuantileGrid (n - 2) ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ := by
      unfold twoSpikeQuantileEigenvalues
      simp [not_lt.mpr hspike_ge2]
    rw [hval_eq]
    let k : Fin K := spikeBlockAssign n K hK r
    have h_upper : stdSemicircleQuantileGrid (n - 2) ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ ≤
        stdSemicircleQuantileGrid K k.castSucc := by
      have hm_pos : 0 < n - 2 := by omega
      have hdiv : (k.val : ℝ) / (K : ℝ) ≤ (r.val : ℝ) / ((n - 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hK_pos (Nat.cast_pos.mpr hm_pos)]
        exact_mod_cast Nat.div_mul_le_self (r.val * K) (n - 2)
      have hmem1 := stdSemicircleQuantileGrid_mem_Icc (by omega : 0 < n - 2)
        ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
      have hmem2 := stdSemicircleQuantileGrid_mem_Icc hK k.castSucc
      by_contra hnot
      push Not at hnot
      have hcdf_lt : cdf (semicircleReal 0 1) (stdSemicircleQuantileGrid K k.castSucc) <
          cdf (semicircleReal 0 1) (stdSemicircleQuantileGrid (n - 2)
            ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) :=
        strictMonoOn_cdf_semicircleReal_zero_one hmem2 hmem1 hnot
      rw [← semicircleLaw_def, cdf_stdSemicircleQuantileGrid_eq hK k.castSucc,
        cdf_stdSemicircleQuantileGrid_eq (by omega : 0 < n - 2)
          ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩] at hcdf_lt
      simp only [Fin.val_castSucc] at hcdf_lt
      have hsubK : ((K - k.val : ℕ) : ℝ) = (K : ℝ) - (k.val : ℝ) := Nat.cast_sub (by omega)
      have hsubM : (((n - 2) - r.val : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) - (r.val : ℝ) :=
        Nat.cast_sub r.isLt.le
      rw [hsubK, hsubM, sub_div, sub_div, div_self hK_pos.ne',
        div_self (Nat.cast_ne_zero.mpr hm_pos.ne')] at hcdf_lt
      linarith
    have h_lower : stdSemicircleQuantileGrid K k.succ ≤
        stdSemicircleQuantileGrid (n - 2) ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ := by
      have hm_pos : 0 < n - 2 := by omega
      have hdiv : (r.val : ℝ) / ((n - 2 : ℕ) : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (K : ℝ) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm_pos) hK_pos]
        have hlt_nat : r.val * K < (k.val + 1) * (n - 2) := by
          have := Nat.lt_mul_div_succ (r.val * K) hm_pos
          have hcomm : (n - 2) * (k.val + 1) = (k.val + 1) * (n - 2) := by ring
          dsimp [k] at hcomm ⊢
          rw [spikeBlockAssign_def] at hcomm ⊢
          rw [hcomm] at this
          exact this
        exact_mod_cast hlt_nat.le
      have hmem1 := stdSemicircleQuantileGrid_mem_Icc (by omega : 0 < n - 2)
        ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
      have hmem2 := stdSemicircleQuantileGrid_mem_Icc hK k.succ
      by_contra hnot
      push Not at hnot
      have hcdf_lt : cdf (semicircleReal 0 1) (stdSemicircleQuantileGrid (n - 2)
            ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) <
          cdf (semicircleReal 0 1) (stdSemicircleQuantileGrid K k.succ) :=
        strictMonoOn_cdf_semicircleReal_zero_one hmem1 hmem2 hnot
      rw [← semicircleLaw_def, cdf_stdSemicircleQuantileGrid_eq hK k.succ,
        cdf_stdSemicircleQuantileGrid_eq (by omega : 0 < n - 2)
          ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩] at hcdf_lt
      simp only [Fin.val_succ] at hcdf_lt
      have hsubK : ((K - (k.val + 1) : ℕ) : ℝ) = (K : ℝ) - ((k.val + 1 : ℕ) : ℝ) :=
        Nat.cast_sub k.isLt
      have hsubM : (((n - 2) - r.val : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) - (r.val : ℝ) :=
        Nat.cast_sub r.isLt.le
      rw [hsubK, hsubM, sub_div, sub_div, div_self hK_pos.ne',
        div_self (Nat.cast_ne_zero.mpr hm_pos.ne')] at hcdf_lt
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr h_upper), neg_sub]
    linarith [hmesh k]

end InteractionMatrixRigidity

end Papers.arxiv_2511_18439
