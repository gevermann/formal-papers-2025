module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jocelyn Nembé, "Spectral Equivariance and
   Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal
   Polynomial and Kernel Estimation", arXiv:2512.13073 (v1), https://arxiv.org/abs/2512.13073.
   Original paper copyright (c) 2025 Jocelyn Nembé, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MetricFano
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import Papers.arxiv_2512_13073.AsymptoticsAndConvergence

import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Spectral Ellipsoids and Fano Minimax Lower Bound

This module formalizes the spectral smoothness ellipsoids (Section 10.1) and the constructive
Gilbert–Varshamov packing and Fano minimax lower bound (Appendix A.2) of Jocelyn Nembé,
*Spectral Equivariance and Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified
Framework for Orthogonal Polynomial and Kernel Estimation* (`arXiv:2512.13073v1`):

1. **Spectral Smoothness Ellipsoids (`\label{sec:minimax}`, Section 10.1)**:
   - Base spectral smoothness ellipsoids `spectralEllipsoid` ($\mathcal{F}_t(R)$) and transported
     ellipsoids `twinSpectralEllipsoid` ($\mathcal{F}_t^{(g)}(R) = U_g(\mathcal{F}_t(R))$).
   - Probability-density spectral ellipsoids `spectralDensityEllipsoid` ($\mathcal{F}_t^+(R)$) and
     transported density ellipsoids `twinSpectralDensityEllipsoid` ($\mathcal{F}_t^{+,(g)}(R)$).
   - Squared-$L^2(\mu)$ minimax risk functional `twinMinimaxRisk`.
2. **Constructive Gilbert–Varshamov Packing & Fano Bound (`\label{lem:fano}`, Appendix A.2)**:
   - Constructive binary hypercube code of cardinality $\ge 2^{8 m}$ in $\{0, 1\}^{16 m}$ with
     pairwise Hamming separation $\ge m + 1$, combined with
     `ProbabilityTheory.fano_fin_anchor_pseudoMetric_max_risk_ge` and product KL
     tensorization (`InformationTheory.toReal_klDiv_pi_fin_const`) to prove
     `fano_spectralEllipsoid_minimax_risk_ge`.

## Main declarations

* `Papers.«arxiv-2512.13073».spectralEllipsoid`,
  `Papers.«arxiv-2512.13073».twinSpectralEllipsoid`,
  `Papers.«arxiv-2512.13073».spectralDensityEllipsoid`,
  `Papers.«arxiv-2512.13073».twinSpectralDensityEllipsoid`,
  `Papers.«arxiv-2512.13073».twinMinimaxRisk`,
  `Papers.«arxiv-2512.13073».fano_spectralEllipsoid_minimax_risk_ge`.

## Source correspondence

* `\label{sec:minimax}` (Section 10.1, spectral ellipsoids and minimax risk):
  `spectralEllipsoid`, `twinSpectralEllipsoid`, `spectralDensityEllipsoid`,
  `twinSpectralDensityEllipsoid`, `twinMinimaxRisk`.
* `\label{lem:fano}` (Appendix A.2, Fano lower bound): `fano_spectralEllipsoid_minimax_risk_ge`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Set Submodule
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2512_13073

/-! ### Section 1: Spectral Ellipsoids and Minimax Risk (`\label{sec:minimax}`) -/

section MinimaxEllipsoids

/-- **Base spectral ellipsoid $\mathcal{F}_t(R)$ (`\label{sec:minimax}`, Section 10.1)**:
the set of $f \in L^2(\mu)$ whose Fourier coefficients satisfy
$\sum'_{k \ge 0} \langle P_k, f\rangle^2 \lambda_k^{-t} \le R^2$. -/
def spectralEllipsoid {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) : Set (Lp ℝ 2 μ) :=
  {f : Lp ℝ 2 μ | Summable (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)) ∧
    ∑' k : ℕ, ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t) ≤ R ^ 2}

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».spectralEllipsoid`. -/
theorem spectralEllipsoid_def {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) :
    spectralEllipsoid P lam t R =
      {f : Lp ℝ 2 μ | Summable (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)) ∧
        ∑' k : ℕ, ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t) ≤ R ^ 2} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2512.13073».spectralEllipsoid`. -/
@[simp, grind =]
theorem mem_spectralEllipsoid_iff {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) (f : Lp ℝ 2 μ) :
    f ∈ spectralEllipsoid P lam t R ↔
      Summable (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)) ∧
        ∑' k : ℕ, ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t) ≤ R ^ 2 :=
  Iff.rfl

/-- **Transported spectral ellipsoid $\mathcal{F}_t^{(g)}(R) = U_g(\mathcal{F}_t(R))$
(`\label{sec:minimax}`, Section 10.1)**. -/
def twinSpectralEllipsoid {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) (g : G) : Set (Lp ℝ 2 μ) :=
  (twinTransportOp μ g) '' spectralEllipsoid P lam t R

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».twinSpectralEllipsoid`. -/
theorem twinSpectralEllipsoid_def {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) (g : G) :
    twinSpectralEllipsoid P lam t R g =
      (twinTransportOp μ g) '' spectralEllipsoid P lam t R :=
  rfl

/-- **Probability-density spectral ellipsoid $\mathcal{F}_t^+(R)$ (`\label{sec:minimax}`,
Section 10.1)**: the subset of $f \in \mathcal{F}_t(R)$ admitting a measurable non-negative
probability density representative $g \ge 0$ with $\int g \, d\mu = 1$. -/
def spectralDensityEllipsoid {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) : Set (Lp ℝ 2 μ) :=
  {f ∈ spectralEllipsoid P lam t R |
    ∃ g : E → ℝ, Measurable g ∧ (∀ y : E, 0 ≤ g y) ∧ (∫ y, g y ∂μ = 1) ∧
      (f : E → ℝ) =ᵐ[μ] g}

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».spectralDensityEllipsoid`. -/
theorem spectralDensityEllipsoid_def {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) :
    spectralDensityEllipsoid P lam t R =
      {f ∈ spectralEllipsoid P lam t R |
        ∃ g : E → ℝ, Measurable g ∧ (∀ y : E, 0 ≤ g y) ∧ (∫ y, g y ∂μ = 1) ∧
          (f : E → ℝ) =ᵐ[μ] g} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2512.13073».spectralDensityEllipsoid`. -/
@[simp, grind =]
theorem mem_spectralDensityEllipsoid_iff {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) (f : Lp ℝ 2 μ) :
    f ∈ spectralDensityEllipsoid P lam t R ↔
      f ∈ spectralEllipsoid P lam t R ∧
        ∃ g : E → ℝ, Measurable g ∧ (∀ y : E, 0 ≤ g y) ∧ (∫ y, g y ∂μ = 1) ∧
          (f : E → ℝ) =ᵐ[μ] g :=
  Iff.rfl

/-- **Transported probability-density spectral ellipsoid
$\mathcal{F}_t^{+,(g)}(R) = U_g(\mathcal{F}_t^+(R))$ (`\label{sec:minimax}`, Section 10.1)**. -/
def twinSpectralDensityEllipsoid {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t R : ℝ) (g : G) : Set (Lp ℝ 2 μ) :=
  (twinTransportOp μ g) '' spectralDensityEllipsoid P lam t R

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».twinSpectralDensityEllipsoid`. -/
theorem twinSpectralDensityEllipsoid_def {G E : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ)
    (t R : ℝ) (g : G) :
    twinSpectralDensityEllipsoid P lam t R g =
      (twinTransportOp μ g) '' spectralDensityEllipsoid P lam t R :=
  rfl

/-- **Squared-$L^2(\mu)$ minimax risk over a function class $\mathcal{F} \subseteq L^2(\mu)$**
against observation laws `(ν f)_{f ∈ 𝓕}` on sample space `𝒳` and square-integrable Borel-measurable
estimators `est : 𝒳 → Lp ℝ 2 μ`. -/
def twinMinimaxRisk {𝒳 E : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E] {μ : Measure E}
    (𝓕 : Set (Lp ℝ 2 μ)) (ν : Lp ℝ 2 μ → Measure 𝒳) : ℝ :=
  let mLp : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  sInf {M : ℝ | ∃ (est : 𝒳 → Lp ℝ 2 μ), @Measurable 𝒳 (Lp ℝ 2 μ) _ mLp est ∧
    (∀ f ∈ 𝓕, MemLp (fun x ↦ est x - f) 2 (ν f)) ∧
    BddAbove (Set.range fun f : 𝓕 ↦ ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)) ∧
    M = ⨆ f : 𝓕, ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)}

/-- Definitional unfolding of `Papers.«arxiv-2512.13073».twinMinimaxRisk`. -/
theorem twinMinimaxRisk_def {𝒳 E : Type*} [MeasurableSpace 𝒳] [MeasurableSpace E]
    {μ : Measure E} (𝓕 : Set (Lp ℝ 2 μ)) (ν : Lp ℝ 2 μ → Measure 𝒳) :
    twinMinimaxRisk 𝓕 ν =
      let mLp : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
      sInf {M : ℝ | ∃ (est : 𝒳 → Lp ℝ 2 μ), @Measurable 𝒳 (Lp ℝ 2 μ) _ mLp est ∧
        (∀ f ∈ 𝓕, MemLp (fun x ↦ est x - f) 2 (ν f)) ∧
        BddAbove (Set.range fun f : 𝓕 ↦ ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)) ∧
        M = ⨆ f : 𝓕, ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)} :=
  rfl

end MinimaxEllipsoids

/-! ### Section 2: Gilbert–Varshamov Packing and Fano Lower Bound (`\label{lem:fano}`) -/

section GilbertVarshamovPacking

private def hammingDist (M : ℕ) (u v : Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin M ↦ u i ≠ v i).card

private lemma hammingDist_symm (M : ℕ) (u v : Fin M → Bool) :
    hammingDist M u v = hammingDist M v u := by
  simp only [hammingDist, ne_comm]

private def hammingBall (M : ℕ) (u : Fin M → Bool) (r : ℕ) : Finset (Fin M → Bool) :=
  Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist M u v ≤ r

private lemma card_hammingBall_eq (M : ℕ) (u : Fin M → Bool) (r : ℕ) :
    (hammingBall M u r).card = ∑ d ∈ Finset.range (r + 1), M.choose d := by
  classical
  let e : (Fin M → Bool) ≃ Finset (Fin M) :=
    { toFun := fun v ↦ Finset.univ.filter fun i : Fin M ↦ v i ≠ u i
      invFun := fun s i ↦ if i ∈ s then !(u i) else u i
      left_inv := fun v ↦ funext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        cases h1 : v i <;> cases h2 : u i <;> simp_all
      right_inv := fun s ↦ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        split_ifs with hi <;> cases u i <;> simp [hi] }
  let target : Finset (Finset (Fin M)) :=
    (Finset.range (r + 1)).biUnion fun d ↦ (Finset.univ : Finset (Fin M)).powersetCard d
  have hmap : (hammingBall M u r).map e.toEmbedding = target := by
    ext s
    rw [Finset.mem_map, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : (Finset.univ.filter fun i : Fin M ↦ u i ≠ v i).card ≤ r :=
        (Finset.mem_filter.mp hv).2
      refine ⟨(Finset.univ.filter fun i : Fin M ↦ v i ≠ u i).card,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa only [ne_comm] using hv')),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · rintro ⟨d, hd, hs⟩
      obtain ⟨_, hcard_s⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      have hcard : (e (e.symm s)).card = s.card := congrArg Finset.card (e.apply_symm_apply s)
      dsimp only [e, Equiv.coe_fn_mk] at hcard
      have hsymm : (Finset.univ.filter fun i : Fin M ↦ u i ≠ e.symm s i).card =
          (Finset.univ.filter fun i : Fin M ↦ e.symm s i ≠ u i).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
      change (Finset.univ.filter fun i : Fin M ↦ u i ≠ e.symm s i).card ≤ r
      rw [hsymm, hcard, hcard_s]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hcard1 : (hammingBall M u r).card = target.card := by
    rw [← hmap, Finset.card_map]
  rw [hcard1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [Finset.card_powersetCard]
  · intro d₁ _ d₂ _ hne
    exact Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
      hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)

private lemma choose_sixteen_mul_le (m : ℕ) : (16 * m).choose m ≤ 64 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : (16 * (k + 1)).choose (k + 1) ≤ 64 * (16 * k).choose k := by
      have h1 : ∀ r : ℕ,
          ((16 * k + r + 1).choose k) * (15 * k + r + 1) =
            (16 * k + r + 1) * ((16 * k + r).choose k) := fun r ↦ by
        rcases k with _ | k'
        · simp
        · have hpascal := Nat.choose_succ_succ (16 * (k' + 1) + r) k'
          have hmul := Nat.choose_succ_right_eq (16 * (k' + 1) + r) k'
          have hsub : 16 * (k' + 1) + r - k' = 15 * (k' + 1) + r + 1 := by omega
          rw [hsub] at hmul
          calc ((16 * (k' + 1) + r + 1).choose (k' + 1)) * (15 * (k' + 1) + r + 1)
              = (16 * (k' + 1) + r).choose k' * (15 * (k' + 1) + r + 1) +
                  (16 * (k' + 1) + r).choose (k' + 1) * (15 * (k' + 1) + r + 1) := by
                rw [hpascal, add_mul]
            _ = (16 * (k' + 1) + r).choose (k' + 1) * (k' + 1) +
                  (16 * (k' + 1) + r).choose (k' + 1) * (15 * (k' + 1) + r + 1) := by
                rw [hmul]
            _ = (16 * (k' + 1) + r + 1) * ((16 * (k' + 1) + r).choose (k' + 1)) := by ring
      have hiter : ∀ j : ℕ, ((16 * k + j).choose k) * (15 ^ j) ≤
          (16 ^ j) * ((16 * k).choose k) := by
        intro j; induction j with
        | zero => simp
        | succ r ihr =>
          have hpos15 : 0 < 15 * k + r + 1 := by omega
          have hbound_step : (16 * k + r + 1) * 15 ≤ 16 * (15 * k + r + 1) := by omega
          have hmul : ((16 * k + r + 1).choose k) * (15 * k + r + 1) * 15 ≤
              16 * (15 * k + r + 1) * ((16 * k + r).choose k) := by
            calc ((16 * k + r + 1).choose k) * (15 * k + r + 1) * 15
                = ((16 * k + r + 1) * ((16 * k + r).choose k)) * 15 := by rw [h1 r]
              _ = ((16 * k + r + 1) * 15) * ((16 * k + r).choose k) := by ring
              _ ≤ (16 * (15 * k + r + 1)) * ((16 * k + r).choose k) :=
                  Nat.mul_le_mul_right _ hbound_step
          have hcancel : ((16 * k + r + 1).choose k) * 15 ≤ 16 * ((16 * k + r).choose k) := by
            have h1' : (((16 * k + r + 1).choose k) * 15) * (15 * k + r + 1) ≤
                (16 * ((16 * k + r).choose k)) * (15 * k + r + 1) := by linarith
            exact Nat.le_of_mul_le_mul_right h1' hpos15
          calc ((16 * k + (r + 1)).choose k) * 15 ^ (r + 1)
              = (((16 * k + r + 1).choose k) * 15) * 15 ^ r := by rw [pow_succ, ← add_assoc]; ring
            _ ≤ (16 * ((16 * k + r).choose k)) * 15 ^ r := Nat.mul_le_mul_right _ hcancel
            _ = 16 * (((16 * k + r).choose k) * 15 ^ r) := by ring
            _ ≤ 16 * (16 ^ r * (16 * k).choose k) := Nat.mul_le_mul_left 16 ihr
            _ = 16 ^ (r + 1) * (16 * k).choose k := by rw [pow_succ]; ring
      have hlast : (16 * (k + 1)).choose (k + 1) = 16 * ((16 * k + 15).choose k) := by
        have hpascal := Nat.choose_succ_succ (16 * k + 15) k
        have hmul := Nat.choose_succ_right_eq (16 * k + 15) k
        have hsub : 16 * k + 15 - k = 15 * (k + 1) := by omega
        rw [hsub] at hmul
        have h16 : 16 * (k + 1) = 16 * k + 15 + 1 := by omega
        have heq_mul : ((16 * (k + 1)).choose (k + 1)) * (k + 1) =
            (16 * ((16 * k + 15).choose k)) * (k + 1) := by
          rw [h16]
          calc ((16 * k + 15 + 1).choose (k + 1)) * (k + 1)
              = (16 * k + 15).choose k * (k + 1) +
                  (16 * k + 15).choose (k + 1) * (k + 1) := by rw [hpascal, add_mul]
            _ = (16 * k + 15).choose k * (k + 1) +
                  (16 * k + 15).choose k * (15 * (k + 1)) := by rw [hmul]
            _ = (16 * ((16 * k + 15).choose k)) * (k + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) heq_mul
      have h15 := hiter 15
      have hnum : 16 * 16 ^ 15 ≤ 64 * 15 ^ 15 := by norm_num
      have hprod : ((16 * (k + 1)).choose (k + 1)) * 15 ^ 15 ≤
          (64 * (16 * k).choose k) * 15 ^ 15 := by
        calc ((16 * (k + 1)).choose (k + 1)) * 15 ^ 15
            = 16 * (((16 * k + 15).choose k) * 15 ^ 15) := by rw [hlast]; ring
          _ ≤ 16 * (16 ^ 15 * (16 * k).choose k) := Nat.mul_le_mul_left 16 h15
          _ = (16 * 16 ^ 15) * (16 * k).choose k := by ring
          _ ≤ (64 * 15 ^ 15) * (16 * k).choose k := Nat.mul_le_mul_right _ hnum
          _ = (64 * (16 * k).choose k) * 15 ^ 15 := by ring
      exact Nat.le_of_mul_le_mul_right hprod (by norm_num : 0 < 15 ^ 15)
    calc (16 * (k + 1)).choose (k + 1)
        ≤ 64 * (16 * k).choose k := hstep
      _ ≤ 64 * 64 ^ k := Nat.mul_le_mul_left 64 ih
      _ = 64 ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma card_hammingBall_sixteen_le (m : ℕ) (u : Fin (16 * m) → Bool) :
    (hammingBall (16 * m) u m).card ≤ 2 ^ (8 * m) := by
  rw [card_hammingBall_eq]
  have hstep_choose : ∀ d < m, (16 * m).choose d ≤ (16 * m).choose (d + 1) := fun d hd ↦ by
    have hmul := Nat.choose_succ_right_eq (16 * m) d
    have hle_sub : d + 1 ≤ 16 * m - d := by omega
    have h1 : (16 * m).choose d * (d + 1) ≤ (16 * m).choose (d + 1) * (d + 1) := by
      rw [hmul]; exact Nat.mul_le_mul_left _ hle_sub
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos d)
  have hmono : ∀ d ∈ Finset.range (m + 1), (16 * m).choose d ≤ (16 * m).choose m := by
    intro d hd
    have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hchain : ∀ s : ℕ, d + s ≤ m → (16 * m).choose d ≤ (16 * m).choose (d + s) := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        calc (16 * m).choose d
            ≤ (16 * m).choose (d + s) := ihs (by omega)
          _ ≤ (16 * m).choose (d + s + 1) := hstep_choose (d + s) (by omega)
          _ = (16 * m).choose (d + (s + 1)) := by ring_nf
    simpa [Nat.add_sub_of_le hdm] using hchain (m - d) (by omega)
  have hsum_le : ∑ d ∈ Finset.range (m + 1), (16 * m).choose d ≤
      (m + 1) * (16 * m).choose m := by
    calc ∑ d ∈ Finset.range (m + 1), (16 * m).choose d
        ≤ ∑ _d ∈ Finset.range (m + 1), (16 * m).choose m := Finset.sum_le_sum hmono
      _ = (m + 1) * (16 * m).choose m := by simp [Finset.sum_const]
  have hm1_le : m + 1 ≤ 2 ^ m := Nat.rec (by norm_num) (fun k ih ↦ by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega) m
  have h64 : (64 : ℕ) ^ m = 2 ^ (6 * m) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
  calc ∑ d ∈ Finset.range (m + 1), (16 * m).choose d
      ≤ (m + 1) * (16 * m).choose m := hsum_le
    _ ≤ 2 ^ m * 64 ^ m := Nat.mul_le_mul hm1_le (choose_sixteen_mul_le m)
    _ = 2 ^ (7 * m) := by rw [h64, ← pow_add, show m + 6 * m = 7 * m by omega]
    _ ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Constructive Gilbert–Varshamov hypercube code of size `≥ 2 ^ (8 * m)` in `{Bool}^{16 * m}` with
pairwise Hamming distance `≥ m + 1`. -/
private theorem exists_gilbertVarshamov_code (m : ℕ) :
    ∃ (r : ℕ) (ω : Fin r → (Fin (16 * m) → Bool)),
      2 ^ (8 * m) ≤ r ∧
      ∀ j k : Fin r, j ≠ k → m + 1 ≤ hammingDist (16 * m) (ω j) (ω k) := by
  classical
  let IsSep : Finset (Fin (16 * m) → Bool) → Prop :=
    fun S ↦ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → m + 1 ≤ hammingDist (16 * m) u v
  let valid : Finset (Finset (Fin (16 * m) → Bool)) :=
    (Finset.univ : Finset (Fin (16 * m) → Bool)).powerset.filter IsSep
  have hemp : ∅ ∈ valid := by simp [valid, IsSep]
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hemp⟩
  have hS_sep : IsSep S := (Finset.mem_filter.mp hS_mem).2
  have hcover : (Finset.univ : Finset (Fin (16 * m) → Bool)) ⊆
      S.biUnion (fun u ↦ hammingBall (16 * m) u m) := by
    intro w _
    by_contra hnot
    simp only [Finset.mem_biUnion, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and, not_le] at hnot
    have hw_not_S : w ∉ S := fun hwS ↦ by
      have := hnot w hwS
      simp [hammingDist] at this
    have hins_sep : IsSep (insert w S) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact absurd rfl huv
      · rw [hammingDist_symm]; exact hnot v hvS
      · exact hnot u huS
      · exact hS_sep u huS v hvS huv
    have hins_mem : insert w S ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_sep⟩
    have hlt := hS_max (insert w S) hins_mem
    rw [Finset.card_insert_of_notMem hw_not_S] at hlt
    omega
  have hcard_univ : (Finset.univ : Finset (Fin (16 * m) → Bool)).card = 2 ^ (16 * m) := by
    simp
  have hcard_le : 2 ^ (16 * m) ≤ S.card * 2 ^ (8 * m) := by
    calc 2 ^ (16 * m)
        = (Finset.univ : Finset (Fin (16 * m) → Bool)).card := hcard_univ.symm
      _ ≤ (S.biUnion (fun u ↦ hammingBall (16 * m) u m)).card := Finset.card_le_card hcover
      _ ≤ ∑ u ∈ S, (hammingBall (16 * m) u m).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S, 2 ^ (8 * m) := Finset.sum_le_sum fun u _ ↦ card_hammingBall_sixteen_le m u
      _ = S.card * 2 ^ (8 * m) := by simp [Finset.sum_const]
  have hpow_split : 2 ^ (16 * m) = 2 ^ (8 * m) * 2 ^ (8 * m) := by
    rw [← pow_add, show 8 * m + 8 * m = 16 * m by omega]
  have hS_ge : 2 ^ (8 * m) ≤ S.card := by
    rw [hpow_split] at hcard_le
    exact Nat.le_of_mul_le_mul_right hcard_le (Nat.pow_pos (by norm_num : 0 < 2))
  let eS := S.equivFin
  refine ⟨S.card, fun j ↦ (eS.symm j).1, hS_ge, fun j k hjk ↦ ?_⟩
  refine hS_sep (eS.symm j).1 (eS.symm j).2 (eS.symm k).1 (eS.symm k).2 fun heq ↦ ?_
  exact hjk (eS.symm.injective (Subtype.ext heq))

end GilbertVarshamovPacking

/-- **Fano minimax lower bound over probability-density spectral ellipsoids (`\label{lem:fano}`,
Appendix A.2)**: on a probability space `(E, μ)` with an orthonormal basis `(φ_k)_{k ≥ 0}`
satisfying `φ_0 ≡ 1`, `|φ_k(x)| ≤ B`, and polynomial eigenvalue lower bound
`λ_k ≥ c₁ (k + 1)^{-2}`, for every sample size `n`, packing scale `m ≥ 1`, and perturbation
amplitude `δ > 0` satisfying the density, ellipsoid, and KL budgets, any observation channel `ν`
assigning probability laws on `\mathcal{F}_t^+(R)` and i.i.d. product laws `Q_g^{\otimes n}` to
densities `g ∈ \mathcal{F}_t^+(R)` satisfies
$$\frac{1}{4} m \delta^2 \le \mathrm{twinMinimaxRisk}(\mathcal{F}_t^+(R), \nu).$$ -/
theorem fano_spectralEllipsoid_minimax_risk_ge {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → E → ℝ}
    (hP_coe : ∀ k : ℕ, (P k : E → ℝ) =ᵐ[μ] φ k)
    (hφ_meas : ∀ k : ℕ, Measurable (φ k))
    (hφ0 : ∀ x : E, φ 0 x = 1)
    {B : ℝ} (hbound : ∀ k : ℕ, ∀ x : E, |φ k x| ≤ B)
    {lam : ℕ → ℝ} {c₁ t R : ℝ} (hc₁ : 0 < c₁) (ht : 0 < t)
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_anti : ∀ k : ℕ, lam k ≤ lam 0)
    (hlam_ge : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ lam k)
    {n : ℕ}
    (ν : Lp ℝ 2 μ → Measure (Fin n → E))
    [∀ f : spectralDensityEllipsoid P lam t R, IsProbabilityMeasure (ν f.1)]
    (hν_dens : ∀ (f : Lp ℝ 2 μ) (g : E → ℝ), f ∈ spectralDensityEllipsoid P lam t R →
      Measurable g → (∀ y, 0 ≤ g y) → (∫ y, g y ∂μ = 1) → (f : E → ℝ) =ᵐ[μ] g →
        ν f = Measure.pi fun _ : Fin n ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_dens : (16 * (m : ℝ)) * δ * B ≤ 1 / 2)
    (hδ_ellip : lam 0 ^ (-t) +
      (16 * (m : ℝ)) * δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) ≤ R ^ 2)
    (hδ_kl : (n : ℝ) * ((16 * (m : ℝ)) * δ ^ 2) ≤ 2 * (m : ℝ) * Real.log 2) :
    ((1 / 4 : ℝ) * ((m : ℝ) * δ ^ 2)) ≤
      twinMinimaxRisk (spectralDensityEllipsoid P lam t R) ν := by
  obtain ⟨r, ω, hr_ge, hω_sep⟩ := exists_gilbertVarshamov_code m
  let mLp : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  have h_opens : @OpensMeasurableSpace (Lp ℝ 2 μ) _ mLp := ⟨le_rfl⟩
  let M : ℕ := 16 * m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pow2 : (2 : ℝ) ^ (8 * m) ≤ r := by exact_mod_cast hr_ge
  have hr_ge_4 : 4 ≤ r := by
    have : 2 ^ (8 * 1) ≤ 2 ^ (8 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsgn_sq : ∀ b : Bool, sgn b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [sgn]
  have hsgn_abs : ∀ b : Bool, |sgn b| = 1 := fun b ↦ by cases b <;> norm_num [sgn]
  let fFun : Fin r → E → ℝ := fun j y ↦
    1 + δ * ∑ i : Fin M, sgn (ω j i) * φ (M + i.1) y
  have hfFun_meas : ∀ j : Fin r, Measurable (fFun j) := fun j ↦
    measurable_const.add ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hφ_meas (M + i.1)).const_mul _).const_mul δ)
  have hfFun_bounds : ∀ j : Fin r, ∀ y : E, 1 / 2 ≤ fFun j y ∧ fFun j y ≤ 3 / 2 := fun j y ↦ by
    have habs : |δ * ∑ i : Fin M, sgn (ω j i) * φ (M + i.1) y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hδ_pos]
      calc δ * |∑ i : Fin M, sgn (ω j i) * φ (M + i.1) y|
          ≤ δ * ∑ i : Fin M, |sgn (ω j i) * φ (M + i.1) y| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hδ_pos.le
        _ ≤ δ * ∑ _i : Fin M, B := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hδ_pos.le
            rw [abs_mul, hsgn_abs, one_mul]; exact hbound _ y
        _ = (16 * (m : ℝ)) * δ * B := by
            simp [Finset.sum_const, Fintype.card_fin, M, nsmul_eq_mul]; ring
        _ ≤ 1 / 2 := hδ_dens
    have hlo := neg_abs_le (δ * ∑ i : Fin M, sgn (ω j i) * φ (M + i.1) y)
    have hhi := le_abs_self (δ * ∑ i : Fin M, sgn (ω j i) * φ (M + i.1) y)
    dsimp only [fFun]; constructor <;> linarith
  let fLp : Fin r → Lp ℝ 2 μ := fun j ↦
    P 0 + ∑ i : Fin M, (δ * sgn (ω j i)) • P (M + i.1)
  have hfLp_ae : ∀ j : Fin r, (fLp j : E → ℝ) =ᵐ[μ] fFun j := fun j ↦ by
    have h0 : ((P 0 + ∑ i : Fin M, (δ * sgn (ω j i)) • P (M + i.1) : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
        fun y ↦ (P 0 : E → ℝ) y + ∑ i : Fin M, (δ * sgn (ω j i)) * (P (M + i.1) : E → ℝ) y := by
      have hadd := Lp.coeFn_add (P 0) (∑ i : Fin M, (δ * sgn (ω j i)) • P (M + i.1))
      have hsum : ((∑ i : Fin M, (δ * sgn (ω j i)) • P (M + i.1) : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
          fun y ↦ ∑ i : Fin M, (δ * sgn (ω j i)) * (P (M + i.1) : E → ℝ) y := by
        induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy
          simp only [Finset.sum_empty, hy, Pi.zero_apply]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add ((δ * sgn (ω j a)) • P (M + a.1)) _,
            Lp.coeFn_smul (δ * sgn (ω j a)) (P (M + a.1)), ih] with y hy1 hy2 hy3
          rw [hy1, Pi.add_apply, hy2, Pi.smul_apply, smul_eq_mul, hy3, Finset.sum_insert ha]
      filter_upwards [hadd, hsum] with y hy1 hy2
      rw [hy1, Pi.add_apply, hy2]
    have hall_basis : ∀ᵐ y ∂μ, ∀ k ∈ Finset.range (32 * m), (P k : E → ℝ) y = φ k y :=
      (eventually_all_finset (Finset.range (32 * m))).mpr fun k _ ↦ hP_coe k
    filter_upwards [h0, hall_basis] with y hy0 hyb
    rw [hy0]
    simp only [fFun]
    rw [hyb 0 (Finset.mem_range.mpr (by omega)), hφ0 y, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hyb (M + i.1) (Finset.mem_range.mpr (by omega))]
    ring
  have hP_ortho : ∀ {i j : ℕ}, i ≠ j → ⟪P i, P j⟫_ℝ = 0 := fun hne ↦ P.orthonormal.inner_eq_zero hne
  have hP_self : ∀ i : ℕ, ⟪P i, P i⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, P.orthonormal.1 i]; norm_num
  have hfLp_coeff : ∀ (j : Fin r) (k : ℕ),
      ⟪P k, fLp j⟫_ℝ =
        if k = 0 then 1
        else if h : ∃ i : Fin M, M + i.1 = k then δ * sgn (ω j (Classical.choose h))
        else 0 := fun j k ↦ by
    dsimp only [fLp]
    rw [inner_add_right, inner_sum]
    have h0 : ⟪P k, P 0⟫_ℝ = if k = 0 then 1 else 0 := by
      by_cases hk0 : k = 0
      · subst hk0; rw [ite_eq_left rfl]; exact hP_self 0
      · rw [ite_eq_right hk0]; exact hP_ortho hk0
    have hsum : ∑ i : Fin M, ⟪P k, (δ * sgn (ω j i)) • P (M + i.1)⟫_ℝ =
        if h : ∃ i : Fin M, M + i.1 = k then δ * sgn (ω j (Classical.choose h)) else 0 := by
      by_cases hex : ∃ i : Fin M, M + i.1 = k
      · rw [dite_eq_left hex]
        have hex' := hex
        obtain ⟨i₀, hi₀⟩ := hex'
        have hi₀_eq : Classical.choose hex = i₀ :=
          Fin.ext (by have := Classical.choose_spec hex; omega)
        rw [hi₀_eq]
        classical
        rw [Finset.sum_eq_single i₀
          (fun i _ hii₀ ↦ by
            have hne : k ≠ M + i.1 := by intro h; exact hii₀ (Fin.ext (by omega))
            rw [real_inner_smul_right, hP_ortho hne, mul_zero])
          (fun hi₀S ↦ (hi₀S (Finset.mem_univ i₀)).elim)]
        subst hi₀
        rw [real_inner_smul_right, hP_self, mul_one]
      · rw [dite_eq_right hex]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : k ≠ M + i.1 := fun h ↦ hex ⟨i, h.symm⟩
        rw [real_inner_smul_right, hP_ortho hne, mul_zero]
    rw [h0, hsum]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, ite_eq_left hk0]
      by_cases hex : ∃ i : Fin M, M + i.1 = k
      · obtain ⟨i, hi⟩ := hex; omega
      · rw [dite_eq_right hex, add_zero]
    · rw [ite_eq_right hk0, ite_eq_right hk0, zero_add]
  have hfLp_mem : ∀ j : Fin r, fLp j ∈ spectralEllipsoid P lam t R := fun j ↦ by
    have hfin_supp : ∀ k : ℕ, 32 * m ≤ k → ⟪P k, fLp j⟫_ℝ ^ 2 * lam k ^ (-t) = 0 := fun k hk ↦ by
      rw [hfLp_coeff, ite_eq_right (by omega), dite_eq_right (by rintro ⟨i, hi⟩; omega)]
      simp
    refine ⟨summable_of_ne_finset_zero (s := Finset.range (32 * m)) fun k hk ↦
      hfin_supp k (not_lt.mp (Finset.mem_range.not.mp hk)), ?_⟩
    rw [tsum_eq_sum (s := Finset.range (32 * m)) fun k hk ↦
      hfin_supp k (not_lt.mp (Finset.mem_range.not.mp hk))]
    have hsplit_range : Finset.range (32 * m) =
        insert 0 ((Finset.univ : Finset (Fin M)).image fun i : Fin M ↦ M + i.1) ∪
          ((Finset.range (32 * m)).filter fun k ↦ k ≠ 0 ∧ ∀ i : Fin M, M + i.1 ≠ k) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hk
        by_cases hk0 : k = 0
        · exact Or.inl (Or.inl hk0)
        · by_cases hex : ∃ i : Fin M, M + i.1 = k
          · exact Or.inl (Or.inr hex)
          · push Not at hex; exact Or.inr ⟨hk, hk0, hex⟩
      · rintro ((rfl | ⟨i, rfl⟩) | ⟨hk, _, _⟩) <;> omega
    have hzero_rest : ∑ k ∈ (Finset.range (32 * m)).filter
        (fun k ↦ k ≠ 0 ∧ ∀ i : Fin M, M + i.1 ≠ k), ⟪P k, fLp j⟫_ℝ ^ 2 * lam k ^ (-t) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hfk := (Finset.mem_filter.mp hk).2
      rw [hfLp_coeff, ite_eq_right hfk.1, dite_eq_right (by push Not; exact hfk.2)]; simp
    rw [hsplit_range, Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hfk := (Finset.mem_filter.mp hk2).2
      rcases Finset.mem_insert.mp hk1 with rfl | himg
      · exact hfk.1 rfl
      · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩; exact hfk.2 i hi),
      hzero_rest, add_zero, Finset.sum_insert (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i; omega),
      Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))]
    have h0_term : ⟪P 0, fLp j⟫_ℝ ^ 2 * lam 0 ^ (-t) = lam 0 ^ (-t) := by
      rw [hfLp_coeff, ite_eq_left rfl]; ring
    have hi_term : ∀ i : Fin M,
        ⟪P (M + i.1), fLp j⟫_ℝ ^ 2 * lam (M + i.1) ^ (-t) ≤
          δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) := fun i ↦ by
      have hex : ∃ i' : Fin M, M + i'.1 = M + i.1 := ⟨i, rfl⟩
      rw [hfLp_coeff, ite_eq_right (by omega), dite_eq_left hex, mul_pow, hsgn_sq, mul_one]
      have hlam_i : c₁ * (((M + i.1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) ≤ lam (M + i.1) := hlam_ge _
      have hrpow_mono : lam (M + i.1) ^ (-t) ≤
          (c₁ * (((M + i.1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlam_i (by linarith)
      have hj_pos : (0 : ℝ) < ((M + i.1 : ℕ) : ℝ) + 1 := by positivity
      have hrpow_id : (c₁ * (((M + i.1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) =
          c₁ ^ (-t) * (((M + i.1 : ℕ) : ℝ) + 1) ^ (2 * t) := by
        rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hj_pos.le]
        ring_nf
      have hle_32 : ((M + i.1 : ℕ) : ℝ) + 1 ≤ 32 * (m : ℝ) + 1 := by
        push_cast [M]; linarith [show (i.1 : ℝ) ≤ 16 * (m : ℝ) by exact_mod_cast i.2.le]
      have hpow_le : (((M + i.1 : ℕ) : ℝ) + 1) ^ (2 * t) ≤ (32 * (m : ℝ) + 1) ^ (2 * t) :=
        Real.rpow_le_rpow hj_pos.le hle_32 (by positivity)
      calc δ ^ 2 * lam (M + i.1) ^ (-t)
          ≤ δ ^ 2 * (c₁ ^ (-t) * (((M + i.1 : ℕ) : ℝ) + 1) ^ (2 * t)) := by
            rw [← hrpow_id]; exact mul_le_mul_of_nonneg_left hrpow_mono (sq_nonneg _)
        _ ≤ δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) := by gcongr
    rw [h0_term]
    have hsum_i : ∑ i : Fin M, ⟪P (M + i.1), fLp j⟫_ℝ ^ 2 * lam (M + i.1) ^ (-t) ≤
        (16 * (m : ℝ)) * δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) := by
      calc ∑ i : Fin M, ⟪P (M + i.1), fLp j⟫_ℝ ^ 2 * lam (M + i.1) ^ (-t)
          ≤ ∑ _i : Fin M, δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) :=
            Finset.sum_le_sum fun i _ ↦ hi_term i
        _ = (16 * (m : ℝ)) * δ ^ 2 * (c₁ ^ (-t) * ((32 * (m : ℝ) + 1) ^ (2 * t))) := by
            simp [Finset.sum_const, Fintype.card_fin, M, nsmul_eq_mul]; ring
    linarith
  have hint_eq1 : ∀ j : Fin r, ∫ y, fFun j y ∂μ = 1 := fun j ↦ by
    dsimp only [fFun]
    have hint_sum : Integrable (fun y ↦ ∑ i : Fin M, sgn (ω j i) * φ (M + i.1) y) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (((Lp.memLp (P (M + i.1))).integrable one_le_two).congr (by
          filter_upwards [hP_coe (M + i.1)] with y hy; exact hy)).const_mul _
    rw [integral_add (integrable_const 1) (hint_sum.const_mul δ), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        (((Lp.memLp (P (M + i.1))).integrable one_le_two).congr (by
          filter_upwards [hP_coe (M + i.1)] with y hy; exact hy)).const_mul _]
    have horth0 : ∀ i : Fin M, ∫ y, sgn (ω j i) * φ (M + i.1) y ∂μ = 0 := fun i ↦ by
      rw [integral_const_mul]
      have hip : ∫ y, φ (M + i.1) y ∂μ = ⟪P 0, P (M + i.1)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hP_coe 0, hP_coe (M + i.1)] with y hy0 hyi
        rw [hy0, hyi, hφ0 y, RCLike.inner_apply, conj_trivial, mul_one]
      rw [hip, hP_ortho (by omega), mul_zero]
    simp [horth0]
  let Qj : Fin r → Measure E := fun j ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (fFun j y))
  have hQj_prob : ∀ j : Fin r, IsProbabilityMeasure (Qj j) := fun j ↦ by
    refine ⟨?_⟩
    change (μ.withDensity (fun y ↦ ENNReal.ofReal (fFun j y))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint1 : Integrable (fFun j) μ :=
      Integrable.of_bound (hfFun_meas j).aestronglyMeasurable (3 / 2)
        (ae_of_all μ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hfFun_bounds j y).1])]
          exact (hfFun_bounds j y).2)
    have hlint : ∫⁻ y, ENNReal.ofReal (fFun j y) ∂μ = ENNReal.ofReal (∫ y, fFun j y ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint1
        (ae_of_all μ fun y ↦ show (0 : ℝ) ≤ fFun j y by linarith [(hfFun_bounds j y).1])).symm
    rw [hlint, hint_eq1 j, ENNReal.ofReal_one]
  have hkl_single : ∀ j : Fin r, klDiv (Qj j) μ ≤ ENNReal.ofReal ((16 * (m : ℝ)) * δ ^ 2) :=
    fun j ↦ by
    have hac : Qj j ≪ μ := withDensity_absolutelyContinuous μ _
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    have hrn : (Qj j).rnDeriv μ =ᵐ[μ] fun y ↦ ENNReal.ofReal (fFun j y) :=
      Measure.rnDeriv_withDensity μ (hfFun_meas j).ennreal_ofReal
    have hpt_le : (fun y ↦ ENNReal.ofReal (klFun ((Qj j).rnDeriv μ y).toReal)) ≤ᵐ[μ]
        fun y ↦ ENNReal.ofReal ((fFun j y - 1) ^ 2) := by
      filter_upwards [hrn] with y hy
      rw [hy, ENNReal.toReal_ofReal (by linarith [(hfFun_bounds j y).1])]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos_y : 0 < fFun j y := by linarith [(hfFun_bounds j y).1]
      rw [klFun]
      have hlog := Real.log_le_sub_one_of_pos hpos_y
      nlinarith
    have hint_diff : Integrable (fun y ↦ (fFun j y - 1) ^ 2) μ := by
      have heq_lp : (fun y ↦ (fFun j y - 1) ^ 2) =ᵐ[μ]
          fun y ↦ ((fLp j - P 0 : Lp ℝ 2 μ) : E → ℝ) y ^ 2 := by
        filter_upwards [hfLp_ae j, Lp.coeFn_sub (fLp j) (P 0), hP_coe 0] with y hyf hysub hy0
        rw [hysub, Pi.sub_apply, hyf, hy0, hφ0 y]
      exact ((Lp.memLp (fLp j - P 0)).integrable_sq).congr heq_lp.symm
    have hnorm_sq : ∫ y, (fFun j y - 1) ^ 2 ∂μ = (16 * (m : ℝ)) * δ ^ 2 := by
      have heq_lp : ∫ y, (fFun j y - 1) ^ 2 ∂μ = ‖fLp j - P 0‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hfLp_ae j, Lp.coeFn_sub (fLp j) (P 0), hP_coe 0] with y hyf hysub hy0
        rw [hysub, Pi.sub_apply, hyf, hy0, hφ0 y]
        simp [sq]
      rw [heq_lp]
      have hsub_eq : fLp j - P 0 = ∑ i : Fin M, (δ * sgn (ω j i)) • P (M + i.1) := by
        dsimp only [fLp]; abel
      rw [hsub_eq, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
        (fun i₁ _ i₂ _ hne ↦ by
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_right, hP_ortho (by
            intro heq; exact hne (Fin.ext (by omega))), mul_zero, mul_zero])]
      simp_rw [norm_smul, Real.norm_eq_abs, P.orthonormal.1, mul_one, sq_abs, mul_pow, hsgn_sq,
        mul_one]
      simp [Finset.sum_const, Fintype.card_fin, M, nsmul_eq_mul]
    calc ∫⁻ y, ENNReal.ofReal (klFun ((Qj j).rnDeriv μ y).toReal) ∂μ
        ≤ ∫⁻ y, ENNReal.ofReal ((fFun j y - 1) ^ 2) ∂μ := lintegral_mono_ae hpt_le
      _ = ENNReal.ofReal (∫ y, (fFun j y - 1) ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all μ fun _ ↦ sq_nonneg _)).symm
      _ = ENNReal.ofReal ((16 * (m : ℝ)) * δ ^ 2) := by rw [hnorm_sq]
  let νj : Fin r → Measure (Fin n → E) := fun j ↦ Measure.pi fun _ : Fin n ↦ Qj j
  let Q0 : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
  have hkl_prod : ∀ j : Fin r, klDiv (νj j) Q0 ≤ ENNReal.ofReal (2 * (m : ℝ) * Real.log 2) :=
    fun j ↦ by
      have hfin_j : klDiv (Qj j) μ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl_single j)
      have hfin_prod : klDiv (νj j) Q0 ≠ ⊤ := klDiv_pi_const_ne_top hfin_j
      rw [← ENNReal.ofReal_toReal hfin_prod]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [toReal_klDiv_pi_fin_const]
      have htoReal : (klDiv (Qj j) μ).toReal ≤ (16 * (m : ℝ)) * δ ^ 2 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_single j)
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      calc (n : ℝ) * (klDiv (Qj j) μ).toReal
          ≤ (n : ℝ) * ((16 * (m : ℝ)) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left htoReal (Nat.cast_nonneg n)
        _ ≤ 2 * (m : ℝ) * Real.log 2 := hδ_kl
  have hsep_L2 : ∀ j k : Fin r, j ≠ k →
      Real.sqrt (4 * (m : ℝ) * δ ^ 2) ≤ dist (fLp j) (fLp k) := fun j k hjk ↦ by
    rw [dist_eq_norm]
    have hdiff : fLp j - fLp k =
        ∑ i : Fin M, (δ * (sgn (ω j i) - sgn (ω k i))) • P (M + i.1) := by
      dsimp only [fLp]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]; congr 1; ring
    have hnorm2 : ‖fLp j - fLp k‖ ^ 2 =
        4 * δ ^ 2 * (hammingDist M (ω j) (ω k) : ℝ) := by
      rw [hdiff, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
        (fun i₁ _ i₂ _ hne ↦ by
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_right, hP_ortho (by
            intro heq; exact hne (Fin.ext (by omega))), mul_zero, mul_zero])]
      simp_rw [norm_smul, Real.norm_eq_abs, P.orthonormal.1, mul_one, sq_abs]
      have hterm : ∀ i : Fin M, (δ * (sgn (ω j i) - sgn (ω k i))) ^ 2 =
          if ω j i ≠ ω k i then 4 * δ ^ 2 else 0 := fun i ↦ by
        cases h1 : ω j i <;> cases h2 : ω k i <;> simp [sgn] <;> ring
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      dsimp only [hammingDist]
      ring
    have hdist_ge : (m : ℝ) ≤ (hammingDist M (ω j) (ω k) : ℝ) := by
      have hsep_jk := hω_sep j k hjk
      dsimp only [M]
      exact_mod_cast Nat.le_of_succ_le hsep_jk
    have hsq_ge : 4 * (m : ℝ) * δ ^ 2 ≤ ‖fLp j - fLp k‖ ^ 2 := by
      rw [hnorm2]; nlinarith [sq_nonneg δ]
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_ge
  let α : ℝ := Real.sqrt (4 * (m : ℝ) * δ ^ 2)
  let β : ℝ := 2 * (m : ℝ) * Real.log 2
  have hlog_ratio : (β + Real.log 2) / Real.log r ≤ 1 / 2 := by
    have hlogr_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
    have hlogr_ge : 8 * (m : ℝ) * Real.log 2 ≤ Real.log r := by
      calc 8 * (m : ℝ) * Real.log 2
          = ((8 * m : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
        _ = Real.log ((2 : ℝ) ^ (8 * m)) := by rw [Real.log_pow]
        _ ≤ Real.log r := Real.log_le_log (by positivity) hr_pow2
    rw [div_le_iff₀ hlogr_pos]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [β]
    nlinarith
  have hfLp_dens_mem : ∀ j : Fin r, fLp j ∈ spectralDensityEllipsoid P lam t R := fun j ↦
    ⟨hfLp_mem j, fFun j, hfFun_meas j, fun y ↦ by linarith [(hfFun_bounds j y).1],
      hint_eq1 j, hfLp_ae j⟩
  have hν_j : ∀ j : Fin r, ν (fLp j) = νj j := fun j ↦
    hν_dens (fLp j) (fFun j) (hfLp_dens_mem j) (hfFun_meas j)
      (fun y ↦ by linarith [(hfFun_bounds j y).1]) (hint_eq1 j) (hfLp_ae j)
  have hparseval : ∀ g : Lp ℝ 2 μ, HasSum (fun k : ℕ ↦ ⟪P k, g⟫_ℝ ^ 2) (‖g‖ ^ 2) := fun g ↦ by
    have h1 : HasSum (fun k : ℕ ↦ ⟪P k, g⟫_ℝ • P k) g := by
      simpa only [P.repr_apply_apply] using P.hasSum_repr g
    have h2 := h1.map (innerSL ℝ g) (innerSL ℝ g).continuous
    have hfun : ((innerSL ℝ g) ∘ fun k : ℕ ↦ ⟪P k, g⟫_ℝ • P k) = fun k : ℕ ↦ ⟪P k, g⟫_ℝ ^ 2 :=
      funext fun k ↦ by
        simp only [Function.comp_apply, innerSL_apply_apply, real_inner_smul_right,
          real_inner_comm g (P k), sq]
    rw [hfun, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h2
    exact h2
  dsimp only [twinMinimaxRisk]
  refine le_csInf ?_ ?_
  · let j₀ : Fin r := ⟨0, by omega⟩
    refine ⟨⨆ f : spectralDensityEllipsoid P lam t R, ∫ x, ‖fLp j₀ - f.1‖ ^ 2 ∂(ν f.1),
      fun _ ↦ fLp j₀, measurable_const, fun f hf ↦ by
        have : IsProbabilityMeasure (ν (⟨f, hf⟩ : spectralDensityEllipsoid P lam t R).1) :=
          inferInstance
        exact memLp_const _,
      ?_, rfl⟩
    refine ⟨2 * ‖fLp j₀‖ ^ 2 + 2 * (R ^ 2 * lam 0 ^ t), ?_⟩
    rintro _ ⟨f_sub, rfl⟩
    have hprob_f : IsProbabilityMeasure (ν f_sub.1) := inferInstance
    change ∫ x, ‖fLp j₀ - f_sub.1‖ ^ 2 ∂(ν f_sub.1) ≤ _
    rw [integral_const, probReal_univ, one_smul]
    have hfnorm_sq : ‖f_sub.1‖ ^ 2 ≤ R ^ 2 * lam 0 ^ t := by
      rw [← (hparseval f_sub.1).tsum_eq]
      have hle_k : ∀ k : ℕ, ⟪P k, f_sub.1⟫_ℝ ^ 2 ≤
          (⟪P k, f_sub.1⟫_ℝ ^ 2 * lam k ^ (-t)) * lam 0 ^ t := fun k ↦ by
        have hlam_k_le : lam k ^ t ≤ lam 0 ^ t :=
          Real.rpow_le_rpow (hlam_pos k).le (hlam_anti k) ht.le
        have hinv : lam k ^ (-t) * lam k ^ t = 1 := by
          rw [← Real.rpow_add (hlam_pos k), neg_add_cancel, Real.rpow_zero]
        calc ⟪P k, f_sub.1⟫_ℝ ^ 2 = ⟪P k, f_sub.1⟫_ℝ ^ 2 * (lam k ^ (-t) * lam k ^ t) := by
              rw [hinv, mul_one]
          _ = (⟪P k, f_sub.1⟫_ℝ ^ 2 * lam k ^ (-t)) * lam k ^ t := by ring
          _ ≤ (⟪P k, f_sub.1⟫_ℝ ^ 2 * lam k ^ (-t)) * lam 0 ^ t :=
              mul_le_mul_of_nonneg_left hlam_k_le
                (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hlam_pos k).le _))
      calc ∑' k : ℕ, ⟪P k, f_sub.1⟫_ℝ ^ 2
          ≤ ∑' k : ℕ, (⟪P k, f_sub.1⟫_ℝ ^ 2 * lam k ^ (-t)) * lam 0 ^ t :=
            (hparseval f_sub.1).summable.tsum_le_tsum hle_k
              (f_sub.2.1.1.mul_right (lam 0 ^ t))
        _ = (∑' k : ℕ, ⟪P k, f_sub.1⟫_ℝ ^ 2 * lam k ^ (-t)) * lam 0 ^ t := tsum_mul_right
        _ ≤ R ^ 2 * lam 0 ^ t :=
            mul_le_mul_of_nonneg_right f_sub.2.1.2 (Real.rpow_nonneg (hlam_pos 0).le _)
    have htri : ‖fLp j₀ - f_sub.1‖ ^ 2 ≤ 2 * ‖fLp j₀‖ ^ 2 + 2 * ‖f_sub.1‖ ^ 2 := by
      have h1 : ‖fLp j₀ - f_sub.1‖ ≤ ‖fLp j₀‖ + ‖f_sub.1‖ := norm_sub_le _ _
      have h2 : ‖fLp j₀ - f_sub.1‖ ^ 2 ≤ (‖fLp j₀‖ + ‖f_sub.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖fLp j₀‖ - ‖f_sub.1‖)]
    linarith
  · rintro M ⟨est, hest, hmem, hbdd, rfl⟩
    have hint_dist : ∀ j : Fin r, Integrable (fun x ↦ dist (est x) (fLp j)) (νj j) := fun j ↦ by
      have hlp := hmem (fLp j) (hfLp_dens_mem j)
      rw [hν_j j] at hlp
      simpa only [dist_eq_norm] using hlp.norm.integrable one_le_two
    have hfano := @ProbabilityTheory.fano_fin_anchor_pseudoMetric_max_risk_ge
      (Fin n → E) (Lp ℝ 2 μ) _ mLp _ _ _ _ _ _ _ (by omega : 2 ≤ r)
      (fun _ ↦ (continuous_id.dist continuous_const).borel_measurable)
      (Real.sqrt_nonneg _) (by positivity)
      hsep_L2 Q0 inferInstance hkl_prod _ hest hint_dist
    have hfac_ge : (1 / 2 : ℝ) ≤ 1 - (β + Real.log 2) / Real.log r := by linarith
    have hα_nonneg : 0 ≤ α := Real.sqrt_nonneg _
    have hsup_ge : α / 4 ≤ ⨆ j : Fin r, ∫ x, dist (est x) (fLp j) ∂(νj j) := by
      calc α / 4 = (α / 2) * (1 / 2) := by ring
        _ ≤ (α / 2) * (1 - (β + Real.log 2) / Real.log r) :=
            mul_le_mul_of_nonneg_left hfac_ge (by positivity)
        _ ≤ ⨆ j : Fin r, ∫ x, dist (est x) (fLp j) ∂(νj j) := hfano
    have hterm_le : ∀ j : Fin r,
        (∫ x, dist (est x) (fLp j) ∂(νj j)) ^ 2 ≤
          ⨆ f : spectralDensityEllipsoid P lam t R, ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1) := fun j ↦ by
      have hlp := hmem (fLp j) (hfLp_dens_mem j)
      rw [hν_j j] at hlp
      have hjensen : (∫ x, dist (est x) (fLp j) ∂(νj j)) ^ 2 ≤
          ∫ x, dist (est x) (fLp j) ^ 2 ∂(νj j) := by
        set c : ℝ := ∫ x, dist (est x) (fLp j) ∂(νj j)
        have hsq_int : Integrable (fun x ↦ dist (est x) (fLp j) ^ 2) (νj j) := by
          simpa only [dist_eq_norm] using hlp.norm.integrable_sq
        have hnn : 0 ≤ ∫ x, (dist (est x) (fLp j) - c) ^ 2 ∂(νj j) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun x ↦ (dist (est x) (fLp j) - c) ^ 2) =
            fun x ↦ dist (est x) (fLp j) ^ 2 - 2 * c * dist (est x) (fLp j) + c ^ 2 :=
          funext fun x ↦ by ring
        have hint1 : Integrable (fun x ↦
            dist (est x) (fLp j) ^ 2 - 2 * c * dist (est x) (fLp j)) (νj j) :=
          hsq_int.sub ((hint_dist j).const_mul (2 * c))
        rw [hexp, integral_add hint1 (integrable_const (c ^ 2)),
          integral_sub hsq_int ((hint_dist j).const_mul (2 * c)),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
        dsimp only [c] at hnn
        linarith
      have heq_f : ∫ x, dist (est x) (fLp j) ^ 2 ∂(νj j) =
          ∫ x, ‖est x - (⟨fLp j, hfLp_dens_mem j⟩ : spectralDensityEllipsoid P lam t R).1‖ ^ 2 ∂
            (ν (⟨fLp j, hfLp_dens_mem j⟩ : spectralDensityEllipsoid P lam t R).1) := by
        rw [hν_j j]; simp only [dist_eq_norm]
      exact hjensen.trans (heq_f ▸ le_ciSup hbdd ⟨fLp j, hfLp_dens_mem j⟩)
    have hsup_le_sqrt : ⨆ j : Fin r, ∫ x, dist (est x) (fLp j) ∂(νj j) ≤
        Real.sqrt (⨆ f : spectralDensityEllipsoid P lam t R,
          ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)) := by
      have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
      refine ciSup_le fun j ↦ ?_
      exact Real.le_sqrt_of_sq_le (hterm_le j)
    have hle_sqrt : α / 4 ≤
        Real.sqrt (⨆ f : spectralDensityEllipsoid P lam t R,
          ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1)) :=
      hsup_ge.trans hsup_le_sqrt
    have hsq := pow_le_pow_left₀ (by positivity) hle_sqrt 2
    have hnn_sup : 0 ≤ ⨆ f : spectralDensityEllipsoid P lam t R,
        ∫ x, ‖est x - f.1‖ ^ 2 ∂(ν f.1) := by
      let j₀ : Fin r := ⟨0, by omega⟩
      exact le_trans (sq_nonneg _) (hterm_le j₀)
    rw [Real.sq_sqrt hnn_sup] at hsq
    have hα_sq : (α / 4) ^ 2 = (1 / 4 : ℝ) * ((m : ℝ) * δ ^ 2) := by
      dsimp only [α]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith

end Papers.arxiv_2512_13073

end
