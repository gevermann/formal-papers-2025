module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kuang, Alexis Montoison, Vishwas Rao,
   François Pacaud, Mihai Anitescu, "Recovering sparse DFT from missing signals via interior
   point method on GPU", arXiv:2502.04217 (v1), https://arxiv.org/abs/2502.04217v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2502_04217.BarrierHomotopy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Central-Path Scaling Bounds and Sparse-DFT Discrepancy Witnesses

This module formalizes the two-sided $\Theta(1)$ / $\Theta(\mu)$ / $\Theta(1/\mu)$ asymptotic
scaling bounds for central-path iterates and diagonal scaling ratios, together with concrete
sparse-DFT discrepancy witnesses, from Wei Kuang, Alexis Montoison, Vishwas Rao, François Pacaud,
and Mihai Anitescu, *Recovering sparse DFT from missing signals via interior point method on GPU*
(`arXiv:2502.04217v1`), under standard Lean axioms.

## Main declarations

- **Central-path scaling bounds**: `centralPath_iterate_scaling_bounds`,
  `centralPath_ratio_scaling_bounds`.
- **Sparse-DFT carrier discrepancy witnesses**:
  `errata_prop34_observedSubmatrix_four_fullRowRank`, `errata_def35_swapped_signs_counterexample`.

## Source correspondence

- Section 3.5, Proposition 3.6, Eq. (3.37) (`\label{prop:wrightspeed}`,
  lines 808–829) and Corollary 3.7 (`\label{prop:convergencespeed}`, lines 833–846):
  `centralPath_iterate_scaling_bounds`, `centralPath_ratio_scaling_bounds`.

## Formalization Notes

- **Section 3.2, Proposition 3.4 & Section 3.5, Proposition 3.6 (`arXiv:2502.04217v1`, lines
  552–556, 808–822)**: On `observedSubmatrix 4 (by decide) {1, 3}`, a strictly complementary KKT
  solution with active set $\mathcal{A} = \{0, 1, 2\}$ has a surjective ($2 \times 3$ full-row-rank)
  active submatrix $N_{\mathcal{A}}$ yet violates `HoldsSOSC`
  (`errata_prop34_observedSubmatrix_four_fullRowRank`). Full column rank
  (`Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin`) yields the intended
  scaling bounds in `centralPath_iterate_scaling_bounds`.
- **Section 3.3, Definition 3.5, Eq. (3.26) (`arXiv:2502.04217v1`, lines 658–659)**: Lines
  658–659 print $\|\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_1\| \le C\mu$ and
  $\|\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_2\| \le C\mu$ with swapped signs on
  $\boldsymbol{\beta}$ relative to $\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_1 =
  \boldsymbol{0}$ and $\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_2 = \boldsymbol{0}$ in
  Eqs. (3.12), (3.14), and (3.23). On `realIdftMatrix 2`, the literal swapped residuals
  (`SatisfiesLiteralPaperCentrality`) admit iterates with $s_{1,0} = \mu$ on $\mathcal{I}_+$ and
  exclude true barrier solutions of Eq. (3.23) for $\mu \in (0, 1/2)$
  (`errata_def35_swapped_signs_counterexample`). `SatisfiesCentrality` uses the matching primal
  residuals $\boldsymbol{z} + \boldsymbol{\beta} - \boldsymbol{s}_1$ and
  $\boldsymbol{z} - \boldsymbol{\beta} - \boldsymbol{s}_2$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_04217

/-! ### 1. Asymptotic Central-Path Scaling Bounds and Diagonal Scaling Speeds -/

private lemma sum_partition_signVarSets {n : ℕ} (β : Fin n → ℝ) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ i ∈ posVarSet β, f i) + (∑ i ∈ negVarSet β, f i) + (∑ i ∈ zeroVarSet β, f i) := by
  obtain ⟨hd12, hd13, hd23⟩ := signVarSets_disjoint β
  rw [← posVarSet_union_negVarSet_union_zeroVarSet β,
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd13, hd23⟩), Finset.sum_union hd12]

private lemma sum_abs_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ s, |u i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, u i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ |u i|)
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs

private lemma sum_sq_mulVec_le_entry_l1_sq {obs : Type*} [Fintype obs] {n : ℕ}
    (Mperp : Matrix obs (Fin n) ℝ) (u : Fin n → ℝ) :
    ∑ r, ((Mperp *ᵥ u) r) ^ 2 ≤ ((∑ r, ∑ j, |Mperp r j|) * (∑ j, |u j|)) ^ 2 := by
  have hl2_le_l1 : ∑ r, ((Mperp *ᵥ u) r) ^ 2 ≤ (∑ r, |(Mperp *ᵥ u) r|) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun r' _ ↦ abs_nonneg ((Mperp *ᵥ u) r')) (Finset.mem_univ r))
      (abs_nonneg _)
  have hl1_le : ∑ r, |(Mperp *ᵥ u) r| ≤ (∑ r, ∑ j, |Mperp r j|) * (∑ j, |u j|) := calc
    ∑ r, |(Mperp *ᵥ u) r| ≤ ∑ r, ∑ j, |Mperp r j| * |u j| := Finset.sum_le_sum fun r _ ↦ by
        simpa [Matrix.mulVec, dotProduct, abs_mul] using
          Finset.abs_sum_le_sum_abs (fun j ↦ Mperp r j * u j) Finset.univ
    _ = ∑ j, (∑ r, |Mperp r j|) * |u j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, (∑ r, ∑ j', |Mperp r j'|) * |u j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun r _ ↦
          Finset.single_le_sum (fun j' _ ↦ abs_nonneg (Mperp r j')) (Finset.mem_univ j))
          (abs_nonneg _)
    _ = (∑ r, ∑ j', |Mperp r j'|) * (∑ j, |u j|) := (Finset.mul_sum _ _ _).symm
  exact hl2_le_l1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1_le 2)

private lemma activeSubmatrix_coercive_of_scs_fullColRank {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ α > 0, ∀ dβ : Fin n → ℝ, (∀ i ∈ zeroVarSet βStar, dβ i = 0) →
      α * (∑ i ∈ activeVarSet βStar, dβ i ^ 2) ≤ ∑ r, ((Mperp *ᵥ dβ) r) ^ 2 := by
  have hSOSC := (slackQP_holdsSOSC_of_scs_fullColRank hlam hKKT hSCS hRank).2.1
  rw [holdsSOSC_def] at hSOSC
  obtain ⟨α, hα, hα_ineq⟩ := hSOSC y₁Star y₂Star ν₁Star ν₂Star hKKT
  obtain ⟨hPosChar, hNegChar, -⟩ := scs_multiplier_characterization hlam hKKT hSCS
  refine ⟨α, hα, fun dβ hdβ0 ↦ ?_⟩
  let dz : Fin n → ℝ := fun i ↦
    if i ∈ posVarSet βStar then dβ i else if i ∈ negVarSet βStar then -dβ i else 0
  let ds₁ : Fin n → ℝ := dz + dβ; let ds₂ : Fin n → ℝ := dz - dβ
  have hAct0 : ∀ j ∈ activeIneqSet s₁Star s₂Star, Sum.elim ds₁ ds₂ j = 0 := by
    intro j hj; rw [mem_activeIneqSet] at hj
    have hz_of : ∀ {i}, i ∉ posVarSet βStar → i ∉ negVarSet βStar → dβ i = 0 :=
      fun {i} hp hn ↦ hdβ0 i <| notMem_activeVarSet_iff.1 <| by
        simpa only [← posVarSet_union_negVarSet, Finset.mem_union] using not_or.2 ⟨hp, hn⟩
    cases j with
    | inl i =>
      simp only [Sum.elim_inl] at hj ⊢
      by_cases hpos : i ∈ posVarSet βStar
      · have hs1 := (hPosChar i hpos).2.2.1; rw [mem_posVarSet] at hpos; linarith
      · by_cases hneg : i ∈ negVarSet βStar
        · simp only [ds₁, dz, Pi.add_apply, hpos, hneg, ↓reduceIte]; ring
        · simp only [ds₁, dz, Pi.add_apply, hpos, hneg, ↓reduceIte, hz_of hpos hneg]; ring
    | inr i =>
      simp only [Sum.elim_inr] at hj ⊢
      by_cases hpos : i ∈ posVarSet βStar
      · simp only [ds₂, dz, Pi.sub_apply, hpos, ↓reduceIte]; ring
      · by_cases hneg : i ∈ negVarSet βStar
        · have hs2 := (hNegChar i hneg).2.2.2; rw [mem_negVarSet] at hneg; linarith
        · simp only [ds₂, dz, Pi.sub_apply, hpos, hneg, ↓reduceIte, hz_of hpos hneg]; ring
  have hineq := hα_ineq dβ dz ds₁ ds₂
    ((inCriticalCone_def Mperp b lam βStar zStar s₁Star s₂Star dβ dz ds₁ ds₂).2
      ⟨by ext i; simp [ds₁], by ext i; simp [ds₂],
        fun j hj ↦ hAct0 j (mem_strictActiveIneqSet.1 hj).1, fun j hj _ ↦ by rw [hAct0 j hj]⟩)
  have hsub : ∑ i ∈ activeVarSet βStar, dβ i ^ 2 ≤ ∑ i, dβ i ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (dβ i)
  have hdz_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (dz i)
  have hds1_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (ds₁ i)
  have hds2_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (ds₂ i)
  nlinarith

private lemma mul_le_quarter_add_of_sq_le {A Z Q K₁ K_Z w : ℝ}
    (hZ : 0 ≤ Z) (hQ : 0 ≤ Q) (hK₁ : 0 < K₁) (hKZ : 0 ≤ K_Z) (hw : 0 ≤ w)
    (hsq : A ^ 2 ≤ K₁ * Q + (K_Z * Z) ^ 2) :
    A * w ≤ (1 / 4 : ℝ) * Q + K₁ * w ^ 2 + K_Z * Z * w := by
  by_cases hle : A ≤ K_Z * Z
  · have hpos_rhs : 0 ≤ (1 / 4 : ℝ) * Q + K₁ * w ^ 2 := by positivity
    nlinarith
  · push Not at hle
    let d : ℝ := A - K_Z * Z
    have hd_sq : d ^ 2 ≤ K₁ * Q := by
      have hexp : A ^ 2 = d ^ 2 + 2 * d * (K_Z * Z) + (K_Z * Z) ^ 2 := by simp only [d]; ring
      nlinarith [mul_nonneg hKZ hZ]
    have hstep : d * w ≤ (1 / 4 : ℝ) * Q + K₁ * w ^ 2 := by
      have hyoung : 0 ≤ 4 * K₁ * ((1 / 4 : ℝ) * Q + K₁ * w ^ 2 - d * w) := by
        nlinarith [sq_nonneg (d - 2 * K₁ * w)]
      nlinarith
    simp only [d] at hstep; linarith

private lemma dotProduct_le_mul_sum_abs {n : ℕ} (u v : Fin n → ℝ) {B : ℝ}
    (hv : ∀ i, |v i| ≤ B) : u ⬝ᵥ v ≤ B * ∑ i, |u i| := by
  rw [Finset.mul_sum]; simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc u i * v i ≤ |u i| * |v i| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |u i| * B := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = B * |u i| := mul_comm _ _

private lemma dotProduct_le_card_mul {n : ℕ} (u v : Fin n → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hu : ∀ i, |u i| ≤ A) (hv : ∀ i, |v i| ≤ B) :
    u ⬝ᵥ v ≤ (n : ℝ) * (A * B) := by
  calc u ⬝ᵥ v ≤ ∑ _i : Fin n, A * B := Finset.sum_le_sum fun i _ ↦
        (by rw [← abs_mul]; exact le_abs_self _ : u i * v i ≤ |u i| * |v i|).trans
          (mul_le_mul (hu i) (hv i) (abs_nonneg _) hA)
    _ = (n : ℝ) * (A * B) := by simp [nsmul_eq_mul]

private lemma centralPath_residual_bounds {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ} (hC : 0 < C)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (hCent : SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂) (i : Fin n) :
    let μ := dualityMeasure s₁ s₂ ν₁ ν₂
    |(z + β - s₁) i| ≤ C * μ ∧ |(z - β - s₂) i| ≤ C * μ ∧
    |(Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) i| ≤ 2 * C * μ ∧
    |((fun _ : Fin n ↦ lam) - ν₁ - ν₂) i| ≤ 2 * C * μ := by
  rcases (satisfiesCentrality_def Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂).1 hCent with
    ⟨hGrad_le, hrp1_le, hrp2_le, hpos_all, -⟩
  set μ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hμ_nn : 0 ≤ μ := dualityMeasure_nonneg
    (fun j ↦ (hpos_all j).1.le) (fun j ↦ (hpos_all j).2.1.le)
    (fun j ↦ (hpos_all j).2.2.1.le) (fun j ↦ (hpos_all j).2.2.2.le)
  have h2Cμ : 0 ≤ 2 * C * μ := by positivity
  have hGrad_sq :
      (∑ j, (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) j ^ 2) +
      (∑ j, ((fun _ : Fin n ↦ lam) - y₁ - y₂) j ^ 2) +
      (∑ j, (y₁ - ν₁) j ^ 2) + (∑ j, (y₂ - ν₂) j ^ 2) ≤ (C * μ) ^ 2 := by
    rw [← sq_primalGradNorm Mperp b lam β z s₁ s₂ y₁ y₂ ν₁ ν₂]
    exact pow_le_pow_left₀ (primalGradNorm_nonneg _ _ _ _ _ _ _ _ _ _ _) hGrad_le 2
  have hi1 := Finset.single_le_sum
    (fun j _ ↦ sq_nonneg ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) j)) (Finset.mem_univ i)
  have hi2 := Finset.single_le_sum
    (fun j _ ↦ sq_nonneg (((fun _ : Fin n ↦ lam) - y₁ - y₂) j)) (Finset.mem_univ i)
  have hi3 := Finset.single_le_sum (fun j _ ↦ sq_nonneg ((y₁ - ν₁) j)) (Finset.mem_univ i)
  have hi4 := Finset.single_le_sum (fun j _ ↦ sq_nonneg ((y₂ - ν₂) j)) (Finset.mem_univ i)
  have hg1_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    sq_nonneg ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) j)
  have hg2_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    sq_nonneg (((fun _ : Fin n ↦ lam) - y₁ - y₂) j)
  have hrt1 : |(Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) i| ≤ 2 * C * μ := by
    have heq : (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) i =
        (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) i + (y₁ - ν₁) i - (y₂ - ν₂) i := by
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hsq : ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) i + (y₁ - ν₁) i - (y₂ - ν₂) i) ^ 2 ≤
        (2 * C * μ) ^ 2 := by
      nlinarith [sq_nonneg ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) i - (y₁ - ν₁) i),
        sq_nonneg ((Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - y₁ + y₂) i + (y₂ - ν₂) i),
        sq_nonneg ((y₁ - ν₁) i + (y₂ - ν₂) i)]
    rw [heq]; exact abs_le.2 (abs_le_of_sq_le_sq' hsq h2Cμ)
  have hrt2 : |((fun _ : Fin n ↦ lam) - ν₁ - ν₂) i| ≤ 2 * C * μ := by
    have heq : ((fun _ : Fin n ↦ lam) - ν₁ - ν₂) i =
        ((fun _ : Fin n ↦ lam) - y₁ - y₂) i + (y₁ - ν₁) i + (y₂ - ν₂) i := by
      simp only [Pi.sub_apply]; ring
    have hsq : (((fun _ : Fin n ↦ lam) - y₁ - y₂) i + (y₁ - ν₁) i + (y₂ - ν₂) i) ^ 2 ≤
        (2 * C * μ) ^ 2 := by
      nlinarith [sq_nonneg (((fun _ : Fin n ↦ lam) - y₁ - y₂) i - (y₁ - ν₁) i),
        sq_nonneg (((fun _ : Fin n ↦ lam) - y₁ - y₂) i - (y₂ - ν₂) i),
        sq_nonneg ((y₁ - ν₁) i - (y₂ - ν₂) i)]
    rw [heq]; exact abs_le.2 (abs_le_of_sq_le_sq' hsq h2Cμ)
  exact ⟨(abs_apply_le_eucNorm _ i).trans hrp1_le,
    (abs_apply_le_eucNorm _ i).trans hrp2_le, hrt1, hrt2⟩

private lemma centralPath_perturbed_energy_eq {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam : ℝ}
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (β z s₁ s₂ ν₁ ν₂ : Fin n → ℝ) :
    (∑ r, ((Mperp *ᵥ (β - βStar)) r) ^ 2) + (s₁ ⬝ᵥ ν₁Star + s₂ ⬝ᵥ ν₂Star) +
        (s₁Star ⬝ᵥ ν₁ + s₂Star ⬝ᵥ ν₂) =
      (2 * (n : ℝ)) * dualityMeasure s₁ s₂ ν₁ ν₂ +
        (β - βStar) ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) +
        (z - zStar) ⬝ᵥ ((fun _ : Fin n ↦ lam) - ν₁ - ν₂) +
        (z + β - s₁) ⬝ᵥ (ν₁ - ν₁Star) + (z - β - s₂) ⬝ᵥ (ν₂ - ν₂Star) := by
  rcases (isKKTSolution_def Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star ν₁Star ν₂Star).1 hKKT with
    ⟨hg1S, hg2S, hg3S, hg4S, hp1S, hp2S, -, -, hc1S, -, -, hc2S⟩
  have heq_rt1 : Mperpᵀ *ᵥ (Mperp *ᵥ (β - βStar)) - (ν₁ - ν₁Star) + (ν₂ - ν₂Star) =
      Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂ := by
    have hMdiff : Mperp *ᵥ (β - βStar) = (Mperp *ᵥ β - b) - (Mperp *ᵥ βStar - b) := by
      rw [Matrix.mulVec_sub]; abel
    rw [hMdiff, Matrix.mulVec_sub]; ext i
    have e1 := congr_fun hg1S i; have e3 := congr_fun hg3S i; have e4 := congr_fun hg4S i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e3 e4 ⊢; linarith
  have heq_rt2 : -(ν₁ - ν₁Star) - (ν₂ - ν₂Star) = (fun _ : Fin n ↦ lam) - ν₁ - ν₂ := by
    ext i; have e2 := congr_fun hg2S i; have e3 := congr_fun hg3S i; have e4 := congr_fun hg4S i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at e2 e3 e4 ⊢; linarith
  have heq_rp1 : (z - zStar) + (β - βStar) = (s₁ - s₁Star) + (z + β - s₁) := by
    ext i; have eS := congr_fun hp1S i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at eS ⊢; linarith
  have heq_rp2 : (z - zStar) - (β - βStar) = (s₂ - s₂Star) + (z - β - s₂) := by
    ext i; have eS := congr_fun hp2S i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at eS ⊢; linarith
  have hdot_lin : (β - βStar) ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) +
      (z - zStar) ⬝ᵥ ((fun _ : Fin n ↦ lam) - ν₁ - ν₂) =
      (∑ r, ((Mperp *ᵥ (β - βStar)) r) ^ 2) -
        ((z - zStar) + (β - βStar)) ⬝ᵥ (ν₁ - ν₁Star) -
        ((z - zStar) - (β - βStar)) ⬝ᵥ (ν₂ - ν₂Star) := by
    rw [← heq_rt1, ← heq_rt2]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, add_dotProduct, sub_dotProduct,
      dotProduct_transpose_mulVec_self Mperp (β - βStar)]
    ring
  have h2nμ : s₁ ⬝ᵥ ν₁ + s₂ ⬝ᵥ ν₂ = (2 * (n : ℝ)) * dualityMeasure s₁ s₂ ν₁ ν₂ := by
    rw [dotProduct_comm s₁ ν₁, dotProduct_comm s₂ ν₂, ← mul_dualityMeasure_eq]
  rw [heq_rp1, heq_rp2] at hdot_lin
  simp only [add_dotProduct, sub_dotProduct, dotProduct_sub, hc1S, hc2S] at hdot_lin ⊢; linarith

private lemma centralPath_primal_step_bounds {obs : Type*} [Fintype obs] {n : ℕ}
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ η α : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hα : 0 < α)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hη_le : ∀ i, η ≤ s₁Star i + ν₁Star i ∧ η ≤ s₂Star i + ν₂Star i)
    (hCoerc : ∀ dβ : Fin n → ℝ, (∀ i ∈ zeroVarSet βStar, dβ i = 0) →
      α * (∑ i ∈ activeVarSet βStar, dβ i ^ 2) ≤ ∑ r, ((Mperp *ᵥ dβ) r) ^ 2)
    {β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ}
    (hCent : SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂) :
    let μ := dualityMeasure s₁ s₂ ν₁ ν₂
    let S_small := (∑ i ∈ posVarSet βStar, s₂ i) + (∑ i ∈ negVarSet βStar, s₁ i) +
      ∑ i ∈ zeroVarSet βStar, (s₁ i + s₂ i)
    let A₁ := ∑ i ∈ activeVarSet βStar, |(β - βStar) i|
    let Z₁ := ∑ i ∈ zeroVarSet βStar, |(β - βStar) i|
    let K₁ := 2 * (n : ℝ) / α
    let K_Z := K₁ * (∑ r : obs, ∑ j : Fin n, |Mperp r j|) ^ 2 + 1
    0 ≤ S_small ∧ η * S_small ≤ s₁ ⬝ᵥ ν₁Star + s₂ ⬝ᵥ ν₂Star ∧
    Z₁ ≤ S_small + (n : ℝ) * C * μ ∧ ∑ i, |(β - βStar) i| = A₁ + Z₁ ∧
    ∑ i, |(z - zStar) i| ≤ A₁ + 2 * S_small + 2 * (n : ℝ) * C * μ ∧
    A₁ ^ 2 ≤ K₁ * (∑ r, ((Mperp *ᵥ (β - βStar)) r) ^ 2) + (K_Z * Z₁) ^ 2 := by
  dsimp only
  obtain ⟨hPosChar, hNegChar, hZeroChar⟩ := scs_multiplier_characterization hlam hKKT hSCS
  rcases (isKKTSolution_def Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star ν₁Star ν₂Star).1 hKKT with
    ⟨-, -, -, -, hp1S, hp2S, -, hν1S_nn, -, -, hν2S_nn, -⟩
  have hpos_all := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have hres := centralPath_residual_bounds hC hCent
  set μ := dualityMeasure s₁ s₂ ν₁ ν₂
  set S_small := (∑ i ∈ posVarSet βStar, s₂ i) + (∑ i ∈ negVarSet βStar, s₁ i) +
    ∑ i ∈ zeroVarSet βStar, (s₁ i + s₂ i)
  set Δβ : Fin n → ℝ := β - βStar; set Δz : Fin n → ℝ := z - zStar
  have hp_s_nn := Finset.sum_nonneg fun i (_ : i ∈ posVarSet βStar) ↦ (hpos_all i).2.1.le
  have hn_s_nn := Finset.sum_nonneg fun i (_ : i ∈ negVarSet βStar) ↦ (hpos_all i).1.le
  have hz_s_nn := Finset.sum_nonneg fun i (_ : i ∈ zeroVarSet βStar) ↦
    add_nonneg (hpos_all i).1.le (hpos_all i).2.1.le
  have hS_nn : 0 ≤ S_small := by linarith
  have hη_S : η * S_small ≤ s₁ ⬝ᵥ ν₁Star + s₂ ⬝ᵥ ν₂Star := by
    have hcomb : s₁ ⬝ᵥ ν₁Star + s₂ ⬝ᵥ ν₂Star = ∑ i, (s₁ i * ν₁Star i + s₂ i * ν₂Star i) := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
    rw [hcomb, sum_partition_signVarSets βStar]
    have hp : η * (∑ i ∈ posVarSet βStar, s₂ i) ≤
        ∑ i ∈ posVarSet βStar, (s₁ i * ν₁Star i + s₂ i * ν₂Star i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hs2_0 := (hPosChar i hi).2.2.2
      nlinarith [(hη_le i).2, (hpos_all i).1.le, (hpos_all i).2.1.le, hν1S_nn i]
    have hn1 : η * (∑ i ∈ negVarSet βStar, s₁ i) ≤
        ∑ i ∈ negVarSet βStar, (s₁ i * ν₁Star i + s₂ i * ν₂Star i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hs1_0 := (hNegChar i hi).2.2.1
      nlinarith [(hη_le i).1, (hpos_all i).1.le, (hpos_all i).2.1.le, hν2S_nn i]
    have hz0 : η * (∑ i ∈ zeroVarSet βStar, (s₁ i + s₂ i)) ≤
        ∑ i ∈ zeroVarSet βStar, (s₁ i * ν₁Star i + s₂ i * ν₂Star i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      obtain ⟨-, -, -, hs1_0, hs2_0⟩ := hZeroChar i hi
      nlinarith [(hη_le i).1, (hη_le i).2, (hpos_all i).1.le, (hpos_all i).2.1.le]
    linarith
  have heq_rp1 : ∀ i, Δz i + Δβ i = (s₁ i - s₁Star i) + (z + β - s₁) i := fun i ↦ by
    have eS := congr_fun hp1S i
    simp only [Δz, Δβ, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at eS ⊢; linarith
  have heq_rp2 : ∀ i, Δz i - Δβ i = (s₂ i - s₂Star i) + (z - β - s₂) i := fun i ↦ by
    have eS := congr_fun hp2S i
    simp only [Δz, Δβ, Pi.sub_apply, Pi.zero_apply] at eS ⊢; linarith
  have hZero_pt : ∀ i ∈ zeroVarSet βStar,
      |Δβ i| ≤ (s₁ i + s₂ i) + C * μ ∧ |Δz i| ≤ (s₁ i + s₂ i) + C * μ := fun i hi ↦ by
    obtain ⟨-, -, -, hs1_0, hs2_0⟩ := hZeroChar i hi
    have e1 := heq_rp1 i; have e2 := heq_rp2 i
    have h1a := abs_le.1 (hres i).1; have h2a := abs_le.1 (hres i).2.1
    have hs1p := (hpos_all i).1; have hs2p := (hpos_all i).2.1
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hμ_nn : 0 ≤ μ := dualityMeasure_nonneg
    (fun j ↦ (hpos_all j).1.le) (fun j ↦ (hpos_all j).2.1.le)
    (fun j ↦ (hpos_all j).2.2.1.le) (fun j ↦ (hpos_all j).2.2.2.le)
  have hCμ_nn : 0 ≤ C * μ := mul_nonneg hC.le hμ_nn
  have hcm_z : ((zeroVarSet βStar).card : ℝ) * (C * μ) ≤ (n : ℝ) * (C * μ) :=
    mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) hCμ_nn
  have hZ1_le : ∑ i ∈ zeroVarSet βStar, |Δβ i| ≤ S_small + (n : ℝ) * C * μ := by
    have hs := Finset.sum_le_sum fun i hi ↦ (hZero_pt i hi).1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs; linarith
  have hZ_dz_le : ∑ i ∈ zeroVarSet βStar, |Δz i| ≤ S_small + (n : ℝ) * C * μ := by
    have hs := Finset.sum_le_sum fun i hi ↦ (hZero_pt i hi).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs; linarith
  obtain ⟨hd12, -, -⟩ := signVarSets_disjoint βStar
  have hsum_dβ_all : ∑ i, |Δβ i| =
      (∑ i ∈ activeVarSet βStar, |Δβ i|) + ∑ i ∈ zeroVarSet βStar, |Δβ i| := by
    rw [sum_partition_signVarSets βStar, ← posVarSet_union_negVarSet βStar, Finset.sum_union hd12]
  have hdz_tot : ∑ i, |Δz i| ≤
      (∑ i ∈ activeVarSet βStar, |Δβ i|) + 2 * S_small + 2 * (n : ℝ) * C * μ := by
    have hsum_dz_all := sum_partition_signVarSets βStar (fun i ↦ |Δz i|)
    have hp_dz : ∑ i ∈ posVarSet βStar, |Δz i| ≤
        (∑ i ∈ posVarSet βStar, |Δβ i|) + (∑ i ∈ posVarSet βStar, s₂ i) +
          ((posVarSet βStar).card : ℝ) * (C * μ) := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (hi : i ∈ posVarSet βStar) ↦ show |Δz i| ≤ |Δβ i| + s₂ i + C * μ by
          have hs2_0 := (hPosChar i hi).2.2.2; have e2 := heq_rp2 i
          have h2a := abs_le.1 (hres i).2.1; have hs2p := (hpos_all i).2.1
          exact abs_le.2 ⟨by linarith [neg_le_abs (Δβ i)], by linarith [le_abs_self (Δβ i)]⟩
    have hn_dz : ∑ i ∈ negVarSet βStar, |Δz i| ≤
        (∑ i ∈ negVarSet βStar, |Δβ i|) + (∑ i ∈ negVarSet βStar, s₁ i) +
          ((negVarSet βStar).card : ℝ) * (C * μ) := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (hi : i ∈ negVarSet βStar) ↦ show |Δz i| ≤ |Δβ i| + s₁ i + C * μ by
          have hs1_0 := (hNegChar i hi).2.2.1; have e1 := heq_rp1 i
          have h1a := abs_le.1 (hres i).1; have hs1p := (hpos_all i).1
          exact abs_le.2 ⟨by linarith [le_abs_self (Δβ i)], by linarith [neg_le_abs (Δβ i)]⟩
    have hcard_act : ((posVarSet βStar).card : ℝ) + ((negVarSet βStar).card : ℝ) ≤ n := by
      have hu : (posVarSet βStar).card + (negVarSet βStar).card = (activeVarSet βStar).card := by
        rw [← Finset.card_union_of_disjoint hd12, posVarSet_union_negVarSet]
      exact_mod_cast hu.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hcm := mul_le_mul_of_nonneg_right hcard_act hCμ_nn
    have hact_split : ∑ i ∈ activeVarSet βStar, |Δβ i| =
        (∑ i ∈ posVarSet βStar, |Δβ i|) + (∑ i ∈ negVarSet βStar, |Δβ i|) := by
      rw [← posVarSet_union_negVarSet βStar, Finset.sum_union hd12]
    linarith
  have hA1_sq : (∑ i ∈ activeVarSet βStar, |Δβ i|) ^ 2 ≤
      (2 * (n : ℝ) / α) * (∑ r, ((Mperp *ᵥ Δβ) r) ^ 2) +
        (((2 * (n : ℝ) / α) * (∑ r : obs, ∑ j : Fin n, |Mperp r j|) ^ 2 + 1) *
          (∑ i ∈ zeroVarSet βStar, |Δβ i|)) ^ 2 := by
    let Δβ_act : Fin n → ℝ := fun i ↦ if i ∈ activeVarSet βStar then Δβ i else 0
    let Δβ_zero : Fin n → ℝ := fun i ↦ if i ∈ activeVarSet βStar then 0 else Δβ i
    have hco := hCoerc Δβ_act fun i hi ↦ by
      have hna := notMem_activeVarSet_iff.2 hi; simp only [Δβ_act, hna, ↓reduceIte]
    have hsum_act_eq : ∑ i ∈ activeVarSet βStar, Δβ_act i ^ 2 =
        ∑ i ∈ activeVarSet βStar, Δβ i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp only [Δβ_act, hi, ↓reduceIte]
    rw [hsum_act_eq] at hco
    have hM_split : Mperp *ᵥ Δβ_act = Mperp *ᵥ Δβ - Mperp *ᵥ Δβ_zero := by
      have hadd : Δβ = Δβ_act + Δβ_zero := by
        ext i; simp only [Δβ_act, Δβ_zero, Pi.add_apply]; split_ifs <;> simp
      rw [hadd, Matrix.mulVec_add]; abel
    have hM_act_sq : ∑ r, ((Mperp *ᵥ Δβ_act) r) ^ 2 ≤
        2 * (∑ r, ((Mperp *ᵥ Δβ) r) ^ 2) + 2 * ∑ r, ((Mperp *ᵥ Δβ_zero) r) ^ 2 := by
      rw [hM_split]
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
        Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
          show ((Mperp *ᵥ Δβ - Mperp *ᵥ Δβ_zero) r) ^ 2 ≤
              2 * ((Mperp *ᵥ Δβ) r) ^ 2 + 2 * ((Mperp *ᵥ Δβ_zero) r) ^ 2 by
            simp only [Pi.sub_apply]
            nlinarith [sq_nonneg ((Mperp *ᵥ Δβ) r + (Mperp *ᵥ Δβ_zero) r)]
    have hZ_l1 : ∑ j : Fin n, |Δβ_zero j| = ∑ i ∈ zeroVarSet βStar, |Δβ i| := by
      rw [← Finset.sum_subset (Finset.subset_univ (zeroVarSet βStar)) fun j _ hj ↦ by
        have ha : j ∈ activeVarSet βStar := by rwa [← notMem_activeVarSet_iff, not_not] at hj
        simp only [Δβ_zero, ha, ↓reduceIte, abs_zero]]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hna := notMem_activeVarSet_iff.2 hi; simp only [Δβ_zero, hna, ↓reduceIte]
    have hM_zero_sq := sum_sq_mulVec_le_entry_l1_sq Mperp Δβ_zero
    rw [hZ_l1, mul_pow] at hM_zero_sq
    have hcard_act : ((activeVarSet βStar).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ (activeVarSet βStar)).trans_eq (Fintype.card_fin n)
    have hcs := (sum_abs_sq_le_card_mul_sum_sq (activeVarSet βStar) Δβ).trans
      (mul_le_mul_of_nonneg_right hcard_act (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    set M_sup := ∑ r : obs, ∑ j : Fin n, |Mperp r j|
    set Z₁ := ∑ i ∈ zeroVarSet βStar, |Δβ i|
    set Q := ∑ r, ((Mperp *ᵥ Δβ) r) ^ 2
    have hdiv : (∑ i ∈ activeVarSet βStar, |Δβ i|) ^ 2 ≤
        (2 * (n : ℝ) / α) * Q + ((2 * (n : ℝ) / α) * M_sup ^ 2) * Z₁ ^ 2 := by
      rw [div_mul_eq_mul_div, mul_assoc (2 * (n : ℝ) / α), div_mul_eq_mul_div, ← add_div,
        le_div_iff₀ hα]
      have hact_le : ∑ r, ((Mperp *ᵥ Δβ_act) r) ^ 2 ≤ 2 * Q + 2 * (M_sup ^ 2 * Z₁ ^ 2) := by
        linarith only [hM_act_sq, hM_zero_sq]
      have h2 := hco.trans hact_le
      have h3 := mul_le_mul_of_nonneg_right hcs hα.le
      have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
      linarith
    have hkm : 0 ≤ (2 * (n : ℝ) / α) * M_sup ^ 2 := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; positivity
    have hKZ_sq : (2 * (n : ℝ) / α) * M_sup ^ 2 ≤ ((2 * (n : ℝ) / α) * M_sup ^ 2 + 1) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg Z₁]
  exact ⟨hS_nn, hη_S, hZ1_le, hsum_dβ_all, hdz_tot, hA1_sq⟩

private lemma energy_quad_combine {Q A Z S μ M_lin M_S M_A M₀ dβ dz : ℝ}
    (hQ : Q ≤ (4 / 3 : ℝ) * M_lin * μ) (hA : A ^ 2 ≤ M_A * μ) (hZ : Z ^ 2 ≤ M_S ^ 2 * μ)
    (hdβ : dβ = A + Z) (hdz : dz ≤ A + 2 * S) (hS : S ≤ M_S * μ) (hdz_nn : 0 ≤ dz)
    (hM_lin : 0 ≤ M_lin) (hMA_nn : 0 ≤ M_A) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hM0 : M₀ = (4 / 3 : ℝ) * M_lin + 2 * M_A + 8 * M_S ^ 2 + 1) :
    Q ≤ M₀ * μ ∧ dβ ^ 2 ≤ M₀ * μ ∧ dz ^ 2 ≤ M₀ * μ := by
  have hμ_sq : μ ^ 2 ≤ μ := by nlinarith
  have hdβ_sq : dβ ^ 2 ≤ M₀ * μ := by
    have h2 : (A + Z) ^ 2 ≤ 2 * A ^ 2 + 2 * Z ^ 2 := by nlinarith [sq_nonneg (A - Z)]
    rw [hdβ, hM0]; nlinarith [mul_nonneg hM_lin hμ, mul_nonneg (sq_nonneg M_S) hμ]
  have hdz_sq : dz ^ 2 ≤ M₀ * μ := by
    have htot : dz ≤ A + 2 * M_S * μ := by linarith
    have hsq1 := pow_le_pow_left₀ hdz_nn htot 2
    have hsq2 : (A + 2 * M_S * μ) ^ 2 ≤ 2 * A ^ 2 + 8 * M_S ^ 2 * μ ^ 2 := by
      nlinarith [sq_nonneg (A - 2 * M_S * μ)]
    have hsq3 := mul_le_mul_of_nonneg_left hμ_sq (show 0 ≤ 8 * M_S ^ 2 by positivity)
    rw [hM0]; nlinarith [mul_nonneg hM_lin hμ]
  have hQ_bd : Q ≤ M₀ * μ := by
    rw [hM0]; linarith [hQ, mul_nonneg hMA_nn hμ, mul_nonneg (sq_nonneg M_S) hμ, hμ]
  exact ⟨hQ_bd, hdβ_sq, hdz_sq⟩

private lemma energy_algebra_step {nr lam C η K₁ K_Z : ℝ}
    (hnr : 0 < nr) (hlam : 0 < lam) (hC : 0 < C) (hη : 0 < η) (hK₁ : 0 < K₁) (hKZ : 0 < K_Z) :
    ∃ (μ₁ M₀ : ℝ), 0 < μ₁ ∧ 0 < M₀ ∧
      ∀ {μ Q S_dot S_small A₁ Z₁ dβ_l1 dz_l1 rt_dot rp_dot : ℝ},
        0 < μ → μ ≤ μ₁ → 0 ≤ Q → 0 ≤ S_small → 0 ≤ Z₁ → 0 ≤ dβ_l1 → 0 ≤ dz_l1 →
        η * S_small ≤ S_dot → Q + S_dot ≤ 2 * nr * μ + rt_dot + rp_dot →
        rt_dot ≤ (1 / 4 : ℝ) * Q + ((6 + 4 * K_Z) * C * μ) * S_small +
          (6 * nr + 16 * K₁ + 4 * nr * K_Z) * C ^ 2 * μ ^ 2 →
        rp_dot ≤ 2 * nr * C * lam * μ + 4 * nr * C ^ 2 * μ ^ 2 →
        Z₁ ≤ S_small + nr * C * μ → dβ_l1 = A₁ + Z₁ →
        dz_l1 ≤ A₁ + 2 * S_small + 2 * nr * C * μ → A₁ ^ 2 ≤ K₁ * Q + (K_Z * Z₁) ^ 2 →
        Q ≤ M₀ * μ ∧ dβ_l1 ^ 2 ≤ M₀ * μ ∧ dz_l1 ^ 2 ≤ M₀ * μ := by
  let μ₁ : ℝ := min 1 (η / (2 * ((6 + 4 * K_Z) * C + 1)))
  let M_lin : ℝ := 2 * nr + 2 * nr * C * lam + (10 * nr + 16 * K₁ + 4 * nr * K_Z) * C ^ 2
  let M_S : ℝ := 2 * M_lin / η + 2 * nr * C
  let M_A : ℝ := K₁ * (4 / 3 : ℝ) * M_lin + K_Z ^ 2 * M_S ^ 2
  let M₀ : ℝ := (4 / 3 : ℝ) * M_lin + 2 * M_A + 8 * M_S ^ 2 + 1
  have hM_lin : 0 < M_lin := by positivity
  have hM_S : 0 < M_S := by positivity
  have hM_A : 0 < M_A := by positivity
  refine ⟨μ₁, M₀, lt_min zero_lt_one (by positivity), by positivity, ?_⟩
  intro μ Q S_dot S_small A₁ Z₁ dβ_l1 dz_l1 rt_dot rp_dot
    hμ hμ_le_1 hQ hS_nn hZ1_nn _ hdz_nn hη_S hEn hrt hrp hZ1_le hdβ_eq hdz_le hA1_sq
  have hμ1 : μ ≤ 1 := hμ_le_1.trans (min_le_left _ _)
  have hμ_sq : μ ^ 2 ≤ μ := by nlinarith
  have habsorb : ((6 + 4 * K_Z) * C * μ) * S_small ≤ (1 / 2 : ℝ) * S_dot := by
    have hμ1_r : μ ≤ η / (2 * ((6 + 4 * K_Z) * C + 1)) := hμ_le_1.trans (min_le_right _ _)
    have hden : 0 < 2 * ((6 + 4 * K_Z) * C + 1) := by positivity
    have hcoeff : (6 + 4 * K_Z) * C * μ ≤ η / 2 := by
      have hm := (le_div_iff₀ hden).1 hμ1_r; nlinarith
    have h1 := mul_le_mul_of_nonneg_right hcoeff hS_nn
    linarith only [h1, hη_S]
  have hMain : (3 / 4 : ℝ) * Q + (1 / 2 : ℝ) * S_dot ≤ M_lin * μ := by
    have hq_le := mul_le_mul_of_nonneg_left hμ_sq
      (show 0 ≤ (10 * nr + 16 * K₁ + 4 * nr * K_Z) * C ^ 2 by positivity)
    have hMlin_eq : (2 * nr + 2 * nr * C * lam + (10 * nr + 16 * K₁ + 4 * nr * K_Z) * C ^ 2) * μ =
        M_lin * μ := by simp only [M_lin]
    have h2 : Q + S_dot ≤ (1 / 4 : ℝ) * Q + (1 / 2 : ℝ) * S_dot +
        (2 * nr + 2 * nr * C * lam) * μ +
        ((10 * nr + 16 * K₁ + 4 * nr * K_Z) * C ^ 2) * μ ^ 2 := by
      linarith only [hEn, hrt, hrp, habsorb]
    linarith only [h2, hq_le, hMlin_eq]
  have hS_dot_nn : 0 ≤ S_dot := (mul_nonneg hη.le hS_nn).trans hη_S
  have hQ_bd : Q ≤ (4 / 3 : ℝ) * M_lin * μ := by linarith only [hMain, hS_dot_nn]
  have hS_bd : S_small ≤ (2 * M_lin / η) * μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith only [hMain, hQ, hη_S]
  have hZ1_bd : Z₁ ≤ M_S * μ := by
    have hMS_eq : (2 * M_lin / η) * μ + nr * C * μ + nr * C * μ = M_S * μ := by
      simp only [M_S]; ring
    linarith only [hZ1_le, hS_bd, show 0 ≤ nr * C * μ by positivity, hMS_eq]
  have hZ1_sq : Z₁ ^ 2 ≤ M_S ^ 2 * μ :=
    ((pow_le_pow_left₀ hZ1_nn hZ1_bd 2).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hμ_sq (by positivity))
  have hA1_bd : A₁ ^ 2 ≤ M_A * μ := by
    have hKZ_Z : (K_Z * Z₁) ^ 2 ≤ K_Z ^ 2 * (M_S ^ 2 * μ) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hZ1_sq (by positivity)
    have hMA_eq : K₁ * ((4 / 3 : ℝ) * M_lin * μ) + K_Z ^ 2 * (M_S ^ 2 * μ) = M_A * μ := by
      simp only [M_A]; ring
    linarith only [hA1_sq, mul_le_mul_of_nonneg_left hQ_bd hK₁.le, hKZ_Z, hMA_eq]
  have hS_MS : S_small + nr * C * μ ≤ M_S * μ := by
    have hMS_eq : (2 * M_lin / η) * μ + 2 * nr * C * μ = M_S * μ := by simp only [M_S]; ring
    linarith only [hS_bd, show 0 ≤ nr * C * μ by positivity, hMS_eq]
  exact energy_quad_combine hQ_bd hA1_bd hZ1_sq hdβ_eq (by linarith only [hdz_le]) hS_MS hdz_nn
    hM_lin.le hM_A.le hμ.le hμ1 rfl

private lemma centralPath_linear_energy_bound {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ} (hlam : 0 < lam) (hC : 0 < C)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μ₁ M₀ : ℝ), 0 < μ₁ ∧ 0 < M₀ ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μ₁ →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∑ r, ((Mperp *ᵥ (β - βStar)) r) ^ 2 ≤ M₀ * μ) ∧
        ((∑ i, |(β - βStar) i|) ^ 2 ≤ M₀ * μ) ∧ ((∑ i, |(z - zStar) i|) ^ 2 ≤ M₀ * μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨α, hα, hCoerc⟩ := activeSubmatrix_coercive_of_scs_fullColRank hlam hKKT hSCS hRank
  rcases (isKKTSolution_def Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star ν₁Star ν₂Star).1 hKKT with
    ⟨-, hg2S, hg3S, hg4S, -, -, hs1S_nn, hν1S_nn, -, hs2S_nn, hν2S_nn, -⟩
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ min (s₁Star i + ν₁Star i) (s₂Star i + ν₂Star i))
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦
    lt_min ((holdsSCS_def s₁Star s₂Star ν₁Star ν₂Star).1 hSCS i).1
      ((holdsSCS_def s₁Star s₂Star ν₁Star ν₂Star).1 hSCS i).2
  have hη_le : ∀ i, η ≤ s₁Star i + ν₁Star i ∧ η ≤ s₂Star i + ν₂Star i := fun i ↦ by
    have hm := Finset.inf'_le (fun j ↦ min (s₁Star j + ν₁Star j) (s₂Star j + ν₂Star j))
      (Finset.mem_univ i)
    exact ⟨hm.trans (min_le_left _ _), hm.trans (min_le_right _ _)⟩
  let K₁ : ℝ := 2 * (n : ℝ) / α; have hK₁_pos : 0 < K₁ := by positivity
  let K_Z : ℝ := K₁ * (∑ r : obs, ∑ j : Fin n, |Mperp r j|) ^ 2 + 1
  have hKZ_pos : 0 < K_Z := by positivity
  obtain ⟨μ₁, M₀, hμ₁_pos, hM₀_pos, hAlg⟩ :=
    energy_algebra_step hn_pos hlam hC hη_pos hK₁_pos hKZ_pos
  refine ⟨μ₁, M₀, hμ₁_pos, hM₀_pos, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le_1
  have hμ_pos : 0 < dualityMeasure s₁ s₂ ν₁ ν₂ := hCent.dualityMeasure_pos
  set μ : ℝ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hpos_all := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have hres := centralPath_residual_bounds hC hCent
  obtain ⟨hS_nn, hη_S, hZ1_le, hsum_dβ_all, hdz_tot, hA1_sq⟩ :=
    centralPath_primal_step_bounds hlam hC hα hKKT hSCS hη_le hCoerc hCent
  set S_small := (∑ i ∈ posVarSet βStar, s₂ i) + (∑ i ∈ negVarSet βStar, s₁ i) +
    ∑ i ∈ zeroVarSet βStar, (s₁ i + s₂ i)
  set A₁ := ∑ i ∈ activeVarSet βStar, |(β - βStar) i|
  set Z₁ := ∑ i ∈ zeroVarSet βStar, |(β - βStar) i|
  set Q := ∑ r, ((Mperp *ᵥ (β - βStar)) r) ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZ1_nn : 0 ≤ Z₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hEnergy := centralPath_perturbed_energy_eq hKKT β z s₁ s₂ ν₁ ν₂
  have hsStar_ν_nn : 0 ≤ s₁Star ⬝ᵥ ν₁ + s₂Star ⬝ᵥ ν₂ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs1S_nn i) (hpos_all i).2.2.1.le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs2S_nn i) (hpos_all i).2.2.2.le)
  have hdrt1 := dotProduct_le_mul_sum_abs (β - βStar)
    (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) (fun i ↦ (hres i).2.2.1)
  rw [hsum_dβ_all] at hdrt1
  have hdrt2 := (dotProduct_le_mul_sum_abs (z - zStar)
    ((fun _ : Fin n ↦ lam) - ν₁ - ν₂) (fun i ↦ (hres i).2.2.2)).trans
    (mul_le_mul_of_nonneg_left hdz_tot (by positivity))
  have hAw := mul_le_quarter_add_of_sq_le hZ1_nn hQ_nn hK₁_pos hKZ_pos.le
    (show 0 ≤ 4 * C * μ by positivity) hA1_sq
  have hKZ_Z1 : K_Z * Z₁ * (4 * C * μ) ≤ K_Z * (S_small + (n : ℝ) * C * μ) * (4 * C * μ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ1_le hKZ_pos.le) (by positivity)
  have hdot_rt : (β - βStar) ⬝ᵥ (Mperpᵀ *ᵥ (Mperp *ᵥ β - b) - ν₁ + ν₂) +
      (z - zStar) ⬝ᵥ ((fun _ : Fin n ↦ lam) - ν₁ - ν₂) ≤
      (1 / 4 : ℝ) * Q + ((6 + 4 * K_Z) * C * μ) * S_small +
        (6 * (n : ℝ) + 16 * K₁ + 4 * (n : ℝ) * K_Z) * C ^ 2 * μ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hZ1_le (show 0 ≤ 2 * C * μ by positivity)]
  have hΔν_abs : ∀ i, |(ν₁ - ν₁Star) i| ≤ lam + 2 * C * μ ∧
      |(ν₂ - ν₂Star) i| ≤ lam + 2 * C * μ := fun i ↦ by
    have e2 := congr_fun hg2S i; have e3 := congr_fun hg3S i; have e4 := congr_fun hg4S i
    simp only [Pi.sub_apply, Pi.zero_apply] at e2 e3 e4 ⊢
    have hrt2i := abs_le.1 (hres i).2.2.2; simp only [Pi.sub_apply] at hrt2i
    have hν1p := (hpos_all i).2.2.1; have hν2p := (hpos_all i).2.2.2
    have hν1S := hν1S_nn i; have hν2S := hν2S_nn i
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hdot_rp : (z + β - s₁) ⬝ᵥ (ν₁ - ν₁Star) + (z - β - s₂) ⬝ᵥ (ν₂ - ν₂Star) ≤
      2 * (n : ℝ) * C * lam * μ + 4 * (n : ℝ) * C ^ 2 * μ ^ 2 := by
    have h1 := dotProduct_le_card_mul (z + β - s₁) (ν₁ - ν₁Star) (by positivity)
      (fun i ↦ (hres i).1) (fun i ↦ (hΔν_abs i).1)
    have h2 := dotProduct_le_card_mul (z - β - s₂) (ν₂ - ν₂Star) (by positivity)
      (fun i ↦ (hres i).2.1) (fun i ↦ (hΔν_abs i).2)
    linarith
  exact hAlg hμ_pos hμ_le_1 hQ_nn hS_nn hZ1_nn
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    hη_S (by linarith) hdot_rt hdot_rp hZ1_le hsum_dβ_all hdz_tot hA1_sq

private lemma centralPath_proximity_bound {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ} (hlam : 0 < lam) (hC : 0 < C)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ μBar > 0, ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
      SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
      dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar → ∀ i : Fin n,
        |s₁ i - s₁Star i| ≤ δ ∧ |s₂ i - s₂Star i| ≤ δ ∧
        |ν₁ i - ν₁Star i| ≤ δ ∧ |ν₂ i - ν₂Star i| ≤ δ := by
  obtain ⟨μ₁, M₀, hμ₁, hM₀, hEnergy⟩ :=
    centralPath_linear_energy_bound (γ := γ) hlam hC hKKT hSCS hRank
  rcases (isKKTSolution_def Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star ν₁Star ν₂Star).1 hKKT with ⟨hg1S, hg2S, hg3S, hg4S, hp1S, hp2S, -⟩
  let MFrobSq : ℝ := (∑ r : obs, ∑ j : Fin n, Mperp r j ^ 2) + 1
  have hMFrob : 0 < MFrobSq := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  let μBar : ℝ := min μ₁
    (min ((δ / 3) ^ 2 / M₀) (min (δ ^ 2 / (MFrobSq * M₀)) ((δ / 3) / (2 * C + 1))))
  refine ⟨μBar, lt_min hμ₁ (lt_min (by positivity) (lt_min (by positivity) (by positivity))), ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le i
  obtain ⟨hQ, hdβ_sq, hdz_sq⟩ := hEnergy β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent
    (hμ_le.trans (min_le_left _ _))
  set μ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hμ_nn : 0 ≤ μ := hCent.dualityMeasure_pos.le
  have hres := centralPath_residual_bounds hC hCent i
  have hμ_m0 : μ ≤ (δ / 3) ^ 2 / M₀ := hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_mf : μ ≤ δ ^ 2 / (MFrobSq * M₀) :=
    hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ_c : μ ≤ (δ / 3) / (2 * C + 1) :=
    hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have l1_coord : ∀ {v : Fin n → ℝ}, (∑ j, |v j|) ^ 2 ≤ M₀ * μ → |v i| ≤ δ / 3 := fun {v} hv ↦ by
    have hsq : (∑ j, |v j|) ^ 2 ≤ (δ / 3) ^ 2 := hv.trans
      ((mul_le_mul_of_nonneg_left hμ_m0 hM₀.le).trans_eq (mul_div_cancel₀ _ hM₀.ne'))
    exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)).trans
      (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hdβ_i := l1_coord hdβ_sq; have hdz_i := l1_coord hdz_sq
  have h2Cμ : 2 * C * μ ≤ δ / 3 := by
    have hden : 0 < 2 * C + 1 := by positivity
    have hm := (mul_le_mul_of_nonneg_left hμ_c hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
    linarith
  have hw_abs : |(Mperpᵀ *ᵥ (Mperp *ᵥ (β - βStar))) i| ≤ δ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r ↦ Mperp r i) (fun r ↦ (Mperp *ᵥ (β - βStar)) r)
    have hcol : ∑ r : obs, Mperp r i ^ 2 ≤ MFrobSq := by
      have hsub : ∑ r : obs, Mperp r i ^ 2 ≤ ∑ r : obs, ∑ j : Fin n, Mperp r j ^ 2 :=
        Finset.sum_le_sum fun r _ ↦
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (Mperp r j)) (Finset.mem_univ i)
      simp only [MFrobSq]; linarith
    have hw_sq : ((Mperpᵀ *ᵥ (Mperp *ᵥ (β - βStar))) i) ^ 2 ≤ δ ^ 2 := by
      have hprod_pos : 0 < MFrobSq * M₀ := mul_pos hMFrob hM₀
      have h1 : ((Mperpᵀ *ᵥ (Mperp *ᵥ (β - βStar))) i) ^ 2 ≤ (MFrobSq * M₀) * μ := by
        have hw_def : (Mperpᵀ *ᵥ (Mperp *ᵥ (β - βStar))) i =
            ∑ r : obs, Mperp r i * (Mperp *ᵥ (β - βStar)) r := by simp [Matrix.mulVec, dotProduct]
        rw [hw_def, mul_assoc]
        exact (hcs.trans (mul_le_mul_of_nonneg_right hcol
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_left hQ hMFrob.le)
      exact h1.trans ((mul_le_mul_of_nonneg_left hμ_mf hprod_pos.le).trans_eq
        (mul_div_cancel₀ _ hprod_pos.ne'))
    exact abs_le.2 (abs_le_of_sq_le_sq' hw_sq hδ.le)
  have ep1 := congr_fun hp1S i; have ep2 := congr_fun hp2S i
  have eg1 := congr_fun hg1S i; have eg2 := congr_fun hg2S i
  have eg3 := congr_fun hg3S i; have eg4 := congr_fun hg4S i
  have hMdiff : (Mperpᵀ *ᵥ (Mperp *ᵥ (β - βStar))) i =
      (Mperpᵀ *ᵥ (Mperp *ᵥ β - b)) i - (Mperpᵀ *ᵥ (Mperp *ᵥ βStar - b)) i := by
    have hsub : Mperp *ᵥ (β - βStar) = (Mperp *ᵥ β - b) - (Mperp *ᵥ βStar - b) := by
      rw [Matrix.mulVec_sub]; abel
    rw [hsub, Matrix.mulVec_sub, Pi.sub_apply]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at ep1 ep2 eg1 eg2 eg3 eg4 hdβ_i hdz_i hres
  have hb_a := abs_le.1 hdβ_i; have hz_a := abs_le.1 hdz_i
  have hrp1_a := abs_le.1 hres.1; have hrp2_a := abs_le.1 hres.2.1
  have hrt1_a := abs_le.1 hres.2.2.1; have hrt2_a := abs_le.1 hres.2.2.2
  have hw_a := abs_le.1 hw_abs; have hCμ_le : C * μ ≤ δ / 3 := by linarith [mul_nonneg hC.le hμ_nn]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

private lemma compl_pair_bounds {L₁ U₁ γ n_two μ : ℝ} (x y : ℝ)
    (hL₁ : 0 < L₁) (hU₁ : 0 < U₁) (hμ : 0 < μ) (hy : 0 < y) (hxL : L₁ ≤ x) (hxU : x ≤ U₁)
    (hprodL : γ * μ ≤ x * y) (hprodU : x * y ≤ n_two * μ) :
    let c₁ := min L₁ (γ / U₁); let c₂ := max U₁ (n_two / L₁)
    (c₁ ≤ x ∧ x ≤ c₂) ∧ (c₁ * μ ≤ y ∧ y ≤ c₂ * μ) := by
  dsimp only
  have hyL : (γ / U₁) * μ ≤ y := by rw [div_mul_eq_mul_div, div_le_iff₀ hU₁]; nlinarith
  have hyU : y ≤ (n_two / L₁) * μ := by rw [div_mul_eq_mul_div, le_div_iff₀ hL₁]; nlinarith
  exact ⟨⟨(min_le_left _ _).trans hxL, hxU.trans (le_max_left _ _)⟩,
    ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le).trans hyL,
      hyU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le)⟩⟩

/-- Uniform two-sided $\Theta(1)$ and $\Theta(\mu)$ scaling bounds across `posVarSet βStar`,
`negVarSet βStar`, and `zeroVarSet βStar` for all primal-dual iterates satisfying
`SatisfiesCentrality` with sufficiently small duality measure $\mu$, assuming strict
complementarity and full column rank of the active submatrix. -/
theorem centralPath_iterate_scaling_bounds {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar c₁ c₂ : ℝ), 0 < μBar ∧ 0 < c₁ ∧ 0 < c₂ ∧ c₁ ≤ c₂ ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∀ i ∈ posVarSet βStar,
          (c₁ ≤ s₁ i ∧ s₁ i ≤ c₂) ∧ (c₁ * μ ≤ ν₁ i ∧ ν₁ i ≤ c₂ * μ) ∧
          (c₁ * μ ≤ s₂ i ∧ s₂ i ≤ c₂ * μ) ∧ (c₁ ≤ ν₂ i ∧ ν₂ i ≤ c₂)) ∧
        (∀ i ∈ negVarSet βStar,
          (c₁ * μ ≤ s₁ i ∧ s₁ i ≤ c₂ * μ) ∧ (c₁ ≤ ν₁ i ∧ ν₁ i ≤ c₂) ∧
          (c₁ ≤ s₂ i ∧ s₂ i ≤ c₂) ∧ (c₁ * μ ≤ ν₂ i ∧ ν₂ i ≤ c₂ * μ)) ∧
        (∀ i ∈ zeroVarSet βStar,
          (c₁ * μ ≤ s₁ i ∧ s₁ i ≤ c₂ * μ) ∧ (c₁ ≤ ν₁ i ∧ ν₁ i ≤ c₂) ∧
          (c₁ * μ ≤ s₂ i ∧ s₂ i ≤ c₂ * μ) ∧ (c₁ ≤ ν₂ i ∧ ν₂ i ≤ c₂)) := by
  obtain ⟨hPosChar, hNegChar, hZeroChar⟩ := scs_multiplier_characterization hlam hKKT hSCS
  rcases (isKKTSolution_def Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star ν₁Star ν₂Star).1 hKKT with
    ⟨-, -, -, -, -, -, hs1S_nn, hν1S_nn, -, -, hν2S_nn, -⟩
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ min (s₁Star i + ν₁Star i) (s₂Star i + ν₂Star i))
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦
    lt_min ((holdsSCS_def s₁Star s₂Star ν₁Star ν₂Star).1 hSCS i).1
      ((holdsSCS_def s₁Star s₂Star ν₁Star ν₂Star).1 hSCS i).2
  have hη_le : ∀ i, η ≤ s₁Star i + ν₁Star i ∧ η ≤ s₂Star i + ν₂Star i := fun i ↦ by
    have hm := Finset.inf'_le (fun j ↦ min (s₁Star j + ν₁Star j) (s₂Star j + ν₂Star j))
      (Finset.mem_univ i)
    exact ⟨hm.trans (min_le_left _ _), hm.trans (min_le_right _ _)⟩
  let sMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (s₁Star i) (s₂Star i)) + 1
  have hsMax_le : ∀ i, s₁Star i ≤ sMax ∧ s₂Star i ≤ sMax := fun i ↦ by
    have hm := Finset.le_sup' (fun j ↦ max (s₁Star j) (s₂Star j)) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans (by linarith), (le_max_right _ _).trans (by linarith)⟩
  have hsMax_pos : 0 < sMax := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (s₁Star i) (s₂Star i)) :=
      ((hs1S_nn ⟨0, NeZero.pos n⟩).trans (le_max_left _ _)).trans
        (Finset.le_sup' (fun j ↦ max (s₁Star j) (s₂Star j)) (Finset.mem_univ ⟨0, NeZero.pos n⟩))
    linarith
  obtain ⟨μBar, hμBar_pos, hProx⟩ := centralPath_proximity_bound (γ := γ) hlam hC hKKT hSCS hRank
    (show 0 < η / 2 by positivity)
  let L₁ : ℝ := η / 2; have hL₁_pos : 0 < L₁ := by positivity
  let U₁ : ℝ := sMax + lam + η; have hU₁_pos : 0 < U₁ := by positivity
  let c₁ : ℝ := min L₁ (γ / U₁); let c₂ : ℝ := max U₁ (2 * (n : ℝ) / L₁)
  have hc₁_pos : 0 < c₁ := lt_min hL₁_pos (div_pos hγ.1 hU₁_pos)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hU₁_pos (le_max_left _ _)
  have hc₁_le_c₂ : c₁ ≤ c₂ := (min_le_left _ _).trans
    ((show L₁ ≤ U₁ by simp only [L₁, U₁]; linarith).trans (le_max_left _ _))
  refine ⟨μBar, c₁, c₂, hμBar_pos, hc₁_pos, hc₂_pos, hc₁_le_c₂, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le_bar
  have hμ_pos : 0 < dualityMeasure s₁ s₂ ν₁ ν₂ := hCent.dualityMeasure_pos
  have hCent_unfold := (satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent
  have hpos_all := hCent_unfold.2.2.2.1; have hcent_prod := hCent_unfold.2.2.2.2
  have hClose := hProx β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le_bar
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨hν1_0, hν2_lam, -, hs2_0⟩ := hPosChar i hi; obtain ⟨hds1, -, -, hdν2⟩ := hClose i
    have hs1_a := abs_le.1 hds1; have hν2_a := abs_le.1 hdν2
    have hp1 := compl_pair_bounds (s₁ i) (ν₁ i) hL₁_pos hU₁_pos hμ_pos (hpos_all i).2.2.1
      (by simp only [L₁]; linarith [(hη_le i).1]) (by simp only [U₁]; linarith [(hsMax_le i).1])
      (hcent_prod i).1 (hCent.mul_le_two_mul_n_mul_dualityMeasure i).1
    have hp2 := compl_pair_bounds (ν₂ i) (s₂ i) hL₁_pos hU₁_pos hμ_pos (hpos_all i).2.1
      (by simp only [L₁]; linarith [(hη_le i).2]) (by simp only [U₁]; linarith)
      ((hcent_prod i).2.trans_eq (mul_comm _ _))
      ((mul_comm _ _).trans_le (hCent.mul_le_two_mul_n_mul_dualityMeasure i).2)
    exact ⟨hp1.1, hp1.2, hp2.2, hp2.1⟩
  · obtain ⟨hν1_lam, hν2_0, hs1_0, -⟩ := hNegChar i hi; obtain ⟨-, hds2, hdν1, -⟩ := hClose i
    have hν1_a := abs_le.1 hdν1; have hs2_a := abs_le.1 hds2
    have hp1 := compl_pair_bounds (ν₁ i) (s₁ i) hL₁_pos hU₁_pos hμ_pos (hpos_all i).1
      (by simp only [L₁]; linarith [(hη_le i).1]) (by simp only [U₁]; linarith)
      ((hcent_prod i).1.trans_eq (mul_comm _ _))
      ((mul_comm _ _).trans_le (hCent.mul_le_two_mul_n_mul_dualityMeasure i).1)
    have hp2 := compl_pair_bounds (s₂ i) (ν₂ i) hL₁_pos hU₁_pos hμ_pos (hpos_all i).2.2.2
      (by simp only [L₁]; linarith [(hη_le i).2]) (by simp only [U₁]; linarith [(hsMax_le i).2])
      (hcent_prod i).2 (hCent.mul_le_two_mul_n_mul_dualityMeasure i).2
    exact ⟨hp1.2, hp1.1, hp2.1, hp2.2⟩
  · obtain ⟨-, -, hsum_i, hs1_0, hs2_0⟩ := hZeroChar i hi; obtain ⟨-, -, hdν1, hdν2⟩ := hClose i
    have hν1_a := abs_le.1 hdν1; have hν2_a := abs_le.1 hdν2
    have hp1 := compl_pair_bounds (ν₁ i) (s₁ i) hL₁_pos hU₁_pos hμ_pos (hpos_all i).1
      (by simp only [L₁]; linarith [(hη_le i).1]) (by simp only [U₁]; linarith [hν2S_nn i])
      ((hcent_prod i).1.trans_eq (mul_comm _ _))
      ((mul_comm _ _).trans_le (hCent.mul_le_two_mul_n_mul_dualityMeasure i).1)
    have hp2 := compl_pair_bounds (ν₂ i) (s₂ i) hL₁_pos hU₁_pos hμ_pos (hpos_all i).2.1
      (by simp only [L₁]; linarith [(hη_le i).2]) (by simp only [U₁]; linarith [hν1S_nn i])
      ((hcent_prod i).2.trans_eq (mul_comm _ _))
      ((mul_comm _ _).trans_le (hCent.mul_le_two_mul_n_mul_dualityMeasure i).2)
    exact ⟨hp1.2, hp1.1, hp2.2, hp2.1⟩

private lemma div_bounds_small_over_const {c₁ c₂ μ y x : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) (hx : 0 < x)
    (hyL : c₁ * μ ≤ y) (hyU : y ≤ c₂ * μ) (hxL : c₁ ≤ x) (hxU : x ≤ c₂) :
    (c₁ / c₂) * μ ≤ y / x ∧ y / x ≤ (c₂ / c₁) * μ := by
  have hy_nn : 0 ≤ y := (mul_pos hc₁ hμ).le.trans hyL
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hc₂ hx]
    nlinarith [mul_le_mul_of_nonneg_left hxU (mul_nonneg hc₁.le hμ.le)]
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hx hc₁]
    nlinarith [mul_le_mul_of_nonneg_right hyU hc₁.le, mul_le_mul_of_nonneg_right hxL hy_nn]

private lemma div_bounds_const_over_small {c₁ c₂ μ y x : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) (hy : 0 < y)
    (hxL : c₁ ≤ x) (hxU : x ≤ c₂) (hyL : c₁ * μ ≤ y) (hyU : y ≤ c₂ * μ) :
    (c₁ / c₂) / μ ≤ x / y ∧ x / y ≤ (c₂ / c₁) / μ := by
  refine ⟨?_, ?_⟩
  · rw [div_div, div_le_div_iff₀ (mul_pos hc₂ hμ) hy]
    nlinarith [mul_le_mul_of_nonneg_left hyU hc₁.le]
  · rw [div_div, div_le_div_iff₀ hy (mul_pos hc₁ hμ)]
    nlinarith [mul_le_mul_of_nonneg_right hyL (show 0 ≤ x by linarith)]

private lemma ratio_sum_mixed {c₁ c₂ μ s₁ ν₁ s₂ ν₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hs1 : 0 < s₁) (hs2 : 0 < s₂) (hν1 : 0 ≤ ν₁)
    (hs1b : c₁ ≤ s₁ ∧ s₁ ≤ c₂) (hν1b : c₁ * μ ≤ ν₁ ∧ ν₁ ≤ c₂ * μ)
    (hs2b : c₁ * μ ≤ s₂ ∧ s₂ ≤ c₂ * μ) (hν2b : c₁ ≤ ν₂ ∧ ν₂ ≤ c₂) :
    (((c₁ / c₂) * μ ≤ ν₁ / s₁ ∧ ν₁ / s₁ ≤ (2 * (c₂ / c₁)) * μ) ∧
      ((c₁ / c₂) / μ ≤ ν₂ / s₂ ∧ ν₂ / s₂ ≤ (2 * (c₂ / c₁)) / μ)) ∧
    ((c₁ / c₂) / μ ≤ ν₁ / s₁ + ν₂ / s₂ ∧ ν₁ / s₁ + ν₂ / s₂ ≤ (2 * (c₂ / c₁)) / μ) := by
  have r1 := div_bounds_small_over_const hc₁ hc₂ hμ hs1 hν1b.1 hν1b.2 hs1b.1 hs1b.2
  have r2 := div_bounds_const_over_small hc₁ hc₂ hμ hs2 hν2b.1 hν2b.2 hs2b.1 hs2b.2
  have hμ_inv : (c₂ / c₁) * μ ≤ (c₂ / c₁) / μ := by
    rw [le_div_iff₀ hμ]; nlinarith [show 0 ≤ c₂ / c₁ by positivity, show μ * μ ≤ 1 by nlinarith]
  have h2mul : (2 * (c₂ / c₁)) * μ = 2 * ((c₂ / c₁) * μ) := by ring
  have h2div : (2 * (c₂ / c₁)) / μ = 2 * ((c₂ / c₁) / μ) := by ring
  have h1 : 0 ≤ (c₂ / c₁) * μ := by positivity
  have h2 : 0 ≤ (c₂ / c₁) / μ := by positivity
  have h3 : 0 ≤ ν₁ / s₁ := div_nonneg hν1 hs1.le
  rw [h2mul, h2div]; exact ⟨⟨⟨r1.1, by linarith⟩, ⟨r2.1, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩

/-- Uniform two-sided $\Theta(\mu)$ and $\Theta(1/\mu)$ scaling bounds for the diagonal barrier
ratios $\nu_{1,i} / s_{1,i}$, $\nu_{2,i} / s_{2,i}$, and their sum
$\nu_{1,i} / s_{1,i} + \nu_{2,i} / s_{2,i}$ across `posVarSet βStar`, `negVarSet βStar`,
`zeroVarSet βStar`, and all coordinates $i \in \mathrm{Fin}\, n$. -/
theorem centralPath_ratio_scaling_bounds {obs : Type*} [Fintype obs] {n : ℕ} [NeZero n]
    {Mperp : Matrix obs (Fin n) ℝ} {b : obs → ℝ} {lam C γ : ℝ}
    (hlam : 0 < lam) (hC : 0 < C) (hγ : γ ∈ Set.Ioo 0 1)
    {βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin n → ℝ}
    (hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star)
    (hSCS : HoldsSCS s₁Star s₂Star ν₁Star ν₂Star)
    (hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin) :
    ∃ (μBar κ₁ κ₂ : ℝ), 0 < μBar ∧ 0 < κ₁ ∧ 0 < κ₂ ∧ κ₁ ≤ κ₂ ∧
      ∀ (β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin n → ℝ),
        SatisfiesCentrality Mperp b lam C γ β z s₁ s₂ y₁ y₂ ν₁ ν₂ →
        dualityMeasure s₁ s₂ ν₁ ν₂ ≤ μBar →
        let μ := dualityMeasure s₁ s₂ ν₁ ν₂
        (∀ i ∈ posVarSet βStar,
          (κ₁ * μ ≤ ν₁ i / s₁ i ∧ ν₁ i / s₁ i ≤ κ₂ * μ) ∧
          (κ₁ / μ ≤ ν₂ i / s₂ i ∧ ν₂ i / s₂ i ≤ κ₂ / μ)) ∧
        (∀ i ∈ negVarSet βStar,
          (κ₁ / μ ≤ ν₁ i / s₁ i ∧ ν₁ i / s₁ i ≤ κ₂ / μ) ∧
          (κ₁ * μ ≤ ν₂ i / s₂ i ∧ ν₂ i / s₂ i ≤ κ₂ * μ)) ∧
        (∀ i ∈ zeroVarSet βStar,
          (κ₁ / μ ≤ ν₁ i / s₁ i ∧ ν₁ i / s₁ i ≤ κ₂ / μ) ∧
          (κ₁ / μ ≤ ν₂ i / s₂ i ∧ ν₂ i / s₂ i ≤ κ₂ / μ)) ∧
        (∀ i : Fin n,
          κ₁ / μ ≤ ν₁ i / s₁ i + ν₂ i / s₂ i ∧ ν₁ i / s₁ i + ν₂ i / s₂ i ≤ κ₂ / μ) := by
  obtain ⟨μBar₀, c₁, c₂, hμBar₀, hc₁, hc₂, hc₁_le_c₂, hScale⟩ :=
    centralPath_iterate_scaling_bounds hlam hC hγ hKKT hSCS hRank
  let μBar : ℝ := min μBar₀ 1; let κ₁ : ℝ := c₁ / c₂; let κ₂ : ℝ := 2 * (c₂ / c₁)
  have hκ_le : κ₁ ≤ κ₂ := by
    simp only [κ₁, κ₂]; linarith [(div_le_one hc₂).2 hc₁_le_c₂, (one_le_div hc₁).2 hc₁_le_c₂]
  refine ⟨μBar, κ₁, κ₂, lt_min hμBar₀ zero_lt_one, div_pos hc₁ hc₂, by positivity, hκ_le, ?_⟩
  intro β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent hμ_le
  obtain ⟨hPos, hNeg, hZero⟩ := hScale β z s₁ s₂ y₁ y₂ ν₁ ν₂ hCent (hμ_le.trans (min_le_left _ _))
  set μ : ℝ := dualityMeasure s₁ s₂ ν₁ ν₂
  have hμ_pos : 0 < μ := hCent.dualityMeasure_pos
  have hμ1 : μ ≤ 1 := hμ_le.trans (min_le_right _ _)
  have hpos_all := ((satisfiesCentrality_def _ _ _ _ _ _ _ _ _ _ _ _ _).1 hCent).2.2.2.1
  have hPosR : ∀ i ∈ posVarSet βStar,
      ((κ₁ * μ ≤ ν₁ i / s₁ i ∧ ν₁ i / s₁ i ≤ κ₂ * μ) ∧
       (κ₁ / μ ≤ ν₂ i / s₂ i ∧ ν₂ i / s₂ i ≤ κ₂ / μ)) ∧
      (κ₁ / μ ≤ ν₁ i / s₁ i + ν₂ i / s₂ i ∧ ν₁ i / s₁ i + ν₂ i / s₂ i ≤ κ₂ / μ) := fun i hi ↦ by
    obtain ⟨hs1b, hν1b, hs2b, hν2b⟩ := hPos i hi
    exact ratio_sum_mixed hc₁ hc₂ hμ_pos hμ1 (hpos_all i).1 (hpos_all i).2.1
      (hpos_all i).2.2.1.le hs1b hν1b hs2b hν2b
  have hNegR : ∀ i ∈ negVarSet βStar,
      ((κ₁ / μ ≤ ν₁ i / s₁ i ∧ ν₁ i / s₁ i ≤ κ₂ / μ) ∧
       (κ₁ * μ ≤ ν₂ i / s₂ i ∧ ν₂ i / s₂ i ≤ κ₂ * μ)) ∧
      (κ₁ / μ ≤ ν₁ i / s₁ i + ν₂ i / s₂ i ∧ ν₁ i / s₁ i + ν₂ i / s₂ i ≤ κ₂ / μ) := fun i hi ↦ by
    obtain ⟨hs1b, hν1b, hs2b, hν2b⟩ := hNeg i hi
    have h := ratio_sum_mixed hc₁ hc₂ hμ_pos hμ1 (hpos_all i).2.1 (hpos_all i).1
      (hpos_all i).2.2.2.le hs2b hν2b hs1b hν1b
    exact ⟨⟨h.1.2, h.1.1⟩, by simpa only [add_comm] using h.2⟩
  have hZeroR : ∀ i ∈ zeroVarSet βStar,
      ((κ₁ / μ ≤ ν₁ i / s₁ i ∧ ν₁ i / s₁ i ≤ κ₂ / μ) ∧
       (κ₁ / μ ≤ ν₂ i / s₂ i ∧ ν₂ i / s₂ i ≤ κ₂ / μ)) ∧
      (κ₁ / μ ≤ ν₁ i / s₁ i + ν₂ i / s₂ i ∧ ν₁ i / s₁ i + ν₂ i / s₂ i ≤ κ₂ / μ) := fun i hi ↦ by
    obtain ⟨hs1b, hν1b, hs2b, hν2b⟩ := hZero i hi
    have r1 :=
      div_bounds_const_over_small hc₁ hc₂ hμ_pos (hpos_all i).1 hν1b.1 hν1b.2 hs1b.1 hs1b.2
    have r2 :=
      div_bounds_const_over_small hc₁ hc₂ hμ_pos (hpos_all i).2.1 hν2b.1 hν2b.2 hs2b.1 hs2b.2
    have h1div : κ₁ / μ = (c₁ / c₂) / μ := rfl
    have h2div : κ₂ / μ = 2 * ((c₂ / c₁) / μ) := by simp only [κ₂]; ring
    have h0 : 0 ≤ (c₂ / c₁) / μ := by positivity
    have h0' : 0 ≤ (c₁ / c₂) / μ := by positivity
    exact ⟨⟨⟨by rw [h1div]; exact r1.1, by rw [h2div]; linarith⟩,
      ⟨by rw [h1div]; exact r2.1, by rw [h2div]; linarith⟩⟩,
      ⟨by rw [h1div]; linarith, by rw [h2div]; linarith⟩⟩
  refine ⟨fun i hi ↦ (hPosR i hi).1, fun i hi ↦ (hNegR i hi).1,
    fun i hi ↦ (hZeroR i hi).1, fun i ↦ ?_⟩
  rcases lt_trichotomy (βStar i) 0 with hlt | heq | hgt
  · exact (hNegR i (mem_negVarSet.2 hlt)).2
  · exact (hZeroR i (mem_zeroVarSet.2 heq)).2
  · exact (hPosR i (mem_posVarSet.2 hgt)).2

/-! ### 4. Concrete Sparse-DFT Discrepancy Witnesses -/

/-- Concrete 4-point missing-signal counterexample on
`observedSubmatrix 4 (by decide) ({1, 3} : Finset (Fin 4))` with `lam = 1` and
`βStar = ![1, 1, 1, 0]`: the row-orthonormal $2 \times 4$ matrix admits a strictly complementary
solution of `IsKKTSolution` whose active submatrix $N_{\mathcal{A}}$ (`activeVarSet βStar =
{0, 1, 2}`) is surjective (full row rank), yet violates `HoldsSOSC`. -/
theorem errata_prop34_observedSubmatrix_four_fullRowRank :
    let hn : Even 4 := by decide
    let ℳ : Finset (Fin 4) := {1, 3}
    let Mperp := observedSubmatrix 4 hn ℳ
    let lam : ℝ := 1
    let βStar : Fin 4 → ℝ := ![1, 1, 1, 0]
    ∃ (b : {i : Fin 4 // i ∉ ℳ} → ℝ)
      (zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star : Fin 4 → ℝ),
      0 < lam ∧ Mperp * Mperpᵀ = 1 ∧ activeVarSet βStar = {0, 1, 2} ∧
      IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star y₁Star y₂Star ν₁Star ν₂Star ∧
      HoldsSCS s₁Star s₂Star ν₁Star ν₂Star ∧
      Function.Surjective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
      ¬ HoldsSOSC Mperp b lam βStar zStar s₁Star s₂Star := by
  dsimp only
  set hn : Even 4 := (by decide)
  set ℳ : Finset (Fin 4) := {1, 3}
  set Mperp := observedSubmatrix 4 hn ℳ
  set lam : ℝ := 1
  set βStar : Fin 4 → ℝ := ![1, 1, 1, 0]
  let b : {i : Fin 4 // i ∉ ℳ} → ℝ :=
    fun i ↦ if i.1 = 0 then 2 + Real.sqrt 2 else 2 - Real.sqrt 2
  let zStar : Fin 4 → ℝ := ![1, 1, 1, 0]; let s₁Star : Fin 4 → ℝ := ![2, 2, 2, 0]
  let s₂Star : Fin 4 → ℝ := ![0, 0, 0, 0]; let y₁Star : Fin 4 → ℝ := ![0, 0, 0, 1 / 2]
  let y₂Star : Fin 4 → ℝ := ![1, 1, 1, 1 / 2]
  have hr2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let r₀ : {i : Fin 4 // i ∉ ℳ} := ⟨0, by decide⟩; let r₂ : {i : Fin 4 // i ∉ ℳ} := ⟨2, by decide⟩
  have hobs_cases : ∀ r : {i : Fin 4 // i ∉ ℳ}, r = r₀ ∨ r = r₂ := by
    rintro ⟨i, hi⟩; fin_cases i
    · exact Or.inl rfl
    · exact absurd (by decide : (1 : Fin 4) ∈ ℳ) hi
    · exact Or.inr rfl
    · exact absurd (by decide : (3 : Fin 4) ∈ ℳ) hi
  have hsum_obs : ∀ f : {i : Fin 4 // i ∉ ℳ} → ℝ, ∑ r, f r = f r₀ + f r₂ := fun f ↦ by
    have huniv : (Finset.univ : Finset {i : Fin 4 // i ∉ ℳ}) = {r₀, r₂} := by
      ext r; simp [hobs_cases r]
    rw [huniv, Finset.sum_pair (by decide)]
  have hM_r0 : ∀ j : Fin 4,
      Mperp r₀ j = (![(1 / 2 : ℝ), 1 / 2, Real.sqrt 2 / 2, 0] : Fin 4 → ℝ) j := fun j ↦ by
    change observedSubmatrix 4 hn ℳ r₀ j = _
    rw [observedSubmatrix_apply, realIdftMatrix_four_eq hn]; fin_cases j <;> rfl
  have hM_r2 : ∀ j : Fin 4,
      Mperp r₂ j = (![(1 / 2 : ℝ), 1 / 2, -(Real.sqrt 2 / 2), 0] : Fin 4 → ℝ) j := fun j ↦ by
    change observedSubmatrix 4 hn ℳ r₂ j = _
    rw [observedSubmatrix_apply, realIdftMatrix_four_eq hn]; fin_cases j <;> rfl
  have hAct_eq : activeVarSet βStar = {0, 1, 2} := by
    ext j; fin_cases j <;> simp [βStar, mem_activeVarSet]
  have hdiff_r0 : (Mperp *ᵥ βStar - b) r₀ = -1 - Real.sqrt 2 / 2 := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hM_r0, βStar, b, r₀]
    norm_num; ring
  have hdiff_r2 : (Mperp *ᵥ βStar - b) r₂ = -1 + Real.sqrt 2 / 2 := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hM_r2, βStar, b, r₂]
    norm_num; ring
  have hKKT : IsKKTSolution Mperp b lam βStar zStar s₁Star s₂Star
      y₁Star y₂Star y₁Star y₂Star := by
    rw [isKKTSolution_def]
    refine ⟨?_, ?_, sub_self _, sub_self _, ?_, ?_,
      fun j ↦ by fin_cases j <;> simp [s₁Star],
      fun j ↦ by fin_cases j <;> simp [y₁Star],
      by simp [dotProduct, Fin.sum_univ_four, s₁Star, y₁Star],
      fun j ↦ by fin_cases j <;> simp [s₂Star],
      fun j ↦ by fin_cases j <;> simp [y₂Star],
      by simp [dotProduct, Fin.sum_univ_four, s₂Star, y₂Star]⟩
    · ext j
      have hm : (Mperpᵀ *ᵥ (Mperp *ᵥ βStar - b)) j =
          Mperp r₀ j * (-1 - Real.sqrt 2 / 2) + Mperp r₂ j * (-1 + Real.sqrt 2 / 2) := by
        rw [Matrix.mulVec, dotProduct, hsum_obs]
        simp only [Matrix.transpose_apply, hdiff_r0, hdiff_r2]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hm, hM_r0, hM_r2]
      fin_cases j <;> simp [y₁Star, y₂Star]
      · ring
      · ring
      · linear_combination -(1 / 2 : ℝ) * hr2_sq
    · ext j; simp only [Pi.sub_apply, Pi.zero_apply, lam]
      fin_cases j <;> simp [y₁Star, y₂Star]; norm_num
    · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      fin_cases j <;> simp [zStar, βStar, s₁Star]
      · norm_num
      · norm_num
      · norm_num
    · ext j; simp only [Pi.sub_apply, Pi.zero_apply]; fin_cases j <;> simp [zStar, βStar, s₂Star]
  have hSCS : HoldsSCS s₁Star s₂Star y₁Star y₂Star := by
    rw [holdsSCS_def]; intro j; fin_cases j <;> simp [s₁Star, s₂Star, y₁Star, y₂Star]
  have hSurj : Function.Surjective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin := by
    intro w
    let v : {j : Fin 4 // j ∈ activeVarSet βStar} → ℝ := fun c ↦
      if c.1 = 0 then w r₀ + w r₂ else if c.1 = 2 then (Real.sqrt 2 / 2) * (w r₀ - w r₂) else 0
    refine ⟨v, ?_⟩; ext r; change (activeSubmatrix Mperp (activeVarSet βStar) *ᵥ v) r = w r
    simp only [Matrix.mulVec, dotProduct, activeSubmatrix_apply]
    rw [Finset.sum_coe_sort (activeVarSet βStar) (fun j ↦ Mperp r j * (if j = 0 then w r₀ + w r₂
        else if j = 2 then (Real.sqrt 2 / 2) * (w r₀ - w r₂) else 0)), hAct_eq]
    have hsum3 : ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)),
        Mperp r j * (if j = 0 then w r₀ + w r₂
          else if j = 2 then (Real.sqrt 2 / 2) * (w r₀ - w r₂) else 0) =
        Mperp r 0 * (w r₀ + w r₂) + Mperp r 2 * ((Real.sqrt 2 / 2) * (w r₀ - w r₂)) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Fin.reduceEq, ↓reduceIte]; ring
    rw [hsum3]; rcases hobs_cases r with rfl | rfl
    · simp only [hM_r0, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination (1 / 4 : ℝ) * (w r₀ - w r₂) * hr2_sq
    · simp only [hM_r2, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination -(1 / 4 : ℝ) * (w r₀ - w r₂) * hr2_sq
  have hNotSOSC : ¬ HoldsSOSC Mperp b lam βStar zStar s₁Star s₂Star := by
    rw [holdsSOSC_def]; intro hSOSC
    obtain ⟨α, hα, hα_ineq⟩ := hSOSC y₁Star y₂Star y₁Star y₂Star hKKT
    let dβ : Fin 4 → ℝ := ![1, -1, 0, 0]; let ds₁ : Fin 4 → ℝ := ![2, -2, 0, 0]
    let ds₂ : Fin 4 → ℝ := ![0, 0, 0, 0]
    have hAct_ds0 : ∀ j ∈ activeIneqSet s₁Star s₂Star, Sum.elim ds₁ ds₂ j = 0 := by
      intro j hj; rw [mem_activeIneqSet] at hj
      cases j with
      | inl k => fin_cases k <;> simp [s₁Star, ds₁] at hj ⊢
      | inr k => fin_cases k <;> simp [ds₂]
    have hCone : InCriticalCone Mperp b lam βStar zStar s₁Star s₂Star dβ dβ ds₁ ds₂ := by
      rw [inCriticalCone_def]
      refine ⟨?_, ?_, fun j hj ↦ hAct_ds0 j (mem_strictActiveIneqSet.1 hj).1,
        fun j hj _ ↦ by rw [hAct_ds0 j hj]⟩
      · ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; fin_cases k <;>
          simp [dβ, ds₁] <;> norm_num
      · ext k; simp only [Pi.sub_apply, Pi.zero_apply]; fin_cases k <;> simp [dβ, ds₂]
    have hineq := hα_ineq dβ dβ ds₁ ds₂ hCone
    have hrhs : ∑ r, ((Mperp *ᵥ dβ) r) ^ 2 = 0 := by
      rw [hsum_obs]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hM_r0, hM_r2, dβ]
    have hlhs : ∑ i, dβ i ^ 2 + ∑ i, dβ i ^ 2 + ∑ i, ds₁ i ^ 2 + ∑ i, ds₂ i ^ 2 = 12 := by
      simp [Fin.sum_univ_four, dβ, ds₁, ds₂]; norm_num
    rw [hrhs, hlhs] at hineq; linarith
  exact ⟨b, zStar, s₁Star, s₂Star, y₁Star, y₂Star, y₁Star, y₂Star,
    zero_lt_one, observedSubmatrix_mul_transpose 4 hn ℳ, hAct_eq, hKKT, hSCS, hSurj, hNotSOSC⟩

/-- Concrete 2-point real-DFT counterexample (`Mperp = realIdftMatrix 2 (by decide)`, `lam = 1`,
`b = Mperp *ᵥ ![2, 0]`, `βStar = ![1, 0]`):
(1) `(βStar, ![1, 0], ![2, 0], ![0, 0], ![0, 1/2], ![1, 1/2], ![0, 1/2], ![1, 1/2])` satisfies
`IsKKTSolution`, `HoldsSCS`, and full column rank of `activeSubmatrix`, with `0 ∈ posVarSet βStar`;
(2) for every $\mu \in (0, 1)$, an explicit rational iterate family satisfies
`SatisfiesLiteralPaperCentrality Mperp b lam 1 (1 / 2)` with `dualityMeasure = μ` yet has
`s₁ 0 = μ`, refuting any positive $\mu$-independent lower bound $c_1 \le s_{1,0}$ on
`posVarSet βStar`; and
(3) for every $\mu \in (0, 1/2)$, there exists a true barrier homotopy solution satisfying
`IsBarrierKKTSolution Mperp b lam μ` that violates
`SatisfiesLiteralPaperCentrality Mperp b lam 1 (1 / 2)`. -/
theorem errata_def35_swapped_signs_counterexample :
    let hn : Even 2 := by decide
    let Mperp := realIdftMatrix 2 hn
    let lam : ℝ := 1
    let b : Fin 2 → ℝ := Mperp *ᵥ ![2, 0]
    let βStar : Fin 2 → ℝ := ![1, 0]
    let s₁Fam : ℝ → Fin 2 → ℝ := fun μ ↦ ![μ, μ * (12 + 3 * μ) / (6 + μ)]
    (0 : Fin 2) ∈ posVarSet βStar ∧
    IsKKTSolution Mperp b lam βStar ![1, 0] ![2, 0] ![0, 0]
      ![0, 1 / 2] ![1, 1 / 2] ![0, 1 / 2] ![1, 1 / 2] ∧
    HoldsSCS (![2, 0] : Fin 2 → ℝ) ![0, 0] ![0, 1 / 2] ![1, 1 / 2] ∧
    Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin ∧
    (∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      let z := ![3 + μ, μ * (12 + 3 * μ) / (6 + μ)]
      let s₂ := ![6 + μ, μ * (12 + 3 * μ) / (6 + μ)]
      let y₁ : Fin 2 → ℝ := ![6 / (6 + μ), 1 / 2]
      let y₂ : Fin 2 → ℝ := ![μ / (6 + μ), 1 / 2]
      dualityMeasure (s₁Fam μ) s₂ y₁ y₂ = μ ∧
      SatisfiesLiteralPaperCentrality Mperp b lam 1 (1 / 2)
        ![3, 0] z (s₁Fam μ) s₂ y₁ y₂ y₁ y₂ ∧ s₁Fam μ 0 = μ) ∧
    (¬ ∃ (μBar c₁ : ℝ), 0 < μBar ∧ 0 < c₁ ∧ ∀ μ ∈ Set.Ioo 0 (min 1 μBar), c₁ ≤ s₁Fam μ 0) ∧
    (∀ μ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin 2 → ℝ,
        IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂ ∧
        ¬ SatisfiesLiteralPaperCentrality Mperp b lam 1 (1 / 2) β z s₁ s₂ y₁ y₂ ν₁ ν₂) := by
  dsimp only
  set hn : Even 2 := (by decide)
  set Mperp := realIdftMatrix 2 hn
  set lam : ℝ := 1; set b : Fin 2 → ℝ := Mperp *ᵥ ![2, 0]; set βStar : Fin 2 → ℝ := ![1, 0]
  set s₁Fam : ℝ → Fin 2 → ℝ := fun μ ↦ ![μ, μ * (12 + 3 * μ) / (6 + μ)]
  have horth : Mperpᵀ * Mperp = 1 := transpose_mul_realIdftMatrix 2 hn
  have hnormal : ∀ β : Fin 2 → ℝ, Mperpᵀ *ᵥ (Mperp *ᵥ β - b) = β - ![2, 0] := fun β ↦ by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]
  have h0_pos : (0 : Fin 2) ∈ posVarSet βStar := by simp [βStar, mem_posVarSet]
  have hKKT : IsKKTSolution Mperp b lam βStar ![1, 0] ![2, 0] ![0, 0]
      ![0, 1 / 2] ![1, 1 / 2] ![0, 1 / 2] ![1, 1 / 2] := by
    rw [isKKTSolution_def, hnormal]
    refine ⟨?_, ?_, sub_self _, sub_self _, ?_, ?_,
      by rw [Fin.forall_fin_two]; norm_num, by rw [Fin.forall_fin_two]; norm_num,
      by simp [dotProduct, Fin.sum_univ_two], by rw [Fin.forall_fin_two]; norm_num,
      by rw [Fin.forall_fin_two]; norm_num, by simp [dotProduct, Fin.sum_univ_two]⟩
    · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; fin_cases j <;>
        simp [βStar]; norm_num
    · ext j; simp only [Pi.sub_apply, Pi.zero_apply, lam]; fin_cases j <;> simp; norm_num
    · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; fin_cases j <;>
        simp [βStar]; norm_num
    · ext j; simp only [Pi.sub_apply, Pi.zero_apply]; fin_cases j <;> simp [βStar]
  have hSCS : HoldsSCS (![2, 0] : Fin 2 → ℝ) ![0, 0] ![0, 1 / 2] ![1, 1 / 2] := by
    rw [holdsSCS_def, Fin.forall_fin_two]; norm_num
  have hRank : Function.Injective (activeSubmatrix Mperp (activeVarSet βStar)).mulVecLin := by
    intro v₁ v₂ hv
    have hv0 : activeSubmatrix Mperp (activeVarSet βStar) *ᵥ (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub] using sub_eq_zero.2 hv
    let u : Fin 2 → ℝ := fun j ↦ if hj : j ∈ activeVarSet βStar then (v₁ - v₂) ⟨j, hj⟩ else 0
    have hMu : Mperp *ᵥ u = 0 := by
      rw [← hv0]; ext r; simp only [Matrix.mulVec, dotProduct, activeSubmatrix_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (activeVarSet βStar))
        (fun j _ hj ↦ by simp only [u, hj, ↓reduceDIte, mul_zero]), ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun c _ ↦ by simp only [u, c.2, ↓reduceDIte, Subtype.eta]
    have hu0 : u = 0 := by
      rw [← Matrix.one_mulVec u, ← horth, ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero]
    ext c; have hc := congr_fun hu0 c.1
    simp only [u, c.2, ↓reduceDIte, Pi.sub_apply, Pi.zero_apply, Subtype.eta] at hc
    exact sub_eq_zero.1 hc
  have hFam : ∀ μ ∈ Set.Ioo (0 : ℝ) 1,
      let z := ![3 + μ, μ * (12 + 3 * μ) / (6 + μ)]
      let s₂ := ![6 + μ, μ * (12 + 3 * μ) / (6 + μ)]
      let y₁ : Fin 2 → ℝ := ![6 / (6 + μ), 1 / 2]
      let y₂ : Fin 2 → ℝ := ![μ / (6 + μ), 1 / 2]
      dualityMeasure (s₁Fam μ) s₂ y₁ y₂ = μ ∧
      SatisfiesLiteralPaperCentrality Mperp b lam 1 (1 / 2)
        ![3, 0] z (s₁Fam μ) s₂ y₁ y₂ y₁ y₂ ∧ s₁Fam μ 0 = μ := by
    intro μ ⟨hμ0, hμ1⟩; dsimp only; have h6μ : 0 < 6 + μ := by linarith
    let z : Fin 2 → ℝ := ![3 + μ, μ * (12 + 3 * μ) / (6 + μ)]
    let s₂ : Fin 2 → ℝ := ![6 + μ, μ * (12 + 3 * μ) / (6 + μ)]
    let y₁ : Fin 2 → ℝ := ![6 / (6 + μ), 1 / 2]; let y₂ : Fin 2 → ℝ := ![μ / (6 + μ), 1 / 2]
    have hdm : dualityMeasure (s₁Fam μ) s₂ y₁ y₂ = μ := by
      rw [dualityMeasure_def]; dsimp only [s₂, y₁, y₂]
      simp only [dotProduct, Fin.sum_univ_two, s₁Fam, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [h6μ.ne']; ring
    refine ⟨hdm, ?_, rfl⟩; rw [satisfiesLiteralPaperCentrality_def, hdm, one_mul]
    have hg1 : Mperpᵀ *ᵥ (Mperp *ᵥ ![3, 0] - b) - y₁ + y₂ = ![2 * μ / (6 + μ), 0] := by
      rw [hnormal]; ext j; simp only [Pi.add_apply, Pi.sub_apply]
      fin_cases j <;> simp [y₁, y₂]; field_simp [h6μ.ne']; ring
    have hg2 : (fun _ : Fin 2 ↦ lam) - y₁ - y₂ = 0 := by
      ext j; simp only [Pi.sub_apply, Pi.zero_apply, lam]; fin_cases j <;> simp [y₁, y₂]
      · field_simp [h6μ.ne']; ring
      · norm_num
    have hgrad : primalGradNorm Mperp b lam ![3, 0] z (s₁Fam μ) s₂ y₁ y₂ y₁ y₂ ≤ μ := by
      rw [primalGradNorm_def, slackLagrangianGrad_def, hg1, hg2, sub_self, sub_self]; dsimp only
      have hsum : (∑ i : Fin 2, (![2 * μ / (6 + μ), 0] : Fin 2 → ℝ) i ^ 2) +
          (∑ i : Fin 2, (0 : Fin 2 → ℝ) i ^ 2) + (∑ i : Fin 2, (0 : Fin 2 → ℝ) i ^ 2) +
          (∑ i : Fin 2, (0 : Fin 2 → ℝ) i ^ 2) = (2 * μ / (6 + μ)) ^ 2 := by simp [Fin.sum_univ_two]
      rw [hsum, Real.sqrt_sq (by positivity), div_le_iff₀ h6μ]; nlinarith
    have hres1 : z - ![3, 0] - s₁Fam μ = 0 := by
      ext j; simp only [Pi.sub_apply, Pi.zero_apply]; fin_cases j <;> simp [z, s₁Fam]
    have hres2 : z + ![3, 0] - s₂ = 0 := by
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      fin_cases j <;> simp [z, s₂]; ring
    refine ⟨hgrad, by rw [hres1, eucNorm_zero]; exact hμ0.le,
      by rw [hres2, eucNorm_zero]; exact hμ0.le, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      dsimp only [s₁Fam, s₂, y₁, y₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨hμ0, by positivity, by positivity, by positivity⟩,
        ⟨by positivity, by positivity, by norm_num, by norm_num⟩⟩
    · rw [Fin.forall_fin_two]
      dsimp only [s₁Fam, s₂, y₁, y₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc0a : (1 / 2 : ℝ) * μ ≤ μ * (6 / (6 + μ)) := by
        rw [mul_div_assoc', le_div_iff₀ h6μ]; nlinarith
      have hc0b : (1 / 2 : ℝ) * μ ≤ (6 + μ) * (μ / (6 + μ)) := by
        rw [show (6 + μ) * (μ / (6 + μ)) = μ by field_simp [h6μ.ne']]; linarith
      have hc1 : (1 / 2 : ℝ) * μ ≤ μ * (12 + 3 * μ) / (6 + μ) * (1 / 2) := by
        have h1 : μ ≤ μ * (12 + 3 * μ) / (6 + μ) := by rw [le_div_iff₀ h6μ]; nlinarith
        linarith
      exact ⟨⟨hc0a, hc0b⟩, ⟨hc1, hc1⟩⟩
  have hNoLB : ¬ ∃ (μBar c₁ : ℝ), 0 < μBar ∧ 0 < c₁ ∧
      ∀ μ ∈ Set.Ioo 0 (min 1 μBar), c₁ ≤ s₁Fam μ 0 := by
    rintro ⟨μBar, c₁, hμBar, hc₁, hLB⟩
    let m : ℝ := min (min 1 μBar) c₁
    have hm : 0 < m := lt_min (lt_min zero_lt_one hμBar) hc₁
    have hle := hLB (m / 2) ⟨by positivity, by linarith [min_le_left (min 1 μBar) c₁]⟩
    simp only [s₁Fam, Matrix.cons_val_zero] at hle; linarith [min_le_right (min 1 μBar) c₁]
  have hBarrierViol : ∀ μ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ β z s₁ s₂ y₁ y₂ ν₁ ν₂ : Fin 2 → ℝ,
        IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ ν₁ ν₂ ∧
        ¬ SatisfiesLiteralPaperCentrality Mperp b lam 1 (1 / 2) β z s₁ s₂ y₁ y₂ ν₁ ν₂ := by
    intro μ ⟨hμ0, hμ_half⟩
    let p : ℝ → ℝ := fun t ↦ t * (t - 1) * (3 - t) - 2 * μ * (2 - t)
    have hp_cont : Continuous p := ((continuous_id.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id)).sub
      (continuous_const.mul (continuous_const.sub continuous_id))
    have hp1 : p 1 = -2 * μ := by simp only [p]; ring
    have hp2 : p 2 = 2 := by simp only [p]; ring
    obtain ⟨β₀, ⟨hβ1_le, hβ2_le⟩, hp0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      hp_cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (p 1) (p 2) by rw [hp1, hp2]; exact ⟨by linarith, by norm_num⟩)
    have hβ_gt1 : 1 < β₀ := lt_of_le_of_ne hβ1_le fun h ↦ by subst h; linarith
    let ν₁₀ : ℝ := (β₀ - 1) / 2; let ν₂₀ : ℝ := (3 - β₀) / 2
    have hν₁₀_pos : 0 < ν₁₀ := by simp only [ν₁₀]; linarith
    have hν₂₀_pos : 0 < ν₂₀ := by simp only [ν₂₀]; linarith
    let s₁₀ : ℝ := μ / ν₁₀; let s₂₀ : ℝ := μ / ν₂₀; let z₀ : ℝ := (s₁₀ + s₂₀) / 2
    have hs_diff : s₁₀ - s₂₀ = 2 * β₀ := by
      simp only [s₁₀, s₂₀, ν₁₀, ν₂₀]
      have h1_ne : β₀ - 1 ≠ 0 := by linarith
      have h3_ne : 3 - β₀ ≠ 0 := by linarith
      have hp_eq : 2 * μ * (2 - β₀) = β₀ * (β₀ - 1) * (3 - β₀) := by simp only [p] at hp0; linarith
      field_simp [h1_ne, h3_ne]; linarith
    let β : Fin 2 → ℝ := ![β₀, 0]; let z : Fin 2 → ℝ := ![z₀, 2 * μ]
    let s₁ : Fin 2 → ℝ := ![s₁₀, 2 * μ]; let s₂ : Fin 2 → ℝ := ![s₂₀, 2 * μ]
    let y₁ : Fin 2 → ℝ := ![ν₁₀, 1 / 2]; let y₂ : Fin 2 → ℝ := ![ν₂₀, 1 / 2]
    have hBar : IsBarrierKKTSolution Mperp b lam μ β z s₁ s₂ y₁ y₂ y₁ y₂ := by
      rw [isBarrierKKTSolution_iff, hnormal]
      refine ⟨?_, ?_, sub_self _, sub_self _, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
        fin_cases j <;> simp [β, y₁, y₂, ν₁₀, ν₂₀]; ring
      · ext j; simp only [Pi.sub_apply, Pi.zero_apply, lam]
        fin_cases j <;> simp [y₁, y₂, ν₁₀, ν₂₀]; · ring
        norm_num
      · ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
        fin_cases j <;> simp [z, β, s₁, z₀]; linarith
      · ext j; simp only [Pi.sub_apply, Pi.zero_apply]
        fin_cases j <;> simp [z, β, s₂, z₀]; linarith
      · rw [Fin.forall_fin_two]; dsimp only [s₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨div_pos hμ0 hν₁₀_pos, by positivity⟩
      · rw [Fin.forall_fin_two]; dsimp only [y₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨hν₁₀_pos, by norm_num⟩
      · rw [Fin.forall_fin_two]; dsimp only [s₁, y₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨div_mul_cancel₀ μ hν₁₀_pos.ne', by ring⟩
      · rw [Fin.forall_fin_two]; dsimp only [s₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨div_pos hμ0 hν₂₀_pos, by positivity⟩
      · rw [Fin.forall_fin_two]; dsimp only [y₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨hν₂₀_pos, by norm_num⟩
      · rw [Fin.forall_fin_two]; dsimp only [s₂, y₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨div_mul_cancel₀ μ hν₂₀_pos.ne', by ring⟩
    refine ⟨β, z, s₁, s₂, y₁, y₂, y₁, y₂, hBar, fun hLit ↦ ?_⟩
    rw [satisfiesLiteralPaperCentrality_def, dualityMeasure_eq_of_isBarrierKKTSolution hBar,
      one_mul] at hLit
    have hres_le := (abs_apply_le_eucNorm (z - β - s₁) 0).trans hLit.2.1
    have hval : (z - β - s₁) 0 = -2 * β₀ := by
      simp only [Pi.sub_apply, z, β, s₁, Matrix.cons_val_zero, z₀]; linarith
    rw [hval, abs_of_neg (by linarith)] at hres_le; linarith
  exact ⟨h0_pos, hKKT, hSCS, hRank, hFam, hNoLB, hBarrierViol⟩

end Papers.arxiv_2502_04217
