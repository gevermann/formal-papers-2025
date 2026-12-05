module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecificLimits.CesaroTauberian
public import Papers.arxiv_2507_01044.CesaroEpigraph
public import Papers.arxiv_2507_01044.Equicontinuity
public import Papers.arxiv_2507_01044.ExponentialKernel
public import Papers.arxiv_2507_01044.Notation

/-!
# Symmetric Abel Weights, Sznajder–Filar Inequalities, and Lemma IV.4

This module formalizes the symmetric Abelian-Tauberian machinery and Lemma IV.4 (`\label{Tauber}`,
including equation `(4.2)` `\label{two}`) of Vivek S. Borkar and Parthe Pandit, *"Asymptotic
convexity of wide and shallow neural networks"* (`arXiv:2507.01044v1`), under standard Lean axioms:

1. **Symmetric Abel summation by parts & Sznajder–Filar (1992, Theorem 2) sandwich**:
   `abelSymmWeight`, `tsum_kernelInfinite_mul_eq_tsum_abelSymmWeight_mul_symmCesaroMean`,
   `sznajder_filar_liminf_limsup`, and equation `(4.2)`
   (`tendsto_tsum_kernelInfinite_mul_of_tendsto_symmCesaroMean`).
2. **Lemma IV.4 and outer-uniformity erratum**:
   uniform inner convergence `tendstoUniformlyOn_phiFinite_phiInfinite`, prescribed-sequence outer
   convergence `lemma_4_4_prescribed_tauberian`, uniform outer convergence over uniformly
   Cesàro-convergent families `lemma_4_4_uniform_of_uniform_cesaro` and the diagonal family
   `lemma_4_4_uniform_diagonal`, plus the counterexample
   `not_uniform_tauberian_all_cesaro_convergent` disproving unguarded outer uniformity over all
   pointwise Cesàro-convergent sequences in `D^ℤ`.

## Source correspondence

* Section IV, Lemma IV.4 (`\label{Tauber}`, lines 225–239) and lines 256–266 (equation `(4.2)`
  `\label{two}`): `tsum_kernelInfinite_mul_eq_tsum_abelSymmWeight_mul_symmCesaroMean`,
  `sznajder_filar_liminf_limsup`, `tendsto_tsum_kernelInfinite_mul_of_tendsto_symmCesaroMean`,
  `tendstoUniformlyOn_phiFinite_phiInfinite`, `lemma_4_4_prescribed_tauberian`,
  `lemma_4_4_uniform_of_uniform_cesaro`, `lemma_4_4_uniform_diagonal`,
  `not_uniform_tauberian_all_cesaro_convergent`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set Finset
open scoped NNReal Uniformity UniformConvergence

variable {p d s : ℕ}

/-! ### 1. Symmetric Abel Weights and Sznajder–Filar Inequalities -/

/-- Symmetric Abel weight $w_\alpha(N) = \frac{(1 - \alpha)^2}{1 + \alpha} (2N + 1) \alpha^N$. -/
noncomputable def abelSymmWeight (α : ℝ) (N : ℕ) : ℝ :=
  (1 - α) ^ 2 / (1 + α) * ((2 * N + 1 : ℕ) : ℝ) * α ^ N

theorem abelSymmWeight_def (α : ℝ) (N : ℕ) :
    abelSymmWeight α N = (1 - α) ^ 2 / (1 + α) * ((2 * N + 1 : ℕ) : ℝ) * α ^ N := by rfl

theorem abelSymmWeight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (N : ℕ) :
    0 ≤ abelSymmWeight α N := by rw [abelSymmWeight]; positivity

theorem abelSymmWeight_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ) :
    0 < abelSymmWeight α N := by
  rw [abelSymmWeight]; have : 0 < 1 - α := sub_pos.mpr hα1; positivity

theorem abelSymmWeight_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (N : ℕ) :
    abelSymmWeight α N ≤ (1 - α) ^ 2 * ((2 * N + 1 : ℕ) : ℝ) := by
  rw [abelSymmWeight]
  have hdiv : (1 - α) ^ 2 / (1 + α) ≤ (1 - α) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have hpow : α ^ N ≤ 1 := pow_le_one₀ hα0 hα1
  calc
    (1 - α) ^ 2 / (1 + α) * ((2 * N + 1 : ℕ) : ℝ) * α ^ N
      ≤ (1 - α) ^ 2 / (1 + α) * ((2 * N + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (1 - α) ^ 2 * ((2 * N + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)) zero_le_one
    _ = (1 - α) ^ 2 * ((2 * N + 1 : ℕ) : ℝ) := mul_one _

private lemma summable_pow_mul_two_mul_add_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ) * α ^ N) := by
  have hnorm : ‖α‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hα0]; exact hα1
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left 2
  have h2 := hasSum_geometric_of_lt_one hα0 hα1
  exact (h1.add h2.summable).congr fun N ↦ by push_cast; ring

theorem summable_abelSymmWeight_mul_of_bdd {α B : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u : ℕ → ℝ} (hu : ∀ N : ℕ, |u N| ≤ B) :
    Summable (fun N : ℕ ↦ abelSymmWeight α N * u N) := by
  refine Summable.of_norm_bounded
    (((summable_pow_mul_two_mul_add_one hα0 hα1).mul_left
      ((1 - α) ^ 2 / (1 + α))).mul_right B) fun N ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abelSymmWeight_nonneg hα0 N), abelSymmWeight]
  calc
    (1 - α) ^ 2 / (1 + α) * ((2 * N + 1 : ℕ) : ℝ) * α ^ N * |u N|
      ≤ (1 - α) ^ 2 / (1 + α) * ((2 * N + 1 : ℕ) : ℝ) * α ^ N * B :=
        mul_le_mul_of_nonneg_left (hu N) (by positivity)
    _ = (1 - α) ^ 2 / (1 + α) * (((2 * N + 1 : ℕ) : ℝ) * α ^ N) * B := by ring

/-- Folding identity for the two-sided infinite exponential kernel series. -/
theorem tsum_kernelInfinite_mul_eq_mul_tsum_foldedSeq {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M) :
    (∑' i : ℤ, kernelInfinite α i * a i) =
      kernelInfNormConst α * ∑' m : ℕ, α ^ m * foldedSeq a m := by
  have hM0 : 0 ≤ M := (abs_nonneg (a 0)).trans (ha 0)
  let f : ℤ → ℝ := fun i ↦ kernelInfinite α i * a i
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded ((summable_kernelInfinite hα0 hα1).mul_right M) fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernelInfinite_nonneg hα0 hα1.le i)]
    exact mul_le_mul_of_nonneg_left (ha i) (kernelInfinite_nonneg hα0 hα1.le i)
  have hpos : Summable (fun n : ℕ ↦ f (n : ℤ)) := hf_sum.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ f (-(n : ℤ))) :=
    hf_sum.comp_injective (neg_injective.comp Nat.cast_injective)
  have hfold_sum : Summable (fun m : ℕ ↦ α ^ m * foldedSeq a m) := by
    refine Summable.of_norm_bounded ((hasSum_geometric_of_lt_one hα0 hα1).summable.mul_right
      (2 * M)) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα0 m)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 m)
    cases m with
    | zero => simpa only [foldedSeq_zero] using (ha 0).trans (by linarith)
    | succ k =>
      rw [foldedSeq_succ]
      exact (abs_add_le _ _).trans (by linarith [ha ((k + 1 : ℕ) : ℤ), ha (-((k + 1 : ℕ) : ℤ))])
  have hg_sum : Summable (fun m : ℕ ↦ kernelInfNormConst α * (α ^ m * foldedSeq a m)) :=
    hfold_sum.mul_left (kernelInfNormConst α)
  have hint : (∑' i : ℤ, f i) = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-(n : ℤ))) - f 0 :=
    (HasSum.of_nat_of_neg hpos.hasSum hneg.hasSum).tsum_eq
  have hpos1 := hpos.sum_add_tsum_nat_add 1
  have hneg1 := hneg.sum_add_tsum_nat_add 1
  have hg1 := hg_sum.sum_add_tsum_nat_add 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, pow_zero,
    foldedSeq_zero, one_mul] at hpos1 hneg1 hg1
  have htail :
      (∑' m : ℕ, kernelInfNormConst α * (α ^ (m + 1) * foldedSeq a (m + 1))) =
        (∑' m : ℕ, f (((m + 1 : ℕ) : ℤ))) + ∑' m : ℕ, f (-(((m + 1 : ℕ) : ℤ))) := by
    rw [← ((summable_nat_add_iff 1).mpr hpos).tsum_add ((summable_nat_add_iff 1).mpr hneg)]
    refine tsum_congr fun m ↦ ?_
    have h1 : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := rfl
    have h2 : (-(((m + 1 : ℕ) : ℤ))).natAbs = m + 1 := Int.natAbs_neg _
    dsimp only [f]
    rw [foldedSeq_succ, kernelInfinite_def, kernelInfinite_def, h1, h2]; ring
  have hf0 : f 0 = kernelInfNormConst α * a 0 := by simp [f]
  change (∑' i : ℤ, f i) = kernelInfNormConst α * ∑' m : ℕ, α ^ m * foldedSeq a m
  rw [← tsum_mul_left, ← hg1, htail]
  linarith

/-- **Symmetric Abel Summation-by-Parts Identity**:
`∑' i : ℤ, kernelInfinite α i * a i = ∑' N : ℕ, abelSymmWeight α N * symmCesaroMean a N`. -/
theorem tsum_kernelInfinite_mul_eq_tsum_abelSymmWeight_mul_symmCesaroMean
    {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M) :
    (∑' i : ℤ, kernelInfinite α i * a i) =
      ∑' N : ℕ, abelSymmWeight α N * symmCesaroMean a N := by
  have hmean_bdd : ∀ N : ℕ, |symmCesaroMean a N| ≤ M := abs_symmCesaroMean_seq_le ha
  have hsum_eq (N : ℕ) : ∑ m ∈ Finset.range (N + 1), foldedSeq a m =
      ((2 * N + 1 : ℕ) : ℝ) * symmCesaroMean a N := by
    have hpos : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← sum_symmIcc_eq_sum_range_foldedSeq, symmCesaroMean_def, smul_eq_mul,
      mul_inv_cancel_left₀ hpos]
  have hF : Summable (fun N : ℕ ↦ α ^ N • ∑ m ∈ Finset.range (N + 1), foldedSeq a m) := by
    refine Summable.of_norm_bounded
      ((summable_pow_mul_two_mul_add_one hα0 hα1).mul_right M) fun N ↦ ?_
    rw [smul_eq_mul, hsum_eq N, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hα0 N), abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      α ^ N * (((2 * N + 1 : ℕ) : ℝ) * |symmCesaroMean a N|)
        ≤ α ^ N * (((2 * N + 1 : ℕ) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hmean_bdd N) (Nat.cast_nonneg _)) (pow_nonneg hα0 N)
      _ = ((2 * N + 1 : ℕ) : ℝ) * α ^ N * M := by ring
  have habel := (Filter.hasSum_pow_smul_of_sum_range_succ hF).tsum_eq
  simp only [smul_eq_mul] at habel
  rw [tsum_kernelInfinite_mul_eq_mul_tsum_foldedSeq hα0 hα1 ha, habel,
    ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  rw [hsum_eq N, kernelInfNormConst_def, abelSymmWeight_def]; ring

theorem summable_abelSymmWeight {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Summable (abelSymmWeight α) := by
  simpa using summable_abelSymmWeight_mul_of_bdd (u := fun _ ↦ (1 : ℝ)) (B := 1) hα0 hα1
    (fun _ ↦ by norm_num)

@[simp]
theorem tsum_abelSymmWeight {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (∑' N : ℕ, abelSymmWeight α N) = 1 := by
  have h := tsum_kernelInfinite_mul_eq_tsum_abelSymmWeight_mul_symmCesaroMean
    (a := fun _ ↦ (1 : ℝ)) (M := 1) hα0 hα1 (fun _ ↦ by norm_num)
  simp only [mul_one, symmCesaroMean_const, tsum_kernelInfinite hα0 hα1] at h
  exact h.symm

theorem hasSum_abelSymmWeight {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasSum (abelSymmWeight α) 1 :=
  tsum_abelSymmWeight hα0 hα1 ▸ (summable_abelSymmWeight hα0 hα1).hasSum

theorem tsum_kernelInfinite_mul_le_of_le_from {α M u : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M) {N₀ : ℕ}
    (hu : ∀ N ≥ N₀, symmCesaroMean a N ≤ u) :
    (∑' i : ℤ, kernelInfinite α i * a i) ≤
      u + (1 - α) ^ 2 * ((M + |u|) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (a 0)).trans (ha 0)
  have hmean_bdd : ∀ N : ℕ, |symmCesaroMean a N| ≤ M := abs_symmCesaroMean_seq_le ha
  have hsum1 := summable_abelSymmWeight_mul_of_bdd hα0 hα1 hmean_bdd
  have hsum2 := (summable_abelSymmWeight hα0 hα1).mul_right u
  have hdiff_sum : Summable (fun N : ℕ ↦ abelSymmWeight α N * (symmCesaroMean a N - u)) :=
    (hsum1.sub hsum2).congr fun N ↦ by ring
  have hdiff_eq :
      (∑' i : ℤ, kernelInfinite α i * a i) - u =
        ∑' N : ℕ, abelSymmWeight α N * (symmCesaroMean a N - u) := by
    have hu_eq : u = ∑' N : ℕ, abelSymmWeight α N * u := by
      rw [tsum_mul_right, tsum_abelSymmWeight hα0 hα1, one_mul]
    rw [tsum_kernelInfinite_mul_eq_tsum_abelSymmWeight_mul_symmCesaroMean hα0 hα1 ha]
    conv_lhs => rhs; rw [hu_eq]
    rw [← hsum1.tsum_sub hsum2]; exact tsum_congr fun N ↦ by ring
  rw [← sub_le_iff_le_add', hdiff_eq, ← hdiff_sum.sum_add_tsum_nat_add N₀]
  have htail_nonpos :
      (∑' k : ℕ, abelSymmWeight α (k + N₀) * (symmCesaroMean a (k + N₀) - u)) ≤ 0 :=
    tsum_nonpos fun k ↦ mul_nonpos_of_nonneg_of_nonpos
      (abelSymmWeight_nonneg hα0 (k + N₀)) (sub_nonpos.mpr (hu (k + N₀) (Nat.le_add_left N₀ k)))
  have hhead_le :
      (∑ N ∈ Finset.range N₀, abelSymmWeight α N * (symmCesaroMean a N - u)) ≤
        (1 - α) ^ 2 * ((M + |u|) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)) := by
    calc
      (∑ N ∈ Finset.range N₀, abelSymmWeight α N * (symmCesaroMean a N - u))
        ≤ ∑ N ∈ Finset.range N₀, ((1 - α) ^ 2 * ((2 * N + 1 : ℕ) : ℝ)) * (M + |u|) :=
          Finset.sum_le_sum fun N _ ↦ (mul_le_mul_of_nonneg_left
            (by linarith [(le_abs_self _).trans (hmean_bdd N), neg_le_abs u])
            (abelSymmWeight_nonneg hα0 N)).trans
            (mul_le_mul_of_nonneg_right (abelSymmWeight_le hα0 hα1.le N) (by positivity))
      _ = (1 - α) ^ 2 * ((M + |u|) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  linarith

theorem ge_tsum_kernelInfinite_mul_of_ge_from {α M l : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M) {N₀ : ℕ}
    (hl : ∀ N ≥ N₀, l ≤ symmCesaroMean a N) :
    l - (1 - α) ^ 2 * ((M + |l|) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)) ≤
      ∑' i : ℤ, kernelInfinite α i * a i := by
  have hneg_a : ∀ i : ℤ, |-a i| ≤ M := fun i ↦ by rw [abs_neg]; exact ha i
  have hneg_l : ∀ N ≥ N₀, symmCesaroMean (fun i ↦ -a i) N ≤ -l := fun N hN ↦ by
    have hmean_neg : symmCesaroMean (fun i ↦ -a i) N = -symmCesaroMean a N := by
      simp [symmCesaroMean_def]
    rw [hmean_neg, neg_le_neg_iff]; exact hl N hN
  have h := tsum_kernelInfinite_mul_le_of_le_from hα0 hα1 hneg_a hneg_l
  have htsum_neg :
      (∑' i : ℤ, kernelInfinite α i * -a i) = -∑' i : ℤ, kernelInfinite α i * a i := by
    rw [show (fun i : ℤ ↦ kernelInfinite α i * -a i) =
      fun i : ℤ ↦ -(kernelInfinite α i * a i) by ext i; ring, tsum_neg]
  rw [htsum_neg, abs_neg] at h; linarith

theorem sznajder_filar_eventually_ge {M l : ℝ} {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M)
    (hl : ∀ᶠ N in atTop, l ≤ symmCesaroMean a N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[<] 1, l - ε ≤ ∑' i : ℤ, kernelInfinite α i * a i := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hl
  let C : ℝ := (M + |l|) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)
  have hc : Continuous (fun α : ℝ ↦ (1 - α) ^ 2 * C) := by fun_prop
  have hClim : Tendsto (fun α : ℝ ↦ (1 - α) ^ 2 * C) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hClim.eventually (gt_mem_nhds hε)] with α hα hαC
  linarith [ge_tsum_kernelInfinite_mul_of_ge_from hα.1.le hα.2 ha hN₀]

theorem sznajder_filar_eventually_le {M u : ℝ} {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M)
    (hu : ∀ᶠ N in atTop, symmCesaroMean a N ≤ u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝[<] 1, (∑' i : ℤ, kernelInfinite α i * a i) ≤ u + ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu
  let C : ℝ := (M + |u|) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)
  have hc : Continuous (fun α : ℝ ↦ (1 - α) ^ 2 * C) := by fun_prop
  have hClim : Tendsto (fun α : ℝ ↦ (1 - α) ^ 2 * C) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hClim.eventually (gt_mem_nhds hε)] with α hα hαC
  linarith [tsum_kernelInfinite_mul_le_of_le_from hα.1.le hα.2 ha hN₀]

/-- **Sznajder–Filar (1992, Theorem 2) `liminf` / `limsup` Sandwich**
(Section IV, lines 256–262). -/
theorem sznajder_filar_liminf_limsup {M : ℝ} {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M) :
    liminf (symmCesaroMean a) atTop ≤
        liminf (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) (𝓝[<] 1) ∧
      liminf (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) (𝓝[<] 1) ≤
        limsup (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) (𝓝[<] 1) ∧
      limsup (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) (𝓝[<] 1) ≤
        limsup (symmCesaroMean a) atTop := by
  have hmean_bdd : ∀ N : ℕ, |symmCesaroMean a N| ≤ M := abs_symmCesaroMean_seq_le ha
  have h_bdd_N : IsBoundedUnder (· ≥ ·) atTop (symmCesaroMean a) :=
    ⟨-M, eventually_map.mpr (Eventually.of_forall fun N ↦ (abs_le.mp (hmean_bdd N)).1)⟩
  have h_bdd_le_N : IsBoundedUnder (· ≤ ·) atTop (symmCesaroMean a) :=
    ⟨M, eventually_map.mpr (Eventually.of_forall fun N ↦ (abs_le.mp (hmean_bdd N)).2)⟩
  have h_abel_bdd : ∀ᶠ α : ℝ in 𝓝[<] 1, |∑' i : ℤ, kernelInfinite α i * a i| ≤ M := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    rw [abs_le]
    have h1 := tsum_kernelInfinite_mul_le_of_le_from (u := M) (N₀ := 0) hα.1.le hα.2 ha
      (fun N _ ↦ (abs_le.mp (hmean_bdd N)).2)
    have h2 := ge_tsum_kernelInfinite_mul_of_ge_from (l := -M) (N₀ := 0) hα.1.le hα.2 ha
      (fun N _ ↦ (abs_le.mp (hmean_bdd N)).1)
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, sub_zero] at h1 h2
    exact ⟨h2, h1⟩
  have h_abel_ge := h_abel_bdd.mono fun _ h ↦ (abs_le.mp h).1
  have h_abel_le := h_abel_bdd.mono fun _ h ↦ (abs_le.mp h).2
  have h_bdd_α :
      IsBoundedUnder (· ≥ ·) (𝓝[<] 1) (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) :=
    ⟨-M, eventually_map.mpr h_abel_ge⟩
  have h_cobdd_α := Filter.isCoboundedUnder_ge_of_eventually_le (𝓝[<] 1) h_abel_le
  have h_bdd_le_α :
      IsBoundedUnder (· ≤ ·) (𝓝[<] 1) (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) :=
    ⟨M, eventually_map.mpr h_abel_le⟩
  have h_cobdd_le_α := Filter.isCoboundedUnder_le_of_eventually_le (𝓝[<] 1) h_abel_ge
  refine ⟨le_of_forall_pos_lt_add fun ε hε ↦ ?_,
    liminf_le_limsup h_bdd_le_α h_bdd_α,
    le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  · have h3 : 0 < ε / 3 := by linarith
    have hevN : ∀ᶠ N in atTop, liminf (symmCesaroMean a) atTop - ε / 3 ≤ symmCesaroMean a N :=
      (eventually_lt_of_lt_liminf (by linarith) h_bdd_N).mono fun _ h ↦ h.le
    linarith [le_liminf_of_le h_cobdd_α (sznajder_filar_eventually_ge ha hevN h3)]
  · have h3 : 0 < ε / 3 := by linarith
    have hevN : ∀ᶠ N in atTop, symmCesaroMean a N ≤ limsup (symmCesaroMean a) atTop + ε / 3 :=
      (eventually_lt_of_limsup_lt (by linarith) h_bdd_le_N).mono fun _ h ↦ h.le
    linarith [limsup_le_of_le h_cobdd_le_α (sznajder_filar_eventually_le ha hevN h3)]

/-- **Equation `(4.2)`**: if `a : ℤ → ℝ` is bounded (`|a i| ≤ M`) and its symmetric
Cesàro averages converge to `L`, then `∑' i : ℤ, kernelInfinite α i * a i → L` as `α → 1⁻`. -/
theorem tendsto_tsum_kernelInfinite_mul_of_tendsto_symmCesaroMean
    {M L : ℝ} {a : ℤ → ℝ} (ha : ∀ i : ℤ, |a i| ≤ M)
    (hces : Tendsto (symmCesaroMean a) atTop (𝓝 L)) :
    Tendsto (fun α : ℝ ↦ ∑' i : ℤ, kernelInfinite α i * a i) (𝓝[<] 1) (𝓝 L) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
  · have h3 : 0 < (L - c) / 3 := by linarith
    have hevN : ∀ᶠ N in atTop, L - (L - c) / 3 ≤ symmCesaroMean a N :=
      (hces.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    exact (sznajder_filar_eventually_ge ha hevN h3).mono fun _ h ↦ by linarith
  · have h3 : 0 < (b - L) / 3 := by linarith
    have hevN : ∀ᶠ N in atTop, symmCesaroMean a N ≤ L + (b - L) / 3 :=
      (hces.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    exact (sznajder_filar_eventually_le ha hevN h3).mono fun _ h ↦ by linarith

/-! ### 2. Lemma IV.4 and Outer-Uniformity Counterexample -/

/-- **Uniform Inner Convergence over All Parameter Sequences `B ∈ D^ℤ`**
(Lemma IV.4, inner limit). -/
theorem tendstoUniformlyOn_phiFinite_phiInfinite {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {D : Set (EuclideanSpace ℝ (Fin p))} {q : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |q i β| ≤ M) :
    TendstoUniformlyOn (fun N B ↦ phiFinite α N q B) (phiInfinite α q)
      atTop {B | IsParamConfigOn D B} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M' : ℝ := max M 0
  have hpow : Tendsto (fun N : ℕ ↦ α ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hbound : Tendsto (fun N : ℕ ↦ M' * (4 * (α * α ^ N) / (1 + α))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow)).div_const (1 + α))
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with N hN B hB
  rw [Real.dist_eq, abs_sub_comm]
  have hqB : ∀ i : ℤ, |q i (B i)| ≤ M' := fun i ↦
    (hM i (B i) (isParamConfigOn_iff.mp hB i)).trans (le_max_left M 0)
  calc
    |phiFinite α N q B - phiInfinite α q B|
      ≤ M' * (4 * α ^ (N + 1) / (1 + α)) := abs_phiFinite_sub_phiInfinite_le hα0 hα1 hqB N
    _ = M' * (4 * (α * α ^ N) / (1 + α)) := by rw [pow_succ']
    _ < ε := hN

/-- **Prescribed-Sequence Abelian-Tauberian Limit** (Lemma IV.4). -/
theorem lemma_4_4_prescribed_tauberian {M ellStar : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin p))} {q : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |q i β| ≤ M)
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsParamConfigOn D B)
    (hces : Tendsto (symmCesaroMean (fun i ↦ q i (B i))) atTop (𝓝 ellStar)) :
    (∀ α : ℝ, 0 ≤ α → α < 1 →
        Tendsto (fun N : ℕ ↦ phiFinite α N q B) atTop (𝓝 (phiInfinite α q B))) ∧
      Tendsto (fun α : ℝ ↦ phiInfinite α q B) (𝓝[<] 1) (𝓝 ellStar) := by
  refine ⟨fun _ hα0 hα1 ↦
      tendsto_phiFinite_atTop hα0 hα1 fun i ↦ hM i (B i) (isParamConfigOn_iff.mp hB i), ?_⟩
  simp only [phiInfinite_def]
  exact tendsto_tsum_kernelInfinite_mul_of_tendsto_symmCesaroMean
    (fun i ↦ hM i (B i) (isParamConfigOn_iff.mp hB i)) hces

/-- **Uniform Abelian-Tauberian Limit over Uniformly Cesàro-Convergent Families** (repaired
uniform Lemma IV.4). -/
theorem lemma_4_4_uniform_of_uniform_cesaro {M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin p))} {q : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |q i β| ≤ M)
    {𝒮 : Set (ℤ → EuclideanSpace ℝ (Fin p))} (h𝒮 : ∀ B ∈ 𝒮, IsParamConfigOn D B)
    {ellStar : (ℤ → EuclideanSpace ℝ (Fin p)) → ℝ}
    (hunif : TendstoUniformlyOn
      (fun N B ↦ symmCesaroMean (fun i ↦ q i (B i)) N) ellStar atTop 𝒮) :
    TendstoUniformlyOn (fun α B ↦ phiInfinite α q B) ellStar (𝓝[<] 1) 𝒮 := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  let M' : ℝ := max M 0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  let C : ℝ := (2 * M' + ε) * ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)
  have hc : Continuous (fun α : ℝ ↦ (1 - α) ^ 2 * C) := by fun_prop
  have hClim : Tendsto (fun α : ℝ ↦ (1 - α) ^ 2 * C) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hClim.eventually (gt_mem_nhds (half_pos hε))] with α hα hαC B hB𝒮
  have hB : IsParamConfigOn D B := h𝒮 B hB𝒮
  have hqB : ∀ i : ℤ, |q i (B i)| ≤ M' := fun i ↦
    (hM i (B i) (isParamConfigOn_iff.mp hB i)).trans (le_max_left M 0)
  have hmean_M' : ∀ N : ℕ, |symmCesaroMean (fun i ↦ q i (B i)) N| ≤ M' :=
    abs_symmCesaroMean_seq_le hqB
  have hle_u : ∀ N ≥ N₀, symmCesaroMean (fun i ↦ q i (B i)) N ≤ ellStar B + ε / 2 := fun N hN ↦ by
    have hdist := hN₀ N hN B hB𝒮; rw [Real.dist_eq, abs_lt] at hdist; linarith
  have hge_l : ∀ N ≥ N₀, ellStar B - ε / 2 ≤ symmCesaroMean (fun i ↦ q i (B i)) N := fun N hN ↦ by
    have hdist := hN₀ N hN B hB𝒮; rw [Real.dist_eq, abs_lt] at hdist; linarith
  have h_ell_bdd : |ellStar B| ≤ M' + ε / 2 := by
    have hdist := hN₀ N₀ le_rfl B hB𝒮
    have h1 := hmean_M' N₀
    rw [Real.dist_eq] at hdist
    linarith [abs_sub_abs_le_abs_sub (ellStar B) (symmCesaroMean (fun i ↦ q i (B i)) N₀)]
  have hup := tsum_kernelInfinite_mul_le_of_le_from hα.1.le hα.2 hqB hle_u
  have hlow := ge_tsum_kernelInfinite_mul_of_ge_from hα.1.le hα.2 hqB hge_l
  have hsum_nonneg : 0 ≤ ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have habs_u : |ellStar B + ε / 2| ≤ M' + ε :=
    (abs_add_le _ _).trans (by rw [abs_of_pos (half_pos hε)]; linarith)
  have habs_l : |ellStar B - ε / 2| ≤ M' + ε :=
    (abs_sub _ _).trans (by rw [abs_of_pos (half_pos hε)]; linarith)
  have hCu :
      (1 - α) ^ 2 * ((M' + |ellStar B + ε / 2|) *
        ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)) ≤ (1 - α) ^ 2 * C :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg) (sq_nonneg _)
  have hCl :
      (1 - α) ^ 2 * ((M' + |ellStar B - ε / 2|) *
        ∑ N ∈ Finset.range N₀, ((2 * N + 1 : ℕ) : ℝ)) ≤ (1 - α) ^ 2 * C :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg) (sq_nonneg _)
  rw [Real.dist_eq, phiInfinite_def, abs_lt]
  constructor <;> linarith

/-- **Uniform Abelian-Tauberian Limit on the Diagonal Parameter Domain `D`** (Lemma IV.4 on
constant sequences `β_i = β ∈ D`). -/
theorem lemma_4_4_uniform_diagonal {M : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin p))} (hD : IsCompact D)
    {q : ℤ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hM : ∀ i : ℤ, ∀ β ∈ D, |q i β| ≤ M)
    (hq_eq : UniformEquicontinuousOn q D)
    {ellStarDiag : EuclideanSpace ℝ (Fin p) → ℝ}
    (hpt : ∀ β ∈ D, Tendsto (fun N ↦ symmCesaroMean (fun i ↦ q i β) N)
      atTop (𝓝 (ellStarDiag β))) :
    TendstoUniformlyOn (fun α β ↦ phiInfinite α q (fun _ ↦ β)) ellStarDiag (𝓝[<] 1) D := by
  have hunif_ces :
      TendstoUniformlyOn (fun N β ↦ symmCesaroMean (fun i ↦ q i β) N)
        ellStarDiag atTop D :=
    tendstoUniformlyOn_of_equicontinuousOn hD (equicontinuousOn_symmCesaroMean hq_eq) hpt
  let diag : EuclideanSpace ℝ (Fin p) → (ℤ → EuclideanSpace ℝ (Fin p)) := fun β _ ↦ β
  let 𝒮 : Set (ℤ → EuclideanSpace ℝ (Fin p)) := diag '' D
  let ellStar : (ℤ → EuclideanSpace ℝ (Fin p)) → ℝ := fun B ↦ ellStarDiag (B 0)
  have h𝒮 : ∀ B ∈ 𝒮, IsParamConfigOn D B := by
    rintro _ ⟨β, hβ, rfl⟩; exact isParamConfigOn_iff.mpr fun _ ↦ hβ
  have hunif_𝒮 :
      TendstoUniformlyOn (fun N B ↦ symmCesaroMean (fun i ↦ q i (B i)) N)
        ellStar atTop 𝒮 := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_ces ⊢
    intro ε hε
    filter_upwards [hunif_ces ε hε] with N hN B hB
    rcases hB with ⟨β, hβ, rfl⟩; exact hN β hβ
  have hmain := lemma_4_4_uniform_of_uniform_cesaro hM h𝒮 hunif_𝒮
  rw [Metric.tendstoUniformlyOn_iff] at hmain ⊢
  intro ε hε
  filter_upwards [hmain ε hε] with α hα β hβ
  exact hα (diag β) ⟨β, hβ, rfl⟩

/-- The parameter configuration $B_M : \mathbb{Z} \to \mathbb{R}^1$ equal to $1$ on `symmIcc M` and
$0$ outside `symmIcc M`, used in `not_uniform_tauberian_all_cesaro_convergent`. -/
noncomputable def errataBlockConfig (M : ℕ) (i : ℤ) : EuclideanSpace ℝ (Fin 1) :=
  if i ∈ symmIcc M then WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) else 0

@[simp]
theorem errataBlockConfig_apply (M : ℕ) (i : ℤ) :
    errataBlockConfig M i 0 = if i ∈ symmIcc M then 1 else 0 := by
  dsimp only [errataBlockConfig]; split_ifs <;> rfl

/-- **Counterexample to Unguarded Outer Uniformity Across All Cesàro-Convergent Configurations**:
on the compact convex domain `D = {β ∈ ℝ^1 | β 0 ∈ [0, 1]}` with network family `f β _ = -β`
(having uniform parameter modulus) and `q _ β = errorFun (fun β' x ↦ f β' x 0) 0 0 β = β 0`
(uniformly bounded by `1` on `D`), every `errataBlockConfig M` lies in `D^ℤ`, has symmetric Cesàro
limit `0`, and satisfies inner convergence `phiFinite α N q (errataBlockConfig M) →
phiInfinite α q (errataBlockConfig M)` as `N → ∞`, yet `phiInfinite α q (errataBlockConfig M) =
1 - 2 α^{M+1} / (1 + α)`, disproving uniform convergence as `α → 1⁻` both on
`Set.range errataBlockConfig` and on the full set of pointwise Cesàro-convergent configurations in
`D^ℤ`. -/
theorem not_uniform_tauberian_all_cesaro_convergent :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {β | β 0 ∈ Set.Icc (0 : ℝ) 1}
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun β _ ↦ -β
    let q : ℤ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ β ↦ errorFun (fun β' x ↦ f β' x 0) 0 0 β
    IsCompact D ∧ Convex ℝ D ∧ D.Nonempty ∧ HasUniformParameterModulus D f ∧
      (q = fun _ β ↦ errorFun (fun β' x ↦ f β' x 0) 0 0 β) ∧
      (∀ i : ℤ, ∀ β ∈ D, |q i β| ≤ 1) ∧
      (∀ M : ℕ, IsParamConfigOn D (errataBlockConfig M)) ∧
      (∀ M : ℕ, Tendsto (fun N ↦ symmCesaroMean (fun i ↦ q i (errataBlockConfig M i)) N)
        atTop (𝓝 0)) ∧
      (∀ α : ℝ, 0 ≤ α → α < 1 → ∀ M : ℕ,
        Tendsto (fun N : ℕ ↦ phiFinite α N q (errataBlockConfig M)) atTop
          (𝓝 (phiInfinite α q (errataBlockConfig M)))) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ M : ℕ,
        phiInfinite α q (errataBlockConfig M) = 1 - 2 * α ^ (M + 1) / (1 + α)) ∧
      ¬ TendstoUniformlyOn (fun α B ↦ phiInfinite α q B) (fun _ ↦ (0 : ℝ))
          (𝓝[<] 1) (Set.range errataBlockConfig) ∧
      ¬ TendstoUniformlyOn (fun α B ↦ phiInfinite α q B)
          (fun B ↦ limUnder atTop (fun N ↦ symmCesaroMean (fun i ↦ q i (B i)) N))
          (𝓝[<] 1)
          {B | IsParamConfigOn D B ∧
            ∃ ℓ, Tendsto (fun N ↦ symmCesaroMean (fun i ↦ q i (B i)) N) atTop (𝓝 ℓ)} := by
  intro D f q
  have hD_compact : IsCompact D := by
    have hEq : D = (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (0 : ℝ) 1 := by
      ext β
      simp only [D, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hβ
        refine ⟨β 0, hβ, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    refine isCompact_Icc.image ?_
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have hD_conv : Convex ℝ D := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    change 0 ≤ a * x 0 + b * y 0 ∧ a * x 0 + b * y 0 ≤ 1
    constructor <;> nlinarith
  have hD_ne : D.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hf_mod : HasUniformParameterModulus D f := by
    refine HasUniformParameterModulus.of_modulus id tendsto_id fun _ β₁ _ β₂ _ ↦ ?_
    simp [f, dist_neg_neg]
  have hq_simp : ∀ (i : ℤ) (β : EuclideanSpace ℝ (Fin 1)), q i β = β 0 := fun _ β ↦ by
    simp [q, f, errorFun_apply]
  have hq_bdd : ∀ i : ℤ, ∀ β ∈ D, |q i β| ≤ 1 := by
    intro i β hβ
    rw [hq_simp i, abs_of_nonneg hβ.1]
    exact hβ.2
  have hcfg : ∀ M : ℕ, IsParamConfigOn D (errataBlockConfig M) := fun M ↦
    isParamConfigOn_iff.mpr fun i ↦ by
      simp only [D, Set.mem_ofPred_eq, errataBlockConfig_apply]
      split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩]
  have hces :
      ∀ M : ℕ, Tendsto (fun N ↦ symmCesaroMean (fun i ↦ q i (errataBlockConfig M i)) N)
        atTop (𝓝 0) := by
    intro M
    have hinv : Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * N + 1) tendsto_id))
    have hlim :
        Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ((2 * M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using hinv.mul_const ((2 * M + 1 : ℕ) : ℝ)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    rw [symmCesaroMean_def, smul_eq_mul]; congr 1
    simp only [hq_simp, errataBlockConfig_apply]
    rw [← Finset.sum_filter]
    have hsub : (symmIcc N).filter (· ∈ symmIcc M) = symmIcc M := by
      ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hi ↦ symmIcc_mono hMN hi
    rw [hsub, Finset.sum_const, card_symmIcc, nsmul_eq_mul, mul_one]
  have hinner :
      ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ M : ℕ,
        Tendsto (fun N : ℕ ↦ phiFinite α N q (errataBlockConfig M)) atTop
          (𝓝 (phiInfinite α q (errataBlockConfig M))) :=
    fun _ hα0 hα1 M ↦
      tendsto_phiFinite_atTop hα0 hα1 fun i ↦
        hq_bdd i (errataBlockConfig M i) (isParamConfigOn_iff.mp (hcfg M) i)
  have hphi :
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ M : ℕ,
        phiInfinite α q (errataBlockConfig M) = 1 - 2 * α ^ (M + 1) / (1 + α) := by
    rintro α ⟨hα0, hα1⟩ M
    rw [phiInfinite_def, tsum_eq_sum (s := symmIcc M) (fun i hi ↦ by simp [hq_simp, hi])]
    have hcongr :
        ∑ i ∈ symmIcc M, kernelInfinite α i * q i (errataBlockConfig M i) =
          ∑ i ∈ symmIcc M, kernelInfinite α i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [hq_simp, hi]
    rw [hcongr, sum_kernelInfinite_symmIcc hα0.le hα1 M]
  have hunif_range :
      ¬ TendstoUniformlyOn (fun α B ↦ phiInfinite α q B) (fun _ ↦ (0 : ℝ))
          (𝓝[<] 1) (Set.range errataBlockConfig) := by
    intro hunif
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    have hev : ∀ᶠ α in 𝓝[<] 1, α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ B ∈ Set.range errataBlockConfig, dist 0 (phiInfinite α q B) < 1 / 2 :=
      Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (hunif (1 / 2) (by norm_num))
    obtain ⟨α, hα_ioo, hα_unif⟩ := hev.exists
    have h0 : Tendsto (fun M : ℕ ↦ α ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hα_ioo.1.le hα_ioo.2
    have hpow : Tendsto (fun M : ℕ ↦ 1 - 2 * (α * α ^ M) / (1 + α)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_const_nhds.mul (tendsto_const_nhds.mul h0)).div_const (1 + α))
    obtain ⟨M, hM⟩ := (hpow.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    have hlt := hα_unif (errataBlockConfig M) ⟨M, rfl⟩
    rw [Real.dist_eq, zero_sub, abs_neg, hphi α hα_ioo M, pow_succ'] at hlt
    rw [abs_of_nonneg (by linarith)] at hlt
    linarith
  refine ⟨hD_compact, hD_conv, hD_ne, hf_mod, rfl, hq_bdd, hcfg, hces, hinner, hphi,
    hunif_range, fun hunif_all ↦ hunif_range ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif_all ⊢
  intro ε hε
  filter_upwards [hunif_all ε hε] with α hα B hB
  rcases hB with ⟨M, rfl⟩
  have hmem :
      errataBlockConfig M ∈ {B | IsParamConfigOn D B ∧
        ∃ ℓ, Tendsto (fun N ↦ symmCesaroMean (fun i ↦ q i (B i)) N) atTop (𝓝 ℓ)} :=
    ⟨hcfg M, 0, hces M⟩
  have hdist := hα (errataBlockConfig M) hmem
  rwa [(hces M).limUnder_eq] at hdist

end Papers.arxiv_2507_01044
