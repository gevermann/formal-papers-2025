/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margarita Geleta, Daniel Mas Montserrat,
   Alexander G. Ioannidis, "A Tsallis-Entropy Lens on Genetic Variation", arXiv:2511.03063 (v1),
   https://arxiv.org/abs/2511.03063, DOI: https://doi.org/10.1109/ICASSP55912.2026.11461540.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03063.ShannonMutualInfo

/-!
# One-vs-Rest $F_q$ (OVR) and Leave-One-Out Influence $\Delta F_q$ (LOO)

Formalizes the regional separation and attribution statistics of Sections 3.4 and 3.5:
- **One-vs-Rest $F_q$ (OVR)**: equal-weight ($w_A = w_B = 1/2$) comparison between a focal
  population $c \in \mathcal{R}$ and the pooled complement $\mathcal{R} \setminus \{c\}$,
  including $[0, 1]$ bounds, zero-differentiation characterization, the $q = 2$ quadratic
  identity $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$, and the $q = 1$ reduction
  $\Delta_1^{\mathrm{OVR}} = D_{\mathrm{JS}}(\mathrm{Bern}(p_A) \parallel \mathrm{Bern}(p_B))$.
- **Leave-One-Out influence $\Delta F_q$ (LOO)**: equal-weight regional statistic
  $F_q^{(\mathcal{R})}$ and leave-one-out influence
  $\Delta F_q(c) = F_q^{(\mathcal{R})} - F_q^{(\mathcal{R} \setminus \{c\})}$, proving $[-1, 1]$
  bounds, the homogenizer theorem ($\Delta F_q(c) \le 0$ when $c$ matches the complement mean),
  the structure-driver theorem ($\Delta F_q(c) > 0$ when $\mathcal{R} \setminus \{c\}$ is
  homogeneous and $c$ differs), and concrete non-degenerate multi-population instantiations.

## Main declarations

- `restPooledFreq`, `ovrWeights`, `ovrPairFreq`, `ovrTotalTsallisEntropy`,
  `ovrWithinTsallisEntropy`, `ovrAbsTsallisDiff`, `ovrTsallisFStat`.
- `ovrTsallisFStat_nonneg`, `ovrTsallisFStat_le_one`, `ovrTsallisFStat_eq_zero_iff`,
  `ovrAbsTsallisDiff_two_eq`, `ovrAbsTsallisDiff_one_eq_jensenShannonDiv`.
- `regionalPooledFreq`, `regionalTotalTsallisEntropy`, `regionalWithinTsallisEntropy`,
  `regionalAbsTsallisDiff`, `regionalTsallisFStat`, `looTsallisInfluence`.
- `looTsallisInfluence_mem_Icc`, `looTsallisInfluence_of_eq_rest_mean`,
  `looTsallisInfluence_pos_of_homogeneous_rest`.
- `exists_regional_driver_and_homogenizer`.

## Source correspondence

In `IEEE-conference-template-062824.tex` (`arXiv:2511.03063v1`):
- Section 3.4 (*One-vs-Rest $F_q$ (OVR): Per-Population Separation Within a Region*):
  `restPooledFreq`, `ovrWeights`, `ovrPairFreq`, `ovrTotalTsallisEntropy`,
  `ovrWithinTsallisEntropy`, `ovrAbsTsallisDiff`, `ovrTsallisFStat`,
  `ovrPooledFreq_eq`, `ovrAbsTsallisDiff_nonneg`, `ovrTsallisFStat_nonneg`,
  `ovrTsallisFStat_le_one`, `ovrTsallisFStat_eq_zero_iff`,
  `ovrAbsTsallisDiff_two_eq`, `ovrAbsTsallisDiff_one_eq_jensenShannonDiv`.
- Section 3.5 (*Leave-One-Out influence $\Delta F_q$ (LOO): a Population's Contribution to
  Regional Structure*):
  `regionalPooledFreq`, `regionalTotalTsallisEntropy`, `regionalWithinTsallisEntropy`,
  `regionalAbsTsallisDiff`, `regionalTsallisFStat`, `looTsallisInfluence`,
  `regionalTsallisFStat_nonneg`, `regionalTsallisFStat_le_one`,
  `looTsallisInfluence_mem_Icc`, `looTsallisInfluence_of_eq_rest_mean`,
  `looTsallisInfluence_pos_of_homogeneous_rest`,
  `exists_regional_driver_and_homogenizer`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2511_03063

section OneVsRest

variable {ι L : Type*} [DecidableEq ι]

/-- Pooled allele frequency of the rest group $\mathcal{R} \setminus \{c\}$:
$p_{B} = \frac{1}{|\mathcal{R} \setminus \{c\}|} \sum_{k \in \mathcal{R} \setminus \{c\}} p_k$. -/
def restPooledFreq (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  (∑ k ∈ R.erase c, p k) / ((R.erase c).card : ℝ)

/-- Definitional unfolding of `restPooledFreq`. -/
lemma restPooledFreq_def (R : Finset ι) (c : ι) (p : ι → ℝ) :
    restPooledFreq R c p = (∑ k ∈ R.erase c, p k) / ((R.erase c).card : ℝ) := rfl

/-- When $\mathcal{R} \setminus \{c\}$ is nonempty and every $p_k \in [0, 1]$, the rest pooled
frequency lies in $[0, 1]$. -/
theorem restPooledFreq_mem_Icc {R : Finset ι} {c : ι} (hne : (R.erase c).Nonempty)
    {p : ι → ℝ} (hp : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    restPooledFreq R c p ∈ Set.Icc (0 : ℝ) 1 := by
  have hcard : (0 : ℝ) < (R.erase c).card := Nat.cast_pos.mpr hne.card_pos
  rw [restPooledFreq_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun k hk ↦ (hp k hk).1) hcard.le, ?_⟩
  rw [div_le_one hcard]
  calc
    ∑ k ∈ R.erase c, p k ≤ ∑ _k ∈ R.erase c, (1 : ℝ) :=
      Finset.sum_le_sum fun k hk ↦ (hp k hk).2
    _ = ((R.erase c).card : ℝ) := by simp

/-- Equal group weights $w_A = w_B = 1/2$ for One-vs-Rest comparison. -/
def ovrWeights : Fin 2 → ℝ := binaryPrior (1 / 2)

/-- Definitional unfolding of `ovrWeights`. -/
lemma ovrWeights_def : ovrWeights = binaryPrior (1 / 2) := rfl

@[simp, grind =] lemma ovrWeights_zero : ovrWeights 0 = 1 / 2 := by
  rw [ovrWeights_def, binaryPrior_zero]

@[simp, grind =] lemma ovrWeights_one : ovrWeights 1 = 1 / 2 := by
  rw [ovrWeights_def, binaryPrior_one]; norm_num

lemma isProbDist_ovrWeights : IsProbDist ovrWeights :=
  isProbDist_binaryPrior (by norm_num) (by norm_num)

/-- Two-group frequency pair `![p c, restPooledFreq R c p]` for One-vs-Rest comparison. -/
def ovrPairFreq (R : Finset ι) (c : ι) (p : ι → ℝ) : Fin 2 → ℝ :=
  ![p c, restPooledFreq R c p]

/-- Definitional unfolding of `ovrPairFreq`. -/
lemma ovrPairFreq_def (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p = ![p c, restPooledFreq R c p] := rfl

@[simp, grind =] lemma ovrPairFreq_zero (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p 0 = p c := rfl

@[simp, grind =] lemma ovrPairFreq_one (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrPairFreq R c p 1 = restPooledFreq R c p := rfl

/-- OVR pooled allele frequency $\bar{p}^{\mathrm{OVR}} = \frac{1}{2}(p_A + p_B)$. -/
theorem ovrPooledFreq_eq (R : Finset ι) (c : ι) (p : ι → ℝ) :
    pooledFreq ovrWeights (ovrPairFreq R c p) = (p c + restPooledFreq R c p) / 2 := by
  rw [pooledFreq_def, Fin.sum_univ_two, ovrWeights_zero, ovrWeights_one,
    ovrPairFreq_zero, ovrPairFreq_one]
  ring

/-- Per-locus OVR total Tsallis $q$-entropy $S_q(\mathrm{Bern}(\bar{p}^{\mathrm{OVR}}))$. -/
def ovrTotalTsallisEntropy (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  totalTsallisEntropy q ovrWeights (ovrPairFreq R c p)

/-- Per-locus OVR within-group Tsallis $q$-entropy
$\frac{1}{2} S_q(\mathrm{Bern}(p_A)) + \frac{1}{2} S_q(\mathrm{Bern}(p_B))$. -/
def ovrWithinTsallisEntropy (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  withinTsallisEntropy q ovrWeights (ovrPairFreq R c p)

/-- Per-locus OVR absolute $q$-differentiation $\Delta_q^{\mathrm{OVR}}$. -/
def ovrAbsTsallisDiff (q : ℝ) (R : Finset ι) (c : ι) (p : ι → ℝ) : ℝ :=
  absTsallisDiff q ovrWeights (ovrPairFreq R c p)

/-- Genome-wide micro-averaged One-vs-Rest statistic $F_q^{\mathrm{OVR}}$ across loci
$\ell \in L$. -/
def ovrTsallisFStat [Fintype L] (q : ℝ) (R : Finset ι) (c : ι) (p : ι → L → ℝ) : ℝ :=
  microAvgTsallisFStat q ovrWeights (fun i ℓ ↦ ovrPairFreq R c (fun k ↦ p k ℓ) i)

private lemma ovrPairFreq_mem_Icc {R : Finset ι} {c : ι} (hne : (R.erase c).Nonempty)
    {p : ι → ℝ} (hpc : p c ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    ovrPairFreq R c p i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · exact hpc
  · exact restPooledFreq_mem_Icc hne hprest

/-- Per-locus OVR absolute $q$-differentiation is non-negative for all $q > 0$. -/
theorem ovrAbsTsallisDiff_nonneg {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → ℝ} (hpc : p c ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ovrAbsTsallisDiff q R c p :=
  absTsallisDiff_nonneg hq isProbDist_ovrWeights (ovrPairFreq_mem_Icc hne hpc hprest)

/-- Genome-wide OVR $F_q^{\mathrm{OVR}}$ is non-negative for all $q > 0$. -/
theorem ovrTsallisFStat_nonneg [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → L → ℝ}
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ovrTsallisFStat q R c p :=
  microAvgTsallisFStat_nonneg hq isProbDist_ovrWeights
    fun i ℓ ↦ ovrPairFreq_mem_Icc hne (hpc ℓ) (fun k hk ↦ hprest k hk ℓ) i

/-- Genome-wide OVR $F_q^{\mathrm{OVR}}$ is at most $1$ for all $q > 0$. -/
theorem ovrTsallisFStat_le_one [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → L → ℝ}
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    ovrTsallisFStat q R c p ≤ 1 :=
  microAvgTsallisFStat_le_one hq isProbDist_ovrWeights
    fun i ℓ ↦ ovrPairFreq_mem_Icc hne (hpc ℓ) (fun k hk ↦ hprest k hk ℓ) i

/-- For $q > 0$ and positive total OVR denominator, $F_q^{\mathrm{OVR}}(c) = 0$ if and only if
focal population $c$ has the same allele frequency as the pooled rest at every locus $\ell$. -/
theorem ovrTsallisFStat_eq_zero_iff [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → L → ℝ}
    (hpc : ∀ ℓ, p c ℓ ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1)
    (htot : 0 < ∑ ℓ : L, ovrTotalTsallisEntropy q R c (fun k ↦ p k ℓ)) :
    ovrTsallisFStat q R c p = 0 ↔
      ∀ ℓ : L, p c ℓ = restPooledFreq R c (fun k ↦ p k ℓ) := by
  have hwpos : ∀ i : Fin 2, 0 < ovrWeights i := by
    intro i; fin_cases i <;> norm_num [ovrWeights_zero, ovrWeights_one]
  rw [ovrTsallisFStat, microAvgTsallisFStat_def, div_eq_zero_iff]
  change (∑ ℓ : L, ovrAbsTsallisDiff q R c (fun k ↦ p k ℓ)) = 0 ∨
      (∑ ℓ : L, ovrTotalTsallisEntropy q R c (fun k ↦ p k ℓ)) = 0 ↔
    ∀ ℓ : L, p c ℓ = restPooledFreq R c (fun k ↦ p k ℓ)
  rw [or_iff_left htot.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦
      ovrAbsTsallisDiff_nonneg hq hne (hpc ℓ) (fun k hk ↦ hprest k hk ℓ)]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun ℓ ↦ ?_
  rw [ovrAbsTsallisDiff, absTsallisDiff_eq_zero_iff hq isProbDist_ovrWeights hwpos
    (ovrPairFreq_mem_Icc hne (hpc ℓ) (fun k hk ↦ hprest k hk ℓ)), ovrPooledFreq_eq]
  constructor
  · intro hall
    have h0 := hall 0
    rw [ovrPairFreq_zero] at h0
    linarith
  · intro heq i
    fin_cases i
    · simp [ovrPairFreq_zero]; linarith
    · simp [ovrPairFreq_one]; linarith

/-- At $q = 2$, $\Delta_2^{\mathrm{OVR}} = \frac{1}{2}(p_A - p_B)^2$. -/
theorem ovrAbsTsallisDiff_two_eq (R : Finset ι) (c : ι) (p : ι → ℝ) :
    ovrAbsTsallisDiff 2 R c p = (1 / 2) * (p c - restPooledFreq R c p) ^ 2 := by
  rw [ovrAbsTsallisDiff, absTsallisDiff_two_eq isProbDist_ovrWeights.sum_eq_one,
    weightedAlleleVar_def, Fin.sum_univ_two, ovrWeights_zero, ovrWeights_one,
    ovrPairFreq_zero, ovrPairFreq_one, ovrPooledFreq_eq]
  ring

/-- At $q = 1$, $\Delta_1^{\mathrm{OVR}}$ equals the Jensen–Shannon divergence between
$\mathrm{Bern}(p_A)$ and $\mathrm{Bern}(p_B)$. -/
theorem ovrAbsTsallisDiff_one_eq_jensenShannonDiv {R : Finset ι} {c : ι}
    (hne : (R.erase c).Nonempty) {p : ι → ℝ} (hpc : p c ∈ Set.Icc (0 : ℝ) 1)
    (hprest : ∀ k ∈ R.erase c, p k ∈ Set.Icc (0 : ℝ) 1) :
    ovrAbsTsallisDiff 1 R c p =
      (jensenShannonDiv
        (isProbDist_binaryPrior hpc.1 hpc.2).toPMF.toMeasure
        (isProbDist_binaryPrior (restPooledFreq_mem_Icc hne hprest).1
          (restPooledFreq_mem_Icc hne hprest).2).toPMF.toMeasure).toReal := by
  have hb := restPooledFreq_mem_Icc hne hprest
  have hbar := pooledFreq_mem_Icc isProbDist_ovrWeights (ovrPairFreq_mem_Icc hne hpc hprest)
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hmix_eq :
      ((isProbDist_binaryPrior hpc.1 hpc.2).toPMF.mix hhalf
        (isProbDist_binaryPrior hb.1 hb.2).toPMF) =
      (isProbDist_binaryPrior hbar.1 hbar.2).toPMF := by
    ext a
    have h1 : (((isProbDist_binaryPrior hpc.1 hpc.2).toPMF.mix hhalf
        (isProbDist_binaryPrior hb.1 hb.2).toPMF) a).toReal =
        ((isProbDist_binaryPrior hbar.1 hbar.2).toPMF a).toReal := by
      rw [PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ a))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ a)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
        NNReal.coe_ofNat,
        (isProbDist_binaryPrior hpc.1 hpc.2).toReal_toPMF_apply,
        (isProbDist_binaryPrior hb.1 hb.2).toReal_toPMF_apply,
        (isProbDist_binaryPrior hbar.1 hbar.2).toReal_toPMF_apply, ovrPooledFreq_eq]
      fin_cases a
      · change (2 : ℝ)⁻¹ * binaryPrior (p c) 0 + (2 : ℝ)⁻¹ * binaryPrior (restPooledFreq R c p) 0 =
          binaryPrior ((p c + restPooledFreq R c p) / 2) 0
        simp only [binaryPrior_zero]; ring
      · change (2 : ℝ)⁻¹ * binaryPrior (p c) 1 + (2 : ℝ)⁻¹ * binaryPrior (restPooledFreq R c p) 1 =
          binaryPrior ((p c + restPooledFreq R c p) / 2) 1
        simp only [binaryPrior_one]; ring
    have hne1 := PMF.apply_ne_top ((isProbDist_binaryPrior hpc.1 hpc.2).toPMF.mix hhalf
      (isProbDist_binaryPrior hb.1 hb.2).toPMF) a
    have hne2 := PMF.apply_ne_top (isProbDist_binaryPrior hbar.1 hbar.2).toPMF a
    rwa [ENNReal.toReal_eq_toReal_iff' hne1 hne2] at h1
  rw [← pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv, hmix_eq,
    ← (isProbDist_binaryPrior hbar.1 hbar.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    ← (isProbDist_binaryPrior hpc.1 hpc.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    ← (isProbDist_binaryPrior hb.1 hb.2).finiteShannonEntropy_eq_pmfShannonEntropyReal,
    ovrAbsTsallisDiff, absTsallisDiff_def, totalTsallisEntropy_def, withinTsallisEntropy_def,
    Fin.sum_univ_two, ovrWeights_zero, ovrWeights_one, ovrPairFreq_zero, ovrPairFreq_one,
    binaryTsallisEntropy_one, binaryTsallisEntropy_one, binaryTsallisEntropy_one,
    binaryShannonEntropy_def, binaryShannonEntropy_def, binaryShannonEntropy_def]
  ring

end OneVsRest

/-! ### 1. Section 3.5: Regional $F_q^{(\mathcal{R})}$ and Leave-One-Out Influence $\Delta F_q$ -/

section LeaveOneOut

variable {ι L : Type*}

/-- Equal-weighted regional pooled frequency
$\bar{p}^{(\mathcal{R})} = \frac{1}{|\mathcal{R}|} \sum_{k \in \mathcal{R}} p_k$. -/
def regionalPooledFreq (R : Finset ι) (p : ι → ℝ) : ℝ :=
  (∑ k ∈ R, p k) / (R.card : ℝ)

/-- Regional total Tsallis $q$-entropy $S_q(\mathrm{Bern}(\bar{p}^{(\mathcal{R})}))$. -/
def regionalTotalTsallisEntropy (q : ℝ) (R : Finset ι) (p : ι → ℝ) : ℝ :=
  binaryTsallisEntropy q (regionalPooledFreq R p)

/-- Regional mean within-population Tsallis $q$-entropy
$\frac{1}{|\mathcal{R}|} \sum_{k \in \mathcal{R}} S_q(\mathrm{Bern}(p_k))$. -/
def regionalWithinTsallisEntropy (q : ℝ) (R : Finset ι) (p : ι → ℝ) : ℝ :=
  (∑ k ∈ R, binaryTsallisEntropy q (p k)) / (R.card : ℝ)

/-- Regional absolute $q$-differentiation
$\Delta_q^{(\mathcal{R})} = S_q(\mathrm{Bern}(\bar{p}^{(\mathcal{R})})) -
\frac{1}{|\mathcal{R}|} \sum_{k \in \mathcal{R}} S_q(\mathrm{Bern}(p_k))$. -/
def regionalAbsTsallisDiff (q : ℝ) (R : Finset ι) (p : ι → ℝ) : ℝ :=
  regionalTotalTsallisEntropy q R p - regionalWithinTsallisEntropy q R p

/-- Equal-weighted regional Tsallis $q$-statistic $F_q^{(\mathcal{R})}$ (Eq. 10). -/
def regionalTsallisFStat [Fintype L] (q : ℝ) (R : Finset ι) (p : ι → L → ℝ) : ℝ :=
  (∑ ℓ : L, regionalAbsTsallisDiff q R (fun k ↦ p k ℓ)) /
    (∑ ℓ : L, regionalTotalTsallisEntropy q R (fun k ↦ p k ℓ))

/-- Leave-One-Out (LOO) influence of population $c \in \mathcal{R}$ on regional differentiation:
$\Delta F_q(c) = F_q^{(\mathcal{R})} - F_q^{(\mathcal{R} \setminus \{c\})}$ (Eq. 11). -/
def looTsallisInfluence [DecidableEq ι] [Fintype L] (q : ℝ) (R : Finset ι) (c : ι)
    (p : ι → L → ℝ) : ℝ :=
  regionalTsallisFStat q R p - regionalTsallisFStat q (R.erase c) p

private lemma isProbDist_uniformSubtype {R : Finset ι} (hne : R.Nonempty) :
    IsProbDist (fun _ : R ↦ ((R.card : ℝ))⁻¹) := by
  have hcard : (0 : ℝ) < R.card := Nat.cast_pos.mpr hne.card_pos
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, hcard.ne']

private lemma regionalAbsTsallisDiff_eq_absTsallisDiff (q : ℝ) (R : Finset ι) (p : ι → ℝ) :
    regionalAbsTsallisDiff q R p =
      absTsallisDiff q (fun _ : R ↦ ((R.card : ℝ))⁻¹) (fun k : R ↦ p k.1) := by
  rw [regionalAbsTsallisDiff, regionalTotalTsallisEntropy, regionalWithinTsallisEntropy,
    regionalPooledFreq, absTsallisDiff_def, totalTsallisEntropy_def, withinTsallisEntropy_def,
    pooledFreq_def]
  have hsum1 : ∑ k : R, ((R.card : ℝ))⁻¹ * p k.1 = (∑ k ∈ R, p k) / (R.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_coe_sort R p, inv_mul_eq_div]
  have hsum2 : ∑ k : R, ((R.card : ℝ))⁻¹ * binaryTsallisEntropy q (p k.1) =
      (∑ k ∈ R, binaryTsallisEntropy q (p k)) / (R.card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_coe_sort R (fun k ↦ binaryTsallisEntropy q (p k)),
      inv_mul_eq_div]
  rw [hsum1, hsum2]

/-- Regional $F_q^{(\mathcal{R})}$ equals `microAvgTsallisFStat` with uniform weights
$w_k = 1 / |\mathcal{R}|$. -/
theorem regionalTsallisFStat_eq_microAvg [Fintype L] (q : ℝ) (R : Finset ι) (p : ι → L → ℝ) :
    regionalTsallisFStat q R p =
      microAvgTsallisFStat q (fun _ : R ↦ ((R.card : ℝ))⁻¹) (fun k ℓ ↦ p k.1 ℓ) := by
  rw [regionalTsallisFStat, microAvgTsallisFStat_def]
  simp_rw [regionalAbsTsallisDiff_eq_absTsallisDiff]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [regionalTotalTsallisEntropy, regionalPooledFreq, totalTsallisEntropy_def, pooledFreq_def,
    ← Finset.mul_sum, Finset.sum_coe_sort R (fun k ↦ p k ℓ), inv_mul_eq_div]

/-- Regional $F_q^{(\mathcal{R})}$ is non-negative for all $q > 0$ on any nonempty region. -/
theorem regionalTsallisFStat_nonneg [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι}
    (hne : R.Nonempty) {p : ι → L → ℝ} (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ regionalTsallisFStat q R p := by
  rw [regionalTsallisFStat_eq_microAvg]
  exact microAvgTsallisFStat_nonneg hq (isProbDist_uniformSubtype hne)
    fun k ℓ ↦ hp k.1 k.2 ℓ

/-- Regional $F_q^{(\mathcal{R})}$ is at most $1$ for all $q > 0$ on any nonempty region. -/
theorem regionalTsallisFStat_le_one [Fintype L] {q : ℝ} (hq : 0 < q) {R : Finset ι}
    (hne : R.Nonempty) {p : ι → L → ℝ} (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    regionalTsallisFStat q R p ≤ 1 := by
  rw [regionalTsallisFStat_eq_microAvg]
  exact microAvgTsallisFStat_le_one hq (isProbDist_uniformSubtype hne)
    fun k ℓ ↦ hp k.1 k.2 ℓ

/-- **Bounds on LOO influence (Section 3.5)**: $-1 \le \Delta F_q(c) \le 1$ whenever $q > 0$ and
$|\mathcal{R}| \ge 2$. -/
theorem looTsallisInfluence_mem_Icc [DecidableEq ι] [Fintype L] {q : ℝ} (hq : 0 < q)
    {R : Finset ι} {c : ι} (hcard : 2 ≤ R.card) {p : ι → L → ℝ}
    (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1) :
    looTsallisInfluence q R c p ∈ Set.Icc (-1 : ℝ) 1 := by
  have hne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hne' : (R.erase c).Nonempty := by
    refine Finset.card_pos.mp ?_
    by_cases hc : c ∈ R
    · rw [Finset.card_erase_of_mem hc]; omega
    · rw [Finset.erase_eq_of_notMem hc]; omega
  have h1 := regionalTsallisFStat_nonneg hq hne hp
  have h2 := regionalTsallisFStat_le_one hq hne hp
  have h3 := regionalTsallisFStat_nonneg hq hne' fun k hk ℓ ↦ hp k (Finset.mem_of_mem_erase hk) ℓ
  have h4 := regionalTsallisFStat_le_one hq hne' fun k hk ℓ ↦ hp k (Finset.mem_of_mem_erase hk) ℓ
  rw [looTsallisInfluence, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- **Homogenizer theorem (Section 3.5)**: if focal population $c \in \mathcal{R}$ has allele
frequencies equal to the complement mean $p_{c\ell} = p_{\mathcal{R} \setminus \{c\}, \ell}$ at
every locus $\ell$, then adding $c$ preserves the pooled mean while diluting between-population
differentiation by $(|\mathcal{R}| - 1) / |\mathcal{R}|$, so
$\Delta F_q(c) = -\frac{1}{|\mathcal{R}|} F_q^{(\mathcal{R} \setminus \{c\})} \le 0$. -/
theorem looTsallisInfluence_of_eq_rest_mean [DecidableEq ι] [Fintype L] (q : ℝ) {R : Finset ι}
    {c : ι} (hc : c ∈ R) (hcard : 2 ≤ R.card) {p : ι → L → ℝ}
    (hmean : ∀ ℓ : L, p c ℓ = restPooledFreq R c (fun k ↦ p k ℓ)) :
    looTsallisInfluence q R c p =
      -(1 / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p := by
  have hK : (0 : ℝ) < R.card := Nat.cast_pos.mpr (by omega)
  have herase_card : (R.erase c).card = R.card - 1 := Finset.card_erase_of_mem hc
  have hK1_cast : ((R.erase c).card : ℝ) = (R.card : ℝ) - 1 := by
    rw [herase_card, Nat.cast_sub (by omega), Nat.cast_one]
  have hR1_ne : (R.card : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : R.card ≠ 1))
  have hpool : ∀ ℓ : L, regionalPooledFreq R (fun k ↦ p k ℓ) =
      regionalPooledFreq (R.erase c) (fun k ↦ p k ℓ) := by
    intro ℓ
    have hsum : ∑ k ∈ R, p k ℓ = p c ℓ + ∑ k ∈ R.erase c, p k ℓ :=
      (Finset.add_sum_erase R (fun k ↦ p k ℓ) hc).symm
    have hpc : p c ℓ = (∑ k ∈ R.erase c, p k ℓ) / ((R.erase c).card : ℝ) := hmean ℓ
    rw [regionalPooledFreq, regionalPooledFreq, hsum, hpc, hK1_cast]
    field_simp [hK.ne', hR1_ne]
    ring
  have habs : ∀ ℓ : L, regionalAbsTsallisDiff q R (fun k ↦ p k ℓ) =
      (((R.card : ℝ) - 1) / (R.card : ℝ)) *
        regionalAbsTsallisDiff q (R.erase c) (fun k ↦ p k ℓ) := by
    intro ℓ
    have hsumS : ∑ k ∈ R, binaryTsallisEntropy q (p k ℓ) =
        binaryTsallisEntropy q (p c ℓ) + ∑ k ∈ R.erase c, binaryTsallisEntropy q (p k ℓ) :=
      (Finset.add_sum_erase R (fun k ↦ binaryTsallisEntropy q (p k ℓ)) hc).symm
    have hrest_eq : (∑ k ∈ R.erase c, p k ℓ) / ((R.erase c).card : ℝ) =
        regionalPooledFreq (R.erase c) (fun k ↦ p k ℓ) := rfl
    rw [regionalAbsTsallisDiff, regionalTotalTsallisEntropy, regionalWithinTsallisEntropy,
      regionalAbsTsallisDiff, regionalTotalTsallisEntropy, regionalWithinTsallisEntropy,
      hpool ℓ, hsumS, hmean ℓ, restPooledFreq_def, hrest_eq, hK1_cast]
    field_simp [hK.ne', hR1_ne]
    ring
  have hreg : regionalTsallisFStat q R p =
      (((R.card : ℝ) - 1) / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p := by
    rw [regionalTsallisFStat, regionalTsallisFStat]
    simp_rw [habs, regionalTotalTsallisEntropy, hpool]
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [looTsallisInfluence, hreg]
  have hsub : (((R.card : ℝ) - 1) / (R.card : ℝ)) - 1 = -(1 / (R.card : ℝ)) := by
    field_simp [hK.ne']
    ring
  calc
    (((R.card : ℝ) - 1) / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p -
        regionalTsallisFStat q (R.erase c) p =
      ((((R.card : ℝ) - 1) / (R.card : ℝ)) - 1) * regionalTsallisFStat q (R.erase c) p := by ring
    _ = -(1 / (R.card : ℝ)) * regionalTsallisFStat q (R.erase c) p := by rw [hsub]

/-- **Structure-driver theorem (Section 3.5)**: if all populations in $\mathcal{R} \setminus \{c\}$
are genetically identical ($p_{k\ell} = p_0(\ell)$) while focal population $c \in \mathcal{R}$
differs at some locus $\ell_0$, then $F_q^{(\mathcal{R} \setminus \{c\})} = 0$ and
$\Delta F_q(c) = F_q^{(\mathcal{R})} > 0$. -/
theorem looTsallisInfluence_pos_of_homogeneous_rest [DecidableEq ι] [Fintype L] {q : ℝ}
    (hq : 0 < q) {R : Finset ι} {c : ι} (hc : c ∈ R) (hcard : 2 ≤ R.card) {p : ι → L → ℝ}
    (hp : ∀ k ∈ R, ∀ ℓ, p k ℓ ∈ Set.Icc (0 : ℝ) 1)
    {p₀ : L → ℝ} (hrest : ∀ k ∈ R.erase c, ∀ ℓ, p k ℓ = p₀ ℓ)
    {ℓ₀ : L} (hdiff : p c ℓ₀ ≠ p₀ ℓ₀) :
    0 < looTsallisInfluence q R c p := by
  have herase_card : (R.erase c).card = R.card - 1 := Finset.card_erase_of_mem hc
  have hne' : (R.erase c).Nonempty := Finset.card_pos.mp (by omega)
  have hrest_zero : regionalTsallisFStat q (R.erase c) p = 0 := by
    rw [regionalTsallisFStat]
    have hnum : ∑ ℓ : L, regionalAbsTsallisDiff q (R.erase c) (fun k ↦ p k ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [regionalAbsTsallisDiff_eq_absTsallisDiff,
        absTsallisDiff_eq_zero_iff hq (isProbDist_uniformSubtype hne')
          (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hne'.card_pos))
          (fun k ↦ hp k.1 (Finset.mem_of_mem_erase k.2) ℓ)]
      intro k
      rw [hrest k.1 k.2 ℓ, pooledFreq_def]
      have hconst : ∑ j : R.erase c, ((R.erase c).card : ℝ)⁻¹ * p j.1 ℓ = p₀ ℓ := by
        simp_rw [fun j : R.erase c ↦ hrest j.1 j.2 ℓ]
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne'.card_pos.ne'), one_mul]
      exact hconst.symm
    rw [hnum, zero_div]
  have hne : R.Nonempty := ⟨c, hc⟩
  have hpos_num : 0 < ∑ ℓ : L, regionalAbsTsallisDiff q R (fun k ↦ p k ℓ) := by
    refine Finset.sum_pos' (fun ℓ _ ↦ ?_) ⟨ℓ₀, Finset.mem_univ ℓ₀, ?_⟩
    · rw [regionalAbsTsallisDiff_eq_absTsallisDiff]
      exact absTsallisDiff_nonneg hq (isProbDist_uniformSubtype hne) fun k ↦ hp k.1 k.2 ℓ
    · rw [regionalAbsTsallisDiff_eq_absTsallisDiff]
      have hnn := absTsallisDiff_nonneg hq (isProbDist_uniformSubtype hne)
        fun k ↦ hp k.1 k.2 ℓ₀
      have hne0 : absTsallisDiff q (fun _ : R ↦ ((R.card : ℝ))⁻¹) (fun k : R ↦ p k.1 ℓ₀) ≠ 0 := by
        intro heq
        rw [absTsallisDiff_eq_zero_iff hq (isProbDist_uniformSubtype hne)
          (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hne.card_pos))
          (fun k ↦ hp k.1 k.2 ℓ₀)] at heq
        obtain ⟨k₁, hk₁⟩ := hne'
        have hc_eq := heq ⟨c, hc⟩
        have hk₁_eq := heq ⟨k₁, Finset.mem_of_mem_erase hk₁⟩
        rw [hrest k₁ hk₁ ℓ₀] at hk₁_eq
        exact hdiff (hc_eq.trans hk₁_eq.symm)
      exact lt_of_le_of_ne hnn (Ne.symm hne0)
  have hpos_den : 0 < ∑ ℓ : L, regionalTotalTsallisEntropy q R (fun k ↦ p k ℓ) :=
    lt_of_lt_of_le hpos_num (Finset.sum_le_sum fun ℓ _ ↦ by
      rw [regionalAbsTsallisDiff_eq_absTsallisDiff, regionalTotalTsallisEntropy,
        regionalPooledFreq]
      have hle := absTsallisDiff_le_totalTsallisEntropy hq (isProbDist_uniformSubtype hne)
        fun k ↦ hp k.1 k.2 ℓ
      rw [totalTsallisEntropy_def, pooledFreq_def, ← Finset.mul_sum,
        Finset.sum_coe_sort R (fun k ↦ p k ℓ), inv_mul_eq_div] at hle
      exact hle)
  rw [looTsallisInfluence, hrest_zero, sub_zero, regionalTsallisFStat]
  exact div_pos hpos_num hpos_den

/-! ### 2. Concrete intended-domain non-vacuity and attribution witness -/

private def driverPanel : Fin 3 → Fin 2 → ℝ :=
  ![![1 / 2, 1 / 2], ![0, 0], ![0, 0]]

private lemma driverPanel_zero_zero : driverPanel 0 0 = 1 / 2 := rfl
private lemma driverPanel_zero_one : driverPanel 0 1 = 1 / 2 := rfl
private lemma driverPanel_one_zero : driverPanel 1 0 = 0 := rfl
private lemma driverPanel_one_one : driverPanel 1 1 = 0 := rfl
private lemma driverPanel_two_zero : driverPanel 2 0 = 0 := rfl
private lemma driverPanel_two_one : driverPanel 2 1 = 0 := rfl

private def homogenizerPanel : Fin 3 → Fin 2 → ℝ :=
  ![![1 / 2, 1 / 2], ![1 / 4, 1 / 4], ![0, 0]]

private lemma homogenizerPanel_zero_zero : homogenizerPanel 0 0 = 1 / 2 := rfl
private lemma homogenizerPanel_zero_one : homogenizerPanel 0 1 = 1 / 2 := rfl
private lemma homogenizerPanel_one_zero : homogenizerPanel 1 0 = 1 / 4 := rfl
private lemma homogenizerPanel_one_one : homogenizerPanel 1 1 = 1 / 4 := rfl
private lemma homogenizerPanel_two_zero : homogenizerPanel 2 0 = 0 := rfl
private lemma homogenizerPanel_two_one : homogenizerPanel 2 1 = 0 := rfl

/-- Concrete 3-population, 2-locus panels witnessing both positive structure-driving LOO
influence ($\Delta F_2(0) > 0$) and negative homogenizing LOO influence ($\Delta F_2(1) < 0$). -/
theorem exists_regional_driver_and_homogenizer :
    (∃ (p₁ : Fin 3 → Fin 2 → ℝ),
      (∀ k ℓ, p₁ k ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < looTsallisInfluence 2 Finset.univ 0 p₁) ∧
    (∃ (p₂ : Fin 3 → Fin 2 → ℝ),
      (∀ k ℓ, p₂ k ℓ ∈ Set.Icc (0 : ℝ) 1) ∧
      looTsallisInfluence 2 Finset.univ 1 p₂ < 0) := by
  refine ⟨⟨driverPanel, ?_, ?_⟩, ⟨homogenizerPanel, ?_, ?_⟩⟩
  · intro k ℓ
    fin_cases k <;> fin_cases ℓ
    · change driverPanel 0 0 ∈ _; rw [driverPanel_zero_zero]; norm_num
    · change driverPanel 0 1 ∈ _; rw [driverPanel_zero_one]; norm_num
    · change driverPanel 1 0 ∈ _; rw [driverPanel_one_zero]; norm_num
    · change driverPanel 1 1 ∈ _; rw [driverPanel_one_one]; norm_num
    · change driverPanel 2 0 ∈ _; rw [driverPanel_two_zero]; norm_num
    · change driverPanel 2 1 ∈ _; rw [driverPanel_two_one]; norm_num
  · refine looTsallisInfluence_pos_of_homogeneous_rest (by norm_num) (Finset.mem_univ 0)
      (by simp) (fun k _ ℓ ↦ by
        fin_cases k <;> fin_cases ℓ
        · change driverPanel 0 0 ∈ _; rw [driverPanel_zero_zero]; norm_num
        · change driverPanel 0 1 ∈ _; rw [driverPanel_zero_one]; norm_num
        · change driverPanel 1 0 ∈ _; rw [driverPanel_one_zero]; norm_num
        · change driverPanel 1 1 ∈ _; rw [driverPanel_one_one]; norm_num
        · change driverPanel 2 0 ∈ _; rw [driverPanel_two_zero]; norm_num
        · change driverPanel 2 1 ∈ _; rw [driverPanel_two_one]; norm_num)
      (p₀ := fun _ ↦ 0) ?_ (ℓ₀ := 0) (by rw [driverPanel_zero_zero]; norm_num)
    intro k hk ℓ
    fin_cases k
    · simp at hk
    · fin_cases ℓ
      · exact driverPanel_one_zero
      · exact driverPanel_one_one
    · fin_cases ℓ
      · exact driverPanel_two_zero
      · exact driverPanel_two_one
  · intro k ℓ
    fin_cases k <;> fin_cases ℓ
    · change homogenizerPanel 0 0 ∈ _; rw [homogenizerPanel_zero_zero]; norm_num
    · change homogenizerPanel 0 1 ∈ _; rw [homogenizerPanel_zero_one]; norm_num
    · change homogenizerPanel 1 0 ∈ _; rw [homogenizerPanel_one_zero]; norm_num
    · change homogenizerPanel 1 1 ∈ _; rw [homogenizerPanel_one_one]; norm_num
    · change homogenizerPanel 2 0 ∈ _; rw [homogenizerPanel_two_zero]; norm_num
    · change homogenizerPanel 2 1 ∈ _; rw [homogenizerPanel_two_one]; norm_num
  · have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have hcard2 : (({0, 2} : Finset (Fin 3)).card : ℝ) = 2 := by norm_num
    have hpair : ∀ f : Fin 3 → ℝ, ∑ k ∈ ({0, 2} : Finset (Fin 3)), f k = f 0 + f 2 :=
      fun f ↦ Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)
    have hmean : ∀ ℓ : Fin 2,
        homogenizerPanel 1 ℓ = restPooledFreq Finset.univ 1 (fun k ↦ homogenizerPanel k ℓ) := by
      intro ℓ
      rw [restPooledFreq_def, herase, hpair, hcard2]
      fin_cases ℓ
      · change homogenizerPanel 1 0 = (homogenizerPanel 0 0 + homogenizerPanel 2 0) / 2
        rw [homogenizerPanel_one_zero, homogenizerPanel_zero_zero, homogenizerPanel_two_zero]
        norm_num
      · change homogenizerPanel 1 1 = (homogenizerPanel 0 1 + homogenizerPanel 2 1) / 2
        rw [homogenizerPanel_one_one, homogenizerPanel_zero_one, homogenizerPanel_two_one]
        norm_num
    rw [looTsallisInfluence_of_eq_rest_mean 2 (Finset.mem_univ 1) (by simp) hmean]
    have hpos_erase : 0 < regionalTsallisFStat 2 ((Finset.univ : Finset (Fin 3)).erase 1)
        homogenizerPanel := by
      rw [regionalTsallisFStat, herase]
      have hnum : ∑ ℓ : Fin 2, regionalAbsTsallisDiff 2 {0, 2} (fun k ↦ homogenizerPanel k ℓ) =
          1 / 4 := by
        simp only [Fin.sum_univ_two, regionalAbsTsallisDiff, regionalTotalTsallisEntropy,
          regionalWithinTsallisEntropy, regionalPooledFreq, hpair, hcard2,
          binaryTsallisEntropy_two, binaryHeterozygosity_def,
          homogenizerPanel_zero_zero, homogenizerPanel_zero_one,
          homogenizerPanel_two_zero, homogenizerPanel_two_one]
        norm_num
      have hden : ∑ ℓ : Fin 2, regionalTotalTsallisEntropy 2 {0, 2} (fun k ↦ homogenizerPanel k ℓ) =
          3 / 4 := by
        simp only [Fin.sum_univ_two, regionalTotalTsallisEntropy, regionalPooledFreq, hpair, hcard2,
          binaryTsallisEntropy_two, binaryHeterozygosity_def,
          homogenizerPanel_zero_zero, homogenizerPanel_zero_one,
          homogenizerPanel_two_zero, homogenizerPanel_two_one]
        norm_num
      rw [hnum, hden]
      norm_num
    have hcard3 : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by norm_num
    rw [hcard3]
    linarith

end LeaveOneOut

end Papers.arxiv_2511_03063
