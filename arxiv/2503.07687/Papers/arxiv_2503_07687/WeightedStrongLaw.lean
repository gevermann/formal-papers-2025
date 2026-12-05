module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07687.Defs

import Mathlib.Data.Nat.Nth
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Positivity

/-!
# Bounded-Weight Strong Law of Large Numbers and Jamison--Orey--Pruitt Condition

Formalizes the weighted Strong Law of Large Numbers for bounded positive integer weights
$1 \le p_s \le C$ used in the proof of convergence of the PerCDL common-atom MLE, together with
the Jamison--Orey--Pruitt weight-growth bound $\limsup_{x \to \infty} S(x)/x \le C < \infty$.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without external axioms, by partitioning indices $s \ge 1$ into finitely many weight buckets
$p_s = k$ for $k \in \{1, \dots, \lfloor C \rfloor\}$ and applying
`ProbabilityTheory.strong_law_ae_real` on each infinite bucket.

## Main declarations

- `Papers.«arxiv-2503.07687».totalObsCount`,
  `Papers.«arxiv-2503.07687».weightedPartialSum`: total observation count
  $\sum_{s=1}^S p_s$ and weighted partial sums $\sum_{s=1}^S p_s X_s$.
- `Papers.«arxiv-2503.07687».jamisonCount`,
  `Papers.«arxiv-2503.07687».jamisonCount_mono`,
  `Papers.«arxiv-2503.07687».jamisonCount_partialSum_div_le`,
  `Papers.«arxiv-2503.07687».jamisonCount_le_bound`,
  `Papers.«arxiv-2503.07687».limsup_jamisonCount_div_le`: Jamison--Orey--Pruitt weight-growth
  counting function $S(x) = \#\{n \ge 1 : (\sum_{s=1}^n p_s) / p_n \le x\}$ and upper bounds.
- `Papers.«arxiv-2503.07687».weighted_slln_ae_real`: scalar bounded-weight SLLN under pairwise
  independence and identical distribution.
- `Papers.«arxiv-2503.07687».weighted_slln_ae_matrix`,
  `Papers.«arxiv-2503.07687».weighted_slln_ae_sigma`: entrywise matrix SLLN and specialization
  to empirical Gram matrices $\Sigma_{S,p} / \sum_{s=1}^S p_s$.

## Source correspondence

From `main.tex` (`arXiv:2503.07687v1`):
- Appendix A.2.3 (`\label{theorem:convergence}`, lines 820--828): Jamison--Orey--Pruitt criterion
  and almost-sure convergence $\Sigma_{S,p} / \sum_{s=1}^S p_s \to
  \mathbb{E}_{\mathcal{P}}[\mathcal{L}(a)^\top \mathcal{L}(a)]$.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Papers.arxiv_2503_07687

/-! ### Total Observation Counts and Weighted Partial Sums -/

section WeightedSums

/-- Total number of observations across the first `S` subjects, $\sum_{s=1}^S p_s$. -/
def totalObsCount (p : ℕ → ℕ) (S : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 S, p s

lemma totalObsCount_def (p : ℕ → ℕ) (S : ℕ) :
    totalObsCount p S = ∑ s ∈ Finset.Icc 1 S, p s := by
  rfl

@[simp]
lemma totalObsCount_zero (p : ℕ → ℕ) : totalObsCount p 0 = 0 := by
  rw [totalObsCount_def]
  simp

lemma totalObsCount_cast (p : ℕ → ℕ) (S : ℕ) :
    (totalObsCount p S : ℝ) = ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) := by
  rw [totalObsCount_def, Nat.cast_sum]

lemma boundedObsCounts_one_le {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) : 1 ≤ C := by
  rw [boundedObsCounts_iff] at hp
  have h1 := hp 1 le_rfl
  exact le_trans (by exact_mod_cast h1.1) h1.2

lemma le_totalObsCount {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) (S : ℕ) :
    S ≤ totalObsCount p S := by
  rw [boundedObsCounts_iff] at hp
  rw [totalObsCount_def]
  calc
    S = ∑ _s ∈ Finset.Icc 1 S, 1 := by simp [Nat.card_Icc]
    _ ≤ ∑ s ∈ Finset.Icc 1 S, p s := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      exact (hp s (Finset.mem_Icc.mp hs).1).1

lemma totalObsCount_pos {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) {S : ℕ}
    (hS : 1 ≤ S) : 0 < totalObsCount p S :=
  lt_of_lt_of_le hS (le_totalObsCount hp S)

lemma tendsto_totalObsCount {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) :
    Tendsto (fun S : ℕ ↦ (totalObsCount p S : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun S ↦ by exact_mod_cast le_totalObsCount hp S)
    tendsto_natCast_atTop_atTop

/-- Weighted partial sum $\sum_{s=1}^S p_s X_s$ in a real module `E`. -/
def weightedPartialSum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : ℕ → ℕ) (X : ℕ → E) (S : ℕ) : E :=
  ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • X s

lemma weightedPartialSum_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : ℕ → ℕ) (X : ℕ → E) (S : ℕ) :
    weightedPartialSum p X S = ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • X s := by
  rfl

@[simp]
lemma weightedPartialSum_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : ℕ → ℕ) (X : ℕ → E) : weightedPartialSum p X 0 = 0 := by
  rw [weightedPartialSum_def]
  simp

lemma weightedPartialSum_real (p : ℕ → ℕ) (X : ℕ → ℝ) (S : ℕ) :
    weightedPartialSum p X S = ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * X s := by
  rw [weightedPartialSum_def]
  simp_rw [smul_eq_mul]

end WeightedSums

/-! ### Jamison--Orey--Pruitt Weight-Growth Function -/

section JamisonCondition

/-- Weight-growth counting function
$S(x) = \#\{n \ge 1 : (\sum_{s=1}^n p_s) / p_n \le x\}$. -/
noncomputable def jamisonCount (p : ℕ → ℕ) (x : ℝ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) ≤ x}

lemma jamisonCount_def (p : ℕ → ℕ) (x : ℝ) :
    jamisonCount p x =
      Set.ncard {n : ℕ | 1 ≤ n ∧ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) ≤ x} := by
  rfl

private lemma mem_jamisonSet_le_mul {p : ℕ → ℕ} {C x : ℝ} (hp : BoundedObsCounts p C)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hnx : (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) ≤ x) :
    (n : ℝ) ≤ C * x := by
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (boundedObsCounts_one_le hp)
  rw [boundedObsCounts_iff] at hp
  have hpn := hp n hn1
  have hpn_pos : (0 : ℝ) < (p n : ℝ) := by exact_mod_cast hpn.1
  have hsum_ge : (n : ℝ) ≤ ∑ s ∈ Finset.Icc 1 n, (p s : ℝ) := by
    rw [← totalObsCount_cast]
    exact_mod_cast le_totalObsCount (boundedObsCounts_iff.mpr hp) n
  have hdiv : (n : ℝ) / C ≤ x := by
    calc
      (n : ℝ) / C ≤ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / C :=
        div_le_div_of_nonneg_right hsum_ge hC.le
      _ ≤ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpn_pos hpn.2
      _ ≤ x := hnx
  exact (div_le_iff₀ hC).mp hdiv |>.trans_eq (mul_comm x C)

lemma jamisonCount_finite {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) (x : ℝ) :
    {n : ℕ | 1 ≤ n ∧ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) ≤ x}.Finite := by
  have hC : 0 ≤ C := le_trans zero_le_one (boundedObsCounts_one_le hp)
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc 1 ⌊C * max x 0⌋₊)) ?_
  intro n ⟨hn1, hnx⟩
  simp only [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨hn1, Nat.le_floor ?_⟩
  exact (mem_jamisonSet_le_mul hp hn1 hnx).trans (mul_le_mul_of_nonneg_left (le_max_left x 0) hC)

lemma jamisonCount_mono {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) :
    Monotone (jamisonCount p) := by
  intro x y hxy
  rw [jamisonCount_def, jamisonCount_def]
  refine Set.ncard_le_ncard ?_ (jamisonCount_finite hp y)
  intro n ⟨hn1, hnx⟩
  exact ⟨hn1, hnx.trans hxy⟩

/-- Under `BoundedObsCounts p C`, for every `n`, the Jamison--Orey--Pruitt count at
$(\sum_{s=1}^n p_s) / (C + 1)$ is at most `n`. -/
theorem jamisonCount_partialSum_div_le {p : ℕ → ℕ} {C : ℝ}
    (hp : BoundedObsCounts p C) (n : ℕ) :
    jamisonCount p ((∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (C + 1)) ≤ n := by
  have hC1 : 1 ≤ C := boundedObsCounts_one_le hp
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  rw [jamisonCount_def]
  have hsub : {m : ℕ | 1 ≤ m ∧
      (∑ s ∈ Finset.Icc 1 m, (p s : ℝ)) / (p m : ℝ) ≤
        (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (C + 1)} ⊆
      (Finset.Icc 1 n : Set ℕ) := by
    intro m ⟨hm1, hmx⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hm1, ?_⟩
    by_contra! hnm
    have hle : n ≤ m := Nat.le_of_lt hnm
    rw [boundedObsCounts_iff] at hp
    have hpm := hp m hm1
    have hpm_pos : (0 : ℝ) < (p m : ℝ) := by exact_mod_cast hpm.1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_div] at hmx
      have hm_pos : (0 : ℝ) < (∑ s ∈ Finset.Icc 1 m, (p s : ℝ)) / (p m : ℝ) := by
        have hsum_pos : (0 : ℝ) < ∑ s ∈ Finset.Icc 1 m, (p s : ℝ) := by
          rw [← totalObsCount_cast]
          exact_mod_cast totalObsCount_pos (boundedObsCounts_iff.mpr hp) hm1
        exact div_pos hsum_pos hpm_pos
      linarith
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hsum_n_pos : (0 : ℝ) < ∑ s ∈ Finset.Icc 1 n, (p s : ℝ) := by
        rw [← totalObsCount_cast]
        exact_mod_cast totalObsCount_pos (boundedObsCounts_iff.mpr hp) hn1
      have hsum_le : ∑ s ∈ Finset.Icc 1 n, (p s : ℝ) ≤ ∑ s ∈ Finset.Icc 1 m, (p s : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) ?_
        intro _ _ _; positivity
      have hlt : (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (C + 1) <
          (∑ s ∈ Finset.Icc 1 m, (p s : ℝ)) / (p m : ℝ) := by
        calc
          (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (C + 1)
              < (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / C :=
                div_lt_div_of_pos_left hsum_n_pos hC (lt_add_one C)
          _ ≤ (∑ s ∈ Finset.Icc 1 m, (p s : ℝ)) / C :=
                div_le_div_of_nonneg_right hsum_le hC.le
          _ ≤ (∑ s ∈ Finset.Icc 1 m, (p s : ℝ)) / (p m : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hpm_pos hpm.2
      linarith
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet (Finset.Icc 1 n))
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hcard
  simpa using hcard

/-- Under `BoundedObsCounts p C`, for `0 ≤ x` we have `(jamisonCount p x : ℝ) ≤ C * x`. -/
theorem jamisonCount_le_bound {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C)
    {x : ℝ} (hx : 0 ≤ x) : (jamisonCount p x : ℝ) ≤ C * x := by
  have hC : 0 ≤ C := le_trans zero_le_one (boundedObsCounts_one_le hp)
  rw [jamisonCount_def]
  have hsub : {n : ℕ | 1 ≤ n ∧ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) ≤ x} ⊆
      (Finset.Icc 1 ⌊C * x⌋₊ : Set ℕ) := by
    intro n ⟨hn1, hnx⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hn1, Nat.le_floor (mem_jamisonSet_le_mul hp hn1 hnx)⟩
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet (Finset.Icc 1 ⌊C * x⌋₊))
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hcard
  have hle : Set.ncard {n : ℕ | 1 ≤ n ∧ (∑ s ∈ Finset.Icc 1 n, (p s : ℝ)) / (p n : ℝ) ≤ x} ≤
      ⌊C * x⌋₊ := by simpa using hcard
  exact (by exact_mod_cast hle : (_ : ℝ) ≤ ⌊C * x⌋₊).trans (Nat.floor_le (mul_nonneg hC hx))

/-- Under `BoundedObsCounts p C`, `jamisonCount p x / x ≤ C` for every `0 < x`. -/
theorem jamisonCount_div_le {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C)
    {x : ℝ} (hx : 0 < x) : (jamisonCount p x : ℝ) / x ≤ C :=
  (div_le_iff₀ hx).mpr (jamisonCount_le_bound hp hx.le)

/-- The Jamison--Orey--Pruitt limsup condition $\limsup_{x \to \infty} S(x) / x \le C$. -/
theorem limsup_jamisonCount_div_le {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) :
    Filter.limsup (fun x : ℝ ↦ (jamisonCount p x : ℝ) / x) atTop ≤ C := by
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one hx)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact jamisonCount_div_le hp (lt_of_lt_of_le zero_lt_one hx)

end JamisonCondition

/-! ### Bounded-Weight Strong Law of Large Numbers -/

section BoundedWeightSLLN

private lemma bucket_tendsto_zero_of_finite {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} (Y : ℕ → Ω → ℝ) {p : ℕ → ℕ} {C : ℝ}
    (hp : BoundedObsCounts p C) (k : ℕ)
    (hfin : {s : ℕ | 1 ≤ s ∧ p s = k}.Finite) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun S : ℕ ↦ ((k : ℝ) * ∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω) /
        (totalObsCount p S : ℝ))
      atTop (𝓝 0) := by
  refine ae_of_all μ fun ω ↦ ?_
  let B : ℝ := (k : ℝ) * ∑ s ∈ hfin.toFinset, |Y s ω|
  have hB : Tendsto (fun S : ℕ ↦ B / (totalObsCount p S : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_totalObsCount hp)
  refine squeeze_zero_norm (fun S ↦ ?_) hB
  have hden : |(totalObsCount p S : ℝ)| = (totalObsCount p S : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hden]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
  intro s hs
  rw [Finset.mem_filter, Finset.mem_Icc] at hs
  exact hfin.mem_toFinset.mpr ⟨hs.1.1, hs.2⟩

private lemma bucket_tendsto_zero_of_infinite {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} (Y : ℕ → Ω → ℝ) (p : ℕ → ℕ)
    (hintY : Integrable (Y 1) μ)
    (hindepY : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (Y s) (Y t) μ)
    (hidentY : ∀ s, 1 ≤ s → IdentDistrib (Y s) (Y 1) μ μ)
    (hmeanY : ∫ ω, Y 1 ω ∂μ = 0) (k : ℕ)
    (hinf : {s : ℕ | 1 ≤ s ∧ p s = k}.Infinite) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun S : ℕ ↦ ((k : ℝ) * ∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω) /
        (totalObsCount p S : ℝ))
      atTop (𝓝 0) := by
  let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ p s = k
  let e : ℕ → ℕ := Nat.nth P
  let Z : ℕ → Ω → ℝ := fun n ω ↦ Y (e n) ω
  have he_mem : ∀ n, P (e n) := fun n ↦ Nat.nth_mem_of_infinite hinf n
  have he_inj : Function.Injective e := Nat.nth_injective hinf
  have hintZ : Integrable (Z 0) μ :=
    (hidentY (e 0) (he_mem 0).1).symm.integrable_snd hintY
  have hindepZ : Pairwise fun m n ↦ Z m ⟂ᵢ[μ] Z n := fun m n hmn ↦
    hindepY (e m) (e n) (he_mem m).1 (he_mem n).1 (fun heq ↦ hmn (he_inj heq))
  have hidentZ : ∀ n, IdentDistrib (Z n) (Z 0) μ μ := fun n ↦
    (hidentY (e n) (he_mem n).1).trans (hidentY (e 0) (he_mem 0).1).symm
  have hmeanZ : ∫ ω, Z 0 ω ∂μ = 0 :=
    ((hidentY (e 0) (he_mem 0).1).integral_eq).trans hmeanY
  have hslln := ProbabilityTheory.strong_law_ae_real Z hintZ hindepZ hidentZ
  rw [hmeanZ] at hslln
  let N : ℕ → ℕ := fun S ↦ Nat.count P (S + 1)
  have hN_tendsto : Tendsto N atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ⟨e M, fun S hS ↦ ?_⟩
    rw [← Nat.count_nth_of_infinite hinf M]
    exact Nat.count_monotone P (hS.trans (Nat.le_succ S))
  have hsum_eq : ∀ (S : ℕ) (ω : Ω),
      (∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω) =
        ∑ n ∈ Finset.range (N S), Z n ω := by
    intro S ω
    have himage : (Finset.range (N S)).image e =
        {s ∈ Finset.Icc 1 S | p s = k} := by
      ext s
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨(he_mem n).1, Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hn)⟩, (he_mem n).2⟩
      · rintro ⟨⟨hs1, hsS⟩, hpsk⟩
        refine ⟨Nat.count P s, Nat.count_strict_mono ⟨hs1, hpsk⟩ (Nat.lt_succ_of_le hsS), ?_⟩
        exact Nat.nth_count ⟨hs1, hpsk⟩
    rw [← himage, Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
  have hw_le : ∀ S : ℕ, k * N S ≤ totalObsCount p S := by
    intro S
    have hcard : N S = (Finset.filter (fun s ↦ p s = k) (Finset.Icc 1 S)).card := by
      dsimp [N]
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext s
      simp [P]
      tauto
    rw [hcard, totalObsCount_def]
    calc
      k * (Finset.filter (fun s ↦ p s = k) (Finset.Icc 1 S)).card
          = ∑ _s ∈ Finset.Icc 1 S with p _s = k, k := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ s ∈ Finset.Icc 1 S with p s = k, p s := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            exact (Finset.mem_filter.mp hs).2.symm
      _ ≤ ∑ s ∈ Finset.Icc 1 S, p s :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  filter_upwards [hslln] with ω hω
  have hcomp : Tendsto (fun S : ℕ ↦ |(∑ n ∈ Finset.range (N S), Z n ω) / (N S : ℝ)|)
      atTop (𝓝 0) := by
    simpa only [abs_zero, Function.comp_def] using (hω.comp hN_tendsto).abs
  refine squeeze_zero_norm (fun S ↦ ?_) hcomp
  rw [hsum_eq S ω, Real.norm_eq_abs]
  by_cases hNS : N S = 0
  · simp [hNS]
  · have hNS_ne : (N S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNS
    have hfac : ((k : ℝ) * ∑ n ∈ Finset.range (N S), Z n ω) / (totalObsCount p S : ℝ) =
        (((k : ℝ) * (N S : ℝ)) / (totalObsCount p S : ℝ)) *
          ((∑ n ∈ Finset.range (N S), Z n ω) / (N S : ℝ)) := by
      field_simp [hNS_ne]
    rw [hfac, abs_mul]
    have hw_nonneg : 0 ≤ ((k : ℝ) * (N S : ℝ)) / (totalObsCount p S : ℝ) := by positivity
    have hw_one : ((k : ℝ) * (N S : ℝ)) / (totalObsCount p S : ℝ) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast hw_le S
    rw [abs_of_nonneg hw_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) hw_one

/-- Bounded-weight Strong Law of Large Numbers for real-valued random variables: if
`(X s)_{s ≥ 1}` are pairwise independent, identically distributed with `Integrable (X 1) μ`, and
the positive integer weights satisfy `BoundedObsCounts p C`, then the weighted averages
`(∑_{s=1}^S p_s X_s) / (∑_{s=1}^S p_s)` converge almost surely to `∫ ω, X 1 ω ∂μ`. -/
theorem weighted_slln_ae_real {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) {p : ℕ → ℕ} {C : ℝ}
    (hint : Integrable (X 1) μ)
    (hindep : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (X s) (X t) μ)
    (hident : ∀ s, 1 ≤ s → IdentDistrib (X s) (X 1) μ μ)
    (hp : BoundedObsCounts p C) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun S : ℕ ↦ (∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * X s ω) /
        (∑ s ∈ Finset.Icc 1 S, (p s : ℝ)))
      atTop (𝓝 (∫ ω, X 1 ω ∂μ)) := by
  let E : ℝ := ∫ ω, X 1 ω ∂μ
  let Y : ℕ → Ω → ℝ := fun s ω ↦ X s ω - E
  have hintY : Integrable (Y 1) μ := hint.sub (integrable_const E)
  have hmeanY : ∫ ω, Y 1 ω ∂μ = 0 := by
    rw [integral_sub hint (integrable_const E), integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, sub_self]
  have hindepY : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (Y s) (Y t) μ :=
    fun s t hs ht hst ↦
      (hindep s t hs ht hst).comp (measurable_id.sub_const E) (measurable_id.sub_const E)
  have hidentY : ∀ s, 1 ≤ s → IdentDistrib (Y s) (Y 1) μ μ :=
    fun s hs ↦ (hident s hs).sub_const E
  have hbucket : ∀ k : ℕ, ∀ᵐ ω ∂μ, Tendsto
      (fun S : ℕ ↦ ((k : ℝ) * ∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω) /
        (totalObsCount p S : ℝ))
      atTop (𝓝 0) := by
    intro k
    by_cases hfin : {s : ℕ | 1 ≤ s ∧ p s = k}.Finite
    · exact bucket_tendsto_zero_of_finite Y hp k hfin
    · exact bucket_tendsto_zero_of_infinite Y p hintY hindepY hidentY hmeanY k hfin
  have hae_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, Tendsto
      (fun S : ℕ ↦ ((k : ℝ) * ∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω) /
        (totalObsCount p S : ℝ))
      atTop (𝓝 0) :=
    ae_all_iff.mpr hbucket
  have hp_mem : ∀ S s : ℕ, s ∈ Finset.Icc 1 S → p s ∈ Finset.Icc 1 ⌊C⌋₊ := by
    intro S s hs
    have hps := (boundedObsCounts_iff.mp hp) s (Finset.mem_Icc.mp hs).1
    exact Finset.mem_Icc.mpr ⟨hps.1, Nat.le_floor hps.2⟩
  filter_upwards [hae_all] with ω hω
  have hsum_zero : Tendsto
      (fun S : ℕ ↦ (∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * Y s ω) / (totalObsCount p S : ℝ))
      atTop (𝓝 0) := by
    have hfin_sum : Tendsto
        (fun S : ℕ ↦ ∑ k ∈ Finset.Icc 1 ⌊C⌋₊,
          ((k : ℝ) * ∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω) /
            (totalObsCount p S : ℝ))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.Icc 1 ⌊C⌋₊) fun k _ ↦ hω k
    refine hfin_sum.congr fun S ↦ ?_
    rw [← Finset.sum_div]
    congr 1
    calc
      ∑ k ∈ Finset.Icc 1 ⌊C⌋₊, (k : ℝ) * ∑ s ∈ Finset.Icc 1 S with p s = k, Y s ω
          = ∑ k ∈ Finset.Icc 1 ⌊C⌋₊,
              ∑ s ∈ Finset.Icc 1 S with p s = k, (p s : ℝ) * Y s ω := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [(Finset.mem_filter.mp hs).2]
      _ = ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * Y s ω :=
            Finset.sum_fiberwise_of_maps_to (hp_mem S) _
  have hadd_E : Tendsto
      (fun S : ℕ ↦
        (∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * Y s ω) / (totalObsCount p S : ℝ) + E)
      atTop (𝓝 E) := by
    simpa only [zero_add] using hsum_zero.add_const E
  refine hadd_E.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with S hS
  have htot_pos : (0 : ℝ) < (totalObsCount p S : ℝ) := by
    exact_mod_cast totalObsCount_pos hp hS
  have htot_ne : (totalObsCount p S : ℝ) ≠ 0 := htot_pos.ne'
  rw [← totalObsCount_cast]
  calc
    (∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * Y s ω) / (totalObsCount p S : ℝ) + E
        = (∑ s ∈ Finset.Icc 1 S, ((p s : ℝ) * X s ω - (p s : ℝ) * E)) /
            (totalObsCount p S : ℝ) + E := by
          congr 2
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp [Y]
          ring
    _ = ((∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * X s ω) -
          (totalObsCount p S : ℝ) * E) / (totalObsCount p S : ℝ) + E := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← totalObsCount_cast]
    _ = (∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * X s ω) / (totalObsCount p S : ℝ) := by
          field_simp [htot_ne]
          ring

/-- Equivalent `totalObsCount` / `weightedPartialSum` formulation of `weighted_slln_ae_real`. -/
theorem weighted_slln_ae_real_totalObsCount {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) {p : ℕ → ℕ} {C : ℝ}
    (hint : Integrable (X 1) μ)
    (hindep : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (X s) (X t) μ)
    (hident : ∀ s, 1 ≤ s → IdentDistrib (X s) (X 1) μ μ)
    (hp : BoundedObsCounts p C) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun S : ℕ ↦ (totalObsCount p S : ℝ)⁻¹ * weightedPartialSum p (fun s ↦ X s ω) S)
      atTop (𝓝 (∫ ω, X 1 ω ∂μ)) := by
  filter_upwards [weighted_slln_ae_real X hint hindep hident hp] with ω hω
  refine hω.congr fun S ↦ ?_
  rw [weightedPartialSum_real, totalObsCount_cast, inv_mul_eq_div]

/-- Entrywise bounded-weight Strong Law of Large Numbers for matrix-valued random variables. -/
theorem weighted_slln_ae_matrix {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (G : ℕ → Ω → Matrix ι ι ℝ)
    {p : ℕ → ℕ} {C : ℝ}
    (hint : ∀ i j : ι, Integrable (fun ω ↦ G 1 ω i j) μ)
    (hindep : ∀ i j : ι, ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t →
      IndepFun (fun ω ↦ G s ω i j) (fun ω ↦ G t ω i j) μ)
    (hident : ∀ i j : ι, ∀ s, 1 ≤ s →
      IdentDistrib (fun ω ↦ G s ω i j) (fun ω ↦ G 1 ω i j) μ μ)
    (hp : BoundedObsCounts p C) :
    ∀ᵐ ω ∂μ, ∀ i j : ι, Tendsto
      (fun S : ℕ ↦ ((totalObsCount p S : ℝ)⁻¹ •
        ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • G s ω) i j)
      atTop (𝓝 ((Matrix.of fun i' j' ↦ ∫ ω', G 1 ω' i' j' ∂μ) i j)) := by
  have hentry : ∀ ij : ι × ι, ∀ᵐ ω ∂μ, Tendsto
      (fun S : ℕ ↦ ((totalObsCount p S : ℝ)⁻¹ •
        ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • G s ω) ij.1 ij.2)
      atTop (𝓝 ((Matrix.of fun i' j' ↦ ∫ ω', G 1 ω' i' j' ∂μ) ij.1 ij.2)) := by
    rintro ⟨i, j⟩
    have hreal := weighted_slln_ae_real (fun s ω ↦ G s ω i j)
      (hint i j) (hindep i j) (hident i j) hp
    filter_upwards [hreal] with ω hω
    simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, inv_mul_eq_div,
      totalObsCount_cast, Matrix.of_apply] using hω
  have hae := ae_all_iff.mpr hentry
  filter_upwards [hae] with ω hω i j
  exact hω (i, j)

/-- Almost-sure entrywise convergence of the weighted empirical Gram matrix
$\Sigma_{S,p} / \sum_{s=1}^S p_s$ to `expectedGram ν LOp` under `IsStructureLaw`,
`BoundedObsCounts`, and i.i.d. parameters `a s ~ ν` (`s ≥ 1`). -/
theorem weighted_slln_ae_sigma {Ω Θ ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} {a : ℕ → Ω → Θ}
    {p : ℕ → ℕ} {C : ℝ}
    (hL : IsStructureLaw ν LOp)
    (hindep : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ)
    (hident : ∀ s, 1 ≤ s → HasLaw (a s) ν μ)
    (hp : BoundedObsCounts p C) :
    ∀ᵐ ω ∂μ, ∀ i j : ι, Tendsto
      (fun S : ℕ ↦ ((totalObsCount p S : ℝ)⁻¹ •
        ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • gramAt LOp (a s ω)) i j)
      atTop (𝓝 (expectedGram ν LOp i j)) := by
  rw [isStructureLaw_iff] at hL
  obtain ⟨_, hν_int, _⟩ := hL
  let φ : ι → ι → Θ → ℝ := fun i j θ ↦ gramAt LOp θ i j
  have hmeas : ∀ i j : ι, AEMeasurable (φ i j) ν :=
    fun i j ↦ (hν_int i j).aestronglyMeasurable.aemeasurable
  have hmat := weighted_slln_ae_matrix (fun s ω ↦ gramAt LOp (a s ω))
    (p := p) (C := C)
    (fun i j ↦ by
      have hid1 : IdentDistrib (φ i j ∘ a 1) (φ i j ∘ id) μ ν :=
        ((hident 1 le_rfl).identDistrib HasLaw.id).comp_of_aemeasurable (u := φ i j)
          (by simpa only [(hident 1 le_rfl).map_eq] using hmeas i j)
      exact hid1.symm.integrable_snd (hν_int i j))
    (fun i j s t hs ht hst ↦
      (hindep s t hs ht hst).comp₀ (φ := φ i j) (ψ := φ i j)
        (hident s hs).aemeasurable (hident t ht).aemeasurable
        (by simpa only [(hident s hs).map_eq] using hmeas i j)
        (by simpa only [(hident t ht).map_eq] using hmeas i j))
    (fun i j s hs ↦
      ((hident s hs).identDistrib (hident 1 le_rfl)).comp_of_aemeasurable (u := φ i j)
        (by simpa only [(hident s hs).map_eq] using hmeas i j))
    hp
  filter_upwards [hmat] with ω hω i j
  have heq : ∫ ω', gramAt LOp (a 1 ω') i j ∂μ = expectedGram ν LOp i j := by
    rw [expectedGram_apply]
    exact (((hident 1 le_rfl).identDistrib HasLaw.id).comp_of_aemeasurable (u := φ i j)
      (by simpa only [(hident 1 le_rfl).map_eq] using hmeas i j)).integral_eq
  simpa only [Matrix.of_apply, heq] using hω i j

end BoundedWeightSLLN

end Papers.arxiv_2503_07687
