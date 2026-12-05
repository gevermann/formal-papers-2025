module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2511_23175.DiscreteRisk

/-!
# Discrete Proposition 1, Algorithm 1, and Proposition 2

This module formalizes the quantile-limit and Algorithm 1 results from Section 2.2 of Chandra and
Tawarmalani (`arXiv:2511.23175v1`, `Manuscript.tex`, lines
969–1283):

- Finite-scenario Proposition 1 (`tendsto_discRangeExp_nhdsLT`) for $\gamma \in (0, 1]$, including
  exact attainment $\mathbb{E}_{\alpha-1}[T] = \mathrm{VaR}_1(T)$ once $\alpha$ crosses the
  strict sub-quantile mass threshold (`discRangeExp_eq_finVaR_of_above_lt_mass`).
- Algorithm 1 (`algoAlphaSeq`, `algoSubproblemSet`, `algoSubproblemOpt`, `algoAlpha`) and
  Proposition 2 (`discRangeExp_eq_finVaR_of_algoAlpha`): finite termination and exact equivalence
  $\mathbb{E}_{\alpha-\gamma}[T] = \mathrm{VaR}_\gamma(T)$ for $\alpha^* \le \alpha < \gamma$.

## Main declarations

* `Papers.«arxiv-2511.23175».finVaR_mono`: monotonicity of finite `finVaR` on `(0, 1]`.
* `Papers.«arxiv-2511.23175».discRangeExp_eq_finVaR_of_above_lt_mass`,
  `Papers.«arxiv-2511.23175».tendsto_discRangeExp_nhdsLT`: discrete Proposition 1 on `(0, 1]`.
* `Papers.«arxiv-2511.23175».algoAlphaSeq`, `algoSubproblemSet`, `algoSubproblemOpt`,
  `exists_algoStop_lt_gamma`, `algoAlpha`: Algorithm 1 recurrence, binary knapsack subproblem,
  and finite termination.
* `Papers.«arxiv-2511.23175».discRangeExp_eq_finVaR_of_ge_stop`,
  `Papers.«arxiv-2511.23175».discRangeExp_eq_finVaR_of_algoAlpha`: Proposition 2.

## Source correspondence

* Proposition 1 (`\label{proposition_Min_var_relation}`, lines 970–1051):
  `tendsto_discRangeExp_nhdsLT`.
* Algorithm 1 (`\label{Algo_chose_alpha}`, lines 1204–1220) and Proposition 2
  (`\label{prop_choose_epsilon}`, lines 1223–1282): `algoAlphaSeq`, `algoSubproblemSet`,
  `algoSubproblemOpt`, `exists_algoStop_lt_gamma`, `algoAlpha` (evaluating the stopping Step-4
  iterate $\alpha_{m^*}$ constrained in Step 5 and Eq. `(13)` before the loop-exit increment
  $k \leftarrow k + 1$), and `discRangeExp_eq_finVaR_of_algoAlpha`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Finite Proposition 1 (including `γ = 1`) -/

section DiscreteProp1

variable {ι : Type*}

private lemma sum_indicator_eq_sum_filter [Fintype ι] (p : ι → ℝ) (P : ι → Prop)
    [DecidablePred P] :
    (∑ i : ι, {i | P i}.indicator p i) = ∑ i ∈ Finset.univ.filter P, p i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P (fun i ↦ {i | P i}.indicator p i)]
  have h1 : ∑ i ∈ Finset.univ.filter P, {i | P i}.indicator p i =
      ∑ i ∈ Finset.univ.filter P, p i :=
    Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (Finset.mem_filter.mp hi).2 p
  have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), {i | P i}.indicator p i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 p
  rw [h1, h2, add_zero]

/-- Monotonicity of `finVaR p β T` in `β ∈ (0, 1]`. -/
theorem finVaR_mono [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ ≤ 1) (T : ι → ℝ) :
    finVaR p β₁ T ≤ finVaR p β₂ T := by
  have : Nonempty ι := hp.nonempty
  refine csInf_le ⟨finVaR p β₁ T, fun η hη ↦ ?_⟩ ?_
  · rw [finVaR_def]
    refine csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty T, ?_⟩ hη
    intro t ht
    by_contra! hlt
    have hcdf0 : finCdf p T t = 0 := by
      rw [finCdf_apply]
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hle ↦ hlt.not_ge ((Finset.inf'_le T (Finset.mem_univ i)).trans hle)) p
    have hle : β₁ ≤ finCdf p T t := ht
    linarith [hβ₁, hle, hcdf0]
  · exact hβ₁₂.trans (le_finCdf_finVaR hp ⟨hβ₁.trans_le hβ₁₂, hβ₂⟩ T)

/-- For `γ = 1`, once `α < 1` exceeds the total probability mass strictly below `finVaR p 1 T`,
`discRangeExp p α 1 T` equals `finVaR p 1 T` identically. -/
theorem discRangeExp_eq_finVaR_of_above_lt_mass [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p)
    {α : ℝ} (hα1 : α < 1) (T : ι → ℝ)
    (hM : (∑ i : ι, {i | T i < finVaR p 1 T}.indicator p i) ≤ α) :
    discRangeExp p α 1 T = finVaR p 1 T := by
  classical
  have : Nonempty ι := hp.nonempty
  set s := finVaR p 1 T
  have hα0 : 0 ≤ α :=
    le_trans (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp.nonneg _) _) hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcdf_le_one : finCdf p T s ≤ 1 := by
    rw [finCdf_apply, ← hp.sum_eq_one]
    exact Finset.sum_le_sum fun i _ ↦ by by_cases h : T i ≤ s <;> simp [h, hp.nonneg i]
  have hcdf : finCdf p T s = 1 :=
    le_antisymm hcdf_le_one (le_finCdf_finVaR hp ⟨zero_lt_one, le_rfl⟩ T)
  let above := Finset.univ.filter fun i ↦ s < T i
  let eqSet := Finset.univ.filter fun i ↦ T i = s
  let below := Finset.univ.filter fun i ↦ T i < s
  have hle_sum : finCdf p T s = ∑ i ∈ Finset.univ.filter (fun i ↦ T i ≤ s), p i := by
    rw [finCdf_apply, sum_indicator_eq_sum_filter]
  have habove0 : ∀ i, s < T i → p i = 0 := fun i hi ↦ by
    have hnot : above = Finset.univ.filter (fun j ↦ ¬ T j ≤ s) := by ext j; simp [above, not_le]
    have hpart : (∑ j ∈ Finset.univ.filter (fun j ↦ T j ≤ s), p j) + ∑ j ∈ above, p j = 1 := by
      rw [hnot, Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ T j ≤ s) p,
        hp.sum_eq_one]
    have hsum0 : ∑ j ∈ above, p j = 0 := by linarith [hcdf, hle_sum]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp.nonneg j).mp hsum0 i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hbelow_eq : (∑ i ∈ below, p i) + ∑ i ∈ eqSet, p i = 1 := by
    have hdisj : Disjoint below eqSet := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1.ne h2
    have hunion : Finset.univ.filter (fun i ↦ T i ≤ s) = below ∪ eqSet := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        below, eqSet]; exact le_iff_lt_or_eq
    linarith [Finset.sum_union hdisj (f := p) |>.symm.trans (by rw [← hunion])]
  have hM_below : ∑ i ∈ below, p i ≤ α := by
    simpa only [below, ← sum_indicator_eq_sum_filter p (fun i ↦ T i < s)] using hM
  let M_eq := ∑ i ∈ eqSet, p i
  have hMeq_ge : 1 - α ≤ M_eq := by dsimp only [M_eq]; linarith
  have hMeq_pos : 0 < M_eq := h1α.trans_le hMeq_ge
  let w0 : ι → ℝ := fun i ↦ if T i = s then (1 - α) / M_eq else 0
  have hw0_mem : w0 ∈ weightPolytope p α := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [w0]; split_ifs
      · exact ⟨div_nonneg h1α.le hMeq_pos.le, (div_le_one hMeq_pos).mpr hMeq_ge⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · have hsplit : ∑ i, w0 i * p i = ∑ i ∈ eqSet, ((1 - α) / M_eq) * p i := by
        simp_rw [w0, ite_mul, zero_mul, ← Finset.sum_filter]; rfl
      rw [hsplit, ← Finset.mul_sum, show (∑ i ∈ eqSet, p i) = M_eq from rfl,
        div_mul_cancel₀ _ hMeq_pos.ne']
  have htail : discTailIntegral p α T = (1 - α) * s := by
    refine le_antisymm ?_ (le_csSup (bddAbove_weightPolytope_obj hp.nonneg α T) ⟨w0, hw0_mem, ?_⟩)
    · refine csSup_le ((nonempty_weightPolytope hp.sum_eq_one ⟨hα0, hα1.le⟩).image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hterm : ∀ i, T i * w i * p i ≤ s * (w i * p i) := fun i ↦ by
        rcases le_or_gt (T i) s with hle | hgt
        · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle (mul_nonneg (hw.1 i).1 (hp.nonneg i))
        · rw [habove0 i hgt, mul_zero, mul_zero, mul_zero]
      calc ∑ i, T i * w i * p i ≤ ∑ i, s * (w i * p i) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (1 - α) * s := by rw [← Finset.mul_sum, hw.2, mul_comm]
    · calc ∑ i, T i * w0 i * p i = ∑ i, s * (w0 i * p i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [w0]; split_ifs with hi
            · rw [hi, mul_assoc]
            · simp
        _ = (1 - α) * s := by rw [← Finset.mul_sum, hw0_mem.2, mul_comm]
  rw [discRangeExp_def, discTailIntegral_one hp T, sub_zero, htail, inv_mul_cancel_left₀ h1α.ne']

/-- For every finite probability distribution `p` and `γ ∈ (0, 1]`, `discRangeExp p α γ T`
converges to `finVaR p γ T` as `α ↑ γ`. -/
theorem tendsto_discRangeExp_nhdsLT [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (T : ι → ℝ) :
    Tendsto (fun α ↦ discRangeExp p α γ T) (𝓝[<] γ) (𝓝 (finVaR p γ T)) := by
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · have hlt : (∑ i : ι, {i | T i < finVaR p 1 T}.indicator p i) < 1 :=
      sum_lt_finVaR_lt hp ⟨zero_lt_one, le_rfl⟩ T
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hlt, self_mem_nhdsWithin] with α hα hα_lt
    exact (discRangeExp_eq_finVaR_of_above_lt_mass hp hα_lt T hα.1).symm
  · let _ : MeasurableSpace ι := ⊤
    have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
    have : Nonempty ι := hp.nonempty
    have : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
    have : IsProbabilityMeasure (hp.toPMF.toMeasure.map T) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite T).aemeasurable).mpr inferInstance
    have hint : Integrable id (hp.toPMF.toMeasure.map T) :=
      (integrable_map_measure aestronglyMeasurable_id
        (measurable_of_finite T).aemeasurable).mpr Integrable.of_finite
    rw [finVaR_eq_rvValueAtRisk hp ⟨hγ0, hγ_lt⟩ T, rvValueAtRisk_apply]
    refine (tendsto_rangeExpectation_nhdsLT hint hγ0 hγ_lt).congr' ?_
    filter_upwards [Ico_mem_nhdsLT hγ0, self_mem_nhdsWithin] with α hα hα_lt
    exact (discRangeExp_eq_rangeExpectation hp hα.1 hα_lt hγ_lt.le T).symm

end DiscreteProp1

/-! ### Algorithm 1 and Proposition 2 -/

section Algorithm1AndProp2

variable {ι : Type*}

/-- Geometric step-size recurrence iterate $\alpha_k = \gamma (1 - (1 - b^{-1})^k)$ approaching
$\gamma$ from below. -/
noncomputable def algoAlphaSeq (γ : ℝ) (b k : ℕ) : ℝ :=
  γ * (1 - (1 - (b : ℝ)⁻¹) ^ k)

/-- Unfolding identity for `algoAlphaSeq`. -/
lemma algoAlphaSeq_def (γ : ℝ) (b k : ℕ) :
    algoAlphaSeq γ b k = γ * (1 - (1 - (b : ℝ)⁻¹) ^ k) :=
  rfl

/-- Initial value `algoAlphaSeq γ b 0 = 0`. -/
@[simp] lemma algoAlphaSeq_zero (γ : ℝ) (b : ℕ) : algoAlphaSeq γ b 0 = 0 := by
  simp [algoAlphaSeq_def]

/-- One-step recurrence identity:
`algoAlphaSeq γ b (k + 1) = algoAlphaSeq γ b k + (γ - algoAlphaSeq γ b k) / b`. -/
lemma algoAlphaSeq_succ (γ : ℝ) (b k : ℕ) :
    algoAlphaSeq γ b (k + 1) = algoAlphaSeq γ b k + (γ - algoAlphaSeq γ b k) / b := by
  rw [algoAlphaSeq_def, algoAlphaSeq_def, pow_succ, div_eq_mul_inv]
  ring

/-- Strict upper bound `algoAlphaSeq γ b k < γ` when `0 < γ` and `1 < b`. -/
lemma algoAlphaSeq_lt {γ : ℝ} (hγ0 : 0 < γ) {b : ℕ} (hb : 1 < b) (k : ℕ) :
    algoAlphaSeq γ b k < γ := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hpos : 0 < 1 - (b : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb1)
  have hpow : 0 < (1 - (b : ℝ)⁻¹) ^ k := pow_pos hpos k
  rw [algoAlphaSeq_def]
  nlinarith

/-- Nonnegativity of `algoAlphaSeq γ b k` when `0 ≤ γ` and `1 ≤ b`. -/
lemma algoAlphaSeq_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    0 ≤ algoAlphaSeq γ b k := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hnonneg : 0 ≤ 1 - (b : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb1)
  have hle : (1 - (b : ℝ)⁻¹) ^ k ≤ 1 :=
    pow_le_one₀ hnonneg (by linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ b)])
  rw [algoAlphaSeq_def]
  exact mul_nonneg hγ0 (sub_nonneg.mpr hle)

/-- Monotonicity of `algoAlphaSeq γ b` in `k` when `0 ≤ γ` and `1 ≤ b`. -/
lemma algoAlphaSeq_mono {γ : ℝ} (hγ0 : 0 ≤ γ) {b : ℕ} (hb : 1 ≤ b) :
    Monotone (algoAlphaSeq γ b) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [algoAlphaSeq_succ]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · rcases eq_or_ne b 1 with rfl | hb1
    · simp only [algoAlphaSeq_def, Nat.cast_one, inv_one, sub_self, div_one]
      nlinarith [pow_nonneg (le_refl (0 : ℝ)) k]
    · have hb_gt : 1 < b := lt_of_le_of_ne hb (Ne.symm hb1)
      rcases hγ0.eq_or_lt with rfl | hγpos
      · simp [algoAlphaSeq_def]
      · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (algoAlphaSeq_lt hγpos hb_gt k).le)
          (Nat.cast_nonneg b))

/-- Binary-knapsack feasible objective set
$\{\sum_i \eta_i p_i \mid \eta \in \{0, 1\}^\iota,\; \sum_i \eta_i p_i \ge \alpha\}$. -/
def algoSubproblemSet [Fintype ι] (p : ι → ℝ) (α : ℝ) : Set ℝ :=
  {v | ∃ η : ι → ℝ, (∀ i, Optimization.IsBinary (η i)) ∧ α ≤ ∑ i, η i * p i ∧ v = ∑ i, η i * p i}

/-- Minimum subset probability sum $O^*(\alpha)$ of the binary knapsack subproblem. -/
noncomputable def algoSubproblemOpt [Fintype ι] (p : ι → ℝ) (α : ℝ) : ℝ :=
  sInf (algoSubproblemSet p α)

/-- Unfolding identity for `algoSubproblemOpt`. -/
lemma algoSubproblemOpt_def [Fintype ι] (p : ι → ℝ) (α : ℝ) :
    algoSubproblemOpt p α = sInf (algoSubproblemSet p α) :=
  rfl

/-- Equivalence between `algoSubproblemSet p α` and subset-sum values
$\sum_{i \in S} p_i \ge \alpha$. -/
lemma algoSubproblemSet_eq_finset [Fintype ι] (p : ι → ℝ) (α : ℝ) :
    algoSubproblemSet p α = {v | ∃ S : Finset ι, α ≤ ∑ i ∈ S, p i ∧ v = ∑ i ∈ S, p i} := by
  classical
  ext v
  simp only [algoSubproblemSet, Set.mem_ofPred_eq]
  refine ⟨fun ⟨η, hη, hα, hv⟩ ↦ ?_, fun ⟨S, hα, hv⟩ ↦ ?_⟩
  · have heq : ∑ i, η i * p i = ∑ i ∈ Finset.univ.filter (fun i ↦ η i = 1), p i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ η i = 1)
        (fun i ↦ η i * p i)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ η i = 1), η i * p i =
          ∑ i ∈ Finset.univ.filter (fun i ↦ η i = 1), p i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, one_mul]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ η i ≠ 1), η i * p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [(hη i).eq_zero_of_ne_one (Finset.mem_filter.mp hi).2, zero_mul]
      rw [h1, h2, add_zero]
    exact ⟨Finset.univ.filter (fun i ↦ η i = 1), heq ▸ hα, hv.trans heq⟩
  · have hsum : (∑ i : ι, (if i ∈ S then (1 : ℝ) else 0) * p i) = ∑ i ∈ S, p i := by
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    exact ⟨fun i ↦ if i ∈ S then 1 else 0, fun i ↦ Optimization.isBinary_ite (i ∈ S),
      hsum ▸ hα, hv.trans hsum.symm⟩

/-- Characterization of `γ ≤ algoSubproblemOpt p α` for `IsProbDist p` and `α ≤ 1`. -/
theorem le_algoSubproblemOpt_iff [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {α γ : ℝ}
    (hα1 : α ≤ 1) :
    γ ≤ algoSubproblemOpt p α ↔ ∀ S : Finset ι, α ≤ ∑ i ∈ S, p i → γ ≤ ∑ i ∈ S, p i := by
  have hfin : (algoSubproblemSet p α).Finite := by
    rw [algoSubproblemSet_eq_finset]
    exact (Set.finite_range fun S : Finset ι ↦ ∑ i ∈ S, p i).subset
      (by rintro _ ⟨S, _, rfl⟩; exact ⟨S, rfl⟩)
  have hne : (algoSubproblemSet p α).Nonempty := by
    rw [algoSubproblemSet_eq_finset]
    exact ⟨1, Finset.univ, by simpa [hp.sum_eq_one] using hα1, hp.sum_eq_one.symm⟩
  rw [algoSubproblemOpt_def, le_csInf_iff hfin.bddBelow hne, algoSubproblemSet_eq_finset]
  refine ⟨fun h S hS ↦ h _ ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hv⟩ ↦ hv ▸ h S hS⟩

/-- Finite termination of the threshold-search recurrence: for `IsProbDist p`, `0 < γ ≤ 1`, and
`1 < b`, there exists `k` with `γ ≤ algoSubproblemOpt p (algoAlphaSeq γ b k)`. -/
theorem exists_algoStop_lt_gamma [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) :
    ∃ k : ℕ, γ ≤ algoSubproblemOpt p (algoAlphaSeq γ b k) := by
  classical
  let ltSet : Finset (Finset ι) := Finset.univ.filter fun S ↦ ∑ i ∈ S, p i < γ
  have hne : ltSet.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hγ0⟩⟩
  let M := ltSet.sup' hne (fun S ↦ ∑ i ∈ S, p i)
  have hM_lt : M < γ := by
    obtain ⟨S₀, hS₀, hM_eq⟩ := ltSet.exists_mem_eq_sup' hne (fun S ↦ ∑ i ∈ S, p i)
    dsimp only [M]
    rw [hM_eq]
    exact (Finset.mem_filter.mp hS₀).2
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hr0 : 0 ≤ 1 - (b : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hb1.le)
  have hr1 : 1 - (b : ℝ)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (by linarith))
  have htend : Tendsto (fun k : ℕ ↦ algoAlphaSeq γ b k) atTop (𝓝 γ) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa [algoAlphaSeq_def] using
      (tendsto_const_nhds (x := γ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
  obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hM_lt)).exists
  refine ⟨k, (le_algoSubproblemOpt_iff (γ := γ) hp
    ((algoAlphaSeq_lt hγ0 hb k).le.trans hγ1)).mpr fun S hS ↦ ?_⟩
  by_contra! hlt
  have hleM : ∑ i ∈ S, p i ≤ M :=
    Finset.le_sup' (fun S ↦ ∑ i ∈ S, p i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  linarith

/-- First stopping threshold $\alpha^* = \alpha_{m^*}$ at the minimal stopping index
$m^* = \min \{k \in \mathbb{N} \mid \gamma \le O^*(\alpha_k)\}$. -/
noncomputable def algoAlpha [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) : ℝ :=
  algoAlphaSeq γ b (Nat.find (exists_algoStop_lt_gamma hp hγ0 hγ1 hb))

/-- Strict bound `algoAlpha hp hγ0 hγ1 hb < γ`. -/
lemma algoAlpha_lt [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) :
    algoAlpha hp hγ0 hγ1 hb < γ :=
  algoAlphaSeq_lt hγ0 hb _

/-- Positivity `0 < algoAlpha hp hγ0 hγ1 hb`. -/
lemma algoAlpha_pos [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) :
    0 < algoAlpha hp hγ0 hγ1 hb := by
  have hk_spec := Nat.find_spec (exists_algoStop_lt_gamma hp hγ0 hγ1 hb)
  have h0 : algoSubproblemOpt p 0 = 0 := by
    refine le_antisymm ?_ (le_csInf ?_ ?_)
    · refine csInf_le ?_ ⟨0, fun _ ↦ Optimization.isBinary_zero, by simp, by simp⟩
      rw [algoSubproblemSet_eq_finset]
      exact ⟨0, by rintro _ ⟨S, hS, rfl⟩; exact le_trans (by rfl) hS⟩
    · exact ⟨0, 0, fun _ ↦ Optimization.isBinary_zero, by simp, by simp⟩
    · rintro _ ⟨η, _, hge, rfl⟩; exact hge
  have hk_ne : Nat.find (exists_algoStop_lt_gamma hp hγ0 hγ1 hb) ≠ 0 := fun h0_eq ↦ by
    rw [h0_eq, algoAlphaSeq_zero, h0] at hk_spec
    linarith
  have h1 : algoAlphaSeq γ b 1 ≤ algoAlpha hp hγ0 hγ1 hb :=
    algoAlphaSeq_mono hγ0.le hb.le (Nat.one_le_iff_ne_zero.mpr hk_ne)
  have hbR : (0 : ℝ) < b := by positivity
  have hseq1 : algoAlphaSeq γ b 1 = γ / b := by
    rw [algoAlphaSeq_succ, algoAlphaSeq_zero, zero_add, sub_zero]
  exact (div_pos hγ0 hbR).trans_le (hseq1 ▸ h1)

/-- For any `α` between a stopping iterate `algoAlphaSeq γ b k` (with
`γ ≤ algoSubproblemOpt p (algoAlphaSeq γ b k)`) and `γ`, `discRangeExp p α γ T = finVaR p γ T`. -/
theorem discRangeExp_eq_finVaR_of_ge_stop [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {k : ℕ}
    (hk : γ ≤ algoSubproblemOpt p (algoAlphaSeq γ b k))
    {α : ℝ} (hα_lo : algoAlphaSeq γ b k ≤ α) (hα_hi : α < γ) (T : ι → ℝ) :
    discRangeExp p α γ T = finVaR p γ T := by
  classical
  have hα0 : 0 ≤ α := (algoAlphaSeq_nonneg hγ0.le hb.le k).trans hα_lo
  have hno_jump : ∀ S : Finset ι, α ≤ ∑ i ∈ S, p i → γ ≤ ∑ i ∈ S, p i := fun S hS ↦
    (le_algoSubproblemOpt_iff (γ := γ) hp ((algoAlphaSeq_lt hγ0 hb k).le.trans hγ1)).mp hk S
      (hα_lo.trans hS)
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · refine discRangeExp_eq_finVaR_of_above_lt_mass hp hα_hi T ?_
    by_contra! hlt
    have hsum : (∑ i : ι, {i | T i < finVaR p 1 T}.indicator p i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ T i < finVaR p 1 T), p i :=
      sum_indicator_eq_sum_filter p (fun i ↦ T i < finVaR p 1 T)
    have hge : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ T i < finVaR p 1 T), p i :=
      hno_jump _ (hsum ▸ hlt.le)
    linarith [sum_lt_finVaR_lt hp ⟨zero_lt_one, le_rfl⟩ T]
  · have hα_pos : 0 < α := by
      have h0 : algoSubproblemOpt p 0 = 0 := by
        refine le_antisymm ?_ (le_csInf ?_ ?_)
        · refine csInf_le ?_ ⟨0, fun _ ↦ Optimization.isBinary_zero, by simp, by simp⟩
          rw [algoSubproblemSet_eq_finset]
          exact ⟨0, by rintro _ ⟨S, hS, rfl⟩; exact le_trans (by rfl) hS⟩
        · exact ⟨0, 0, fun _ ↦ Optimization.isBinary_zero, by simp, by simp⟩
        · rintro _ ⟨η, _, hge, rfl⟩; exact hge
      have hk_ne : k ≠ 0 := fun h0_eq ↦ by rw [h0_eq, algoAlphaSeq_zero, h0] at hk; linarith
      have h1 : algoAlphaSeq γ b 1 ≤ algoAlphaSeq γ b k :=
        algoAlphaSeq_mono hγ0.le hb.le (Nat.one_le_iff_ne_zero.mpr hk_ne)
      have hbR : (0 : ℝ) < b := by positivity
      have hseq1 : algoAlphaSeq γ b 1 = γ / b := by
        rw [algoAlphaSeq_succ, algoAlphaSeq_zero, zero_add, sub_zero]
      exact (div_pos hγ0 hbR).trans_le (hseq1 ▸ h1.trans hα_lo)
    have hset : {η : ℝ | α ≤ finCdf p T η} = {η : ℝ | γ ≤ finCdf p T η} := by
      ext η
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hη ↦ ?_, fun hη ↦ hα_hi.le.trans hη⟩
      rw [finCdf_apply, sum_indicator_eq_sum_filter] at hη ⊢
      exact hno_jump _ hη
    have hVaR_eq : finVaR p α T = finVaR p γ T := by rw [finVaR_def, finVaR_def, hset]
    exact le_antisymm (discRangeExp_le_finVaR hp hα0 hα_hi hγ_lt T)
      (hVaR_eq ▸ finVaR_le_discRangeExp hp hα_pos hα_hi hγ_lt.le T)

/-- Exact equivalence between range expectation and VaR: for every `α` satisfying
`algoAlpha hp hγ0 hγ1 hb ≤ α < γ`, `discRangeExp p α γ T = finVaR p γ T`. -/
theorem discRangeExp_eq_finVaR_of_algoAlpha [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {α : ℝ}
    (hα_lo : algoAlpha hp hγ0 hγ1 hb ≤ α) (hα_hi : α < γ) (T : ι → ℝ) :
    discRangeExp p α γ T = finVaR p γ T :=
  discRangeExp_eq_finVaR_of_ge_stop hp hγ0 hγ1 hb
    (Nat.find_spec (exists_algoStop_lt_gamma hp hγ0 hγ1 hb)) hα_lo hα_hi T

end Algorithm1AndProp2

end Papers.arxiv_2511_23175
