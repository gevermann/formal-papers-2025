module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Wang, Guanghui Wang, Zhaojun Wang,
   Changliang Zou, "Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
   Fixed-Row Permutations", arXiv:2506.02906 (v1), https://arxiv.org/abs/2506.02906. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02906.PowerLowerBound

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rank Monotonicity, Greedy Row Selection, and Rank-Equality Criterion

Formalization of Proposition 2, the two-stage greedy row-selection algorithm (Algorithm 1), and
the Monte Carlo rank-equality characterization (Remark 2) from Section 2.3 and Appendix A.5 of
`arXiv:2506.02906v1` under standard Lean axioms (re-exporting `PowerLowerBound`).

## Main declarations

- `Papers.«arxiv-2506.02906».proposition2_part1_quantile_eq_zero`,
  `Papers.«arxiv-2506.02906».rank_sub_permRows_swap_le`,
  `Papers.«arxiv-2506.02906».proposition2_part2_rankCriterion_antitone`: Collinearity quantile
  collapse and rank-criterion monotonicity (Proposition 2, Appendix A.5).
- `Papers.«arxiv-2506.02906».greedyInitialShield`, `Papers.«arxiv-2506.02906».greedyAugmentSeq`,
  `Papers.«arxiv-2506.02906».greedyRowSelection`,
  `Papers.«arxiv-2506.02906».greedyRowSelection_quantile_ge_initialShield`,
  `Papers.«arxiv-2506.02906».greedyRowSelection_quantile_ge_step`,
  `Papers.«arxiv-2506.02906».greedyRowSelection_quantile_ge_empty`,
  `Papers.«arxiv-2506.02906».greedyRowSelection_safety_of_quantile_pos`: Two-stage greedy
  row-selection procedure (Algorithm 1) with safety and quantile-improvement guarantees.
- `Papers.«arxiv-2506.02906».remark2_mem_colSpace_sup_iff_finrank_eq`: Rank-equality
  characterization of collinearity (Remark 2).

## Source correspondence

- Section 2.3 (`algo:greedy`, `prop:rank`, `rmk:MC`).
- Appendix A.5 (proof of Proposition 2).

## Formalization notes

None (see `PowerLowerBound.lean` and `README.md` (`## Formalization Notes`) for Proposition 1 /
Appendix A.4).
-/

namespace Papers.arxiv_2506_02906

open MeasureTheory ProbabilityTheory

public section

/-! ### Proposition 2 and Appendix A.5: Quantile Collapse and Rank Monotonicity -/

private lemma collinearityResidQuantile_nonneg {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) :
    0 ≤ collinearityResidQuantile R X Z α := by
  let ν := collinearityResidLaw R X Z
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp [ν]
    refine ⟨?_⟩
    rw [collinearityResidLaw_def, Measure.map_apply .of_discrete MeasurableSet.univ]
    simp
  have hcdf_neg : ∀ x < 0, cdf ν x = 0 := by
    intro x hx
    rw [cdf_eq_real]
    dsimp [ν]
    rw [collinearityResidLaw_def, map_measureReal_apply .of_discrete measurableSet_Iic]
    have hempty : ((fun π : fixedRowSubgroup R ↦ collinearityResidSq X Z π.1) ⁻¹'
        Set.Iic x) = ∅ := by
      ext π
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [collinearityResidSq_nonneg X Z π.1]
    rw [hempty, measureReal_empty]
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun π : fixedRowSubgroup R ↦ collinearityResidSq X Z π.1)
  have hcdf_top : cdf ν M = 1 := by
    rw [cdf_eq_real]
    dsimp [ν]
    rw [collinearityResidLaw_def, map_measureReal_apply .of_discrete measurableSet_Iic]
    have huniv : ((fun π : fixedRowSubgroup R ↦ collinearityResidSq X Z π.1) ⁻¹'
        Set.Iic M) = Set.univ := by
      ext π
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact Finset.le_sup' (fun π' : fixedRowSubgroup R ↦ collinearityResidSq X Z π'.1)
        (Finset.mem_univ π)
    rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [collinearityResidQuantile_def, Measure.quantile_of_nonpos _ hα0]
  · rcases le_or_gt α 1 with hα1 | hα1
    · rw [collinearityResidQuantile_def, Measure.quantile_def]
      refine le_csInf ⟨M, by rw [Set.mem_ofPred_eq, hcdf_top]; exact hα1⟩ fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq] at hx
      by_contra! hx_neg
      linarith [hcdf_neg x hx_neg, hx]
    · rw [collinearityResidQuantile_def, Measure.quantile_of_one_lt _ hα1]

/-- **Proposition 2(i) (Section 2.3 & Appendix A.5)**:
If $\Pr_{\pi \sim \mathrm{Unif}(\mathcal{S}_{n \mid \mathcal{R}})}
(X \in \mathcal{C}(Z, P_\pi Z)) \ge \alpha$ with $\alpha \in (0, 1)$, then the $\alpha$-quantile
$F_{D_{\mathcal{R}}}^{-1}(\alpha; X, Z)$ collapses to $0$. -/
theorem proposition2_part1_quantile_eq_zero {n p : ℕ} (R : Finset (Fin n))
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hprob : α ≤ collinearityProb R X Z) :
    collinearityResidQuantile R X Z α = 0 := by
  let ν := collinearityResidLaw R X Z
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp [ν]
    refine ⟨?_⟩
    rw [collinearityResidLaw_def, Measure.map_apply .of_discrete MeasurableSet.univ]
    simp
  have hle0 : ν.quantile α ≤ 0 := by
    rw [ν.quantile_le_iff hα0 hα1, cdf_eq_real]
    have hsub : {π : fixedRowSubgroup R | X ∈ colSpace Z ⊔ colSpace (permRows π.1 Z)} ⊆
        {π : fixedRowSubgroup R | collinearityResidSq X Z π.1 ≤ 0} := by
      intro π hπ
      simp only [Set.mem_ofPred_eq] at hπ ⊢
      have hmem : X ∈ augSpace (permVec π.1 X) Z (permRows π.1 Z) := by
        rw [augSpace_def]
        rcases Submodule.mem_sup.mp hπ with ⟨y, hy, z, hz, rfl⟩
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right hy))
          (Submodule.mem_sup_right hz)
      rw [collinearityResidSq_def, residNormSq_eq_zero_of_mem hmem]
    have hmap : ν.real (Set.Iic 0) =
        (uniformFixedRowLaw R).real {π : fixedRowSubgroup R | collinearityResidSq X Z π.1 ≤ 0} := by
      dsimp [ν]
      rw [collinearityResidLaw_def, map_measureReal_apply .of_discrete measurableSet_Iic]
      rfl
    rw [hmap]
    rw [collinearityProb_def] at hprob
    exact hprob.trans (measureReal_mono hsub)
  have hge0 : 0 ≤ ν.quantile α := by
    rw [← collinearityResidQuantile_def]
    exact collinearityResidQuantile_nonneg R X Z α
  rw [collinearityResidQuantile_def]
  exact le_antisymm hle0 hge0

/-- Row-swap rank inequality (Appendix A.5): for $k, j \notin \mathcal{R}$ and
$\pi \in \mathcal{S}_{n \mid \mathcal{R}, k \to j}$, multiplying $\pi$ on the right by the
transposition $(k\,j)$ does not increase $\mathrm{rank}(Z - P_\pi Z)$. -/
theorem rank_sub_permRows_swap_le {n p : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (Z : Matrix (Fin n) (Fin p) ℝ) {π : Equiv.Perm (Fin n)} (hπ : π ∈ fixedRowFiber R k j) :
    (Z - permRows (π * Equiv.swap k j) Z).rank ≤ (Z - permRows π Z).rank := by
  let A := Z - permRows π Z
  let B := Z - permRows (π * Equiv.swap k j) Z
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  have hπj : π j = k := (mem_fixedRowFiber_iff.mp hπ).2
  by_cases hik : i = k
  · subst hik
    have hrow : B.row i = 0 := by
      ext c
      simp [B, hπj]
    rw [hrow]
    exact Submodule.zero_mem _
  · by_cases hij : i = j
    · subst hij
      have hrow : B.row i = A.row i + A.row k := by
        ext c
        simp only [B, A, Matrix.row_apply, Matrix.sub_apply, permRows_apply, Equiv.Perm.mul_apply,
          Equiv.swap_apply_right, hπj, Pi.add_apply]
        ring
      rw [hrow]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.subset_span ⟨k, rfl⟩)
    · have hrow : B.row i = A.row i := by
        ext c
        simp [B, A, Equiv.swap_apply_of_ne_of_ne hik hij]
      rw [hrow]
      exact Submodule.subset_span ⟨i, rfl⟩

private lemma rankCriterion_eq_avg {n p : ℕ} (R : Finset (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) :
    rankCriterion R Z =
      (Fintype.card (fixedRowSubgroup R) : ℝ)⁻¹ *
        ∑ π : fixedRowSubgroup R, ((Z - permRows π.1 Z).rank : ℝ) := by
  rw [rankCriterion_def, integral_fintype Integrable.of_finite]
  simp [uniformFixedRowLaw_def, Measure.real_def, Finset.mul_sum]

private noncomputable instance instFintypeFixedRowFiber {n : ℕ} (R : Finset (Fin n))
    (k j : Fin n) : Fintype (fixedRowFiber R k j) :=
  @Subtype.fintype _ _ (Classical.decPred _) _

private noncomputable def fiberSwapEquiv {n : ℕ} {R : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) :
    fixedRowFiber R k j ≃ fixedRowSubgroup (insert k R) where
  toFun π := ⟨π.1 * Equiv.swap k j, mul_swap_mem_fixedRowSubgroup_insert hk hj π.2⟩
  invFun σ := ⟨σ.1 * Equiv.swap k j, mul_swap_mem_fixedRowFiber hk hj σ.2⟩
  left_inv π := by ext; simp [mul_assoc]
  right_inv σ := by ext; simp [mul_assoc]

private lemma fiber_sum_rank_ge {n p : ℕ} (R : Finset (Fin n)) {k j : Fin n}
    (hk : k ∉ R) (hj : j ∉ R) (Z : Matrix (Fin n) (Fin p) ℝ) :
    (∑ σ : fixedRowSubgroup (insert k R), ((Z - permRows σ.1 Z).rank : ℝ)) ≤
      ∑ π : fixedRowFiber R k j, ((Z - permRows π.1 Z).rank : ℝ) := by
  rw [← Equiv.sum_comp (fiberSwapEquiv hk hj)
    (fun σ : fixedRowSubgroup (insert k R) ↦ ((Z - permRows σ.1 Z).rank : ℝ))]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  exact_mod_cast rank_sub_permRows_swap_le Z π.2

/-- **Proposition 2(ii) (Section 2.3 & Appendix A.5)**:
For any $k \notin \mathcal{R}$, $\mu_{\mathcal{R} \cup \{k\}}(Z) \le \mu_{\mathcal{R}}(Z)$. -/
theorem proposition2_part2_rankCriterion_antitone {n p : ℕ} (R : Finset (Fin n))
    {k : Fin n} (hk : k ∉ R) (Z : Matrix (Fin n) (Fin p) ℝ) :
    rankCriterion (insert k R) Z ≤ rankCriterion R Z := by
  classical
  have hkS : k ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
  have hS_pos : (0 : ℝ) < ((Finset.univ \ R).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, hkS⟩)
  have hcard_ins_pos : (0 : ℝ) < (Fintype.card (fixedRowSubgroup (insert k R)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpart : (Finset.univ : Finset (fixedRowSubgroup R)) =
      (Finset.univ \ R).biUnion fun j ↦ (Finset.univ : Finset (fixedRowSubgroup R)).filter
        fun π ↦ π.1 ∈ fixedRowFiber R k j := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    have hmem : π.1 ∈ (fixedRowSubgroup R : Set (Equiv.Perm (Fin n))) := π.2
    rw [← iUnion_fixedRowFiber_eq R hk, Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [Set.mem_iUnion] at hj
    obtain ⟨hj_mem, hj_fib⟩ := hj
    exact ⟨j, hj_mem, hj_fib⟩
  have hdisj : ((Finset.univ \ R : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fun j ↦
      (Finset.univ : Finset (fixedRowSubgroup R)).filter fun π ↦ π.1 ∈ fixedRowFiber R k j := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro π h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact Set.disjoint_left.mp (fixedRowFiber_disjoint_target R hne) h₁.2 h₂.2
  have hcard_R : Fintype.card (fixedRowSubgroup R) =
      (Finset.univ \ R).card * Fintype.card (fixedRowSubgroup (insert k R)) := by
    have hc := Finset.card_biUnion hdisj
    rw [← hpart, Finset.card_univ] at hc
    rw [hc]
    have hterm : ∀ j ∈ (Finset.univ \ R),
        ((Finset.univ : Finset (fixedRowSubgroup R)).filter
          fun π ↦ π.1 ∈ fixedRowFiber R k j).card =
        Fintype.card (fixedRowSubgroup (insert k R)) := by
      intro j hj
      rw [← Fintype.card_congr (fiberSwapEquiv hk (Finset.mem_sdiff.mp hj).2)]
      refine Finset.card_bij (fun π hπ ↦ (⟨π.1, (Finset.mem_filter.mp hπ).2⟩ :
          fixedRowFiber R k j))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun π₁ _ π₂ _ h ↦ Subtype.ext (congrArg
          (Subtype.val : fixedRowFiber R k j → Equiv.Perm (Fin n)) h))
        (fun π _ ↦ ⟨⟨π.1, (mem_fixedRowFiber_iff.mp π.2).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.2⟩, Subtype.ext rfl⟩)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsum_R :
      (∑ π : fixedRowSubgroup R, ((Z - permRows π.1 Z).rank : ℝ)) =
      ∑ j ∈ (Finset.univ \ R),
        ∑ π : fixedRowFiber R k j, ((Z - permRows π.1 Z).rank : ℝ) := by
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_bij (fun π hπ ↦ (⟨π.1, (Finset.mem_filter.mp hπ).2⟩ :
        fixedRowFiber R k j))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun π₁ _ π₂ _ h ↦ Subtype.ext (congrArg
        (Subtype.val : fixedRowFiber R k j → Equiv.Perm (Fin n)) h))
      (fun π _ ↦ ⟨⟨π.1, (mem_fixedRowFiber_iff.mp π.2).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.2⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [rankCriterion_eq_avg, rankCriterion_eq_avg, hcard_R, hsum_R]
  have hsum_ge :
      ((Finset.univ \ R).card : ℝ) *
        ∑ σ : fixedRowSubgroup (insert k R), ((Z - permRows σ.1 Z).rank : ℝ) ≤
      ∑ j ∈ (Finset.univ \ R),
        ∑ π : fixedRowFiber R k j, ((Z - permRows π.1 Z).rank : ℝ) := by
    calc ((Finset.univ \ R).card : ℝ) *
          ∑ σ : fixedRowSubgroup (insert k R), ((Z - permRows σ.1 Z).rank : ℝ)
        = ∑ _ ∈ (Finset.univ \ R),
            ∑ σ : fixedRowSubgroup (insert k R), ((Z - permRows σ.1 Z).rank : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ (Finset.univ \ R),
            ∑ π : fixedRowFiber R k j, ((Z - permRows π.1 Z).rank : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ fiber_sum_rank_ge R hk (Finset.mem_sdiff.mp hj).2 Z
  rw [Nat.cast_mul, mul_inv, mul_comm ((Finset.univ \ R).card : ℝ)⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_ins_pos.le)
  exact (le_inv_mul_iff₀ hS_pos).mpr hsum_ge

/-! ### Algorithm 1 and Remark 2: Greedy Row Selection and Rank Criterion -/

/-- Single greedy step in Stage I (Algorithm 1, Step 1b): while
$\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z)) > \alpha$ and unselected rows remain,
insert $k^* \notin \mathcal{R}$ minimizing $\mu_{\mathcal{R} \cup \{k\}}(Z)$. -/
noncomputable def greedyInitialShieldStep {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (R : Finset (Fin n)) : Finset (Fin n) :=
  if h : α < collinearityProb R X Z ∧ (Finset.univ \ R).Nonempty then
    insert (Classical.choose (Finset.exists_min_image (Finset.univ \ R)
      (fun k ↦ rankCriterion (insert k R) Z) h.2)) R
  else R

/-- Stage I (initial shield) of Algorithm 1: iterate `greedyInitialShieldStep` $n$ times starting
from $\emptyset$. -/
noncomputable def greedyInitialShield {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) : Finset (Fin n) :=
  (greedyInitialShieldStep X Z α)^[n] ∅

theorem greedyInitialShield_def {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) :
    greedyInitialShield X Z α = (greedyInitialShieldStep X Z α)^[n] ∅ := by
  simp only [greedyInitialShield]

private lemma collinearityProb_univ_eq_zero {n p : ℕ}
    {X : EuclideanSpace ℝ (Fin n)} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ∉ colSpace Z) :
    collinearityProb (Finset.univ : Finset (Fin n)) X Z = 0 := by
  rw [collinearityProb_def]
  have hempty : {π : fixedRowSubgroup (Finset.univ : Finset (Fin n)) |
      X ∈ colSpace Z ⊔ colSpace (permRows π.1 Z)} = ∅ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hπ1 : π.1 = 1 :=
      Equiv.ext fun i ↦ (mem_fixedRowSubgroup_iff.mp π.2) i (Finset.mem_univ i)
    rw [hπ1, permRows_one, sup_idem]
    exact hX
  rw [hempty, measureReal_empty]

private lemma greedyInitialShieldStep_iter_cases {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ)
    (hX : X ∉ colSpace Z) (hα : 0 ≤ α) :
    ∀ (m : ℕ) (R : Finset (Fin n)),
      collinearityProb ((greedyInitialShieldStep X Z α)^[m] R) X Z ≤ α ∨
        R.card + m ≤ ((greedyInitialShieldStep X Z α)^[m] R).card := by
  intro m
  induction m with
  | zero =>
    intro R
    exact Or.inr (by simp)
  | succ m ih =>
    intro R
    rw [Function.iterate_succ_apply']
    rcases ih R with hsafe | hcard
    · left
      have hfix : greedyInitialShieldStep X Z α ((greedyInitialShieldStep X Z α)^[m] R) =
          (greedyInitialShieldStep X Z α)^[m] R := by
        rw [greedyInitialShieldStep, dite_eq_right]
        exact fun h ↦ absurd h.1 (not_lt.mpr hsafe)
      rw [hfix]
      exact hsafe
    · set R' := (greedyInitialShieldStep X Z α)^[m] R
      by_cases hprob : α < collinearityProb R' X Z
      · by_cases hne : (Finset.univ \ R').Nonempty
        · right
          have hstep : greedyInitialShieldStep X Z α R' =
              insert (Classical.choose (Finset.exists_min_image (Finset.univ \ R')
                (fun k ↦ rankCriterion (insert k R') Z) hne)) R' := by
            rw [greedyInitialShieldStep, dite_eq_left_of_eq_true (eq_true ⟨hprob, hne⟩)]
          have hk_not_mem : Classical.choose (Finset.exists_min_image (Finset.univ \ R')
              (fun k ↦ rankCriterion (insert k R') Z) hne) ∉ R' :=
            (Finset.mem_sdiff.mp (Classical.choose_spec (Finset.exists_min_image
              (Finset.univ \ R') (fun k ↦ rankCriterion (insert k R') Z) hne)).1).2
          rw [hstep, Finset.card_insert_of_notMem hk_not_mem]
          omega
        · left
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
          have huniv : R' = Finset.univ :=
            Finset.eq_univ_iff_forall.mpr fun i ↦ hne (Finset.mem_univ i)
          have hfix : greedyInitialShieldStep X Z α R' = R' := by
            simp [greedyInitialShieldStep, huniv]
          rw [hfix, huniv, collinearityProb_univ_eq_zero hX]
          exact hα
      · left
        have hsafe : collinearityProb R' X Z ≤ α := not_lt.mp hprob
        have hfix : greedyInitialShieldStep X Z α R' = R' := by
          rw [greedyInitialShieldStep, dite_eq_right]
          exact fun h ↦ absurd h.1 hprob
        rw [hfix]
        exact hsafe

/-- Safety guarantee for Stage I (Algorithm 1): whenever $X \notin \mathcal{C}(Z)$ and
$\alpha \ge 0$, the initial shield $\mathcal{R}^0$ satisfies
$\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}^0} Z)) \le \alpha$. -/
theorem greedyInitialShield_safety {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) {α : ℝ}
    (hX : X ∉ colSpace Z) (hα : 0 ≤ α) :
    collinearityProb (greedyInitialShield X Z α) X Z ≤ α := by
  rw [greedyInitialShield_def]
  rcases greedyInitialShieldStep_iter_cases X Z α hX hα n ∅ with hsafe | hcard
  · exact hsafe
  · simp only [Finset.card_empty, zero_add] at hcard
    have hle : ((greedyInitialShieldStep X Z α)^[n] ∅).card ≤ Fintype.card (Fin n) :=
      Finset.card_le_univ _
    have huniv : (greedyInitialShieldStep X Z α)^[n] ∅ = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin] at hle ⊢; omega)
    rw [huniv]
    exact (collinearityProb_univ_eq_zero hX).trans_le hα

/-- Single greedy augmentation step in Stage II (Algorithm 1, Step 2a): insert
$k^* \notin \mathcal{R}$ maximizing $F_{D_{\mathcal{R} \cup \{k\}}}^{-1}(\alpha; X, Z)$. -/
noncomputable def greedyAugmentStep {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (R : Finset (Fin n)) : Finset (Fin n) :=
  if h : (Finset.univ \ R).Nonempty then
    insert (Classical.choose (Finset.exists_max_image (Finset.univ \ R)
      (fun k ↦ collinearityResidQuantile (insert k R) X Z α) h)) R
  else R

/-- Sequence $\mathcal{R}^0, \mathcal{R}^1, \ldots, \mathcal{R}^T$ of candidate row sets
produced in Stage II of Algorithm 1 starting from
$\mathcal{R}^0 = \mathrm{greedyInitialShield}(X, Z, \alpha)$. -/
noncomputable def greedyAugmentSeq {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (t : ℕ) : Finset (Fin n) :=
  (greedyAugmentStep X Z α)^[t] (greedyInitialShield X Z α)

theorem greedyAugmentSeq_def {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (t : ℕ) :
    greedyAugmentSeq X Z α t = (greedyAugmentStep X Z α)^[t] (greedyInitialShield X Z α) := by
  simp only [greedyAugmentSeq]

/-- Output $\mathcal{R} = \mathcal{R}^{t^*}$ of Algorithm 1 maximizing
$Q^t = F_{D_{\mathcal{R}^t}}^{-1}(\alpha; X, Z)$ over $0 \le t \le T$. -/
noncomputable def greedyRowSelection {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (T : ℕ) : Finset (Fin n) :=
  let tStar := Classical.choose (Finset.exists_max_image (Finset.range (T + 1))
    (fun t ↦ collinearityResidQuantile (greedyAugmentSeq X Z α t) X Z α)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩)
  greedyAugmentSeq X Z α tStar

theorem greedyRowSelection_def {n p : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (T : ℕ) :
    greedyRowSelection X Z α T =
      greedyAugmentSeq X Z α
        (Classical.choose (Finset.exists_max_image (Finset.range (T + 1))
          (fun t ↦ collinearityResidQuantile (greedyAugmentSeq X Z α t) X Z α)
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩)) := by
  simp only [greedyRowSelection]

/-- Stage II quantile improvement guarantee (Algorithm 1, Step 2b): the selected row set
$\mathcal{R} = \mathcal{R}^{t^*}$ achieves an $\alpha$-quantile no smaller than that of the
initial shield $\mathcal{R}^0$. -/
theorem greedyRowSelection_quantile_ge_initialShield {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ) (T : ℕ) :
    collinearityResidQuantile (greedyInitialShield X Z α) X Z α ≤
      collinearityResidQuantile (greedyRowSelection X Z α T) X Z α := by
  have h0 : 0 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ T)
  have hmax := (Classical.choose_spec (Finset.exists_max_image (Finset.range (T + 1))
    (fun t ↦ collinearityResidQuantile (greedyAugmentSeq X Z α t) X Z α)
    ⟨0, h0⟩)).2 0 h0
  simpa [greedyRowSelection_def, greedyAugmentSeq_def] using hmax

/-- Stage II iterate optimality (Algorithm 1, Step 2b): for every $t \le T$, the selected row
set $\mathcal{R} = \mathcal{R}^{t^*}$ achieves an $\alpha$-quantile no smaller than
$Q^t = F_{D_{\mathcal{R}^t}}^{-1}(\alpha; X, Z)$. -/
theorem greedyRowSelection_quantile_ge_step {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (α : ℝ)
    {t T : ℕ} (ht : t ≤ T) :
    collinearityResidQuantile (greedyAugmentSeq X Z α t) X Z α ≤
      collinearityResidQuantile (greedyRowSelection X Z α T) X Z α := by
  have ht_mem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.range (T + 1))
    (fun s ↦ collinearityResidQuantile (greedyAugmentSeq X Z α s) X Z α)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩)).2 t ht_mem

/-- Baseline comparison against un-selected PALMRT ($\mathcal{R} = \emptyset$): for any
significance level $\alpha \in (0, 1)$, the greedy selection $\mathcal{R} = \mathcal{R}^{t^*}$
achieves an $\alpha$-quantile at least as large as $F_{D_\emptyset}^{-1}(\alpha; X, Z)$. -/
theorem greedyRowSelection_quantile_ge_empty {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (T : ℕ) :
    collinearityResidQuantile ∅ X Z α ≤
      collinearityResidQuantile (greedyRowSelection X Z α T) X Z α := by
  by_cases hprob : collinearityProb ∅ X Z ≤ α
  · have hstep : greedyInitialShieldStep X Z α ∅ = ∅ := by
      rw [greedyInitialShieldStep, dite_eq_right]
      exact fun h ↦ absurd h.1 (not_lt.mpr hprob)
    have hinit : greedyInitialShield X Z α = ∅ := by
      rw [greedyInitialShield_def]
      exact Function.iterate_fixed hstep n
    simpa [hinit] using greedyRowSelection_quantile_ge_initialShield X Z α T
  · have hzero : collinearityResidQuantile ∅ X Z α = 0 :=
      proposition2_part1_quantile_eq_zero ∅ X Z hα0 hα1 (not_le.mp hprob).le
    rw [hzero]
    exact collinearityResidQuantile_nonneg (greedyRowSelection X Z α T) X Z α

/-- Preservation of the strict collinearity shield in Stage II: whenever $\alpha \in (0, 1)$ and
the initial shield achieves $F_{D_{\mathcal{R}^0}}^{-1}(\alpha; X, Z) > 0$, the final greedy
selection $\mathcal{R} = \mathcal{R}^{t^*}$ satisfies
$\Pr(X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z)) < \alpha$. -/
theorem greedyRowSelection_safety_of_quantile_pos {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (T : ℕ)
    (hq : 0 < collinearityResidQuantile (greedyInitialShield X Z α) X Z α) :
    collinearityProb (greedyRowSelection X Z α T) X Z < α := by
  by_contra! hprob
  have hzero := proposition2_part1_quantile_eq_zero (greedyRowSelection X Z α T) X Z hα0 hα1 hprob
  have hge := greedyRowSelection_quantile_ge_initialShield X Z α T
  linarith

/-- **Remark 2 (Section 2.3)**:
Checking collinearity $X \in \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z)$ is equivalent to the
equality of dimensions $\dim \mathcal{C}(Z, P_{\pi \mid \mathcal{R}} Z) =
\dim \mathcal{C}(X, Z, P_{\pi \mid \mathcal{R}} Z)$. -/
theorem remark2_mem_colSpace_sup_iff_finrank_eq {n p : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin n)) :
    X ∈ colSpace Z ⊔ colSpace (permRows π Z) ↔
      Module.finrank ℝ ↥(colSpace Z ⊔ colSpace (permRows π Z)) =
        Module.finrank ℝ ↥(augSpace X Z (permRows π Z)) := by
  let W := colSpace Z ⊔ colSpace (permRows π Z)
  have haug : augSpace X Z (permRows π Z) = (ℝ ∙ X) ⊔ W := by
    rw [augSpace_def, sup_assoc]
  have hle : W ≤ augSpace X Z (permRows π Z) := by
    rw [haug]
    exact le_sup_right
  constructor
  · intro hmem
    have heq : W = augSpace X Z (permRows π Z) := by
      rw [haug]
      exact right_eq_sup.mpr ((Submodule.span_singleton_le_iff_mem X W).mpr hmem)
    change Module.finrank ℝ ↥W = Module.finrank ℝ ↥(augSpace X Z (permRows π Z))
    rw [heq]
  · intro hfin
    have heq : W = augSpace X Z (permRows π Z) :=
      Submodule.eq_of_le_of_finrank_eq hle hfin
    have hle_sup : (ℝ ∙ X) ≤ W := by
      rw [heq, haug]
      exact le_sup_left
    exact (Submodule.span_singleton_le_iff_mem X W).mp hle_sup

end

end Papers.arxiv_2506_02906
