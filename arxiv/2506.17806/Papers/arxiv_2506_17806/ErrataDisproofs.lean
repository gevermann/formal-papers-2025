module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsalan Hojjat Ansari, Olaoluwa Jeremiah
   Omidire, "Convergence of C-Class Enriched Hardy-Rogers Contractions in some Banach Spaces",
   arXiv:2506.17806v1, https://arxiv.org/abs/2506.17806v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17806.Contractions

/-!
# Counterexamples and Statement Discrepancies for Enriched Hardy–Rogers Contractions

Lean counterexamples on canonical normed spaces (`ℝ`, `Fin n → ℝ`, and arbitrary nontrivial real
normed spaces) witnessing statement discrepancies in Ansari and Omidire, *Convergence of
$C$-class Enriched Hardy–Rogers Contractions in Some Banach Spaces* (`arXiv:2506.17806`).

## Main declarations

- `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedHardyRogersCClass`,
  `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedHardyRogers`,
  `Papers.arxiv_2506_17806.forall_delta_coeffs_enrichedJungck_eq_const`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_id_half`,
  `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedJungck_id_half`:
  refutations of universal quantification over $(\delta, c)$ in the four contraction definitions
  (on any nontrivial normed space, and on $\mathbb{R}$ for $(S, P) = (\mathrm{id}, x \mapsto x/2)$),
  plus collapse of the Jungck $C$-class condition with $P(Z) \subseteq S(Z)$ to identical
  constant maps.
- `Papers.arxiv_2506_17806.forall_literal_convex_eq_const`,
  `Papers.arxiv_2506_17806.not_literal_convex_sq`:
  collapse of the literal convexity inequality $S(x + a(y - x)) \le a S(x) + (1 - a) S(y)$ to
  constant functions and concrete refutation for $x \mapsto x_0^2$ on $\mathbb{R}^1$.
- `Papers.arxiv_2506_17806.not_averagedMap_iterate_two_linear`,
  `Papers.arxiv_2506_17806.not_isAlteringDistance_add_examplePsi`,
  `Papers.arxiv_2506_17806.not_forall_isAlteringDistance_add`:
  counterexamples to the nonlinear iterate identity $f_c^2(u) = (1 - c) f(u) + c f^2(u)$ and to
  additivity of altering distance functions $\psi \in \Psi$ on `examplePsi`.
- `Papers.arxiv_2506_17806.discontinuousJungckS`,
  `Papers.arxiv_2506_17806.discontinuousJungckF`,
  `Papers.arxiv_2506_17806.commute_discontinuousJungck`,
  `Papers.arxiv_2506_17806.range_discontinuousJungckS_eq`,
  `Papers.arxiv_2506_17806.range_discontinuousJungckF_subset`,
  `Papers.arxiv_2506_17806.fixedPoints_discontinuousJungckS`,
  `Papers.arxiv_2506_17806.fixedPoints_discontinuousJungckF`,
  `Papers.arxiv_2506_17806.isBanachOperatorPairOn_discontinuousJungck_clauses`,
  `Papers.arxiv_2506_17806.isBanachOperatorPairOn_discontinuousJungck`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersContraction_discontinuousJungck`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_discontinuousJungck`,
  `Papers.arxiv_2506_17806.not_exists_commonFixedPt_discontinuousJungck`:
  discontinuous commuting Jungck pair $(S, F)$ on $\mathbb{R}$ satisfying
  $F(\mathbb{R}) \subseteq S(\mathbb{R})$, all four Banach operator pair clauses on `Set.univ`,
  and both Jungck contraction conditions, yet having no fixed points and no common fixed point.
- `Papers.arxiv_2506_17806.not_fixedPoints_averagedMap_zero`,
  `Papers.arxiv_2506_17806.not_isCClassFunction_fst_remark`,
  `Papers.arxiv_2506_17806.isEnrichedHardyRogersCClassContraction_zero_asym`,
  `Papers.arxiv_2506_17806.not_c3_eq_c4_reduction_asym`:
  refutation of $\mathrm{Fix}(f_c) = \mathrm{Fix}(f)$ at the endpoint $c = 0$, failure of the
  first coordinate projection $(s, t) \mapsto s$ to be a $C$-class function, and an explicit
  asymmetric-weight contraction violating $c_3 = c_4$.
- `Papers.arxiv_2506_17806.nonconvexRangeJungckS`,
  `Papers.arxiv_2506_17806.nonconvexRangeJungckF`,
  `Papers.arxiv_2506_17806.commute_nonconvexRangeJungck`,
  `Papers.arxiv_2506_17806.range_nonconvexRangeJungckS_eq`,
  `Papers.arxiv_2506_17806.isClosed_range_nonconvexRangeJungckS`,
  `Papers.arxiv_2506_17806.not_convex_range_nonconvexRangeJungckS`,
  `Papers.arxiv_2506_17806.range_nonconvexRangeJungckF_subset`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersContraction_nonconvexRangeJungck`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_nonconvexRangeJungck`,
  `Papers.arxiv_2506_17806.not_exists_commonFixedPt_nonconvexRangeJungck`:
  commuting Jungck pair on $\mathbb{R}$ with $\delta = 1 > 0$ and closed non-convex range
  $\{-1, 1\}$ satisfying both Jungck contraction conditions and $F(\mathbb{R}) \subseteq
  S(\mathbb{R})$, yet having no common fixed point.

## Source correspondence

- `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex` (`arXiv:2506.17806`):
  - Section 2, Definition 2.9 (lines 207–219) and Section 3, Definition 3.1 (lines 265–282):
    `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedHardyRogers`,
    `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedHardyRogersCClass`.
  - Section 2, Definition 2.10 (lines 221–235) and Section 3, Definition 3.2 (lines 284–301):
    `Papers.arxiv_2506_17806.forall_delta_coeffs_enrichedJungck_eq_const`,
    `Papers.arxiv_2506_17806.not_forall_delta_coeffs_enrichedJungck_id_half`.
  - Section 2, Definition 2.11 (lines 236–239):
    `Papers.arxiv_2506_17806.forall_literal_convex_eq_const`,
    `Papers.arxiv_2506_17806.not_literal_convex_sq`.
  - Section 2, Theorem 2.13 (lines 245–250) and Section 4, Theorem 4.2 (lines 505–508):
    `Papers.arxiv_2506_17806.discontinuousJungckS`,
    `Papers.arxiv_2506_17806.discontinuousJungckF`,
    `Papers.arxiv_2506_17806.nonconvexRangeJungckS`,
    `Papers.arxiv_2506_17806.nonconvexRangeJungckF`, and associated theorems.
  - Section 2, Lemma 2.14 (lines 251–257):
    `Papers.arxiv_2506_17806.not_fixedPoints_averagedMap_zero`.
  - Section 3, Remark 3.3 (lines 302–307):
    `Papers.arxiv_2506_17806.not_isCClassFunction_fst_remark`.
  - Section 4, Theorems 4.1 and 4.2 proof steps (lines 341, 365, 458, 579, 619):
    `Papers.arxiv_2506_17806.not_averagedMap_iterate_two_linear`,
    `Papers.arxiv_2506_17806.not_isAlteringDistance_add_examplePsi`,
    `Papers.arxiv_2506_17806.not_c3_eq_c4_reduction_asym`.
-/

public section

namespace Papers.arxiv_2506_17806

open Metric Set Function

section UniversalQuantifierRefutations

private lemma delta_norm_gt_of_ne_zero {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x y : Z} {M : ℝ} (hx_pos : 0 < ‖x‖) (hxM : ‖x‖ ≤ M) :
    let δ := (M + ‖y‖) / ‖x‖ + 1
    0 ≤ δ ∧ M < ‖δ • x + y‖ := by
  intro δ
  have hM0 : 0 ≤ M := (norm_nonneg x).trans hxM
  have hdiv : 0 ≤ (M + ‖y‖) / ‖x‖ := div_nonneg (add_nonneg hM0 (norm_nonneg y)) hx_pos.le
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  refine ⟨hδ, ?_⟩
  have hnorm_smul : ‖δ • x‖ = M + ‖y‖ + ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    dsimp [δ]
    rw [add_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul]
  have htri : ‖δ • x‖ ≤ ‖δ • x + y‖ + ‖y‖ := by
    calc
      ‖δ • x‖ = ‖(δ • x + y) - y‖ := by simp
      _ ≤ ‖δ • x + y‖ + ‖y‖ := norm_sub_le _ _
  linarith

private lemma sum5_weighted_le_sum {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i ≤ 1)
    {a0 a1 a2 a3 a4 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) :
    c 0 * a0 + c 1 * a1 + c 2 * a2 + c 3 * a3 + c 4 * a4 ≤ a0 + a1 + a2 + a3 + a4 := by
  have hcle : ∀ i, c i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i)).trans hsum
  have h0 : c 0 * a0 ≤ a0 := mul_le_of_le_one_left ha0 (hcle 0)
  have h1 : c 1 * a1 ≤ a1 := mul_le_of_le_one_left ha1 (hcle 1)
  have h2 : c 2 * a2 ≤ a2 := mul_le_of_le_one_left ha2 (hcle 2)
  have h3 : c 3 * a3 ≤ a3 := mul_le_of_le_one_left ha3 (hcle 3)
  have h4 : c 4 * a4 ≤ a4 := mul_le_of_le_one_left ha4 (hcle 4)
  linarith

private lemma weightsCClass_pos (i : Fin 5) :
    0 < (![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8] : Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num

private lemma weightsCClass_sum :
    ∑ i, (![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8] : Fin 5 → ℝ) i = 1 := by
  rw [Fin.sum_univ_five]
  norm_num

private lemma weightsStandard_pos (i : Fin 5) :
    0 < (![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8] : Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num

private lemma weightsStandard_sum_lt :
    ∑ i, (![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8] : Fin 5 → ℝ) i < 1 := by
  rw [Fin.sum_univ_five]
  norm_num

private lemma unitWeights_nonneg (i : Fin 5) :
    0 ≤ (![1, 0, 0, 0, 0] : Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num

private lemma unitWeights_sum :
    ∑ i, (![1, 0, 0, 0, 0] : Fin 5 → ℝ) i = 1 := by
  rw [Fin.sum_univ_five]
  norm_num

private lemma isAnsariControlPhi_half : IsAnsariControlPhi (fun t : ℝ ↦ t / 2) :=
  (isAnsariControlPhi_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t _ ↦ by ring

/-- On any nontrivial real normed space, no self-mapping `P : Z → Z` satisfies the $C$-class
enriched Hardy–Rogers contraction condition for all $\delta \ge 0$ and all strictly positive weights
$c : \mathrm{Fin}\ 5 \to \mathbb{R}$ summing to $1$. -/
theorem not_forall_delta_coeffs_enrichedHardyRogersCClass {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Nontrivial Z] (P : Z → Z) :
    ¬ (∀ δ ≥ 0, ∀ c : Fin 5 → ℝ, (∀ i, 0 < c i) → ∑ i, c i = 1 →
      ∃ ψ φ G, IsEnrichedHardyRogersCClassContraction δ c ψ φ G P) := by
  intro hall
  obtain ⟨u, v, huv⟩ := exists_pair_ne Z
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  let M : ℝ := ‖u - v‖ + ‖u - P u‖ + ‖u - P v‖ + ‖v - P u‖ + ‖v - P v‖
  have hxM : ‖u - v‖ ≤ M := by
    have h1 := norm_nonneg (u - P u)
    have h2 := norm_nonneg (u - P v)
    have h3 := norm_nonneg (v - P u)
    have h4 := norm_nonneg (v - P v)
    dsimp [M]
    linarith
  obtain ⟨hδ, hM_lt⟩ := delta_norm_gt_of_ne_zero huv_pos hxM (y := P u - P v)
  let c : Fin 5 → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]
  obtain ⟨ψ, φ, G, hcontr⟩ := hall _ hδ c weightsCClass_pos weightsCClass_sum
  have hnorm := hcontr.norm_le u v
  have hR : c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
      c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖ ≤ M :=
    sum5_weighted_le_sum (fun i ↦ (weightsCClass_pos i).le) weightsCClass_sum.le
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- On any nontrivial real normed space, no self-mapping `P : Z → Z` satisfies the enriched
Hardy–Rogers contraction condition for all $\delta \ge 0$ and all strictly positive weights
$c : \mathrm{Fin}\ 5 \to \mathbb{R}$ with $\sum_i c_i < 1$. -/
theorem not_forall_delta_coeffs_enrichedHardyRogers {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Nontrivial Z] (P : Z → Z) :
    ¬ (∀ δ ≥ 0, ∀ c : Fin 5 → ℝ, (∀ i, 0 < c i) → ∑ i, c i < 1 →
      IsEnrichedHardyRogersContraction δ c P) := by
  intro hall
  obtain ⟨u, v, huv⟩ := exists_pair_ne Z
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  let M : ℝ := ‖u - v‖ + ‖u - P u‖ + ‖u - P v‖ + ‖v - P u‖ + ‖v - P v‖
  have hxM : ‖u - v‖ ≤ M := by
    have h1 := norm_nonneg (u - P u)
    have h2 := norm_nonneg (u - P v)
    have h3 := norm_nonneg (v - P u)
    have h4 := norm_nonneg (v - P v)
    dsimp [M]
    linarith
  obtain ⟨hδ, hM_lt⟩ := delta_norm_gt_of_ne_zero huv_pos hxM (y := P u - P v)
  let c : Fin 5 → ℝ := ![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8]
  have hcontr := hall _ hδ c weightsStandard_pos weightsStandard_sum_lt
  have hnorm := hcontr.ineq u v
  have hR : c 0 * ‖u - v‖ + c 1 * ‖u - P u‖ + c 2 * ‖u - P v‖ +
      c 3 * ‖v - P u‖ + c 4 * ‖v - P v‖ ≤ M :=
    sum5_weighted_le_sum (fun i ↦ (weightsStandard_pos i).le) weightsStandard_sum_lt.le
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- If a pair `(S, P)` on a real normed space satisfies the enriched Jungck-type Hardy–Rogers
$C$-class contraction condition for all $\delta \ge 0$ and all strictly positive weights summing to
$1$, together with $\mathrm{range}(P) \subseteq \mathrm{range}(S)$, then `S` and `P` collapse to
the same constant map. -/
theorem forall_delta_coeffs_enrichedJungck_eq_const {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {S P : Z → Z}
    (h : ∀ δ ≥ 0, ∀ c : Fin 5 → ℝ, (∀ i, 0 < c i) → ∑ i, c i = 1 →
      ∃ ψ φ G, IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S P)
    (hrange : Set.range P ⊆ Set.range S) :
    (∀ u v : Z, S u = S v) ∧ (∀ u v : Z, P u = P v) ∧ ∀ u v : Z, S u = P v := by
  have hS : ∀ u v : Z, S u = S v := by
    intro u v
    by_contra hne
    have huv_pos : 0 < ‖S u - S v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let M : ℝ := ‖S u - S v‖ + ‖S u - P u‖ + ‖S u - P v‖ + ‖S v - P u‖ + ‖S v - P v‖
    have hxM : ‖S u - S v‖ ≤ M := by
      have h1 := norm_nonneg (S u - P u)
      have h2 := norm_nonneg (S u - P v)
      have h3 := norm_nonneg (S v - P u)
      have h4 := norm_nonneg (S v - P v)
      dsimp [M]
      linarith
    obtain ⟨hδ, hM_lt⟩ := delta_norm_gt_of_ne_zero huv_pos hxM (y := P u - P v)
    let c : Fin 5 → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8, 1 / 8]
    obtain ⟨ψ, φ, G, hcontr⟩ := h _ hδ c weightsCClass_pos weightsCClass_sum
    have hnorm := hcontr.norm_le u v
    have hR : c 0 * ‖S u - S v‖ + c 1 * ‖S u - P u‖ + c 2 * ‖S u - P v‖ +
        c 3 * ‖S v - P u‖ + c 4 * ‖S v - P v‖ ≤ M :=
      sum5_weighted_le_sum (fun i ↦ (weightsCClass_pos i).le) weightsCClass_sum.le
        (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    linarith
  have hSP : ∀ u v : Z, S u = P v := by
    intro u v
    obtain ⟨w, hw⟩ := hrange ⟨v, rfl⟩
    exact (hS u w).trans hw
  have hP : ∀ u v : Z, P u = P v := fun u v ↦ (hSP 0 u).symm.trans (hSP 0 v)
  exact ⟨hS, hP, hSP⟩

/-- Positive benchmark on $\mathbb{R}$: the commuting pair $S = \mathrm{id}$ and $P(x) = x / 2$
satisfies the enriched Jungck-type Hardy–Rogers $C$-class contraction condition at $\delta = 0$ and
$c = (1, 0, 0, 0, 0)$ with $\psi = \mathrm{id}$, $\varphi(t) = t / 2$, and $G(s, t) = s - t$. -/
theorem isEnrichedJungckHardyRogersCClassContraction_id_half :
    IsEnrichedJungckHardyRogersCClassContraction 0 ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) (id : ℝ → ℝ) (fun x ↦ x / 2) := by
  refine isEnrichedJungckHardyRogersCClassContraction_iff.mpr
    ⟨le_rfl, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
      isAnsariControlPhi_half, isCClassFunction_sub, fun _ ↦ rfl, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(0 : ℝ) • (u - v) + (u / 2 - v / 2)‖ = ‖u - v‖ / 2 := by
    rw [zero_smul, zero_add, show u / 2 - v / 2 = (1 / 2 : ℝ) * (u - v) by ring,
      norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖u - v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖u - u / 2‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖u - v / 2‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖v - u / 2‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖v - v / 2‖ = ‖u - v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith

/-- On $\mathbb{R}$, the commuting pair $S = \mathrm{id}$ and $P(x) = x / 2$ satisfies
$\mathrm{range}(P) \subseteq \mathrm{range}(S)$, yet cannot satisfy the enriched Jungck-type
Hardy–Rogers $C$-class contraction condition for all $\delta \ge 0$ and positive weights summing to
$1$. -/
theorem not_forall_delta_coeffs_enrichedJungck_id_half :
    ¬ (∀ δ ≥ 0, ∀ c : Fin 5 → ℝ, (∀ i, 0 < c i) → ∑ i, c i = 1 →
      ∃ ψ φ G, IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G
        (id : ℝ → ℝ) (fun x ↦ x / 2)) := by
  intro hall
  have hrange : Set.range (fun x : ℝ ↦ x / 2) ⊆ Set.range (id : ℝ → ℝ) := fun y _ ↦ ⟨y, rfl⟩
  obtain ⟨hS, -, -⟩ := forall_delta_coeffs_enrichedJungck_eq_const hall hrange
  have h01 := hS 0 1
  norm_num at h01

end UniversalQuantifierRefutations

section ConvexityAndProofStepCounterexamples

/-- Any map $S : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$ satisfying
$S(x + a(y - x)) \le a S(x) + (1 - a) S(y)$ for all $x, y$ and $a \in [0, 1]$ is constant. -/
theorem forall_literal_convex_eq_const {n : ℕ} {S : (Fin n → ℝ) → ℝ}
    (hS : ∀ x y : Fin n → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      S (x + a • (y - x)) ≤ a * S x + (1 - a) * S y) :
    ∀ x y : Fin n → ℝ, S x = S y := by
  have hle : ∀ x y : Fin n → ℝ, S y ≤ S x := fun x y ↦ by
    have h1 := hS x y 1 ⟨zero_le_one, le_rfl⟩
    simpa using h1
  exact fun x y ↦ le_antisymm (hle y x) (hle x y)

/-- Concrete refutation on $\mathbb{R}^1$ of the swapped-weight convexity inequality for the
genuinely convex map $x \mapsto x_0^2$. -/
theorem not_literal_convex_sq :
    ¬ (∀ x y : Fin 1 → ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      ((x + a • (y - x)) 0) ^ 2 ≤ a * (x 0) ^ 2 + (1 - a) * (y 0) ^ 2) := by
  intro hS
  have h01 := forall_literal_convex_eq_const (S := fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) hS
    0 (fun _ ↦ 1)
  norm_num at h01

/-- Refutation of the iterate identity $f_c^{[2]}(u) = (1 - c) f(u) + c f^{[2]}(u)$ for the
linear map $f(x) = x / 2$ on $\mathbb{R}$ at $c = 1 / 2$ and $u = 1$ ($9 / 16 \ne 3 / 8$). -/
theorem not_averagedMap_iterate_two_linear :
    (averagedMap (1 / 2 : ℝ) (fun x : ℝ ↦ x / 2))^[2] 1 ≠
      (1 - (1 / 2 : ℝ)) • (fun x : ℝ ↦ x / 2) 1 +
        (1 / 2 : ℝ) • (fun x : ℝ ↦ x / 2)^[2] 1 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    averagedMap_apply, smul_eq_mul]
  norm_num

/-- Counterexample to additivity of `examplePsi`: $\psi(2 + 2) = 16 \ne 8 = \psi(2) + \psi(2)$. -/
theorem not_isAlteringDistance_add_examplePsi :
    examplePsi (2 + 2) ≠ examplePsi 2 + examplePsi 2 := by
  have h4 : examplePsi (2 + 2) = 16 := by
    rw [show (2 + 2 : ℝ) = 4 by norm_num, examplePsi_of_one_lt (by norm_num)]
    norm_num
  have h2 : examplePsi 2 = 4 := by
    rw [examplePsi_of_one_lt (by norm_num)]
    norm_num
  rw [h4, h2]
  norm_num

/-- Altering distance functions $\psi \in \Psi$ need not be additive on $[0, \infty)$. -/
theorem not_forall_isAlteringDistance_add :
    ¬ (∀ ψ : ℝ → ℝ, IsAlteringDistance ψ →
      ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ψ (a + b) = ψ a + ψ b) := fun hall ↦
  not_isAlteringDistance_add_examplePsi
    (hall examplePsi isAlteringDistance_examplePsi 2 (by norm_num) 2 (by norm_num))

end ConvexityAndProofStepCounterexamples

section DiscontinuousJungckCounterexample

/-- Discontinuous self-map $S : \mathbb{R} \to \mathbb{R}$ defined by $S(0) = 1$ and
$S(x) = x / 2$ for $x \ne 0$. -/
@[nolint defsWithUnderscore]
noncomputable def discontinuousJungckS (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / 2

/-- Unfolding identity for `discontinuousJungckS`. -/
lemma discontinuousJungckS_def :
    discontinuousJungckS = fun x : ℝ ↦ if x = 0 then 1 else x / 2 := by
  rfl

/-- Evaluation formula for `discontinuousJungckS x`. -/
@[simp, grind =]
lemma discontinuousJungckS_apply (x : ℝ) :
    discontinuousJungckS x = if x = 0 then 1 else x / 2 := by
  rfl

/-- Discontinuous self-map $F : \mathbb{R} \to \mathbb{R}$ defined by $F(0) = 1 / 2$ and
$F(x) = x / 4$ for $x \ne 0$. -/
@[nolint defsWithUnderscore]
noncomputable def discontinuousJungckF (x : ℝ) : ℝ :=
  if x = 0 then 1 / 2 else x / 4

/-- Unfolding identity for `discontinuousJungckF`. -/
lemma discontinuousJungckF_def :
    discontinuousJungckF = fun x : ℝ ↦ if x = 0 then 1 / 2 else x / 4 := by
  rfl

/-- Evaluation formula for `discontinuousJungckF x`. -/
@[simp, grind =]
lemma discontinuousJungckF_apply (x : ℝ) :
    discontinuousJungckF x = if x = 0 then 1 / 2 else x / 4 := by
  rfl

/-- Identity $F(x) = S(x) / 2$ for all $x \in \mathbb{R}$. -/
theorem discontinuousJungckF_eq_div_two (x : ℝ) :
    discontinuousJungckF x = discontinuousJungckS x / 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]
    ring

/-- Composition identity $S(S(x)) = F(x)$ for all $x \in \mathbb{R}$. -/
theorem discontinuousJungckS_comp_self (x : ℝ) :
    discontinuousJungckS (discontinuousJungckS x) = discontinuousJungckF x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    simp [hx, hx2]
    ring

/-- The discontinuous operators `discontinuousJungckS` and `discontinuousJungckF` commute. -/
theorem commute_discontinuousJungck :
    Function.Commute discontinuousJungckS discontinuousJungckF := fun x ↦ by
  by_cases hx : x = 0
  · simp [hx]
    norm_num
  · have hx4 : x / 4 ≠ 0 := div_ne_zero hx (by norm_num)
    have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    simp [hx, hx4, hx2]
    ring

/-- The range of `discontinuousJungckS` is $\mathbb{R} \setminus \{0\}$ (non-closed in
$\mathbb{R}$). -/
theorem range_discontinuousJungckS_eq :
    Set.range discontinuousJungckS = {(0 : ℝ)}ᶜ := by
  ext y
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  · intro hy
    refine ⟨2 * y, ?_⟩
    have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
    simp [h2y]

/-- Range inclusion $\mathrm{range}(F) \subseteq \mathrm{range}(S)$ for the discontinuous Jungck
pair. -/
theorem range_discontinuousJungckF_subset :
    Set.range discontinuousJungckF ⊆ Set.range discontinuousJungckS := by
  rintro _ ⟨x, rfl⟩
  exact ⟨discontinuousJungckS x, discontinuousJungckS_comp_self x⟩

/-- `discontinuousJungckS` has no fixed points in $\mathbb{R}$. -/
theorem fixedPoints_discontinuousJungckS :
    fixedPoints discontinuousJungckS = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have heq := hx.eq
  rw [discontinuousJungckS_apply] at heq
  split_ifs at heq with hx0
  · subst hx0; norm_num at heq
  · exact hx0 (by linarith)

/-- `discontinuousJungckF` has no fixed points in $\mathbb{R}$. -/
theorem fixedPoints_discontinuousJungckF :
    fixedPoints discontinuousJungckF = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have heq := hx.eq
  rw [discontinuousJungckF_apply] at heq
  split_ifs at heq with hx0
  · subst hx0; norm_num at heq
  · exact hx0 (by linarith)

/-- On `Set.univ`, the discontinuous Jungck pair `(S, F)` satisfies all four Banach operator pair
clauses simultaneously (clauses (i)–(iii) because `fixedPoints F = ∅` and by commutativity, and
clause (iv) with $k = 1$). -/
theorem isBanachOperatorPairOn_discontinuousJungck_clauses :
    let S' : ↥(Set.univ : Set ℝ) → ↥(Set.univ : Set ℝ) :=
      fun x ↦ ⟨discontinuousJungckS x, Set.mem_univ _⟩
    let F' : ↥(Set.univ : Set ℝ) → ↥(Set.univ : Set ℝ) :=
      fun x ↦ ⟨discontinuousJungckF x, Set.mem_univ _⟩
    (S' '' fixedPoints F' ⊆ fixedPoints F') ∧
      (∀ x ∈ fixedPoints F', F' (S' x) = S' x) ∧
      (∀ x ∈ fixedPoints F', F' (S' x) = S' (F' x)) ∧
      (∃ k ≥ (0 : ℝ), ∀ x : ↥(Set.univ : Set ℝ),
        ‖(S' (F' x) : ℝ) - (F' x : ℝ)‖ ≤ k * ‖(F' x : ℝ) - (x : ℝ)‖) := by
  intro S' F'
  have hfix : fixedPoints F' = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have heq : discontinuousJungckF x = x := congrArg Subtype.val hx.eq
    have hmem : (x : ℝ) ∈ fixedPoints discontinuousJungckF := heq
    rw [fixedPoints_discontinuousJungckF] at hmem
    exact hmem
  refine ⟨by simp [hfix], fun x hx ↦ False.elim (by simp [hfix] at hx),
    fun x hx ↦ False.elim (by simp [hfix] at hx), ⟨1, zero_le_one, fun x ↦ ?_⟩⟩
  dsimp only [S', F']
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx0 : (x : ℝ) = 0
  · simp [hx0]
    norm_num
  · have hx4 : (x : ℝ) / 4 ≠ 0 := div_ne_zero hx0 (by norm_num)
    simp only [discontinuousJungckF_apply, discontinuousJungckS_apply, hx0, hx4, ↓reduceIte]
    have hlhs : |(x : ℝ) / 4 / 2 - (x : ℝ) / 4| = |(x : ℝ)| / 8 := by
      rw [show (x : ℝ) / 4 / 2 - (x : ℝ) / 4 = -(1 / 8 : ℝ) * (x : ℝ) by ring, abs_mul,
        abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      ring
    have hrhs : |(x : ℝ) / 4 - (x : ℝ)| = 3 * |(x : ℝ)| / 4 := by
      rw [show (x : ℝ) / 4 - (x : ℝ) = -(3 / 4 : ℝ) * (x : ℝ) by ring, abs_mul,
        abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      ring
    rw [hlhs, hrhs]
    linarith [abs_nonneg (x : ℝ)]

/-- On `Set.univ`, `(discontinuousJungckS, discontinuousJungckF)` is a Banach operator pair. -/
theorem isBanachOperatorPairOn_discontinuousJungck :
    IsBanachOperatorPairOn (Set.univ : Set ℝ)
      (fun x ↦ ⟨discontinuousJungckS x, Set.mem_univ _⟩)
      (fun x ↦ ⟨discontinuousJungckF x, Set.mem_univ _⟩) :=
  isBanachOperatorPairOn_iff.mpr (Or.inl isBanachOperatorPairOn_discontinuousJungck_clauses.1)

/-- The discontinuous pair `(discontinuousJungckS, discontinuousJungckF)` satisfies the enriched
Jungck-type Hardy–Rogers contraction condition with $\delta = 0$ and
$c = (1 / 2, 0, 0, 0, 0)$ ($\sum_i c_i = 1 / 2 < 1$). -/
theorem isEnrichedJungckHardyRogersContraction_discontinuousJungck :
    IsEnrichedJungckHardyRogersContraction 0 ![1 / 2, 0, 0, 0, 0]
      discontinuousJungckS discontinuousJungckF := by
  have hc0 : ∀ i : Fin 5, 0 ≤ (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hcsum : ∑ i, (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) i < 1 := by
    rw [Fin.sum_univ_five]
    norm_num
  refine isEnrichedJungckHardyRogersContraction_iff.mpr
    ⟨le_rfl, hc0, hcsum, commute_discontinuousJungck, fun u v ↦ ?_⟩
  rw [zero_smul, zero_add, discontinuousJungckF_eq_div_two u, discontinuousJungckF_eq_div_two v,
    show discontinuousJungckS u / 2 - discontinuousJungckS v / 2 =
      (1 / 2 : ℝ) * (discontinuousJungckS u - discontinuousJungckS v) by ring,
    norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- The discontinuous pair `(discontinuousJungckS, discontinuousJungckF)` satisfies the $C$-class
enriched Jungck-type Hardy–Rogers contraction condition with $\delta = 0$, $c = (1, 0, 0, 0, 0)$,
$\psi = \mathrm{id}$, $\varphi(t) = t / 2$, and $G(s, t) = s - t$. -/
theorem isEnrichedJungckHardyRogersCClassContraction_discontinuousJungck :
    IsEnrichedJungckHardyRogersCClassContraction 0 ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) discontinuousJungckS discontinuousJungckF := by
  refine isEnrichedJungckHardyRogersCClassContraction_iff.mpr
    ⟨le_rfl, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
      isAnsariControlPhi_half, isCClassFunction_sub, commute_discontinuousJungck, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(0 : ℝ) • (discontinuousJungckS u - discontinuousJungckS v) +
      (discontinuousJungckF u - discontinuousJungckF v)‖ =
      ‖discontinuousJungckS u - discontinuousJungckS v‖ / 2 := by
    rw [zero_smul, zero_add, discontinuousJungckF_eq_div_two u, discontinuousJungckF_eq_div_two v,
      show discontinuousJungckS u / 2 - discontinuousJungckS v / 2 =
        (1 / 2 : ℝ) * (discontinuousJungckS u - discontinuousJungckS v) by ring,
      norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 *
        ‖discontinuousJungckS u - discontinuousJungckS v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 *
        ‖discontinuousJungckS u - discontinuousJungckF u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 *
        ‖discontinuousJungckS u - discontinuousJungckF v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 *
        ‖discontinuousJungckS v - discontinuousJungckF u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 *
        ‖discontinuousJungckS v - discontinuousJungckF v‖ =
      ‖discontinuousJungckS u - discontinuousJungckS v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith

/-- The discontinuous Jungck pair `(discontinuousJungckS, discontinuousJungckF)` has no common
fixed point in $\mathbb{R}$. -/
theorem not_exists_commonFixedPt_discontinuousJungck :
    ¬ ∃ u : ℝ, Function.IsFixedPt discontinuousJungckS u ∧
      Function.IsFixedPt discontinuousJungckF u := by
  rintro ⟨u, huS, -⟩
  have hmem : u ∈ fixedPoints discontinuousJungckS := huS
  rw [fixedPoints_discontinuousJungckS] at hmem
  exact hmem

end DiscontinuousJungckCounterexample

section AveragedEndpointAndRemark

/-- At the endpoint $c = 0$, the averaged map of the constant function $f(x) = 0$ on the convex
set `Set.univ` satisfies $f_0 = \mathrm{id}$, so $\mathrm{Fix}(f_0) \ne \mathrm{Fix}(f)$. -/
theorem not_fixedPoints_averagedMap_zero :
    fixedPoints (averagedMap (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ))) ≠
      fixedPoints (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro heq
  have h1 : (1 : ℝ) ∈ fixedPoints (averagedMap (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ))) := by
    rw [averagedMap_zero]
    rfl
  rw [heq, Function.mem_fixedPoints_iff] at h1
  norm_num at h1

/-- The first coordinate projection $(s, t) \mapsto s$ is not a $C$-class function, refuting the
remark stating that taking $G = \mathrm{id}$ reduces the $C$-class definitions to the ordinary
enriched definitions. -/
theorem not_isCClassFunction_fst_remark :
    ¬ IsCClassFunction (fun s _ : ℝ ↦ s) :=
  not_isCClassFunction_fst

/-- The zero map on $\mathbb{R}$ is an enriched Hardy–Rogers $C$-class contraction with $\delta = 0$
and asymmetric weights $c = (1/4, 0, 3/4, 0, 0)$ (where paper indices $c_3 = 3/4 \ne 0 = c_4$). -/
theorem isEnrichedHardyRogersCClassContraction_zero_asym :
    IsEnrichedHardyRogersCClassContraction 0 ![1 / 4, 0, 3 / 4, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hc0 : ∀ i : Fin 5, 0 ≤ (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hcsum : ∑ i, (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) i = 1 := by
    rw [Fin.sum_univ_five]
    norm_num
  refine isEnrichedHardyRogersCClassContraction_iff.mpr
    ⟨le_rfl, hc0, hcsum, isAlteringDistance_id, isAnsariControlPhi_half,
      isCClassFunction_sub, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(0 : ℝ) • (u - v) + ((0 : ℝ) - 0)‖ = 0 := by simp
  have hR_nn : 0 ≤ (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) 0 * ‖u - v‖ +
      (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) 1 * ‖u - 0‖ +
      (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) 2 * ‖u - 0‖ +
      (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) 3 * ‖v - 0‖ +
      (![1 / 4, 0, 3 / 4, 0, 0] : Fin 5 → ℝ) 4 * ‖v - 0‖ := by
    norm_num
    positivity
  rw [hlhs]
  linarith

/-- For the asymmetric weight vector $c = (1/4, 0, 3/4, 0, 0)$, one has $c_3 \ne c_4$ (in 1-based
indexing) and $c_1 + c_2 + c_3 \not\le 1 - c_5 - c_3$ ($1 \not\le 1/4$), showing that assuming
$c_3 = c_4$ without loss of generality does not hold across arbitrary contractions. -/
theorem not_c3_eq_c4_reduction_asym :
    let c : Fin 5 → ℝ := ![1 / 4, 0, 3 / 4, 0, 0]
    IsEnrichedHardyRogersCClassContraction 0 c id (fun t ↦ t / 2)
      (fun s t ↦ s - t) (fun _ : ℝ ↦ (0 : ℝ)) ∧
      c 2 ≠ c 3 ∧ ¬ (c 0 + c 1 + c 2 ≤ 1 - c 4 - c 2) := by
  refine ⟨isEnrichedHardyRogersCClassContraction_zero_asym, ?_, ?_⟩ <;> norm_num

end AveragedEndpointAndRemark

section NonconvexClosedRangeJungckCounterexample

/-- Step map $S : \mathbb{R} \to \mathbb{R}$ sending $x < 0$ to $-1$ and $x \ge 0$ to $1$. -/
@[nolint defsWithUnderscore]
noncomputable def nonconvexRangeJungckS (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1

/-- Unfolding identity for `nonconvexRangeJungckS`. -/
lemma nonconvexRangeJungckS_def :
    nonconvexRangeJungckS = fun x : ℝ ↦ if x < 0 then -1 else 1 := by
  rfl

/-- Evaluation formula for `nonconvexRangeJungckS x`. -/
@[simp, grind =]
lemma nonconvexRangeJungckS_apply (x : ℝ) :
    nonconvexRangeJungckS x = if x < 0 then -1 else 1 := by
  rfl

/-- Negated step map $F(x) = -S(x)$ on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def nonconvexRangeJungckF (x : ℝ) : ℝ :=
  -nonconvexRangeJungckS x

/-- Unfolding identity for `nonconvexRangeJungckF`. -/
lemma nonconvexRangeJungckF_def :
    nonconvexRangeJungckF = fun x : ℝ ↦ -nonconvexRangeJungckS x := by
  rfl

/-- Evaluation formula for `nonconvexRangeJungckF x`. -/
@[simp, grind =]
lemma nonconvexRangeJungckF_apply (x : ℝ) :
    nonconvexRangeJungckF x = -nonconvexRangeJungckS x := by
  rfl

/-- The step maps `nonconvexRangeJungckS` and `nonconvexRangeJungckF` commute everywhere on
$\mathbb{R}$. -/
theorem commute_nonconvexRangeJungck :
    Function.Commute nonconvexRangeJungckS nonconvexRangeJungckF := fun x ↦ by
  by_cases hx : x < 0
  · simp [hx]
  · simp [hx]

/-- The range of `nonconvexRangeJungckS` is the two-point set $\{-1, 1\}$. -/
theorem range_nonconvexRangeJungckS_eq :
    Set.range nonconvexRangeJungckS = {(-1 : ℝ), 1} := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x < 0 <;> simp [hx]
  · rintro (rfl | rfl)
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩

/-- The range of `nonconvexRangeJungckS` is closed in $\mathbb{R}$. -/
theorem isClosed_range_nonconvexRangeJungckS :
    IsClosed (Set.range nonconvexRangeJungckS) := by
  rw [range_nonconvexRangeJungckS_eq, Set.insert_eq]
  exact isClosed_singleton.union isClosed_singleton

/-- The range of `nonconvexRangeJungckS` is not convex in $\mathbb{R}$
(since $0 = \frac{1}{2}(-1) + \frac{1}{2}(1) \notin \{-1, 1\}$). -/
theorem not_convex_range_nonconvexRangeJungckS :
    ¬ Convex ℝ (Set.range nonconvexRangeJungckS) := by
  intro hconv
  rw [range_nonconvexRangeJungckS_eq] at hconv
  have hmem := hconv (by simp : (-1 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ))
    (by simp : (1 : ℝ) ∈ ({(-1 : ℝ), 1} : Set ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hmem

/-- Range inclusion $\mathrm{range}(F) \subseteq \mathrm{range}(S)$ for the closed non-convex range
Jungck pair. -/
theorem range_nonconvexRangeJungckF_subset :
    Set.range nonconvexRangeJungckF ⊆ Set.range nonconvexRangeJungckS := by
  rintro _ ⟨x, rfl⟩
  rw [range_nonconvexRangeJungckS_eq]
  by_cases hx : x < 0 <;> simp [hx]

/-- The closed non-convex range pair satisfies the enriched Jungck-type Hardy–Rogers contraction
condition with $\delta = 1$ and $c = (1/2, 0, 0, 0, 0)$. -/
theorem isEnrichedJungckHardyRogersContraction_nonconvexRangeJungck :
    IsEnrichedJungckHardyRogersContraction 1 ![1 / 2, 0, 0, 0, 0]
      nonconvexRangeJungckS nonconvexRangeJungckF := by
  have hc0 : ∀ i : Fin 5, 0 ≤ (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hcsum : ∑ i, (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) i < 1 := by
    rw [Fin.sum_univ_five]
    norm_num
  refine isEnrichedJungckHardyRogersContraction_iff.mpr
    ⟨zero_le_one, hc0, hcsum, commute_nonconvexRangeJungck, fun u v ↦ ?_⟩
  have hlhs : ‖(1 : ℝ) • (nonconvexRangeJungckS u - nonconvexRangeJungckS v) +
      (nonconvexRangeJungckF u - nonconvexRangeJungckF v)‖ = 0 := by
    rw [one_smul, nonconvexRangeJungckF_apply, nonconvexRangeJungckF_apply]
    have hzero : (nonconvexRangeJungckS u - nonconvexRangeJungckS v) +
        (-nonconvexRangeJungckS u - -nonconvexRangeJungckS v) = 0 := by ring
    rw [hzero, norm_zero]
  rw [hlhs]
  norm_num

/-- The closed non-convex range pair satisfies the $C$-class enriched Jungck-type Hardy–Rogers
contraction condition with $\delta = 1$, $c = (1, 0, 0, 0, 0)$, $\psi = \mathrm{id}$,
$\varphi(t) = t / 2$, and $G(s, t) = s - t$. -/
theorem isEnrichedJungckHardyRogersCClassContraction_nonconvexRangeJungck :
    IsEnrichedJungckHardyRogersCClassContraction 1 ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) nonconvexRangeJungckS nonconvexRangeJungckF := by
  refine isEnrichedJungckHardyRogersCClassContraction_iff.mpr
    ⟨zero_le_one, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
      isAnsariControlPhi_half, isCClassFunction_sub, commute_nonconvexRangeJungck, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(1 : ℝ) • (nonconvexRangeJungckS u - nonconvexRangeJungckS v) +
      (nonconvexRangeJungckF u - nonconvexRangeJungckF v)‖ = 0 := by
    rw [one_smul, nonconvexRangeJungckF_apply, nonconvexRangeJungckF_apply]
    have hzero : (nonconvexRangeJungckS u - nonconvexRangeJungckS v) +
        (-nonconvexRangeJungckS u - -nonconvexRangeJungckS v) = 0 := by ring
    rw [hzero, norm_zero]
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 *
        ‖nonconvexRangeJungckS u - nonconvexRangeJungckS v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 *
        ‖nonconvexRangeJungckS u - nonconvexRangeJungckF u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 *
        ‖nonconvexRangeJungckS u - nonconvexRangeJungckF v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 *
        ‖nonconvexRangeJungckS v - nonconvexRangeJungckF u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 *
        ‖nonconvexRangeJungckS v - nonconvexRangeJungckF v‖ =
      ‖nonconvexRangeJungckS u - nonconvexRangeJungckS v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (nonconvexRangeJungckS u - nonconvexRangeJungckS v)]

/-- The closed non-convex range Jungck pair has no common fixed point in $\mathbb{R}$ (indeed `F`
has no fixed points), showing that $\delta = 0 \lor \mathrm{Convex}\ \mathbb{R}\
(\mathrm{Set.range}\ S)$ is required even when $\mathrm{Set.range}\ S$ is closed. -/
theorem not_exists_commonFixedPt_nonconvexRangeJungck :
    ¬ ∃ u : ℝ, Function.IsFixedPt nonconvexRangeJungckS u ∧
      Function.IsFixedPt nonconvexRangeJungckF u := by
  rintro ⟨u, -, huF⟩
  have heq : nonconvexRangeJungckF u = u := huF.eq
  by_cases hu : u < 0
  · simp [hu] at heq
    linarith
  · simp [hu] at heq
    linarith

end NonconvexClosedRangeJungckCounterexample

end Papers.arxiv_2506_17806
