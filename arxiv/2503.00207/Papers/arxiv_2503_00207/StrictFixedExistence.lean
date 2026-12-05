module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Adrian Petrușel,
   "Strict fixed point problem, stability results and retraction displacement condition for
   Picard operators", arXiv:2503.00207, https://arxiv.org/abs/2503.00207. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00207.Defs

/-!
# Sufficient Conditions for Nonemptiness of the Strict Fixed Point Set (Theorems 3.4–3.7)

This module formalizes the first four literature sufficient conditions for nonemptiness of the
strict fixed point set $\mathrm{SFix}(T) \ne \emptyset$ presented at the end of Section 3 of
Cristina Gheorghe and Adrian Petrușel, *"Strict fixed point problem, stability results and
retraction displacement condition for Picard operators"* (`arXiv:2503.00207`, `main.tex`
lines 501–551), together with counterexamples to the unclosed/misquantified transcriptions in
`main.tex` (Theorem 3.8 is formalized in `Papers.arxiv_2503_00207.EspinolaTheorem` and
`Papers.arxiv_2503_00207.EspinolaCounterexample`):

- **Theorem 3.4 (Jachymski 2011, `main.tex` lines 505–514)**:
  `jachymski_strictFixedPoints_nonempty` proves $\mathrm{SFix}(T) \ne \emptyset$ for
  $T : X \to P_{cl}(X)$ on a nonempty complete metric space satisfying $T(T(x)) \subseteq T(x)$
  and $\inf_{y \in T(x)} \mathrm{diam}(T(y)) = 0$ (guarded by `Bornology.IsBounded (T y)`).
  `jachymski_counterexample_without_closedValued` proves on $X = \mathbb{R}$ that
  `jachymskiOpenIntervalMap` satisfies all hypotheses with $P(\mathbb{R})$ in place of
  $P_{cl}(\mathbb{R})$ while $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \emptyset$.
- **Theorem 3.5 (Aubin–Siegel 1980, lower semicontinuous operator, `main.tex` lines 516–526)**:
  `IsMultivaluedLowerSemicontinuous` defines lower semicontinuity of a multivalued operator $T$,
  `IsMultivaluedLowerSemicontinuous.eventually_infDist_lt` establishes its metric form, and
  `aubin_siegel_lsc_operator_strictFixedPoints_nonempty` proves $\mathrm{SFix}(T) \ne \emptyset$
  for any lower semicontinuous $T : X \to P(X)$ on a nonempty complete metric space admitting
  $\psi : X \to \mathbb{R}_+$ with $d(x, y) \le \psi(x) - \psi(y)$ for all $y \in T(x)$.
- **Theorem 3.6 (Aubin–Siegel 1980, lower semicontinuous potential, `main.tex` lines 529–541)**:
  `aubin_siegel_lsc_potential_strictFixedPoints_nonempty` proves $\mathrm{SFix}(T) \ne \emptyset$
  for any $T : X \to P(X)$ on a nonempty complete metric space admitting a lower semicontinuous
  potential $\psi : X \to \mathbb{R}_+$ with $d(x, y) \le \psi(x) - \psi(y)$ for all $y \in T(x)$.
- **Theorem 3.7 (Tiammee–Suantai 2017, `main.tex` lines 542–551)**:
  `tiammee_suantai_counterexample_literal` shows that the literal condition 2) in `main.tex` is
  satisfied by $T(x) = [0, 1]$ on $\mathbb{R}$ with $\mathrm{SFix}(T) = \emptyset$.
  `tiammee_suantai_strictFixedPoints_nonempty` and
  `tiammee_suantai_strictFixedPoints_nonempty_of_forall_dist_le` prove
  $\mathrm{SFix}(T) \ne \emptyset$ under $\forall x \in X,\; \exists y \in T(x),\;
  H(y, T(y)) \le \alpha H(x, T(x))$.

## Main declarations

- `Papers.arxiv_2503_00207.multivaluedSetImage_self_subset_iff`,
  `Papers.arxiv_2503_00207.jachymski_strictFixedPoints_nonempty`,
  `Papers.arxiv_2503_00207.jachymskiOpenIntervalMap`,
  `Papers.arxiv_2503_00207.jachymski_counterexample_without_closedValued`
- `Papers.arxiv_2503_00207.IsMultivaluedLowerSemicontinuous`,
  `Papers.arxiv_2503_00207.isMultivaluedLowerSemicontinuous_def`,
  `Papers.arxiv_2503_00207.isMultivaluedLowerSemicontinuous_iff`,
  `Papers.arxiv_2503_00207.IsMultivaluedLowerSemicontinuous.eventually_infDist_lt`,
  `Papers.arxiv_2503_00207.aubin_siegel_lsc_operator_strictFixedPoints_nonempty`
- `Papers.arxiv_2503_00207.aubin_siegel_lsc_potential_strictFixedPoints_nonempty`
- `Papers.arxiv_2503_00207.tiammee_suantai_counterexample_literal`,
  `Papers.arxiv_2503_00207.tiammee_suantai_strictFixedPoints_nonempty`,
  `Papers.arxiv_2503_00207.tiammee_suantai_strictFixedPoints_nonempty_of_forall_dist_le`
-/

public section

namespace Papers.arxiv_2503_00207

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Topology

/-! ### Theorem 3.4 (Jachymski 2011): Nested Invariant Sets with Vanishing Diameters -/

section Jachymski

/-- The set-inclusion condition $T(T(x)) \subseteq T(x)$ is equivalent to
$\forall y \in T(x),\; T(y) \subseteq T(x)$ (`main.tex` line 508). -/
theorem multivaluedSetImage_self_subset_iff {X : Type*} {T : X → Set X} {x : X} :
    multivaluedSetImage T (T x) ⊆ T x ↔ ∀ y ∈ T x, T y ⊆ T x := by
  simp [multivaluedSetImage_def]

/-- Theorem 3.4 (Jachymski 2011, `main.tex` lines 505–514): Let $(X, d)$ be a nonempty complete
metric space and $T : X \to P_{cl}(X)$ be a nonempty-closed-valued operator such that:
(i) $T(T(x)) \subseteq T(x)$ for each $x \in X$, and
(ii) for each $x \in X$ and each $\varepsilon > 0$ there exists $y \in T(x)$ such that $T(y)$ is
bounded with $\mathrm{diam}(T(y)) < \varepsilon$.
Then $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem jachymski_strictFixedPoints_nonempty {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → Set X} (hT : Metric.IsNonemptyClosedValued T)
    (hinv : ∀ x : X, multivaluedSetImage T (T x) ⊆ T x)
    (hdiam : ∀ x : X, ∀ ε > 0, ∃ y ∈ T x, Bornology.IsBounded (T y) ∧ Metric.diam (T y) < ε) :
    (Function.strictMultivaluedFixedPoints T).Nonempty := by
  classical
  have hinv' : ∀ x : X, ∀ y ∈ T x, T y ⊆ T x :=
    fun x ↦ multivaluedSetImage_self_subset_iff.mp (hinv x)
  have hstep (n : ℕ) (x : X) :
      ∃ y ∈ T x, Bornology.IsBounded (T y) ∧ Metric.diam (T y) < 1 / ((n : ℝ) + 1) :=
    hdiam x (1 / ((n : ℝ) + 1)) (by positivity)
  choose step hstep_mem hstep_bdd hstep_diam using hstep
  let x₀ : X := Classical.arbitrary X
  let u : ℕ → X := fun n ↦ Nat.recOn n x₀ (fun k uk ↦ step k uk)
  have hu_succ (n : ℕ) : u (n + 1) = step n (u n) := rfl
  have hu_mem (n : ℕ) : u (n + 1) ∈ T (u n) := hu_succ n ▸ hstep_mem n (u n)
  have hu_bdd (n : ℕ) : Bornology.IsBounded (T (u (n + 1))) := hu_succ n ▸ hstep_bdd n (u n)
  have hu_diam (n : ℕ) : Metric.diam (T (u (n + 1))) < 1 / ((n : ℝ) + 1) :=
    hu_succ n ▸ hstep_diam n (u n)
  have hT_anti {n m : ℕ} (hnm : n ≤ m) : T (u m) ⊆ T (u n) := by
    induction hnm with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hinv' (u k) (u (k + 1)) (hu_mem k)).trans ih
  have hu_in_T {n m : ℕ} (hnm : n + 1 ≤ m) : u m ∈ T (u n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    simpa [Nat.add_right_comm, Nat.add_assoc] using
      hT_anti (Nat.le_add_right n k) (hu_mem (n + k))
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N + 2, fun _ hm _ hk ↦
      (Metric.dist_le_diam_of_mem (hu_bdd N) (hu_in_T hm) (hu_in_T hk)).trans_lt
        ((hu_diam N).trans hN)⟩
  obtain ⟨x_star, hx_star⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_star_mem (n : ℕ) : x_star ∈ T (u (n + 1)) :=
    (hT.isClosed (u (n + 1))).mem_of_tendsto hx_star
      (eventually_atTop.mpr ⟨n + 2, fun _ hm ↦ hu_in_T hm⟩)
  refine ⟨x_star, Function.mem_strictMultivaluedFixedPoints.mpr ?_⟩
  rcases hT.nonempty x_star with ⟨z₀, hz₀⟩
  have hall (z : X) (hz : z ∈ T x_star) : z = x_star := by
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    have hz_in : z ∈ T (u (n + 1)) := hinv' (u (n + 1)) x_star (hx_star_mem n) hz
    linarith [Metric.dist_le_diam_of_mem (hu_bdd n) hz_in (hx_star_mem n), hu_diam n]
  exact Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hall z hz))
    (singleton_subset_iff.mpr (hall z₀ hz₀ ▸ hz₀))

/-- Open-interval multivalued operator on $\mathbb{R}$ showing that closed-valuedness
($T : X \to P_{cl}(X)$, as in Jachymski 2011) cannot be omitted in Theorem 3.4 (`main.tex`
lines 505–514). -/
noncomputable def jachymskiOpenIntervalMap (x : ℝ) : Set ℝ :=
  if x = 0 then Set.Ioo 0 1 else Set.Ioo 0 (min |x| 1)

private noncomputable def jachymskiRadius (x : ℝ) : ℝ :=
  if x = 0 then 1 else min |x| 1

private lemma jachymskiOpenIntervalMap_eq_Ioo (x : ℝ) :
    jachymskiOpenIntervalMap x = Set.Ioo 0 (jachymskiRadius x) := by
  unfold jachymskiOpenIntervalMap jachymskiRadius; split_ifs <;> rfl

private lemma jachymskiRadius_pos (x : ℝ) : 0 < jachymskiRadius x := by
  unfold jachymskiRadius; split_ifs with hx
  · exact zero_lt_one
  · exact lt_min (abs_pos.mpr hx) zero_lt_one

private lemma jachymskiRadius_le_one (x : ℝ) : jachymskiRadius x ≤ 1 := by
  unfold jachymskiRadius; split_ifs with hx
  · exact le_rfl
  · exact min_le_right |x| 1

private lemma jachymskiOpenIntervalMap_of_mem {x y : ℝ}
    (hy : y ∈ jachymskiOpenIntervalMap x) :
    jachymskiOpenIntervalMap y = Set.Ioo 0 y := by
  rw [jachymskiOpenIntervalMap_eq_Ioo] at hy
  have hy_pos : 0 < y := hy.1
  have hy_le : y ≤ 1 := hy.2.le.trans (jachymskiRadius_le_one x)
  simp [jachymskiOpenIntervalMap, ne_of_gt hy_pos, abs_of_pos hy_pos, min_eq_left hy_le]

/-- Without closed-valuedness, `jachymskiOpenIntervalMap` on the complete metric space
$\mathbb{R}$ satisfies $T : \mathbb{R} \to P(\mathbb{R})$, (i) $T(T(x)) \subseteq T(x)$, and
(ii) $\forall x,\; \forall \varepsilon > 0,\; \exists y \in T(x),\;
\mathrm{diam}(T(y)) < \varepsilon$, yet $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \emptyset$. -/
theorem jachymski_counterexample_without_closedValued :
    IsNonemptyValued jachymskiOpenIntervalMap ∧
    (∀ x : ℝ,
      multivaluedSetImage jachymskiOpenIntervalMap (jachymskiOpenIntervalMap x) ⊆
        jachymskiOpenIntervalMap x) ∧
    (∀ x : ℝ, ∀ ε > 0, ∃ y ∈ jachymskiOpenIntervalMap x,
      Bornology.IsBounded (jachymskiOpenIntervalMap y) ∧
        Metric.diam (jachymskiOpenIntervalMap y) < ε) ∧
    Function.strictMultivaluedFixedPoints jachymskiOpenIntervalMap = ∅ ∧
    Function.multivaluedFixedPoints jachymskiOpenIntervalMap = ∅ := by
  have hfix : Function.multivaluedFixedPoints jachymskiOpenIntervalMap = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [Function.mem_multivaluedFixedPoints] at hx
    have hself := jachymskiOpenIntervalMap_of_mem hx
    rw [hself] at hx
    exact lt_irrefl x hx.2
  refine ⟨isNonemptyValued_iff.mpr fun x ↦ ?_, fun x ↦ ?_, fun x ε hε ↦ ?_,
    eq_empty_of_subset
      (Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints _) hfix, hfix⟩
  · rw [jachymskiOpenIntervalMap_eq_Ioo]; exact nonempty_Ioo.mpr (jachymskiRadius_pos x)
  · rw [multivaluedSetImage_self_subset_iff]
    intro y hy z hz
    rw [jachymskiOpenIntervalMap_of_mem hy] at hz
    rw [jachymskiOpenIntervalMap_eq_Ioo] at hy ⊢
    exact ⟨hz.1, hz.2.trans hy.2⟩
  · let y : ℝ := min (jachymskiRadius x / 2) (ε / 2)
    have hr : 0 < jachymskiRadius x := jachymskiRadius_pos x
    have hy_pos : 0 < y := lt_min (half_pos hr) (half_pos hε)
    have hy_mem : y ∈ jachymskiOpenIntervalMap x := by
      rw [jachymskiOpenIntervalMap_eq_Ioo]
      exact ⟨hy_pos, (min_le_left _ _).trans_lt (half_lt_self hr)⟩
    refine ⟨y, hy_mem, ?_, ?_⟩
    · rw [jachymskiOpenIntervalMap_of_mem hy_mem]; exact Metric.isBounded_Ioo 0 y
    · rw [jachymskiOpenIntervalMap_of_mem hy_mem, Real.diam_Ioo hy_pos.le, sub_zero]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)

end Jachymski

/-! ### Theorem 3.5 (Aubin–Siegel 1980): Lower Semicontinuous Dissipative Multivalued Operators -/

section AubinSiegelLscOperator

/-- A multivalued operator $T : X \to \mathcal{P}(X)$ on a topological space $X$ is *lower
semicontinuous* if for every $x \in X$ and every open set $U \subseteq X$ with
$T(x) \cap U \ne \emptyset$, we have $T(x') \cap U \ne \emptyset$ for all $x'$ in a neighborhood
of $x$ (`main.tex` line 519). -/
def IsMultivaluedLowerSemicontinuous {X : Type*} [TopologicalSpace X] (T : X → Set X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → (T x ∩ U).Nonempty → ∀ᶠ x' in nhds x, (T x' ∩ U).Nonempty

lemma isMultivaluedLowerSemicontinuous_def {X : Type*} [TopologicalSpace X] (T : X → Set X) :
    IsMultivaluedLowerSemicontinuous T =
      (∀ x : X, ∀ U : Set X, IsOpen U → (T x ∩ U).Nonempty →
        ∀ᶠ x' in nhds x, (T x' ∩ U).Nonempty) := by rfl

@[simp]
lemma isMultivaluedLowerSemicontinuous_iff {X : Type*} [TopologicalSpace X] {T : X → Set X} :
    IsMultivaluedLowerSemicontinuous T ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → (T x ∩ U).Nonempty →
        ∀ᶠ x' in nhds x, (T x' ∩ U).Nonempty := by rfl

/-- Metric consequence of multivalued lower semicontinuity: if $T$ is lower semicontinuous and
$y \in T(x)$, then for every $\varepsilon > 0$ we have $D(y, T(x')) < \varepsilon$ for all $x'$ in
a neighborhood of $x$. -/
theorem IsMultivaluedLowerSemicontinuous.eventually_infDist_lt {X : Type*} [PseudoMetricSpace X]
    {T : X → Set X} (hT : IsMultivaluedLowerSemicontinuous T) {x y : X} (hy : y ∈ T x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x' in nhds x, Metric.infDist y (T x') < ε := by
  have hne : (T x ∩ Metric.ball y ε).Nonempty := ⟨y, hy, Metric.mem_ball_self hε⟩
  filter_upwards [hT x (Metric.ball y ε) Metric.isOpen_ball hne] with x' ⟨z, hzT, hzB⟩
  exact (Metric.infDist_le_dist_of_mem hzT).trans_lt (dist_comm y z ▸ Metric.mem_ball.mp hzB)

/-- Theorem 3.5 (Aubin–Siegel 1980, first theorem, `main.tex` lines 516–526): Let $(X, d)$ be a
nonempty complete metric space and $T : X \to P(X)$ be a nonempty-valued lower semicontinuous
multivalued operator. If there exists $\psi : X \to \mathbb{R}_+$ such that
$d(x, y) \le \psi(x) - \psi(y)$ for every $x \in X$ and every $y \in T(x)$, then
$\mathrm{SFix}(T) \ne \emptyset$. -/
theorem aubin_siegel_lsc_operator_strictFixedPoints_nonempty {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → Set X} (hT : IsNonemptyValued T)
    (hlsc : IsMultivaluedLowerSemicontinuous T) {ψ : X → ℝ} (hψ_nonneg : ∀ x : X, 0 ≤ ψ x)
    (hdiss : ∀ x : X, ∀ y ∈ T x, dist x y ≤ ψ x - ψ y) :
    (Function.strictMultivaluedFixedPoints T).Nonempty := by
  classical
  have hbdd (x : X) : BddBelow (ψ '' T x) := ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hψ_nonneg z⟩
  have hstep (n : ℕ) (x : X) :
      ∃ y ∈ T x, ψ y ≤ sInf (ψ '' T x) + (1 / 2 : ℝ) ^ n := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt ((hT.nonempty x).image ψ) (lt_add_of_pos_right (sInf (ψ '' T x)) hpos)
    exact ⟨y, hy, hlt.le⟩
  choose step hstep_mem hstep_le using hstep
  let x₀ : X := Classical.arbitrary X
  let u : ℕ → X := fun n ↦ Nat.recOn n x₀ (fun k uk ↦ step k uk)
  have hu_succ (n : ℕ) : u (n + 1) = step n (u n) := rfl
  have hu_mem (n : ℕ) : u (n + 1) ∈ T (u n) := hu_succ n ▸ hstep_mem n (u n)
  have hu_le (n : ℕ) : ψ (u (n + 1)) ≤ sInf (ψ '' T (u n)) + (1 / 2 : ℝ) ^ n :=
    hu_succ n ▸ hstep_le n (u n)
  have hu_diss (n : ℕ) : dist (u n) (u (n + 1)) ≤ ψ (u n) - ψ (u (n + 1)) :=
    hdiss (u n) (u (n + 1)) (hu_mem n)
  have hdiff_nonneg (n : ℕ) : 0 ≤ ψ (u n) - ψ (u (n + 1)) := dist_nonneg.trans (hu_diss n)
  have hsum_le (N : ℕ) :
      ∑ n ∈ Finset.range N, (ψ (u n) - ψ (u (n + 1))) ≤ ψ (u 0) := by
    have htel : ∑ n ∈ Finset.range N, (ψ (u n) - ψ (u (n + 1))) = ψ (u 0) - ψ (u N) := by
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    linarith [htel, hψ_nonneg (u N)]
  have hsummable_diff : Summable (fun n ↦ ψ (u n) - ψ (u (n + 1))) :=
    summable_of_sum_range_le hdiff_nonneg hsum_le
  have hsummable_dist : Summable (fun n ↦ dist (u n) (u (n + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hu_diss hsummable_diff
  obtain ⟨x_star, hx_star⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (fun _ ↦ le_rfl) hsummable_dist)
  refine ⟨x_star, Function.mem_strictMultivaluedFixedPoints.mpr ?_⟩
  rcases hT.nonempty x_star with ⟨y₀, hy₀⟩
  have hall (y : X) (hy : y ∈ T x_star) : y = x_star := by
    have htend_y : Filter.Tendsto u Filter.atTop (nhds y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hhalf : 0 < ε / 2 := half_pos hε
      have hball_ne : (T x_star ∩ Metric.ball y (ε / 2)).Nonempty :=
        ⟨y, hy, Metric.mem_ball_self hhalf⟩
      have hev_lsc :=
        hx_star.eventually (hlsc x_star (Metric.ball y (ε / 2)) Metric.isOpen_ball hball_ne)
      have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have htend_err :
          Filter.Tendsto (fun n ↦ (ψ (u n) - ψ (u (n + 1))) + (1 / 2 : ℝ) ^ n)
            Filter.atTop (nhds 0) := by
        simpa using hsummable_diff.tendsto_atTop_zero.add hpow
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hev_lsc.and (htend_err.eventually (gt_mem_nhds hhalf)))
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨⟨z, hzT, hzB⟩, herr⟩ := hN n hn
      have hcsInf : sInf (ψ '' T (u n)) ≤ ψ z := csInf_le (hbdd (u n)) (mem_image_of_mem ψ hzT)
      have hdist_uz : dist (u n) z ≤ (ψ (u n) - ψ (u (n + 1))) + (1 / 2 : ℝ) ^ n := by
        linarith [hdiss (u n) z hzT, hu_le n, hcsInf]
      exact (dist_triangle (u n) z y).trans_lt
        ((add_lt_add_of_le_of_lt (hdist_uz.trans_lt herr).le (Metric.mem_ball.mp hzB)).trans_eq
          (add_halves ε))
    exact tendsto_nhds_unique htend_y hx_star
  exact Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hall y hy))
    (singleton_subset_iff.mpr (hall y₀ hy₀ ▸ hy₀))

end AubinSiegelLscOperator

/-! ### Theorem 3.6 (Aubin–Siegel 1980): Lower Semicontinuous Dissipative Potential -/

section AubinSiegelLscPotential

/-- Theorem 3.6 (Aubin–Siegel 1980, second theorem, `main.tex` lines 529–541): Let $(X, d)$ be a
nonempty complete metric space and $T : X \to P(X)$ be a nonempty-valued multivalued operator. If
there exists a lower semicontinuous function $\psi : X \to \mathbb{R}_+$ such that
$d(x, y) \le \psi(x) - \psi(y)$ for every $x \in X$ and every $y \in T(x)$, then
$\mathrm{SFix}(T) \ne \emptyset$. -/
theorem aubin_siegel_lsc_potential_strictFixedPoints_nonempty {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → Set X} (hT : IsNonemptyValued T)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_nonneg : ∀ x : X, 0 ≤ ψ x)
    (hdiss : ∀ x : X, ∀ y ∈ T x, dist x y ≤ ψ x - ψ y) :
    (Function.strictMultivaluedFixedPoints T).Nonempty := by
  have hbdd : BddBelow (range ψ) := ⟨0, forall_mem_range.mpr hψ_nonneg⟩
  obtain ⟨x_star, -, hstrict⟩ :=
    (TauCeti.completeSpace_iff_ekeland.mp ‹CompleteSpace X›) ψ hψ_lsc hbdd 1 one_pos
      (Classical.arbitrary X)
  refine ⟨x_star, Function.mem_strictMultivaluedFixedPoints.mpr ?_⟩
  rcases hT.nonempty x_star with ⟨y₀, hy₀⟩
  have hall (y : X) (hy : y ∈ T x_star) : y = x_star := by
    by_contra hne
    have hlt := hstrict y hne
    have hle := hdiss x_star y hy
    rw [dist_comm] at hle
    linarith
  exact Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hall y hy))
    (singleton_subset_iff.mpr (hall y₀ hy₀ ▸ hy₀))

end AubinSiegelLscPotential

/-! ### Theorem 3.7 (Tiammee–Suantai 2017): Weakly Contractive Multivalued Operators -/

section TiammeeSuantai

/-- Counterexample to the literal transcription of condition 2) in Theorem 3.7 (`main.tex`
lines 542–551): on $X = \mathbb{R}$, the constant operator $T(x) = [0, 1]$ satisfies
$T : \mathbb{R} \to P_b(\mathbb{R})$, condition 1) with $\psi(t) = t$ and $\theta(t) = t / 2$, and
the literal condition 2) ($\forall x, y \in \mathbb{R},\; \forall u \in T(x),\;
\exists v \in T(y),\; d(u, v) \le \frac{1}{2} d(x, y)$, taking $v = u$), yet
$\mathrm{SFix}(T) = \emptyset$. -/
theorem tiammee_suantai_counterexample_literal :
    let T : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
    let ψ : ℝ → ℝ := id
    let θ : ℝ → ℝ := fun t ↦ t / 2
    let α : ℝ := 1 / 2
    IsNonemptyBoundedValued T ∧
    ContinuousOn ψ (Set.Ici 0) ∧ MonotoneOn ψ (Set.Ici 0) ∧
    ContinuousOn θ (Set.Ici 0) ∧ MonotoneOn θ (Set.Ici 0) ∧
    (∀ t ≥ 0, ψ t = 0 ↔ t = 0) ∧ (∀ t ≥ 0, θ t = 0 ↔ t = 0) ∧
    (∀ x y : ℝ, ψ (Metric.hausdorffDist (T x) (T y)) ≤ ψ (dist x y) - θ (dist x y)) ∧
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ x y : ℝ, ∀ u ∈ T x, ∃ v ∈ T y, dist u v ≤ α * dist x y) ∧
    Function.strictMultivaluedFixedPoints T = ∅ := by
  dsimp only
  refine ⟨isNonemptyBoundedValued_iff.mpr fun _ ↦
      ⟨nonempty_Icc.mpr zero_le_one, Metric.isBounded_Icc 0 1⟩,
    continuousOn_id, monotoneOn_id, (continuous_id.div_const 2).continuousOn,
    fun _ _ _ _ hab ↦ div_le_div_of_nonneg_right hab zero_le_two,
    fun _ _ ↦ Iff.rfl, fun _ _ ↦ div_eq_zero_iff.trans (or_iff_left two_ne_zero),
    fun x y ↦ ?_, ⟨by norm_num, by norm_num⟩,
    fun _ _ u hu ↦ ⟨u, hu, by simp [dist_nonneg]⟩, ?_⟩
  · rw [Metric.hausdorffDist_self_zero]; dsimp only [id]; linarith [dist_nonneg (x := x) (y := y)]
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [Function.mem_strictMultivaluedFixedPoints] at hx
    have h0 : (0 : ℝ) ∈ ({x} : Set ℝ) := hx ▸ left_mem_Icc.mpr zero_le_one
    have h1 : (1 : ℝ) ∈ ({x} : Set ℝ) := hx ▸ right_mem_Icc.mpr zero_le_one
    rw [mem_singleton_iff] at h0 h1
    linarith

private lemma tendsto_zero_of_monotoneOn_of_tendsto_comp_zero {ψ : ℝ → ℝ}
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_zero : ∀ t ≥ 0, ψ t = 0 ↔ t = 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (htend : Filter.Tendsto (fun n ↦ ψ (a n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hψ0 : ψ 0 = 0 := (hψ_zero 0 le_rfl).mpr rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hψε_nonneg : 0 ≤ ψ ε := hψ0 ▸ hψ_mono h0_mem hε.le hε.le
  have hψε_ne : ψ ε ≠ 0 := fun h0 ↦ ne_of_gt hε ((hψ_zero ε hε.le).mp h0)
  have hψε_pos : 0 < ψ ε := lt_of_le_of_ne hψε_nonneg hψε_ne.symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hψε_pos))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : a n < ε := by
    by_contra! hge
    linarith [hψ_mono hε.le (ha n) hge, hN n hn]
  simpa [Real.dist_eq, abs_of_nonneg (ha n)] using hlt

/-- Theorem 3.7 (Tiammee–Suantai 2017, repaired statement, `main.tex` lines 542–551): Let $(X, d)$
be a nonempty complete metric space and $T : X \to P_b(X)$ be a nonempty-bounded-valued operator
such that:
1) there exist continuous non-decreasing functions $\psi, \theta : [0, \infty) \to [0, \infty)$
with $\psi(t) = 0 \iff t = 0$ and $\theta(t) = 0 \iff t = 0$ satisfying
$\psi(H(T(x), T(y))) \le \psi(d(x, y)) - \theta(d(x, y))$ for all $x, y \in X$; and
2) there exists $\alpha \in (0, 1)$ such that for every $x \in X$ there exists $y \in T(x)$ with
$H(\{y\}, T(y)) \le \alpha H(\{x\}, T(x))$.
Then $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem tiammee_suantai_strictFixedPoints_nonempty {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → Set X} (hT : IsNonemptyBoundedValued T)
    {ψ θ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_cont : ContinuousOn θ (Set.Ici 0)) (hθ_mono : MonotoneOn θ (Set.Ici 0))
    (hψ_zero : ∀ t ≥ 0, ψ t = 0 ↔ t = 0) (hθ_zero : ∀ t ≥ 0, θ t = 0 ↔ t = 0)
    (hweak : ∀ x y : X, ψ (Metric.hausdorffDist (T x) (T y)) ≤ ψ (dist x y) - θ (dist x y))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hshrink : ∀ x : X, ∃ y ∈ T x,
      Metric.hausdorffDist {y} (T y) ≤ α * Metric.hausdorffDist {x} (T x)) :
    (Function.strictMultivaluedFixedPoints T).Nonempty := by
  classical
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hψ0 : ψ 0 = 0 := (hψ_zero 0 le_rfl).mpr rfl
  have hθ0 : θ 0 = 0 := (hθ_zero 0 le_rfl).mpr rfl
  have hψ_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ψ t := hψ0 ▸ hψ_mono h0_mem ht ht
  have hθ_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ θ t := hθ0 ▸ hθ_mono h0_mem ht ht
  choose next hnext_mem hnext_le using hshrink
  let x₀ : X := Classical.arbitrary X
  let u : ℕ → X := fun n ↦ Nat.recOn n x₀ (fun _ uk ↦ next uk)
  have hu_succ (n : ℕ) : u (n + 1) = next (u n) := rfl
  have hu_mem (n : ℕ) : u (n + 1) ∈ T (u n) := hu_succ n ▸ hnext_mem (u n)
  have hu_H_le (n : ℕ) :
      Metric.hausdorffDist {u n} (T (u n)) ≤
        Metric.hausdorffDist {u 0} (T (u 0)) * α ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hu_succ, pow_succ]
      exact (hnext_le (u k)).trans ((mul_le_mul_of_nonneg_left ih hα.1.le).trans_eq (by ring))
  have hu_dist_le (n : ℕ) :
      dist (u n) (u (n + 1)) ≤ Metric.hausdorffDist {u 0} (T (u 0)) * α ^ n := by
    have hfin : Metric.hausdorffEDist (T (u n)) {u n} ≠ ⊤ := by
      rw [Metric.hausdorffEDist_comm]; exact hT.hausdorffEDist_singleton_ne_top (u n) (u n)
    have hle := dist_le_hausdorffDist_singleton_right (hu_mem n) hfin
    rw [dist_comm, Metric.hausdorffDist_comm] at hle
    exact hle.trans (hu_H_le n)
  obtain ⟨x_star, hx_star⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric α (Metric.hausdorffDist {u 0} (T (u 0))) hα.2 hu_dist_le)
  have htend_H :
      Filter.Tendsto (fun n ↦ Metric.hausdorffDist {u n} (T (u n))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) hu_H_le ?_
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hα.1.le hα.2)
  have hd_within :
      Filter.Tendsto (fun n ↦ dist (u n) x_star) Filter.atTop (nhdsWithin 0 (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_iff_dist_tendsto_zero.mp hx_star) (Eventually.of_forall fun _ ↦ dist_nonneg)
  have htend_ψθ :
      Filter.Tendsto (fun n ↦ ψ (dist (u n) x_star) - θ (dist (u n) x_star))
        Filter.atTop (nhds 0) := by
    have hcont0 := (hψ_cont 0 h0_mem).sub (hθ_cont 0 h0_mem)
    simpa [Function.comp_def, hψ0, hθ0] using hcont0.tendsto.comp hd_within
  have htend_ψH :
      Filter.Tendsto (fun n ↦ ψ (Metric.hausdorffDist (T (u n)) (T x_star)))
        Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ hψ_nonneg _ Metric.hausdorffDist_nonneg)
      (fun n ↦ by linarith [hweak (u n) x_star, hθ_nonneg (dist (u n) x_star) dist_nonneg])
      htend_ψθ
  have htend_HT :
      Filter.Tendsto (fun n ↦ Metric.hausdorffDist (T (u n)) (T x_star))
        Filter.atTop (nhds 0) :=
    tendsto_zero_of_monotoneOn_of_tendsto_comp_zero hψ_mono hψ_zero
      (fun _ ↦ Metric.hausdorffDist_nonneg) htend_ψH
  have hH_star_le (n : ℕ) :
      Metric.hausdorffDist {x_star} (T x_star) ≤
        dist x_star (u n) + Metric.hausdorffDist {u n} (T (u n)) +
          Metric.hausdorffDist (T (u n)) (T x_star) := by
    have hfin1 : Metric.hausdorffEDist ({x_star} : Set X) {u n} ≠ ⊤ := by simp [edist_ne_top]
    have hfin2 := hT.hausdorffEDist_singleton_ne_top (u n) (u n)
    have htr1 := Metric.hausdorffDist_triangle (u := T x_star) hfin1
    have htr2 := Metric.hausdorffDist_triangle (u := T x_star) hfin2
    rw [Metric.hausdorffDist_singleton] at htr1
    linarith
  have htend_rhs :
      Filter.Tendsto
        (fun n ↦ dist x_star (u n) + Metric.hausdorffDist {u n} (T (u n)) +
          Metric.hausdorffDist (T (u n)) (T x_star))
        Filter.atTop (nhds 0) := by
    have hd1 : Filter.Tendsto (fun n ↦ dist x_star (u n)) Filter.atTop (nhds 0) := by
      simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.mp hx_star
    simpa using (hd1.add htend_H).add htend_HT
  have hH_star_zero : Metric.hausdorffDist {x_star} (T x_star) = 0 :=
    le_antisymm (ge_of_tendsto htend_rhs (Eventually.of_forall hH_star_le))
      Metric.hausdorffDist_nonneg
  refine ⟨x_star, Function.mem_strictMultivaluedFixedPoints.mpr ?_⟩
  rcases hT.nonempty x_star with ⟨z₀, hz₀⟩
  have hall (z : X) (hz : z ∈ T x_star) : z = x_star := by
    have hfin : Metric.hausdorffEDist (T x_star) {x_star} ≠ ⊤ := by
      rw [Metric.hausdorffEDist_comm]; exact hT.hausdorffEDist_singleton_ne_top x_star x_star
    have hle := dist_le_hausdorffDist_singleton_right hz hfin
    rw [Metric.hausdorffDist_comm, hH_star_zero] at hle
    exact dist_le_zero.mp hle
  exact Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hall z hz))
    (singleton_subset_iff.mpr (hall z₀ hz₀ ▸ hz₀))

/-- Pointwise variant of Theorem 3.7 (`main.tex` lines 542–551) with condition 2) stated in terms
of point distances $\forall x \in X,\; \exists y \in T(x),\; \forall v \in T(y),\;
d(y, v) \le \alpha H(\{x\}, T(x))$. -/
theorem tiammee_suantai_strictFixedPoints_nonempty_of_forall_dist_le {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {T : X → Set X} (hT : IsNonemptyBoundedValued T)
    {ψ θ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hθ_cont : ContinuousOn θ (Set.Ici 0)) (hθ_mono : MonotoneOn θ (Set.Ici 0))
    (hψ_zero : ∀ t ≥ 0, ψ t = 0 ↔ t = 0) (hθ_zero : ∀ t ≥ 0, θ t = 0 ↔ t = 0)
    (hweak : ∀ x y : X, ψ (Metric.hausdorffDist (T x) (T y)) ≤ ψ (dist x y) - θ (dist x y))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hshrink : ∀ x : X, ∃ y ∈ T x, ∀ v ∈ T y,
      dist y v ≤ α * Metric.hausdorffDist {x} (T x)) :
    (Function.strictMultivaluedFixedPoints T).Nonempty := by
  refine tiammee_suantai_strictFixedPoints_nonempty hT hψ_cont hψ_mono hθ_cont hθ_mono
    hψ_zero hθ_zero hweak hα (fun x ↦ ?_)
  obtain ⟨y, hy, hdist⟩ := hshrink x
  refine ⟨y, hy, ?_⟩
  rw [Metric.hausdorffDist_comm]
  exact hausdorffDist_singleton_right_le_of_forall_dist_le (hT.nonempty y)
    (mul_nonneg hα.1.le Metric.hausdorffDist_nonneg) (fun v hv ↦ dist_comm v y ▸ hdist v hv)

end TiammeeSuantai

end Papers.arxiv_2503_00207
