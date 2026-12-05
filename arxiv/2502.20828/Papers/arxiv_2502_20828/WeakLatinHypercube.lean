module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20828.TorusRowExcess
public import Papers.arxiv_2502_20828.WeightedDiscrepancy

/-!
# Weak Latin Hypercubes and Extreme-Periodic $L_2$-Discrepancy Identities

Indicator-extension bridges connecting weighted $L_2$ discrepancies on the $d$-dimensional
discretized torus $G = \frac{1}{M} \{0, \dots, M-1\}^d$ to the canonical discrepancy energy triple,
combinatorial and functional/permutation formulations of weak $M$-Latin hypercubes, and the exact
excess-based identities relating periodic and extreme $L_2$-discrepancy for weak Latin hypercubes,
their disjoint unions, permutation sets, and the full discretized torus.

## Main declarations

* `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancySq_eq_indicator_subset`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_eq_indicator_subset`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_discretizedTorus_eq`,
  `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancySq_discretizedTorus_eq`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_sub_two_pow_mul_extreme`:
  indicator-extension lemmas and the canonical discrepancy energy triple specialization on $G$.
* `Papers.arxiv_2502_20828.IsWeakLatinHypercube`,
  `Papers.arxiv_2502_20828.weakLHPointSet`,
  `Papers.arxiv_2502_20828.IsWeakLatinHypercubeFun`,
  `Papers.arxiv_2502_20828.weakLHGraph`,
  `Papers.arxiv_2502_20828.weakLHEquivFun`,
  `Papers.arxiv_2502_20828.cyclicWeakLHFn`,
  `Papers.arxiv_2502_20828.cyclicWeakLH`,
  `Papers.arxiv_2502_20828.permSetPoints`,
  `Papers.arxiv_2502_20828.permSetFinset`,
  `Papers.arxiv_2502_20828.permSetEquiv`:
  weak $M$-Latin hypercubes, their unit-cube point sets, functional graph bijection, explicit
  cyclic partition of $\{0, \dots, M-1\}^d$, and $d = 2$ permutation sets.
* `Papers.arxiv_2502_20828.weightedL2Periodic_sub_extreme_of_rowSum`,
  `Papers.arxiv_2502_20828.l2PeriodicDiscrepancySq_eq_weakLH`,
  `Papers.arxiv_2502_20828.l2ExtremeDiscrepancySq_eq_weakLH`,
  `Papers.arxiv_2502_20828.weightedL2Periodic_sub_extreme_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.l2Periodic_sub_extreme_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_ge_lower_poly_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.l2Periodic_sub_four_mul_extreme_permSet`,
  `Papers.arxiv_2502_20828.weightedL2Periodic_sub_extreme_of_union_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.l2Periodic_sub_extreme_of_union_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.weightedL2Periodic_sub_extreme_discretizedTorus`:
  exact periodic-minus-extreme $L_2$-discrepancy identities for constant-row weights, weak Latin
  hypercubes, permutation sets, disjoint unions of weak Latin hypercubes, and the discretized
  torus, plus concrete $d = 3, M = 2$ witnesses.

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`):
  - `\label{def:permutation_set}` (`lines 342-347`): `permSetPoints`, `permSetFinset`,
    `permSetEquiv`.
  - `\label{thm:Lp_Le_permutation}` (`lines 351-356`): `l2Periodic_sub_four_mul_extreme_permSet`.
  - `\label{ex:discrepancy_as_energy}` (`lines 452-466`):
    `weightedL2PeriodicDiscrepancySq_discretizedTorus_eq`,
    `weightedL2ExtremeDiscrepancySq_discretizedTorus_eq`,
    `weightedL2PeriodicDiscrepancySq_sub_two_pow_mul_extreme`.
  - Weak $M$-Latin hypercube definitions (`lines 842-850`): `IsWeakLatinHypercube`,
    `weakLHPointSet`, `IsWeakLatinHypercubeFun`, `weakLHGraph`, `weakLHEquivFun`,
    `isWeakLatinHypercube_iff_rowSum`.
  - `\label{cor:Lp_Le_latin_hypercubes}` (`lines 852-857`):
    `weightedL2Periodic_sub_extreme_of_weakLatinHypercube`,
    `l2Periodic_sub_extreme_of_weakLatinHypercube`.
  - Constant-row-sum remark (`lines 876-878`): `weightedL2Periodic_sub_extreme_of_rowSum`.
  - `\label{cor:Lp_Le_union_latin_hypercubes}` (`lines 882-887`) and full torus (`line 889`):
    `weightedL2Periodic_sub_extreme_of_union_weakLatinHypercube`,
    `l2Periodic_sub_extreme_of_union_weakLatinHypercube`,
    `weightedL2Periodic_sub_extreme_discretizedTorus`.
  - `\eqref{ineq:Lp_first_lower_bound}` (`lines 891-894`):
    `weightedL2PeriodicDiscrepancySq_ge_lower_poly_of_weakLatinHypercube`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

open PaperLib MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators

/-! ### 1. Indicator Extension and Discrepancy as $\mathcal{T}$-Energy -/

private lemma weightedLocalDiscrepancy_indicator_subset {d : ℕ}
    {X G : Finset (Fin d → ℝ)} (hXG : X ⊆ G) (B : Set (Fin d → ℝ)) :
    weightedLocalDiscrepancy X (fun _ ↦ 1) B =
      weightedLocalDiscrepancy G (by classical exact Set.indicator (X : Set (Fin d → ℝ)) 1) B := by
  classical
  have hsum : ∑ z ∈ X, (1 : ℝ) =
      ∑ z ∈ G, Set.indicator (X : Set (Fin d → ℝ)) 1 z := by
    rw [← Finset.sum_subset hXG fun z _ hz ↦ Set.indicator_of_notMem hz _]
    exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
  have hwt : weightedPointWeight X (fun _ ↦ 1) B =
      weightedPointWeight G (Set.indicator (X : Set (Fin d → ℝ)) 1) B := by
    rw [weightedPointWeight_eq_sum_indicator, weightedPointWeight_eq_sum_indicator,
      ← Finset.sum_subset hXG fun z _ hz ↦ by simp [Set.indicator_of_notMem hz]]
    exact Finset.sum_congr rfl fun z hz ↦ by simp [hz]
  rw [weightedLocalDiscrepancy_def, weightedLocalDiscrepancy_def, hwt, hsum]

/-- Extending unit weights from `X` to a superset `G` by zero via `Set.indicator` preserves the
squared weighted $L_2$ extreme discrepancy. -/
theorem weightedL2ExtremeDiscrepancySq_eq_indicator_subset {d : ℕ}
    {X G : Finset (Fin d → ℝ)} (hXG : X ⊆ G) :
    weightedL2ExtremeDiscrepancySq X (fun _ ↦ 1) =
      weightedL2ExtremeDiscrepancySq G
        (by classical exact Set.indicator (X : Set (Fin d → ℝ)) 1) := by
  simp_rw [weightedL2ExtremeDiscrepancySq_def, weightedLocalDiscrepancy_indicator_subset hXG]

/-- Extending unit weights from `X` to a superset `G` by zero via `Set.indicator` preserves the
squared weighted $L_2$ periodic discrepancy. -/
theorem weightedL2PeriodicDiscrepancySq_eq_indicator_subset {d : ℕ}
    {X G : Finset (Fin d → ℝ)} (hXG : X ⊆ G) :
    weightedL2PeriodicDiscrepancySq X (fun _ ↦ 1) =
      weightedL2PeriodicDiscrepancySq G
        (by classical exact Set.indicator (X : Set (Fin d → ℝ)) 1) := by
  simp_rw [weightedL2PeriodicDiscrepancySq_def, weightedLocalDiscrepancy_indicator_subset hXG]

/-- Expresses the squared weighted $L_2$ periodic discrepancy on the discretized torus `G` in
terms of the canonical periodic energy `periodicEnergy discrepancyEtp d M w`. -/
theorem weightedL2PeriodicDiscrepancySq_discretizedTorus_eq {d M : ℕ} (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2PeriodicDiscrepancySq (discretizedTorus d M) w =
      -(∑ x ∈ discretizedTorus d M, w x) ^ 2 / (3 : ℝ) ^ d +
        periodicEnergy discrepancyEtp d M w := by
  have hG : ∀ x ∈ discretizedTorus d M, x ∈ MeasureTheory.unitCube d :=
    fun _ hx ↦ discretizedTorus_subset_unitCube hM hx
  rw [weightedL2PeriodicDiscrepancySq_eq_warnock w hG, periodicEnergy_def, neg_div]
  congr 1

/-- Expresses the squared weighted $L_2$ extreme discrepancy on the discretized torus `G` in
terms of the canonical extreme energy `extremeEnergy discrepancyEtp d M w`. -/
theorem weightedL2ExtremeDiscrepancySq_discretizedTorus_eq {d M : ℕ} (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2ExtremeDiscrepancySq (discretizedTorus d M) w =
      (∑ x ∈ discretizedTorus d M, w x) ^ 2 / (12 : ℝ) ^ d +
        (2 : ℝ) ^ (-(d : ℤ)) * extremeEnergy discrepancyEtp d M w := by
  have hG : ∀ x ∈ discretizedTorus d M, x ∈ MeasureTheory.unitCube d :=
    fun _ hx ↦ discretizedTorus_subset_unitCube hM hx
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [weightedL2ExtremeDiscrepancySq_eq_warnock w hG, extremeEnergy_def]
  have h1 : ∑ x ∈ discretizedTorus d M, w x * eoeVec discrepancyEtp x =
      ∑ x ∈ discretizedTorus d M, w x * ∏ i : Fin d, x i * (1 - x i) := by
    refine Finset.sum_congr rfl fun x hx ↦ congrArg (w x * ·) ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact energyEoe_discrepancyEtp_eq (mem_unitCube.mp (hG x hx) i).1
  have h2 : ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M,
        w x * w y * eteVec discrepancyEtp x y =
      (2 : ℝ) ^ d * ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M,
        w x * w y * ∏ i : Fin d, (min (x i) (y i) - x i * y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hprod : eteVec discrepancyEtp x y =
        (2 : ℝ) ^ d * ∏ i : Fin d, (min (x i) (y i) - x i * y i) := by
      rw [eteVec_apply]
      calc ∏ i : Fin d, energyEte discrepancyEtp (x i) (y i)
          = ∏ i : Fin d, 2 * (min (x i) (y i) - x i * y i) :=
            Finset.prod_congr rfl fun i _ ↦ energyEte_discrepancyEtp_eq
              (mem_unitCube.mp (hG x hx) i).1 (mem_unitCube.mp (hG y hy) i).1
        _ = (2 : ℝ) ^ d * ∏ i : Fin d, (min (x i) (y i) - x i * y i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]; ring
  rw [h1, h2, zpow_neg, zpow_natCast]
  field_simp [h2ne]; ring

/-- Relates $L_2^{\mathrm{per}}(G, w)^2 - 2^d L_2^{\mathrm{extr}}(G, w)^2$ to the canonical excess
$\varepsilon_{\mathcal{T}}(w)$. -/
theorem weightedL2PeriodicDiscrepancySq_sub_two_pow_mul_extreme {d M : ℕ} (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2PeriodicDiscrepancySq (discretizedTorus d M) w -
        (2 : ℝ) ^ d * weightedL2ExtremeDiscrepancySq (discretizedTorus d M) w =
      excessEnergy discrepancyEtp d M w -
        (∑ x ∈ discretizedTorus d M, w x) ^ 2 * (1 / (3 : ℝ) ^ d + 1 / (6 : ℝ) ^ d) := by
  have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have h6ne : (6 : ℝ) ^ d ≠ 0 := by positivity
  have h12 : (12 : ℝ) ^ d = (2 : ℝ) ^ d * (6 : ℝ) ^ d := by
    rw [← mul_pow]; norm_num
  rw [weightedL2PeriodicDiscrepancySq_discretizedTorus_eq hM w,
    weightedL2ExtremeDiscrepancySq_discretizedTorus_eq hM w, excessEnergy_def, h12,
    zpow_neg, zpow_natCast]
  field_simp [h2ne, h6ne]; ring

/-! ### 2. Weak $M$-Latin Hypercubes, Functional Graphs, and Permutation Sets -/

/-- A subset $\mathcal{H} \subseteq \{0, \dots, M-1\}^d$ is a weak $M$-Latin hypercube if
every axis-parallel row of the grid intersects $\mathcal{H}$ in a unique point. -/
def IsWeakLatinHypercube {d M : ℕ} (H : Finset (Fin d → Fin M)) : Prop :=
  ∀ R : TorusRow d M, ∃! t : Fin M, torusRowCoordPoint R t ∈ H

theorem isWeakLatinHypercube_def {d M : ℕ} (H : Finset (Fin d → Fin M)) :
    IsWeakLatinHypercube H ↔ ∀ R : TorusRow d M, ∃! t : Fin M, torusRowCoordPoint R t ∈ H :=
  Iff.rfl

@[simp, grind =] theorem isWeakLatinHypercube_iff {d M : ℕ} (H : Finset (Fin d → Fin M)) :
    IsWeakLatinHypercube H ↔ ∀ R : TorusRow d M, ∃! t : Fin M, torusRowCoordPoint R t ∈ H :=
  Iff.rfl

/-- Unit-cube point set $X(\mathcal{H}) = \frac{1}{M} \mathcal{H} \subseteq [0, 1)^d$
generated by $\mathcal{H} \subseteq \{0, \dots, M-1\}^d$. -/
noncomputable def weakLHPointSet {d M : ℕ} (H : Finset (Fin d → Fin M)) :
    Finset (Fin d → ℝ) := by
  classical exact H.image (torusPoint M)

theorem weakLHPointSet_def {d M : ℕ} [DecidableEq (Fin d → ℝ)]
    (H : Finset (Fin d → Fin M)) :
    weakLHPointSet H = H.image (torusPoint M) := by
  classical
  unfold weakLHPointSet
  convert rfl

@[simp, grind =] theorem mem_weakLHPointSet {d M : ℕ} {H : Finset (Fin d → Fin M)}
    {x : Fin d → ℝ} : x ∈ weakLHPointSet H ↔ ∃ m ∈ H, torusPoint M m = x := by
  classical simp [weakLHPointSet_def]

theorem torusPoint_mem_weakLHPointSet {d M : ℕ} (hM : 1 ≤ M)
    (H : Finset (Fin d → Fin M)) (m : Fin d → Fin M) :
    torusPoint M m ∈ weakLHPointSet H ↔ m ∈ H := by
  rw [mem_weakLHPointSet]
  exact ⟨fun ⟨m', hm', h⟩ ↦ (torusPoint_injective hM h) ▸ hm', fun hm ↦ ⟨m, hm, rfl⟩⟩

/-- For any $\mathcal{H}$, `weakLHPointSet H` is a subset of `discretizedTorus d M`. -/
theorem weakLHPointSet_subset_discretizedTorus {d M : ℕ} (H : Finset (Fin d → Fin M)) :
    weakLHPointSet H ⊆ discretizedTorus d M := by
  intro x hx
  rcases mem_weakLHPointSet.mp hx with ⟨m, _, rfl⟩
  exact mem_discretizedTorus.mpr ⟨m, rfl⟩

/-- For $M \ge 1$, `weakLHPointSet H` lies inside the half-open unit cube $[0, 1)^d$. -/
theorem weakLHPointSet_subset_unitCube {d M : ℕ} (hM : 1 ≤ M) (H : Finset (Fin d → Fin M)) :
    (weakLHPointSet H : Set (Fin d → ℝ)) ⊆ MeasureTheory.unitCube d :=
  (Finset.coe_subset.mpr (weakLHPointSet_subset_discretizedTorus H)).trans
    (discretizedTorus_subset_unitCube hM)

/-- For $M \ge 1$, `weakLHPointSet H` has the same cardinality as `H`. -/
theorem card_weakLHPointSet {d M : ℕ} (hM : 1 ≤ M) (H : Finset (Fin d → Fin M)) :
    (weakLHPointSet H).card = H.card := by
  classical
  rw [weakLHPointSet_def, Finset.card_image_of_injective _ (torusPoint_injective hM)]

private lemma torusRowCoordPoint_torusRowOf_self {d M : ℕ} (k : Fin d) (m : Fin d → Fin M) :
    torusRowCoordPoint (torusRowOf k m) (m k) = m := by
  ext i
  by_cases hi : i = k <;> simp [torusRowCoordPoint_apply, torusRowOf_fst, torusRowOf_snd, hi]

private lemma torusRowOf_rowCoord {d M : ℕ} (k : Fin d) (u : {i : Fin d // i ≠ k} → Fin M)
    (t : Fin M) :
    torusRowOf k (torusRowCoordPoint ⟨k, u⟩ t) = ⟨k, u⟩ := by
  refine Sigma.ext rfl (heq_of_eq (funext fun ⟨i, hi⟩ ↦ ?_))
  simp only [torusRowOf_fst] at hi
  simp [torusRowOf_snd, torusRowCoordPoint_apply, hi]

/-- Every weak $M$-Latin hypercube in dimension $d \ge 1$ has cardinality $M^{d-1}$. -/
theorem IsWeakLatinHypercube.card_eq {d M : ℕ} (hd : 1 ≤ d)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    H.card = M ^ (d - 1) := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e : H ≃ ({i : Fin d // i ≠ k₀} → Fin M) :=
    { toFun := fun p ↦ (torusRowOf k₀ p.1).2
      invFun := fun u ↦
        ⟨torusRowCoordPoint ⟨k₀, u⟩ (hH ⟨k₀, u⟩).choose, (hH ⟨k₀, u⟩).choose_spec.1⟩
      left_inv := fun p ↦ Subtype.ext <| by
        dsimp only
        have hmem : torusRowCoordPoint ⟨k₀, (torusRowOf k₀ p.1).2⟩ (p.1 k₀) ∈ H := by
          have hrow : torusRowCoordPoint ⟨k₀, (torusRowOf k₀ p.1).2⟩ (p.1 k₀) = p.1 := by
            simpa [torusRowOf_def] using torusRowCoordPoint_torusRowOf_self k₀ p.1
          rw [hrow]; exact p.2
        have hchoose := (hH ⟨k₀, (torusRowOf k₀ p.1).2⟩).choose_spec.2 (p.1 k₀) hmem
        rw [← hchoose]
        simpa [torusRowOf_def] using torusRowCoordPoint_torusRowOf_self k₀ p.1
      right_inv := fun u ↦ by
        ext ⟨i, hi⟩
        have hne : i ≠ k₀ := by simpa [torusRowOf_fst] using hi
        simp [torusRowOf_snd, torusRowCoordPoint_apply, hne] }
  rw [← Fintype.card_coe H, Fintype.card_congr e, Fintype.card_fun,
    Fintype.card_subtype_compl (· = k₀)]
  simp

/-- For a weak $M$-Latin hypercube $\mathcal{H}$ and $M \ge 1$, the indicator of
`weakLHPointSet H` has row sum $1$ along every torus row `R`. -/
theorem IsWeakLatinHypercube.rowSum_indicator_eq_one {d M : ℕ}
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) (hM : 1 ≤ M)
    (R : TorusRow d M) :
    ∑ x ∈ torusRowSet R, Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1 x = (1 : ℝ) := by
  classical
  rw [sum_torusRowSet hM R]
  rcases hH R with ⟨t₀, ht₀, huniq⟩
  rw [Finset.sum_eq_single t₀]
  · simp [torusPoint_mem_weakLHPointSet hM, ht₀]
  · intro t _ hne
    have hnot : torusPoint M (torusRowCoordPoint R t) ∉ weakLHPointSet H := by
      rw [torusPoint_mem_weakLHPointSet hM]
      exact fun ht ↦ hne (huniq t ht)
    simp [Set.indicator_of_notMem, hnot]
  · intro hnot
    exact (hnot (Finset.mem_univ t₀)).elim

/-- A subset $\mathcal{H} \subseteq \{0, \dots, M-1\}^d$ is a weak $M$-Latin hypercube if and
only if the indicator of `weakLHPointSet H` has row sum $1$ on every torus row (for $M \ge 1$). -/
theorem isWeakLatinHypercube_iff_rowSum {d M : ℕ} (hM : 1 ≤ M)
    (H : Finset (Fin d → Fin M)) :
    IsWeakLatinHypercube H ↔
      ∀ R : TorusRow d M,
        ∑ x ∈ torusRowSet R,
          Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1 x = (1 : ℝ) := by
  constructor
  · exact fun hH R ↦ hH.rowSum_indicator_eq_one hM R
  · intro hrow R
    classical
    have hsum := hrow R
    rw [sum_torusRowSet hM R] at hsum
    have hcard_one : (Finset.univ.filter fun t : Fin M ↦ torusRowCoordPoint R t ∈ H).card = 1 := by
      have hcast : ((Finset.univ.filter fun t : Fin M ↦ torusRowCoordPoint R t ∈ H).card : ℝ) =
          1 := by
        rw [Finset.card_filter]
        push_cast
        calc (∑ t : Fin M, if torusRowCoordPoint R t ∈ H then (1 : ℝ) else 0)
            = ∑ t : Fin M,
                Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1
                  (torusPoint M (torusRowCoordPoint R t)) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              by_cases ht : torusRowCoordPoint R t ∈ H
              · simp [ht, torusPoint_mem_weakLHPointSet hM]
              · have hnot : torusPoint M (torusRowCoordPoint R t) ∉ weakLHPointSet H := by
                  rwa [torusPoint_mem_weakLHPointSet hM]
                simp [ht, hnot]
          _ = 1 := hsum
      exact Nat.cast_injective (R := ℝ) (by simpa using hcast)
    rcases Finset.card_eq_one.mp hcard_one with ⟨t₀, ht₀⟩
    refine ⟨t₀, ?_, ?_⟩
    · have hmem : t₀ ∈ Finset.univ.filter fun t : Fin M ↦ torusRowCoordPoint R t ∈ H := by
        rw [ht₀]; exact Finset.mem_singleton_self t₀
      exact (Finset.mem_filter.mp hmem).2
    · intro t ht
      have hmem : t ∈ Finset.univ.filter fun t : Fin M ↦ torusRowCoordPoint R t ∈ H :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      rw [ht₀] at hmem
      exact Finset.mem_singleton.mp hmem

/-- Functional characterization of weak $M$-Latin hypercubes: a function
$F : \{0, \dots, M-1\}^{d-1} \to \{0, \dots, M-1\}$ that is bijective in each coordinate when the
remaining $d - 2$ coordinates are held fixed. -/
def IsWeakLatinHypercubeFun {d M : ℕ} (F : (Fin (d - 1) → Fin M) → Fin M) : Prop :=
  ∀ (u : Fin (d - 1) → Fin M) (j : Fin (d - 1)),
    Function.Bijective (fun t : Fin M ↦ F (Function.update u j t))

theorem isWeakLatinHypercubeFun_def {d M : ℕ} (F : (Fin (d - 1) → Fin M) → Fin M) :
    IsWeakLatinHypercubeFun F ↔
      ∀ (u : Fin (d - 1) → Fin M) (j : Fin (d - 1)),
        Function.Bijective (fun t : Fin M ↦ F (Function.update u j t)) :=
  Iff.rfl

@[simp, grind =] theorem isWeakLatinHypercubeFun_iff {d M : ℕ}
    (F : (Fin (d - 1) → Fin M) → Fin M) :
    IsWeakLatinHypercubeFun F ↔
      ∀ (u : Fin (d - 1) → Fin M) (j : Fin (d - 1)),
        Function.Bijective (fun t : Fin M ↦ F (Function.update u j t)) :=
  Iff.rfl

private lemma snoc_cast_apply {d M : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin M) (x : Fin M)
    (i : Fin d) :
    Fin.snoc (α := fun _ ↦ Fin M) u x (i.cast (Nat.sub_add_cancel hd).symm) =
      if hi : i.1 < d - 1 then u ⟨i.1, hi⟩ else x := by
  by_cases hi : i.1 < d - 1
  · have heq : i.cast (Nat.sub_add_cancel hd).symm = (⟨i.1, hi⟩ : Fin (d - 1)).castSucc :=
      Fin.ext rfl
    rw [heq, Fin.snoc_castSucc]; simp [hi]
  · have hge := i.isLt
    have heq : i.cast (Nat.sub_add_cancel hd).symm = Fin.last (d - 1) :=
      Fin.ext (by change i.1 = d - 1; omega)
    rw [heq, Fin.snoc_last]; simp [hi]

private lemma snoc_init_last_cast {d M : ℕ} (hd : 1 ≤ d) (m : Fin d → Fin M) :
    (fun i : Fin d ↦
      Fin.snoc (α := fun _ ↦ Fin M)
        (Fin.init (fun k ↦ m (k.cast (Nat.sub_add_cancel hd))))
        (m ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)))
        (i.cast (Nat.sub_add_cancel hd).symm)) = m := by
  refine funext fun i ↦ ?_
  rw [snoc_cast_apply hd]
  split_ifs with hi
  · rfl
  · have hlt := i.isLt
    exact congrArg m (Fin.ext (by simp; omega))

private lemma init_snoc_cast {d M : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin M) (x : Fin M) :
    Fin.init (fun k : Fin (d - 1 + 1) ↦
      Fin.snoc (α := fun _ ↦ Fin M) u x
        ((k.cast (Nat.sub_add_cancel hd)).cast (Nat.sub_add_cancel hd).symm)) = u := by
  refine funext fun j ↦ ?_
  simp only [Fin.init_def]
  rw [snoc_cast_apply hd]
  simp [j.isLt]

private lemma snoc_last_cast {d M : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin M) (x : Fin M) :
    Fin.snoc (α := fun _ ↦ Fin M) u x
      (((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)).cast
        (Nat.sub_add_cancel hd).symm) = x := by
  rw [snoc_cast_apply hd]; simp

private lemma snoc_cast_injective_fst {d M : ℕ} (hd : 1 ≤ d) (x₁ x₂ : Fin M)
    {u₁ u₂ : Fin (d - 1) → Fin M}
    (h : (fun i : Fin d ↦
        Fin.snoc (α := fun _ ↦ Fin M) u₁ x₁ (i.cast (Nat.sub_add_cancel hd).symm)) =
      fun i : Fin d ↦
        Fin.snoc (α := fun _ ↦ Fin M) u₂ x₂ (i.cast (Nat.sub_add_cancel hd).symm)) :
    u₁ = u₂ := by
  refine funext fun j ↦ ?_
  have hj := congrFun h ⟨j.1, by have := j.isLt; omega⟩
  rw [snoc_cast_apply hd, snoc_cast_apply hd] at hj
  simpa [j.isLt] using hj

/-- Graph $\{(u, F(u)) : u \in (\mathrm{Fin}\,(d-1) \to \mathrm{Fin}\,M)\}$ of a function
$F : (\mathrm{Fin}\,(d-1) \to \mathrm{Fin}\,M) \to \mathrm{Fin}\,M$, embedded in
`Fin d → Fin M` via `Nat.sub_add_cancel hd`. -/
def weakLHGraph {d M : ℕ} (hd : 1 ≤ d) (F : (Fin (d - 1) → Fin M) → Fin M) :
    Finset (Fin d → Fin M) :=
  Finset.univ.image (fun u : Fin (d - 1) → Fin M ↦ fun i : Fin d ↦
    Fin.snoc (α := fun _ ↦ Fin M) u (F u) (i.cast (Nat.sub_add_cancel hd).symm))

theorem weakLHGraph_def {d M : ℕ} (hd : 1 ≤ d) (F : (Fin (d - 1) → Fin M) → Fin M) :
    weakLHGraph hd F = Finset.univ.image (fun u : Fin (d - 1) → Fin M ↦ fun i : Fin d ↦
      Fin.snoc (α := fun _ ↦ Fin M) u (F u) (i.cast (Nat.sub_add_cancel hd).symm)) :=
  rfl

/-- Membership criterion for `weakLHGraph`: $m \in \Gamma(F)$ iff
$m_{d-1} = F(m_0, \dots, m_{d-2})$. -/
theorem mem_weakLHGraph {d M : ℕ} (hd : 1 ≤ d) (F : (Fin (d - 1) → Fin M) → Fin M)
    (m : Fin d → Fin M) :
    m ∈ weakLHGraph hd F ↔
      m ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)) =
        F (Fin.init (fun k ↦ m (k.cast (Nat.sub_add_cancel hd)))) := by
  rw [weakLHGraph_def, Finset.mem_image]
  constructor
  · rintro ⟨u, _, rfl⟩
    dsimp only
    rw [snoc_last_cast hd, init_snoc_cast hd]
  · intro hm
    refine ⟨Fin.init (fun k ↦ m (k.cast (Nat.sub_add_cancel hd))), Finset.mem_univ _, ?_⟩
    rw [← hm]
    exact snoc_init_last_cast hd m

/-- Cardinality of `weakLHGraph hd F` is $M^{d - 1}$. -/
theorem card_weakLHGraph {d M : ℕ} (hd : 1 ≤ d) (F : (Fin (d - 1) → Fin M) → Fin M) :
    (weakLHGraph hd F).card = M ^ (d - 1) := by
  rw [weakLHGraph_def, Finset.card_image_of_injective _ (fun u₁ u₂ h ↦
    snoc_cast_injective_fst hd (F u₁) (F u₂) h)]
  simp

private lemma eq_snoc_of_mem_row_last {d M : ℕ} (hd : 1 ≤ d) (u : Fin (d - 1) → Fin M)
    (t : Fin M) :
    torusRowCoordPoint
        ⟨(Fin.last (d - 1)).cast (Nat.sub_add_cancel hd), fun i ↦ u ⟨i.1, by
          have hi : i.1 ≠ d - 1 := fun h ↦ i.2 (Fin.ext h)
          have hlt := i.1.isLt
          omega⟩⟩ t =
      fun i : Fin d ↦
        Fin.snoc (α := fun _ ↦ Fin M) u t (i.cast (Nat.sub_add_cancel hd).symm) := by
  ext i
  rw [torusRowCoordPoint_apply, snoc_cast_apply hd]
  split_ifs with hi1 hi2
  · have hval := congrArg Fin.val hi1
    change i.1 = d - 1 at hval
    omega
  · subst hi1; rfl
  · rfl
  · have hlt := i.isLt
    exfalso; exact hi1 (Fin.ext (by change i.1 = d - 1; omega))

/-- The graph of `F` is a weak $M$-Latin hypercube whenever `IsWeakLatinHypercubeFun F`. -/
theorem isWeakLatinHypercube_weakLHGraph {d M : ℕ} (hd : 1 ≤ d)
    {F : (Fin (d - 1) → Fin M) → Fin M} (hF : IsWeakLatinHypercubeFun F) :
    IsWeakLatinHypercube (weakLHGraph hd F) := by
  intro R
  let kLast : Fin d := (Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)
  by_cases hk : R.1 = kLast
  · let u : Fin (d - 1) → Fin M := fun j ↦
      R.2 ⟨j.castSucc.cast (Nat.sub_add_cancel hd), fun h ↦ by
        have hval := congrArg Fin.val (h.trans hk)
        have hj := j.isLt
        change j.1 = d - 1 at hval
        omega⟩
    refine ⟨F u, ?_, ?_⟩
    · dsimp only; rw [mem_weakLHGraph]
      have hpoint : torusRowCoordPoint R (F u) = fun i : Fin d ↦
          Fin.snoc (α := fun _ ↦ Fin M) u (F u) (i.cast (Nat.sub_add_cancel hd).symm) := by
        ext i; rw [torusRowCoordPoint_apply, snoc_cast_apply hd]
        split_ifs with hi1 hi2
        · have hval := congrArg Fin.val (hi1.trans hk)
          change i.1 = d - 1 at hval; omega
        · rfl
        · rfl
        · have hne : i.1 ≠ d - 1 := fun h ↦ hi1 (hk.symm ▸ Fin.ext h)
          have hlt := i.isLt
          omega
      rw [hpoint]; dsimp only; rw [snoc_last_cast hd, init_snoc_cast hd]
    · intro t ht
      rw [mem_weakLHGraph] at ht
      have hlast : torusRowCoordPoint R t kLast = t := by
        rw [← hk, torusRowCoordPoint_apply]; simp
      have hinit : Fin.init (fun k ↦ torusRowCoordPoint R t (k.cast (Nat.sub_add_cancel hd))) =
          u := by
        ext j
        simp only [Fin.init_def]
        rw [torusRowCoordPoint_apply]
        have hne : j.castSucc.cast (Nat.sub_add_cancel hd) ≠ R.1 := fun h ↦ by
          have hval := congrArg Fin.val (h.trans hk)
          have hj := j.isLt
          change j.1 = d - 1 at hval
          omega
        simp [hne, u]
      change torusRowCoordPoint R t kLast = _ at ht
      rwa [hlast, hinit] at ht
  · have hk_lt : R.1.1 < d - 1 := by
      have hne : R.1.1 ≠ d - 1 := fun h ↦ hk (Fin.ext h)
      omega
    let j₀ : Fin (d - 1) := ⟨R.1.1, hk_lt⟩
    have hj₀ : j₀.castSucc.cast (Nat.sub_add_cancel hd) = R.1 := Fin.ext rfl
    have hlast_ne : kLast ≠ R.1 := fun h ↦ hk h.symm
    let y : Fin M := R.2 ⟨kLast, hlast_ne⟩
    let u₀ : Fin (d - 1) → Fin M := fun j ↦
      if hj : j = j₀ then y else R.2 ⟨j.castSucc.cast (Nat.sub_add_cancel hd), fun h ↦
        hj (Fin.ext (by simpa using congrArg Fin.val h))⟩
    rcases (hF u₀ j₀).2 y with ⟨t₀, ht₀⟩
    have hinit_fn (t : Fin M) :
        Fin.init (fun k ↦ torusRowCoordPoint R t (k.cast (Nat.sub_add_cancel hd))) =
          Function.update u₀ j₀ t := by
      ext j
      simp only [Fin.init_def]
      rw [torusRowCoordPoint_apply, Function.update_apply]
      by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · have hne : j.castSucc.cast (Nat.sub_add_cancel hd) ≠ R.1 := fun h ↦
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne, hj, u₀]
    have hlast_fn (t : Fin M) : torusRowCoordPoint R t kLast = y := by
      rw [torusRowCoordPoint_apply]; simp [hlast_ne, y]
    refine ⟨t₀, ?_, ?_⟩
    · dsimp only; rw [mem_weakLHGraph]
      change torusRowCoordPoint R t₀ kLast = _
      rw [hlast_fn t₀, hinit_fn t₀]
      exact ht₀.symm
    · intro t ht
      rw [mem_weakLHGraph] at ht
      change torusRowCoordPoint R t kLast = _ at ht
      rw [hlast_fn t, hinit_fn t] at ht
      exact ((hF u₀ j₀).1 (ht₀.trans ht)).symm

/-- Bijection between functional weak $M$-Latin hypercubes and weak $M$-Latin hypercubes in
dimension $d \ge 1$. -/
noncomputable def weakLHEquivFun {d M : ℕ} (hd : 1 ≤ d) :
    {F : (Fin (d - 1) → Fin M) → Fin M // IsWeakLatinHypercubeFun F} ≃
      {H : Finset (Fin d → Fin M) // IsWeakLatinHypercube H} where
  toFun F := ⟨weakLHGraph hd F.1, isWeakLatinHypercube_weakLHGraph hd F.2⟩
  invFun H :=
    ⟨fun u ↦ (H.2 ⟨(Fin.last (d - 1)).cast (Nat.sub_add_cancel hd), fun i ↦ u ⟨i.1, by
        have hi : i.1 ≠ d - 1 := fun h ↦ i.2 (Fin.ext h)
        have hlt := i.1.isLt
        omega⟩⟩).choose, by
      let kLast : Fin d := (Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)
      let rowOf (u : Fin (d - 1) → Fin M) : TorusRow d M :=
        ⟨kLast, fun i ↦ u ⟨i.1, by
          have hi : i.1 ≠ d - 1 := fun h ↦ i.2 (Fin.ext h)
          have hlt := i.1.isLt
          omega⟩⟩
      let F (u : Fin (d - 1) → Fin M) : Fin M := (H.2 (rowOf u)).choose
      have hrow_last (u : Fin (d - 1) → Fin M) (t : Fin M) :
          torusRowCoordPoint (rowOf u) t = fun i : Fin d ↦
            Fin.snoc (α := fun _ ↦ Fin M) u t (i.cast (Nat.sub_add_cancel hd).symm) := by
        refine funext fun i ↦ ?_
        rw [torusRowCoordPoint_apply, snoc_cast_apply hd]
        split_ifs with hi1 hi2
        · have hval := congrArg Fin.val hi1; change i.1 = d - 1 at hval; omega
        · subst hi1; rfl
        · rfl
        · have hlt := i.isLt; exfalso; exact hi1 (Fin.ext (by change i.1 = d - 1; omega))
      have hspec (u : Fin (d - 1) → Fin M) :
          (fun i : Fin d ↦ Fin.snoc (α := fun _ ↦ Fin M) u (F u)
            (i.cast (Nat.sub_add_cancel hd).symm)) ∈ H.1 := by
        have hm := (H.2 (rowOf u)).choose_spec.1
        change torusRowCoordPoint (rowOf u) (F u) ∈ H.1 at hm
        rwa [hrow_last u] at hm
      intro u j
      let R (y : Fin M) : TorusRow d M :=
        ⟨j.castSucc.cast (Nat.sub_add_cancel hd), fun i ↦
          if hi : i.1 = kLast then y else
            u ⟨i.1, by
              have hi1 : i.1 ≠ d - 1 := fun h ↦ hi (Fin.ext h)
              have hlt := i.1.isLt
              omega⟩⟩
      have hrow_j (y t : Fin M) :
          torusRowCoordPoint (R y) t = fun i : Fin d ↦
            Fin.snoc (α := fun _ ↦ Fin M) (Function.update u j t) y
              (i.cast (Nat.sub_add_cancel hd).symm) := by
        refine funext fun i ↦ ?_
        rw [torusRowCoordPoint_apply, snoc_cast_apply hd]
        split_ifs with hi hi1 hi2
        · have hval : (⟨i.1, hi1⟩ : Fin (d - 1)) = j :=
            Fin.ext (by simpa [R] using congrArg Fin.val hi)
          simp [hval]
        · have hval := congrArg Fin.val hi
          change i.1 = j.1 at hval
          have hj := j.isLt
          omega
        · have hjne : (⟨i.1, hi2⟩ : Fin (d - 1)) ≠ j := fun h ↦
            hi (Fin.ext (by simpa [R] using congrArg Fin.val h))
          have hne_kLast : i ≠ kLast := fun h ↦ by
            have hval := congrArg Fin.val h; change i.1 = d - 1 at hval; omega
          change (R y).2 ⟨i, hi⟩ = _
          simp [R, hne_kLast, hjne]
        · have heq_kLast : i = kLast := by
            have hlt := i.isLt
            exact Fin.ext (by change i.1 = d - 1; omega)
          change (R y).2 ⟨i, hi⟩ = y
          simp [R, heq_kLast]
      constructor
      · intro t₁ t₂ ht
        let y := F (Function.update u j t₁)
        have hm₁ : torusRowCoordPoint (R y) t₁ ∈ H.1 := by
          rw [hrow_j y t₁]; exact hspec (Function.update u j t₁)
        have hm₂ : torusRowCoordPoint (R y) t₂ ∈ H.1 := by
          rw [hrow_j y t₂]
          change (fun i ↦ Fin.snoc (α := fun _ ↦ Fin M) (Function.update u j t₂) y
            (i.cast (Nat.sub_add_cancel hd).symm)) ∈ H.1
          change F (Function.update u j t₁) = F (Function.update u j t₂) at ht
          rw [show y = F (Function.update u j t₂) from ht]
          exact hspec (Function.update u j t₂)
        rcases H.2 (R y) with ⟨_, _, huniq⟩
        exact (huniq t₁ hm₁).trans (huniq t₂ hm₂).symm
      · intro y
        rcases H.2 (R y) with ⟨t₀, ht₀, _⟩
        refine ⟨t₀, ?_⟩
        rw [hrow_j y t₀, ← hrow_last (Function.update u j t₀) y] at ht₀
        exact ((H.2 (rowOf (Function.update u j t₀))).choose_spec.2 y ht₀).symm⟩
  left_inv F := Subtype.ext <| funext fun u ↦ by
    let R : TorusRow d M :=
      ⟨(Fin.last (d - 1)).cast (Nat.sub_add_cancel hd), fun i ↦ u ⟨i.1, by
        have hi : i.1 ≠ d - 1 := fun h ↦ i.2 (Fin.ext h)
        have hlt := i.1.isLt
        omega⟩⟩
    have hmem : torusRowCoordPoint R (F.1 u) ∈ weakLHGraph hd F.1 := by
      rw [eq_snoc_of_mem_row_last hd u, mem_weakLHGraph]
      rw [snoc_last_cast hd, init_snoc_cast hd]
    exact ((isWeakLatinHypercube_weakLHGraph hd F.2 R).choose_spec.2 (F.1 u) hmem).symm
  right_inv H := Subtype.ext <| by
    ext m
    rw [mem_weakLHGraph]
    let u := Fin.init (fun k : Fin (d - 1 + 1) ↦ m (k.cast (Nat.sub_add_cancel hd)))
    let kLast : Fin d := (Fin.last (d - 1)).cast (Nat.sub_add_cancel hd)
    let R : TorusRow d M :=
      ⟨kLast, fun i ↦ u ⟨i.1, by
        have hi : i.1 ≠ d - 1 := fun h ↦ i.2 (Fin.ext h)
        have hlt := i.1.isLt
        omega⟩⟩
    change m kLast = (H.2 R).choose ↔ m ∈ H.1
    constructor
    · intro hm
      have hsnoc : m = fun i : Fin d ↦
          Fin.snoc (α := fun _ ↦ Fin M) u (m kLast) (i.cast (Nat.sub_add_cancel hd).symm) :=
        (snoc_init_last_cast hd m).symm
      rw [hsnoc, hm, ← eq_snoc_of_mem_row_last hd u]
      exact (H.2 R).choose_spec.1
    · intro hm
      have hmem : torusRowCoordPoint R (m kLast) ∈ H.1 := by
        rwa [eq_snoc_of_mem_row_last hd u, snoc_init_last_cast hd m]
      exact (H.2 R).choose_spec.2 (m kLast) hmem

theorem weakLHEquivFun_def {d M : ℕ} (hd : 1 ≤ d)
    (F : {F : (Fin (d - 1) → Fin M) → Fin M // IsWeakLatinHypercubeFun F}) :
    (weakLHEquivFun hd F).1 = weakLHGraph hd F.1 := rfl

@[simp] theorem weakLHEquivFun_apply {d M : ℕ} (hd : 1 ≤ d)
    (F : {F : (Fin (d - 1) → Fin M) → Fin M // IsWeakLatinHypercubeFun F}) :
    (weakLHEquivFun hd F : Finset (Fin d → Fin M)) = weakLHGraph hd F.1 := rfl

@[simp] theorem weakLHEquivFun_symm_apply {d M : ℕ} (hd : 1 ≤ d)
    (H : {H : Finset (Fin d → Fin M) // IsWeakLatinHypercube H})
    (u : Fin (d - 1) → Fin M) (t : Fin M) :
    ((weakLHEquivFun hd).symm H).1 u = t ↔
      (fun i : Fin d ↦
        Fin.snoc (α := fun _ ↦ Fin M) u t (i.cast (Nat.sub_add_cancel hd).symm)) ∈ H.1 := by
  let R : TorusRow d M :=
    ⟨(Fin.last (d - 1)).cast (Nat.sub_add_cancel hd), fun i ↦ u ⟨i.1, by
      have hi : i.1 ≠ d - 1 := fun h ↦ i.2 (Fin.ext h)
      have hlt := i.1.isLt
      omega⟩⟩
  change (H.2 R).choose = t ↔ _ ∈ H.1
  constructor
  · intro h
    subst h
    rw [← eq_snoc_of_mem_row_last hd u]
    exact (H.2 R).choose_spec.1
  · intro ht
    rw [← eq_snoc_of_mem_row_last hd u t] at ht
    exact ((H.2 R).choose_spec.2 t ht).symm

/-- Cyclic weak Latin hypercube function
$F_c(u) := \bigl(\sum_i u_i + c\bigr) \bmod M$. -/
def cyclicWeakLHFn {d M : ℕ} (hM : 1 ≤ M) (c : Fin M) (u : Fin (d - 1) → Fin M) : Fin M :=
  ⟨(∑ i : Fin (d - 1), (u i : ℕ) + c.1) % M, Nat.mod_lt _ hM⟩

theorem cyclicWeakLHFn_def {d M : ℕ} (hM : 1 ≤ M) (c : Fin M) :
    cyclicWeakLHFn (d := d) hM c =
      fun u ↦ ⟨(∑ i : Fin (d - 1), (u i : ℕ) + c.1) % M, Nat.mod_lt _ hM⟩ :=
  rfl

@[simp, grind =] theorem cyclicWeakLHFn_apply {d M : ℕ} (hM : 1 ≤ M) (c : Fin M)
    (u : Fin (d - 1) → Fin M) :
    cyclicWeakLHFn hM c u = ⟨(∑ i : Fin (d - 1), (u i : ℕ) + c.1) % M, Nat.mod_lt _ hM⟩ :=
  rfl

/-- Cyclic weak $M$-Latin hypercube $\mathcal{H}_c = \Gamma(F_c)$ in $\{0, \dots, M-1\}^d$. -/
def cyclicWeakLH {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (c : Fin M) :
    Finset (Fin d → Fin M) :=
  weakLHGraph hd (cyclicWeakLHFn hM c)

theorem cyclicWeakLH_def {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (c : Fin M) :
    cyclicWeakLH hd hM c = weakLHGraph hd (cyclicWeakLHFn hM c) :=
  rfl

private lemma finAddConst_bijective {M : ℕ} (hM : 1 ≤ M) (a : ℕ) :
    Function.Bijective (fun t : Fin M ↦ (⟨(t.1 + a) % M, Nat.mod_lt _ hM⟩ : Fin M)) := by
  let inv : Fin M → Fin M := fun y ↦ ⟨(y.1 + (M - a % M)) % M, Nat.mod_lt _ hM⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun t ↦ Fin.ext ?_, fun y ↦ Fin.ext ?_⟩
  · have ht := t.isLt
    change ((t.1 + a) % M + (M - a % M)) % M = t.1
    calc ((t.1 + a) % M + (M - a % M)) % M
        = (t.1 + a + (M - a % M)) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (t.1 + (a / M * M + a % M) + (M - a % M)) % M := by rw [Nat.div_add_mod']
      _ = (t.1 + M + a / M * M) % M := by
          have hrem : a % M < M := Nat.mod_lt _ hM
          congr 1; omega
      _ = (t.1 + M) % M := by rw [Nat.add_mul_mod_self_right]
      _ = t.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hy := y.isLt
    change ((y.1 + (M - a % M)) % M + a) % M = y.1
    calc ((y.1 + (M - a % M)) % M + a) % M
        = (y.1 + (M - a % M) + a) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (y.1 + (M - a % M) + (a / M * M + a % M)) % M := by rw [Nat.div_add_mod']
      _ = (y.1 + M + a / M * M) % M := by
          have hrem : a % M < M := Nat.mod_lt _ hM
          congr 1; omega
      _ = (y.1 + M) % M := by rw [Nat.add_mul_mod_self_right]
      _ = y.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- Every cyclic function `cyclicWeakLHFn hM c` satisfies `IsWeakLatinHypercubeFun`. -/
theorem isWeakLatinHypercubeFun_cyclicWeakLHFn {d M : ℕ} (hM : 1 ≤ M) (c : Fin M) :
    IsWeakLatinHypercubeFun (cyclicWeakLHFn (d := d) hM c) := by
  intro u j
  let a : ℕ := ∑ i ∈ Finset.univ.erase j, (u i : ℕ) + c.1
  have hfun : (fun t : Fin M ↦ cyclicWeakLHFn hM c (Function.update u j t)) =
      fun t : Fin M ↦ ⟨(t.1 + a) % M, Nat.mod_lt _ hM⟩ := by
    ext t
    simp only [cyclicWeakLHFn_apply]
    have hsum : ∑ i : Fin (d - 1), (Function.update u j t i : ℕ) =
        t.1 + ∑ i ∈ Finset.univ.erase j, (u i : ℕ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (Function.update u j t i : ℕ))
        (Finset.mem_univ j), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum, add_assoc]
  rw [hfun]
  exact finAddConst_bijective hM a

/-- Each cyclic hypercube `cyclicWeakLH hd hM c` is a weak $M$-Latin hypercube. -/
theorem isWeakLatinHypercube_cyclicWeakLH {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (c : Fin M) :
    IsWeakLatinHypercube (cyclicWeakLH hd hM c) :=
  isWeakLatinHypercube_weakLHGraph hd (isWeakLatinHypercubeFun_cyclicWeakLHFn hM c)

/-- The cyclic weak $M$-Latin hypercubes `cyclicWeakLH hd hM c` for $c \in \mathrm{Fin}\,M$ are
pairwise disjoint. -/
theorem pairwise_disjoint_cyclicWeakLH {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    Pairwise (Function.onFun Disjoint (cyclicWeakLH (d := d) hd hM)) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [cyclicWeakLH_def, mem_weakLHGraph] at hm₁ hm₂
  have heq : cyclicWeakLHFn hM c₁ (Fin.init fun k ↦ m (k.cast (Nat.sub_add_cancel hd))) =
      cyclicWeakLHFn hM c₂ (Fin.init fun k ↦ m (k.cast (Nat.sub_add_cancel hd))) :=
    hm₁.symm.trans hm₂
  simp only [cyclicWeakLHFn_apply] at heq
  let s : ℕ :=
    ∑ i : Fin (d - 1), ((Fin.init fun k ↦ m (k.cast (Nat.sub_add_cancel hd))) i : ℕ)
  have h1 : (⟨(c₁.1 + s) % M, Nat.mod_lt _ hM⟩ : Fin M) =
      ⟨(c₂.1 + s) % M, Nat.mod_lt _ hM⟩ := by
    apply Fin.ext
    simpa [s, add_comm] using congrArg Fin.val heq
  exact hne ((finAddConst_bijective hM s).1 h1)

/-- The cyclic weak $M$-Latin hypercubes `cyclicWeakLH hd hM c` ($c \in \mathrm{Fin}\,M$)
partition the entire grid $\{0, \dots, M-1\}^d$. -/
theorem biUnion_cyclicWeakLH {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    Finset.univ.biUnion (cyclicWeakLH (d := d) hd hM) = Finset.univ := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  let u : Fin (d - 1) → Fin M := Fin.init (fun k ↦ m (k.cast (Nat.sub_add_cancel hd)))
  let s : ℕ := ∑ i : Fin (d - 1), (u i : ℕ)
  let y : Fin M := m ((Fin.last (d - 1)).cast (Nat.sub_add_cancel hd))
  rcases (finAddConst_bijective hM s).2 y with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [cyclicWeakLH_def, mem_weakLHGraph]
  change y = cyclicWeakLHFn hM c u
  rw [← hc]
  apply Fin.ext
  simp [cyclicWeakLHFn_apply, s, add_comm]

/-- Permutation point configuration
$P_\sigma(m) = \bigl(\frac{m}{N}, \frac{\sigma(m)}{N}\bigr) \in [0, 1)^2$ for
$\sigma \in S_N$. -/
noncomputable def permSetPoints {N : ℕ} (sigma : Equiv.Perm (Fin N)) : Fin N → Fin 2 → ℝ :=
  fun m ↦ torusPoint N ![m, sigma m]

theorem permSetPoints_def {N : ℕ} (sigma : Equiv.Perm (Fin N)) :
    permSetPoints sigma = fun m ↦ torusPoint N ![m, sigma m] :=
  rfl

@[simp, grind =] theorem permSetPoints_apply {N : ℕ} (sigma : Equiv.Perm (Fin N))
    (m : Fin N) : permSetPoints sigma m = torusPoint N ![m, sigma m] :=
  rfl

/-- `permSetPoints sigma` is injective for every permutation $\sigma$. -/
theorem permSetPoints_injective {N : ℕ} (sigma : Equiv.Perm (Fin N)) :
    Function.Injective (permSetPoints sigma) := by
  intro m₁ m₂ h
  have hN : 1 ≤ N := Fin.pos m₁
  have hm := congrFun (torusPoint_injective hN h) 0
  simpa using hm

/-- Every point of `permSetPoints sigma` lies in $[0, 1)^2$. -/
theorem permSetPoints_mem_unitCube {N : ℕ} (sigma : Equiv.Perm (Fin N)) (m : Fin N) :
    permSetPoints sigma m ∈ MeasureTheory.unitCube 2 :=
  torusPoint_mem_unitCube (Fin.pos m) ![m, sigma m]

/-- Combinatorial grid subset $\{(m, \sigma(m)) : m \in \mathrm{Fin}\,N\}$ of a permutation
$\sigma \in S_N$. -/
def permSetFinset {N : ℕ} (sigma : Equiv.Perm (Fin N)) : Finset (Fin 2 → Fin N) :=
  Finset.univ.image (fun m : Fin N ↦ ![m, sigma m])

theorem permSetFinset_def {N : ℕ} (sigma : Equiv.Perm (Fin N)) :
    permSetFinset sigma = Finset.univ.image (fun m : Fin N ↦ ![m, sigma m]) :=
  rfl

@[simp, grind =] theorem mem_permSetFinset {N : ℕ} (sigma : Equiv.Perm (Fin N))
    (x : Fin 2 → Fin N) : x ∈ permSetFinset sigma ↔ x 1 = sigma (x 0) := by
  rw [permSetFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨m, _, rfl⟩; simp
  · intro hx
    refine ⟨x 0, Finset.mem_univ _, ?_⟩
    ext i; fin_cases i <;> simp [hx]

/-- Every permutation grid `permSetFinset sigma` is a 2-dimensional weak $N$-Latin hypercube. -/
theorem isWeakLatinHypercube_permSetFinset {N : ℕ} (sigma : Equiv.Perm (Fin N)) :
    IsWeakLatinHypercube (permSetFinset sigma) := by
  intro R
  rcases R with ⟨k, r⟩
  fin_cases k
  · refine ⟨sigma.symm (r ⟨1, by decide⟩), ?_, ?_⟩
    · dsimp only; rw [mem_permSetFinset]; simp [torusRowCoordPoint_apply]
    · intro t ht
      dsimp only at ht
      rw [mem_permSetFinset] at ht
      simp only [torusRowCoordPoint_apply] at ht
      exact (Equiv.eq_symm_apply sigma).mpr ht.symm
  · refine ⟨sigma (r ⟨0, by decide⟩), ?_, ?_⟩
    · dsimp only; rw [mem_permSetFinset]; simp [torusRowCoordPoint_apply]
    · intro t ht
      dsimp only at ht
      rw [mem_permSetFinset] at ht
      simp only [torusRowCoordPoint_apply] at ht
      exact ht

/-- `weakLHPointSet (permSetFinset sigma)` equals the image of `permSetPoints sigma`. -/
theorem weakLHPointSet_permSetFinset {N : ℕ} [DecidableEq (Fin 2 → ℝ)]
    (sigma : Equiv.Perm (Fin N)) :
    weakLHPointSet (permSetFinset sigma) = Finset.univ.image (permSetPoints sigma) := by
  ext x
  simp only [mem_weakLHPointSet, mem_permSetFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m 0, ?_⟩
    rw [permSetPoints_apply]
    congr 1; ext i; fin_cases i <;> simp [hm]
  · rintro ⟨m, rfl⟩
    exact ⟨![m, sigma m], rfl, rfl⟩

/-- Bijection between permutations $\sigma \in S_N$ and 2-dimensional weak $N$-Latin hypercubes. -/
noncomputable def permSetEquiv (N : ℕ) :
    Equiv.Perm (Fin N) ≃ {H : Finset (Fin 2 → Fin N) // IsWeakLatinHypercube H} where
  toFun sigma := ⟨permSetFinset sigma, isWeakLatinHypercube_permSetFinset sigma⟩
  invFun H :=
    { toFun := fun m ↦ (H.2 ⟨1, fun _ ↦ m⟩).choose
      invFun := fun y ↦ (H.2 ⟨0, fun _ ↦ y⟩).choose
      left_inv := fun m ↦ by
        let y := (H.2 ⟨1, fun _ ↦ m⟩).choose
        have hy : torusRowCoordPoint (d := 2) ⟨1, fun _ ↦ m⟩ y ∈ H.1 :=
          (H.2 ⟨1, fun _ ↦ m⟩).choose_spec.1
        have hrow : torusRowCoordPoint (d := 2) ⟨0, fun _ ↦ y⟩ m =
            torusRowCoordPoint (d := 2) ⟨1, fun _ ↦ m⟩ y := by
          ext i; fin_cases i <;> simp [torusRowCoordPoint_apply]
        rw [← hrow] at hy
        exact ((H.2 ⟨0, fun _ ↦ y⟩).choose_spec.2 m hy).symm
      right_inv := fun y ↦ by
        let m := (H.2 ⟨0, fun _ ↦ y⟩).choose
        have hm : torusRowCoordPoint (d := 2) ⟨0, fun _ ↦ y⟩ m ∈ H.1 :=
          (H.2 ⟨0, fun _ ↦ y⟩).choose_spec.1
        have hrow : torusRowCoordPoint (d := 2) ⟨1, fun _ ↦ m⟩ y =
            torusRowCoordPoint (d := 2) ⟨0, fun _ ↦ y⟩ m := by
          ext i; fin_cases i <;> simp [torusRowCoordPoint_apply]
        rw [← hrow] at hm
        exact ((H.2 ⟨1, fun _ ↦ m⟩).choose_spec.2 y hm).symm }
  left_inv sigma := Equiv.ext fun m ↦ by
    have hmem : torusRowCoordPoint (d := 2) ⟨1, fun _ ↦ m⟩ (sigma m) ∈ permSetFinset sigma := by
      rw [mem_permSetFinset]; simp [torusRowCoordPoint_apply]
    exact ((isWeakLatinHypercube_permSetFinset sigma ⟨1, fun _ ↦ m⟩).choose_spec.2
      (sigma m) hmem).symm
  right_inv H := Subtype.ext <| by
    ext x
    rw [mem_permSetFinset]
    change x 1 = (H.2 ⟨1, fun _ ↦ x 0⟩).choose ↔ x ∈ H.1
    have hx : torusRowCoordPoint (d := 2) ⟨1, fun _ ↦ x 0⟩ (x 1) = x := by
      ext i; fin_cases i <;> simp [torusRowCoordPoint_apply]
    constructor
    · intro h
      rw [← hx, h]
      exact (H.2 ⟨1, fun _ ↦ x 0⟩).choose_spec.1
    · intro h
      rw [← hx] at h
      exact (H.2 ⟨1, fun _ ↦ x 0⟩).choose_spec.2 (x 1) h

theorem permSetEquiv_def (N : ℕ) (sigma : Equiv.Perm (Fin N)) :
    (permSetEquiv N sigma).1 = permSetFinset sigma := rfl

@[simp] theorem permSetEquiv_apply (N : ℕ) (sigma : Equiv.Perm (Fin N)) :
    (permSetEquiv N sigma : Finset (Fin 2 → Fin N)) = permSetFinset sigma := rfl

@[simp] theorem permSetEquiv_symm_apply (N : ℕ)
    (H : {H : Finset (Fin 2 → Fin N) // IsWeakLatinHypercube H}) (m t : Fin N) :
    ((permSetEquiv N).symm H) m = t ↔ ![m, t] ∈ H.1 := by
  have hrow : torusRowCoordPoint (d := 2) ⟨1, fun _ ↦ m⟩ t = ![m, t] := by
    ext i; fin_cases i <;> simp [torusRowCoordPoint_apply]
  change (H.2 ⟨1, fun _ ↦ m⟩).choose = t ↔ ![m, t] ∈ H.1
  constructor
  · intro h; subst h; rw [← hrow]; exact (H.2 ⟨1, fun _ ↦ m⟩).choose_spec.1
  · intro h; rw [← hrow] at h; exact ((H.2 ⟨1, fun _ ↦ m⟩).choose_spec.2 t h).symm

/-! ### 3. Exact Extreme-Periodic Identities for Weak Latin Hypercubes -/

private lemma sum_discretizedTorus_eq_of_rowSum {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) (r : ℝ)
    (hrow : ∀ R : TorusRow d M, ∑ x ∈ torusRowSet R, w x = r) :
    ∑ x ∈ discretizedTorus d M, w x = (M : ℝ) ^ (d - 1) * r := by
  rw [sum_discretizedTorus hM w]
  let k₀ : Fin d := ⟨0, hd⟩
  let e : (Fin d → Fin M) ≃ ({i : Fin d // i ≠ k₀} → Fin M) × Fin M :=
    { toFun := fun m ↦ ((torusRowOf k₀ m).2, m k₀)
      invFun := fun p ↦ torusRowCoordPoint ⟨k₀, p.1⟩ p.2
      left_inv := fun m ↦ by
        simpa [torusRowOf_def] using torusRowCoordPoint_torusRowOf_self k₀ m
      right_inv := fun p ↦ Prod.ext
        (funext fun ⟨i, hi⟩ ↦ by
          have hne : i ≠ k₀ := by simpa [torusRowOf_fst] using hi
          simp [torusRowOf_snd, torusRowCoordPoint_apply, hne])
        (by simp [torusRowCoordPoint_apply]) }
  rw [← Equiv.sum_comp e.symm (fun m ↦ w (torusPoint M m))]
  rw [Fintype.sum_prod_type]
  calc ∑ u : ({i : Fin d // i ≠ k₀} → Fin M),
          ∑ t : Fin M, w (torusPoint M (torusRowCoordPoint ⟨k₀, u⟩ t))
      = ∑ u : ({i : Fin d // i ≠ k₀} → Fin M), ∑ x ∈ torusRowSet ⟨k₀, u⟩, w x := by
        refine Finset.sum_congr rfl fun u _ ↦ (sum_torusRowSet hM ⟨k₀, u⟩ w).symm
    _ = ∑ _u : ({i : Fin d // i ≠ k₀} → Fin M), r :=
        Finset.sum_congr rfl fun u _ ↦ hrow ⟨k₀, u⟩
    _ = (M : ℝ) ^ (d - 1) * r := by
        simp [Fintype.card_subtype_compl (· = k₀)]

/-- Constant-row-sum discrepancy identity: if $w : G \to \mathbb{R}$ has constant sum $r$ along
every torus row, then
$L_2^{\mathrm{per}}(G, w)^2 - 2^d L_2^{\mathrm{extr}}(G, w)^2 =
r^2 \frac{(2M^2 + 1)^d + (M^2 - 1)^d - (1 + 2^d) M^{2d}}{6^d M^2}$. -/
theorem weightedL2Periodic_sub_extreme_of_rowSum {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) (r : ℝ)
    (hrow : ∀ R : TorusRow d M, ∑ x ∈ torusRowSet R, w x = r) :
    weightedL2PeriodicDiscrepancySq (discretizedTorus d M) w -
        (2 : ℝ) ^ d * weightedL2ExtremeDiscrepancySq (discretizedTorus d M) w =
      r ^ 2 * (((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6M : (6 : ℝ) * (M : ℝ) ≠ 0 := by positivity
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  rw [weightedL2PeriodicDiscrepancySq_sub_two_pow_mul_extreme hM w,
    sum_discretizedTorus_eq_of_rowSum hd1 hM w r hrow,
    excessEnergy_eq_constRowWeight_of_rowSum isEnergyTriple_discrepancyEtp hd hM w r hrow,
    excessEnergy_constRowWeight isEnergyTriple_discrepancyEtp hd hM r,
    energyRowSum_discrepancyEtp hM]
  have heta : energyEta discrepancyEtp 0 = 1 / 2 := by
    rw [energyEta_apply, discrepancyEtp_apply]; norm_num
  rw [heta]
  have hdiff : (M : ℝ) * (1 / 2) - (2 * (M : ℝ) ^ 2 + 1) / (6 * (M : ℝ)) =
      ((M : ℝ) ^ 2 - 1) / (6 * (M : ℝ)) := by
    field_simp [hM0]; ring
  rw [hdiff, div_pow, div_pow, mul_pow]
  have hpow1 : (M : ℝ) ^ (d - 2) * (M : ℝ) ^ 2 = (M : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hpow2 : ((M : ℝ) ^ (d - 1)) ^ 2 * (M : ℝ) ^ 2 = (M : ℝ) ^ (2 * d) := by
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hpow3 : (1 / (3 : ℝ) ^ d + 1 / (6 : ℝ) ^ d) = (1 + (2 : ℝ) ^ d) / (6 : ℝ) ^ d := by
    have h6 : (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d := by rw [← mul_pow]; norm_num
    have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
    rw [h6]; field_simp [h3ne]; ring
  rw [hpow3]
  have h1 : (M : ℝ) ^ (d - 2) *
        (((2 * (M : ℝ) ^ 2 + 1) ^ d / ((6 : ℝ) ^ d * (M : ℝ) ^ d)) +
          (((M : ℝ) ^ 2 - 1) ^ d / ((6 : ℝ) ^ d * (M : ℝ) ^ d))) * r ^ 2 =
      r ^ 2 * (((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d) /
        ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) := by
    rw [← hpow1]
    field_simp [h6d, hM0]
  have h2 : ((M : ℝ) ^ (d - 1) * r) ^ 2 * ((1 + (2 : ℝ) ^ d) / (6 : ℝ) ^ d) =
      r ^ 2 * ((1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) := by
    rw [mul_pow, ← hpow2]
    field_simp [h6d, hM0]
  rw [h1, h2]
  ring

/-- Configuration bridge from unweighted injective point sequences `P` whose image is a subset
`X` of `discretizedTorus d M` to the `Set.indicator` weight on `discretizedTorus d M`. -/
theorem l2PeriodicDiscrepancySq_eq_weakLH {d N M : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} {X : Finset (Fin d → ℝ)} (hP : Function.Injective P)
    (hPX : Finset.univ.image P = X) (hXG : X ⊆ discretizedTorus d M) :
    l2PeriodicDiscrepancySq P =
      weightedL2PeriodicDiscrepancySq (discretizedTorus d M)
        (by classical exact Set.indicator (X : Set (Fin d → ℝ)) 1) := by
  rw [← weightedL2PeriodicDiscrepancySq_image_one hP, hPX,
    weightedL2PeriodicDiscrepancySq_eq_indicator_subset hXG]

/-- Extreme-discrepancy counterpart of `l2PeriodicDiscrepancySq_eq_weakLH`. -/
theorem l2ExtremeDiscrepancySq_eq_weakLH {d N M : ℕ} [DecidableEq (Fin d → ℝ)]
    {P : Fin N → Fin d → ℝ} {X : Finset (Fin d → ℝ)} (hP : Function.Injective P)
    (hPX : Finset.univ.image P = X) (hXG : X ⊆ discretizedTorus d M) :
    l2ExtremeDiscrepancySq P =
      weightedL2ExtremeDiscrepancySq (discretizedTorus d M)
        (by classical exact Set.indicator (X : Set (Fin d → ℝ)) 1) := by
  rw [← weightedL2ExtremeDiscrepancySq_image_one hP, hPX,
    weightedL2ExtremeDiscrepancySq_eq_indicator_subset hXG]

/-- Exact extreme-periodic discrepancy identity for a single weak $M$-Latin hypercube (weighted
finset formulation). -/
theorem weightedL2Periodic_sub_extreme_of_weakLatinHypercube {d M : ℕ} (hd : 2 ≤ d)
    (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) -
        (2 : ℝ) ^ d * weightedL2ExtremeDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) =
      ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
  have hXG := weakLHPointSet_subset_discretizedTorus H
  rw [weightedL2PeriodicDiscrepancySq_eq_indicator_subset hXG,
    weightedL2ExtremeDiscrepancySq_eq_indicator_subset hXG,
    weightedL2Periodic_sub_extreme_of_rowSum hd hM _ 1 (hH.rowSum_indicator_eq_one hM)]
  ring

/-- Exact extreme-periodic discrepancy identity for an injective point configuration `P`
enumerating a weak $M$-Latin hypercube. -/
theorem l2Periodic_sub_extreme_of_weakLatinHypercube {d N M : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H)
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P)
    (hPX : Finset.univ.image P = weakLHPointSet H) :
    l2PeriodicDiscrepancySq P - (2 : ℝ) ^ d * l2ExtremeDiscrepancySq P =
      ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
  have hXG := weakLHPointSet_subset_discretizedTorus H
  rw [l2PeriodicDiscrepancySq_eq_weakLH hP hPX hXG,
    l2ExtremeDiscrepancySq_eq_weakLH hP hPX hXG,
    weightedL2Periodic_sub_extreme_of_rowSum hd hM _ 1 (hH.rowSum_indicator_eq_one hM)]
  ring

private lemma pow_succ_sub_ge_mul {a : ℝ} (ha : 0 ≤ a) :
    ∀ k : ℕ, (k : ℝ) * a ^ (k - 1) ≤ (a + 1) ^ k - a ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := pow_succ_sub_ge_mul ha (k + 1)
    have hpow : a ^ (k + 1) ≤ (a + 1) ^ (k + 1) := by
      gcongr; linarith
    have hexpand : (a + 1) ^ (k + 2) - a ^ (k + 2) =
        a * ((a + 1) ^ (k + 1) - a ^ (k + 1)) + (a + 1) ^ (k + 1) := by ring
    rw [hexpand]
    calc ((k + 2 : ℕ) : ℝ) * a ^ (k + 2 - 1)
        = a * (((k + 1 : ℕ) : ℝ) * a ^ (k + 1 - 1)) + a ^ (k + 1) := by
          push_cast; simp [pow_succ]; ring
      _ ≤ a * ((a + 1) ^ (k + 1) - a ^ (k + 1)) + (a + 1) ^ (k + 1) := by
          gcongr

private lemma poly_diff_ge_leading {x : ℝ} (hx : 1 ≤ x) :
    ∀ d : ℕ, 2 ≤ d →
      (d : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) * x ^ (d - 1) ≤
        (2 * x + 1) ^ d + (x - 1) ^ d - (1 + (2 : ℝ) ^ d) * x ^ d
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by
    calc (2 : ℝ) * ((2 : ℝ) ^ (2 - 1) - 1) * x ^ (2 - 1) = 2 * x := by ring
      _ ≤ (2 * x + 1) ^ 2 + (x - 1) ^ 2 - (1 + (2 : ℝ) ^ 2) * x ^ 2 := by linarith
  | d + 3, _ => by
    have hd2 : 2 ≤ d + 2 := by omega
    have ih := poly_diff_ge_leading hx (d + 2) hd2
    have h2x : 0 ≤ 2 * x := by linarith
    have h1 : (d + 2 : ℝ) * (2 * x) ^ (d + 1) ≤ (2 * x + 1) ^ (d + 2) - (2 * x) ^ (d + 2) := by
      simpa using pow_succ_sub_ge_mul h2x (d + 2)
    have h2 : (x - 1) ^ (d + 2) ≤ x ^ (d + 2) := by
      gcongr; linarith
    have h3 : (2 * x) ^ (d + 2) ≤ (2 * x + 1) ^ (d + 2) := by
      gcongr; linarith
    have hrec : (2 * x + 1) ^ (d + 3) + (x - 1) ^ (d + 3) - (1 + (2 : ℝ) ^ (d + 3)) * x ^ (d + 3) =
        x * ((2 * x + 1) ^ (d + 2) + (x - 1) ^ (d + 2) - (1 + (2 : ℝ) ^ (d + 2)) * x ^ (d + 2)) +
          x * ((2 * x + 1) ^ (d + 2) - (2 * x) ^ (d + 2)) +
          ((2 * x + 1) ^ (d + 2) - (x - 1) ^ (d + 2)) := by
      ring
    rw [hrec]
    have hx0 : 0 ≤ x := by linarith
    calc ((d + 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 2) - 1) * x ^ (d + 2)
        = x * ((d + 2 : ℝ) * ((2 : ℝ) ^ (d + 1) - 1) * x ^ (d + 1)) +
            x * ((d + 2 : ℝ) * (2 * x) ^ (d + 1)) + ((2 * x) ^ (d + 2) - x ^ (d + 2)) := by
          rw [mul_pow, mul_pow]
          push_cast; simp only [pow_succ]; ring
      _ ≤ x * ((2 * x + 1) ^ (d + 2) + (x - 1) ^ (d + 2) - (1 + (2 : ℝ) ^ (d + 2)) * x ^ (d + 2)) +
            x * ((2 * x + 1) ^ (d + 2) - (2 * x) ^ (d + 2)) +
            ((2 * x + 1) ^ (d + 2) - (x - 1) ^ (d + 2)) := by
          gcongr
          simpa using ih

/-- Polynomial lower bound on $L_2^{\mathrm{per}}(X)^2$ for any weak $M$-Latin hypercube
($d \ge 2$, $M \ge 1$), obtained from $L_2^{\mathrm{extr}}(X)^2 \ge 0$ and dropping the nonnegative
lower-order terms in $(2M^2 + 1)^d + (M^2 - 1)^d - (1 + 2^d)M^{2d}$. -/
theorem weightedL2PeriodicDiscrepancySq_ge_lower_poly_of_weakLatinHypercube {d M : ℕ}
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    (d : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) / (6 : ℝ) ^ d * (M : ℝ) ^ (2 * d - 4) ≤
      weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
  have hid := weightedL2Periodic_sub_extreme_of_weakLatinHypercube hd hM hH
  have hnonneg : 0 ≤ weightedL2ExtremeDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
    rw [weightedL2ExtremeDiscrepancySq_def]
    have huc : MeasurableSet (PaperLib.MeasureTheory.unitCube d) := by
      rw [PaperLib.MeasureTheory.unitCube_def]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    exact MeasureTheory.setIntegral_nonneg huc fun _ _ ↦
      MeasureTheory.setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
        fun _ _ ↦ sq_nonneg _
  have hge_exact :
      ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
          (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) ≤
        weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d) hnonneg]
  have hx : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    nlinarith
  have hpoly := poly_diff_ge_leading hx d hd
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  have hden : (0 : ℝ) < (6 : ℝ) ^ d * (M : ℝ) ^ 2 := by positivity
  have hpow1 : ((M : ℝ) ^ 2) ^ (d - 1) = (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hpow2 : ((M : ℝ) ^ 2) ^ d = (M : ℝ) ^ (2 * d) := by
    rw [← pow_mul, mul_comm]
  rw [hpow2] at hpoly
  have hlead : (d : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) / (6 : ℝ) ^ d * (M : ℝ) ^ (2 * d - 4) ≤
      ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
    rw [le_div_iff₀ hden]
    calc (d : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) / (6 : ℝ) ^ d * (M : ℝ) ^ (2 * d - 4) *
            ((6 : ℝ) ^ d * (M : ℝ) ^ 2)
        = (d : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) * ((M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2) := by
          field_simp [h6d]
      _ = (d : ℝ) * ((2 : ℝ) ^ (d - 1) - 1) * ((M : ℝ) ^ 2) ^ (d - 1) := by rw [hpow1]
      _ ≤ (2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
            (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d) := hpoly
  exact hlead.trans hge_exact

/-- Exact periodic-minus-extreme $L_2$-discrepancy identity for 2-dimensional permutation sets:
$L_2^{\mathrm{per}}(P_\sigma)^2 - 4 L_2^{\mathrm{extr}}(P_\sigma)^2 = \frac{N^2 + 1}{18 N^2}$. -/
theorem l2Periodic_sub_four_mul_extreme_permSet {N : ℕ} (hN : 1 ≤ N)
    (sigma : Equiv.Perm (Fin N)) :
    l2PeriodicDiscrepancySq (permSetPoints sigma) -
        4 * l2ExtremeDiscrepancySq (permSetPoints sigma) =
      ((N : ℝ) ^ 2 + 1) / (18 * (N : ℝ) ^ 2) := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := l2Periodic_sub_extreme_of_weakLatinHypercube (d := 2) (le_refl 2) hN
    (isWeakLatinHypercube_permSetFinset sigma) (permSetPoints_injective sigma)
    (weakLHPointSet_permSetFinset sigma).symm
  norm_num at h
  rw [h]
  field_simp [hN0]; ring

private lemma rowSum_indicator_biUnion_weakLH {d M r : ℕ} (hM : 1 ≤ M)
    {Hs : Fin r → Finset (Fin d → Fin M)} (hHs : ∀ i, IsWeakLatinHypercube (Hs i))
    (hdisj : Pairwise (Function.onFun Disjoint Hs)) (R : TorusRow d M) :
    ∑ x ∈ torusRowSet R,
        Set.indicator (weakLHPointSet (Finset.univ.biUnion Hs) : Set (Fin d → ℝ)) 1 x =
      (r : ℝ) := by
  classical
  rw [sum_torusRowSet hM R]
  have hind : ∀ t : Fin M,
      Set.indicator (weakLHPointSet (Finset.univ.biUnion Hs) : Set (Fin d → ℝ))
          (1 : (Fin d → ℝ) → ℝ) (torusPoint M (torusRowCoordPoint R t)) =
        ∑ i : Fin r, Set.indicator (weakLHPointSet (Hs i) : Set (Fin d → ℝ))
          (1 : (Fin d → ℝ) → ℝ) (torusPoint M (torusRowCoordPoint R t)) := by
    intro t
    by_cases ht : torusRowCoordPoint R t ∈ Finset.univ.biUnion Hs
    · have hmem : torusPoint M (torusRowCoordPoint R t) ∈
          weakLHPointSet (Finset.univ.biUnion Hs) :=
        (torusPoint_mem_weakLHPointSet hM _ _).mpr ht
      rw [Set.indicator_of_mem hmem]
      rcases Finset.mem_biUnion.mp ht with ⟨i₀, _, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [torusPoint_mem_weakLHPointSet hM, hi₀]
      · intro i _ hne
        have hnot_mem : torusRowCoordPoint R t ∉ Hs i :=
          Finset.disjoint_left.mp (hdisj hne.symm) hi₀
        have hnot : torusPoint M (torusRowCoordPoint R t) ∉ weakLHPointSet (Hs i) := by
          rwa [torusPoint_mem_weakLHPointSet hM]
        simp [Set.indicator_of_notMem, hnot]
      · intro hnot
        exact (hnot (Finset.mem_univ i₀)).elim
    · have hnot : torusPoint M (torusRowCoordPoint R t) ∉
          weakLHPointSet (Finset.univ.biUnion Hs) := by
        rwa [torusPoint_mem_weakLHPointSet hM]
      rw [Set.indicator_of_notMem (by simpa using hnot), Finset.sum_eq_zero]
      intro i _
      have hnot_i : torusPoint M (torusRowCoordPoint R t) ∉ weakLHPointSet (Hs i) := by
        rw [torusPoint_mem_weakLHPointSet hM]
        intro hi
        exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
      exact Set.indicator_of_notMem (by simpa using hnot_i) _
  simp_rw [hind]
  rw [Finset.sum_comm]
  calc ∑ i : Fin r, ∑ t : Fin M,
          Set.indicator (weakLHPointSet (Hs i) : Set (Fin d → ℝ)) (1 : (Fin d → ℝ) → ℝ)
            (torusPoint M (torusRowCoordPoint R t))
      = ∑ i : Fin r, ∑ x ∈ torusRowSet R,
          Set.indicator (weakLHPointSet (Hs i) : Set (Fin d → ℝ)) (1 : (Fin d → ℝ) → ℝ) x :=
        Finset.sum_congr rfl fun i _ ↦ (sum_torusRowSet hM R _).symm
    _ = ∑ _i : Fin r, (1 : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ (hHs i).rowSum_indicator_eq_one hM R
    _ = (r : ℝ) := by simp

/-- Exact extreme-periodic discrepancy identity for the union of $r$ pairwise disjoint weak
$M$-Latin hypercubes (weighted finset formulation). -/
theorem weightedL2Periodic_sub_extreme_of_union_weakLatinHypercube {d M r : ℕ} (hd : 2 ≤ d)
    (hM : 1 ≤ M) {Hs : Fin r → Finset (Fin d → Fin M)}
    (hHs : ∀ i, IsWeakLatinHypercube (Hs i))
    (hdisj : Pairwise (Function.onFun Disjoint Hs)) :
    weightedL2PeriodicDiscrepancySq (weakLHPointSet (Finset.univ.biUnion Hs)) (fun _ ↦ 1) -
        (2 : ℝ) ^ d *
          weightedL2ExtremeDiscrepancySq (weakLHPointSet (Finset.univ.biUnion Hs)) (fun _ ↦ 1) =
      (r : ℝ) ^ 2 * (((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) := by
  have hXG := weakLHPointSet_subset_discretizedTorus (Finset.univ.biUnion Hs)
  rw [weightedL2PeriodicDiscrepancySq_eq_indicator_subset hXG,
    weightedL2ExtremeDiscrepancySq_eq_indicator_subset hXG]
  exact weightedL2Periodic_sub_extreme_of_rowSum hd hM _ (r : ℝ)
    (rowSum_indicator_biUnion_weakLH hM hHs hdisj)

/-- Exact extreme-periodic discrepancy identity for an injective point configuration `P`
enumerating the union of $r$ pairwise disjoint weak $M$-Latin hypercubes. -/
theorem l2Periodic_sub_extreme_of_union_weakLatinHypercube {d N M r : ℕ}
    [DecidableEq (Fin d → ℝ)] (hd : 2 ≤ d) (hM : 1 ≤ M)
    {Hs : Fin r → Finset (Fin d → Fin M)} (hHs : ∀ i, IsWeakLatinHypercube (Hs i))
    (hdisj : Pairwise (Function.onFun Disjoint Hs)) {P : Fin N → Fin d → ℝ}
    (hP : Function.Injective P)
    (hPX : Finset.univ.image P = weakLHPointSet (Finset.univ.biUnion Hs)) :
    l2PeriodicDiscrepancySq P - (2 : ℝ) ^ d * l2ExtremeDiscrepancySq P =
      (r : ℝ) ^ 2 * (((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2)) := by
  have hXG := weakLHPointSet_subset_discretizedTorus (Finset.univ.biUnion Hs)
  rw [l2PeriodicDiscrepancySq_eq_weakLH hP hPX hXG,
    l2ExtremeDiscrepancySq_eq_weakLH hP hPX hXG]
  exact weightedL2Periodic_sub_extreme_of_rowSum hd hM _ (r : ℝ)
    (rowSum_indicator_biUnion_weakLH hM hHs hdisj)

/-- Full discretized-torus extreme-periodic discrepancy identity ($r = M$ specialization):
$L_2^{\mathrm{per}}(G)^2 - 2^d L_2^{\mathrm{extr}}(G)^2 =
\frac{(2M^2 + 1)^d + (M^2 - 1)^d - (1 + 2^d) M^{2d}}{6^d}$. -/
theorem weightedL2Periodic_sub_extreme_discretizedTorus {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) :
    weightedL2PeriodicDiscrepancySq (discretizedTorus d M) (fun _ ↦ 1) -
        (2 : ℝ) ^ d * weightedL2ExtremeDiscrepancySq (discretizedTorus d M) (fun _ ↦ 1) =
      ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
        (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / (6 : ℝ) ^ d := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
  have hfull : weakLHPointSet (Finset.univ.biUnion (cyclicWeakLH (d := d) hd1 hM)) =
      discretizedTorus d M := by
    rw [biUnion_cyclicWeakLH hd1 hM]
    ext x
    simp [mem_discretizedTorus]
  have h := weightedL2Periodic_sub_extreme_of_union_weakLatinHypercube hd hM
    (isWeakLatinHypercube_cyclicWeakLH hd1 hM) (pairwise_disjoint_cyclicWeakLH hd1 hM)
  rw [hfull] at h
  rw [h]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [hM0, h6d]

/-! ### 4. Concrete Non-Vacuity Witnesses (`d = 3, M = 2`) -/

/-- Concrete cyclic weak $2$-Latin hypercubes in dimension $3$ (`c = 0` and `c = 1`) satisfy
`IsWeakLatinHypercube`, have cardinality $4$, and are disjoint. -/
theorem cyclicWeakLH_three_two_spec :
    IsWeakLatinHypercube (cyclicWeakLH (d := 3) (by decide) (by decide) (0 : Fin 2)) ∧
      IsWeakLatinHypercube (cyclicWeakLH (d := 3) (by decide) (by decide) (1 : Fin 2)) ∧
      (cyclicWeakLH (d := 3) (by decide) (by decide) (0 : Fin 2)).card = 4 ∧
      (cyclicWeakLH (d := 3) (by decide) (by decide) (1 : Fin 2)).card = 4 ∧
      Disjoint (cyclicWeakLH (d := 3) (by decide) (by decide) (0 : Fin 2))
        (cyclicWeakLH (d := 3) (by decide) (by decide) (1 : Fin 2)) :=
  ⟨isWeakLatinHypercube_cyclicWeakLH (by decide) (by decide) 0,
    isWeakLatinHypercube_cyclicWeakLH (by decide) (by decide) 1,
    by simpa [cyclicWeakLH_def] using card_weakLHGraph (d := 3) (M := 2) (by decide) _,
    by simpa [cyclicWeakLH_def] using card_weakLHGraph (d := 3) (M := 2) (by decide) _,
    pairwise_disjoint_cyclicWeakLH (d := 3) (by decide) (by decide) (by decide : (0 : Fin 2) ≠ 1)⟩

/-- Concrete evaluation at $d = 3, M = 2$ for the cyclic weak $2$-Latin hypercubes `c = 0`
and `c = 1`: $L_2^{\mathrm{per}}(X)^2 - 8 L_2^{\mathrm{extr}}(X)^2 = \frac{5}{24}$ and
$L_2^{\mathrm{per}}(X)^2 \ge \frac{1}{6}$. -/
theorem weightedL2Periodic_sub_extreme_cyclic_three_two (c : Fin 2) :
    weightedL2PeriodicDiscrepancySq
        (weakLHPointSet (cyclicWeakLH (d := 3) (by decide) (by decide) c)) (fun _ ↦ 1) -
        8 * weightedL2ExtremeDiscrepancySq
          (weakLHPointSet (cyclicWeakLH (d := 3) (by decide) (by decide) c)) (fun _ ↦ 1) =
      5 / 24 ∧
    (1 / 6 : ℝ) ≤
      weightedL2PeriodicDiscrepancySq
        (weakLHPointSet (cyclicWeakLH (d := 3) (by decide) (by decide) c)) (fun _ ↦ 1) := by
  have h1 := weightedL2Periodic_sub_extreme_of_weakLatinHypercube (d := 3) (M := 2)
    (by decide) (by decide) (isWeakLatinHypercube_cyclicWeakLH (by decide) (by decide) c)
  have h2 := weightedL2PeriodicDiscrepancySq_ge_lower_poly_of_weakLatinHypercube (d := 3) (M := 2)
    (by decide) (by decide) (isWeakLatinHypercube_cyclicWeakLH (by decide) (by decide) c)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Concrete evaluation at $d = 3, M = 2$ for the full discretized torus (disjoint union of the
two cyclic weak $2$-Latin hypercubes):
$L_2^{\mathrm{per}}(G)^2 - 8 L_2^{\mathrm{extr}}(G)^2 = \frac{5}{6}$. -/
theorem weightedL2Periodic_sub_extreme_discretizedTorus_three_two :
    weightedL2PeriodicDiscrepancySq (discretizedTorus 3 2) (fun _ ↦ 1) -
        8 * weightedL2ExtremeDiscrepancySq (discretizedTorus 3 2) (fun _ ↦ 1) =
      5 / 6 := by
  have h := weightedL2Periodic_sub_extreme_discretizedTorus (d := 3) (M := 2)
    (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete evaluation of `l2Periodic_sub_four_mul_extreme_permSet` for the transposition on
`Fin 2`. -/
theorem l2Periodic_sub_four_mul_extreme_permSet_swap :
    l2PeriodicDiscrepancySq (permSetPoints (Equiv.swap (0 : Fin 2) 1)) -
        4 * l2ExtremeDiscrepancySq (permSetPoints (Equiv.swap (0 : Fin 2) 1)) =
      5 / 72 := by
  have h := l2Periodic_sub_four_mul_extreme_permSet (N := 2) (by decide) (Equiv.swap 0 1)
  norm_num at h
  exact h

end Papers.arxiv_2502_20828
