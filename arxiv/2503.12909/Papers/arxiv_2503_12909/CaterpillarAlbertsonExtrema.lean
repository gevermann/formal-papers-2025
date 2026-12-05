module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.AlternatingSpine

/-!
# Caterpillar Albertson Irregularity Extrema, Counterexamples, and Repaired Formulas

This module formalizes under standard Lean axioms the order-4 tree Zagreb bound, the exact `r = 3,
4, 5, 6` and general-$r$ caterpillar Albertson irregularity extrema, genuine-carrier
counterexamples to the misprinted formulas in `arXiv:2503.12909`, their sharp repaired theorems,
and a non-degenerate `Fin 5` caterpillar witness separating minimum and maximum irregularity.

## Main declarations

- **Order-4 tree Zagreb bound**:
  `albertsonIrregularity_lt_two_mul_sqrt_maxDegree_mul_firstZagrebIndex_add_minDegree`.
- **`r = 3` caterpillar extrema & product-typo counterexample**:
  `albertsonIrregularity_caterpillar_fin_three_min`,
  `albertsonIrregularity_caterpillar_fin_three_max`,
  `albertsonIrregularity_caterpillar_fin_three_max_product_counterexample`.
- **Order-4 Zagreb counterexamples & `r = 4` caterpillar extrema**:
  `albertsonIrregularity_pathGraph_four_ne_zagreb_formula`,
  `albertsonIrregularity_caterpillar_four_ne_zagreb_formula`,
  `albertsonIrregularity_caterpillar_fin_four_max`,
  `albertsonIrregularity_caterpillar_fin_four_min`.
- **`r = 4, 5, 6` & general-$r$ monotone counterexamples and sharp repairs**:
  `albertsonIrregularity_le_alb4_counterexample`,
  `albertsonIrregularity_le_alb4_repaired_max`,
  `albertsonIrregularity_le_alb4_repaired_min`,
  `albertsonIrregularity_five_c_counterexample_five`,
  `albertsonIrregularity_five_c_counterexample_six`,
  `albertsonIrregularity_five_c_repaired_five`,
  `albertsonIrregularity_five_c_repaired_six`,
  `albertsonIrregularity_le_alb5_counterexample`,
  `albertsonIrregularity_le_alb5_repaired_max`,
  `albertsonIrregularity_le_alb5_repaired_min`,
  `albertsonIrregularity_le_alb6_counterexample`,
  `albertsonIrregularity_le_alb6_repaired_max`,
  `albertsonIrregularity_le_alb6_repaired_min`,
  `albertsonIrregularity_mainthm_counterexample_const`,
  `albertsonIrregularity_mainthm_counterexample_strictMono`,
  `albertsonIrregularity_mainthm_repaired`,
  `albertsonIrregularity_mainthm_repaired_min`.
- **Non-degenerate separation witness**: `caterpillar_witness_fin_five`.

## Source correspondence

Corresponds to `main.tex`:
- Proposition 3.1 (`\label{tes.1}`, `main.tex` L239–244):
  `albertsonIrregularity_lt_two_mul_sqrt_maxDegree_mul_firstZagrebIndex_add_minDegree`.
- Proposition 2.1 (`\label{three.c}`, `main.tex` L95–105):
  `albertsonIrregularity_caterpillar_fin_three_min` –
  `albertsonIrregularity_caterpillar_fin_three_max_product_counterexample`.
- Abstract (`main.tex` L53) & Lemma 3.1 (`\label{four.c}`, `main.tex` L245–319):
  `albertsonIrregularity_pathGraph_four_ne_zagreb_formula` –
  `albertsonIrregularity_caterpillar_fin_four_min`.
- Lemmas 3.2–3.5 (`\label{le.alb4}`,
  `main.tex` L321–429) & Theorem 3.6 (`\label{mainthm}`, `main.tex` L432–459):
  `albertsonIrregularity_le_alb4_counterexample` – `albertsonIrregularity_mainthm_repaired_min`.

## Formalization Notes

Statement discrepancies in `arXiv:2503.12909` verified by counterexamples below:
1. Proposition 2.1 (`\label{three.c}`, `main.tex` L100): writes the product
   `(d₃ - 1)(d₃ - 2)(d₁ - d₃)(d₂ - d₃)` instead of adding `+(d₁ - d₃) + (d₂ - d₃)`; on `(3, 3, 2)`,
   true `irr_max = 10 > 8`.
2. Abstract (`main.tex` L53) & Lemma 3.1 (`\label{four.c}`, `main.tex` L248): the equation
   `irr(T) = M₁(T)^2 - 2√M₁(T) + ∑ |xᵢ - xᵢ₊₁| - (d₂ + d₃) - 1` fails on `P₄` (`M₁ = 10, irr = 2`)
   and on `(2, 2, 2, 2)` (`M₁ = 18, irr = 2`), whereas the proof's `r = 4` caterpillar extremum
   formulas (`main.tex` L313–316) hold.
3. Lemma 3.2 (`\label{le.alb4}`, `main.tex` L325–326): writes unshifted `dᵢ²` terms and an
   out-of-range `i = 3` term `|d₃ - d₅|`; on `(2, 2, 2, 2)`, `irr = 2 ≠ 14 + rem` (`rem ≥ 0`).
4. Lemma 3.3 (`\label{five.c}`, `main.tex` L333, L337): sums `(dᵢ - 1)(dᵢ - 2)` over all `i` in
   addition to `(d₁ - 1)^2 + (dᵣ - 1)^2` and includes an out-of-range `|dᵣ - dᵣ₊₁|` term; on
   constant degree-`3` spines, `irr = 14 ≠ 18 + rem` (`r = 5`) and `16 ≠ 20 + rem` (`r = 6`).
5. Lemma 3.4 (`\label{le.alb5}`, `main.tex` L343, L415–416): writes `(dᵢ + 2)(dᵢ - 1)` instead of
   `(dᵢ - 1)(dᵢ - 2)`; on `(2, 2, 2, 2, 2)`, `irr = 2 ≠ 18`.
6. Lemma 3.5 (`\label{le.alb6}`, `main.tex` L425–426): writes `(dᵢ + 2)(dᵢ - 1)` instead of
   `(dᵢ - 1)(dᵢ - 2)` and includes an out-of-range `|d₆ - d₇|` term; on `(2, 2, 2, 2, 2, 2)`,
   `irr = 2 ≠ 22 + rem` (`rem ≥ 0`).
7. Theorem 3.6 (`\label{mainthm}`, `main.tex` L435): writes
   `+ ∑_{i=2}^{n-1} dᵢ + dₙ - d₁ - 2n - 2`, failing on `(2, 2, 2)` (`2 ≠ 6`) and strictly monotone
   `(2, 3, 4)` (`14 ≠ 26`); exact expansion has `- 3 ∑_{i=2}^{n-1} dᵢ - 3 d₁ - dₙ + 2n - 2`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Order-4 Tree Zagreb Bound -/

section OrderFourZagrebBound

/-- For every finite tree `T` on `4` vertices,
$\mathrm{irr}(T) < 2\sqrt{\Delta(T) M_1(T)} + \delta(T)$. -/
theorem albertsonIrregularity_lt_two_mul_sqrt_maxDegree_mul_firstZagrebIndex_add_minDegree
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hV : Fintype.card V = 4) :
    T.albertsonIrregularity <
      2 * Real.sqrt ((T.maxDegree : ℝ) * T.firstZagrebIndex) + (T.minDegree : ℝ) := by
  have hedge : #T.edgeFinset = 3 := by have := hT.card_edgeFinset; omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmin : 1 ≤ T.minDegree := hT.connected.preconnected.minDegree_pos_of_nontrivial
  have hirr : T.albertsonIrregularity ≤ 6 := by
    rw [T.albertsonIrregularity_eq_sum_edgeFinset]
    calc ∑ e ∈ T.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |(T.degree u : ℝ) - (T.degree v : ℝ)|,
            fun _ _ ↦ abs_sub_comm _ _⟩ e
        ≤ ∑ _e ∈ T.edgeFinset, (2 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            have hu1 : (1 : ℝ) ≤ (T.degree u : ℝ) :=
              Nat.one_le_cast.mpr (hmin.trans (T.minDegree_le_degree u))
            have hv1 : (1 : ℝ) ≤ (T.degree v : ℝ) :=
              Nat.one_le_cast.mpr (hmin.trans (T.minDegree_le_degree v))
            have hu3 : (T.degree u : ℝ) ≤ 3 := by
              have := T.degree_lt_card_verts u; exact_mod_cast (by omega : T.degree u ≤ 3)
            have hv3 : (T.degree v : ℝ) ≤ 3 := by
              have := T.degree_lt_card_verts v; exact_mod_cast (by omega : T.degree v ≤ 3)
            change |(T.degree u : ℝ) - (T.degree v : ℝ)| ≤ 2
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      _ = 6 := by rw [Finset.sum_const, hedge]; norm_num
  have hmax : 2 ≤ T.maxDegree := by
    by_contra! hlt
    have hsum_le : ∑ v : V, T.degree v ≤ 4 := by
      calc ∑ v : V, T.degree v ≤ ∑ _v : V, 1 :=
            Finset.sum_le_sum fun v _ ↦ (T.degree_le_maxDegree v).trans (by omega)
        _ = 4 := by simp [hV]
    have hshake := T.sum_degrees_eq_twice_card_edges
    omega
  have hM1 : 9 ≤ T.firstZagrebIndex := by
    have hcs := T.card_mul_averageDegree_sq_le_firstZagrebIndex
    have havg : T.averageDegree = 3 / 2 := by
      rw [SimpleGraph.averageDegree_def, hV, hedge]; norm_num
    rw [hV, havg] at hcs; linarith
  have hprod : (18 : ℝ) ≤ (T.maxDegree : ℝ) * T.firstZagrebIndex := by
    have hmax_r : (2 : ℝ) ≤ (T.maxDegree : ℝ) := Nat.cast_le.mpr hmax; nlinarith
  have hsqrt : (3 : ℝ) < Real.sqrt ((T.maxDegree : ℝ) * T.firstZagrebIndex) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hmin_r : (1 : ℝ) ≤ (T.minDegree : ℝ) := Nat.one_le_cast.mpr hmin
  linarith

end OrderFourZagrebBound

/-! ### 2. `r = 3` Caterpillar Extrema and Product-Typo Counterexample -/

section FinThreeCaterpillar

private lemma sum_interior_fin_three (g : Fin 3 → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3), g i = g 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ 0 < i.val ∧ i.val + 1 < 3) = {1} := by
    ext i; fin_cases i <;> simp
  rw [hfilt, Finset.sum_singleton]

/-- Exact minimum Albertson irregularity and universal permutation lower bound for `3`-spine
caterpillars with `d 0 ≥ d 1 ≥ d 2 ≥ 2`. -/
theorem albertsonIrregularity_caterpillar_fin_three_min (d : Fin 3 → ℕ)
    (hd01 : d 1 ≤ d 0) (hd12 : d 2 ≤ d 1) (hd2 : 2 ≤ d 2) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
        ((d 0 : ℝ) - 1) ^ 2 + ((d 2 : ℝ) - 1) ^ 2 + ((d 1 : ℝ) - 1) * ((d 1 : ℝ) - 2) +
          ((d 0 : ℝ) - (d 2 : ℝ)) ∧
      ∀ π : Equiv.Perm (Fin 3),
        (caterpillarOfSpineDeg d).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  have hanti : Antitone d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all; omega
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd2.trans (hanti (Fin.is_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_antitone
    (by decide) hd_ge2 hanti π⟩
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone_endpoints
    (isValidSpineDeg_of_two_le (by decide) hd_ge2) hanti, sum_interior_fin_three]
  have hle : (d 2 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_le.mpr (by omega)
  change ((d 0 : ℝ) - 1) ^ 2 + ((d 2 : ℝ) - 1) ^ 2 + ((d 1 : ℝ) - 1) * ((d 1 : ℝ) - 2) +
      |(d 2 : ℝ) - (d 0 : ℝ)| = _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Repaired exact maximum Albertson irregularity and universal permutation upper bound for
`3`-spine caterpillars with `d 0 ≥ d 1 ≥ d 2 ≥ 2`. -/
theorem albertsonIrregularity_caterpillar_fin_three_max (d : Fin 3 → ℕ)
    (hd01 : d 1 ≤ d 0) (hd12 : d 2 ≤ d 1) (hd2 : 2 ≤ d 2) :
    (caterpillarOfSpineDeg (d ∘ alternatingSpinePerm 3 (by decide))).albertsonIrregularity =
        ((d 0 : ℝ) - 1) ^ 2 + ((d 1 : ℝ) - 1) ^ 2 + ((d 2 : ℝ) - 1) * ((d 2 : ℝ) - 2) +
          ((d 0 : ℝ) - (d 2 : ℝ)) + ((d 1 : ℝ) - (d 2 : ℝ)) ∧
      ∀ π : Equiv.Perm (Fin 3),
        (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
          (caterpillarOfSpineDeg
            (d ∘ alternatingSpinePerm 3 (by decide))).albertsonIrregularity := by
  have hanti : Antitone d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all; omega
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd2.trans (hanti (Fin.is_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_comp_perm_le_alternating (by decide) hd_ge2 hanti π⟩
  rw [albertsonIrregularity_caterpillarOfSpineDeg_alternatingSpinePerm (by decide) hanti hd_ge2]
  have hf1 : Finset.univ.filter (fun k : Fin 3 ↦ k.val ≤ (3 - 1) / 2) = {0, 1} := by
    ext k; fin_cases k <;> simp
  have hf2 : Finset.univ.filter (fun k : Fin 3 ↦ 3 - (3 - 1) / 2 ≤ k.val) = {2} := by
    ext k; fin_cases k <;> simp
  rw [hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Fin.sum_univ_three]; ring

/-- Counterexample on `d = ![3, 3, 2]` showing that replacing `+(d₁ - d₃) + (d₂ - d₃)` by a
product in the `r = 3` maximum Albertson formula yields `8`, strictly less than the true maximum
`10` attained over all `Equiv.Perm (Fin 3)` by `d ∘ alternatingSpinePerm 3 (by decide)`. -/
theorem albertsonIrregularity_caterpillar_fin_three_max_product_counterexample :
    let d : Fin 3 → ℕ := ![3, 3, 2]
    let π : Equiv.Perm (Fin 3) := alternatingSpinePerm 3 (by decide)
    Antitone d ∧
      (caterpillarOfSpineDeg (d ∘ π)).IsTree ∧
      (caterpillarOfSpineDeg (d ∘ π)).IsCaterpillar ∧
      IsValidSpineDeg (d ∘ π) ∧
      (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity = 10 ∧
      (∀ σ : Equiv.Perm (Fin 3),
        (caterpillarOfSpineDeg (d ∘ σ)).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity) ∧
      ((d 0 : ℝ) - 1) ^ 2 + ((d 1 : ℝ) - 1) ^ 2 +
          ((d 2 : ℝ) - 1) * ((d 2 : ℝ) - 2) * ((d 0 : ℝ) - (d 2 : ℝ)) *
            ((d 1 : ℝ) - (d 2 : ℝ)) <
        (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  dsimp only
  let d : Fin 3 → ℕ := ![3, 3, 2]
  let π : Equiv.Perm (Fin 3) := alternatingSpinePerm 3 (by decide)
  have hmax := albertsonIrregularity_caterpillar_fin_three_max d (by decide) (by decide) (by decide)
  have hanti : Antitone d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [d]
  have hd2 : ∀ i : Fin 3, 2 ≤ (d ∘ π) i := fun i ↦
    (by decide : 2 ≤ d 2).trans (hanti (Fin.is_le (π i)))
  have hvd : IsValidSpineDeg (d ∘ π) := isValidSpineDeg_of_two_le (by decide) hd2
  have hirr : (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity = 10 := by
    rw [hmax.1]; norm_num [d]
  refine ⟨hanti, isTree_caterpillarOfSpineDeg _, isCaterpillar_caterpillarOfSpineDeg _, hvd, hirr,
    hmax.2, ?_⟩
  rw [hirr]; norm_num [d]

end FinThreeCaterpillar

/-! ### 3. Order-4 Zagreb Counterexamples and `r = 4` Caterpillar Extrema -/

section FinFourCaterpillar

/-- Tree counterexample on `SimpleGraph.pathGraph 4` (`M₁ = 10`, `irr = 2`) refuting the order-4
Zagreb identity `irr(T) = M₁(T)^2 - 2√M₁(T) + S - (d₂ + d₃) - 1` for every `S ≥ 0`. -/
theorem albertsonIrregularity_pathGraph_four_ne_zagreb_formula :
    (SimpleGraph.pathGraph 4).IsTree ∧
      (SimpleGraph.pathGraph 4).firstZagrebIndex = 10 ∧
      (SimpleGraph.pathGraph 4).albertsonIrregularity = 2 ∧
      ∀ S : ℝ, 0 ≤ S →
        (SimpleGraph.pathGraph 4).albertsonIrregularity ≠
          (SimpleGraph.pathGraph 4).firstZagrebIndex ^ 2 -
            2 * Real.sqrt (SimpleGraph.pathGraph 4).firstZagrebIndex + S - (2 + 1) - 1 := by
  have htree : (SimpleGraph.pathGraph 4).IsTree :=
    ⟨⟨SimpleGraph.preconnected_pathGraph 4⟩, SimpleGraph.isAcyclic_pathGraph 4⟩
  have hM1 : (SimpleGraph.pathGraph 4).firstZagrebIndex = 10 := by
    rw [(SimpleGraph.pathGraph 4).firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_four]
    have hd : (SimpleGraph.pathGraph 4).degree 0 = 1 ∧ (SimpleGraph.pathGraph 4).degree 1 = 2 ∧
        (SimpleGraph.pathGraph 4).degree 2 = 2 ∧ (SimpleGraph.pathGraph 4).degree 3 = 1 := by
      decide
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num
  have hirr : (SimpleGraph.pathGraph 4).albertsonIrregularity = 2 :=
    SimpleGraph.albertsonIrregularity_pathGraph_of_three_le (by decide)
  refine ⟨htree, hM1, hirr, fun S hS heq ↦ ?_⟩; rw [hirr, hM1] at heq
  have hsqrt : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Caterpillar counterexample on `caterpillarOfSpineDeg ![2, 2, 2, 2]` (`M₁ = 18`, `irr = 2`)
refuting `irr(T) = M₁(T)^2 - 2√M₁(T) + S - (d₂ + d₃) - 1` for every `S ≥ 0`. -/
theorem albertsonIrregularity_caterpillar_four_ne_zagreb_formula :
    let d : Fin 4 → ℕ := ![2, 2, 2, 2]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧
      (caterpillarOfSpineDeg d).firstZagrebIndex = 18 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 2 ∧
      ∀ S : ℝ, 0 ≤ S →
        (caterpillarOfSpineDeg d).albertsonIrregularity ≠
          (caterpillarOfSpineDeg d).firstZagrebIndex ^ 2 -
            2 * Real.sqrt (caterpillarOfSpineDeg d).firstZagrebIndex + S - (2 + 2) - 1 := by
  let d : Fin 4 → ℕ := ![2, 2, 2, 2]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hvd := isValidSpineDeg_of_two_le (by decide) hd2
  have hM1 : (caterpillarOfSpineDeg d).firstZagrebIndex = 18 := by
    rw [(caterpillarOfSpineDeg d).firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
      Fintype.sum_sigma]
    have h1 : ∑ i : Fin 4, ((caterpillarOfSpineDeg d).degree (.inl i) : ℝ) ^ 2 = 16 := by
      simp_rw [hvd.degree_caterpillarOfSpineDeg_inl]; rw [Fin.sum_univ_four]; norm_num [d]
    have h2 : ∑ i : Fin 4, ∑ k : Fin (spineLeafCount d i),
          ((caterpillarOfSpineDeg d).degree (.inr ⟨i, k⟩) : ℝ) ^ 2 = 2 := by
      have hterm : ∀ i : Fin 4, (∑ k : Fin (spineLeafCount d i),
          ((caterpillarOfSpineDeg d).degree (.inr ⟨i, k⟩) : ℝ) ^ 2) = (spineLeafCount d i : ℝ) :=
        fun i ↦ by simp [degree_caterpillarOfSpineDeg_inr]
      simp_rw [hterm, Fin.sum_univ_four]
      have hl : spineLeafCount d 0 = 1 ∧ spineLeafCount d 1 = 0 ∧
          spineLeafCount d 2 = 0 ∧ spineLeafCount d 3 = 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [spineLeafCount_def, d]
      rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]; norm_num
    rw [h1, h2]; norm_num
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 2 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone hvd
      (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]), Fin.sum_univ_four]
    norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hM1, hirr,
    fun S hS heq ↦ ?_⟩; rw [hirr, hM1] at heq
  have hsqrt : Real.sqrt 18 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Exact maximum Albertson irregularity and universal permutation upper bound for `4`-spine
caterpillars with `d 0 ≥ d 1 ≥ d 2 ≥ d 3 ≥ 2`. -/
theorem albertsonIrregularity_caterpillar_fin_four_max (d : Fin 4 → ℕ)
    (hd01 : d 1 ≤ d 0) (hd12 : d 2 ≤ d 1) (hd23 : d 3 ≤ d 2) (hd3 : 2 ≤ d 3) :
    (caterpillarOfSpineDeg (d ∘ alternatingSpinePerm 4 (by decide))).albertsonIrregularity =
        (∑ i : Fin 4, ((d i : ℝ) - 1) ^ 2) + (d 0 : ℝ) + (d 1 : ℝ) - (d 2 : ℝ) -
          3 * (d 3 : ℝ) + 2 ∧
      ∀ π : Equiv.Perm (Fin 4),
        (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
          (caterpillarOfSpineDeg
            (d ∘ alternatingSpinePerm 4 (by decide))).albertsonIrregularity := by
  have hanti : Antitone d := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd3.trans (hanti (Fin.is_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_comp_perm_le_alternating (by decide) hd_ge2 hanti π⟩
  rw [albertsonIrregularity_caterpillarOfSpineDeg_alternatingSpinePerm (by decide) hanti hd_ge2]
  have hf1 : Finset.univ.filter (fun k : Fin 4 ↦ k.val ≤ (4 - 1) / 2) = {0, 1} := by
    ext k; fin_cases k <;> simp
  have hf2 : Finset.univ.filter (fun k : Fin 4 ↦ 4 - (4 - 1) / 2 ≤ k.val) = {3} := by
    ext k; fin_cases k <;> simp
  rw [hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Fin.sum_univ_four,
    Fin.sum_univ_four]; ring

/-- Exact minimum Albertson irregularity and universal permutation lower bound for `4`-spine
caterpillars with `d 0 ≥ d 1 ≥ d 2 ≥ d 3 ≥ 2`. -/
theorem albertsonIrregularity_caterpillar_fin_four_min (d : Fin 4 → ℕ)
    (hd01 : d 1 ≤ d 0) (hd12 : d 2 ≤ d 1) (hd23 : d 3 ≤ d 2) (hd3 : 2 ≤ d 3) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
        (∑ i : Fin 4, ((d i : ℝ) - 1) ^ 2) + (d 0 : ℝ) - (d 1 : ℝ) - (d 2 : ℝ) -
          (d 3 : ℝ) + 2 ∧
      ∀ π : Equiv.Perm (Fin 4),
        (caterpillarOfSpineDeg d).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  have hanti : Antitone d := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd3.trans (hanti (Fin.is_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_antitone
    (by decide) hd_ge2 hanti π⟩
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone
    (isValidSpineDeg_of_two_le (by decide) hd_ge2) hanti,
    show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, Fin.sum_univ_four, Fin.sum_univ_four]; ring

end FinFourCaterpillar

/-! ### 4. `r = 4, 5, 6` and General Monotone Caterpillar Counterexamples and Repairs -/

section MonotoneRepairs

private lemma albertsonIrregularity_alternating_of_monotone {r : ℕ} (hr : 3 ≤ r)
    {d : Fin r → ℕ} (hmono : Monotone d) (hd_ge2 : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg
        (d ∘ ((alternatingSpinePerm r hr).trans Fin.revPerm))).albertsonIrregularity =
      (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val ≤ (r - 1) / 2),
          (d (Fin.revPerm k) : ℝ)) -
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - (r - 1) / 2 ≤ k.val),
          (d (Fin.revPerm k) : ℝ)) := by
  let d' : Fin r → ℕ := d ∘ Fin.revPerm
  have hanti : Antitone d' := fun a b hab ↦ hmono (Fin.rev_le_rev.mpr hab)
  have hd' : ∀ i, 2 ≤ d' i := fun i ↦ hd_ge2 (Fin.revPerm i)
  have hcomp : d ∘ ((alternatingSpinePerm r hr).trans Fin.revPerm) =
      d' ∘ alternatingSpinePerm r hr := by ext i; rfl
  rw [hcomp, albertsonIrregularity_caterpillarOfSpineDeg_alternatingSpinePerm hr hanti hd']
  dsimp only [d', Function.comp_apply]
  rw [Equiv.sum_comp Fin.revPerm (fun k ↦ ((d k : ℝ) - 1) * ((d k : ℝ) - 2))]

private lemma albertsonIrregularity_caterpillarOfSpineDeg_monotone_eq_and_le_perm {m : ℕ}
    (d : Fin (m + 2) → ℕ) (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
        (∑ i : Fin (m + 2), ((d i : ℝ) - 1) ^ 2) + 2 * (d (Fin.last (m + 1)) : ℝ) -
          (∑ i : Fin (m + 2), (d i : ℝ)) + (m : ℝ) ∧
      ∀ π : Equiv.Perm (Fin (m + 2)),
        (caterpillarOfSpineDeg d).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  have hr : 2 ≤ m + 2 := by omega
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.zero_le i))
  refine ⟨?_, fun π ↦
    albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_monotone hr hd_ge2 hmono π⟩
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone
    (isValidSpineDeg_of_two_le hr hd_ge2) hmono]
  have hsum : ∑ i : Fin (m + 2), ((d i : ℝ) - 1) * ((d i : ℝ) - 2) =
      (∑ i : Fin (m + 2), ((d i : ℝ) - 1) ^ 2) - (∑ i : Fin (m + 2), (d i : ℝ)) +
        ((m : ℝ) + 2) := by
    have hterm : ∀ i : Fin (m + 2), ((d i : ℝ) - 1) * ((d i : ℝ) - 2) =
        ((d i : ℝ) - 1) ^ 2 - (d i : ℝ) + 1 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  rw [hsum, hlast]; ring

/-- Counterexample on `![2, 2, 2, 2]` refuting both formulas for `r = 4` non-decreasing
caterpillars (`irr = 2 ≠ 14 + rem` for every nonnegative out-of-range tail `rem ≥ 0`, including
both truncated `rem = 0` and zero-padded `rem = |(d 2 : ℝ) - 0|`). -/
theorem albertsonIrregularity_le_alb4_counterexample :
    let d : Fin 4 → ℕ := ![2, 2, 2, 2]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ Monotone d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 2 ∧
      (∀ rem : ℝ, 0 ≤ rem →
        (caterpillarOfSpineDeg d).albertsonIrregularity ≠
          (d 0 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 +
            (|(d 0 : ℝ) - (d 2 : ℝ)| + |(d 1 : ℝ) - (d 3 : ℝ)| + rem) +
            (d 2 : ℝ) ^ 2 + (d 3 : ℝ) ^ 2 + (d 2 : ℝ) + (d 3 : ℝ) - 6) ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity ≠
        (d 2 : ℝ) ^ 2 + (d 3 : ℝ) ^ 2 + (|(d 0 : ℝ) - (d 2 : ℝ)| + |(d 1 : ℝ) - (d 3 : ℝ)|) +
          |(d 0 : ℝ) - (d 1 : ℝ)| + (d 0 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 + (d 0 : ℝ) + (d 1 : ℝ) - 6 := by
  let d : Fin 4 → ℕ := ![2, 2, 2, 2]
  have hmono : Monotone d := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 2 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone
      (isValidSpineDeg_of_two_le (by decide) hd2) hmono, Fin.sum_univ_four]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hmono, hirr,
    fun rem hrem heq ↦ ?_, ?_⟩
  · rw [hirr] at heq; norm_num [d] at heq; linarith
  · rw [hirr]; norm_num [d]

/-- Repaired exact maximum Albertson irregularity for `4`-spine monotone caterpillars. -/
theorem albertsonIrregularity_le_alb4_repaired_max (d : Fin 4 → ℕ)
    (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg
        (d ∘ ((alternatingSpinePerm 4 (by decide)).trans Fin.revPerm))).albertsonIrregularity =
        (∑ i : Fin 4, ((d i : ℝ) - 1) ^ 2) + (d 3 : ℝ) + (d 2 : ℝ) - (d 1 : ℝ) -
          3 * (d 0 : ℝ) + 2 ∧
      ∀ π : Equiv.Perm (Fin 4),
        (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
          (caterpillarOfSpineDeg
            (d ∘ ((alternatingSpinePerm 4 (by decide)).trans
              Fin.revPerm))).albertsonIrregularity := by
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.zero_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_comp_perm_le_alternating_of_monotone
    (by decide) hd_ge2 hmono π⟩
  rw [albertsonIrregularity_alternating_of_monotone (by decide) hmono hd_ge2]
  have hf1 : Finset.univ.filter (fun k : Fin 4 ↦ k.val ≤ (4 - 1) / 2) = {0, 1} := by
    ext k; fin_cases k <;> simp
  have hf2 : Finset.univ.filter (fun k : Fin 4 ↦ 4 - (4 - 1) / 2 ≤ k.val) = {3} := by
    ext k; fin_cases k <;> simp
  rw [hf1, hf2, Finset.sum_pair (by decide), Finset.sum_singleton, Fin.sum_univ_four,
    Fin.sum_univ_four, show Fin.revPerm (0 : Fin 4) = 3 from rfl,
    show Fin.revPerm (1 : Fin 4) = 2 from rfl, show Fin.revPerm (3 : Fin 4) = 0 from rfl]; ring

/-- Repaired exact minimum Albertson irregularity for `4`-spine monotone caterpillars. -/
theorem albertsonIrregularity_le_alb4_repaired_min (d : Fin 4 → ℕ)
    (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
        (∑ i : Fin 4, ((d i : ℝ) - 1) ^ 2) + (d 3 : ℝ) - (d 2 : ℝ) - (d 1 : ℝ) -
          (d 0 : ℝ) + 2 ∧
      ∀ π : Equiv.Perm (Fin 4),
        (caterpillarOfSpineDeg d).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  obtain ⟨heq, hle⟩ :=
    albertsonIrregularity_caterpillarOfSpineDeg_monotone_eq_and_le_perm (m := 2) d hmono hd0
  refine ⟨?_, hle⟩
  rw [heq, show Fin.last 3 = (3 : Fin 4) from rfl]; nth_rw 2 [Fin.sum_univ_four]; norm_num; ring

/-- Counterexample on `![3, 3, 3, 3, 3]` refuting the unadjusted `r = 5` caterpillar formula
(`irr = 14 ≠ 18 + rem` for every nonnegative out-of-range tail `rem ≥ 0`). -/
theorem albertsonIrregularity_five_c_counterexample_five :
    let d : Fin 5 → ℕ := ![3, 3, 3, 3, 3]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ Antitone d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 14 ∧
      ∀ rem : ℝ, 0 ≤ rem →
        (caterpillarOfSpineDeg d).albertsonIrregularity ≠
          (∑ i : Fin 5, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) +
            ((∑ j : Fin 4, |(d ⟨j.val, by omega⟩ : ℝ) - (d ⟨j.val + 1, by omega⟩ : ℝ)|) + rem) +
            ((d 0 : ℝ) - 1) ^ 2 + ((d 4 : ℝ) - 1) ^ 2 := by
  let d : Fin 5 → ℕ := ![3, 3, 3, 3, 3]
  have hanti : Antitone d := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 14 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone
      (isValidSpineDeg_of_two_le (by decide) hd2) hanti, Fin.sum_univ_five]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hanti, hirr,
    fun rem hrem heq ↦ ?_⟩
  rw [hirr, Fin.sum_univ_five, Fin.sum_univ_four] at heq; norm_num [d] at heq; linarith

/-- Counterexample on `![3, 3, 3, 3, 3, 3]` refuting the unadjusted `r = 6` caterpillar formula
(`irr = 16 ≠ 20 + rem` for every nonnegative out-of-range tail `rem ≥ 0`). -/
theorem albertsonIrregularity_five_c_counterexample_six :
    let d : Fin 6 → ℕ := ![3, 3, 3, 3, 3, 3]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ Antitone d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 16 ∧
      ∀ rem : ℝ, 0 ≤ rem →
        (caterpillarOfSpineDeg d).albertsonIrregularity ≠
          (∑ i : Fin 6, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) +
            ((∑ j : Fin 5, |(d ⟨j.val, by omega⟩ : ℝ) - (d ⟨j.val + 1, by omega⟩ : ℝ)|) + rem) +
            ((d 0 : ℝ) - 1) ^ 2 + ((d 5 : ℝ) - 1) ^ 2 := by
  let d : Fin 6 → ℕ := ![3, 3, 3, 3, 3, 3]
  have hanti : Antitone d := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 16 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone
      (isValidSpineDeg_of_two_le (by decide) hd2) hanti, Fin.sum_univ_six]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hanti, hirr,
    fun rem hrem heq ↦ ?_⟩
  rw [hirr, Fin.sum_univ_six, Fin.sum_univ_five] at heq; norm_num [d] at heq; linarith

/-- Repaired exact formula for `5`-spine antitone valid caterpillars. -/
theorem albertsonIrregularity_five_c_repaired_five {d : Fin 5 → ℕ}
    (hd : IsValidSpineDeg d) (hanti : Antitone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      ((d 0 : ℝ) - 1) ^ 2 + ((d 4 : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < i.val ∧ i.val + 1 < 5),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) + ((d 0 : ℝ) - (d 4 : ℝ)) := by
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone_endpoints hd hanti]
  have hle : (d 4 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_le.mpr (hanti (by decide))
  change ((d 0 : ℝ) - 1) ^ 2 + ((d 4 : ℝ) - 1) ^ 2 + _ + |(d 4 : ℝ) - (d 0 : ℝ)| = _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Repaired exact formula for `6`-spine antitone valid caterpillars. -/
theorem albertsonIrregularity_five_c_repaired_six {d : Fin 6 → ℕ}
    (hd : IsValidSpineDeg d) (hanti : Antitone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      ((d 0 : ℝ) - 1) ^ 2 + ((d 5 : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ 0 < i.val ∧ i.val + 1 < 6),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) + ((d 0 : ℝ) - (d 5 : ℝ)) := by
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone_endpoints hd hanti]
  have hle : (d 5 : ℝ) ≤ (d 0 : ℝ) := Nat.cast_le.mpr (hanti (by decide))
  change ((d 0 : ℝ) - 1) ^ 2 + ((d 5 : ℝ) - 1) ^ 2 + _ + |(d 5 : ℝ) - (d 0 : ℝ)| = _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Counterexample on `![2, 2, 2, 2, 2]` refuting all three `r = 5` formulas in the source
(`irr = 2 ≠ 18`). -/
theorem albertsonIrregularity_le_alb5_counterexample :
    let d : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ Monotone d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 2 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity ≠
        (d 0 : ℝ) ^ 2 + (d 4 : ℝ) ^ 2 +
          (|(d 1 : ℝ) - (d 2 : ℝ)| + |(d 2 : ℝ) - (d 3 : ℝ)| + |(d 3 : ℝ) - (d 4 : ℝ)|) +
          ∑ i ∈ ({1, 2, 3} : Finset (Fin 5)), ((d i : ℝ) + 2) * ((d i : ℝ) - 1) - 2 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity ≠
        (d 2 : ℝ) ^ 2 + (d 4 : ℝ) ^ 2 - 2 * (d 0 : ℝ) - 2 * (d 1 : ℝ) + (d 2 : ℝ) +
          2 * (d 3 : ℝ) + (d 4 : ℝ) +
          ∑ i ∈ ({0, 1, 3} : Finset (Fin 5)), ((d i : ℝ) + 2) * ((d i : ℝ) - 1) - 2 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity ≠
        (d 1 : ℝ) ^ 2 + (d 3 : ℝ) ^ 2 + 2 * (d 4 : ℝ) + 2 * (d 2 : ℝ) - 2 * (d 0 : ℝ) -
          (d 1 : ℝ) - (d 3 : ℝ) +
          ∑ i ∈ ({0, 2, 4} : Finset (Fin 5)), ((d i : ℝ) + 2) * ((d i : ℝ) - 1) - 2 := by
  let d : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
  have hmono : Monotone d := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 2 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone
      (isValidSpineDeg_of_two_le (by decide) hd2) hmono, Fin.sum_univ_five]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hmono, hirr,
    ?_, ?_, ?_⟩ <;> · rw [hirr]; norm_num [d]

/-- Repaired exact maximum Albertson irregularity for `5`-spine monotone caterpillars. -/
theorem albertsonIrregularity_le_alb5_repaired_max (d : Fin 5 → ℕ)
    (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg
        (d ∘ ((alternatingSpinePerm 5 (by decide)).trans Fin.revPerm))).albertsonIrregularity =
        (∑ i : Fin 5, ((d i : ℝ) - 1) ^ 2) + (d 4 : ℝ) + (d 3 : ℝ) + (d 2 : ℝ) -
          3 * (d 1 : ℝ) - 3 * (d 0 : ℝ) + 3 ∧
      ∀ π : Equiv.Perm (Fin 5),
        (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
          (caterpillarOfSpineDeg
            (d ∘ ((alternatingSpinePerm 5 (by decide)).trans
              Fin.revPerm))).albertsonIrregularity := by
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.zero_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_comp_perm_le_alternating_of_monotone
    (by decide) hd_ge2 hmono π⟩
  rw [albertsonIrregularity_alternating_of_monotone (by decide) hmono hd_ge2]
  have hf1 : Finset.univ.filter (fun k : Fin 5 ↦ k.val ≤ (5 - 1) / 2) = {0, 1, 2} := by
    ext k; fin_cases k <;> simp
  have hf2 : Finset.univ.filter (fun k : Fin 5 ↦ 5 - (5 - 1) / 2 ≤ k.val) = {3, 4} := by
    ext k; fin_cases k <;> simp
  rw [hf1, hf2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Fin.sum_univ_five, Fin.sum_univ_five,
    show Fin.revPerm (0 : Fin 5) = 4 from rfl, show Fin.revPerm (1 : Fin 5) = 3 from rfl,
    show Fin.revPerm (2 : Fin 5) = 2 from rfl, show Fin.revPerm (3 : Fin 5) = 1 from rfl,
    show Fin.revPerm (4 : Fin 5) = 0 from rfl]; ring

/-- Repaired exact minimum Albertson irregularity for `5`-spine monotone caterpillars. -/
theorem albertsonIrregularity_le_alb5_repaired_min (d : Fin 5 → ℕ)
    (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
        (∑ i : Fin 5, ((d i : ℝ) - 1) ^ 2) + (d 4 : ℝ) - (d 3 : ℝ) - (d 2 : ℝ) -
          (d 1 : ℝ) - (d 0 : ℝ) + 3 ∧
      ∀ π : Equiv.Perm (Fin 5),
        (caterpillarOfSpineDeg d).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  obtain ⟨heq, hle⟩ :=
    albertsonIrregularity_caterpillarOfSpineDeg_monotone_eq_and_le_perm (m := 3) d hmono hd0
  refine ⟨?_, hle⟩
  rw [heq, show Fin.last 4 = (4 : Fin 5) from rfl]; nth_rw 2 [Fin.sum_univ_five]; norm_num; ring

/-- Counterexample on `![2, 2, 2, 2, 2, 2]` refuting both `r = 6` formulas in the source
(`irr = 2 ≠ 22 + rem` for every nonnegative out-of-range tail `rem ≥ 0`, including both truncated
`rem = 0` and zero-padded `rem = |(d 5 : ℝ) - 0|`). -/
theorem albertsonIrregularity_le_alb6_counterexample :
    let d : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 2]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ Monotone d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 2 ∧
      (∀ rem : ℝ, 0 ≤ rem →
        (caterpillarOfSpineDeg d).albertsonIrregularity ≠
          (d 0 : ℝ) ^ 2 + (d 5 : ℝ) ^ 2 +
            ((∑ j : Fin 5, |(d ⟨j.val, by omega⟩ : ℝ) - (d ⟨j.val + 1, by omega⟩ : ℝ)|) + rem) +
            ∑ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)), ((d i : ℝ) + 2) * ((d i : ℝ) - 1) - 2) ∧
      ∀ rem : ℝ, 0 ≤ rem →
        (caterpillarOfSpineDeg d).albertsonIrregularity ≠
          (d 0 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 +
            ((∑ j : Fin 5, |(d ⟨j.val, by omega⟩ : ℝ) - (d ⟨j.val + 1, by omega⟩ : ℝ)|) + rem) +
            ∑ i ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ((d i : ℝ) + 2) * ((d i : ℝ) - 1) - 2 := by
  let d : Fin 6 → ℕ := ![2, 2, 2, 2, 2, 2]
  have hmono : Monotone d := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 2 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone
      (isValidSpineDeg_of_two_le (by decide) hd2) hmono, Fin.sum_univ_six]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hmono, hirr,
    fun rem hrem heq ↦ ?_, fun rem hrem heq ↦ ?_⟩ <;>
    · rw [hirr, Fin.sum_univ_five] at heq; norm_num [d] at heq; linarith

/-- Repaired exact maximum Albertson irregularity for `6`-spine monotone caterpillars. -/
theorem albertsonIrregularity_le_alb6_repaired_max (d : Fin 6 → ℕ)
    (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg
        (d ∘ ((alternatingSpinePerm 6 (by decide)).trans Fin.revPerm))).albertsonIrregularity =
        (∑ i : Fin 6, ((d i : ℝ) - 1) ^ 2) + (d 5 : ℝ) + (d 4 : ℝ) + (d 3 : ℝ) -
          (d 2 : ℝ) - 3 * (d 1 : ℝ) - 3 * (d 0 : ℝ) + 4 ∧
      ∀ π : Equiv.Perm (Fin 6),
        (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
          (caterpillarOfSpineDeg
            (d ∘ ((alternatingSpinePerm 6 (by decide)).trans
              Fin.revPerm))).albertsonIrregularity := by
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.zero_le i))
  refine ⟨?_, fun π ↦ albertsonIrregularity_comp_perm_le_alternating_of_monotone
    (by decide) hd_ge2 hmono π⟩
  rw [albertsonIrregularity_alternating_of_monotone (by decide) hmono hd_ge2]
  have hf1 : Finset.univ.filter (fun k : Fin 6 ↦ k.val ≤ (6 - 1) / 2) = {0, 1, 2} := by
    ext k; fin_cases k <;> simp
  have hf2 : Finset.univ.filter (fun k : Fin 6 ↦ 6 - (6 - 1) / 2 ≤ k.val) = {4, 5} := by
    ext k; fin_cases k <;> simp
  rw [hf1, hf2, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Fin.sum_univ_six, Fin.sum_univ_six,
    show Fin.revPerm (0 : Fin 6) = 5 from rfl, show Fin.revPerm (1 : Fin 6) = 4 from rfl,
    show Fin.revPerm (2 : Fin 6) = 3 from rfl, show Fin.revPerm (4 : Fin 6) = 1 from rfl,
    show Fin.revPerm (5 : Fin 6) = 0 from rfl]; ring

/-- Repaired exact minimum Albertson irregularity for `6`-spine monotone caterpillars. -/
theorem albertsonIrregularity_le_alb6_repaired_min (d : Fin 6 → ℕ)
    (hmono : Monotone d) (hd0 : 2 ≤ d 0) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
        (∑ i : Fin 6, ((d i : ℝ) - 1) ^ 2) + (d 5 : ℝ) - (d 4 : ℝ) - (d 3 : ℝ) -
          (d 2 : ℝ) - (d 1 : ℝ) - (d 0 : ℝ) + 4 ∧
      ∀ π : Equiv.Perm (Fin 6),
        (caterpillarOfSpineDeg d).albertsonIrregularity ≤
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  obtain ⟨heq, hle⟩ :=
    albertsonIrregularity_caterpillarOfSpineDeg_monotone_eq_and_le_perm (m := 4) d hmono hd0
  refine ⟨?_, hle⟩
  rw [heq, show Fin.last 5 = (5 : Fin 6) from rfl]; nth_rw 2 [Fin.sum_univ_six]; norm_num; ring

/-- Counterexample on `![2, 2, 2]` refuting the expanded monotone formula (`irr = 2 ≠ 6`). -/
theorem albertsonIrregularity_mainthm_counterexample_const :
    let d : Fin 3 → ℕ := ![2, 2, 2]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ Monotone d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 2 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity ≠
        (d 0 : ℝ) ^ 2 + (d 2 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 + (d 1 : ℝ) + (d 2 : ℝ) - (d 0 : ℝ) -
          2 * 3 - 2 := by
  let d : Fin 3 → ℕ := ![2, 2, 2]
  have hmono : Monotone d := fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 2 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone
      (isValidSpineDeg_of_two_le (by decide) hd2) hmono, Fin.sum_univ_three]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hmono, hirr, ?_⟩
  rw [hirr]; norm_num [d]

/-- Strictly monotone counterexample on `![2, 3, 4]` refuting the expanded monotone formula
(`irr = 14 ≠ 26`). -/
theorem albertsonIrregularity_mainthm_counterexample_strictMono :
    let d : Fin 3 → ℕ := ![2, 3, 4]
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ StrictMono d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 14 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity ≠
        (d 0 : ℝ) ^ 2 + (d 2 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 + (d 1 : ℝ) + (d 2 : ℝ) - (d 0 : ℝ) -
          2 * 3 - 2 := by
  let d : Fin 3 → ℕ := ![2, 3, 4]
  have hsmono : StrictMono d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [d]
  have hd2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr : (caterpillarOfSpineDeg d).albertsonIrregularity = 14 := by
    rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone
      (isValidSpineDeg_of_two_le (by decide) hd2) hsmono.monotone, Fin.sum_univ_three]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hsmono, hirr, ?_⟩
  rw [hirr]; norm_num [d]

/-- Repaired general monotone caterpillar Albertson irregularity theorem for `2 ≤ r`. -/
theorem albertsonIrregularity_mainthm_repaired {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (hmono : Monotone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      (d ⟨0, by have := hd.two_le; omega⟩ : ℝ) ^ 2 +
        (d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r), (d i : ℝ) ^ 2) -
        3 * (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r), (d i : ℝ)) -
        3 * (d ⟨0, by have := hd.two_le; omega⟩ : ℝ) -
        (d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) + 2 * (r : ℝ) - 2 := by
  have hr := hd.two_le
  let S := Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r)
  have hcard : (#S : ℝ) = (r : ℝ) - 2 := by
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨r - 1, by omega⟩
    have hne : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have hS_eq : S = (Finset.univ.erase i₀).erase i₁ := by
      ext i
      simp only [S, i₀, i₁, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
        and_true, ne_eq, Fin.ext_iff]
      have := i.isLt; omega
    have hcard_nat : #S = r - 2 := by
      rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard_nat, Nat.cast_sub hr, Nat.cast_ofNat]
  have hint : ∑ i ∈ S, ((d i : ℝ) - 1) * ((d i : ℝ) - 2) =
      (∑ i ∈ S, (d i : ℝ) ^ 2) - 3 * (∑ i ∈ S, (d i : ℝ)) + 2 * (#S : ℝ) := by
    have hterm : ∀ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2) =
        (d i : ℝ) ^ 2 - 3 * (d i : ℝ) + 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]; ring
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone_endpoints hd hmono]
  have hle : (d ⟨0, by omega⟩ : ℝ) ≤ (d ⟨r - 1, by omega⟩ : ℝ) :=
    Nat.cast_le.mpr (hmono (Fin.mk_le_mk.mpr (by omega)))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  change ((d ⟨0, by omega⟩ : ℝ) - 1) ^ 2 + ((d ⟨r - 1, by omega⟩ : ℝ) - 1) ^ 2 +
      (∑ i ∈ S, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) +
      ((d ⟨r - 1, by omega⟩ : ℝ) - (d ⟨0, by omega⟩ : ℝ)) = _
  rw [hint, hcard]; ring

/-- Global optimality form of the repaired general monotone theorem. -/
theorem albertsonIrregularity_mainthm_repaired_min {r : ℕ} (hr : 2 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 2 ≤ d i) (hmono : Monotone d) (π : Equiv.Perm (Fin r)) :
    (d ⟨0, by omega⟩ : ℝ) ^ 2 + (d ⟨r - 1, by omega⟩ : ℝ) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r), (d i : ℝ) ^ 2) -
        3 * (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r), (d i : ℝ)) -
        3 * (d ⟨0, by omega⟩ : ℝ) - (d ⟨r - 1, by omega⟩ : ℝ) + 2 * (r : ℝ) - 2 ≤
      (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  rw [← albertsonIrregularity_mainthm_repaired (isValidSpineDeg_of_two_le hr hd) hmono]
  exact albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_monotone hr hd hmono π

end MonotoneRepairs

/-! ### 5. Non-Degenerate Intended-Domain Witness (`d = ![2, 3, 5, 8, 12]`) -/

section Witness

/-- Concrete non-degenerate intended-domain witness on `Fin 5` (`d = ![2, 3, 5, 8, 12]`). -/
theorem caterpillar_witness_fin_five :
    let d : Fin 5 → ℕ := ![2, 3, 5, 8, 12]
    let π_max := (alternatingSpinePerm 5 (by decide)).trans Fin.revPerm
    (caterpillarOfSpineDeg d).IsTree ∧ (caterpillarOfSpineDeg d).IsCaterpillar ∧ StrictMono d ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity = 188 ∧
      (caterpillarOfSpineDeg (d ∘ π_max)).albertsonIrregularity = 204 ∧
      (caterpillarOfSpineDeg d).albertsonIrregularity <
        (caterpillarOfSpineDeg (d ∘ π_max)).albertsonIrregularity ∧
      ∀ π : Equiv.Perm (Fin 5),
        188 ≤ (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ∧
          (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤ 204 := by
  let d : Fin 5 → ℕ := ![2, 3, 5, 8, 12]
  let π_max := (alternatingSpinePerm 5 (by decide)).trans Fin.revPerm
  have hsmono : StrictMono d := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [d]
  have hd_ge2 : ∀ i, 2 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hirr_min : (caterpillarOfSpineDeg d).albertsonIrregularity = 188 := by
    rw [albertsonIrregularity_mainthm_repaired (isValidSpineDeg_of_two_le (by decide) hd_ge2)
      hsmono.monotone]
    have hfilt : Finset.univ.filter (fun i : Fin 5 ↦ 0 < i.val ∧ i.val + 1 < 5) = {1, 2, 3} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [d]
  have hmax := albertsonIrregularity_le_alb5_repaired_max d hsmono.monotone (by decide)
  have hirr_max : (caterpillarOfSpineDeg (d ∘ π_max)).albertsonIrregularity = 204 := by
    rw [hmax.1, Fin.sum_univ_five]; norm_num [d]
  refine ⟨isTree_caterpillarOfSpineDeg d, isCaterpillar_caterpillarOfSpineDeg d, hsmono,
    hirr_min, hirr_max, by linarith, fun π ↦ ⟨?_, ?_⟩⟩
  · have hle := albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_monotone (by decide)
      hd_ge2 hsmono.monotone π
    linarith
  · have hle := hmax.2 π; linarith

end Witness

end Papers.arxiv_2503_12909
