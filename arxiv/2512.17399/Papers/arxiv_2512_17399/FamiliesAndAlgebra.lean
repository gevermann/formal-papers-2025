module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Marionnet, "Minimizing numerical
   radius of weighted cyclic matrices under permutation of the weights", arXiv:2512.17399,
   https://arxiv.org/abs/2512.17399, DOI: https://doi.org/10.1016/j.laa.2026.02.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17399.Defs
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Comparison, Family Minimizers, and Algebraic Extrema

Formalization of the algebraic and combinatorial results of Simon Marionnet, *Minimizing numerical
radius of weighted cyclic matrices under permutation of the weights* (`arXiv:2512.17399`,
DOI `10.1016/j.laa.2026.02.007`), proved under standard Lean axioms:

* Largest-root comparison criteria for real monic polynomials (`lemma_trivial_one`,
  `lemma_trivial_two`).
* The squared-weight partition identity (`lemma_id_remar`, `lemma_id_remar_id`), the equivalence
  between minimizing adjacent and maximizing non-adjacent sums (`nonAdjSqSum_ge_iff_adjSqSum_le`),
  and a counterexample to the literal upper index `j - i ≤ 5`
  (`lemma_id_remar_literal_upper_five_false`).
* Algebraic minimization of `adjSqSum` within each of the 10 odd-position families of $S_6 / H_6$
  (`exists_familyMinimizer_same_oddIndexSet`, `adjSqSum_familyMinimizer_lt`,
  `adjSqSum_familyMinimizer_le`).
* Impossibility of separating `maxAdjSum` and `minAdjSum` (`minAdjSum_le_p53426`,
  `maxAdjSum_p53426_le`, `not_maxAdjSum_lt_minAdjSum`).
* Dihedral invariance and exact global characterization of the minimizers of `adjSqSum` and
  maximizers of `nonAdjSqSum` (`adjSqSum_mul_dihedral`, `prop_min_coeff_x2`,
  `prop_max_nonAdjSqSum`).
* Strict minimality of the constant-term contribution on the family of `p53426`
  (`betaDiff_p53426_lt`, `prop_min_coeff_cst`, `prop_min_coeff_cst_canonical`).
-/

public section

namespace Papers.arxiv_2512_17399

/-! ### Largest-root comparison for real monic polynomials -/

/-- First largest-root comparison criterion: if `g` is a real monic polynomial with largest real
root `tg`, `tf` is a real root of `f`, and `(f - g).eval tf > 0`, then `tf < tg`. -/
theorem lemma_trivial_one {f g : Polynomial ℝ} {tf tg : ℝ}
    (hg_monic : g.Monic) (hf_root : f.eval tf = 0)
    (hg_root : g.eval tg = 0) (hg_max : ∀ t, g.eval t = 0 → t ≤ tg)
    (hpos : 0 < (f - g).eval tf) : tf < tg := by
  have hg_neg : g.eval tf < 0 := by
    rw [Polynomial.eval_sub, hf_root] at hpos
    linarith
  have hdeg_pos : 0 < g.degree := by
    by_contra hle
    have hnd : g.natDegree = 0 := by
      rcases eq_or_ne g 0 with rfl | hne
      · simp
      · have : g.degree ≤ 0 := le_of_not_gt hle
        rw [Polynomial.degree_eq_natDegree hne] at this
        exact Nat.eq_zero_of_le_zero (WithBot.coe_le_coe.mp this)
    have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hnd
    rw [hg1, Polynomial.eval_one] at hg_root
    norm_num at hg_root
  have htend : Filter.Tendsto (fun t ↦ g.eval t) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos
      (by simp [hg_monic.leadingCoeff])
  have hev : ∀ᶠ t in Filter.atTop, 0 < g.eval t :=
    htend.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨M, hMpos, hMgt⟩ := (hev.and (Filter.eventually_gt_atTop tf)).exists
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g.eval tf) (g.eval M) := ⟨hg_neg.le, hMpos.le⟩
  obtain ⟨r, hr_mem, hr_zero⟩ :=
    intermediate_value_Icc hMgt.le (Polynomial.continuousOn (p := g)) h0_mem
  have htf_lt_r : tf < r := lt_of_le_of_ne hr_mem.1 (by rintro rfl; linarith)
  exact lt_of_lt_of_le htf_lt_r (hg_max r hr_zero)

/-- Second largest-root comparison criterion: if `g` is a real monic polynomial with largest real
root `tg`, `tf` is a real root of `f`, and `(f - g).eval t > 0` for all `t ≥ tg`, then
`tf < tg`. -/
theorem lemma_trivial_two {f g : Polynomial ℝ} {tf tg : ℝ}
    (hg_monic : g.Monic) (hf_root : f.eval tf = 0)
    (hg_root : g.eval tg = 0) (hg_max : ∀ t, g.eval t = 0 → t ≤ tg)
    (hpos : ∀ t, tg ≤ t → 0 < (f - g).eval t) : tf < tg := by
  by_contra hle
  have hlt := lemma_trivial_one hg_monic hf_root hg_root hg_max (hpos tf (le_of_not_gt hle))
  linarith

/-! ### Squared-weight partition identity and index-bound counterexample -/

/-- `nonAdjSqSum a 1` equals the double sum over pairs `i < j` with `2 ≤ j - i ≤ 4`. -/
theorem nonAdjSqSum_one_eq_sum_pairs (a : Fin 6 → ℝ) :
    nonAdjSqSum a 1 =
      ∑ i : Fin 6, ∑ j : Fin 6,
        if i < j ∧ 2 ≤ j.val - i.val ∧ j.val - i.val ≤ 4 then a i ^ 2 * a j ^ 2 else 0 := by
  simp only [nonAdjSqSum_def, Equiv.Perm.coe_one, id_eq, Fin.sum_univ_six]
  norm_num
  ring

/-- Squared-weight partition identity for the identity permutation. -/
theorem lemma_id_remar_id (a : Fin 6 → ℝ) :
    2 * (nonAdjSqSum a 1 + adjSqSum a 1) =
      (∑ i : Fin 6, a i ^ 2) ^ 2 - ∑ i : Fin 6, a i ^ 4 := by
  simp only [nonAdjSqSum_def, adjSqSum_def, Equiv.Perm.coe_one, id_eq, Fin.sum_univ_six]
  norm_num [Fin.reduceAdd]
  ring

/-- Squared-weight partition identity for an arbitrary permutation `σ ∈ S_6`. -/
theorem lemma_id_remar (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    2 * (nonAdjSqSum a σ + adjSqSum a σ) =
      (∑ i : Fin 6, a i ^ 2) ^ 2 - ∑ i : Fin 6, a i ^ 4 := by
  have h1 : nonAdjSqSum a σ = nonAdjSqSum (a ∘ σ) 1 := by
    simp [nonAdjSqSum_def]
  have h2 : adjSqSum a σ = adjSqSum (a ∘ σ) 1 := by
    simp [adjSqSum_def]
  rw [h1, h2, lemma_id_remar_id (a ∘ σ)]
  have hs2 : ∑ i : Fin 6, (a ∘ σ) i ^ 2 = ∑ i : Fin 6, a i ^ 2 :=
    Equiv.sum_comp σ (fun i : Fin 6 ↦ a i ^ 2)
  have hs4 : ∑ i : Fin 6, (a ∘ σ) i ^ 4 = ∑ i : Fin 6, a i ^ 4 :=
    Equiv.sum_comp σ (fun i : Fin 6 ↦ a i ^ 4)
  rw [hs2, hs4]

/-- Comparing `nonAdjSqSum` is order-reversing relative to `adjSqSum`. -/
theorem nonAdjSqSum_ge_iff_adjSqSum_le (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) :
    nonAdjSqSum a μ ≤ nonAdjSqSum a σ ↔ adjSqSum a σ ≤ adjSqSum a μ := by
  have hσ := lemma_id_remar a σ
  have hμ := lemma_id_remar a μ
  constructor <;> intro h <;> linarith

/-- Strict comparison of `nonAdjSqSum` is order-reversing relative to `adjSqSum`. -/
theorem nonAdjSqSum_lt_iff_adjSqSum_lt (a : Fin 6 → ℝ) (σ μ : Equiv.Perm (Fin 6)) :
    nonAdjSqSum a μ < nonAdjSqSum a σ ↔ adjSqSum a σ < adjSqSum a μ := by
  have hσ := lemma_id_remar a σ
  have hμ := lemma_id_remar a μ
  constructor <;> intro h <;> linarith

/-- Counterexample showing that replacing the upper bound `j - i ≤ 4` by `j - i ≤ 5` in the
squared-weight partition identity double-counts the cyclic pair `(0, 5)` and falsifies the
identity on the valid weight sequence `(1, 2, 3, 4, 5, 6)`. -/
theorem lemma_id_remar_literal_upper_five_false :
    let a : Fin 6 → ℝ := fun i ↦ (i.val : ℝ) + 1
    IsValidWeights a ∧
      2 * ((∑ i : Fin 6, ∑ j : Fin 6,
        if i < j ∧ 2 ≤ j.val - i.val ∧ j.val - i.val ≤ 5 then a i ^ 2 * a j ^ 2 else 0) +
        adjSqSum a 1) ≠
      (∑ i : Fin 6, a i ^ 2) ^ 2 - ∑ i : Fin 6, a i ^ 4 := by
  refine ⟨isValidWeights_iff.mpr ⟨fun i ↦ by positivity, fun i j hij ↦ ?_⟩, ?_⟩
  · have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · simp only [adjSqSum_def, Equiv.Perm.coe_one, id_eq, Fin.sum_univ_six]
    norm_num [Fin.reduceAdd]

/-! ### Algebraic minimization within the 10 odd-position families -/

/-- Explicit 6-term count of cyclic adjacent edges `(i, i + 1)` with `p ≤ v i` and
`q ≤ v (i + 1)`. -/
private def adjPairCount (v : Fin 6 → Fin 6) (p q : Fin 6) : ℕ :=
  (if p ≤ v 0 ∧ q ≤ v 1 then 1 else 0) +
  (if p ≤ v 1 ∧ q ≤ v 2 then 1 else 0) +
  (if p ≤ v 2 ∧ q ≤ v 3 then 1 else 0) +
  (if p ≤ v 3 ∧ q ≤ v 4 then 1 else 0) +
  (if p ≤ v 4 ∧ q ≤ v 5 then 1 else 0) +
  (if p ≤ v 5 ∧ q ≤ v 0 then 1 else 0)

/-- Upper-triangular symmetrized integer coefficient of `r p * r q` in `adjSqSum`. -/
private def quadCoeff (v : Fin 6 → Fin 6) (p q : Fin 6) : ℤ :=
  if p < q then ((adjPairCount v p q + adjPairCount v q p : ℕ) : ℤ)
  else if p = q then (adjPairCount v p p : ℤ)
  else 0

/-- Increment variables `r 0 = a 0 ^ 2`, `r (k + 1) = a (k + 1) ^ 2 - a k ^ 2`. -/
private def sqIncrements (a : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => a 0 ^ 2
  | ⟨k + 1, hk⟩ => a ⟨k + 1, hk⟩ ^ 2 - a ⟨k, by omega⟩ ^ 2

/-- Telescoping identity expressing `a k ^ 2` as the partial sum of `sqIncrements a`. -/
private theorem sq_eq_sum_sqIncrements (a : Fin 6 → ℝ) (k : Fin 6) :
    a k ^ 2 = ∑ p : Fin 6, if p ≤ k then sqIncrements a p else 0 := by
  fin_cases k <;> simp [Fin.sum_univ_six, sqIncrements]

/-- Nonnegativity of `sqIncrements a p` for all `p : Fin 6`. -/
private theorem sqIncrements_nonneg {a : Fin 6 → ℝ} (ha : IsValidWeights a) (p : Fin 6) :
    0 ≤ sqIncrements a p := by
  have ⟨hnn, hsm⟩ := isValidWeights_iff.mp ha
  rcases p with ⟨_ | k, hk⟩
  · simp only [sqIncrements]; positivity
  · simp only [sqIncrements]
    have hlt : a ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ :=
      hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have h0 : 0 ≤ a ⟨k, by omega⟩ := hnn _
    nlinarith

/-- Strict positivity of `sqIncrements a p` for every `0 < p`. -/
private theorem sqIncrements_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a) {p : Fin 6}
    (hp : 0 < p) : 0 < sqIncrements a p := by
  have ⟨hnn, hsm⟩ := isValidWeights_iff.mp ha
  rcases p with ⟨_ | k, hk⟩
  · exact absurd hp (lt_irrefl _)
  · simp only [sqIncrements]
    have hlt : a ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ :=
      hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have h0 : 0 ≤ a ⟨k, by omega⟩ := hnn _
    nlinarith

/-- Expansion of `adjSqSum a σ` in the symmetric quadratic basis `sqIncrements a`. -/
private theorem adjSqSum_eq_quadForm (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    adjSqSum a σ =
      ∑ p : Fin 6, ∑ q : Fin 6,
        (quadCoeff σ p q : ℝ) * (sqIncrements a p * sqIncrements a q) := by
  have h1 : adjSqSum a σ =
      ∑ p : Fin 6, ∑ q : Fin 6,
        (adjPairCount σ p q : ℝ) * (sqIncrements a p * sqIncrements a q) := by
    rw [adjSqSum_def]
    calc
      ∑ i : Fin 6, a (σ i) ^ 2 * a (σ (i + 1)) ^ 2
        = ∑ i : Fin 6, (∑ p : Fin 6, if p ≤ σ i then sqIncrements a p else 0) *
            (∑ q : Fin 6, if q ≤ σ (i + 1) then sqIncrements a q else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq_eq_sum_sqIncrements, sq_eq_sum_sqIncrements]
      _ = ∑ i : Fin 6, ∑ p : Fin 6, ∑ q : Fin 6,
            (if p ≤ σ i ∧ q ≤ σ (i + 1) then (1 : ℝ) else 0) *
              (sqIncrements a p * sqIncrements a q) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs <;> simp_all
      _ = ∑ p : Fin 6, ∑ q : Fin 6,
            (∑ i : Fin 6, if p ≤ σ i ∧ q ≤ σ (i + 1) then (1 : ℝ) else 0) *
              (sqIncrements a p * sqIncrements a q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ p : Fin 6, ∑ q : Fin 6,
            (adjPairCount σ p q : ℝ) * (sqIncrements a p * sqIncrements a q) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1
          simp only [adjPairCount, Fin.sum_univ_six, Nat.cast_add]
          norm_num [Fin.reduceAdd]
  rw [h1]
  have hsym : ∀ f : Fin 6 → Fin 6 → ℝ, ∀ r : Fin 6 → ℝ,
      ∑ p : Fin 6, ∑ q : Fin 6, f p q * (r p * r q) =
        ∑ p : Fin 6, ∑ q : Fin 6,
          (if p < q then f p q + f q p else if p = q then f p p else 0) * (r p * r q) := by
    intro f r
    simp only [Fin.sum_univ_six]
    norm_num
    ring
  rw [hsym (fun p q ↦ (adjPairCount σ p q : ℝ)) (sqIncrements a)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [quadCoeff]
  split_ifs <;> push_cast <;> rfl

/-- Boolean test that `![0, v1, v2, v3, v4, v5]` is a canonical representative of $S_6 / H_6$. -/
private def isCanTuple (v1 v5 v2 v3 v4 : Fin 6) : Bool :=
  decide (v1 ≠ 0) && decide (v1 < v5) &&
  decide (v2 ≠ 0) && decide (v2 ≠ v1) && decide (v2 ≠ v5) &&
  decide (v3 ≠ 0) && decide (v3 ≠ v1) && decide (v3 ≠ v5) && decide (v3 ≠ v2) &&
  decide (v4 ≠ 0) && decide (v4 ≠ v1) && decide (v4 ≠ v5) && decide (v4 ≠ v2) && decide (v4 ≠ v3)

/-- Reduction from a predicate on canonical representatives `μ ∈ S_6` to its 5-tuple of values. -/
private theorem forall_canonicalRep_of_vec (P : (Fin 6 → Fin 6) → Prop)
    (h : ∀ v1 v5 v2 v3 v4 : Fin 6,
      isCanTuple v1 v5 v2 v3 v4 = true → P ![0, v1, v2, v3, v4, v5])
    (μ : Equiv.Perm (Fin 6)) (hμ : IsCanonicalRep μ) : P μ := by
  have ⟨h0, h15⟩ := isCanonicalRep_iff.mp hμ
  have heq : (μ : Fin 6 → Fin 6) = ![0, μ 1, μ 2, μ 3, μ 4, μ 5] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [heq]
  have hne : ∀ i j : Fin 6, i ≠ j → μ i ≠ μ j := fun i j hij h ↦ hij (μ.injective h)
  have h15' : μ 1 < μ 5 := h15
  apply h (μ 1) (μ 5) (μ 2) (μ 3) (μ 4)
  simp only [isCanTuple, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [← h0]; exact hne 1 0 (by decide)
  · exact h15'
  · rw [← h0]; exact hne 2 0 (by decide)
  · exact hne 2 1 (by decide)
  · exact hne 2 5 (by decide)
  · rw [← h0]; exact hne 3 0 (by decide)
  · exact hne 3 1 (by decide)
  · exact hne 3 5 (by decide)
  · exact hne 3 2 (by decide)
  · rw [← h0]; exact hne 4 0 (by decide)
  · exact hne 4 1 (by decide)
  · exact hne 4 5 (by decide)
  · exact hne 4 2 (by decide)
  · exact hne 4 3 (by decide)

/-- Decidable equality of odd-position image sets for two vectors `Fin 6 → Fin 6`. -/
private def sameOddSet (u v : Fin 6 → Fin 6) : Prop :=
  ∀ x : Fin 6, (x = u 0 ∨ x = u 2 ∨ x = u 4) ↔ (x = v 0 ∨ x = v 2 ∨ x = v 4)

private instance instDecidableSameOddSet (u v : Fin 6 → Fin 6) : Decidable (sameOddSet u v) :=
  inferInstanceAs (Decidable (∀ _ : Fin 6, _))

private theorem oddIndexSet_eq_iff_sameOddSet (σ μ : Equiv.Perm (Fin 6)) :
    oddIndexSet σ = oddIndexSet μ ↔ sameOddSet σ μ := by
  simp only [oddIndexSet_def, Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton, sameOddSet]

/-- The 10 family-minimizing permutations as explicit value vectors indexed by `Fin 10`. -/
private def familyMinVec : Fin 10 → Fin 6 → Fin 6
  | 0 => ![0, 4, 2, 3, 1, 5]
  | 1 => ![0, 4, 3, 2, 1, 5]
  | 2 => ![0, 3, 4, 2, 1, 5]
  | 3 => ![0, 3, 5, 2, 1, 4]
  | 4 => ![0, 4, 3, 1, 2, 5]
  | 5 => ![0, 3, 4, 1, 2, 5]
  | 6 => ![0, 3, 5, 1, 2, 4]
  | 7 => ![0, 2, 4, 1, 3, 5]
  | 8 => ![0, 2, 5, 1, 3, 4]
  | 9 => ![0, 2, 5, 1, 4, 3]

/-- Every canonical representative shares its odd-position image set with a family minimizer. -/
private theorem exists_familyMinVec_sameOddSet :
    ∀ v1 v5 v2 v3 v4 : Fin 6,
      isCanTuple v1 v5 v2 v3 v4 = true →
      ∃ k : Fin 10, sameOddSet (familyMinVec k) ![0, v1, v2, v3, v4, v5] := by
  decide

/-- Decidable positivity certificate comparing the quadratic-form coefficients of `v` and `u`. -/
private def quadCoeffCert (u v : Fin 6 → Fin 6) : Prop :=
  sameOddSet u v → (∃ i : Fin 6, v i ≠ u i) →
    (∀ p q : Fin 6, 0 ≤ quadCoeff v p q - quadCoeff u p q) ∧
    (∃ p q : Fin 6, 0 < p ∧ 0 < q ∧ 0 < quadCoeff v p q - quadCoeff u p q)

private instance instDecidableQuadCoeffCert (u v : Fin 6 → Fin 6) :
    Decidable (quadCoeffCert u v) :=
  inferInstanceAs (Decidable (_ → _ → _ ∧ _))

/-- For every non-minimizer canonical representative `μ` in the same family as a family minimizer
`σ`, the quadratic-form coefficient differences `quadCoeff μ p q - quadCoeff σ p q` are all
nonnegative and strictly positive on at least one pair `(p, q)` with `0 < p` and `0 < q`. -/
private theorem quadCoeff_diff_cert :
    ∀ k : Fin 10, ∀ v1 v5 v2 v3 v4 : Fin 6,
      isCanTuple v1 v5 v2 v3 v4 = true →
      quadCoeffCert (familyMinVec k) ![0, v1, v2, v3, v4, v5] := by
  decide

private theorem exists_familyMinVec_eq_of_mem {σ : Equiv.Perm (Fin 6)} (hσ : σ ∈ familyMinimizers) :
    ∃ k : Fin 10, (σ : Fin 6 → Fin 6) = familyMinVec k := by
  simp only [familyMinimizers_def, Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, funext p53426_apply⟩
  · exact ⟨1, funext p54326_apply⟩
  · exact ⟨2, funext p45326_apply⟩
  · exact ⟨3, funext p46325_apply⟩
  · exact ⟨4, funext p54236_apply⟩
  · exact ⟨5, funext p45236_apply⟩
  · exact ⟨6, funext p46235_apply⟩
  · exact ⟨7, funext p35246_apply⟩
  · exact ⟨8, funext p36245_apply⟩
  · exact ⟨9, funext p36254_apply⟩

/-- Every canonical representative of $S_6 / H_6$ shares its odd-position image set with one of the
10 family minimizers in `familyMinimizers`. -/
theorem exists_familyMinimizer_same_oddIndexSet {μ : Equiv.Perm (Fin 6)}
    (hμ : IsCanonicalRep μ) :
    ∃ σ ∈ familyMinimizers, oddIndexSet σ = oddIndexSet μ := by
  have hvec : ∃ k : Fin 10, sameOddSet (familyMinVec k) μ :=
    forall_canonicalRep_of_vec (fun v ↦ ∃ k : Fin 10, sameOddSet (familyMinVec k) v)
      exists_familyMinVec_sameOddSet μ hμ
  obtain ⟨k, hk_odd⟩ := hvec
  have hpick : ∀ σ : Equiv.Perm (Fin 6), σ ∈ familyMinimizers →
      (σ : Fin 6 → Fin 6) = familyMinVec k →
      ∃ τ ∈ familyMinimizers, oddIndexSet τ = oddIndexSet μ := by
    intro σ hσ hEq
    refine ⟨σ, hσ, (oddIndexSet_eq_iff_sameOddSet σ μ).mpr ?_⟩
    simpa [hEq] using hk_odd
  fin_cases k
  · exact hpick p53426 (by simp [familyMinimizers_def]) (funext p53426_apply)
  · exact hpick p54326 (by simp [familyMinimizers_def]) (funext p54326_apply)
  · exact hpick p45326 (by simp [familyMinimizers_def]) (funext p45326_apply)
  · exact hpick p46325 (by simp [familyMinimizers_def]) (funext p46325_apply)
  · exact hpick p54236 (by simp [familyMinimizers_def]) (funext p54236_apply)
  · exact hpick p45236 (by simp [familyMinimizers_def]) (funext p45236_apply)
  · exact hpick p46235 (by simp [familyMinimizers_def]) (funext p46235_apply)
  · exact hpick p35246 (by simp [familyMinimizers_def]) (funext p35246_apply)
  · exact hpick p36245 (by simp [familyMinimizers_def]) (funext p36245_apply)
  · exact hpick p36254 (by simp [familyMinimizers_def]) (funext p36254_apply)

/-- The 10 family minimizers in `familyMinimizers` have pairwise distinct odd-position image sets,
so each odd-position family has a unique minimizer. -/
theorem unique_familyMinimizer_same_oddIndexSet {σ₁ σ₂ : Equiv.Perm (Fin 6)}
    (h₁ : σ₁ ∈ familyMinimizers) (h₂ : σ₂ ∈ familyMinimizers)
    (hodd : oddIndexSet σ₁ = oddIndexSet σ₂) : σ₁ = σ₂ := by
  simp only [familyMinimizers_def, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (simp only [oddIndexSet_def, p53426_apply, p54326_apply, p45326_apply, p46325_apply,
        p54236_apply, p45236_apply, p46235_apply, p35246_apply, p36245_apply,
        p36254_apply] at hodd; exact absurd hodd (by decide))

/-- Strict algebraic core of family minimization: within each of the 10 odd-position families, the
corresponding element of `familyMinimizers` strictly minimizes `adjSqSum a` over all other
canonical representatives in that family. -/
theorem adjSqSum_familyMinimizer_lt {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hσ : σ ∈ familyMinimizers) (hμ : IsCanonicalRep μ)
    (hodd : oddIndexSet σ = oddIndexSet μ) (hne : μ ≠ σ) :
    adjSqSum a σ < adjSqSum a μ := by
  have hdiff : ∃ i : Fin 6, μ i ≠ σ i := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨k, hk⟩ := exists_familyMinVec_eq_of_mem hσ
  have hcert :
      (∀ p q : Fin 6, 0 ≤ quadCoeff μ p q - quadCoeff σ p q) ∧
      (∃ p q : Fin 6, 0 < p ∧ 0 < q ∧ 0 < quadCoeff μ p q - quadCoeff σ p q) := by
    have hcert' := forall_canonicalRep_of_vec (quadCoeffCert (familyMinVec k))
      (quadCoeff_diff_cert k) μ hμ
    rw [← hk] at hcert'
    exact hcert' ((oddIndexSet_eq_iff_sameOddSet σ μ).mp hodd) hdiff
  obtain ⟨hnn, p₀, q₀, hp₀, hq₀, hpos⟩ := hcert
  have hsub : adjSqSum a μ - adjSqSum a σ =
      ∑ p : Fin 6, ∑ q : Fin 6,
        ((quadCoeff μ p q - quadCoeff σ p q : ℤ) : ℝ) *
          (sqIncrements a p * sqIncrements a q) := by
    rw [adjSqSum_eq_quadForm a μ, adjSqSum_eq_quadForm a σ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    push_cast
    ring
  have hterm_nn : ∀ p q : Fin 6,
      0 ≤ ((quadCoeff μ p q - quadCoeff σ p q : ℤ) : ℝ) *
        (sqIncrements a p * sqIncrements a q) := fun p q ↦
    mul_nonneg (by exact_mod_cast hnn p q)
      (mul_nonneg (sqIncrements_nonneg ha p) (sqIncrements_nonneg ha q))
  have hterm_pos :
      0 < ((quadCoeff μ p₀ q₀ - quadCoeff σ p₀ q₀ : ℤ) : ℝ) *
        (sqIncrements a p₀ * sqIncrements a q₀) :=
    mul_pos (by exact_mod_cast hpos)
      (mul_pos (sqIncrements_pos ha hp₀) (sqIncrements_pos ha hq₀))
  have hsum_pos :
      0 < ∑ p : Fin 6, ∑ q : Fin 6,
        ((quadCoeff μ p q - quadCoeff σ p q : ℤ) : ℝ) *
          (sqIncrements a p * sqIncrements a q) := by
    refine Finset.sum_pos' (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hterm_nn p q)
      ⟨p₀, Finset.mem_univ p₀, ?_⟩
    exact Finset.sum_pos' (fun q _ ↦ hterm_nn p₀ q) ⟨q₀, Finset.mem_univ q₀, hterm_pos⟩
  linarith

/-- Non-strict algebraic core of family minimization: within each odd-position family, the
corresponding element of `familyMinimizers` minimizes `adjSqSum a`. -/
theorem adjSqSum_familyMinimizer_le {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ μ : Equiv.Perm (Fin 6)} (hσ : σ ∈ familyMinimizers) (hμ : IsCanonicalRep μ)
    (hodd : oddIndexSet σ = oddIndexSet μ) :
    adjSqSum a σ ≤ adjSqSum a μ := by
  rcases eq_or_ne μ σ with rfl | hne
  · exact le_rfl
  · exact (adjSqSum_familyMinimizer_lt ha hσ hμ hodd hne).le

/-! ### Impossibility of separating `maxAdjSum` and `minAdjSum` -/

/-- Exact value of `minAdjSum a p53426` for valid weights `a`. -/
theorem minAdjSum_p53426 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    minAdjSum a p53426 = min (a 0 + a 4) (a 1 + a 3) := by
  have hm := (isValidWeights_iff.mp ha).2.monotone
  have h01 : a 0 ≤ a 1 := hm (by decide)
  have h12 : a 1 ≤ a 2 := hm (by decide)
  have h23 : a 2 ≤ a 3 := hm (by decide)
  have h34 : a 3 ≤ a 4 := hm (by decide)
  have h45 : a 4 ≤ a 5 := hm (by decide)
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa [p53426_apply] using minAdjSum_le a p53426 0
    · simpa [p53426_apply, add_comm] using minAdjSum_le a p53426 3
  · rw [le_minAdjSum_iff]
    have hp0 : p53426 0 = 0 := by simp [p53426_apply]
    have hp1 : p53426 1 = 4 := by simp [p53426_apply]
    have hp2 : p53426 2 = 2 := by simp [p53426_apply]
    have hp3 : p53426 3 = 3 := by simp [p53426_apply]
    have hp4 : p53426 4 = 1 := by simp [p53426_apply]
    have hp5 : p53426 5 = 5 := by simp [p53426_apply]
    intro i
    rw [min_le_iff]
    fin_cases i
    · left; change a 0 + a 4 ≤ a (p53426 0) + a (p53426 1); rw [hp0, hp1]
    · right; change a 1 + a 3 ≤ a (p53426 1) + a (p53426 2); rw [hp1, hp2]; linarith
    · right; change a 1 + a 3 ≤ a (p53426 2) + a (p53426 3); rw [hp2, hp3]; linarith
    · right; change a 1 + a 3 ≤ a (p53426 3) + a (p53426 4); rw [hp3, hp4]; linarith
    · right; change a 1 + a 3 ≤ a (p53426 4) + a (p53426 5); rw [hp4, hp5]; linarith
    · left; change a 0 + a 4 ≤ a (p53426 5) + a (p53426 0); rw [hp5, hp0]; linarith

/-- Exact value of `maxAdjSum a p53426` for valid weights `a`. -/
theorem maxAdjSum_p53426 {a : Fin 6 → ℝ} (ha : IsValidWeights a) :
    maxAdjSum a p53426 = max (a 5 + a 1) (a 4 + a 2) := by
  have hm := (isValidWeights_iff.mp ha).2.monotone
  have h01 : a 0 ≤ a 1 := hm (by decide)
  have h12 : a 1 ≤ a 2 := hm (by decide)
  have h23 : a 2 ≤ a 3 := hm (by decide)
  have h34 : a 3 ≤ a 4 := hm (by decide)
  have h45 : a 4 ≤ a 5 := hm (by decide)
  apply le_antisymm
  · rw [maxAdjSum_le_iff]
    have hp0 : p53426 0 = 0 := by simp [p53426_apply]
    have hp1 : p53426 1 = 4 := by simp [p53426_apply]
    have hp2 : p53426 2 = 2 := by simp [p53426_apply]
    have hp3 : p53426 3 = 3 := by simp [p53426_apply]
    have hp4 : p53426 4 = 1 := by simp [p53426_apply]
    have hp5 : p53426 5 = 5 := by simp [p53426_apply]
    intro i
    rw [le_max_iff]
    fin_cases i
    · right; change a (p53426 0) + a (p53426 1) ≤ a 4 + a 2; rw [hp0, hp1]; linarith
    · right; change a (p53426 1) + a (p53426 2) ≤ a 4 + a 2; rw [hp1, hp2]
    · right; change a (p53426 2) + a (p53426 3) ≤ a 4 + a 2; rw [hp2, hp3]; linarith
    · right; change a (p53426 3) + a (p53426 4) ≤ a 4 + a 2; rw [hp3, hp4]; linarith
    · left; change a (p53426 4) + a (p53426 5) ≤ a 5 + a 1; rw [hp4, hp5]; linarith
    · left; change a (p53426 5) + a (p53426 0) ≤ a 5 + a 1; rw [hp5, hp0]; linarith
  · refine max_le ?_ ?_
    · simpa [p53426_apply, add_comm] using le_maxAdjSum a p53426 4
    · simpa [p53426_apply] using le_maxAdjSum a p53426 1

/-- Every vertex of the 6-cycle has two distinct neighbors. -/
private theorem fin6_add_one_ne_sub_one (x : Fin 6) : x + 1 ≠ x - 1 := by
  revert x
  decide

/-- Two distinct vertices of the 6-cycle cannot have the exact same pair of neighbors. -/
private theorem fin6_neighbors_ne (k m : Fin 6) (hkm : k ≠ m) :
    ¬ ((k + 1 = m + 1 ∨ k + 1 = m - 1) ∧ (k - 1 = m + 1 ∨ k - 1 = m - 1)) := by
  revert k m hkm
  decide

/-- The permutation `p53426` maximizes `minAdjSum a` over all `μ ∈ S_6`. -/
theorem minAdjSum_le_p53426 {a : Fin 6 → ℝ} (ha : IsValidWeights a) (μ : Equiv.Perm (Fin 6)) :
    minAdjSum a μ ≤ minAdjSum a p53426 := by
  rw [minAdjSum_p53426 ha, le_min_iff]
  have hm := (isValidWeights_iff.mp ha).2.monotone
  set k := μ.symm 0
  have hk : μ k = 0 := μ.apply_symm_apply 0
  have hne_kn : k + 1 ≠ k - 1 := fin6_add_one_ne_sub_one k
  constructor
  · by_cases h1 : μ (k + 1) ≤ 4
    · calc minAdjSum a μ ≤ a (μ k) + a (μ (k + 1)) := minAdjSum_le a μ k
        _ ≤ a 0 + a 4 := by rw [hk]; linarith [hm h1]
    · have h2 : μ (k - 1) ≤ 4 := by
        have h5 : μ (k + 1) = 5 := by have : 4 < μ (k + 1) := lt_of_not_ge h1; omega
        have hdiff : μ (k - 1) ≠ 5 := by
          rw [← h5]; exact fun h ↦ hne_kn (μ.injective h).symm
        omega
      calc minAdjSum a μ ≤ a (μ (k - 1)) + a (μ ((k - 1) + 1)) := minAdjSum_le a μ (k - 1)
        _ = a (μ (k - 1)) + a 0 := by simp [hk]
        _ ≤ a 0 + a 4 := by linarith [hm h2]
  · set m := μ.symm 1
    have hmv : μ m = 1 := μ.apply_symm_apply 1
    have hkm : k ≠ m := fun h ↦ by
      have : (0 : Fin 6) = 1 := by rw [← hk, h, hmv]
      exact absurd this (by decide)
    have hne_mn : m + 1 ≠ m - 1 := fin6_add_one_ne_sub_one m
    by_cases hk1 : μ (k + 1) ≤ 3
    · calc minAdjSum a μ ≤ a (μ k) + a (μ (k + 1)) := minAdjSum_le a μ k
        _ ≤ a 1 + a 3 := by rw [hk]; linarith [hm (show (0 : Fin 6) ≤ 1 by decide), hm hk1]
    · by_cases hk2 : μ (k - 1) ≤ 3
      · calc minAdjSum a μ ≤ a (μ (k - 1)) + a (μ ((k - 1) + 1)) := minAdjSum_le a μ (k - 1)
          _ = a (μ (k - 1)) + a 0 := by simp [hk]
          _ ≤ a 1 + a 3 := by linarith [hm (show (0 : Fin 6) ≤ 1 by decide), hm hk2]
      · by_cases hm1 : μ (m + 1) ≤ 3
        · calc minAdjSum a μ ≤ a (μ m) + a (μ (m + 1)) := minAdjSum_le a μ m
            _ ≤ a 1 + a 3 := by rw [hmv]; linarith [hm hm1]
        · by_cases hm2 : μ (m - 1) ≤ 3
          · calc minAdjSum a μ ≤ a (μ (m - 1)) + a (μ ((m - 1) + 1)) := minAdjSum_le a μ (m - 1)
              _ = a (μ (m - 1)) + a 1 := by simp [hmv]
              _ ≤ a 1 + a 3 := by linarith [hm hm2]
          · exfalso
            have h45 : ∀ x : Fin 6, ¬ x ≤ 3 → x = 4 ∨ x = 5 := fun x hx ↦ by omega
            have hmem : ∀ y : Fin 6, μ y = 4 ∨ μ y = 5 → y = m + 1 ∨ y = m - 1 := by
              intro y hy
              rcases h45 _ hm1 with hm14 | hm15 <;> rcases h45 _ hm2 with hm24 | hm25
              · exact absurd (μ.injective (hm14.trans hm24.symm)) hne_mn
              · rcases hy with hy4 | hy5
                · left; exact μ.injective (hy4.trans hm14.symm)
                · right; exact μ.injective (hy5.trans hm25.symm)
              · rcases hy with hy4 | hy5
                · right; exact μ.injective (hy4.trans hm24.symm)
                · left; exact μ.injective (hy5.trans hm15.symm)
              · exact absurd (μ.injective (hm15.trans hm25.symm)) hne_mn
            exact fin6_neighbors_ne k m hkm ⟨hmem (k + 1) (h45 _ hk1), hmem (k - 1) (h45 _ hk2)⟩

/-- The permutation `p53426` minimizes `maxAdjSum a` over all `σ ∈ S_6`. -/
theorem maxAdjSum_p53426_le {a : Fin 6 → ℝ} (ha : IsValidWeights a) (σ : Equiv.Perm (Fin 6)) :
    maxAdjSum a p53426 ≤ maxAdjSum a σ := by
  rw [maxAdjSum_p53426 ha, max_le_iff]
  have hm := (isValidWeights_iff.mp ha).2.monotone
  set k := σ.symm 5
  have hk : σ k = 5 := σ.apply_symm_apply 5
  have hne_kn : k + 1 ≠ k - 1 := fin6_add_one_ne_sub_one k
  constructor
  · by_cases h1 : 1 ≤ σ (k + 1)
    · calc a 5 + a 1 ≤ a (σ k) + a (σ (k + 1)) := by rw [hk]; linarith [hm h1]
        _ ≤ maxAdjSum a σ := le_maxAdjSum a σ k
    · have h2 : 1 ≤ σ (k - 1) := by
        have h0 : σ (k + 1) = 0 := by omega
        have hdiff : σ (k - 1) ≠ 0 := by
          rw [← h0]; exact fun h ↦ hne_kn (σ.injective h).symm
        omega
      calc a 5 + a 1 ≤ a (σ (k - 1)) + a (σ ((k - 1) + 1)) := by simp [hk]; linarith [hm h2]
        _ ≤ maxAdjSum a σ := le_maxAdjSum a σ (k - 1)
  · set m := σ.symm 4
    have hmv : σ m = 4 := σ.apply_symm_apply 4
    have hkm : k ≠ m := fun h ↦ by
      have : (5 : Fin 6) = 4 := by rw [← hk, h, hmv]
      exact absurd this (by decide)
    have hne_mn : m + 1 ≠ m - 1 := fin6_add_one_ne_sub_one m
    by_cases hk1 : 2 ≤ σ (k + 1)
    · calc a 4 + a 2 ≤ a (σ k) + a (σ (k + 1)) := by
            rw [hk]; linarith [hm (show (4 : Fin 6) ≤ 5 by decide), hm hk1]
        _ ≤ maxAdjSum a σ := le_maxAdjSum a σ k
    · by_cases hk2 : 2 ≤ σ (k - 1)
      · calc a 4 + a 2 ≤ a (σ (k - 1)) + a (σ ((k - 1) + 1)) := by
              simp [hk]; linarith [hm (show (4 : Fin 6) ≤ 5 by decide), hm hk2]
          _ ≤ maxAdjSum a σ := le_maxAdjSum a σ (k - 1)
      · by_cases hm1 : 2 ≤ σ (m + 1)
        · calc a 4 + a 2 ≤ a (σ m) + a (σ (m + 1)) := by rw [hmv]; linarith [hm hm1]
            _ ≤ maxAdjSum a σ := le_maxAdjSum a σ m
        · by_cases hm2 : 2 ≤ σ (m - 1)
          · calc a 4 + a 2 ≤ a (σ (m - 1)) + a (σ ((m - 1) + 1)) := by simp [hmv]; linarith [hm hm2]
              _ ≤ maxAdjSum a σ := le_maxAdjSum a σ (m - 1)
          · exfalso
            have h01 : ∀ x : Fin 6, ¬ 2 ≤ x → x = 0 ∨ x = 1 := fun x hx ↦ by omega
            have hmem : ∀ y : Fin 6, σ y = 0 ∨ σ y = 1 → y = m + 1 ∨ y = m - 1 := by
              intro y hy
              rcases h01 _ hm1 with hm10 | hm11 <;> rcases h01 _ hm2 with hm20 | hm21
              · exact absurd (σ.injective (hm10.trans hm20.symm)) hne_mn
              · rcases hy with hy0 | hy1
                · left; exact σ.injective (hy0.trans hm10.symm)
                · right; exact σ.injective (hy1.trans hm21.symm)
              · rcases hy with hy0 | hy1
                · right; exact σ.injective (hy0.trans hm20.symm)
                · left; exact σ.injective (hy1.trans hm11.symm)
              · exact absurd (σ.injective (hm11.trans hm21.symm)) hne_mn
            exact fin6_neighbors_ne k m hkm ⟨hmem (k + 1) (h01 _ hk1), hmem (k - 1) (h01 _ hk2)⟩

/-- For all valid weights `a` and permutations `σ, μ ∈ S_6`, `minAdjSum a μ ≤ maxAdjSum a σ`. -/
theorem minAdjSum_le_maxAdjSum {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ μ : Equiv.Perm (Fin 6)) : minAdjSum a μ ≤ maxAdjSum a σ := by
  have h02 : a 0 ≤ a 2 := (isValidWeights_iff.mp ha).2.monotone (by decide)
  calc minAdjSum a μ ≤ minAdjSum a p53426 := minAdjSum_le_p53426 ha μ
    _ = min (a 0 + a 4) (a 1 + a 3) := minAdjSum_p53426 ha
    _ ≤ a 0 + a 4 := min_le_left _ _
    _ ≤ a 4 + a 2 := by linarith
    _ ≤ max (a 5 + a 1) (a 4 + a 2) := le_max_right _ _
    _ = maxAdjSum a p53426 := (maxAdjSum_p53426 ha).symm
    _ ≤ maxAdjSum a σ := maxAdjSum_p53426_le ha σ

/-- Impossibility of the strict Gershgorin separation `maxAdjSum a σ < minAdjSum a μ`. -/
theorem not_maxAdjSum_lt_minAdjSum {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ μ : Equiv.Perm (Fin 6)) : ¬ (maxAdjSum a σ < minAdjSum a μ) :=
  not_lt.mpr (minAdjSum_le_maxAdjSum ha σ μ)

/-! ### Dihedral invariance and global minimization of `adjSqSum` -/

/-- `adjSqSum` is right-invariant under the dihedral subgroup $H_6$. -/
theorem adjSqSum_mul_dihedral (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6))
    {h : Equiv.Perm (Fin 6)} (hh : h ∈ dihedralSubgroup 6) :
    adjSqSum a (σ * h) = adjSqSum a σ := by
  rw [dihedralSubgroup_def] at hh
  revert σ
  refine Subgroup.closure_induction (p := fun h _ ↦ ∀ σ, adjSqSum a (σ * h) = adjSqSum a σ)
    ?_ ?_ ?_ ?_ hh
  · intro x hx σ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp only [adjSqSum_def, Equiv.Perm.coe_mul, Function.comp_apply, cyclePerm_apply,
        Fin.sum_univ_six]
      norm_num [Fin.reduceAdd, Fin.reduceSub]
      rw [show (-1 : Fin 6) = 5 from rfl]
      ring
    · simp only [adjSqSum_def, Equiv.Perm.coe_mul, Function.comp_apply, reflectPerm_apply,
        Fin.sum_univ_six]
      norm_num [Fin.reduceAdd, Fin.rev]
      ring
  · intro σ; simp
  · intro x y _ _ hx hy σ
    rw [← mul_assoc, hy, hx]
  · intro x _ hx σ
    have := hx (σ * x⁻¹)
    simpa [mul_assoc] using this.symm

/-- Every permutation `σ ∈ S_6` lies in the same right $H_6$-coset as a canonical
representative. -/
theorem exists_dihedral_isCanonicalRep (σ : Equiv.Perm (Fin 6)) :
    ∃ h ∈ dihedralSubgroup 6, IsCanonicalRep (σ * h) := by
  set k := σ.symm 0
  have hcyc : (cyclePerm 6)⁻¹ ∈ dihedralSubgroup 6 :=
    Subgroup.inv_mem _ (cyclePerm_mem_dihedralSubgroup 6)
  have h1_mem : (cyclePerm 6)⁻¹ ^ k.val ∈ dihedralSubgroup 6 :=
    Subgroup.pow_mem _ hcyc k.val
  have hof_succ : ∀ m : ℕ, Fin.ofNat 6 (m + 1) = Fin.ofNat 6 m + 1 := fun m ↦ by
    apply Fin.ext
    change (m + 1) % 6 = (m % 6 + 1) % 6
    simp [Nat.add_mod]
  have hpow_apply : ∀ m : ℕ, ∀ i : Fin 6, ((cyclePerm 6)⁻¹ ^ m) i = i + Fin.ofNat 6 m := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      have hinv : (cyclePerm 6)⁻¹ i = i + 1 := by
        apply (cyclePerm 6).injective
        simp [cyclePerm_apply]
      rw [hinv, hof_succ, add_assoc, add_comm (1 : Fin 6)]
  set τ := σ * (cyclePerm 6)⁻¹ ^ k.val
  have hτ0 : τ 0 = 0 := by
    have hofk : Fin.ofNat 6 k.val = k := by
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]
    simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, hpow_apply, zero_add, hofk,
      k, Equiv.apply_symm_apply]
  have hne : τ (1 : Fin 6) ≠ τ (-(1 : Fin 6)) := fun h ↦
    absurd (τ.injective h) (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨(cyclePerm 6)⁻¹ ^ k.val, h1_mem, isCanonicalRep_iff.mpr ⟨hτ0, hlt⟩⟩
  · set r0 : Equiv.Perm (Fin 6) := reflectPerm 6 * cyclePerm 6
    have hr0_mem : r0 ∈ dihedralSubgroup 6 :=
      Subgroup.mul_mem _ (reflectPerm_mem_dihedralSubgroup 6) (cyclePerm_mem_dihedralSubgroup 6)
    have hr0_0 : r0 0 = 0 := by
      simp only [r0, Equiv.Perm.coe_mul, Function.comp_apply, reflectPerm_apply, cyclePerm_apply]
      decide
    have hr0_1 : r0 (1 : Fin 6) = -(1 : Fin 6) := by
      simp only [r0, Equiv.Perm.coe_mul, Function.comp_apply, reflectPerm_apply, cyclePerm_apply]
      decide
    have hr0_5 : r0 (-(1 : Fin 6)) = (1 : Fin 6) := by
      simp only [r0, Equiv.Perm.coe_mul, Function.comp_apply, reflectPerm_apply, cyclePerm_apply]
      decide
    refine ⟨(cyclePerm 6)⁻¹ ^ k.val * r0, Subgroup.mul_mem _ h1_mem hr0_mem,
      isCanonicalRep_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← mul_assoc]
      change τ (r0 0) = 0
      rw [hr0_0, hτ0]
    · rw [← mul_assoc]
      change τ (r0 (1 : Fin 6)) < τ (r0 (-(1 : Fin 6)))
      rw [hr0_1, hr0_5]
      exact hgt

/-- Adjacent-transposition identity for `adjSqSum`. -/
private theorem adjSqSum_sub_swap_adj (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (j : Fin 6) :
    adjSqSum a σ - adjSqSum a (σ * Equiv.swap j (j + 1)) =
      (a (σ j) ^ 2 - a (σ (j + 1)) ^ 2) * (a (σ (j - 1)) ^ 2 - a (σ (j + 2)) ^ 2) := by
  have hneg : (-1 : Fin 6) = 5 := rfl
  fin_cases j <;>
    (simp only [adjSqSum_def, Equiv.Perm.coe_mul, Function.comp_apply, Fin.sum_univ_six,
      Equiv.swap_apply_def]; norm_num [Fin.reduceAdd, Fin.reduceSub]; (try rw [hneg]); ring)

/-- Distance-2 transposition identity for `adjSqSum`. -/
private theorem adjSqSum_sub_swap_two (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) (j : Fin 6) :
    adjSqSum a σ - adjSqSum a (σ * Equiv.swap j (j + 2)) =
      (a (σ j) ^ 2 - a (σ (j + 2)) ^ 2) * (a (σ (j - 1)) ^ 2 - a (σ (j + 3)) ^ 2) := by
  have hneg : (-1 : Fin 6) = 5 := rfl
  fin_cases j <;>
    (simp only [adjSqSum_def, Equiv.Perm.coe_mul, Function.comp_apply, Fin.sum_univ_six,
      Equiv.swap_apply_def]; norm_num [Fin.reduceAdd, Fin.reduceSub]; (try rw [hneg]); ring)

/-- Strict monotonicity of `i ↦ a i ^ 2` for valid weights `a`. -/
private theorem sq_lt_sq_iff {a : Fin 6 → ℝ} (ha : IsValidWeights a) {i j : Fin 6} :
    a i ^ 2 < a j ^ 2 ↔ i < j := by
  have ⟨hnn, hsm⟩ := isValidWeights_iff.mp ha
  constructor
  · intro h
    by_contra hle
    have hge : a j ≤ a i := hsm.monotone (le_of_not_gt hle)
    have h0 : 0 ≤ a j := hnn j
    nlinarith
  · intro h
    have hlt : a i < a j := hsm h
    have h0 : 0 ≤ a i := hnn i
    nlinarith

/-- Sign deduction from `(a u^2 - a v^2) * (a w^2 - a z^2) ≤ 0` when `u < v`. -/
private theorem lt_of_prod_sq_diff_nonpos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {u v w z : Fin 6} (huv : u < v) (hwz : w ≠ z)
    (hprod : (a u ^ 2 - a v ^ 2) * (a w ^ 2 - a z ^ 2) ≤ 0) : z < w := by
  have h1 : a u ^ 2 - a v ^ 2 < 0 := sub_neg.mpr ((sq_lt_sq_iff ha).mpr huv)
  have h2 : 0 ≤ a w ^ 2 - a z ^ 2 := by nlinarith
  rcases lt_or_gt_of_ne hwz with hlt | hgt
  · exfalso
    have : a w ^ 2 < a z ^ 2 := (sq_lt_sq_iff ha).mpr hlt
    linarith
  · exact hgt

/-- Sign deduction from `(a u^2 - a v^2) * (a w^2 - a z^2) ≤ 0` when `z < w`. -/
private theorem lt_of_prod_sq_diff_nonpos' {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {u v w z : Fin 6} (hzw : z < w) (huv : u ≠ v)
    (hprod : (a u ^ 2 - a v ^ 2) * (a w ^ 2 - a z ^ 2) ≤ 0) : u < v := by
  rw [mul_comm] at hprod
  have h1 : 0 < a w ^ 2 - a z ^ 2 := sub_pos.mpr ((sq_lt_sq_iff ha).mpr hzw)
  have h2 : a u ^ 2 - a v ^ 2 ≤ 0 := by nlinarith
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hlt
  · exfalso
    have : a v ^ 2 < a u ^ 2 := (sq_lt_sq_iff ha).mpr hgt
    linarith

/-- A canonical representative minimizing `adjSqSum a` must equal `p53426`. -/
private theorem eq_p53426_of_isCanonicalRep_min_adjSqSum {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {σ : Equiv.Perm (Fin 6)} (hcan : IsCanonicalRep σ)
    (hmin : ∀ μ : Equiv.Perm (Fin 6), adjSqSum a σ ≤ adjSqSum a μ) : σ = p53426 := by
  have ⟨hσ0, h15⟩ := isCanonicalRep_iff.mp hcan
  have h15' : σ 1 < σ 5 := h15
  have hadj : ∀ j : Fin 6,
      (a (σ j) ^ 2 - a (σ (j + 1)) ^ 2) * (a (σ (j - 1)) ^ 2 - a (σ (j + 2)) ^ 2) ≤ 0 := by
    intro j
    rw [← adjSqSum_sub_swap_adj]
    linarith [hmin (σ * Equiv.swap j (j + 1))]
  have htwo : ∀ j : Fin 6,
      (a (σ j) ^ 2 - a (σ (j + 2)) ^ 2) * (a (σ (j - 1)) ^ 2 - a (σ (j + 3)) ^ 2) ≤ 0 := by
    intro j
    rw [← adjSqSum_sub_swap_two]
    linarith [hmin (σ * Equiv.swap j (j + 2))]
  have hne : ∀ i j : Fin 6, i ≠ j → σ i ≠ σ j := fun i j hij h ↦ hij (σ.injective h)
  have h0_lt : ∀ i : Fin 6, i ≠ 0 → σ 0 < σ i := by
    intro i hi
    have hne0 : σ i ≠ 0 := by rw [← hσ0]; exact hne i 0 hi
    rw [hσ0]
    exact lt_of_le_of_ne (Fin.zero_le _) hne0.symm
  have h25 : σ 2 < σ 5 :=
    lt_of_prod_sq_diff_nonpos ha (h0_lt 1 (by decide)) (hne 5 2 (by decide)) (hadj 0)
  have h41 : σ 4 < σ 1 := by
    have h' : (a (σ 4) ^ 2 - a (σ 1) ^ 2) * (a (σ 5) ^ 2 - a (σ 0) ^ 2) ≤ 0 := by
      rw [mul_comm]; simpa [Fin.reduceAdd, Fin.reduceSub] using hadj 5
    exact lt_of_prod_sq_diff_nonpos' ha (h0_lt 5 (by decide)) (hne 4 1 (by decide)) h'
  have h23 : σ 2 < σ 3 :=
    lt_of_prod_sq_diff_nonpos' ha h41 (hne 2 3 (by decide))
      (by simpa [Fin.reduceAdd, Fin.reduceSub] using hadj 2)
  have h31 : σ 3 < σ 1 := by
    have h' : (a (σ 0) ^ 2 - a (σ 4) ^ 2) * (a (σ 1) ^ 2 - a (σ 3) ^ 2) ≤ 0 := by
      rw [mul_comm]; simpa [Fin.reduceAdd, Fin.reduceSub] using htwo 1
    exact lt_of_prod_sq_diff_nonpos ha (h0_lt 4 (by decide)) (hne 1 3 (by decide)) h'
  have h42 : σ 4 < σ 2 := by
    have h' : (a (σ 1) ^ 2 - a (σ 5) ^ 2) * (a (σ 2) ^ 2 - a (σ 4) ^ 2) ≤ 0 := by
      rw [mul_comm]; simpa [Fin.reduceAdd, Fin.reduceSub] using htwo 2
    exact lt_of_prod_sq_diff_nonpos ha h15' (hne 2 4 (by decide)) h'
  have h04 : σ 0 < σ 4 := h0_lt 4 (by decide)
  have hv0 : (σ 0).val = 0 := congrArg Fin.val hσ0
  have hlt04 : (σ 0).val < (σ 4).val := h04
  have hlt42 : (σ 4).val < (σ 2).val := h42
  have hlt23 : (σ 2).val < (σ 3).val := h23
  have hlt31 : (σ 3).val < (σ 1).val := h31
  have hlt15 : (σ 1).val < (σ 5).val := h15'
  have hlt5 : (σ 5).val < 6 := (σ 5).isLt
  ext i
  fin_cases i <;> simp [p53426_apply] <;> omega

/-- Exact characterization of the global minimizers of `adjSqSum a` over $S_6$: they are precisely
the permutations in the right $H_6$-coset of `p53426`. -/
theorem prop_min_coeff_x2 {a : Fin 6 → ℝ} (ha : IsValidWeights a) (σ : Equiv.Perm (Fin 6)) :
    (∀ μ : Equiv.Perm (Fin 6), adjSqSum a σ ≤ adjSqSum a μ) ↔
      ∃ h ∈ dihedralSubgroup 6, σ = p53426 * h := by
  constructor
  · intro hmin
    obtain ⟨h, hh, hcan⟩ := exists_dihedral_isCanonicalRep σ
    have hmin' : ∀ μ : Equiv.Perm (Fin 6), adjSqSum a (σ * h) ≤ adjSqSum a μ := by
      intro μ
      rw [adjSqSum_mul_dihedral a σ hh]
      exact hmin μ
    have heq : σ * h = p53426 := eq_p53426_of_isCanonicalRep_min_adjSqSum ha hcan hmin'
    refine ⟨h⁻¹, Subgroup.inv_mem _ hh, ?_⟩
    rw [← heq, mul_inv_cancel_right]
  · rintro ⟨h, hh, rfl⟩ μ
    obtain ⟨τ, _, hτmin⟩ :=
      Finset.univ.exists_min_image (adjSqSum a) (Finset.univ_nonempty (α := Equiv.Perm (Fin 6)))
    obtain ⟨h', hh', hcan'⟩ := exists_dihedral_isCanonicalRep τ
    have hτmin' : ∀ ν : Equiv.Perm (Fin 6), adjSqSum a (τ * h') ≤ adjSqSum a ν := by
      intro ν
      rw [adjSqSum_mul_dihedral a τ hh']
      exact hτmin ν (Finset.mem_univ ν)
    have hτeq : τ * h' = p53426 := eq_p53426_of_isCanonicalRep_min_adjSqSum ha hcan' hτmin'
    calc adjSqSum a (p53426 * h) = adjSqSum a p53426 := adjSqSum_mul_dihedral a p53426 hh
      _ = adjSqSum a (τ * h') := by rw [hτeq]
      _ = adjSqSum a τ := adjSqSum_mul_dihedral a τ hh'
      _ ≤ adjSqSum a μ := hτmin μ (Finset.mem_univ μ)

/-- Exact characterization of the global maximizers of `nonAdjSqSum a` over $S_6$: they are
precisely the permutations in the right $H_6$-coset of `p53426`. -/
theorem prop_max_nonAdjSqSum {a : Fin 6 → ℝ} (ha : IsValidWeights a) (σ : Equiv.Perm (Fin 6)) :
    (∀ μ : Equiv.Perm (Fin 6), nonAdjSqSum a μ ≤ nonAdjSqSum a σ) ↔
      ∃ h ∈ dihedralSubgroup 6, σ = p53426 * h := by
  simp_rw [nonAdjSqSum_ge_iff_adjSqSum_le]
  exact prop_min_coeff_x2 ha σ

/-! ### Constant-term minimality on the family of `p53426` -/

private theorem evenOddProdSqSum_eq_prod_add_compl (a : Fin 6 → ℝ) (μ : Equiv.Perm (Fin 6)) :
    evenOddProdSqSum a μ =
      (∏ x ∈ oddIndexSet μ, a x ^ 2) + (∏ x ∈ (oddIndexSet μ)ᶜ, a x ^ 2) := by
  have hne : ∀ i j : Fin 6, i ≠ j → μ i ≠ μ j := fun i j hij h ↦ hij (μ.injective h)
  have hcompl : (oddIndexSet μ)ᶜ = ({μ 1, μ 3, μ 5} : Finset (Fin 6)) := by
    ext x
    simp only [Finset.mem_compl, oddIndexSet_def, Finset.mem_insert, Finset.mem_singleton]
    have hx : x = μ (μ.symm x) := (μ.apply_symm_apply x).symm
    have hcases : μ.symm x = 0 ∨ μ.symm x = 1 ∨ μ.symm x = 2 ∨
        μ.symm x = 3 ∨ μ.symm x = 4 ∨ μ.symm x = 5 := by
      generalize μ.symm x = k; fin_cases k <;> simp
    constructor
    · intro h
      rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
      · exact absurd (by rw [hx, h0]) (fun hh ↦ h (Or.inl hh))
      · exact Or.inl (by rw [hx, h1])
      · exact absurd (by rw [hx, h2]) (fun hh ↦ h (Or.inr (Or.inl hh)))
      · exact Or.inr (Or.inl (by rw [hx, h3]))
      · exact absurd (by rw [hx, h4]) (fun hh ↦ h (Or.inr (Or.inr hh)))
      · exact Or.inr (Or.inr (by rw [hx, h5]))
    · intro h hor
      rcases h with rfl | rfl | rfl <;> rcases hor with heq | heq | heq <;>
        exact absurd (μ.injective heq) (by decide)
  rw [evenOddProdSqSum_def, hcompl, oddIndexSet_def]
  rw [Finset.prod_insert (by simp [hne 0 2 (by decide), hne 0 4 (by decide)])]
  rw [Finset.prod_insert (by simp [hne 2 4 (by decide)])]
  rw [Finset.prod_singleton]
  rw [Finset.prod_insert (by simp [hne 1 3 (by decide), hne 1 5 (by decide)])]
  rw [Finset.prod_insert (by simp [hne 3 5 (by decide)])]
  rw [Finset.prod_singleton]
  ring

private theorem card_oddIndexSet (μ : Equiv.Perm (Fin 6)) : (oddIndexSet μ).card = 3 := by
  have hne : ∀ i j : Fin 6, i ≠ j → μ i ≠ μ j := fun i j hij h ↦ hij (μ.injective h)
  rw [oddIndexSet_def,
    Finset.card_insert_of_notMem (by simp [hne 0 2 (by decide), hne 0 4 (by decide)]),
    Finset.card_insert_of_notMem (by simp [hne 2 4 (by decide)]), Finset.card_singleton]

/-- Strict constant-term difference `betaDiff a p53426 μ < 0` for every permutation `μ` outside the
odd-position family of `p53426` (and its complement). -/
theorem betaDiff_p53426_lt {a : Fin 6 → ℝ} (ha : IsValidWeights a) {μ : Equiv.Perm (Fin 6)}
    (h1 : oddIndexSet μ ≠ ({0, 1, 2} : Finset (Fin 6)))
    (h2 : oddIndexSet μ ≠ ({3, 4, 5} : Finset (Fin 6))) :
    betaDiff a p53426 μ < 0 := by
  let low : Finset (Fin 6) := {0, 1, 2}
  let high : Finset (Fin 6) := {3, 4, 5}
  have hlow_compl : lowᶜ = high := by decide
  have hlow_card : low.card = 3 := by decide
  have hhigh_card : high.card = 3 := by decide
  have hdisj_lh : Disjoint low high := by decide
  have hunion_lh : low ∪ high = Finset.univ := by decide
  have hp53426_odd : oddIndexSet p53426 = low := by
    simp only [oddIndexSet_def, p53426_apply, low]; decide
  have hcard_μ : (oddIndexSet μ).card = 3 := card_oddIndexSet μ
  have hsplit_card : ∀ S : Finset (Fin 6), (S ∩ low).card + (S ∩ high).card = S.card := by
    intro S
    rw [← Finset.card_union_of_disjoint (hdisj_lh.mono Finset.inter_subset_right
      Finset.inter_subset_right), ← Finset.inter_union_distrib_left, hunion_lh, Finset.inter_univ]
  have hle_low : (oddIndexSet μ ∩ low).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hlow_card.le
  have hle_high : (oddIndexSet μ ∩ high).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hhigh_card.le
  have hne3_low : (oddIndexSet μ ∩ low).card ≠ 3 := by
    intro hc
    have hsub : oddIndexSet μ ⊆ low := by
      have : oddIndexSet μ ∩ low = oddIndexSet μ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]
      exact Finset.inter_subset_right
    exact h1 (Finset.eq_of_subset_of_card_le hsub (by rw [hlow_card, hcard_μ]))
  have hne3_high : (oddIndexSet μ ∩ high).card ≠ 3 := by
    intro hc
    have hsub : oddIndexSet μ ⊆ high := by
      have : oddIndexSet μ ∩ high = oddIndexSet μ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← this]
      exact Finset.inter_subset_right
    exact h2 (Finset.eq_of_subset_of_card_le hsub (by rw [hhigh_card, hcard_μ]))
  have hsum_μ := hsplit_card (oddIndexSet μ)
  have hcompl_union : (oddIndexSet μ)ᶜ ∪ oddIndexSet μ = Finset.univ := by
    ext x
    simp
  have hchoose : ∃ S : Finset (Fin 6),
      (S = oddIndexSet μ ∨ S = (oddIndexSet μ)ᶜ) ∧
      (S ∩ low).card = 2 ∧ (S ∩ high).card = 1 ∧ S.card = 3 := by
    have hcases : (oddIndexSet μ ∩ low).card = 2 ∨ (oddIndexSet μ ∩ low).card = 1 := by omega
    rcases hcases with htwo | hone
    · exact ⟨oddIndexSet μ, Or.inl rfl, htwo, by omega, hcard_μ⟩
    · refine ⟨(oddIndexSet μ)ᶜ, Or.inr rfl, ?_, ?_, ?_⟩
      · have hcomp : ((oddIndexSet μ)ᶜ ∩ low).card + (oddIndexSet μ ∩ low).card = low.card := by
          rw [← Finset.card_union_of_disjoint
            (disjoint_compl_left.mono Finset.inter_subset_left Finset.inter_subset_left),
            ← Finset.union_inter_distrib_right, hcompl_union, Finset.univ_inter]
        omega
      · have hcomp : ((oddIndexSet μ)ᶜ ∩ high).card + (oddIndexSet μ ∩ high).card = high.card := by
          rw [← Finset.card_union_of_disjoint
            (disjoint_compl_left.mono Finset.inter_subset_left Finset.inter_subset_left),
            ← Finset.union_inter_distrib_right, hcompl_union, Finset.univ_inter]
        omega
      · rw [Finset.card_compl, Fintype.card_fin, hcard_μ]
  obtain ⟨S, hS_eq, hS_low, hS_high, _⟩ := hchoose
  have hprod_μ : evenOddProdSqSum a μ = (∏ x ∈ S, a x ^ 2) + (∏ x ∈ Sᶜ, a x ^ 2) := by
    rw [evenOddProdSqSum_eq_prod_add_compl]
    rcases hS_eq with rfl | rfl
    · rfl
    · rw [compl_compl, add_comm]
  have hprod_p : evenOddProdSqSum a p53426 = (∏ x ∈ low, a x ^ 2) + (∏ x ∈ high, a x ^ 2) := by
    rw [evenOddProdSqSum_eq_prod_add_compl, hp53426_odd, hlow_compl]
  have hS_decomp : ∏ x ∈ S, a x ^ 2 = (∏ x ∈ S ∩ low, a x ^ 2) * (∏ x ∈ S ∩ high, a x ^ 2) := by
    rw [← Finset.prod_union (hdisj_lh.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hunion_lh, Finset.inter_univ]
  have hSc_decomp : ∏ x ∈ Sᶜ, a x ^ 2 = (∏ x ∈ low \ S, a x ^ 2) * (∏ x ∈ high \ S, a x ^ 2) := by
    have h1eq : Sᶜ ∩ low = low \ S := by ext x; simp [and_comm]
    have h2eq : Sᶜ ∩ high = high \ S := by ext x; simp [and_comm]
    rw [← h1eq, ← h2eq,
      ← Finset.prod_union (hdisj_lh.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hunion_lh, Finset.inter_univ]
  have hlow_decomp : ∏ x ∈ low, a x ^ 2 = (∏ x ∈ S ∩ low, a x ^ 2) * (∏ x ∈ low \ S, a x ^ 2) := by
    rw [← Finset.prod_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp_all)]
    congr 1; ext x; simp; tauto
  have hhigh_decomp :
      ∏ x ∈ high, a x ^ 2 = (∏ x ∈ S ∩ high, a x ^ 2) * (∏ x ∈ high \ S, a x ^ 2) := by
    rw [← Finset.prod_union (by rw [Finset.disjoint_left]; intro x hx1 hx2; simp_all)]
    congr 1; ext x; simp; tauto
  have hbeta : betaDiff a p53426 μ =
      ((∏ x ∈ S ∩ low, a x ^ 2) - (∏ x ∈ high \ S, a x ^ 2)) *
        ((∏ x ∈ S ∩ high, a x ^ 2) - (∏ x ∈ low \ S, a x ^ 2)) := by
    rw [betaDiff_def, hprod_p, hprod_μ, hS_decomp, hSc_decomp, hlow_decomp, hhigh_decomp]
    ring
  have hlow_sdiff_card : (low \ S).card = 1 := by
    have := Finset.card_sdiff_add_card_inter low S
    rw [Finset.inter_comm] at this
    omega
  have hhigh_sdiff_card : (high \ S).card = 2 := by
    have := Finset.card_sdiff_add_card_inter high S
    rw [Finset.inter_comm] at this
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hlow_sdiff_card
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS_high
  obtain ⟨i₁, i₂, hi₁₂, hi_pair⟩ := Finset.card_eq_two.mp hS_low
  obtain ⟨j₁, j₂, hj₁₂, hj_pair⟩ := Finset.card_eq_two.mp hhigh_sdiff_card
  have hlt_lh : ∀ x ∈ low, ∀ y ∈ high, x < y := by
    intro x hx y hy
    simp only [low, high, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  have hi_low : i ∈ low := Finset.sdiff_subset (hi ▸ Finset.mem_singleton_self i)
  have hj_high : j ∈ high := Finset.inter_subset_right (hj ▸ Finset.mem_singleton_self j)
  have hi₁_low : i₁ ∈ low := Finset.inter_subset_right (hi_pair ▸ Finset.mem_insert_self i₁ _)
  have hi₂_low : i₂ ∈ low :=
    Finset.inter_subset_right (hi_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))
  have hj₁_high : j₁ ∈ high := Finset.sdiff_subset (hj_pair ▸ Finset.mem_insert_self j₁ _)
  have hj₂_high : j₂ ∈ high :=
    Finset.sdiff_subset (hj_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
  have hfac2 : 0 < (∏ x ∈ S ∩ high, a x ^ 2) - (∏ x ∈ low \ S, a x ^ 2) := by
    rw [hj, hi, Finset.prod_singleton, Finset.prod_singleton, sub_pos]
    exact (sq_lt_sq_iff ha).mpr (hlt_lh i hi_low j hj_high)
  have hfac1 : (∏ x ∈ S ∩ low, a x ^ 2) - (∏ x ∈ high \ S, a x ^ 2) < 0 := by
    rw [hi_pair, hj_pair, Finset.prod_pair hi₁₂, Finset.prod_pair hj₁₂, sub_neg]
    have hlt1 : a i₁ ^ 2 < a j₁ ^ 2 := (sq_lt_sq_iff ha).mpr (hlt_lh i₁ hi₁_low j₁ hj₁_high)
    have hlt2 : a i₂ ^ 2 < a j₂ ^ 2 := (sq_lt_sq_iff ha).mpr (hlt_lh i₂ hi₂_low j₂ hj₂_high)
    have hnn1 : 0 ≤ a i₁ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ a i₂ ^ 2 := sq_nonneg _
    have hpos1 : 0 < a j₁ ^ 2 := lt_of_le_of_lt hnn1 hlt1
    nlinarith
  rw [hbeta]
  exact mul_neg_of_neg_of_pos hfac1 hfac2

/-- The constant-term contribution `-evenOddProdSqSum a` is strictly minimized on the odd-position
family of `p53426` (and its complement). -/
theorem prop_min_coeff_cst {a : Fin 6 → ℝ} (ha : IsValidWeights a) {μ : Equiv.Perm (Fin 6)}
    (h1 : oddIndexSet μ ≠ ({0, 1, 2} : Finset (Fin 6)))
    (h2 : oddIndexSet μ ≠ ({3, 4, 5} : Finset (Fin 6))) :
    -evenOddProdSqSum a p53426 < -evenOddProdSqSum a μ := by
  have h := betaDiff_p53426_lt ha h1 h2
  rw [betaDiff_def] at h
  linarith

/-- Canonical-representative form of `prop_min_coeff_cst`: since every canonical representative
satisfies `μ 0 = 0`, `oddIndexSet μ ≠ {3, 4, 5}` holds automatically. -/
theorem prop_min_coeff_cst_canonical {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    {μ : Equiv.Perm (Fin 6)} (hμ : IsCanonicalRep μ)
    (h1 : oddIndexSet μ ≠ ({0, 1, 2} : Finset (Fin 6))) :
    -evenOddProdSqSum a p53426 < -evenOddProdSqSum a μ := by
  refine prop_min_coeff_cst ha h1 ?_
  intro h345
  have h0_mem : (0 : Fin 6) ∈ oddIndexSet μ := by
    rw [oddIndexSet_def, (isCanonicalRep_iff.mp hμ).1]
    simp
  rw [h345] at h0_mem
  exact absurd h0_mem (by decide)

end Papers.arxiv_2512_17399
