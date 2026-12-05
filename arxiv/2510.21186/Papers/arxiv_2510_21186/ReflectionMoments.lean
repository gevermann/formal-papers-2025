module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.RankOneMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 2.4: Moments of Complex Reflection Matrices (`arXiv:2510.21186v1`)

This module formalizes Section 2.4 (*"Some examples for reflection matrices"*) of Benoît Collins
and Sho Matsumoto, *"Weingarten Calculus with Virtual Isometries"* (`arXiv:2510.21186v1`, *SIGMA*
22 (2026), 077), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Mixed moments of $P_n(x) = I_n - R_n(x)$ with diagonal powers $r_{s s}^q$
  (`\label{prop:moment_R_ex1}`, `L580-633`) via $(1 - p_{s s})^q$, `rankOneDiffMatrix_moment`,
  and `sum_choose_risingFactorial_div`, plus pure diagonal-power and degree-$7$ evaluations
  (`L635-656`);
- Mixed moments with squared diagonal moduli $|r_{s s}|^2$ (`\label{prop:two_r}`, `L660-688`) and
  two-diagonal norm-square evaluations (`\label{example:two_r}`, `L690-703`);
- Distinct-row reflection moments $\mathbb{E}[r_{i_1 j_1} \cdots r_{i_m j_m}]$ avoiding row $n$
  (`\label{eq:ascention_proto}`, `L706-751`), permutation moments yielding `ascensionFun`
  (`\label{ex:permutation_r}`, `L755-764`), and Kummer's confluent hypergeometric representation
  $M(-f, n + m - f, 1)$ (`L766-777`).

## Main declarations

- `reflectionDiagPow_moment`, `reflectionDiagPow_moment_eq_zero_of_not_isSeqPerm`,
  `reflectionDiagPow_moment_eq_of_isSeqPerm`, `reflectionDiagPow_moment_of_isSeqPerm`,
  `reflectionMatrix_diag_pow_moment`, `reflectionMatrix_example_2_9_first`,
  `reflectionMatrix_example_2_9_second`.
- `reflectionDiagNormSq_moment`, `reflectionDiagNormSq_moment_eq_zero_of_not_isSeqPerm`,
  `reflectionDiagNormSq_moment_eq_of_isSeqPerm`, `reflectionDiagNormSq_moment_of_isSeqPerm`,
  `reflectionMatrix_example_2_11`.
- `seqCoincidenceCount`, `seqCoincidenceCount_def`, `seqCoincidenceCount_le`,
  `reflectionRowDistinct_moment`, `reflectionRowDistinct_moment_eq_zero_of_not_isSeqPerm`,
  `reflectionRowDistinct_moment_eq_of_isSeqPerm`, `reflectionMatrix_perm_moment`.
- `kummerConfluentHypergeometric`, `kummerConfluentHypergeometric_def`,
  `kummerConfluentHypergeometric_zero_right`, `summable_kummerConfluentHypergeometric`,
  `ascention_proto_eq_kummerConfluentHypergeometric`.

## Source correspondence

- `CollinsMatsumoto20251024.tex:580-656`:
  `reflectionDiagPow_moment`, `reflectionDiagPow_moment_eq_zero_of_not_isSeqPerm`,
  `reflectionDiagPow_moment_eq_of_isSeqPerm`, `reflectionDiagPow_moment_of_isSeqPerm`,
  `reflectionMatrix_diag_pow_moment`, `reflectionMatrix_example_2_9_first`,
  `reflectionMatrix_example_2_9_second`.
- `CollinsMatsumoto20251024.tex:660-703`:
  `reflectionDiagNormSq_moment`, `reflectionDiagNormSq_moment_eq_zero_of_not_isSeqPerm`,
  `reflectionDiagNormSq_moment_eq_of_isSeqPerm`, `reflectionDiagNormSq_moment_of_isSeqPerm`,
  `reflectionMatrix_example_2_11`.
- `CollinsMatsumoto20251024.tex:706-777`: `seqCoincidenceCount`, `reflectionRowDistinct_moment`,
  `reflectionRowDistinct_moment_eq_zero_of_not_isSeqPerm`,
  `reflectionRowDistinct_moment_eq_of_isSeqPerm`, `reflectionMatrix_perm_moment`,
  `kummerConfluentHypergeometric`, `summable_kummerConfluentHypergeometric`,
  `ascention_proto_eq_kummerConfluentHypergeometric`.

## Formalization Notes

None in Section 2.4.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Sphere Integrability and Multiplicity Helpers -/

private lemma integral_sphere_congr {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ}
    (g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ) (h : ∀ x, f x = g x) :
    ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ x, g x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
  integral_congr_ae (Filter.Eventually.of_forall h)

private lemma integrable_and_integral_finset_sum_sphere {ι : Type*} {n : ℕ} (s : Finset ι)
    {f : ι → Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ∧
      (∫ x, (∑ i ∈ s, f i x) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        ∑ i ∈ s, ∫ x, f i x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hint_s, by rw [integral_add ha_int hint_s, heq_s]⟩

private lemma integral_four_term_sphere {n : ℕ}
    {f₀ f₁ f₂ f₃ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ}
    (h₀ : Integrable f₀ (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (h₁ : Integrable f₁ (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (h₂ : Integrable f₂ (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))))
    (h₃ : Integrable f₃ (uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))) :
    ∫ x, (f₀ x - f₁ x - f₂ x + f₃ x) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∫ x, f₀ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) -
        (∫ x, f₁ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) -
        (∫ x, f₂ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) +
        (∫ x, f₃ x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have ha := integral_add ((h₀.sub h₁).sub h₂) h₃
  have hs2 := integral_sub (h₀.sub h₁) h₂; have hs1 := integral_sub h₀ h₁
  dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs2 hs1; rw [ha, hs2, hs1]

private lemma eq_lastIndex_of_not_lt {n : ℕ} (hn : 1 ≤ n) {k : Fin n} (hk : ¬ k < lastIndex hn) :
    k = lastIndex hn := by
  have hlt := k.isLt; have hge : (lastIndex hn).1 ≤ k.1 := not_lt.mp hk
  apply Fin.ext; rw [lastIndex_val] at hge ⊢; omega

private lemma ofReal_norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma measurable_rankOneDiff_entry {n : ℕ} (i j : Fin n) :
    Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j :=
  (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_rankOneDiffMatrix.comp measurable_subtype_coe))

private lemma measurable_reflection_entry {n : ℕ} (i j : Fin n) :
    Measurable fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j :=
  (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (measurable_reflectionMatrix.comp measurable_subtype_coe))

private lemma norm_reflectionMatrix_apply_le_three {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (i j : Fin n) :
    ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i j‖ ≤ 3 := by
  rw [reflectionMatrix_apply_eq_one_sub]
  have h1 : ‖(if i = j then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  linarith [norm_rankOneDiffMatrix_apply_le_two (x := x) i j,
    norm_sub_le (if i = j then (1 : ℂ) else 0)
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i j)]

private lemma integrable_rankOneDiff_moment {n m l : ℕ}
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          ∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r)))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have hm := (Finset.measurable_prod Finset.univ fun r _ ↦
    measurable_rankOneDiff_entry (i r) (j r)).mul
      (Finset.measurable_prod Finset.univ fun r _ ↦
        Complex.continuous_conj.measurable.comp (measurable_rankOneDiff_entry (i' r) (j' r)))
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ m * (2 : ℝ) ^ l)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_prod, norm_prod]; simp_rw [Complex.norm_conj]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  · exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
      norm_rankOneDiffMatrix_apply_le_two (x := x) (i r) (j r)).trans_eq (by simp)
  · exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦
      norm_rankOneDiffMatrix_apply_le_two (x := x) (i' r) (j' r)).trans_eq (by simp)

private lemma seqMult_const {k n : ℕ} (t s : Fin n) :
    seqMult t (fun _ : Fin k ↦ s) = if t = s then k else 0 := by
  rw [seqMult_def]; split_ifs with hts
  · subst hts; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun _ _ h ↦ hts h.symm

private lemma seqMult_vecEmpty {n : ℕ} (k : Fin n) : seqMult k ![] = 0 := by simp

private lemma seqMult_vecCons {m n : ℕ} (k a : Fin n) (u : Fin m → Fin n) :
    seqMult k (Matrix.vecCons a u) = (if a = k then 1 else 0) + seqMult k u := by
  rw [seqMult_def, seqMult_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp; by_cases hak : a = k <;> simp [hak]

private lemma factorial_add_eq_mul_risingFactorial (a k : ℕ) :
    ((a + k).factorial : ℂ) = (a.factorial : ℂ) * risingFactorial ((a : ℂ) + 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, risingFactorial_succ]
    push_cast; ring

private lemma natCast_add_ne_zero {n c : ℕ} (h : 0 < n + c) : (n : ℂ) + (c : ℂ) ≠ 0 := by
  exact_mod_cast h.ne'

private lemma risingFactorial_add_natCast_ne_zero {n : ℕ} (hn : 1 ≤ n) (m k : ℕ) :
    risingFactorial ((n : ℂ) + (m : ℂ)) k ≠ 0 :=
  right_ne_zero_of_mul (risingFactorial_add (n : ℂ) m k ▸
    risingFactorial_natCast_ne_zero hn (m + k))

private lemma prod_filter_lt_lastIndex_add_ite {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ)
    (s : Fin n) (d : ℕ) :
    (∏ t ∈ Finset.univ.filter (· < lastIndex hn),
        (((α t + if t = s then d else 0).factorial : ℂ))) =
      (∏ t ∈ Finset.univ.filter (· < lastIndex hn), ((α t).factorial : ℂ)) *
        if s < lastIndex hn then risingFactorial ((α s : ℂ) + 1) d else 1 := by
  by_cases hs : s < lastIndex hn
  · simp only [hs, ↓reduceIte]
    have hs_mem : s ∈ Finset.univ.filter (· < lastIndex hn) := by simp [hs]
    have herase : (∏ t ∈ (Finset.univ.filter (· < lastIndex hn)).erase s,
        (((α t + if t = s then d else 0).factorial : ℂ))) =
        ∏ t ∈ (Finset.univ.filter (· < lastIndex hn)).erase s, ((α t).factorial : ℂ) :=
      Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1]
    rw [← Finset.mul_prod_erase _ _ hs_mem, herase, ite_eq_left rfl,
      factorial_add_eq_mul_risingFactorial,
      ← Finset.mul_prod_erase (Finset.univ.filter (· < lastIndex hn))
        (fun t ↦ ((α t).factorial : ℂ)) hs_mem]; ring
  · simp only [hs, ↓reduceIte, mul_one]
    have hsl : s = lastIndex hn := eq_lastIndex_of_not_lt hn hs
    exact Finset.prod_congr rfl fun t ht ↦ by
      simp [show t ≠ s by rw [hsl]; exact ne_of_lt (Finset.mem_filter.mp ht).2]

private lemma prod_append_const_eq_mul_pow {m k n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin m → Fin n) (s : Fin n) :
    (∏ r : Fin (m + k), M (Fin.append i (fun _ : Fin k ↦ s) r)
        (Fin.append j (fun _ : Fin k ↦ s) r)) = (∏ r : Fin m, M (i r) (j r)) * (M s s) ^ k := by
  rw [Fin.prod_univ_add]; congr 1
  · exact Finset.prod_congr rfl fun r _ ↦ by rw [Fin.append_left, Fin.append_left]
  · rw [Finset.prod_congr rfl fun r _ ↦ by rw [Fin.append_right, Fin.append_right]]; simp

private lemma isSeqPerm_append_const_left_iff {m l k n : ℕ}
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n) :
    IsSeqPerm (Fin.append (Fin.append i (fun _ : Fin k ↦ s)) j')
        (Fin.append (Fin.append j (fun _ : Fin k ↦ s)) i') ↔
      IsSeqPerm (Fin.append i j') (Fin.append j i') := by
  rw [isSeqPerm_iff_forall_seqMult_eq, isSeqPerm_iff_forall_seqMult_eq]
  exact forall_congr' fun t ↦ by simp only [seqMult_append, seqMult_const]; omega

private lemma isSeqPerm_append_const_right_iff {m l k n : ℕ}
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n) :
    IsSeqPerm (Fin.append i (Fin.append j' (fun _ : Fin k ↦ s)))
        (Fin.append j (Fin.append i' (fun _ : Fin k ↦ s))) ↔
      IsSeqPerm (Fin.append i j') (Fin.append j i') := by
  rw [isSeqPerm_iff_forall_seqMult_eq, isSeqPerm_iff_forall_seqMult_eq]
  exact forall_congr' fun t ↦ by simp only [seqMult_append, seqMult_const]; omega

/-! ### 2. Mixed Moments with Diagonal Reflection Powers -/

/-- Unified mixed rank-one and diagonal reflection power moment formula
(`\label{prop:moment_R_ex1}`, `CollinsMatsumoto20251024.tex:580-633`). -/
theorem reflectionDiagPow_moment {n m l q : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if IsSeqPerm (Fin.append i j') (Fin.append j i') then
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            ((seqMult k (Fin.append i j')).factorial : ℂ)) *
          (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
            (risingFactorial (n : ℂ) (m + q) * risingFactorial (n : ℂ) l)) *
          (if s < lastIndex hn then
            risingFactorial ((n : ℂ) + (m : ℂ) - (seqMult s (Fin.append i j') : ℂ) - 1) q
          else risingFactorial ((m : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) q)
      else 0 := by
  let g (k : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : ℂ :=
    (∏ r : Fin (m + k), rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n))
        (Fin.append i (fun _ : Fin k ↦ s) r) (Fin.append j (fun _ : Fin k ↦ s) r)) *
      ∏ r : Fin l, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))
  have hpt : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
        (∏ r : Fin l, starRingEnd ℂ
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q =
      ∑ k ∈ Finset.range (q + 1), ((-1 : ℂ) ^ k * (q.choose k : ℂ)) * g k x := fun x ↦ by
    rw [reflectionMatrix_apply_eq_one_sub, ite_eq_left rfl,
      show (1 : ℂ) - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) s s =
        (-rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) s s) + 1 by ring,
      add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [g]; rw [prod_append_const_eq_mul_pow, neg_pow]; ring
  rw [integral_sphere_congr _ hpt,
    (integrable_and_integral_finset_sum_sphere (Finset.range (q + 1)) fun k _ ↦
      (integrable_rankOneDiff_moment _ _ _ _).const_mul _).2]
  simp_rw [integral_const_mul]
  by_cases hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')
  · rw [ite_eq_left hperm]
    let α : Fin n → ℕ := fun k ↦ seqMult k (Fin.append i j')
    let F : ℂ := ∏ k ∈ Finset.univ.filter (· < lastIndex hn), ((α k).factorial : ℂ)
    let β : ℂ := if s < lastIndex hn then (α s : ℂ) + 1 else (n : ℂ) + (α (lastIndex hn) : ℂ)
    have hmult_k (k : ℕ) (t : Fin n) :
        seqMult t (Fin.append (Fin.append i (fun _ : Fin k ↦ s)) j') =
          α t + if t = s then k else 0 := by
      dsimp only [α]; simp only [seqMult_append, seqMult_const]; omega
    have hterm : ∀ k ∈ Finset.range (q + 1),
        ((-1 : ℂ) ^ k * (q.choose k : ℂ)) *
          (∫ x, g k x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) =
        (F * (risingFactorial (n : ℂ) (α (lastIndex hn)) /
            (risingFactorial (n : ℂ) m * risingFactorial (n : ℂ) l))) *
          ((-1 : ℂ) ^ k * (q.choose k : ℂ) *
            (risingFactorial β k / risingFactorial ((n : ℂ) + (m : ℂ)) k)) := by
      intro k _; dsimp only [g]
      rw [rankOneDiffMatrix_moment_eq_of_isSeqPerm hn _ _ _ _
        ((isSeqPerm_append_const_left_iff (k := k) i j i' j' s).mpr hperm)]
      simp_rw [hmult_k k]
      rw [prod_filter_lt_lastIndex_add_ite hn α s k, risingFactorial_add (n : ℂ) m k]
      by_cases hs : s < lastIndex hn
      · simp only [β, F, hs, ↓reduceIte, ite_eq_right (ne_of_lt hs).symm, add_zero]
        field_simp [risingFactorial_natCast_ne_zero hn m, risingFactorial_natCast_ne_zero hn l,
          risingFactorial_add_natCast_ne_zero hn m k]
      · simp only [β, F, hs, ↓reduceIte, ite_eq_left (eq_lastIndex_of_not_lt hn hs).symm,
          risingFactorial_add (n : ℂ) (α (lastIndex hn)) k]
        field_simp [risingFactorial_natCast_ne_zero hn m, risingFactorial_natCast_ne_zero hn l,
          risingFactorial_add_natCast_ne_zero hn m k]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_choose_risingFactorial_div q β ((n : ℂ) + (m : ℂ))
        (fun k _ ↦ by exact_mod_cast (by omega : n + m + k ≠ 0)), risingFactorial_add (n : ℂ) m q]
    have hβ_sub : risingFactorial (((n : ℂ) + (m : ℂ)) - β) q =
        if s < lastIndex hn then risingFactorial ((n : ℂ) + (m : ℂ) - (α s : ℂ) - 1) q
        else risingFactorial ((m : ℂ) - (α (lastIndex hn) : ℂ)) q := by
      by_cases hs : s < lastIndex hn <;> simp only [β, hs, ↓reduceIte] <;> congr 1 <;> ring
    rw [hβ_sub]; dsimp only [F, α]
    field_simp [risingFactorial_natCast_ne_zero hn m, risingFactorial_natCast_ne_zero hn l,
      risingFactorial_add_natCast_ne_zero hn m q]
  · rw [ite_eq_right hperm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm hn _ _ _ _
      (fun hp ↦ hperm ((isSeqPerm_append_const_left_iff i j i' j' s).mp hp)), mul_zero]

/-- Vanishing part of `\label{prop:moment_R_ex1}` (`CollinsMatsumoto20251024.tex:580-591`). -/
theorem reflectionDiagPow_moment_eq_zero_of_not_isSeqPerm {n m l q : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n)
    (hnot : ¬ IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  rw [reflectionDiagPow_moment hn i j i' j' s, ite_eq_right hnot]

/-- Surviving value of `\label{prop:moment_R_ex1}` (`CollinsMatsumoto20251024.tex:592-604`). -/
theorem reflectionDiagPow_moment_eq_of_isSeqPerm {n m l q : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n)
    (hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
          ((seqMult k (Fin.append i j')).factorial : ℂ)) *
        (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
          (risingFactorial (n : ℂ) (m + q) * risingFactorial (n : ℂ) l)) *
        (if s < lastIndex hn then
          risingFactorial ((n : ℂ) + (m : ℂ) - (seqMult s (Fin.append i j') : ℂ) - 1) q
        else risingFactorial ((m : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) q) := by
  rw [reflectionDiagPow_moment hn i j i' j' s, ite_eq_left hperm]

/-- Combined surviving form of `\label{prop:moment_R_ex1}`
(`CollinsMatsumoto20251024.tex:592-604`). -/
theorem reflectionDiagPow_moment_of_isSeqPerm {n m l q : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n)
    (hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    (∀ k : Fin n, seqMult k (Fin.append i j') = seqMult k (Fin.append j i')) ∧
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
            (∏ r : Fin l, starRingEnd ℂ
              (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
            (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            ((seqMult k (Fin.append i j')).factorial : ℂ)) *
          (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
            (risingFactorial (n : ℂ) (m + q) * risingFactorial (n : ℂ) l)) *
          (if s < lastIndex hn then
            risingFactorial ((n : ℂ) + (m : ℂ) - (seqMult s (Fin.append i j') : ℂ) - 1) q
          else risingFactorial ((m : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) q) :=
  ⟨(isSeqPerm_iff_forall_seqMult_eq _ _).mp hperm,
    reflectionDiagPow_moment_eq_of_isSeqPerm hn i j i' j' s hperm⟩

/-! ### 3. Diagonal Power and Degree-7 Reflection Moment Evaluations (`L635-656`) -/

/-- Pure diagonal power moment of $R_n(x)$ (`CollinsMatsumoto20251024.tex:635-643`): for
$n \ge 1$ and $q \ge 1$, $\mathbb{E}[r_{s s}^q] = (n - 1) / (n + q - 1)$ for $s < n - 1$,
else $0$. -/
theorem reflectionMatrix_diag_pow_moment {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (s : Fin n) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if s < lastIndex hn then ((n : ℂ) - 1) / ((n : ℂ) + (q : ℂ) - 1) else 0 := by
  rw [integral_sphere_congr (fun x ↦
      (∏ r : Fin 0, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (![] r) (![] r)) *
        (∏ r : Fin 0, starRingEnd ℂ
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (![] r) (![] r))) *
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ q) (fun _ ↦ by simp),
    reflectionDiagPow_moment_eq_of_isSeqPerm hn ![] ![] ![] ![] s (isSeqPerm_refl _)]
  simp only [seqMult_append, seqMult_vecEmpty, add_zero, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, risingFactorial_zero, zero_add, mul_one, one_mul, Nat.cast_zero,
    sub_zero]
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  split_ifs with hs
  · rw [risingFactorial_succ_left ((n : ℂ) - 1) q', show (n : ℂ) - 1 + 1 = (n : ℂ) by ring,
      risingFactorial_succ (n : ℂ) q',
      show (n : ℂ) + ((q' + 1 : ℕ) : ℂ) - 1 = (n : ℂ) + (q' : ℂ) by push_cast; ring]
    field_simp [risingFactorial_natCast_ne_zero hn q',
      natCast_add_ne_zero (n := n) (c := q') (by omega)]
  · rw [risingFactorial_succ_left 0 q', zero_mul, mul_zero]

private lemma offDiag_sq_reflection_eq_rankOneDiff {n : ℕ} (hn : 2 < n)
    (x : EuclideanSpace ℂ (Fin n)) :
    (reflectionMatrix x ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
        (reflectionMatrix x (lastIndex (by omega)) ⟨0, by omega⟩) ^ 2 *
        (starRingEnd ℂ (reflectionMatrix x (lastIndex (by omega)) ⟨1, by omega⟩)) ^ 2 =
      (rankOneDiffMatrix x ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
        (rankOneDiffMatrix x (lastIndex (by omega)) ⟨0, by omega⟩) ^ 2 *
        (starRingEnd ℂ (rankOneDiffMatrix x (lastIndex (by omega)) ⟨1, by omega⟩)) ^ 2 := by
  have hi₀₁ : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hli₀ : lastIndex (by omega : 1 ≤ n) ≠ ⟨0, by omega⟩ := by
    simp [Fin.ext_iff, lastIndex_val]; omega
  have hli₁ : lastIndex (by omega : 1 ≤ n) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff, lastIndex_val]; omega
  rw [reflectionMatrix_apply_eq_one_sub x _ _, ite_eq_right hi₀₁,
    reflectionMatrix_apply_eq_one_sub x _ _, ite_eq_right hli₀,
    reflectionMatrix_apply_eq_one_sub x _ _, ite_eq_right hli₁]
  simp only [zero_sub, map_neg]; ring

private lemma example_2_9_rankOne_val {n : ℕ} (hn : 2 < n) (s : Fin n) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n))
            (lastIndex (by omega)) ⟨0, by omega⟩) ^ 2 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n))
            (lastIndex (by omega)) ⟨1, by omega⟩)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (4 / risingFactorial (n : ℂ) 7) *
        if s < lastIndex (by omega) then
          risingFactorial ((n : ℂ) + 3 - (seqMult s (Fin.append
            ![(⟨0, by omega⟩ : Fin n), ⟨0, by omega⟩, lastIndex (by omega), lastIndex (by omega)]
            ![⟨1, by omega⟩, ⟨1, by omega⟩]) : ℂ)) 3
        else 24 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let l : Fin n := lastIndex (by omega); have hn1 : 1 ≤ n := by omega
  have hi₀_lt : i₀ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₀]; omega
  have hi₁_lt : i₁ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₁]; omega
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u : Fin 4 → Fin n := ![i₀, i₀, l, l]; let v : Fin 4 → Fin n := ![i₁, i₁, i₀, i₀]
  let u' : Fin 2 → Fin n := ![l, l]; let v' : Fin 2 → Fin n := ![i₁, i₁]
  have hperm : IsSeqPerm (Fin.append u v') (Fin.append v u') := by
    rw [isSeqPerm_iff_forall_seqMult_eq]; intro k; dsimp only [u, v, u', v']
    simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty]; ring
  refine Eq.trans (integral_sphere_congr (fun x ↦
    (∏ r : Fin 4, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (u r) (v r)) *
      (∏ r : Fin 2, starRingEnd ℂ
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (u' r) (v' r))) *
      (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s) ^ 3) fun x ↦ by
    simp only [u, v, u', v', Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; ring) ?_
  rw [reflectionDiagPow_moment_eq_of_isSeqPerm hn1 u v u' v' s hperm]
  have hprod : (∏ k ∈ Finset.univ.filter (· < l),
      ((seqMult k (Fin.append u v')).factorial : ℂ)) = 4 := by
    rw [← Finset.mul_prod_erase _ _ (by simp [hi₀_lt] : i₀ ∈ Finset.univ.filter (· < l)),
      ← Finset.mul_prod_erase _ _
        (by simp [hi₀₁.symm, hi₁_lt] : i₁ ∈ (Finset.univ.filter (· < l)).erase i₀)]
    have hrest : (∏ k ∈ ((Finset.univ.filter (· < l)).erase i₀).erase i₁,
        ((seqMult k (Fin.append u v')).factorial : ℂ)) = 1 := Finset.prod_eq_one fun k hk ↦ by
      obtain ⟨hk₁, hk'⟩ := Finset.mem_erase.mp hk; obtain ⟨hk₀, hk''⟩ := Finset.mem_erase.mp hk'
      have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hk'').2
      dsimp only [u, v']
      simp [seqMult_append, seqMult_vecCons, hk₀.symm, hk₁.symm, hkl.symm]
    rw [hrest, mul_one]; dsimp only [u, v']
    simp only [seqMult_append, seqMult_vecCons, seqMult_vecEmpty, ↓reduceIte,
      ite_eq_right (ne_of_gt hi₀_lt), ite_eq_right hi₀₁.symm, ite_eq_right hi₀₁,
      ite_eq_right (ne_of_gt hi₁_lt)]; norm_num
  have hl_mult : seqMult l (Fin.append u v') = 2 := by
    dsimp only [u, v']
    simp [seqMult_append, seqMult_vecCons, ne_of_lt hi₀_lt, ne_of_lt hi₁_lt]
  have hrf2_3 : risingFactorial ((4 : ℕ) - (2 : ℕ) : ℂ) 3 = 24 := by
    simp only [risingFactorial_succ, risingFactorial_zero]; push_cast; norm_num
  change (∏ k ∈ Finset.univ.filter (· < l), ((seqMult k (Fin.append u v')).factorial : ℂ)) *
      (risingFactorial (n : ℂ) (seqMult l (Fin.append u v')) /
        (risingFactorial (n : ℂ) 7 * risingFactorial (n : ℂ) 2)) *
      (if s < l then risingFactorial ((n : ℂ) + (4 : ℕ) - (seqMult s (Fin.append u v') : ℂ) - 1) 3
       else risingFactorial ((4 : ℕ) - (seqMult l (Fin.append u v') : ℂ)) 3) = _
  rw [hprod, hl_mult, hrf2_3, show (n : ℂ) + (4 : ℕ) - (seqMult s (Fin.append u v') : ℂ) - 1 =
      (n : ℂ) + 3 - (seqMult s (Fin.append u v') : ℂ) by push_cast; ring]
  dsimp only [u, v', i₀, i₁, l]
  field_simp [risingFactorial_natCast_ne_zero hn1 2, risingFactorial_natCast_ne_zero hn1 7]

/-- First degree-$7$ mixed reflection moment evaluation (`CollinsMatsumoto20251024.tex:646-651`):
for $n > 2$, $\mathbb{E}[r_{12}^2 r_{n1}^2 \overline{r_{n2}}^2 r_{22}^3] =
\mathbb{E}[p_{12}^2 p_{n1}^2 \overline{p_{n2}}^2 r_{22}^3] = 4 / (n(n+4)(n+5)(n+6))$. -/
theorem reflectionMatrix_example_2_9_first {n : ℕ} (hn : 2 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let l : Fin n := lastIndex (by omega)
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₁ i₁) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₁ i₁) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₁ i₁) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      4 / ((n : ℂ) * ((n : ℂ) + 4) * ((n : ℂ) + 5) * ((n : ℂ) + 6))) := by
  intro i₀ i₁ l
  refine ⟨integral_sphere_congr _ fun x ↦ by
      rw [offDiag_sq_reflection_eq_rankOneDiff hn (x : EuclideanSpace ℂ (Fin n))],
    (example_2_9_rankOne_val hn i₁).trans ?_⟩
  have hi₁_lt : i₁ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₁]; omega
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hi₁_mult : seqMult i₁ (Fin.append ![i₀, i₀, l, l] ![i₁, i₁]) = 2 := by
    simp [seqMult_append, seqMult_vecCons, hi₀₁, ne_of_gt hi₁_lt]
  have hrf7 : risingFactorial (n : ℂ) 7 = (n : ℂ) * risingFactorial ((n : ℂ) + 1) 3 *
      (((n : ℂ) + 4) * ((n : ℂ) + 5) * ((n : ℂ) + 6)) := by
    simp only [risingFactorial_succ, risingFactorial_zero]; push_cast; ring
  change (4 / risingFactorial (n : ℂ) 7) * (if i₁ < l then
      risingFactorial ((n : ℂ) + 3 - (seqMult i₁ (Fin.append ![i₀, i₀, l, l] ![i₁, i₁]) : ℂ)) 3
      else 24) = _
  rw [ite_eq_left hi₁_lt, hi₁_mult,
    show (n : ℂ) + 3 - (2 : ℕ) = (n : ℂ) + 1 by push_cast; ring, hrf7]
  have hrf1_nz := risingFactorial_add_natCast_ne_zero (by omega : 1 ≤ n) 1 3
  simp only [Nat.cast_one] at hrf1_nz
  field_simp [hrf1_nz, Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    natCast_add_ne_zero (n := n) (c := 4) (by omega),
    natCast_add_ne_zero (n := n) (c := 5) (by omega),
    natCast_add_ne_zero (n := n) (c := 6) (by omega)]

/-- Second degree-$7$ mixed reflection moment evaluation (`CollinsMatsumoto20251024.tex:652-656`):
for $n > 2$, $\mathbb{E}[r_{12}^2 r_{n1}^2 \overline{r_{n2}}^2 r_{n n}^3] =
\mathbb{E}[p_{12}^2 p_{n1}^2 \overline{p_{n2}}^2 r_{n n}^3] = 96 / n^{\uparrow 7}$. -/
theorem reflectionMatrix_example_2_9_second {n : ℕ} (hn : 2 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    let l : Fin n := lastIndex (by omega)
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (starRingEnd ℂ (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₁) ^ 2 *
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₀) ^ 2 *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) l i₁)) ^ 2 *
          (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l) ^ 3
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      96 / risingFactorial (n : ℂ) 7) := by
  intro i₀ i₁ l
  refine ⟨integral_sphere_congr _ fun x ↦ by
      rw [offDiag_sq_reflection_eq_rankOneDiff hn (x : EuclideanSpace ℂ (Fin n))],
    (example_2_9_rankOne_val hn l).trans ?_⟩
  change (4 / risingFactorial (n : ℂ) 7) * (if l < l then _ else 24) = _
  rw [ite_eq_right (lt_irrefl l)]
  field_simp [risingFactorial_natCast_ne_zero (by omega : 1 ≤ n) 7]; norm_num

/-! ### 4. Mixed Moments with Squared Diagonal Reflection Moduli -/

/-- Unified mixed rank-one and diagonal reflection norm-square moment formula
(`\label{prop:two_r}`, `CollinsMatsumoto20251024.tex:660-688`). -/
theorem reflectionDiagNormSq_moment {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
          ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if IsSeqPerm (Fin.append i j') (Fin.append j i') then
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            ((seqMult k (Fin.append i j')).factorial : ℂ)) *
          (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
            (risingFactorial (n : ℂ) (m + 1) * risingFactorial (n : ℂ) (l + 1))) *
          (if s < lastIndex hn then
            ((n : ℂ) + (m : ℂ)) * ((n : ℂ) + (l : ℂ)) -
              ((seqMult s (Fin.append i j') : ℂ) + 1) * (2 * (n : ℂ) + (m : ℂ) + (l : ℂ)) +
              ((seqMult s (Fin.append i j') : ℂ) + 1) * ((seqMult s (Fin.append i j') : ℂ) + 2)
          else (n : ℂ) + ((m : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) *
              ((l : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) +
              (seqMult (lastIndex hn) (Fin.append i j') : ℂ))
      else 0 := by
  let c : Fin 1 → Fin n := fun _ ↦ s
  let g {a b : ℕ} (u v : Fin a → Fin n) (u' v' : Fin b → Fin n)
      (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : ℂ :=
    (∏ r : Fin a, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (u r) (v r)) *
      ∏ r : Fin b, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (u' r) (v' r))
  have hpt : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      g i j i' j' x * ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2) =
        g i j i' j' x - g (Fin.append i c) (Fin.append j c) i' j' x -
          g i j (Fin.append i' c) (Fin.append j' c) x +
          g (Fin.append i c) (Fin.append j c) (Fin.append i' c) (Fin.append j' c) x := fun x ↦ by
    let Mc : Matrix (Fin n) (Fin n) ℂ := fun a b ↦
      starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) a b)
    have hp1 := prod_append_const_eq_mul_pow (k := 1)
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n))) i j s
    have hp2 := prod_append_const_eq_mul_pow (k := 1) Mc i' j' s
    dsimp only [g, c]
    change _ = _ - _ - (∏ r : Fin m, _) * (∏ r : Fin (l + 1), Mc _ _) +
      (∏ r : Fin (m + 1), _) * (∏ r : Fin (l + 1), Mc _ _)
    rw [hp1, hp2, pow_one, pow_one, ofReal_norm_sq_eq_mul_conj,
      reflectionMatrix_apply_eq_one_sub, ite_eq_left rfl, map_sub, map_one]; dsimp only [Mc]; ring
  change ∫ x, g i j i' j' x * ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2)
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = _
  rw [integral_sphere_congr _ hpt,
    integral_four_term_sphere (integrable_rankOneDiff_moment i j i' j')
      (integrable_rankOneDiff_moment (Fin.append i c) (Fin.append j c) i' j')
      (integrable_rankOneDiff_moment i j (Fin.append i' c) (Fin.append j' c))
      (integrable_rankOneDiff_moment (Fin.append i c) (Fin.append j c)
        (Fin.append i' c) (Fin.append j' c))]
  by_cases hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')
  · rw [ite_eq_left hperm]
    let α : Fin n → ℕ := fun k ↦ seqMult k (Fin.append i j')
    have hp1 := (isSeqPerm_append_const_left_iff (k := 1) i j i' j' s).mpr hperm
    have hp2 := (isSeqPerm_append_const_right_iff (k := 1) i j i' j' s).mpr hperm
    have hp3 := (isSeqPerm_append_const_left_iff (k := 1) i j
      (Fin.append i' c) (Fin.append j' c) s).mpr hp2
    rw [rankOneDiffMatrix_moment_eq_of_isSeqPerm hn i j i' j' hperm,
      rankOneDiffMatrix_moment_eq_of_isSeqPerm hn _ _ _ _ hp1,
      rankOneDiffMatrix_moment_eq_of_isSeqPerm hn _ _ _ _ hp2,
      rankOneDiffMatrix_moment_eq_of_isSeqPerm hn _ _ _ _ hp3]
    have hm1 (t : Fin n) : seqMult t (Fin.append (Fin.append i (fun _ : Fin 1 ↦ s)) j') =
        α t + if t = s then 1 else 0 := by
      dsimp only [α]; simp only [seqMult_append, seqMult_const]; omega
    have hm2 (t : Fin n) : seqMult t (Fin.append i (Fin.append j' (fun _ : Fin 1 ↦ s))) =
        α t + if t = s then 1 else 0 := by
      dsimp only [α]; simp only [seqMult_append, seqMult_const]; omega
    have hm3 (t : Fin n) : seqMult t (Fin.append (Fin.append i (fun _ : Fin 1 ↦ s))
        (Fin.append j' (fun _ : Fin 1 ↦ s))) = α t + if t = s then 2 else 0 := by
      dsimp only [α]; simp only [seqMult_append, seqMult_const]
      by_cases hts : t = s <;> simp only [hts, ↓reduceIte] <;> omega
    dsimp only [c]; simp_rw [hm1, hm2, hm3]
    rw [prod_filter_lt_lastIndex_add_ite hn α s 1, prod_filter_lt_lastIndex_add_ite hn α s 2,
      risingFactorial_succ (n : ℂ) m, risingFactorial_succ (n : ℂ) l]
    have hnm_nz : (n : ℂ) + (m : ℂ) ≠ 0 := natCast_add_ne_zero (by omega)
    have hnl_nz : (n : ℂ) + (l : ℂ) ≠ 0 := natCast_add_ne_zero (by omega)
    by_cases hs : s < lastIndex hn
    · simp only [hs, ↓reduceIte, ite_eq_right (ne_of_lt hs).symm, add_zero, risingFactorial_one,
        risingFactorial_succ ((α s : ℂ) + 1) 1]
      dsimp only [α]
      field_simp [risingFactorial_natCast_ne_zero hn m, risingFactorial_natCast_ne_zero hn l,
        hnm_nz, hnl_nz]
      push_cast; ring
    · simp only [hs, ↓reduceIte, ite_eq_left (eq_lastIndex_of_not_lt hn hs).symm, mul_one,
        show α (lastIndex hn) + 2 = (α (lastIndex hn) + 1) + 1 by rfl,
        risingFactorial_succ (n : ℂ) (α (lastIndex hn) + 1),
        risingFactorial_succ (n : ℂ) (α (lastIndex hn))]
      dsimp only [α]
      field_simp [risingFactorial_natCast_ne_zero hn m, risingFactorial_natCast_ne_zero hn l,
        hnm_nz, hnl_nz]
      push_cast; ring
  · rw [ite_eq_right hperm]
    have hn2 : ¬ IsSeqPerm (Fin.append i (Fin.append j' c)) (Fin.append j (Fin.append i' c)) :=
      fun hp ↦ hperm ((isSeqPerm_append_const_right_iff i j i' j' s).mp hp)
    rw [rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm hn i j i' j' hperm,
      rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm hn _ _ _ _
        (fun hp ↦ hperm ((isSeqPerm_append_const_left_iff i j i' j' s).mp hp)),
      rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm hn _ _ _ _ hn2,
      rankOneDiffMatrix_moment_eq_zero_of_not_isSeqPerm hn _ _ _ _
        (fun hp ↦ hn2 ((isSeqPerm_append_const_left_iff i j
          (Fin.append i' c) (Fin.append j' c) s).mp hp))]
    ring

/-- Vanishing part of `\label{prop:two_r}` (`CollinsMatsumoto20251024.tex:660-670`). -/
theorem reflectionDiagNormSq_moment_eq_zero_of_not_isSeqPerm {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n)
    (hnot : ¬ IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
          ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  rw [reflectionDiagNormSq_moment hn i j i' j' s, ite_eq_right hnot]

/-- Surviving value of `\label{prop:two_r}` (`CollinsMatsumoto20251024.tex:671-683`). -/
theorem reflectionDiagNormSq_moment_eq_of_isSeqPerm {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n)
    (hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
          (∏ r : Fin l, starRingEnd ℂ
            (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
          ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
          ((seqMult k (Fin.append i j')).factorial : ℂ)) *
        (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
          (risingFactorial (n : ℂ) (m + 1) * risingFactorial (n : ℂ) (l + 1))) *
        (if s < lastIndex hn then
          ((n : ℂ) + (m : ℂ)) * ((n : ℂ) + (l : ℂ)) -
            ((seqMult s (Fin.append i j') : ℂ) + 1) * (2 * (n : ℂ) + (m : ℂ) + (l : ℂ)) +
            ((seqMult s (Fin.append i j') : ℂ) + 1) * ((seqMult s (Fin.append i j') : ℂ) + 2)
        else (n : ℂ) + ((m : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) *
            ((l : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) +
            (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) := by
  rw [reflectionDiagNormSq_moment hn i j i' j' s, ite_eq_left hperm]

/-- Combined surviving form of `\label{prop:two_r}` (`CollinsMatsumoto20251024.tex:671-683`). -/
theorem reflectionDiagNormSq_moment_of_isSeqPerm {n m l : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (i' j' : Fin l → Fin n) (s : Fin n)
    (hperm : IsSeqPerm (Fin.append i j') (Fin.append j i')) :
    (∀ k : Fin n, seqMult k (Fin.append i j') = seqMult k (Fin.append j i')) ∧
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (∏ r : Fin m, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r)) *
            (∏ r : Fin l, starRingEnd ℂ
              (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i' r) (j' r))) *
            ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2)
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            ((seqMult k (Fin.append i j')).factorial : ℂ)) *
          (risingFactorial (n : ℂ) (seqMult (lastIndex hn) (Fin.append i j')) /
            (risingFactorial (n : ℂ) (m + 1) * risingFactorial (n : ℂ) (l + 1))) *
          (if s < lastIndex hn then
            ((n : ℂ) + (m : ℂ)) * ((n : ℂ) + (l : ℂ)) -
              ((seqMult s (Fin.append i j') : ℂ) + 1) * (2 * (n : ℂ) + (m : ℂ) + (l : ℂ)) +
              ((seqMult s (Fin.append i j') : ℂ) + 1) * ((seqMult s (Fin.append i j') : ℂ) + 2)
          else (n : ℂ) + ((m : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) *
              ((l : ℂ) - (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) +
              (seqMult (lastIndex hn) (Fin.append i j') : ℂ)) :=
  ⟨(isSeqPerm_iff_forall_seqMult_eq _ _).mp hperm,
    reflectionDiagNormSq_moment_eq_of_isSeqPerm hn i j i' j' s hperm⟩

/-! ### 5. Two-Diagonal Reflection Norm-Square Moment Evaluations -/

private lemma integrable_pow_mul_reflection_norm_sq {n : ℕ} (i₀ s : Fin n) (a b : ℕ) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀) ^ a *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀)) ^ b *
          ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ : ℂ) ^ 2))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have hm := (((measurable_rankOneDiff_entry i₀ i₀).pow_const a).mul
    ((Complex.continuous_conj.measurable.comp
      (measurable_rankOneDiff_entry i₀ i₀)).pow_const b)).mul
    ((Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp (measurable_reflection_entry s s))).pow_const 2)
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ a * (2 : ℝ) ^ b * 9)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hp := norm_rankOneDiffMatrix_apply_le_two (x := x) i₀ i₀
  have hr := norm_reflectionMatrix_apply_le_three x s s
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  have hsq : ‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s‖ ^ 2 ≤ 9 := by
    nlinarith [norm_nonneg (reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) s s)]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp a)
      (pow_le_pow_left₀ (norm_nonneg _) hp b) (by positivity) (by positivity))
    hsq (by positivity) (by positivity)

/-- Four moment identities in `\label{example:two_r}` (`CollinsMatsumoto20251024.tex:690-703`):
for $n > 1$, $\mathbb{E}[|r_{n n}|^2] = \frac{1}{n}$,
$\mathbb{E}[p_{11} |r_{n n}|^2] = \frac{1}{n(n+1)}$,
$\mathbb{E}[p_{11} \overline{p_{11}} |r_{n n}|^2] = \frac{2}{n^2(n+1)}$, and
$\mathbb{E}[|r_{11} r_{n n}|^2] = \frac{n^2 - n + 2}{n^2(n+1)}$. -/
theorem reflectionMatrix_example_2_11 {n : ℕ} (hn : 1 < n) :
    let i₀ : Fin n := ⟨0, by omega⟩; let l : Fin n := lastIndex (by omega)
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 1 / (n : ℂ)) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀ *
          ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 1 / ((n : ℂ) * ((n : ℂ) + 1))) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀ *
          starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀) *
          ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 2 / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀ *
            reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ((n : ℂ) ^ 2 - (n : ℂ) + 2) / ((n : ℂ) ^ 2 * ((n : ℂ) + 1))) := by
  intro i₀ l; have hn1 : 1 ≤ n := by omega
  have hi₀_lt : i₀ < l := by rw [Fin.lt_def, lastIndex_val]; dsimp [i₀]; omega
  have hn_nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_nz : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hrf2 : risingFactorial (n : ℂ) 2 = (n : ℂ) * ((n : ℂ) + 1) := by
    rw [risingFactorial_succ, risingFactorial_one]; simp
  let f (a b : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : ℂ :=
    (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀) ^ a *
      (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀)) ^ b *
      ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2)
  have hpow_eval (a b : ℕ) : ∫ x, f a b x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (((a + b).factorial : ℂ) /
        (risingFactorial (n : ℂ) (a + 1) * risingFactorial (n : ℂ) (b + 1))) *
        ((n : ℂ) + (a : ℂ) * (b : ℂ)) := by
    let ua : Fin a → Fin n := fun _ ↦ i₀; let ub : Fin b → Fin n := fun _ ↦ i₀
    refine Eq.trans (integral_sphere_congr (fun x ↦
      (∏ r : Fin a, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (ua r) (ua r)) *
        (∏ r : Fin b, starRingEnd ℂ
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (ub r) (ub r))) *
        ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2))
      fun _ ↦ by simp [f, ua, ub]) ?_
    rw [reflectionDiagNormSq_moment_eq_of_isSeqPerm hn1 ua ua ub ub l (isSeqPerm_refl _),
      ite_eq_right (lt_irrefl l)]
    have hprod : (∏ k ∈ Finset.univ.filter (· < l),
        ((seqMult k (Fin.append ua ub)).factorial : ℂ)) = ((a + b).factorial : ℂ) := by
      rw [Finset.prod_eq_single i₀]
      · simp [ua, ub, seqMult_const]
      · intro k _ hne; simp [ua, ub, seqMult_const, hne]
      · intro h; simp [hi₀_lt] at h
    have hl_mult : seqMult l (Fin.append ua ub) = 0 := by
      simp [ua, ub, seqMult_const, ne_of_gt hi₀_lt]
    rw [hprod, hl_mult, risingFactorial_zero, Nat.cast_zero, sub_zero, add_zero]; ring
  refine ⟨(integral_sphere_congr (f 0 0) fun _ ↦ by simp [f]).trans
      ((hpow_eval 0 0).trans (by simp [risingFactorial_one]; field_simp [hn_nz])),
    (integral_sphere_congr (f 1 0) fun _ ↦ by simp [f]).trans
      ((hpow_eval 1 0).trans (by simp [risingFactorial_one, hrf2]; field_simp [hn_nz, hn1_nz])),
    (integral_sphere_congr (f 1 1) fun _ ↦ by simp [f]).trans ((hpow_eval 1 1).trans (by
      simp [show (1 + 1 : ℕ) = 2 by rfl, Nat.factorial_two, hrf2]; field_simp [hn_nz, hn1_nz])),
    ?_⟩
  have hpt : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ((‖reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) i₀ i₀ *
          reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) l l‖ : ℂ) ^ 2) =
        f 0 0 x - f 1 0 x - f 0 1 x + f 1 1 x := fun x ↦ by
    simp only [f, pow_zero, pow_one]
    rw [norm_mul, Complex.ofReal_mul, mul_pow, ofReal_norm_sq_eq_mul_conj,
      reflectionMatrix_apply_eq_one_sub (x : EuclideanSpace ℂ (Fin n)) i₀ i₀, ite_eq_left rfl,
      map_sub, map_one]; ring
  rw [integral_sphere_congr _ hpt,
    integral_four_term_sphere (integrable_pow_mul_reflection_norm_sq i₀ l 0 0)
      (integrable_pow_mul_reflection_norm_sq i₀ l 1 0)
      (integrable_pow_mul_reflection_norm_sq i₀ l 0 1)
      (integrable_pow_mul_reflection_norm_sq i₀ l 1 1),
    hpow_eval 0 0, hpow_eval 1 0, hpow_eval 0 1, hpow_eval 1 1]
  simp only [zero_add, show (1 + 1 : ℕ) = 2 by rfl, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, risingFactorial_one, hrf2]
  field_simp [hn_nz, hn1_nz]; ring

/-! ### 6. Distinct-Row and Permutation Reflection Moments -/

/-- Number of index coincidences $f(\bm{i}, \bm{j}) = |\{h \in \mathrm{Fin}\,m \mid i_h = j_h\}|$
between two sequences (`CollinsMatsumoto20251024.tex:722`). -/
def seqCoincidenceCount {m n : ℕ} (i j : Fin m → Fin n) : ℕ :=
  (Finset.univ.filter fun h : Fin m ↦ i h = j h).card

/-- Definitional expansion of `seqCoincidenceCount`. -/
theorem seqCoincidenceCount_def {m n : ℕ} (i j : Fin m → Fin n) :
    seqCoincidenceCount i j = (Finset.univ.filter fun h : Fin m ↦ i h = j h).card := by rfl

/-- The coincidence count `seqCoincidenceCount i j` is at most the sequence length `m`. -/
theorem seqCoincidenceCount_le {m n : ℕ} (i j : Fin m → Fin n) : seqCoincidenceCount i j ≤ m := by
  rw [seqCoincidenceCount_def]
  simpa using Finset.card_le_univ (Finset.univ.filter fun h : Fin m ↦ i h = j h)

private lemma prod_reflection_subset_expansion {m n : ℕ} (x : EuclideanSpace ℂ (Fin n))
    (i j : Fin m → Fin n) :
    let F := Finset.univ.filter fun h : Fin m ↦ i h = j h
    let NF := Finset.univ.filter fun h : Fin m ↦ ¬ i h = j h
    (∏ h : Fin m, reflectionMatrix x (i h) (j h)) =
      ∑ S ∈ F.powerset,
        (-1 : ℂ) ^ (S ∪ NF).card * ∏ h ∈ S ∪ NF, rankOneDiffMatrix x (i h) (j h) := by
  intro F NF
  have hdisj : Disjoint F NF := Finset.disjoint_left.mpr
    fun _ hF hNF ↦ (Finset.mem_filter.mp hNF).2 (Finset.mem_filter.mp hF).2
  have hunion : F ∪ NF = Finset.univ := by ext h; by_cases hij : i h = j h <;> simp [F, NF, hij]
  conv_lhs => rw [← hunion, Finset.prod_union hdisj]
  have hF_eq : (∏ h ∈ F, reflectionMatrix x (i h) (j h)) =
      ∑ S ∈ F.powerset, ∏ h ∈ S, (-rankOneDiffMatrix x (i h) (j h)) := by
    rw [Finset.prod_congr rfl fun h hF ↦ show reflectionMatrix x (i h) (j h) =
        (-rankOneDiffMatrix x (i h) (j h)) + 1 by
      rw [reflectionMatrix_apply_eq_one_sub, ite_eq_left (Finset.mem_filter.mp hF).2]; ring,
      Finset.prod_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hNF_eq : (∏ h ∈ NF, reflectionMatrix x (i h) (j h)) =
      ∏ h ∈ NF, (-rankOneDiffMatrix x (i h) (j h)) := Finset.prod_congr rfl fun h hNF ↦ by
    rw [reflectionMatrix_apply_eq_one_sub, ite_eq_right (Finset.mem_filter.mp hNF).2, zero_sub]
  rw [hF_eq, hNF_eq, Finset.sum_mul]; refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [← Finset.prod_union (Disjoint.mono_left (Finset.mem_powerset.mp hS) hdisj),
    Finset.prod_congr rfl
      (fun _ _ ↦ show -rankOneDiffMatrix x _ _ = (-1 : ℂ) * rankOneDiffMatrix x _ _ by ring),
    Finset.prod_mul_distrib, Finset.prod_const]

private lemma finset_prod_rankOneDiff_eq_fin_prod {m n : ℕ} (i j : Fin m → Fin n)
    (U : Finset (Fin m)) (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (∏ h ∈ U, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i h) (j h)) =
      (∏ r : Fin U.card, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n))
          (i (U.equivFin.symm r)) (j (U.equivFin.symm r))) *
        ∏ r : Fin 0, starRingEnd ℂ
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (![] r) (![] r)) := by
  simp only [Fin.prod_univ_zero, mul_one]
  rw [← U.prod_coe_sort (fun h ↦ rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i h) (j h))]
  exact (Equiv.prod_comp U.equivFin.symm _).symm

private lemma integrable_finset_rankOneDiff_prod {m n : ℕ} (i j : Fin m → Fin n)
    (U : Finset (Fin m)) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ∏ h ∈ U, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i h) (j h))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  simp_rw [finset_prod_rankOneDiff_eq_fin_prod i j U]; exact integrable_rankOneDiff_moment _ _ _ _

private lemma finset_prod_moment_eq {m n : ℕ} (hn : 1 ≤ n) (i j : Fin m → Fin n)
    (U : Finset (Fin m)) (hcompl_eq : ∀ h ∉ U, i h = j h) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ h ∈ U, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i h) (j h))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if IsSeqPerm j i then
        (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
            (((U.filter fun h ↦ i h = k).card.factorial : ℂ))) *
          (risingFactorial (n : ℂ) (U.filter fun h ↦ i h = lastIndex hn).card /
            risingFactorial (n : ℂ) U.card)
      else 0 := by
  let e : Fin U.card ≃ U := U.equivFin.symm
  let iU : Fin U.card → Fin n := fun r ↦ i (e r); let jU : Fin U.card → Fin n := fun r ↦ j (e r)
  have hmult_seq (u : Fin m → Fin n) (k : Fin n) :
      seqMult k (fun r : Fin U.card ↦ u (e r)) = (U.filter fun h ↦ u h = k).card := by
    rw [seqMult_def]
    refine Finset.card_bij (fun r _ ↦ (e r).1)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨(e r).2, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ _ _ hval ↦ e.injective (Subtype.ext hval)) fun h hh ↦ ?_
    obtain ⟨hU, huk⟩ := Finset.mem_filter.mp hh
    exact ⟨e.symm ⟨h, hU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [huk]⟩, by simp⟩
  have hperm_iff : IsSeqPerm (Fin.append iU ![]) (Fin.append jU ![]) ↔ IsSeqPerm j i := by
    rw [isSeqPerm_iff_forall_seqMult_eq, isSeqPerm_iff_forall_seqMult_eq]
    refine forall_congr' fun k ↦ ?_
    simp only [seqMult_append, seqMult_vecEmpty, add_zero, iU, jU, hmult_seq]
    have hsplit (u : Fin m → Fin n) :
        seqMult k u = (U.filter fun h ↦ u h = k).card + (Uᶜ.filter fun h ↦ u h = k).card := by
      rw [seqMult_def, ← Finset.card_union_of_disjoint]
      · congr 1; ext h; by_cases hh : h ∈ U <;> simp [hh]
      · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
    have hcompl_card : (Uᶜ.filter fun h ↦ i h = k) = Uᶜ.filter fun h ↦ j h = k := by
      ext h; simp only [Finset.mem_filter, Finset.mem_compl]
      exact and_congr_right fun hh ↦ by rw [hcompl_eq h hh]
    have hi := hsplit i; have hj := hsplit j; rw [hcompl_card] at hi; omega
  rw [integral_sphere_congr _ (finset_prod_rankOneDiff_eq_fin_prod i j U),
    rankOneDiffMatrix_moment hn iU jU ![] ![]]
  by_cases hji : IsSeqPerm j i
  · rw [ite_eq_left (hperm_iff.mpr hji), ite_eq_left hji]
    simp only [seqMult_append, seqMult_vecEmpty, add_zero, risingFactorial_zero, mul_one, iU,
      hmult_seq]
  · rw [ite_eq_right (fun hp ↦ hji (hperm_iff.mp hp)), ite_eq_right hji]

/-- Unified distinct-row reflection moment formula (`\label{eq:ascention_proto}`,
`CollinsMatsumoto20251024.tex:706-751`). -/
theorem reflectionRowDistinct_moment {n m : ℕ} (hn : 1 ≤ n) (i j : Fin m → Fin n)
    (hi_inj : Function.Injective i) (hi_ne : ∀ h : Fin m, i h ≠ lastIndex hn) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if IsSeqPerm j i then
        ∑ t ∈ Finset.range (seqCoincidenceCount i j + 1),
          (-1 : ℂ) ^ (m - t) * (Nat.choose (seqCoincidenceCount i j) t : ℂ) *
            (1 / risingFactorial (n : ℂ) (m - t))
      else 0 := by
  let F := Finset.univ.filter fun h : Fin m ↦ i h = j h
  let NF := Finset.univ.filter fun h : Fin m ↦ ¬ i h = j h
  rw [integral_sphere_congr _ (fun x ↦ prod_reflection_subset_expansion _ i j),
    (integrable_and_integral_finset_sum_sphere F.powerset fun S _ ↦
      (integrable_finset_rankOneDiff_prod i j (S ∪ NF)).const_mul _).2]
  by_cases hperm : IsSeqPerm j i
  · rw [ite_eq_left hperm]
    have hdisj : Disjoint F NF := Finset.disjoint_left.mpr
      fun _ hF hNF ↦ (Finset.mem_filter.mp hNF).2 (Finset.mem_filter.mp hF).2
    have hcard_tot : F.card + NF.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj,
        show F ∪ NF = Finset.univ by ext h; by_cases hij : i h = j h <;> simp [F, NF, hij],
        Finset.card_univ, Fintype.card_fin]
    have hf_eq : F.card = seqCoincidenceCount i j := (seqCoincidenceCount_def i j).symm
    have hNF_card : NF.card = m - seqCoincidenceCount i j := by omega
    have hterm : ∀ S ∈ F.powerset,
        (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, (-1 : ℂ) ^ (S ∪ NF).card *
            ∏ h ∈ S ∪ NF, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin n)) (i h) (j h)
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) =
        (-1 : ℂ) ^ (S.card + (m - seqCoincidenceCount i j)) *
          (1 / risingFactorial (n : ℂ) (S.card + (m - seqCoincidenceCount i j))) := by
      intro S hS; rw [integral_const_mul]
      have hcompl : ∀ h ∉ S ∪ NF, i h = j h := fun h hh ↦ by
        by_contra hne
        exact hh (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hne⟩))
      rw [finset_prod_moment_eq hn i j (S ∪ NF) hcompl, ite_eq_left hperm]
      have hU_card : (S ∪ NF).card = S.card + (m - seqCoincidenceCount i j) := by
        rw [Finset.card_union_of_disjoint (Disjoint.mono_left (Finset.mem_powerset.mp hS) hdisj),
          hNF_card]
      have hprod_one : (∏ k ∈ Finset.univ.filter (· < lastIndex hn),
          ((((S ∪ NF).filter fun h ↦ i h = k).card.factorial : ℂ))) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by
          have hle1 : ((S ∪ NF).filter fun h ↦ i h = k).card ≤ 1 := by
            rw [Finset.card_le_one_iff]; intro a b ha hb
            exact hi_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          interval_cases ((S ∪ NF).filter fun h ↦ i h = k).card <;> simp
      have hlast_zero : ((S ∪ NF).filter fun h ↦ i h = lastIndex hn).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun h _ ↦ hi_ne h
      rw [hU_card, hprod_one, hlast_zero, risingFactorial_zero, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_powerset,
      Finset.sum_congr rfl fun s (_ : s ∈ Finset.range (F.card + 1)) ↦ by
        rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
          Finset.sum_const, Finset.card_powersetCard, hf_eq, nsmul_eq_mul],
      hf_eq, ← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htf : t ≤ seqCoincidenceCount i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hfm : seqCoincidenceCount i j ≤ m := seqCoincidenceCount_le i j
    rw [Nat.choose_symm htf, show seqCoincidenceCount i j - t + (m - seqCoincidenceCount i j) =
      m - t by omega]; ring
  · rw [ite_eq_right hperm]; refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [integral_const_mul, finset_prod_moment_eq hn i j (S ∪ NF) (fun h hh ↦ by
      by_contra hne
      exact hh (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hne⟩))),
      ite_eq_right hperm, mul_zero]

/-- Vanishing part of `\label{eq:ascention_proto}` (`CollinsMatsumoto20251024.tex:706-717`). -/
theorem reflectionRowDistinct_moment_eq_zero_of_not_isSeqPerm {n m : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (hi_inj : Function.Injective i)
    (hi_ne : ∀ h : Fin m, i h ≠ lastIndex hn) (hnot : ¬ IsSeqPerm j i) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  rw [reflectionRowDistinct_moment hn i j hi_inj hi_ne, ite_eq_right hnot]

/-- Surviving value of `\label{eq:ascention_proto}` (`CollinsMatsumoto20251024.tex:706-723`). -/
theorem reflectionRowDistinct_moment_eq_of_isSeqPerm {n m : ℕ} (hn : 1 ≤ n)
    (i j : Fin m → Fin n) (hi_inj : Function.Injective i)
    (hi_ne : ∀ h : Fin m, i h ≠ lastIndex hn) (hperm : IsSeqPerm j i) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin m, reflectionMatrix (x : EuclideanSpace ℂ (Fin n)) (i r) (j r))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∑ t ∈ Finset.range (seqCoincidenceCount i j + 1),
        (-1 : ℂ) ^ (m - t) * (Nat.choose (seqCoincidenceCount i j) t : ℂ) *
          (1 / risingFactorial (n : ℂ) (m - t)) := by
  rw [reflectionRowDistinct_moment hn i j hi_inj hi_ne, ite_eq_left hperm]

/-- Symmetric-group permutation moment of $R_n(x)$ (`\label{ex:permutation_r}`,
`CollinsMatsumoto20251024.tex:755-764`): for $k < n$ and $\sigma \in \mathfrak{S}_k$,
$\mathbb{E}[r_{1 \sigma(1)} \cdots r_{k \sigma(k)}] = \sum_{t=0}^{\mathsf{f}(\sigma)} (-1)^{k-t}
\binom{\mathsf{f}(\sigma)}{t} \frac{1}{n^{\uparrow (k-t)}} = \mathrm{as}_{k, n}(\sigma)$. -/
theorem reflectionMatrix_perm_moment {k n : ℕ} (hkn : k < n) (σ : Equiv.Perm (Fin k)) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin k, reflectionMatrix (x : EuclideanSpace ℂ (Fin n))
          (Fin.castLE hkn.le r) (Fin.castLE hkn.le (σ r)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∑ t ∈ Finset.range (fixedCount σ + 1),
        (-1 : ℂ) ^ (k - t) * (Nat.choose (fixedCount σ) t : ℂ) *
          (1 / risingFactorial (n : ℂ) (k - t))) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ r : Fin k, reflectionMatrix (x : EuclideanSpace ℂ (Fin n))
          (Fin.castLE hkn.le r) (Fin.castLE hkn.le (σ r)))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = ascensionFun k n σ) := by
  have hn : 1 ≤ n := by omega
  let i : Fin k → Fin n := Fin.castLE hkn.le
  let j : Fin k → Fin n := fun r ↦ Fin.castLE hkn.le (σ r)
  have hi_inj : Function.Injective i := Fin.castLE_injective hkn.le
  have hi_ne : ∀ r : Fin k, i r ≠ lastIndex hn := fun r h ↦ by
    have hval := congrArg Fin.val h; simp only [i, Fin.val_castLE, lastIndex_val] at hval; omega
  have hperm : IsSeqPerm j i := isSeqPerm_symm ((isSeqPerm_def i j).mpr ⟨σ, rfl⟩)
  have hcoinc : seqCoincidenceCount i j = fixedCount σ := by
    rw [seqCoincidenceCount_def, fixedCount_def]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i, j, hi_inj.eq_iff, eq_comm]
  have hsum := reflectionRowDistinct_moment_eq_of_isSeqPerm hn i j hi_inj hi_ne hperm
  rw [hcoinc] at hsum; exact ⟨hsum, hsum.trans (ascensionFun_def k n σ).symm⟩

/-! ### 7. Kummer's Confluent Hypergeometric Representation (`L766-777`) -/

/-- Kummer's confluent hypergeometric series $M(a, b, z) = \sum_{k=0}^\infty \frac{a^{\uparrow
k}}{b^{\uparrow k}} \frac{z^k}{k!}$ (`CollinsMatsumoto20251024.tex:769-771`), defined via `tsum`
(defaulting to $0$ when not summable; see `summable_kummerConfluentHypergeometric`). -/
def kummerConfluentHypergeometric (a b z : ℂ) : ℂ :=
  ∑' k : ℕ, (risingFactorial a k / risingFactorial b k) * (z ^ k / (k.factorial : ℂ))

/-- Definitional expansion of `kummerConfluentHypergeometric`. -/
theorem kummerConfluentHypergeometric_def (a b z : ℂ) :
    kummerConfluentHypergeometric a b z =
      ∑' k : ℕ, (risingFactorial a k / risingFactorial b k) * (z ^ k / (k.factorial : ℂ)) := by
  rfl

/-- At $z = 0$, Kummer's confluent hypergeometric series evaluates to $1$. -/
@[simp]
theorem kummerConfluentHypergeometric_zero_right (a b : ℂ) :
    kummerConfluentHypergeometric a b 0 = 1 := by
  rw [kummerConfluentHypergeometric_def, tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, zero_div, mul_zero]

/-- Kummer's confluent hypergeometric series converges for all $a, b, z \in \mathbb{C}$ when
$b \notin \{0, -1, -2, \dots\}$ (`CollinsMatsumoto20251024.tex:769-771`). -/
theorem summable_kummerConfluentHypergeometric (a b z : ℂ) (hb : ∀ j : ℕ, b + (j : ℂ) ≠ 0) :
    Summable fun k : ℕ ↦
      (risingFactorial a k / risingFactorial b k) * (z ^ k / (k.factorial : ℂ)) := by
  let f : ℕ → ℂ := fun k ↦
    (risingFactorial a k / risingFactorial b k) * (z ^ k / (k.factorial : ℂ))
  have hrf_b_nz (k : ℕ) : risingFactorial b k ≠ 0 := by
    rw [risingFactorial_def, Finset.prod_ne_zero_iff]; exact fun j _ ↦ hb j
  have hstep (k : ℕ) :
      f (k + 1) = (((a + (k : ℂ)) / (b + (k : ℂ))) * (z / ((k + 1 : ℕ) : ℂ))) * f k := by
    dsimp only [f]
    rw [risingFactorial_succ a k, risingFactorial_succ b k, pow_succ, Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [hrf_b_nz k, hb k, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 * ‖b‖ + 1) (4 * (‖a‖ + 1) * ‖z‖))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  rw [Filter.eventually_atTop]; refine ⟨N, fun k hk ↦ ?_⟩
  have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkb : 2 * ‖b‖ + 1 ≤ (k : ℝ) := (le_max_left _ _).trans (hN.trans hkR)
  have hkaz : 4 * (‖a‖ + 1) * ‖z‖ ≤ (k : ℝ) := (le_max_right _ _).trans (hN.trans hkR)
  have hbk_lower : ((k : ℝ) + 1) / 2 ≤ ‖b + (k : ℂ)‖ := by
    have htri : ‖(k : ℂ)‖ ≤ ‖b + (k : ℂ)‖ + ‖-b‖ := by simpa using norm_add_le (b + (k : ℂ)) (-b)
    rw [Complex.norm_natCast, norm_neg] at htri; linarith
  have hbk_pos : 0 < ‖b + (k : ℂ)‖ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hak_upper : ‖a + (k : ℂ)‖ ≤ (‖a‖ + 1) * ((k : ℝ) + 1) := by
    have htri := norm_add_le a (k : ℂ); rw [Complex.norm_natCast] at htri
    nlinarith [norm_nonneg a, Nat.cast_nonneg (α := ℝ) k]
  have hratio : ‖((a + (k : ℂ)) / (b + (k : ℂ))) * (z / ((k + 1 : ℕ) : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one,
      div_mul_div_comm, div_le_iff₀ (mul_pos hbk_pos (by positivity))]
    have hnum : ‖a + (k : ℂ)‖ * ‖z‖ ≤ ((‖a‖ + 1) * ‖z‖) * ((k : ℝ) + 1) := by
      nlinarith [norm_nonneg z]
    have hden : (((k : ℝ) + 1) / 2) * ((k : ℝ) + 1) ≤ ‖b + (k : ℂ)‖ * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hbk_lower (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  change ‖f (k + 1)‖ ≤ (1 / 2) * ‖f k‖; rw [hstep k, norm_mul]
  exact mul_le_mul_of_nonneg_right hratio (norm_nonneg (f k))

/-- Kummer confluent hypergeometric representation of the ascension prototype sum
(`CollinsMatsumoto20251024.tex:773-776`): for $n \ge 1$ and $f \le m$,
$\sum_{t=0}^f (-1)^{m-t} \binom{f}{t} \frac{1}{n^{\uparrow (m-t)}} =
\frac{(-1)^{m-f}}{n^{\uparrow (m-f)}} M(-f, n + m - f, 1)$. -/
theorem ascention_proto_eq_kummerConfluentHypergeometric {n m f : ℕ} (hn : 1 ≤ n) (hfm : f ≤ m) :
    (∑ t ∈ Finset.range (f + 1),
        (-1 : ℂ) ^ (m - t) * (Nat.choose f t : ℂ) * (1 / risingFactorial (n : ℂ) (m - t))) =
      ((-1 : ℂ) ^ (m - f) / risingFactorial (n : ℂ) (m - f)) *
        kummerConfluentHypergeometric (-(f : ℂ)) ((n : ℂ) + (m : ℂ) - (f : ℂ)) 1 := by
  rw [kummerConfluentHypergeometric_def]
  have hsupp : ∀ k ∉ Finset.range (f + 1),
      (risingFactorial (-(f : ℂ)) k / risingFactorial ((n : ℂ) + (m : ℂ) - (f : ℂ)) k) *
        ((1 : ℂ) ^ k / (k.factorial : ℂ)) = 0 := fun k hk ↦ by
    rw [risingFactorial_neg_natCast_of_lt (not_lt.mp (Finset.mem_range.not.mp hk)),
      zero_div, zero_mul]
  rw [tsum_eq_sum hsupp, Finset.mul_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkf : k ≤ f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub_idx : m - (f - k) = (m - f) + k := by omega
  have hb_eq : (n : ℂ) + (m : ℂ) - (f : ℂ) = (n : ℂ) + ((m - f : ℕ) : ℂ) := by
    rw [Nat.cast_sub hfm]; ring
  rw [Nat.choose_symm hkf, hsub_idx, one_pow, hb_eq, risingFactorial_add (n : ℂ) (m - f) k,
    show (risingFactorial (-(f : ℂ)) k / risingFactorial ((n : ℂ) + ((m - f : ℕ) : ℂ)) k) *
        (1 / (k.factorial : ℂ)) =
      (risingFactorial (-(f : ℂ)) k / (k.factorial : ℂ)) *
        (1 / risingFactorial ((n : ℂ) + ((m - f : ℕ) : ℂ)) k) by ring,
    risingFactorial_neg_natCast_div_factorial hkf, pow_add]
  field_simp [risingFactorial_natCast_ne_zero hn (m - f),
    risingFactorial_add_natCast_ne_zero hn (m - f) k]

end Papers.arxiv_2510_21186
end
