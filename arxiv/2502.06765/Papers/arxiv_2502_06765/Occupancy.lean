module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Concentration.SelfBounding.Strong
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Occupancy Inequalities for Discrete Independent Samples

Formalization of the finite-alphabet occupancy bounds in `supp.tex` (Section 2,
`\label{lem:occupancy}` and `\label{lem:occupancy_extension}`):

1. **Elementary symmetric polynomial bound on the probability simplex (`esymm_simplex_le`)**:
   `\sum_{|S|=n} \prod_{i \in S} p_i \le \binom{m}{n} m^{-n}` for every probability vector on
   `Fin m`.
2. **Upper tail for distinct observed values (`prob_uniqueCount_le_sub_one`)**:
   `\P_{P_Y^n}\{I \le n - 1\} \ge 1 - \exp(-n(n-1)/(2m))`.
3. **Strong self-bounding lower tail for distinct observed values
   (`prob_uniqueCount_le_sub_radius`)**: Lee–Barber Lemma 4
   (`n - m + m (1 - 1/m)^n \ge n(n-1)/(n + 2m)`), Jensen convexity on the simplex, and
   `(2, 0)`-strongly-self-bounding concentration yield `\P_{P_Y^n}\{I \le n - r\} \ge 1 - \alpha_0`.

## Main declarations

- `Papers.arxiv_2502_06765.uniqueCount`,
  `Papers.arxiv_2502_06765.uniqueCount_eq_sum_indicator`
- `Papers.arxiv_2502_06765.esymm_simplex_le`
- `Papers.arxiv_2502_06765.prob_uniqueCount_le_sub_one`
- `Papers.arxiv_2502_06765.prob_uniqueCount_le_sub_one_of_supported`
- `Papers.arxiv_2502_06765.occupancyExtensionRadius`
- `Papers.arxiv_2502_06765.occupancyExtensionRadius_le_sub_one`
- `Papers.arxiv_2502_06765.lee_barber_occupancy_expectation_ineq`
- `Papers.arxiv_2502_06765.prob_uniqueCount_le_sub_radius`
- `Papers.arxiv_2502_06765.prob_uniqueCount_le_sub_radius_of_supported`

## Source correspondence

Formalizes `supp.tex`, `\label{lem:occupancy}` (lines 155–170)
and `\label{lem:occupancy_extension}` (lines 204–247).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_06765

/-! ### 1. Distinct Value Count -/

section UniqueCount

/-- The number of unique values observed in a sample `Y : Fin n → α`. -/
def uniqueCount {α : Type*} [DecidableEq α] {n : ℕ} (Y : Fin n → α) : ℕ :=
  (Finset.univ.image Y).card

/-- Definitional unfolding of `uniqueCount`. -/
theorem uniqueCount_def {α : Type*} [DecidableEq α] {n : ℕ} (Y : Fin n → α) :
    uniqueCount Y = (Finset.univ.image Y).card := rfl

theorem uniqueCount_le {α : Type*} [DecidableEq α] {n : ℕ} (Y : Fin n → α) :
    uniqueCount Y ≤ n := by
  rw [uniqueCount_def]
  exact Finset.card_image_le.trans_eq (Fintype.card_fin n)

theorem uniqueCount_pos {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n) (Y : Fin n → α) :
    0 < uniqueCount Y := by
  rw [uniqueCount_def, Finset.card_pos]
  let i0 : Fin n := ⟨0, hn⟩
  exact ⟨Y i0, Finset.mem_image_of_mem Y (Finset.mem_univ i0)⟩

/-- Expresses `uniqueCount Y` on `Fin m` as the sum of indicators of bins observed at least once. -/
theorem uniqueCount_eq_sum_indicator {m n : ℕ} (Y : Fin n → Fin m) :
    uniqueCount Y =
      ∑ j : Fin m, if 0 < (Finset.univ.filter fun i : Fin n ↦ Y i = j).card then 1 else 0 := by
  have hsub : Finset.univ.image Y =
      Finset.univ.filter
        (fun j : Fin m ↦ 0 < (Finset.univ.filter fun i : Fin n ↦ Y i = j).card) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.card_pos,
      Finset.Nonempty]
  rw [uniqueCount_def, hsub, Finset.card_filter]

end UniqueCount

/-! ### 2. Elementary Symmetric Polynomial Bound and `lem:occupancy` -/

section LemmaOccupancy

/-- On the probability simplex in `ℝ^m`, the degree-`n` elementary symmetric polynomial is
maximized at the uniform vector `(1 / m, ..., 1 / m)`. -/
theorem esymm_simplex_le {m n : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : ∑ j : Fin m, p j = 1) :
    ∑ s ∈ Finset.univ.powersetCard n, ∏ j ∈ s, p j ≤
      (Nat.choose m n : ℝ) * (1 / (m : ℝ)) ^ n := by
  classical
  let k := (Finset.univ.filter fun j : Fin m ↦ p j ≠ 1 / (m : ℝ)).card
  have hk_le : ∀ (N : ℕ) (q : Fin m → ℝ),
      (Finset.univ.filter fun j : Fin m ↦ q j ≠ 1 / (m : ℝ)).card ≤ N →
      (∀ j, 0 ≤ q j) → (∑ j : Fin m, q j = 1) →
      ∑ s ∈ Finset.univ.powersetCard n, ∏ j ∈ s, q j ≤
        (Nat.choose m n : ℝ) * (1 / (m : ℝ)) ^ n := by
    intro N
    induction N with
    | zero =>
        intro q hN _ _
        have hq_eq : ∀ j : Fin m, q j = 1 / (m : ℝ) := by
          intro j
          by_contra hne
          have hmem : j ∈ Finset.univ.filter fun j : Fin m ↦ q j ≠ 1 / (m : ℝ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          have hpos : 0 < (Finset.univ.filter fun j : Fin m ↦ q j ≠ 1 / (m : ℝ)).card :=
            Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        refine le_of_eq ?_
        calc
          ∑ s ∈ Finset.univ.powersetCard n, ∏ j ∈ s, q j
              = ∑ s ∈ Finset.univ.powersetCard n, ∏ _j ∈ s, (1 / (m : ℝ)) := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                exact Finset.prod_congr rfl fun j _ ↦ hq_eq j
          _ = ∑ s ∈ Finset.univ.powersetCard n, (1 / (m : ℝ)) ^ n := by
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
          _ = (Nat.choose m n : ℝ) * (1 / (m : ℝ)) ^ n := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
    | succ N ih =>
        intro q hN hq0 hq1
        by_cases hall : ∀ j : Fin m, q j = 1 / (m : ℝ)
        · exact ih q (by
            have : (Finset.univ.filter fun j : Fin m ↦ q j ≠ 1 / (m : ℝ)) = ∅ := by
              ext j; simp [hall j]
            rw [this, Finset.card_empty]; exact Nat.zero_le N) hq0 hq1
        have hsum_diff : ∑ j : Fin m, (q j - 1 / (m : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, hq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          field_simp
          ring
        have hlt_ex : ∃ i : Fin m, q i < 1 / (m : ℝ) := by
          by_contra hno
          push Not at hno
          have hzero : ∀ j ∈ Finset.univ, q j - 1 / (m : ℝ) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hno j)).mp hsum_diff
          exact hall fun j ↦ sub_eq_zero.mp (hzero j (Finset.mem_univ j))
        have hgt_ex : ∃ j : Fin m, 1 / (m : ℝ) < q j := by
          by_contra hno
          push Not at hno
          have hdiff_le : ∀ j ∈ Finset.univ, 1 / (m : ℝ) - q j ≥ 0 := fun j _ ↦
            sub_nonneg.mpr (hno j)
          have hsum_neg : ∑ j : Fin m, (1 / (m : ℝ) - q j) = 0 := by
            simpa [Finset.sum_sub_distrib] using neg_eq_zero.mpr hsum_diff
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_le).mp hsum_neg
          exact hall fun j ↦ (sub_eq_zero.mp (hzero j (Finset.mem_univ j))).symm
        obtain ⟨i, hi⟩ := hlt_ex
        obtain ⟨j, hj⟩ := hgt_ex
        have hij : i ≠ j := fun h ↦ by subst h; linarith
        let δ : ℝ := min (1 / (m : ℝ) - q i) (q j - 1 / (m : ℝ))
        have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj)
        have hδ_le_i : δ ≤ 1 / (m : ℝ) - q i := min_le_left _ _
        have hδ_le_j : δ ≤ q j - 1 / (m : ℝ) := min_le_right _ _
        have hm_inv_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
        let q' : Fin m → ℝ := fun t ↦ if t = i then q i + δ else if t = j then q j - δ else q t
        have hq'0 : ∀ t, 0 ≤ q' t := fun t ↦ by
          dsimp only [q']
          split_ifs with hti htj
          · exact add_nonneg (hq0 i) hδ_pos.le
          · linarith
          · exact hq0 t
        have hq'1 : ∑ t : Fin m, q' t = 1 := by
          have hdiff : ∑ t : Fin m, (q' t - q t) = 0 := by
            have hsingle : ∀ t : Fin m, q' t - q t =
                (if t = i then δ else 0) + (if t = j then -δ else 0) := fun t ↦ by
              dsimp only [q']
              by_cases hti : t = i
              · subst hti; simp [hij]
              · by_cases htj : t = j
                · subst htj; simp [hij.symm]
                · simp [hti, htj]
            simp_rw [hsingle, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true]
            ring
          rw [Finset.sum_sub_distrib] at hdiff
          linarith
        have hq'_card :
            (Finset.univ.filter fun t : Fin m ↦ q' t ≠ 1 / (m : ℝ)).card ≤ N := by
          let S := Finset.univ.filter fun t : Fin m ↦ q t ≠ 1 / (m : ℝ)
          let S' := Finset.univ.filter fun t : Fin m ↦ q' t ≠ 1 / (m : ℝ)
          have hsub : S' ⊂ S := by
            rw [Finset.ssubset_iff_of_subset]
            · cases eq_or_ne (q i + δ) (1 / (m : ℝ)) with
              | inl hi_eq =>
                  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.ne⟩, ?_⟩
                  simp [S', q', hi_eq]
              | inr hi_ne =>
                  have hj_eq : q j - δ = 1 / (m : ℝ) := by
                    have hmin : δ = q j - 1 / (m : ℝ) := by
                      rcases min_cases (1 / (m : ℝ) - q i) (q j - 1 / (m : ℝ)) with
                        ⟨h1, _⟩ | ⟨h2, _⟩
                      · exact absurd (by linarith) hi_ne
                      · exact h2
                    linarith
                  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.ne'⟩, ?_⟩
                  simp [S', q', hij.symm, hj_eq]
            · intro t ht
              have ht' := (Finset.mem_filter.mp ht).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
              by_cases hti : t = i
              · subst hti; exact hi.ne
              · by_cases htj : t = j
                · subst htj; exact hj.ne'
                · simpa [q', hti, htj] using ht'
          have hlt := Finset.card_lt_card hsub
          exact Nat.le_of_lt_succ (hlt.trans_le hN)
        have hsum_le :
            ∑ s ∈ Finset.univ.powersetCard n, ∏ t ∈ s, q t ≤
              ∑ s ∈ Finset.univ.powersetCard n, ∏ t ∈ s, q' t := by
          let P : Finset (Finset (Fin m)) := Finset.univ.powersetCard n
          let P00 := P.filter fun s ↦ i ∉ s ∧ j ∉ s
          let P11 := P.filter fun s ↦ i ∈ s ∧ j ∈ s
          let P10 := P.filter fun s ↦ i ∈ s ∧ j ∉ s
          let P01 := P.filter fun s ↦ i ∉ s ∧ j ∈ s
          have hpart : ∀ (f : Fin m → ℝ),
              ∑ s ∈ P, ∏ t ∈ s, f t =
                (∑ s ∈ P00, ∏ t ∈ s, f t) + (∑ s ∈ P11, ∏ t ∈ s, f t) +
                (∑ s ∈ P10, ∏ t ∈ s, f t) + (∑ s ∈ P01, ∏ t ∈ s, f t) := by
            intro f
            have hd01 : Disjoint (P00 ∪ P11) (P10 ∪ P01) := by
              rw [Finset.disjoint_iff_ne]
              intro a ha b hb hab
              subst hab
              simp only [Finset.mem_union, Finset.mem_filter, P00, P11, P10, P01] at ha hb
              tauto
            have h00_11 : Disjoint P00 P11 :=
              Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ h1.1 h2.1
            have h10_01 : Disjoint P10 P01 :=
              Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ h1.2 h2.2
            have hunion : P = (P00 ∪ P11) ∪ (P10 ∪ P01) := by
              ext s
              simp only [Finset.mem_union, Finset.mem_filter, P00, P11, P10, P01]
              tauto
            rw [hunion, Finset.sum_union hd01, Finset.sum_union h00_11, Finset.sum_union h10_01]
            ring
          rw [hpart q, hpart q']
          have h00_eq : ∑ s ∈ P00, ∏ t ∈ s, q t = ∑ s ∈ P00, ∏ t ∈ s, q' t := by
            refine Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun t ht ↦ ?_
            have hmem := (Finset.mem_filter.mp hs).2
            have hti : t ≠ i := fun h ↦ hmem.1 (h ▸ ht)
            have htj : t ≠ j := fun h ↦ hmem.2 (h ▸ ht)
            simp [q', hti, htj]
          have h11_le : ∑ s ∈ P11, ∏ t ∈ s, q t ≤ ∑ s ∈ P11, ∏ t ∈ s, q' t := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hmem := (Finset.mem_filter.mp hs).2
            let s' := (s.erase i).erase j
            have hi_erase : i ∉ s' :=
              fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
            have hj_erase : j ∉ s' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
            have hj_si : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hmem.2⟩
            have hsplit : ∀ f : Fin m → ℝ,
                ∏ t ∈ s, f t = f i * f j * ∏ t ∈ s', f t := fun f ↦ by
              rw [← Finset.mul_prod_erase s f hmem.1, ← Finset.mul_prod_erase (s.erase i) f hj_si,
                mul_assoc]
            rw [hsplit q, hsplit q']
            have hprod_eq : ∏ t ∈ s', q t = ∏ t ∈ s', q' t := by
              refine Finset.prod_congr rfl fun t ht ↦ ?_
              have hti : t ≠ i := fun h ↦ hi_erase (h ▸ ht)
              have htj : t ≠ j := fun h ↦ hj_erase (h ▸ ht)
              simp [q', hti, htj]
            rw [hprod_eq]
            have hprod_nn : 0 ≤ ∏ t ∈ s', q' t := Finset.prod_nonneg fun t _ ↦ hq'0 t
            have hpair : q i * q j ≤ q' i * q' j := by
              have hqi' : q' i = q i + δ := by simp [q']
              have hqj' : q' j = q j - δ := by simp [q', hij.symm]
              rw [hqi', hqj']
              nlinarith
            exact mul_le_mul_of_nonneg_right hpair hprod_nn
          have h10_01_eq :
              (∑ s ∈ P10, ∏ t ∈ s, q t) + (∑ s ∈ P01, ∏ t ∈ s, q t) =
                (∑ s ∈ P10, ∏ t ∈ s, q' t) + (∑ s ∈ P01, ∏ t ∈ s, q' t) := by
            let swapIJ : Equiv.Perm (Fin m) := Equiv.swap i j
            have hbij : ∀ f : Fin m → ℝ, ∑ s ∈ P01, (∏ t ∈ s, f t) =
                ∑ s ∈ P10, ∏ t ∈ s.map swapIJ.toEmbedding, f t := by
              intro f
              refine (Finset.sum_bij (fun s _ ↦ s.map swapIJ.toEmbedding)
                (fun s hs ↦ ?_) (fun s1 _ s2 _ h ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)).symm
              · have hs' := Finset.mem_filter.mp hs
                refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
                · simp only [P, Finset.mem_powersetCard] at hs' ⊢
                  exact ⟨Finset.subset_univ _, by simpa using hs'.1.2⟩
                · simp [swapIJ, hs'.2.2]
                · simp [swapIJ, hs'.2.1]
              · exact Finset.map_injective _ h
              · refine ⟨s.map swapIJ.toEmbedding, ?_, ?_⟩
                · have hs' := Finset.mem_filter.mp hs
                  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
                  · simp only [P, Finset.mem_powersetCard] at hs' ⊢
                    exact ⟨Finset.subset_univ _, by simpa using hs'.1.2⟩
                  · simp [swapIJ, hs'.2.2]
                  · simp [swapIJ, hs'.2.1]
                · ext x
                  simp [swapIJ]
            rw [hbij q, hbij q', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hs' := Finset.mem_filter.mp hs
            have hi_s : i ∈ s := hs'.2.1
            have hj_s : j ∉ s := hs'.2.2
            have hj_ms : j ∈ s.map swapIJ.toEmbedding := by simp [swapIJ, hi_s]
            have hrem_eq : s.erase i = (s.map swapIJ.toEmbedding).erase j := by
              ext t
              simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨hti, hts⟩
                have htj : t ≠ j := fun h ↦ hj_s (h ▸ hts)
                refine ⟨htj, t, hts, ?_⟩
                simp [swapIJ, Equiv.swap_apply_of_ne_of_ne hti htj]
              · rintro ⟨htj, u, hus, rfl⟩
                have hu_ne_j : u ≠ j := fun h ↦ hj_s (h ▸ hus)
                by_cases hu_i : u = i
                · subst hu_i; simp [swapIJ] at htj
                · rw [Equiv.swap_apply_of_ne_of_ne hu_i hu_ne_j]
                  exact ⟨hu_i, hus⟩
            have hprod_rem : ∏ t ∈ s.erase i, q t = ∏ t ∈ s.erase i, q' t := by
              refine Finset.prod_congr rfl fun t ht ↦ ?_
              have hmem := Finset.mem_erase.mp ht
              have htj : t ≠ j := fun h ↦ hj_s (h ▸ hmem.2)
              simp [q', hmem.1, htj]
            have hprod_rem_map :
                ∏ t ∈ (s.map swapIJ.toEmbedding).erase j, q t = ∏ t ∈ s.erase i, q' t := by
              rw [← hrem_eq, hprod_rem]
            have h1 : ∀ f : Fin m → ℝ,
                ∏ t ∈ s, f t = f i * ∏ t ∈ s.erase i, f t :=
              fun f ↦ (Finset.mul_prod_erase s f hi_s).symm
            have h2 : ∀ f : Fin m → ℝ,
                ∏ t ∈ s.map swapIJ.toEmbedding, f t =
                  f j * ∏ t ∈ (s.map swapIJ.toEmbedding).erase j, f t :=
              fun f ↦ (Finset.mul_prod_erase (s.map swapIJ.toEmbedding) f hj_ms).symm
            rw [h1 q, h2 q, h1 q', h2 q', hprod_rem, hprod_rem_map, ← hrem_eq]
            have hpair_sum : q i + q j = q' i + q' j := by
              have hqi' : q' i = q i + δ := by simp [q']
              have hqj' : q' j = q j - δ := by simp [q', hij.symm]
              linarith
            calc
              q i * ∏ t ∈ s.erase i, q' t + q j * ∏ t ∈ s.erase i, q' t
                  = (q i + q j) * ∏ t ∈ s.erase i, q' t := by ring
              _ = (q' i + q' j) * ∏ t ∈ s.erase i, q' t := by rw [hpair_sum]
              _ = q' i * ∏ t ∈ s.erase i, q' t + q' j * ∏ t ∈ s.erase i, q' t := by ring
          linarith
        exact hsum_le.trans (ih q' hq'_card hq'0 hq'1)
  exact hk_le k p le_rfl hp0 hp1

/-- **Occupancy bound**: for i.i.d. draws `Y_1, ..., Y_n` from a distribution `P_Y` on `Fin m`,
the number of unique observed values `I` satisfies
`\P{I ≤ n - 1} ≥ 1 - \exp(-n(n - 1)/(2m))`. -/
theorem prob_uniqueCount_le_sub_one {m n : ℕ} (P : ProbabilityMeasure (Fin m)) :
    1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) ≤
      (Measure.pi fun _ : Fin n ↦ (P : Measure (Fin m))).real
        {Y | uniqueCount Y ≤ n - 1} := by
  classical
  have hm : 0 < m := by
    by_contra hm0
    have hz : m = 0 := by omega
    subst hz
    have huniv : (Set.univ : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : (P : Measure (Fin 0)) Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  let μ : Measure (Fin n → Fin m) := Measure.pi fun _ : Fin n ↦ (P : Measure (Fin m))
  have hprob : IsProbabilityMeasure μ := inferInstance
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : {Y : Fin 0 → Fin m | uniqueCount Y ≤ 0 - 1} = Set.univ := by
      ext Y
      simp [uniqueCount_def]
    rw [huniv, probReal_univ]
    simp
  have hlt : ∀ {k : ℕ}, k ≤ n → (k ≤ n - 1 ↔ k ≠ n) := fun hk ↦ by omega
  have hcompl : {Y : Fin n → Fin m | uniqueCount Y ≤ n - 1} =
      {Y : Fin n → Fin m | uniqueCount Y = n}ᶜ := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact hlt (uniqueCount_le Y)
  have hmeas_eq : MeasurableSet {Y : Fin n → Fin m | uniqueCount Y = n} :=
    MeasurableSet.of_discrete
  have hc_eq : μ.real {Y : Fin n → Fin m | uniqueCount Y = n}ᶜ =
      1 - μ.real {Y : Fin n → Fin m | uniqueCount Y = n} := by
    rw [measureReal_compl hmeas_eq, probReal_univ]
  rw [hcompl]
  change 1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) ≤
    μ.real {Y : Fin n → Fin m | uniqueCount Y = n}ᶜ
  rw [hc_eq]
  suffices hbad : μ.real {Y : Fin n → Fin m | uniqueCount Y = n} ≤
      Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) by linarith
  have hinj_set : {Y : Fin n → Fin m | uniqueCount Y = n} =
      {Y : Fin n → Fin m | Function.Injective Y} := by
    ext Y
    simp only [Set.mem_ofPred_eq, uniqueCount_def]
    calc
      (Finset.univ.image Y).card = n ↔
          (Finset.univ.image Y).card = (Finset.univ : Finset (Fin n)).card := by simp
      _ ↔ Set.InjOn Y (Finset.univ : Finset (Fin n)) := Finset.card_image_iff
      _ ↔ Function.Injective Y := by simp [Set.injOn_univ]
  rw [hinj_set]
  let p : Fin m → ℝ := fun j ↦ (P : Measure (Fin m)).real {j}
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ measureReal_nonneg
  have hp1 : ∑ j : Fin m, p j = 1 := by
    have hsum : (∑ j : Fin m, (P : Measure (Fin m)) {j}) = (P : Measure (Fin m)) Set.univ := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext j; simp
    have hsum' := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), measure_univ, ENNReal.toReal_one]
      at hsum'
    exact hsum'
  have hmass_pt : ∀ Y : Fin n → Fin m, μ.real {Y} = ∏ i : Fin n, p (Y i) := by
    intro Y
    have hset : ({Y} : Set (Fin n → Fin m)) = Set.univ.pi fun i ↦ {Y i} := by
      ext Z; simp [funext_iff]
    rw [measureReal_def, hset, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hsum_inj : μ.real {Y : Fin n → Fin m | Function.Injective Y} =
      ∑ Y ∈ Finset.univ.filter Function.Injective, ∏ i : Fin n, p (Y i) := by
    have hbiU : {Y : Fin n → Fin m | Function.Injective Y} =
        ⋃ Y ∈ Finset.univ.filter Function.Injective, ({Y} : Set (Fin n → Fin m)) := by
      ext Y; simp
    rw [measureReal_def, hbiU,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    exact hmass_pt Y
  rw [hsum_inj]
  have hfiber : ∑ Y ∈ Finset.univ.filter (Function.Injective : (Fin n → Fin m) → Prop),
      ∏ i : Fin n, p (Y i) =
      (Nat.factorial n : ℝ) * ∑ s ∈ Finset.univ.powersetCard n, ∏ j ∈ s, p j := by
    have hrewrite :
        ∑ Y ∈ Finset.univ.filter (Function.Injective : (Fin n → Fin m) → Prop),
          ∏ i : Fin n, p (Y i) =
        ∑ s ∈ Finset.univ.powersetCard n,
          ∑ _Y ∈ (Finset.univ.filter Function.Injective).filter
            (fun Y : Fin n → Fin m ↦ Finset.univ.image Y = s), ∏ j ∈ s, p j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun Y : Fin n → Fin m ↦ Finset.univ.image Y)
        (t := Finset.univ.powersetCard n) (fun Y hY ↦ by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hY).2, Finset.card_univ,
            Fintype.card_fin])]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun Y hY ↦ ?_
      have hY_mem := Finset.mem_filter.mp hY
      have hY_inj := (Finset.mem_filter.mp hY_mem.1).2
      rw [← hY_mem.2, Finset.prod_image (fun a _ b _ hab ↦ hY_inj hab)]
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_card : s.card = n := (Finset.mem_powersetCard.mp hs).2
    have hfib_card :
        ((Finset.univ.filter (Function.Injective : (Fin n → Fin m) → Prop)).filter
          (fun Y : Fin n → Fin m ↦ Finset.univ.image Y = s)).card = Nat.factorial n := by
      let e : (Fin n ≃ s) ≃
          {Y : Fin n → Fin m // Function.Injective Y ∧ Finset.univ.image Y = s} :=
        { toFun := fun g ↦ ⟨fun i ↦ (g i).1,
            fun a b h ↦ g.injective (Subtype.ext h), by
              ext j
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, rfl⟩; exact (g i).2
              · intro hj; exact ⟨g.symm ⟨j, hj⟩, by simp⟩⟩
          invFun := fun Y ↦
            have himg : ∀ i, Y.1 i ∈ s := fun i ↦ by
              simpa only [← Y.2.2] using Finset.mem_image_of_mem Y.1 (Finset.mem_univ i)
            Equiv.ofBijective (fun i ↦ ⟨Y.1 i, himg i⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun a b h ↦ Y.2.1 (congrArg Subtype.val h), by
                  rw [Fintype.card_coe, hs_card, Fintype.card_fin]⟩)
          left_inv := fun g ↦ by ext i; rfl
          right_inv := fun Y ↦ by ext i; rfl }
      have es : s ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hs_card])
      calc
        ((Finset.univ.filter (Function.Injective : (Fin n → Fin m) → Prop)).filter
            (fun Y : Fin n → Fin m ↦ Finset.univ.image Y = s)).card
            = Fintype.card {Y : Fin n → Fin m //
                Function.Injective Y ∧ Finset.univ.image Y = s} := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr (Equiv.subtypeEquivRight fun Y ↦ by simp)
        _ = Fintype.card (Fin n ≃ s) := (Fintype.card_congr e).symm
        _ = Fintype.card (Equiv.Perm (Fin n)) :=
              Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) es)
        _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]
    rw [Finset.sum_const, hfib_card, nsmul_eq_mul, mul_comm]
  rw [hfiber]
  have hes := esymm_simplex_le hm (n := n) hp0 hp1
  have hprod_le : (Nat.factorial n : ℝ) * (Nat.choose m n : ℝ) * (1 / (m : ℝ)) ^ n ≤
      Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) := by
    by_cases hmn : n ≤ m
    · have hchoose : (Nat.factorial n : ℝ) * (Nat.choose m n : ℝ) =
          (Nat.descFactorial m n : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m n).symm
      rw [hchoose]
      have hdesc : ∀ k ≤ m, (Nat.descFactorial m k : ℝ) =
          ∏ j ∈ Finset.range k, ((m : ℝ) - j) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hk_le : k ≤ m := Nat.le_of_succ_le hk
            rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih hk_le,
              mul_comm ((m - k : ℕ) : ℝ), Nat.cast_sub hk_le]
      rw [hdesc n hmn]
      have hpow : (1 / (m : ℝ)) ^ n = ∏ _k ∈ Finset.range n, (1 / (m : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_mul_distrib]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hfactor : ∀ k ∈ Finset.range n, ((m : ℝ) - k) * (1 / (m : ℝ)) = 1 - (k : ℝ) / m := by
        intro k _
        field_simp
      have hexp : ∀ k ∈ Finset.range n,
          ((m : ℝ) - k) * (1 / (m : ℝ)) ≤ Real.exp (-((k : ℝ) / m)) := by
        intro k hk
        rw [hfactor k hk, sub_eq_add_neg]
        simpa [add_comm] using Real.add_one_le_exp (-((k : ℝ) / m))
      calc
        ∏ k ∈ Finset.range n, ((m : ℝ) - k) * (1 / (m : ℝ))
            ≤ ∏ k ∈ Finset.range n, Real.exp (-((k : ℝ) / m)) := by
              refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ hexp k hk)
              rw [hfactor k hk, sub_nonneg, div_le_one (Nat.cast_pos.mpr hm)]
              exact_mod_cast (Finset.mem_range.mp hk).le.trans hmn
        _ = Real.exp (∑ k ∈ Finset.range n, -((k : ℝ) / m)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) := by
              congr 1
              rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Nat.cast_sum,
                Finset.sum_range_id]
              have hcast : (((n * (n - 1) / 2 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
                have h2 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
                rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub hn]
                simp
              rw [hcast]
              ring
    · have hchoose0 : Nat.choose m n = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmn)
      rw [hchoose0, Nat.cast_zero, mul_zero, zero_mul]
      exact (Real.exp_pos _).le
  calc
    (Nat.factorial n : ℝ) * ∑ s ∈ Finset.univ.powersetCard n, ∏ j ∈ s, p j
        ≤ (Nat.factorial n : ℝ) * ((Nat.choose m n : ℝ) * (1 / (m : ℝ)) ^ n) := by
          gcongr
    _ = (Nat.factorial n : ℝ) * (Nat.choose m n : ℝ) * (1 / (m : ℝ)) ^ n := by ring
    _ ≤ Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) := hprod_le

private lemma prob_uniqueCount_le_of_supported {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m n k : ℕ} (y : Fin m → α)
    (P : ProbabilityMeasure α) (hsupp : (P : Measure α) (Set.range y) = 1) :
    ∀ {b : ℝ}, (∀ P' : ProbabilityMeasure (Fin m),
      b ≤ (Measure.pi fun _ : Fin n ↦ (P' : Measure (Fin m))).real
        {Y | uniqueCount Y ≤ k}) →
      b ≤ (Measure.pi fun _ : Fin n ↦ (P : Measure α)).real
        {Y | uniqueCount Y ≤ k} := by
  classical
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hsupp
  let idx : α → Fin m := fun a ↦
    if h : a ∈ Set.range y then Classical.choose h else ⟨0, hm⟩
  have hidx_meas : Measurable idx := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun j _ ↦ ?_
    have hsplit : idx ⁻¹' {j} =
        ((Set.range y) ∩ idx ⁻¹' {j}) ∪ ((Set.range y)ᶜ ∩ idx ⁻¹' {j}) := by
      ext a; by_cases ha : a ∈ Set.range y <;> simp [ha]
    rw [hsplit]
    refine MeasurableSet.union ((Set.toFinite (Set.range y)).inter_of_left _).measurableSet ?_
    by_cases hj : j = ⟨0, hm⟩
    · have hc : (Set.range y)ᶜ ∩ idx ⁻¹' {j} = (Set.range y)ᶜ := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        intro ha
        dsimp only [idx]
        rw [dite_eq_right ha, hj]
      rw [hc]
      exact (Set.toFinite (Set.range y)).measurableSet.compl
    · have he : (Set.range y)ᶜ ∩ idx ⁻¹' {j} = ∅ := by
        ext a
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro ha
        dsimp only [idx]
        rw [dite_eq_right ha]
        exact Ne.symm hj
      rw [he]
      exact MeasurableSet.empty
  let P_idx : ProbabilityMeasure (Fin m) :=
    ⟨(P : Measure α).map idx,
      (Measure.isProbabilityMeasure_map_iff hidx_meas.aemeasurable).mpr inferInstance⟩
  intro b hb
  have hbound := hb P_idx
  have hpi : Measure.pi (fun _ : Fin n ↦ (P_idx : Measure (Fin m))) =
      (Measure.pi fun _ : Fin n ↦ (P : Measure α)).map (fun Y i ↦ idx (Y i)) := by
    symm
    exact Measure.pi_map_pi fun _ ↦ hidx_meas.aemeasurable
  have hmap_meas : Measurable (fun Y : Fin n → α ↦ fun i : Fin n ↦ idx (Y i)) :=
    measurable_pi_iff.mpr fun i ↦ hidx_meas.comp (measurable_pi_apply i)
  rw [hpi, map_measureReal_apply hmap_meas MeasurableSet.of_discrete] at hbound
  refine hbound.trans ?_
  have hae_range : ∀ᵐ Y ∂(Measure.pi fun _ : Fin n ↦ (P : Measure α)),
      ∀ i : Fin n, Y i ∈ Set.range y := by
    rw [ae_iff]
    have hcomp : {Y : Fin n → α | ¬ ∀ i, Y i ∈ Set.range y} =
        ⋃ i : Fin n, {Y | Y i ∉ Set.range y} := by
      ext Y; simp
    rw [hcomp]
    refine measure_iUnion_null fun i ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ (P : Measure α)) i
    have hev : {Y : Fin n → α | Y i ∉ Set.range y} = (fun Y : Fin n → α ↦ Y i) ⁻¹' (Set.range y)ᶜ :=
      rfl
    have hS : MeasurableSet (Set.range y)ᶜ := (Set.toFinite (Set.range y)).measurableSet.compl
    rw [hev, hmp.measure_preimage hS.nullMeasurableSet,
      prob_compl_eq_one_sub (Set.toFinite (Set.range y)).measurableSet, hsupp]
    simp
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hae_range] with Y hY hle
  have huc : uniqueCount (fun i ↦ idx (Y i)) = uniqueCount Y := by
    rw [uniqueCount_def, uniqueCount_def]
    have himg : Finset.univ.image Y = (Finset.univ.image fun i ↦ idx (Y i)).image y := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨idx (Y i), ⟨i, rfl⟩, ?_⟩
        dsimp only [idx]
        rw [dite_eq_left (hY i)]
        exact Classical.choose_spec (hY i)
      · rintro ⟨k', ⟨i, hik⟩, rfl⟩
        refine ⟨i, ?_⟩
        rw [← hik]
        dsimp only [idx]
        rw [dite_eq_left (hY i)]
        exact (Classical.choose_spec (hY i)).symm
    rw [himg]
    refine (Finset.card_image_of_injOn ?_).symm
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨ia, rfl⟩ := ha
    obtain ⟨ib, rfl⟩ := hb
    have hya : y (idx (Y ia)) = Y ia := by
      dsimp only [idx]; rw [dite_eq_left (hY ia)]; exact Classical.choose_spec (hY ia)
    have hyb : y (idx (Y ib)) = Y ib := by
      dsimp only [idx]; rw [dite_eq_left (hY ib)]; exact Classical.choose_spec (hY ib)
    have hYeq : Y ia = Y ib := by rw [← hya, ← hyb, hab]
    rw [hYeq]
  simpa [huc] using hle

/-- Supported-alphabet version of `prob_uniqueCount_le_sub_one`: if `P_Y` on `α` assigns
probability `1` to `{y 0, ..., y (m - 1)}`, then
`\P{I ≤ n - 1} ≥ 1 - \exp(-n(n-1)/(2m))`. -/
theorem prob_uniqueCount_le_sub_one_of_supported {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m n : ℕ} (y : Fin m → α)
    (P : ProbabilityMeasure α) (hsupp : (P : Measure α) (Set.range y) = 1) :
    1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (m : ℝ)))) ≤
      (Measure.pi fun _ : Fin n ↦ (P : Measure α)).real
        {Y | uniqueCount Y ≤ n - 1} :=
  prob_uniqueCount_le_of_supported y P hsupp
    (fun P' ↦ prob_uniqueCount_le_sub_one P')

end LemmaOccupancy

/-! ### 3. Lee–Barber Expectation Inequality and `lem:occupancy_extension` -/

section LemmaOccupancyExtension

/-- Occupancy extension radius `⌈max(n(n - 1)/(n + 2m) - 2 √(n(n - 1)/(n + 2m) * log(1/α₀)), 0)⌉`
used in the strong self-bounding occupancy bound and extended piecewise constant lower bounds. -/
def occupancyExtensionRadius (n m : ℕ) (α₀ : ℝ) : ℕ :=
  Nat.ceil (max ((n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) -
    2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) *
      Real.log (1 / α₀))) 0)

/-- Definitional unfolding of `occupancyExtensionRadius`. -/
theorem occupancyExtensionRadius_def (n m : ℕ) (α₀ : ℝ) :
    occupancyExtensionRadius n m α₀ =
      Nat.ceil (max ((n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) -
        2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) *
          Real.log (1 / α₀))) 0) := rfl

/-- The occupancy extension radius satisfies `r ≤ n - 1`, so `1 ≤ n - r` holds unconditionally. -/
theorem occupancyExtensionRadius_le_sub_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (α₀ : ℝ) :
    occupancyExtensionRadius n m α₀ ≤ n - 1 := by
  rw [occupancyExtensionRadius_def, Nat.ceil_le]
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn_ge
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast]
  refine max_le ?_ hn1_nn
  have hsqrt_nn : 0 ≤ 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) *
      Real.log (1 / α₀)) := by positivity
  have hdiv_le : (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) ≤ (n : ℝ) - 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma lee_barber_seq_le_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) /
        ((m : ℝ) * ((n : ℝ) + 2 * (m : ℝ))) ≤
      (1 - 1 / (m : ℝ)) ^ n := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1m_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact_mod_cast hm
  induction n with
  | zero =>
      simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero]
      field_simp
      linarith
  | succ n ih =>
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hstep :
          ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * ((n : ℝ) + 1) - ((n : ℝ) + 1)) /
              ((m : ℝ) * (((n : ℝ) + 1) + 2 * (m : ℝ))) ≤
            (1 - 1 / (m : ℝ)) *
              (((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) /
                ((m : ℝ) * ((n : ℝ) + 2 * (m : ℝ)))) := by
        have hd1 : 0 < (m : ℝ) * (((n : ℝ) + 1) + 2 * (m : ℝ)) := by positivity
        rw [show (1 - 1 / (m : ℝ)) *
              (((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) /
                ((m : ℝ) * ((n : ℝ) + 2 * (m : ℝ)))) =
              (((m : ℝ) - 1) * ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ))) /
                ((m : ℝ) ^ 2 * ((n : ℝ) + 2 * (m : ℝ))) by
            field_simp]
        rw [div_le_div_iff₀ hd1 (by positivity), ← sub_nonneg]
        have hident :
            ((m : ℝ) - 1) * ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) *
                ((m : ℝ) * ((n : ℝ) + 1 + 2 * (m : ℝ))) -
              ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * ((n : ℝ) + 1) - ((n : ℝ) + 1)) *
                ((m : ℝ) ^ 2 * ((n : ℝ) + 2 * (m : ℝ))) =
              (m : ℝ) * (n : ℝ) * (((m : ℝ) + 1) * (n : ℝ) + 3 * (m : ℝ) + 1) := by
          ring
        rw [hident]
        positivity
      calc
        ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) /
            ((m : ℝ) * (((n + 1 : ℕ) : ℝ) + 2 * (m : ℝ)))
            = ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * ((n : ℝ) + 1) - ((n : ℝ) + 1)) /
                ((m : ℝ) * (((n : ℝ) + 1) + 2 * (m : ℝ))) := by push_cast; rfl
        _ ≤ (1 - 1 / (m : ℝ)) *
              (((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) /
                ((m : ℝ) * ((n : ℝ) + 2 * (m : ℝ)))) := hstep
        _ ≤ (1 - 1 / (m : ℝ)) * (1 - 1 / (m : ℝ)) ^ n :=
              mul_le_mul_of_nonneg_left ih h1m_nn
        _ = (1 - 1 / (m : ℝ)) ^ (n + 1) := by rw [pow_succ']

/-- **Lee–Barber occupancy expectation inequality**: for `m ≥ 1` and any `n : ℕ`,
`n(n - 1)/(n + 2m) ≤ n - m + m(1 - 1/m)^n`. -/
theorem lee_barber_occupancy_expectation_ineq {m n : ℕ} (hm : 1 ≤ m) :
    (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) ≤
      (n : ℝ) - (m : ℝ) + (m : ℝ) * (1 - 1 / (m : ℝ)) ^ n := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_left (lee_barber_seq_le_pow hm n) hm_pos.le
  have hlhs : (m : ℝ) * (((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) /
      ((m : ℝ) * ((n : ℝ) + 2 * (m : ℝ)))) =
      ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) / ((n : ℝ) + 2 * (m : ℝ)) := by
    field_simp
  rw [hlhs] at h
  have hdiff : ((n : ℝ) - (m : ℝ)) +
      ((2 : ℝ) * (m : ℝ) ^ 2 - (m : ℝ) * (n : ℝ) - (n : ℝ)) / ((n : ℝ) + 2 * (m : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ)) := by
    have hd : (n : ℝ) + 2 * (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  linarith

private lemma jensen_one_sub_pow_simplex {m n : ℕ} (hm : 1 ≤ m) {p : Fin m → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Fin m, p j = 1) :
    (m : ℝ) * (1 - 1 / (m : ℝ)) ^ n ≤ ∑ j : Fin m, (1 - p j) ^ n := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let g : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (1 : ℝ) 0
  have hcomp : ConvexOn ℝ (g ⁻¹' Set.Ici 0) ((fun u : ℝ ↦ u ^ n) ∘ g) :=
    (convexOn_pow n).comp_affineMap g
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ g ⁻¹' Set.Ici 0 := fun t ht ↦ by
    simp only [Set.mem_preimage, Set.mem_Ici, g, AffineMap.lineMap_apply_module, smul_eq_mul,
      mul_zero, add_zero]
    linarith [ht.2]
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ (1 - t) ^ n) := by
    refine (hcomp.subset hsub (convex_Icc 0 1)).congr fun t _ ↦ ?_
    simp [g, AffineMap.lineMap_apply_module, sub_eq_add_neg]
  have hp_mem : ∀ j ∈ (Finset.univ : Finset (Fin m)), p j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j _
    refine ⟨hp0 j, ?_⟩
    rw [← hp1]
    exact Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ j)
  have hjensen := hconv.map_sum_le (t := Finset.univ) (w := fun _ ↦ 1 / (m : ℝ))
    (p := p) (fun _ _ ↦ by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp) hp_mem
  have havg : ∑ j : Fin m, (1 / (m : ℝ)) • p j = 1 / (m : ℝ) := by
    simp_rw [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one]
  rw [havg] at hjensen
  simp_rw [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hm_eq := mul_le_mul_of_nonneg_left hjensen hm_pos.le
  have hcancel : (m : ℝ) * (1 / (m : ℝ) * ∑ j : Fin m, (1 - p j) ^ n) =
      ∑ j : Fin m, (1 - p j) ^ n := by field_simp
  rwa [hcancel] at hm_eq

private def collisionCount {m n : ℕ} (Y : Fin n → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Y i = j).card

private def collisionExcess {m n : ℕ} (Y : Fin n → Fin m) : ℝ :=
  ∑ j : Fin m, ((collisionCount Y j - 1 : ℕ) : ℝ)

private def collisionExcessLOO {m n : ℕ} (i : Fin n) (Y : Fin n → Fin m) : ℝ :=
  ∑ j : Fin m, (((Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Y k = j).card - 1 : ℕ) : ℝ)

private lemma collisionExcess_eq_sub_uniqueCount {m n : ℕ} (Y : Fin n → Fin m) :
    collisionExcess Y = (n : ℝ) - (uniqueCount Y : ℝ) := by
  have hsum_nat : ∑ j : Fin m, collisionCount Y j = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Y)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
      (fun i _ ↦ Finset.mem_univ (Y i))
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart.symm
  have hnat_sum : ∑ j : Fin m, (collisionCount Y j - 1 +
      if 0 < (Finset.univ.filter fun i : Fin n ↦ Y i = j).card then 1 else 0) =
      ∑ j : Fin m, collisionCount Y j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [collisionCount]
    split_ifs with h <;> omega
  have hnat : ∑ j : Fin m, (collisionCount Y j - 1) + uniqueCount Y = n := by
    rw [uniqueCount_eq_sum_indicator, ← Finset.sum_add_distrib, hnat_sum, hsum_nat]
  have hreal : collisionExcess Y + (uniqueCount Y : ℝ) = (n : ℝ) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) hnat
    simpa only [collisionExcess, Nat.cast_add, Nat.cast_sum] using hc
  linarith

private lemma collisionExcess_sub_loo_eq {m n : ℕ} (i : Fin n) (Y : Fin n → Fin m) :
    collisionExcess Y - collisionExcessLOO i Y =
      if 2 ≤ collisionCount Y (Y i) then 1 else 0 := by
  have hterm : ∀ j : Fin m,
      ((collisionCount Y j - 1 : ℕ) : ℝ) -
        (((Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Y k = j).card - 1 : ℕ) : ℝ) =
      if j = Y i then (if 2 ≤ collisionCount Y j then 1 else 0) else 0 := by
    intro j
    by_cases hj : j = Y i
    · subst hj
      have hcard : collisionCount Y (Y i) =
          (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Y k = Y i).card + 1 := by
        dsimp only [collisionCount]
        have hpart :
            (Finset.univ.filter fun k : Fin n ↦ Y k = Y i) =
              insert i (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Y k = Y i) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hk; by_cases hki : k = i <;> [left; right] <;> simp_all
          · rintro (rfl | ⟨_, hk⟩) <;> [rfl; exact hk]
        rw [hpart, Finset.card_insert_of_notMem (by simp)]
      rw [hcard, ite_eq_left rfl]
      split_ifs with h2
      · rw [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ _)]
        push_cast; ring
      · have h0 : (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Y k = Y i).card = 0 := by omega
        simp [h0]
    · have hcard : collisionCount Y j =
          (Finset.univ.filter fun k : Fin n ↦ k ≠ i ∧ Y k = j).card := by
        dsimp only [collisionCount]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hk ↦ ⟨fun hki ↦ hj (hk.symm.trans (hki ▸ rfl)), hk⟩, fun h ↦ h.2⟩
      rw [hcard, sub_self, ite_eq_right (fun h ↦ absurd h hj)]
  rw [collisionExcess, collisionExcessLOO, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  simp

/-- **Strong self-bounding occupancy bound**: for i.i.d. draws `Y_1, ..., Y_n` from `P` on `Fin m`
and `α₀ ∈ (0, 1)`, `P^n { Y | uniqueCount Y ≤ n - occupancyExtensionRadius n m α₀ } ≥ 1 - α₀`. -/
theorem prob_uniqueCount_le_sub_radius {m n : ℕ} (P : ProbabilityMeasure (Fin m))
    {α₀ : ℝ} (hα0 : α₀ ∈ Set.Ioo 0 1) :
    1 - α₀ ≤
      (Measure.pi fun _ : Fin n ↦ (P : Measure (Fin m))).real
        {Y | uniqueCount Y ≤ n - occupancyExtensionRadius n m α₀} := by
  classical
  have hm : 1 ≤ m := by
    by_contra hm0
    have hz : m = 0 := by omega
    subst hz
    have huniv : (Set.univ : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : (P : Measure (Fin 0)) Set.univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  let μ : Measure (Fin n → Fin m) := Measure.pi fun _ : Fin n ↦ (P : Measure (Fin m))
  have hprob : IsProbabilityMeasure μ := inferInstance
  let r := occupancyExtensionRadius n m α₀
  have hr_le_n : r ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hzero : occupancyExtensionRadius 0 m α₀ = 0 := by
        simp [occupancyExtensionRadius_def]
      exact hzero.le
    · exact (occupancyExtensionRadius_le_sub_one hn hm α₀).trans (Nat.sub_le n 1)
  have hmeas_set : MeasurableSet {Y : Fin n → Fin m | uniqueCount Y ≤ n - r} :=
    MeasurableSet.of_discrete
  have hcompl : {Y : Fin n → Fin m | uniqueCount Y ≤ n - r} =
      {Y : Fin n → Fin m | (r : ℝ) ≤ collisionExcess Y} := by
    ext Y
    simp only [Set.mem_ofPred_eq, collisionExcess_eq_sub_uniqueCount]
    have huc_le := uniqueCount_le Y
    constructor
    · intro h
      have hr_le : r + uniqueCount Y ≤ n := by omega
      have hcast : (r : ℝ) + (uniqueCount Y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le
      linarith
    · intro h
      have hcast : (r : ℝ) + (uniqueCount Y : ℝ) ≤ (n : ℝ) := by linarith
      have hr_le : r + uniqueCount Y ≤ n := by exact_mod_cast hcast
      omega
  have hcompl_lt : {Y : Fin n → Fin m | uniqueCount Y ≤ n - r}ᶜ =
      {Y : Fin n → Fin m | collisionExcess Y < (r : ℝ)} := by
    ext Y
    rw [Set.mem_compl_iff, hcompl]
    simp [not_le]
  have h1 : 1 - μ.real {Y : Fin n → Fin m | uniqueCount Y ≤ n - r}ᶜ =
      μ.real {Y : Fin n → Fin m | uniqueCount Y ≤ n - r} := by
    rw [measureReal_compl hmeas_set, probReal_univ]
    ring
  rw [← h1, hcompl_lt]
  suffices htail : μ.real {Y : Fin n → Fin m | collisionExcess Y < (r : ℝ)} ≤ α₀ by linarith
  let p : Fin m → ℝ := fun j ↦ (P : Measure (Fin m)).real {j}
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ measureReal_nonneg
  have hp1 : ∑ j : Fin m, p j = 1 := by
    have hsum : (∑ j : Fin m, (P : Measure (Fin m)) {j}) = (P : Measure (Fin m)) Set.univ := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext j; simp
    have hsum' := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), measure_univ, ENNReal.toReal_one]
      at hsum'
    exact hsum'
  have hint_term : ∀ j : Fin m,
      ∫ Y : Fin n → Fin m, ((collisionCount Y j - 1 : ℕ) : ℝ) ∂μ =
        (n : ℝ) * p j - 1 + (1 - p j) ^ n := by
    intro j
    have hdecomp : ∀ Y : Fin n → Fin m,
        ((collisionCount Y j - 1 : ℕ) : ℝ) =
          (∑ i : Fin n, if Y i = j then (1 : ℝ) else 0) - 1 +
            (if collisionCount Y j = 0 then (1 : ℝ) else 0) := by
      intro Y
      have hcard : (collisionCount Y j : ℝ) = ∑ i : Fin n, if Y i = j then (1 : ℝ) else 0 := by
        simp only [collisionCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
      rw [← hcard]
      cases hc : collisionCount Y j with
      | zero => simp
      | succ k => simp
    simp_rw [hdecomp]
    have hi_meas : ∀ i : Fin n,
        Integrable (fun Y : Fin n → Fin m ↦ if Y i = j then (1 : ℝ) else 0) μ :=
      fun _ ↦ Integrable.of_finite
    have hsum_meas :
        Integrable (fun Y : Fin n → Fin m ↦ ∑ i : Fin n, if Y i = j then (1 : ℝ) else 0) μ :=
      integrable_finsetSum _ fun i _ ↦ hi_meas i
    have hc_meas : Integrable (fun Y : Fin n → Fin m ↦
        if collisionCount Y j = 0 then (1 : ℝ) else 0) μ := Integrable.of_finite
    rw [integral_add (f := fun Y : Fin n → Fin m ↦
          (∑ i : Fin n, if Y i = j then (1 : ℝ) else 0) - 1)
          (g := fun Y : Fin n → Fin m ↦ if collisionCount Y j = 0 then (1 : ℝ) else 0)
          (hsum_meas.sub (integrable_const 1)) hc_meas,
      integral_sub (f := fun Y : Fin n → Fin m ↦ ∑ i : Fin n, if Y i = j then (1 : ℝ) else 0)
        (g := fun _ : Fin n → Fin m ↦ (1 : ℝ)) hsum_meas (integrable_const 1),
      integral_finsetSum _ fun i _ ↦ hi_meas i,
      integral_const]
    have hind : ∀ i : Fin n,
        ∫ Y : Fin n → Fin m, (if Y i = j then (1 : ℝ) else 0) ∂μ = p j := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ (P : Measure (Fin m))) i
      have hmap_int :
          ∫ Y : Fin n → Fin m, (if Y i = j then (1 : ℝ) else 0) ∂μ =
            ∫ y : Fin m, (if y = j then (1 : ℝ) else 0) ∂((P : Measure (Fin m))) := by
        rw [← hmp.map_eq]
        exact (integral_map (μ := μ) (φ := fun Y : Fin n → Fin m ↦ Y i)
          (f := fun y : Fin m ↦ if y = j then (1 : ℝ) else 0)
          (measurable_pi_apply i).aemeasurable
          (Measurable.of_discrete.aestronglyMeasurable)).symm
      rw [hmap_int]
      have hset : (fun y : Fin m ↦ if y = j then (1 : ℝ) else 0) =
          Set.indicator {j} (fun _ ↦ (1 : ℝ)) := by
        ext y; simp [Set.indicator]
      rw [hset, integral_indicator (measurableSet_singleton j), integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
    have hzero_set : {Y : Fin n → Fin m | collisionCount Y j = 0} =
        Set.univ.pi fun _ : Fin n ↦ ({j}ᶜ : Set (Fin m)) := by
      ext Y
      simp [collisionCount, Finset.filter_eq_empty_iff]
    have hzero_int :
        ∫ Y : Fin n → Fin m, (if collisionCount Y j = 0 then (1 : ℝ) else 0) ∂μ =
          (1 - p j) ^ n := by
      have hfn : (fun Y : Fin n → Fin m ↦ if collisionCount Y j = 0 then (1 : ℝ) else 0) =
          Set.indicator {Y : Fin n → Fin m | collisionCount Y j = 0} (fun _ ↦ (1 : ℝ)) := by
        ext Y; simp [Set.indicator]
      rw [hfn, integral_indicator MeasurableSet.of_discrete, integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul, mul_one, hzero_set,
        measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      have hc : (P : Measure (Fin m)) ({j}ᶜ : Set (Fin m)) = 1 - (P : Measure (Fin m)) {j} :=
        prob_compl_eq_one_sub (measurableSet_singleton j)
      rw [hc, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    simp_rw [hind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      probReal_univ, one_smul, hzero_int]
  have hint_total : ∫ Y : Fin n → Fin m, collisionExcess Y ∂μ =
      (n : ℝ) - (m : ℝ) + ∑ j : Fin m, (1 - p j) ^ n := by
    simp_rw [collisionExcess, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, hint_term]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  let M0 : ℝ := (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 2 * (m : ℝ))
  have hM0_nn : 0 ≤ M0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [M0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp only [M0]
      positivity
  have hM0_le_int : M0 ≤ ∫ Y : Fin n → Fin m, collisionExcess Y ∂μ := by
    rw [hint_total]
    exact (lee_barber_occupancy_expectation_ineq hm).trans
      (add_le_add_right (jensen_one_sub_pow_simplex hm hp0 hp1) _)
  let E := ∫ Y : Fin n → Fin m, collisionExcess Y ∂μ
  let L := Real.log (1 / α₀)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hα0.1).mpr hα0.2.le)
  let t := 2 * Real.sqrt (E * L)
  have ht_nn : 0 ≤ t := by positivity
  by_cases hr0 : M0 - 2 * Real.sqrt (M0 * L) ≤ 0
  · have hr_eq : r = 0 := by
      dsimp only [r, occupancyExtensionRadius, M0, L]
      rw [max_eq_right hr0, Nat.ceil_zero]
    have hno : {Y : Fin n → Fin m | collisionExcess Y < (r : ℝ)} = ∅ := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hr_eq,
        Nat.cast_zero]
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hno, measureReal_empty]
    exact hα0.1.le
  · push Not at hr0
    have hM0_pos : 0 < M0 := by
      by_contra h0
      have hM0_eq0 : M0 = 0 := le_antisymm (not_lt.mp h0) hM0_nn
      simp [hM0_eq0] at hr0
    have hE_nn : 0 ≤ E := hM0_nn.trans hM0_le_int
    have hE_pos : 0 < E := hM0_pos.trans_le hM0_le_int
    have hsM_gt : 2 * Real.sqrt L < Real.sqrt M0 := by
      rw [Real.sqrt_mul hM0_nn] at hr0
      have hsq : M0 = Real.sqrt M0 * Real.sqrt M0 := (Real.mul_self_sqrt hM0_nn).symm
      nlinarith [Real.sqrt_pos.mpr hM0_pos]
    have hsE_ge : Real.sqrt M0 ≤ Real.sqrt E := Real.sqrt_le_sqrt hM0_le_int
    have hdiff : (E - 2 * Real.sqrt (E * L)) - (M0 - 2 * Real.sqrt (M0 * L)) =
        (Real.sqrt E - Real.sqrt M0) * (Real.sqrt E + Real.sqrt M0 - 2 * Real.sqrt L) := by
      have hsE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_nn
      have hsM : Real.sqrt M0 ^ 2 = M0 := Real.sq_sqrt hM0_nn
      rw [Real.sqrt_mul hE_nn, Real.sqrt_mul hM0_nn]
      nlinarith
    have hmono : M0 - 2 * Real.sqrt (M0 * L) ≤ E - t := by
      dsimp only [t]
      have hfac1 : 0 ≤ Real.sqrt E - Real.sqrt M0 := sub_nonneg.mpr hsE_ge
      have hfac2 : 0 ≤ Real.sqrt E + Real.sqrt M0 - 2 * Real.sqrt L := by
        linarith [Real.sqrt_nonneg M0]
      linarith [mul_nonneg hfac1 hfac2]
    have hsub : {Y : Fin n → Fin m | collisionExcess Y < (r : ℝ)} ⊆
        {Y : Fin n → Fin m | collisionExcess Y < E - t} := by
      intro Y hY
      simp only [Set.mem_ofPred_eq] at hY ⊢
      have hce_nat : collisionExcess Y = ((n - uniqueCount Y : ℕ) : ℝ) := by
        rw [collisionExcess_eq_sub_uniqueCount, Nat.cast_sub (uniqueCount_le Y)]
      rw [hce_nat, Nat.cast_lt] at hY
      have hr_eq : r = Nat.ceil (M0 - 2 * Real.sqrt (M0 * L)) := by
        dsimp only [r, occupancyExtensionRadius, M0, L]
        rw [max_eq_left hr0.le]
      rw [hr_eq, Nat.lt_ceil] at hY
      rw [← hce_nat] at hY
      exact hY.trans_le hmono
    have hZ_meas : Measurable (collisionExcess : (Fin n → Fin m) → ℝ) :=
      measurable_of_countable _
    have hZ_nn : ∀ Y : Fin n → Fin m, 0 ≤ collisionExcess Y := fun Y ↦
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hZ_le : ∀ Y : Fin n → Fin m, collisionExcess Y ≤ (n : ℝ) := fun Y ↦ by
      rw [collisionExcess_eq_sub_uniqueCount]
      linarith [Nat.cast_nonneg (α := ℝ) (uniqueCount Y)]
    have hloo_meas : ∀ i : Fin n, Measurable (collisionExcessLOO (m := m) i) := fun _ ↦
      measurable_of_countable _
    have hloo_upd : ∀ (i : Fin n) (Y : Fin n → Fin m) (y : Fin m),
        collisionExcessLOO i (Function.update Y i y) = collisionExcessLOO i Y := by
      intro i Y y
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 3
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hki ↦ by simp [Function.update_of_ne hki]
    have hdiff_sb : ∀ (i : Fin n) (Y : Fin n → Fin m),
        0 ≤ collisionExcess Y - collisionExcessLOO i Y ∧
          collisionExcess Y - collisionExcessLOO i Y ≤ 1 := by
      intro i Y
      rw [collisionExcess_sub_loo_eq]
      split_ifs <;> norm_num
    have hsum_sb : ∀ Y : Fin n → Fin m,
        ∑ i : Fin n, (collisionExcess Y - collisionExcessLOO i Y) ≤
          2 * collisionExcess Y := by
      intro Y
      simp_rw [collisionExcess_sub_loo_eq]
      have hnat_sum : ∑ i : Fin n, (if 2 ≤ collisionCount Y (Y i) then 1 else 0) =
          ∑ j : Fin m, (if 2 ≤ collisionCount Y j then collisionCount Y j else 0) := by
        have hpart := Finset.sum_fiberwise_of_maps_to (f := fun i : Fin n ↦
          if 2 ≤ collisionCount Y (Y i) then 1 else 0)
          (g := Y) (s := Finset.univ) (t := Finset.univ) (fun i _ ↦ Finset.mem_univ (Y i))
        rw [← hpart]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ Y i = j),
            (if 2 ≤ collisionCount Y (Y i) then 1 else 0) =
              if 2 ≤ collisionCount Y j then 1 else 0 := fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_ite, mul_one,
          mul_zero]
        rfl
      have hle_nat : ∑ j : Fin m, (if 2 ≤ collisionCount Y j then collisionCount Y j else 0) ≤
          ∑ j : Fin m, 2 * (collisionCount Y j - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with h <;> omega
      have hle_real :
          ((∑ i : Fin n, (if 2 ≤ collisionCount Y (Y i) then 1 else 0) : ℕ) : ℝ) ≤
            ((∑ j : Fin m, 2 * (collisionCount Y j - 1) : ℕ) : ℝ) := by
        exact_mod_cast (hnat_sum.le.trans hle_nat)
      push_cast at hle_real
      simpa [collisionExcess, ← Finset.mul_sum] using hle_real
    have hconc :=
      PaperLib.ProbabilityTheory.measureReal_lt_sub_integral_le_exp_of_selfBounding_ge_one_zero
        (fun _ : Fin n ↦ (P : Measure (Fin m))) hZ_meas hZ_nn hZ_le hloo_meas hloo_upd
        hdiff_sb hsum_sb (by norm_num : (1 : ℝ) ≤ 2) ht_nn
    have hexp_eq : Real.exp (-(t ^ 2) / (2 * 2 * E)) = α₀ := by
      have ht_sq : t ^ 2 = 4 * E * L := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hE_nn hL_nn)]
        ring
      rw [ht_sq, show -(4 * E * L) / (2 * 2 * E) = -L by
        have hE0 : E ≠ 0 := hE_pos.ne'
        field_simp
        ring]
      dsimp only [L]
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα0.1]
    exact (measureReal_mono hsub).trans (hconc.trans_eq hexp_eq)

/-- Supported-alphabet version of `prob_uniqueCount_le_sub_radius`: if `P_Y` on `α` assigns
probability `1` to `{y 0, ..., y (m - 1)}` and `α₀ ∈ (0, 1)`, then
`\P{I ≤ n - occupancyExtensionRadius n m α₀} ≥ 1 - α₀`. -/
theorem prob_uniqueCount_le_sub_radius_of_supported {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] {m n : ℕ} (y : Fin m → α)
    (P : ProbabilityMeasure α) (hsupp : (P : Measure α) (Set.range y) = 1)
    {α₀ : ℝ} (hα0 : α₀ ∈ Set.Ioo 0 1) :
    1 - α₀ ≤
      (Measure.pi fun _ : Fin n ↦ (P : Measure α)).real
        {Y | uniqueCount Y ≤ n - occupancyExtensionRadius n m α₀} :=
  prob_uniqueCount_le_of_supported y P hsupp
    (fun P' ↦ prob_uniqueCount_le_sub_radius P' hα0)

end LemmaOccupancyExtension

end Papers.arxiv_2502_06765
