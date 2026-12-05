module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Thinning to
   Improve Two‐Sample Discrepancy", arXiv:2506.20932v2, https://arxiv.org/abs/2506.20932v2, DOI:
   https://doi.org/10.1002/rsa.70049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20932.TwoSampleMain

/-!
# Finite Axis-Aligned Box Discrepancy Extensions (Footnote 1)

Formalizes Section 1 Footnote 1 (`\label{Dnn}`, line 128) of Smirnov and Vershynin, *Thinning to
improve two-sample discrepancy* (`arXiv:2506.20932`), under standard Lean axioms, extending
Theorem 1 (`\label{main}`) and Proposition 2 (`\label{stream}`) from half-infinite boxes
`Set.Iic b` to all finite axis-aligned boxes `Set.Icc a b` (`[a_1, b_1] × ⋯ × [a_d, b_d]`):
* Two-sample discrepancy transfer (`finiteBoxTwoSampleDiscrepancy`,
  `thinnedFiniteBoxTwoSampleDiscrepancy`, `finiteBoxTwoSampleDiscrepancy_le_two_pow_mul`,
  `thinnedFiniteBoxTwoSampleDiscrepancy_le_two_pow_mul`,
  `measurable_thinnedFiniteBoxTwoSampleDiscrepancy`,
  `exists_online_finite_box_two_sample_discrepancy_thinning`).
* Prefix sign discrepancy transfer (`finiteBoxMaxSignDiscrepancy`,
  `thinnedFiniteBoxMaxSignDiscrepancy`, `finiteBoxMaxSignDiscrepancy_le_two_pow_mul`,
  `thinnedFiniteBoxMaxSignDiscrepancy_le_two_pow_mul`,
  `measurable_thinnedFiniteBoxMaxSignDiscrepancy`,
  `exists_online_finite_box_stream_sign_discrepancy`).
* 1D sharpness witness (`exists_sharp_finiteBox_twoSampleDiscrepancy`).

## Source correspondence
* `main.tex` (`arXiv:2506.20932`), Section 1, `\label{Dnn}`
  (line 128, Footnote 1), Theorem 1 (`\label{main}`), and Proposition 2 (`\label{stream}`).
-/

public section

namespace Papers.arxiv_2506_20932

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Finite-point separation and `2 ^ d` alternating-sum decomposition of `Set.Icc` -/

private lemma exists_lower_sep_finite {d : ℕ} {γ : Type*} [Finite γ]
    (Z : γ → Fin d → ℝ) (a : Fin d → ℝ) :
    ∃ a' : Fin d → ℝ, (∀ r : Fin d, a' r < a r) ∧
      (∀ (r : Fin d) (k : γ), a r ≤ Z k r ↔ a' r < Z k r) := by
  classical
  let _ := Fintype.ofFinite γ
  have hcoord : ∀ r : Fin d, ∃ ar : ℝ, ar < a r ∧ ∀ k : γ, a r ≤ Z k r ↔ ar < Z k r := fun r ↦ by
    let S : Finset ℝ := (Finset.univ.image fun k : γ ↦ Z k r).filter fun t ↦ t < a r
    by_cases hS : S.Nonempty
    · obtain ⟨ar, har_max, har_lt⟩ :=
        exists_rat_btwn ((Finset.mem_filter.mp (Finset.max'_mem S hS)).2)
      refine ⟨ar, har_lt, fun k ↦ ⟨fun hle ↦ har_lt.trans_le hle, fun hgt ↦ le_of_not_gt fun hlt ↦
        lt_asymm hgt ((Finset.le_max' S (Z k r) (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), hlt⟩)).trans_lt har_max)⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨a r - 1, sub_one_lt _, fun k ↦ ⟨fun hle ↦ (sub_one_lt _).trans_le hle,
        fun _ ↦ le_of_not_gt fun hlt ↦ Finset.notMem_empty (Z k r) (hS ▸
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), hlt⟩)⟩⟩
  choose a' ha'_lt ha'_iff using hcoord
  exact ⟨a', ha'_lt, fun r k ↦ ha'_iff r k⟩

private lemma exists_rat_upper_sep_finite {d : ℕ} {γ : Type*} [Finite γ]
    (Z : γ → Fin d → ℝ) (b : Fin d → ℝ) :
    ∃ q : Fin d → ℚ, (∀ r : Fin d, b r < (q r : ℝ)) ∧
      (∀ (r : Fin d) (k : γ), Z k r ≤ b r ↔ Z k r ≤ (q r : ℝ)) := by
  obtain ⟨c', hc'_lt, hc'_iff⟩ := exists_lower_sep_finite (fun k r ↦ -Z k r) (-b)
  choose q hq_lo hq_hi using fun r : Fin d ↦
    exists_rat_btwn (lt_neg.mp (hc'_lt r : c' r < -(b r)))
  exact ⟨q, hq_lo, fun r k ↦ ⟨fun hle ↦ hle.trans (hq_lo r).le,
    fun hle ↦ neg_le_neg_iff.mp ((hc'_iff r k).mpr (lt_neg.mp (hle.trans_lt (hq_hi r))))⟩⟩

private lemma exists_rat_Icc_iff_finite {d : ℕ} {γ : Type*} [Finite γ]
    (Z : γ → Fin d → ℝ) (a b : Fin d → ℝ) :
    ∃ q : (Fin d → ℚ) × (Fin d → ℚ), ∀ k : γ, Z k ∈ Set.Icc a b ↔
        Z k ∈ Set.Icc (fun r ↦ (q.1 r : ℝ)) (fun r ↦ (q.2 r : ℝ)) := by
  obtain ⟨a', _, ha'⟩ := exists_lower_sep_finite Z a
  obtain ⟨q₁, hq₁_lt, hq₁⟩ := exists_rat_upper_sep_finite Z a'
  obtain ⟨q₂, _, hq₂⟩ := exists_rat_upper_sep_finite Z b
  refine ⟨⟨q₁, q₂⟩, fun k ↦ ?_⟩; simp only [Set.mem_Icc, Pi.le_def, ← forall_and]
  exact forall_congr' fun r ↦ ⟨fun ⟨ha_le, hb_le⟩ ↦ ⟨le_of_not_gt fun hlt ↦
    (not_le.mpr ((ha' r k).mp ha_le)) ((hq₁ r k).mpr hlt.le), (hq₂ r k).mp hb_le⟩,
    fun ⟨hq1_le, hq2_le⟩ ↦ ⟨(ha' r k).mpr ((hq₁_lt r).trans_le hq1_le), (hq₂ r k).mpr hq2_le⟩⟩

private lemma indicator_Icc_eq_alternating_Iic {d : ℕ} {a a' b z : Fin d → ℝ}
    (hab : a ≤ b) (hsep : ∀ r : Fin d, a r ≤ z r ↔ a' r < z r) :
    (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) z =
      ∑ S : Finset (Fin d), (-1 : ℝ) ^ Sᶜ.card *
        (Set.Iic fun r ↦ if r ∈ S then b r else a' r).indicator (fun _ ↦ (1 : ℝ)) z := by
  classical
  have h1d : ∀ r : Fin d,
      (Set.Icc (a r) (b r)).indicator (fun _ ↦ (1 : ℝ)) (z r) =
        (Set.Iic (b r)).indicator (fun _ ↦ (1 : ℝ)) (z r) +
          (-1 : ℝ) * (Set.Iic (a' r)).indicator (fun _ ↦ (1 : ℝ)) (z r) := fun r ↦ by
    by_cases hzb : z r ≤ b r <;> by_cases hza : a r ≤ z r
    · have hza' : ¬ z r ≤ a' r := not_le.mpr ((hsep r).mp hza)
      have hzIcc : z r ∈ Set.Icc (a r) (b r) := ⟨hza, hzb⟩; simp [hzIcc, hzb, hza']
    · have hza' : z r ≤ a' r := le_of_not_gt (mt (hsep r).mpr hza)
      have hzIcc : z r ∉ Set.Icc (a r) (b r) := fun h ↦ hza h.1; simp [hzIcc, hzb, hza']
    · have hza' : ¬ z r ≤ a' r := not_le.mpr ((hsep r).mp hza)
      have hzIcc : z r ∉ Set.Icc (a r) (b r) := fun h ↦ hzb h.2; simp [hzIcc, hzb, hza']
    · linarith [hab r]
  have hprod_Icc : (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) z =
      ∏ r : Fin d, (Set.Icc (a r) (b r)).indicator (fun _ ↦ (1 : ℝ)) (z r) := by
    by_cases hz : z ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hz]
      exact (Finset.prod_eq_one fun r _ ↦
        Set.indicator_of_mem (show z r ∈ Set.Icc (a r) (b r) from ⟨hz.1 r, hz.2 r⟩) _).symm
    · rw [Set.indicator_of_notMem hz]
      have hnot : ∃ r, z r ∉ Set.Icc (a r) (b r) := by
        by_contra hall; push Not at hall; exact hz ⟨fun r ↦ (hall r).1, fun r ↦ (hall r).2⟩
      obtain ⟨r₀, hr₀⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (Set.indicator_of_notMem hr₀ _)).symm
  rw [hprod_Icc]; simp_rw [h1d]; rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc,
    mul_comm (∏ r ∈ S, _) ((-1 : ℝ) ^ Sᶜ.card), mul_assoc]; congr 1
  by_cases hzS : z ∈ Set.Iic fun r ↦ if r ∈ S then b r else a' r
  · have h1 : ∏ r ∈ S, (Set.Iic (b r)).indicator (fun _ ↦ (1 : ℝ)) (z r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ Set.indicator_of_mem (by simpa [hr] using hzS r) _
    have h2 : ∏ r ∈ Sᶜ, (Set.Iic (a' r)).indicator (fun _ ↦ (1 : ℝ)) (z r) = 1 :=
      Finset.prod_eq_one fun r hr ↦
        Set.indicator_of_mem (by simpa [Finset.mem_compl.mp hr] using hzS r) _
    rw [Set.indicator_of_mem hzS, h1, h2, mul_one]
  · rw [Set.indicator_of_notMem hzS]
    simp only [Set.mem_Iic, Pi.le_def, not_forall] at hzS; obtain ⟨r₀, hr₀⟩ := hzS
    by_cases hrS : r₀ ∈ S
    · have h0 : (Set.Iic (b r₀)).indicator (fun _ ↦ (1 : ℝ)) (z r₀) = 0 :=
        Set.indicator_of_notMem (by simpa [hrS] using hr₀) _
      rw [Finset.prod_eq_zero hrS h0, zero_mul]
    · have h0 : (Set.Iic (a' r₀)).indicator (fun _ ↦ (1 : ℝ)) (z r₀) = 0 :=
        Set.indicator_of_notMem (by simpa [hrS] using hr₀) _
      rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hrS) h0, mul_zero]

private lemma indicator_Icc_eq_sum_Iic {d : ℕ} {γ : Type*} [Finite γ]
    (Z : γ → Fin d → ℝ) {a b : Fin d → ℝ} (hab : a ≤ b) :
    ∃ c : Finset (Fin d) → Fin d → ℝ, ∀ k : γ,
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (Z k) =
        ∑ S : Finset (Fin d), (-1 : ℝ) ^ Sᶜ.card *
          (Set.Iic (c S)).indicator (fun _ ↦ (1 : ℝ)) (Z k) := by
  obtain ⟨a', _, ha'⟩ := exists_lower_sep_finite Z a
  exact ⟨fun S r ↦ if r ∈ S then b r else a' r,
    fun k ↦ indicator_Icc_eq_alternating_Iic hab fun r ↦ ha' r k⟩

private lemma indicator_one_eq_of_iff {α : Type*} {A B : Set α} {x : α} (h : x ∈ A ↔ x ∈ B) :
    A.indicator (fun _ ↦ (1 : ℝ)) x = B.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mp hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.mpr hx)]

/-! ### Finite axis-aligned box two-sample discrepancy -/

/-- Two-sample discrepancy over all finite axis-aligned boxes `Set.Icc a b`. -/
noncomputable def finiteBoxTwoSampleDiscrepancy {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ sampleSetDiscrepancy X Y (Set.Icc p.1 p.2))

theorem finiteBoxTwoSampleDiscrepancy_def {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    finiteBoxTwoSampleDiscrepancy X Y =
      sSup (Set.range fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        sampleSetDiscrepancy X Y (Set.Icc p.1 p.2)) := by rfl

private lemma bddAbove_finiteBoxTwoSampleDiscrepancy {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    BddAbove (Set.range fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      sampleSetDiscrepancy X Y (Set.Icc p.1 p.2)) :=
  ⟨(Fintype.card α : ℝ) + (Fintype.card β : ℝ), by
    rintro _ ⟨⟨a, b⟩, rfl⟩; exact sampleSetDiscrepancy_le_card_add_card X Y (Set.Icc a b)⟩

private lemma finiteBoxTwoSampleDiscrepancy_le_iff {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) {M : ℝ} :
    finiteBoxTwoSampleDiscrepancy X Y ≤ M ↔
      ∀ a b : Fin d → ℝ, sampleSetDiscrepancy X Y (Set.Icc a b) ≤ M := by
  rw [finiteBoxTwoSampleDiscrepancy_def,
    csSup_le_iff (bddAbove_finiteBoxTwoSampleDiscrepancy X Y) (Set.range_nonempty _)]
  exact ⟨fun h a b ↦ h _ ⟨(a, b), rfl⟩, by rintro h _ ⟨⟨a, b⟩, rfl⟩; exact h a b⟩

/-- `finiteBoxTwoSampleDiscrepancy` is nonnegative. -/
theorem finiteBoxTwoSampleDiscrepancy_nonneg {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    0 ≤ finiteBoxTwoSampleDiscrepancy X Y := by
  have h0 : 0 ≤ sampleSetDiscrepancy X Y (Set.Icc 0 0) := by
    rw [sampleSetDiscrepancy_def]; exact abs_nonneg _
  exact h0.trans (le_csSup (bddAbove_finiteBoxTwoSampleDiscrepancy X Y) ⟨(0, 0), rfl⟩)

/-- Thinned two-sample discrepancy over all finite axis-aligned boxes `Set.Icc a b`. -/
noncomputable def thinnedFiniteBoxTwoSampleDiscrepancy {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) : ℝ :=
  finiteBoxTwoSampleDiscrepancy (fun i : {i : Fin n // keepX i = true} ↦ X i.1)
    (fun j : {j : Fin n // keepY j = true} ↦ Y j.1)

theorem thinnedFiniteBoxTwoSampleDiscrepancy_def {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) :
    thinnedFiniteBoxTwoSampleDiscrepancy keepX keepY X Y =
      finiteBoxTwoSampleDiscrepancy (fun i : {i : Fin n // keepX i = true} ↦ X i.1)
        (fun j : {j : Fin n // keepY j = true} ↦ Y j.1) := by rfl

/-- `thinnedFiniteBoxTwoSampleDiscrepancy` is nonnegative. -/
theorem thinnedFiniteBoxTwoSampleDiscrepancy_nonneg {d n : ℕ} (keepX keepY : Fin n → Bool)
    (X Y : Fin n → Fin d → ℝ) :
    0 ≤ thinnedFiniteBoxTwoSampleDiscrepancy keepX keepY X Y :=
  finiteBoxTwoSampleDiscrepancy_nonneg _ _

/-- **Finite-box two-sample discrepancy transfer bound.** -/
theorem finiteBoxTwoSampleDiscrepancy_le_two_pow_mul {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (X : α → Fin d → ℝ) (Y : β → Fin d → ℝ) :
    finiteBoxTwoSampleDiscrepancy X Y ≤ (2 : ℝ) ^ d * twoSampleDiscrepancy X Y := by
  rw [finiteBoxTwoSampleDiscrepancy_le_iff]; intro a b
  by_cases hab : a ≤ b
  · obtain ⟨c, hc⟩ := indicator_Icc_eq_sum_Iic (Sum.elim X Y) hab
    have hX (i : α) := hc (Sum.inl i); have hY (j : β) := hc (Sum.inr j)
    dsimp only [Sum.elim] at hX hY
    rw [sampleSetDiscrepancy_def]; simp_rw [hX, hY]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := β)), ← Finset.sum_sub_distrib]
    have hterm (S : Finset (Fin d)) :
        |(∑ i : α, (-1 : ℝ) ^ Sᶜ.card * (Set.Iic (c S)).indicator (fun _ ↦ (1 : ℝ)) (X i)) -
          (∑ j : β, (-1 : ℝ) ^ Sᶜ.card * (Set.Iic (c S)).indicator (fun _ ↦ (1 : ℝ)) (Y j))| ≤
        twoSampleDiscrepancy X Y := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, ← sampleSetDiscrepancy_def]
      exact (twoSampleDiscrepancy_le_iff X Y).mp le_rfl (c S)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun S _ ↦ hterm S).trans_eq (by simp))
  · rw [Set.Icc_eq_empty hab, sampleSetDiscrepancy_def]
    simp only [Set.indicator_empty, Finset.sum_const_zero, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (twoSampleDiscrepancy_nonneg X Y)

/-- Thinned finite-box two-sample discrepancy is at most `2 ^ d * thinnedTwoSampleDiscrepancy`. -/
theorem thinnedFiniteBoxTwoSampleDiscrepancy_le_two_pow_mul {d n : ℕ}
    (keepX keepY : Fin n → Bool) (X Y : Fin n → Fin d → ℝ) :
    thinnedFiniteBoxTwoSampleDiscrepancy keepX keepY X Y ≤
      (2 : ℝ) ^ d * thinnedTwoSampleDiscrepancy keepX keepY X Y := by
  rw [thinnedFiniteBoxTwoSampleDiscrepancy_def, thinnedTwoSampleDiscrepancy_eq_twoSampleDiscrepancy]
  exact finiteBoxTwoSampleDiscrepancy_le_two_pow_mul _ _

private lemma thinnedFiniteBoxTwoSampleDiscrepancy_eq_iSup_rat {d n : ℕ}
    (kX kY : Fin n → Bool) (X Y : Fin n → Fin d → ℝ) :
    thinnedFiniteBoxTwoSampleDiscrepancy kX kY X Y = ⨆ q : (Fin d → ℚ) × (Fin d → ℚ),
      |(∑ i : Fin n, if kX i then (Set.Icc (fun r ↦ (q.1 r : ℝ))
          (fun r ↦ (q.2 r : ℝ))).indicator (fun _ ↦ (1 : ℝ)) (X i) else 0) -
        (∑ j : Fin n, if kY j then (Set.Icc (fun r ↦ (q.1 r : ℝ))
          (fun r ↦ (q.2 r : ℝ))).indicator (fun _ ↦ (1 : ℝ)) (Y j) else 0)| := by
  have hdisc_eq (a b : Fin d → ℝ) :
      sampleSetDiscrepancy (fun i : {i : Fin n // kX i = true} ↦ X i.1)
        (fun j : {j : Fin n // kY j = true} ↦ Y j.1) (Set.Icc a b) =
      |(∑ i : Fin n, if kX i then (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (X i) else 0) -
        (∑ j : Fin n, if kY j then (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (Y j) else 0)| := by
    rw [sampleSetDiscrepancy_def]; congr 1; congr 1 <;> rw [← Finset.sum_filter, Finset.sum_subtype
      (Finset.univ.filter _) fun _ ↦ Finset.mem_filter_univ _]
  rw [thinnedFiniteBoxTwoSampleDiscrepancy_def, finiteBoxTwoSampleDiscrepancy_def, ← sSup_range]
  congr 1; ext v; simp only [Set.mem_range]
  refine ⟨fun ⟨⟨a, b⟩, hv⟩ ↦ ?_, fun ⟨q, hv⟩ ↦
    ⟨⟨fun r ↦ (q.1 r : ℝ), fun r ↦ (q.2 r : ℝ)⟩, (hdisc_eq _ _).trans hv⟩⟩
  obtain ⟨q, hq⟩ := exists_rat_Icc_iff_finite (Sum.elim X Y) a b; refine ⟨q, ?_⟩
  rw [← hv, hdisc_eq a b]; congr 1; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · have hi : X i ∈ Set.Icc a b ↔
        X i ∈ Set.Icc (fun r ↦ (q.1 r : ℝ)) (fun r ↦ (q.2 r : ℝ)) := hq (Sum.inl i)
    rw [indicator_one_eq_of_iff hi.symm]
  · have hj : Y i ∈ Set.Icc a b ↔
        Y i ∈ Set.Icc (fun r ↦ (q.1 r : ℝ)) (fun r ↦ (q.2 r : ℝ)) := hq (Sum.inr i)
    rw [indicator_one_eq_of_iff hj.symm]

/-- `thinnedFiniteBoxTwoSampleDiscrepancy` is jointly Borel measurable in `(keepX, keepY, X, Y)`. -/
@[fun_prop]
theorem measurable_thinnedFiniteBoxTwoSampleDiscrepancy {d n : ℕ} :
    Measurable
      fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) ↦
        thinnedFiniteBoxTwoSampleDiscrepancy p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp_rw [thinnedFiniteBoxTwoSampleDiscrepancy_eq_iSup_rat]
  refine Measurable.iSup fun q ↦ ?_
  have hind : Measurable
      ((Set.Icc (fun r : Fin d ↦ (q.1 r : ℝ)) (fun r : Fin d ↦ (q.2 r : ℝ))).indicator
        fun _ ↦ (1 : ℝ)) := measurable_const.indicator measurableSet_Icc
  refine continuous_abs.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).sub
    (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
  · exact Measurable.ite ((measurableSet_singleton true).preimage
      ((measurable_pi_apply i).comp measurable_fst)) (hind.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))) measurable_const
  · exact Measurable.ite ((measurableSet_singleton true).preimage
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))
      (hind.comp ((measurable_pi_apply j).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))) measurable_const

/-- **Online finite-box two-sample discrepancy thinning.**
The causal online thinning algorithm achieves expected finite-box discrepancy
`𝔼[sup_{a, b} disc([a, b])] ≤ 2 ^ d * T * (logb 2 n) ^ (2 * d)`. -/
theorem exists_online_finite_box_two_sample_discrepancy_thinning.{u} {d n : ℕ} {T : ℝ}
    (hT_ge : 1 ≤ T) (hT_le : T ≤ Real.sqrt (n : ℝ))
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {X Y : Fin n → Ω → Fin d → ℝ}
    (hX_law : ∀ i, HasLaw (X i) μ P) (hX_indep : iIndepFun X P)
    (hY_law : ∀ j, HasLaw (Y j) μ P) (hY_indep : iIndepFun Y P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ alg : OnlineTwoSampleAlg d n Ξ,
        (∫ z, ((∑ i : Fin n,
              if evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) i
              then (0 : ℝ) else 1) +
            (∑ j : Fin n,
              if evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2) j
              then (0 : ℝ) else 1)) ∂(Q.prod P) ≤
          twoSampleDiscrepancyConst * (n : ℝ) / T) ∧
        (∫ z, thinnedFiniteBoxTwoSampleDiscrepancy
            (evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
            (evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
            (fun i ↦ X i z.2) (fun j ↦ Y j z.2) ∂(Q.prod P) ≤
          (2 : ℝ) ^ d * T * (logb 2 (n : ℝ)) ^ (2 * d)) := by
  obtain ⟨Ξ, mΞ, Q, hQ, alg, hdisc, hdiscrep⟩ :=
    exists_online_two_sample_discrepancy_thinning hT_ge hT_le P μ hX_law hX_indep hY_law hY_indep
      hXY_indep
  refine ⟨Ξ, mΞ, Q, hQ, alg, hdisc, ?_⟩
  have hmp := (measurePreserving_snd (μ := Q) (ν := P)).quasiMeasurePreserving
  have hXz_ae (k : Fin n) := (hX_law k).aemeasurable.comp_quasiMeasurePreserving hmp
  have hYz_ae (k : Fin n) := (hY_law k).aemeasurable.comp_quasiMeasurePreserving hmp
  have hargs : AEMeasurable (fun z : Ξ × Ω ↦
      (z.1, (fun k ↦ X k z.2, fun k ↦ Y k z.2))) (Q.prod P) :=
    measurable_fst.aemeasurable.prodMk
      ((AEMeasurable.of_eval hXz_ae).prodMk (AEMeasurable.of_eval hYz_ae))
  have hkXz := (measurable_evalTwoSampleKeepX alg).comp_aemeasurable hargs
  have hkYz := (measurable_evalTwoSampleKeepY alg).comp_aemeasurable hargs
  have hfin_int : Integrable (fun z : Ξ × Ω ↦ thinnedFiniteBoxTwoSampleDiscrepancy
      (evalTwoSampleKeepX alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
      (evalTwoSampleKeepY alg z.1 (fun k ↦ X k z.2) (fun k ↦ Y k z.2))
      (fun i ↦ X i z.2) (fun j ↦ Y j z.2)) (Q.prod P) :=
    Integrable.of_mem_Icc 0 ((2 : ℝ) ^ d * (2 * (n : ℝ)))
      (measurable_thinnedFiniteBoxTwoSampleDiscrepancy.comp_aemeasurable
        (hkXz.prodMk (hkYz.prodMk
          ((AEMeasurable.of_eval hXz_ae).prodMk (AEMeasurable.of_eval hYz_ae)))))
      (ae_of_all _ fun z ↦ ⟨thinnedFiniteBoxTwoSampleDiscrepancy_nonneg _ _ _ _,
        (thinnedFiniteBoxTwoSampleDiscrepancy_le_two_pow_mul _ _ _ _).trans
          (mul_le_mul_of_nonneg_left (thinnedTwoSampleDiscrepancy_le_two_mul_nat _ _ _ _)
            (by positivity))⟩)
  exact (integral_mono hfin_int
    ((integrable_thinnedTwoSampleDiscrepancy hkXz hkYz hXz_ae hYz_ae).const_mul ((2 : ℝ) ^ d))
    fun z ↦ thinnedFiniteBoxTwoSampleDiscrepancy_le_two_pow_mul _ _ _ _).trans
    ((integral_const_mul ((2 : ℝ) ^ d) _).le.trans
      ((mul_le_mul_of_nonneg_left hdiscrep (by positivity)).trans_eq (by ring)))

/-! ### Finite axis-aligned box prefix sign discrepancy -/

/-- Maximum prefix sign discrepancy `sup_{1 ≤ k ≤ m, a, b ∈ ℝ^d} disc_k([a, b])`. -/
noncomputable def finiteBoxMaxSignDiscrepancy {d m : ℕ} (x : Fin m → Fin d → ℝ)
    (ε : Fin m → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
    r = signDiscrepancyAt x ε k (Set.Icc p.1 p.2)}

theorem finiteBoxMaxSignDiscrepancy_def {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    finiteBoxMaxSignDiscrepancy x ε =
      sSup {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
        r = signDiscrepancyAt x ε k (Set.Icc p.1 p.2)} := by rfl

private lemma bddAbove_finiteBoxSignDiscrepancy_set {d m : ℕ} (x : Fin m → Fin d → ℝ)
    (ε : Fin m → ℝ) :
    BddAbove {r : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
      r = signDiscrepancyAt x ε k (Set.Icc p.1 p.2)} :=
  ⟨∑ i : Fin m, |ε i|, by rintro _ ⟨k, _, p, rfl⟩; exact signDiscrepancyAt_le_sum_abs x ε k _⟩

/-- `finiteBoxMaxSignDiscrepancy` is nonnegative. -/
theorem finiteBoxMaxSignDiscrepancy_nonneg {d m : ℕ} (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    0 ≤ finiteBoxMaxSignDiscrepancy x ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [finiteBoxMaxSignDiscrepancy_def]
  · have h0 : 0 ≤ signDiscrepancyAt x ε 1 (Set.Icc (0 : Fin d → ℝ) 0) := by
      rw [signDiscrepancyAt_def]; exact abs_nonneg _
    exact h0.trans (le_csSup (bddAbove_finiteBoxSignDiscrepancy_set x ε)
      ⟨1, ⟨le_rfl, hm⟩, (0, 0), rfl⟩)

/-- Thinned maximum prefix sign discrepancy over all finite axis-aligned boxes `Set.Icc a b`. -/
noncomputable def thinnedFiniteBoxMaxSignDiscrepancy {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) : ℝ :=
  finiteBoxMaxSignDiscrepancy x (fun i ↦ if keep i then ε i else 0)

theorem thinnedFiniteBoxMaxSignDiscrepancy_def {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    thinnedFiniteBoxMaxSignDiscrepancy keep x ε =
      finiteBoxMaxSignDiscrepancy x (fun i ↦ if keep i then ε i else 0) := by rfl

/-- `thinnedFiniteBoxMaxSignDiscrepancy` is nonnegative. -/
theorem thinnedFiniteBoxMaxSignDiscrepancy_nonneg {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    0 ≤ thinnedFiniteBoxMaxSignDiscrepancy keep x ε :=
  finiteBoxMaxSignDiscrepancy_nonneg _ _

/-- **Finite-box prefix sign discrepancy transfer bound.** -/
theorem finiteBoxMaxSignDiscrepancy_le_two_pow_mul {d m : ℕ} (x : Fin m → Fin d → ℝ)
    (ε : Fin m → ℝ) :
    finiteBoxMaxSignDiscrepancy x ε ≤ (2 : ℝ) ^ d * maxSignDiscrepancy x ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [finiteBoxMaxSignDiscrepancy_def, maxSignDiscrepancy_nonneg]
  · rw [finiteBoxMaxSignDiscrepancy_def]
    refine csSup_le ⟨_, 1, ⟨le_rfl, hm⟩, (0, 0), rfl⟩ ?_
    rintro _ ⟨k, hk, ⟨a, b⟩, rfl⟩
    by_cases hab : a ≤ b
    · obtain ⟨c, hx⟩ := indicator_Icc_eq_sum_Iic x hab
      rw [signDiscrepancyAt_def]; simp_rw [hx, Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm (S : Finset (Fin d)) :
          |∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
            ε i * ((-1 : ℝ) ^ Sᶜ.card *
              (Set.Iic (c S)).indicator (fun _ ↦ (1 : ℝ)) (x i))| ≤
          maxSignDiscrepancy x ε := by
        have hrew : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
              ε i * ((-1 : ℝ) ^ Sᶜ.card *
                (Set.Iic (c S)).indicator (fun _ ↦ (1 : ℝ)) (x i))) = (-1 : ℝ) ^ Sᶜ.card *
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < k),
              ε i * (Set.Iic (c S)).indicator (fun _ ↦ (1 : ℝ)) (x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← signDiscrepancyAt_def]
        exact signDiscrepancyAt_le_maxSignDiscrepancy x ε hk (c S)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun S _ ↦ hterm S).trans_eq (by simp))
    · rw [Set.Icc_eq_empty hab, signDiscrepancyAt_def]
      simp only [Set.indicator_empty, mul_zero, Finset.sum_const_zero, abs_zero]
      exact mul_nonneg (by positivity) (maxSignDiscrepancy_nonneg x ε)

/-- Thinned finite-box prefix sign discrepancy is at most
`2 ^ d * thinnedMaxSignDiscrepancy keep x ε`. -/
theorem thinnedFiniteBoxMaxSignDiscrepancy_le_two_pow_mul {d m : ℕ} (keep : Fin m → Bool)
    (x : Fin m → Fin d → ℝ) (ε : Fin m → ℝ) :
    thinnedFiniteBoxMaxSignDiscrepancy keep x ε ≤
      (2 : ℝ) ^ d * thinnedMaxSignDiscrepancy keep x ε := by
  rw [thinnedFiniteBoxMaxSignDiscrepancy_def, thinnedMaxSignDiscrepancy_def]
  exact finiteBoxMaxSignDiscrepancy_le_two_pow_mul _ _

private lemma finiteBoxMaxSignDiscrepancy_eq_sSup_rat {d m : ℕ} (x : Fin m → Fin d → ℝ)
    (ε : Fin m → ℝ) :
    finiteBoxMaxSignDiscrepancy x ε =
      sSup {v : ℝ | ∃ k ∈ Set.Icc 1 m, ∃ q : (Fin d → ℚ) × (Fin d → ℚ),
        v = signDiscrepancyAt x ε k
          (Set.Icc (fun r ↦ (q.1 r : ℝ)) (fun r ↦ (q.2 r : ℝ)))} := by
  rw [finiteBoxMaxSignDiscrepancy_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk, ⟨a, b⟩, hv⟩ ↦ ?_,
    fun ⟨k, hk, q, hv⟩ ↦ ⟨k, hk, (fun r ↦ (q.1 r : ℝ), fun r ↦ (q.2 r : ℝ)), hv⟩⟩
  obtain ⟨q, hq⟩ := exists_rat_Icc_iff_finite x a b; refine ⟨k, hk, q, ?_⟩
  rw [hv, signDiscrepancyAt_def, signDiscrepancyAt_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (ε i * ·) (indicator_one_eq_of_iff (hq i))

private lemma measurable_finiteBoxMaxSignDiscrepancy {d m : ℕ} :
    Measurable fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) ↦
      finiteBoxMaxSignDiscrepancy p.1 p.2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (show (fun p : (Fin 0 → Fin d → ℝ) × (Fin 0 → ℝ) ↦
        finiteBoxMaxSignDiscrepancy p.1 p.2) = fun _ ↦ 0 by
      ext p; simp [finiteBoxMaxSignDiscrepancy_def]) ▸ measurable_const
  · have hfun : (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) ↦
        finiteBoxMaxSignDiscrepancy p.1 p.2) =
      fun p ↦ ⨆ idx : Set.Icc 1 m × ((Fin d → ℚ) × (Fin d → ℚ)), signDiscrepancyAt p.1 p.2
        idx.1.1 (Set.Icc (fun r ↦ (idx.2.1 r : ℝ)) (fun r ↦ (idx.2.2 r : ℝ))) := by
      ext p; rw [finiteBoxMaxSignDiscrepancy_eq_sSup_rat, ← sSup_range]; congr 1; ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨k, hk, q, hv⟩ ↦ ⟨(⟨k, hk⟩, q), hv.symm⟩,
        fun ⟨⟨⟨k, hk⟩, q⟩, hv⟩ ↦ ⟨k, hk, q, hv.symm⟩⟩
    rw [hfun]; refine Measurable.iSup fun idx ↦ ?_; simp_rw [signDiscrepancyAt_def]
    exact continuous_abs.measurable.comp <| Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_const.indicator measurableSet_Icc).comp
          ((measurable_pi_apply i).comp measurable_fst))

/-- `thinnedFiniteBoxMaxSignDiscrepancy` is jointly Borel measurable in `(keep, x, ε)`. -/
@[fun_prop]
theorem measurable_thinnedFiniteBoxMaxSignDiscrepancy {d m : ℕ} :
    Measurable
      fun p : (Fin m → Bool) × (Fin m → Fin d → ℝ) × (Fin m → ℝ) ↦
        thinnedFiniteBoxMaxSignDiscrepancy p.1 p.2.1 p.2.2 :=
  measurable_finiteBoxMaxSignDiscrepancy.comp
    ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_eval fun i ↦ Measurable.ite
        ((measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_fst))
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) measurable_const))

/-- **Online finite-box stream sign-discrepancy minimization.**
Achieves expected discard count `≤ 2 * n / T` and expected finite-box maximum prefix sign
discrepancy `≤ 2 ^ d * (T * (logb 2 n) ^ (2 * d) + d * log (d * n) + streamDiscrepancyConst * d)`.
-/
theorem exists_online_finite_box_stream_sign_discrepancy.{u} {d m n : ℕ} (hm : m ≤ 2 * n)
    {T : ℝ} (hT : 0 < T)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {x : Fin m → Ω → Fin d → ℝ} (hx_law : ∀ i, HasLaw (x i) μ P) (hx_indep : iIndepFun x P)
    {ε : Fin m → Ω → ℝ} (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hε_indep : iIndepFun ε P) (hxε_indep : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ ε i ω) P) :
    ∃ (Ξ : Type u) (_ : MeasurableSpace Ξ) (Q : Measure Ξ), IsProbabilityMeasure Q ∧
      ∃ keep : (i : Fin m) → Ξ → (Fin ((i : ℕ) + 1) → (Fin d → ℝ) × ℝ) → Bool,
        IsRetainedOnlineStreamRule keep ∧
        (∫ z, (∑ i : Fin m, if evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)) i
          then (0 : ℝ) else 1) ∂(Q.prod P) ≤ 2 * (n : ℝ) / T) ∧
        (∫ z, thinnedFiniteBoxMaxSignDiscrepancy
            (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
            (fun j ↦ x j z.2) (fun j ↦ ε j z.2) ∂(Q.prod P) ≤
          (2 : ℝ) ^ d * (T * (logb 2 (n : ℝ)) ^ (2 * d) +
            (d : ℝ) * log ((d : ℝ) * (n : ℝ)) + streamDiscrepancyConst * (d : ℝ))) := by
  obtain ⟨Ξ, mΞ, Q, hQ, keep, hkeep, hdisc, hdiscrep⟩ :=
    exists_online_stream_sign_discrepancy hm hT P μ hx_law hx_indep hε_law hε_indep hxε_indep
  refine ⟨Ξ, mΞ, Q, hQ, keep, hkeep, hdisc, ?_⟩
  have hmp := (measurePreserving_snd (μ := Q) (ν := P)).quasiMeasurePreserving
  have hxz_ae (j : Fin m) := (hx_law j).aemeasurable.comp_quasiMeasurePreserving hmp
  have hεz_ae (j : Fin m) := (hε_law j).aemeasurable.comp_quasiMeasurePreserving hmp
  have hkz_ae : AEMeasurable
      (fun z : Ξ × Ω ↦ evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2))) (Q.prod P) :=
    (measurable_evalOnlineKeep hkeep).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (AEMeasurable.of_eval fun j ↦ (hxz_ae j).prodMk (hεz_ae j)))
  have hε_bd : ∀ j : Fin m, ∀ᵐ z : Ξ × Ω ∂(Q.prod P), |ε j z.2| ≤ 1 := fun j ↦ by
    have hP : ∀ᵐ ω ∂P, |ε j ω| ≤ 1 := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hε_law j).map_eq] with ω hω
      rcases hω with h1 | h1 <;> norm_num [h1]
    exact hmp.ae hP
  have hfin_int : Integrable (fun z : Ξ × Ω ↦ thinnedFiniteBoxMaxSignDiscrepancy
      (evalOnlineKeep keep z.1 (fun j ↦ (x j z.2, ε j z.2)))
      (fun j ↦ x j z.2) (fun j ↦ ε j z.2)) (Q.prod P) :=
    Integrable.of_mem_Icc 0 ((2 : ℝ) ^ d * (m : ℝ))
      (measurable_thinnedFiniteBoxMaxSignDiscrepancy.comp_aemeasurable
        (hkz_ae.prodMk ((AEMeasurable.of_eval hxz_ae).prodMk (AEMeasurable.of_eval hεz_ae))))
      (by
        filter_upwards [eventually_all.mpr hε_bd] with z hz
        exact ⟨thinnedFiniteBoxMaxSignDiscrepancy_nonneg _ _ _,
          (thinnedFiniteBoxMaxSignDiscrepancy_le_two_pow_mul _ _ _).trans
            (mul_le_mul_of_nonneg_left (thinnedMaxSignDiscrepancy_le_nat_of_abs_le_one _ _ hz)
              (by positivity))⟩)
  have hint_half :=
    integrable_thinnedMaxSignDiscrepancy_of_ae_abs_le_one hkz_ae hxz_ae hεz_ae hε_bd
  exact (integral_mono hfin_int (hint_half.const_mul ((2 : ℝ) ^ d)) fun z ↦
    thinnedFiniteBoxMaxSignDiscrepancy_le_two_pow_mul _ _ _).trans
    ((integral_const_mul ((2 : ℝ) ^ d) _).le.trans (mul_le_mul_of_nonneg_left hdiscrep
      (by positivity)))

/-! ### Sharpness witness for the `2 ^ d` finite-box transfer bound -/

/-- **1D sharpness witness for the `2 ^ d` finite-box transfer constant.** -/
theorem exists_sharp_finiteBox_twoSampleDiscrepancy :
    ∃ X Y : Fin 2 → Fin 1 → ℝ,
      twoSampleDiscrepancy X Y = 1 ∧ finiteBoxTwoSampleDiscrepancy X Y = 2 := by
  let X : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 2]
  let Y : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
  have htwo_le : twoSampleDiscrepancy X Y ≤ 1 := by
    rw [twoSampleDiscrepancy_le_iff]; intro b
    rw [sampleSetDiscrepancy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [X, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.indicator_apply, Set.mem_Iic, Pi.le_def, Fin.forall_fin_one]
    by_cases h0 : (0 : ℝ) ≤ b 0 <;> by_cases h1 : (1 : ℝ) ≤ b 0 <;> by_cases h2 : (2 : ℝ) ≤ b 0
    all_goals first | linarith | norm_num [h0, h1, h2]
  have htwo_ge : 1 ≤ twoSampleDiscrepancy X Y := by
    have h0 := (twoSampleDiscrepancy_le_iff X Y).mp le_rfl (fun _ ↦ 0)
    rw [sampleSetDiscrepancy_def, Fin.sum_univ_two, Fin.sum_univ_two] at h0
    simp only [X, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.indicator_apply, Set.mem_Iic, Pi.le_def, Fin.forall_fin_one] at h0
    norm_num at h0; exact h0
  have htwo_eq : twoSampleDiscrepancy X Y = 1 := le_antisymm htwo_le htwo_ge
  have hfin_le : finiteBoxTwoSampleDiscrepancy X Y ≤ 2 := by
    refine (finiteBoxTwoSampleDiscrepancy_le_two_pow_mul X Y).trans_eq ?_; rw [htwo_eq]; norm_num
  have hfin_ge : 2 ≤ finiteBoxTwoSampleDiscrepancy X Y := by
    have h1 := (finiteBoxTwoSampleDiscrepancy_le_iff X Y).mp le_rfl (fun _ ↦ 1) (fun _ ↦ 1)
    rw [sampleSetDiscrepancy_def, Fin.sum_univ_two, Fin.sum_univ_two] at h1
    simp only [X, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.indicator_apply, Set.mem_Icc, Pi.le_def, Fin.forall_fin_one] at h1
    norm_num at h1; exact h1
  exact ⟨X, Y, htwo_eq, le_antisymm hfin_le hfin_ge⟩

end Papers.arxiv_2506_20932
