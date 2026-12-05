module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import Papers.arxiv_2504_16330.RankOneHull

/-!
# Closed Convex Hulls for One-Sided Rank-One Quadratic Sets

This module characterizes the closure of the convex hull for the one-sided rank-one quadratic
epigraph set `oneSidedRankOneSet d` ($\mathcal{X}_{\bm{d}}^-$) across nonnegative, nonpositive, and
mixed-sign coefficient regimes, together with closedness and convexity of the candidate hull sets.

## Main declarations

* `Papers.arxiv_2504_16330.isClosed_oneSidedRankOneHullSet`,
  `Papers.arxiv_2504_16330.convex_oneSidedRankOneHullSet`,
  `Papers.arxiv_2504_16330.isClosed_oneSidedRankOneTrivialHullSet`,
  `Papers.arxiv_2504_16330.convex_oneSidedRankOneTrivialHullSet`:
  closedness and convexity of the one-sided candidate hull sets.
* `Papers.arxiv_2504_16330.closure_convexHull_oneSidedRankOneSet_of_nonneg`:
  closed convex hull of `oneSidedRankOneSet d` when `0 ≤ d`.
* `Papers.arxiv_2504_16330.closure_convexHull_oneSidedRankOneSet_of_nonpos`,
  `Papers.arxiv_2504_16330.oneSidedRankOneSet_nonpos_counterexample`,
  `Papers.arxiv_2504_16330.oneSidedRankOneHullSet_nonpos_interior_counterexample`:
  repaired closed convex hull of `oneSidedRankOneSet d` when `d ≤ 0`, plus binary and strictly
  interior fractional counterexamples on `Fin 2` demonstrating the `posPart`/`negPart` swap.
* `Papers.arxiv_2504_16330.closure_convexHull_oneSidedRankOneSet_of_mixed_sign`:
  closed convex hull of `oneSidedRankOneSet d` in the mixed-sign case `∃ i j, d i * d j < 0`.

## Source correspondence

Corresponds to `arXiv:2504.16330v1` (`main.tex`), Section 4 and
Appendix A:
* `corr:oneSided` and `corr:oneSidedRepeated`:
  `closure_convexHull_oneSidedRankOneSet_of_nonneg`,
  `closure_convexHull_oneSidedRankOneSet_of_nonpos`,
  `oneSidedRankOneSet_nonpos_counterexample`,
  `oneSidedRankOneHullSet_nonpos_interior_counterexample`,
  `closure_convexHull_oneSidedRankOneSet_of_mixed_sign`.

## Formalization Notes

* In `corr:oneSided`(a) (line 499) and `corr:oneSidedRepeated` (Appendix A, line 1322) of
  `arXiv:2504.16330v1`, the parenthetical remark "(equivalently, if $\bm{d} \le \bm{0}$)" omits
  swapping $(\bm{d}^\top \bm{x})_+$ and $(\bm{d}^\top \bm{x})_-$. Because $\mathcal{X}_{\bm{d}}^- =
  \mathcal{X}_{-\bm{d}}^-$ and $(-\bm{d})^\top \bm{x} = -(\bm{d}^\top \bm{x})$, the perspective
  denominator $\min\{1, \sum_{i \in \mathrm{supp}(\bm{d})} z_i\}$ applies to
  $(\bm{d}^\top \bm{x})_-^2$ rather than $(\bm{d}^\top \bm{x})_+^2$ when $\bm{d} \le \bm{0}$
  (formalized in `closure_convexHull_oneSidedRankOneSet_of_nonpos`, with witnesses
  `oneSidedRankOneSet_nonpos_counterexample` and
  `oneSidedRankOneHullSet_nonpos_interior_counterexample`).
-/

@[expose] public section

open Matrix Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_16330

/-! ### Closedness and convexity of one-sided candidate hull sets -/

private lemma mem_oneSidedRankOneHullSet_iff_ineqs {n : Type*} [Fintype n] (d : n → ℝ)
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ oneSidedRankOneHullSet d ↔ InUnitBox z ∧ 0 ≤ t ∧
      posPart (dotProduct d x) ^ 2 ≤ t * min 1 (∑ i ∈ suppFinset d, z i) ∧
      negPart (dotProduct d x) ^ 2 ≤ t := by
  rw [mem_oneSidedRankOneHullSet]
  exact and_congr_right fun hz ↦ quadDiv_posPart_add_negPart_sq_le_coe_iff _
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz i).1)) t

/-- The one-sided rank-one hull candidate `oneSidedRankOneHullSet d` is closed. -/
theorem isClosed_oneSidedRankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    IsClosed (oneSidedRankOneHullSet d) :=
  isClosed_hullSet_helper d _
    (by fun_prop : Continuous fun z : n → ℝ ↦ min 1 (∑ i ∈ suppFinset d, z i))
    continuous_const fun x z t ↦ by
      rw [mem_oneSidedRankOneHullSet_iff_ineqs, mul_one]

/-- The one-sided rank-one hull candidate `oneSidedRankOneHullSet d` is convex. -/
theorem convex_oneSidedRankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    Convex ℝ (oneSidedRankOneHullSet d) :=
  convex_hullSet_helper d _ (fun z ↦ ∑ i ∈ suppFinset d, z i) (fun _ ↦ 1)
    (fun z hz ↦ Finset.sum_nonneg fun i _ ↦ (hz i).1) (fun _ _ ↦ zero_le_one)
    (fun _ _ _ _ _ ↦ by simp [Finset.sum_add_distrib, Finset.mul_sum])
    (fun _ _ _ _ hab ↦ by linarith) fun _ _ _ ↦ by
      simpa using mem_oneSidedRankOneHullSet_iff_ineqs d

/-- The trivial one-sided rank-one hull set `oneSidedRankOneTrivialHullSet d` is closed. -/
theorem isClosed_oneSidedRankOneTrivialHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    IsClosed (oneSidedRankOneTrivialHullSet d) := by
  have heq : oneSidedRankOneTrivialHullSet d =
      {p : (n → ℝ) × (n → ℝ) × ℝ | InUnitBox p.2.1} ∩
      {p : (n → ℝ) × (n → ℝ) × ℝ | (dotProduct d p.1) ^ 2 ≤ p.2.2} := by
    ext ⟨x, z, t⟩; rw [mem_oneSidedRankOneTrivialHullSet]; rfl
  rw [heq]
  have hcont_dot : Continuous (fun p : (n → ℝ) × (n → ℝ) × ℝ ↦ (dotProduct d p.1) ^ 2) := by
    simp only [dotProduct]; fun_prop
  exact (isClosed_inUnitBox.preimage (continuous_fst.comp continuous_snd)).inter
    (isClosed_le hcont_dot (continuous_snd.comp continuous_snd))

/-- The trivial one-sided rank-one hull set `oneSidedRankOneTrivialHullSet d` is convex. -/
theorem convex_oneSidedRankOneTrivialHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    Convex ℝ (oneSidedRankOneTrivialHullSet d) := by
  rintro ⟨x₁, z₁, t₁⟩ h₁ ⟨x₂, z₂, t₂⟩ h₂ a b ha hb hab
  rw [mem_oneSidedRankOneTrivialHullSet] at h₁ h₂
  rcases h₁ with ⟨hz₁, ht₁⟩
  rcases h₂ with ⟨hz₂, ht₂⟩
  change (a • x₁ + b • x₂, a • z₁ + b • z₂, a * t₁ + b * t₂) ∈ oneSidedRankOneTrivialHullSet d
  rw [mem_oneSidedRankOneTrivialHullSet]
  refine ⟨inUnitBox_convex hz₁ hz₂ ha hb hab, ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simpa [hab] using combo_sq_le_mul ha hb ((sq_nonneg _).trans ht₁) ((sq_nonneg _).trans ht₂)
    zero_le_one zero_le_one (by simpa using ht₁) (by simpa using ht₂)

/-! ### One-sided rank-one convexification -/

private lemma oneSidedRankOneSet_subset_oneSidedRankOneHullSet {n : Type*} [Fintype n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    oneSidedRankOneSet d ⊆ oneSidedRankOneHullSet d := by
  rintro ⟨x, z, t⟩ hmem
  rw [mem_oneSidedRankOneSet] at hmem; rcases hmem with ⟨hz, ht, hsign⟩
  rw [mem_oneSidedRankOneHullSet_iff_ineqs]
  have hneg : negPart (dotProduct d x) ^ 2 ≤ t := by
    rw [← posPart_sq_add_negPart_sq (dotProduct d x)] at ht
    linarith [sq_nonneg (posPart (dotProduct d x))]
  refine ⟨hz.inUnitBox, (sq_nonneg _).trans ht, ?_, hneg⟩
  rcases sum_binary_eq_zero_or_ge_one (suppFinset d) hz with hz0 | hge1
  · have hdot_nonpos : dotProduct d x ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
      by_cases hi : i ∈ suppFinset d
      · exact mul_nonpos_of_nonneg_of_nonpos (hd i)
          ((oneSidedSignIndicator_iff_of_isBinary hz).mp hsign i (hz0 i hi))
      · have hdi : d i = 0 := by simpa [mem_suppFinset] using hi
        simp [hdi]
    rw [posPart_of_nonpos hdot_nonpos]
    simpa using mul_nonneg ((sq_nonneg _).trans ht)
      (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz.inUnitBox i).1))
  · rw [min_eq_left hge1, mul_one]
    have hpos : posPart (dotProduct d x) ^ 2 ≤ (dotProduct d x) ^ 2 := by
      rw [← posPart_sq_add_negPart_sq (dotProduct d x)]; exact le_add_of_nonneg_right (sq_nonneg _)
    exact hpos.trans ht

private lemma closure_convexHull_oneSidedRankOneSet_of_pos {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    closure (convexHull ℝ (oneSidedRankOneSet d)) = oneSidedRankOneHullSet d := by
  classical
  refine eq_closure_convexHull_of_closed_convex_of_support
    (oneSidedRankOneSet_subset_oneSidedRankOneHullSet fun i ↦ (hd i).le)
    (isClosed_oneSidedRankOneHullSet d) (convex_oneSidedRankOneHullSet d) ?_
  have hsupp_univ : suppFinset d = Finset.univ := by ext i; simp [mem_suppFinset, (hd i).ne']
  intro f c hf ⟨x, z, t⟩ hp
  rw [mem_oneSidedRankOneHullSet_iff_ineqs, hsupp_univ] at hp
  rcases hp with ⟨hz, ht, hpos, hneg⟩
  have hred := support_linear_reduction (fun i ↦ (hd i).ne') (oneSidedRankOneSet d)
    (fun s hs ↦ (mem_oneSidedRankOneSet).mpr ⟨fun _ ↦ Or.inl rfl, by simpa using hs,
      fun _ ↦ by simp⟩)
    (fun u hu ↦ (mem_oneSidedRankOneSet).mpr ⟨hu, by simp, fun _ ↦ by simp⟩)
    (fun i ↦ ⟨⟨Pi.single i 1, fun _ _ ↦ (mem_oneSidedRankOneSet).mpr
        ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk], le_rfl,
          fun k ↦ by by_cases hk : k = i <;> simp [hk]⟩⟩,
      ⟨0, fun _ hs ↦ (mem_oneSidedRankOneSet).mpr
        ⟨fun _ ↦ Or.inl rfl, le_rfl, fun k ↦ by by_cases hk : k = i <;> simp [hk, hs.le]⟩⟩⟩)
    (fun i j hij ↦ ⟨Pi.single i 1, fun s hs ↦ (mem_oneSidedRankOneSet).mpr
      ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk],
        by simp [dotProduct_sub, dotProduct_smul, smul_eq_mul, (hd i).ne', (hd j).ne'],
        fun k ↦ by
          rcases eq_or_ne k i with rfl | hki
          · simp
          · rcases eq_or_ne k j with rfl | hkj
            · simp [hij.symm, div_nonneg hs.le (hd k).le]
            · simp [hki, hkj]⟩⟩)
    f c hf
  rcases hred with hγ0 | ⟨γ, η, _, hmem', hback⟩
  · exact hγ0 x z t hz
  · let β' : n → ℝ := γ⁻¹ • fun i ↦ f (0, Pi.single i 1, 0)
    rcases le_total η 0 with hη_nonpos | hη_nonneg
    · have hstep := eta_perspective_step (fun i ↦ (hd i).ne') hmem'
        (fun u hu ↦ (mem_oneSidedRankOneSet).mpr ⟨hu, by simp, fun _ ↦ by simp⟩)
        (fun j u hu hj1 ↦ (mem_oneSidedRankOneSet).mpr ⟨hu,
          by simp [dotProduct_single, mul_div_cancel₀ _ (hd j).ne']; ring_nf; rfl,
          fun k ↦ by by_cases hk : k = j <;> simp [hk, hj1]⟩) hz ht hpos
      have hneg_nn : 0 ≤ η * negPart (dotProduct d x) :=
        mul_nonneg_of_nonpos_of_nonpos hη_nonpos (negPart_nonpos _)
      have hsplit : dotProduct d x = posPart (dotProduct d x) + negPart (dotProduct d x) :=
        (posPart_add_negPart _).symm
      exact hback x z t (by rw [hsplit]; linarith)
    · by_cases hne : Nonempty n
      · obtain ⟨j⟩ := hne
        let xStar : n → ℝ := Pi.single j ((-η / 2) / d j)
        let uStar : n → ℝ := fun i ↦ if β' i < 0 then 1 else 0
        have hdot_star : dotProduct d xStar = -η / 2 := by
          simp [xStar, dotProduct_single, mul_div_cancel₀ _ (hd j).ne']
        have hx_nonpos : ∀ k, xStar k ≤ 0 := fun k ↦ by
          rcases eq_or_ne k j with rfl | hk
          · simp only [xStar, Pi.single_eq_same]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hd k).le
          · simp [xStar, hk]
        have hu_bin : IsBinary uStar := fun i ↦ by by_cases h : β' i < 0 <;> simp [uStar, h]
        have hle := hmem' xStar uStar ((η / 2) ^ 2) ((mem_oneSidedRankOneSet).mpr
          ⟨hu_bin, by rw [hdot_star]; ring_nf; rfl, fun k ↦ mul_nonpos_of_nonpos_of_nonneg
            (hx_nonpos k) (sub_nonneg.mpr (hu_bin.inUnitBox k).2)⟩)
        rw [hdot_star] at hle
        have hβ_le : dotProduct β' uStar ≤ dotProduct β' z := Finset.sum_le_sum fun i _ ↦ by
          by_cases h : β' i < 0
          · simp only [uStar, h, ↓reduceIte, mul_one]; nlinarith [(hz i).2]
          · have h0 : 0 ≤ β' i := not_lt.mp h
            simp only [uStar, h, ↓reduceIte, mul_zero]; exact mul_nonneg h0 (hz i).1
        have hneg_persp : -(η ^ 2 / 4) ≤ η * negPart (dotProduct d x) + t := by
          simpa using quadratic_perspective_lower_bound zero_le_one ht (by simpa using hneg)
        have hpos_nn : 0 ≤ η * posPart (dotProduct d x) := mul_nonneg hη_nonneg (posPart_nonneg _)
        have hsplit : dotProduct d x = posPart (dotProduct d x) + negPart (dotProduct d x) :=
          (posPart_add_negPart _).symm
        exact hback x z t (by rw [hsplit]; linarith)
      · have hempty : IsEmpty n := not_nonempty_iff.mp hne
        have hle0 := hmem' 0 0 0 ((mem_oneSidedRankOneSet).mpr
          ⟨fun i ↦ (hempty.false i).elim, by simp, fun i ↦ (hempty.false i).elim⟩)
        simp only [dotProduct_of_isEmpty, mul_zero, add_zero] at hle0
        exact hback x z t (by simp only [dotProduct_of_isEmpty, mul_zero, add_zero]; linarith)

private lemma closure_convexHull_oneSidedSignIndicatorSet {n : Type*} :
    closure (convexHull ℝ {p : (n → ℝ) × (n → ℝ) | IsBinary p.2 ∧ OneSidedSignIndicator p.1 p.2}) =
      {p : (n → ℝ) × (n → ℝ) | InUnitBox p.2} := by
  refine Subset.antisymm (closure_minimal (convexHull_min (fun _ h ↦ h.1.inUnitBox)
    fun _ h₁ _ h₂ a b ha hb hab ↦ inUnitBox_convex h₁ h₂ ha hb hab)
    (isClosed_inUnitBox.preimage continuous_snd)) ?_
  rw [← closure_convexHull_signIndicatorSet]
  exact closure_mono (convexHull_mono fun ⟨_, _⟩ h ↦ ⟨h.1, h.2.oneSidedSignIndicator⟩)

/-- Closed convex hull of the one-sided rank-one epigraph set `oneSidedRankOneSet d`
when `d ≥ 0`. -/
theorem closure_convexHull_oneSidedRankOneSet_of_nonneg {n : Type*} [Fintype n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    closure (convexHull ℝ (oneSidedRankOneSet d)) = oneSidedRankOneHullSet d := by
  classical
  refine Subset.antisymm (closure_minimal (convexHull_min
    (oneSidedRankOneSet_subset_oneSidedRankOneHullSet hd) (convex_oneSidedRankOneHullSet d))
    (isClosed_oneSidedRankOneHullSet d)) ?_
  rintro ⟨x, z, t⟩ hp
  let S := {i : n // 0 < d i}
  let dS : S → ℝ := fun i ↦ d i.1
  have hdS : ∀ i : S, 0 < dS i := fun i ↦ i.2
  have hsupp_eq : ∑ i ∈ suppFinset d, z i = ∑ i : S, z i.1 := by
    have hfilt : suppFinset d = Finset.univ.filter (fun i ↦ 0 < d i) := by
      ext i; simp only [mem_suppFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ lt_of_le_of_ne (hd i) h.symm, fun h ↦ h.ne'⟩
    rw [hfilt, Finset.sum_filter, ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < d i)
      (fun i ↦ if 0 < d i then z i else 0)]
    have h1 : ∑ i : S, (if 0 < d i.1 then z i.1 else 0) = ∑ i : S, z i.1 :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2
    have h2 : ∑ i : {i : n // ¬ 0 < d i}, (if 0 < d i.1 then z i.1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right i.2
    rw [h1, h2, add_zero]
  have hsuppS : suppFinset dS = Finset.univ := by ext i; simp [mem_suppFinset, (hdS i).ne']
  let sigT : Set (({i : n // ¬ 0 < d i} → ℝ) × ({i : n // ¬ 0 < d i} → ℝ)) :=
    {p | IsBinary p.2 ∧ OneSidedSignIndicator p.1 p.2}
  rw [mem_oneSidedRankOneHullSet] at hp
  refine split_nonneg_mem_closure d (oneSidedRankOneSet d) (oneSidedRankOneSet dS) sigT ?_ ?_ ?_
  · rintro _ ⟨⟨⟨a₁, b₁, t'⟩, ⟨a₂, b₂⟩⟩, ⟨h1, h2⟩, rfl⟩
    rw [mem_oneSidedRankOneSet, isBinary_def, oneSidedSignIndicator_def] at h1 ⊢
    rw [Set.mem_ofPred_eq, isBinary_def, oneSidedSignIndicator_def] at h2
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · by_cases h : 0 < d i <;> [simpa [h] using h1.1 ⟨i, h⟩; simpa [h] using h2.1 ⟨i, h⟩]
    · have hdot' : dotProduct d (splitCombineMap (fun i ↦ 0 < d i) ((a₁, b₁, t'), (a₂, b₂))).1 =
          dotProduct dS a₁ := by
        rw [split_nonneg_dot_eq hd]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2, dS]
      rw [hdot']; exact h1.2.1
    · by_cases h : 0 < d i <;> [simpa [h] using h1.2.2 ⟨i, h⟩; simpa [h] using h2.2 ⟨i, h⟩]
  · rw [closure_convexHull_oneSidedRankOneSet_of_pos hdS, mem_oneSidedRankOneHullSet]
    refine ⟨fun i ↦ hp.1 i.1, ?_⟩
    simpa [split_nonneg_dot_eq hd x, hsupp_eq, hsuppS] using hp.2
  · rw [closure_convexHull_oneSidedSignIndicatorSet]; exact fun i ↦ hp.1 i.1

/-- Repaired closed convex hull of the one-sided rank-one epigraph set `oneSidedRankOneSet d` when
`d ≤ 0`: the perspective denominator `min 1 (∑ i ∈ suppFinset d, z i)` governs
`negPart (dotProduct d x) ^ 2` rather than `posPart (dotProduct d x) ^ 2`. -/
theorem closure_convexHull_oneSidedRankOneSet_of_nonpos {n : Type*} [Fintype n]
    {d : n → ℝ} (hd : ∀ i, d i ≤ 0) :
    closure (convexHull ℝ (oneSidedRankOneSet d)) =
      {p : (n → ℝ) × (n → ℝ) × ℝ | InUnitBox p.2.1 ∧
        ((ENNReal.ofReal (posPart (dotProduct d p.1) ^ 2) +
          quadDiv (negPart (dotProduct d p.1))
            (min 1 (∑ i ∈ suppFinset d, p.2.1 i)) : ℝ≥0∞) : EReal) ≤ (p.2.2 : EReal)} := by
  have hset : oneSidedRankOneSet d = oneSidedRankOneSet (-d) := by
    ext ⟨x, z, t⟩; simp [mem_oneSidedRankOneSet]
  have hneg : ∀ i, 0 ≤ (-d) i := fun i ↦ neg_nonneg.mpr (hd i)
  have hsupp : suppFinset (-d) = suppFinset d := by ext i; simp [mem_suppFinset]
  rw [hset, closure_convexHull_oneSidedRankOneSet_of_nonneg hneg]
  ext ⟨x, z, t⟩
  simp only [mem_oneSidedRankOneHullSet, Set.mem_ofPred_eq, hsupp]
  rw [neg_dotProduct, posPart_neg, negPart_neg, neg_sq, add_comm]
  have hqd : quadDiv (-negPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, z i)) =
      quadDiv (negPart (dotProduct d x)) (min 1 (∑ i ∈ suppFinset d, z i)) := by
    simp [quadDiv_def]
  rw [hqd]

/-- Counterexample showing that for `d ≤ 0` on `Fin 2`, `oneSidedRankOneSet d` is not contained in
`oneSidedRankOneHullSet d` without swapping `posPart` and `negPart`. -/
theorem oneSidedRankOneSet_nonpos_counterexample :
    ∃ (d x z : Fin 2 → ℝ) (t : ℝ),
      (∀ i, d i < 0) ∧
        (x, z, t) ∈ oneSidedRankOneSet d ∧ (x, z, t) ∉ oneSidedRankOneHullSet d := by
  refine ⟨fun _ ↦ -1, ![-1, 0], ![0, 0], 1, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [mem_oneSidedRankOneSet]
    refine ⟨fun i ↦ by fin_cases i <;> simp, ?_, fun i ↦ by fin_cases i <;> norm_num⟩
    simp [dotProduct, Fin.sum_univ_two]
  · rw [mem_oneSidedRankOneHullSet_iff_ineqs]
    rintro ⟨-, -, hpos, -⟩
    have hdot : dotProduct (fun _ : Fin 2 ↦ (-1 : ℝ)) ![-1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    have hsupp : ∑ i ∈ suppFinset (fun _ : Fin 2 ↦ (-1 : ℝ)), (![0, 0] : Fin 2 → ℝ) i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases i <;> rfl
    rw [hdot, hsupp, posPart_of_nonneg zero_le_one] at hpos
    norm_num at hpos

/-- Strictly interior fractional counterexample on `Fin 2` (with nonzero denominator
`∑ i ∈ suppFinset d, z i = 1/2 > 0`): for `d = ![-1, -1]`, `x = ![1, 0]`, `z = ![1/4, 1/4]`, and
`t = 1`, `(x, z, t)` belongs to the unswapped set `oneSidedRankOneHullSet d`, yet does not belong
to `closure (convexHull ℝ (oneSidedRankOneSet d))`. -/
theorem oneSidedRankOneHullSet_nonpos_interior_counterexample :
    ∃ (d x z : Fin 2 → ℝ) (t : ℝ),
      (∀ i, d i < 0) ∧ (∀ i, 0 < z i ∧ z i < 1) ∧
        0 < ∑ i ∈ suppFinset d, z i ∧
        (x, z, t) ∈ oneSidedRankOneHullSet d ∧
        (x, z, t) ∉ closure (convexHull ℝ (oneSidedRankOneSet d)) := by
  let d : Fin 2 → ℝ := ![-1, -1]
  let x : Fin 2 → ℝ := ![1, 0]
  let z : Fin 2 → ℝ := ![1 / 4, 1 / 4]
  have hd_lt : ∀ i, d i < 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hz_int : ∀ i, 0 < z i ∧ z i < 1 := fun i ↦ by fin_cases i <;> norm_num [z]
  have hsupp_eq : suppFinset d = Finset.univ := by
    ext i
    simp [(hd_lt i).ne]
  have hsum : ∑ i ∈ suppFinset d, z i = 1 / 2 := by
    rw [hsupp_eq, Fin.sum_univ_two]
    norm_num [z]
  have hdot : dotProduct d x = -1 := by
    simp [dotProduct, Fin.sum_univ_two, d, x]
  refine ⟨d, x, z, 1, hd_lt, hz_int, by linarith, ?_, ?_⟩
  · rw [mem_oneSidedRankOneHullSet_iff_ineqs]
    refine ⟨fun i ↦ ⟨(hz_int i).1.le, (hz_int i).2.le⟩, zero_le_one, ?_, ?_⟩
    · rw [hdot, posPart_of_nonpos (by norm_num), hsum]
      norm_num
    · rw [hdot, negPart_of_nonpos (by norm_num)]
      norm_num
  · rw [closure_convexHull_oneSidedRankOneSet_of_nonpos (fun i ↦ (hd_lt i).le)]
    simp only [Set.mem_ofPred_eq, hdot, posPart_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
      negPart_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), hsum]
    rintro ⟨-, hle⟩
    have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := min_eq_right (by norm_num)
    have h2 : ENNReal.ofReal ((0 : ℝ) ^ 2) + ENNReal.ofReal ((-1 : ℝ) ^ 2 / (1 / 2)) =
        ENNReal.ofReal 2 := by norm_num
    rw [hmin, quadDiv_of_pos (-1) (by norm_num : (0 : ℝ) < 1 / 2), h2,
      EReal.coe_ennreal_ofReal] at hle
    have hle' : max (2 : ℝ) 0 ≤ 1 := EReal.coe_le_coe_iff.mp hle
    norm_num at hle'

/-- Closed convex hull of `oneSidedRankOneSet d` in the mixed-sign case `∃ i j, d i * d j < 0`,
where the one-sided sign indicators collapse to `oneSidedRankOneTrivialHullSet d`. -/
theorem closure_convexHull_oneSidedRankOneSet_of_mixed_sign {n : Type*} [Fintype n]
    {d : n → ℝ} {i j : n} (hij : d i * d j < 0) :
    closure (convexHull ℝ (oneSidedRankOneSet d)) = oneSidedRankOneTrivialHullSet d := by
  classical
  have hsub : oneSidedRankOneSet d ⊆ oneSidedRankOneTrivialHullSet d := by
    rintro ⟨x, z, t⟩ hmem
    rw [mem_oneSidedRankOneSet] at hmem; rw [mem_oneSidedRankOneTrivialHullSet]
    exact ⟨hmem.1.inUnitBox, hmem.2.1⟩
  refine Subset.antisymm
    (closure_minimal (convexHull_min hsub (convex_oneSidedRankOneTrivialHullSet d))
      (isClosed_oneSidedRankOneTrivialHullSet d)) ?_
  have hnonpos_mem : ∀ x z : n → ℝ, ∀ t : ℝ,
      (∀ k, x k ≤ 0) → InUnitBox z → (dotProduct d x) ^ 2 ≤ t →
      (x, z, t) ∈ convexHull ℝ (oneSidedRankOneSet d) := by
    intro x z t hx hz ht
    have hz_hull : z ∈ convexHull ℝ {u : n → ℝ | IsBinary u} := by
      have hbin_pi : {u : n → ℝ | IsBinary u} = Set.univ.pi (fun _ : n ↦ {(0 : ℝ), 1}) := by
        ext u; simp [isBinary_def, Set.mem_pi]
      have hbox_pi : InUnitBox z ↔ z ∈ Set.univ.pi (fun _ : n ↦ Set.Icc (0 : ℝ) 1) := by
        simp only [inUnitBox_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
      have hconv_Icc : Set.Icc (0 : ℝ) 1 = convexHull ℝ {(0 : ℝ), 1} := by
        rw [convexHull_pair, segment_eq_Icc zero_le_one]
      rw [hbin_pi, convexHull_pi]; simpa [← hconv_Icc] using hbox_pi.mp hz
    let ψL : (n → ℝ) →ₗ[ℝ] ((n → ℝ) × (n → ℝ) × ℝ) :=
      { toFun := fun z' ↦ (0, z', 0), map_add' := fun _ _ ↦ by ext <;> simp,
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let ψ : (n → ℝ) →ᵃ[ℝ] ((n → ℝ) × (n → ℝ) × ℝ) :=
      { toFun := fun z' ↦ (x, z', t), linear := ψL,
        map_vadd' := fun z' z₀ ↦ Prod.ext (by simp [ψL]) (Prod.ext (by simp [ψL, add_comm])
          (by simp [ψL])) }
    have hψ_mem : (x, z, t) ∈ convexHull ℝ (ψ '' {u : n → ℝ | IsBinary u}) := by
      rw [← ψ.image_convexHull]; exact ⟨z, hz_hull, rfl⟩
    refine convexHull_mono ?_ hψ_mem
    rintro _ ⟨u, hu, rfl⟩; rw [mem_oneSidedRankOneSet]
    exact ⟨hu, ht, fun k ↦
      mul_nonpos_of_nonpos_of_nonneg (hx k) (sub_nonneg.mpr (hu.inUnitBox k).2)⟩
  have hsigns : (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) := mul_neg_iff.mp hij
  rintro ⟨x, z, t⟩ hp
  rw [mem_oneSidedRankOneTrivialHullSet] at hp; rcases hp with ⟨hz, ht⟩
  have hex_k : ∃ k : n, d k ≠ 0 ∧ dotProduct d x / d k ≤ 0 := by
    rcases le_total (dotProduct d x) 0 with hdx | hdx
    · rcases hsigns with ⟨hi, -⟩ | ⟨-, hj⟩
      · exact ⟨i, hi.ne', div_nonpos_of_nonpos_of_nonneg hdx hi.le⟩
      · exact ⟨j, hj.ne', div_nonpos_of_nonpos_of_nonneg hdx hj.le⟩
    · rcases hsigns with ⟨-, hj⟩ | ⟨hi, -⟩
      · exact ⟨j, hj.ne, div_nonpos_of_nonneg_of_nonpos hdx hj.le⟩
      · exact ⟨i, hi.ne, div_nonpos_of_nonneg_of_nonpos hdx hi.le⟩
  obtain ⟨k, hdk, hxk_nonpos⟩ := hex_k
  let lam : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let seq : ℕ → (n → ℝ) × (n → ℝ) × ℝ := fun m ↦
    (x - (lam m * (dotProduct d x / d k)) • Pi.single k 1,
      lam m • (fun _ ↦ 1) + (1 - lam m) • z, (1 - lam m) * t)
  have hmem_seq : ∀ m : ℕ, seq m ∈ closure (convexHull ℝ (oneSidedRankOneSet d)) := fun m ↦ by
    have hlam0 : 0 < lam m := by dsimp [lam]; positivity
    have hlam_ne : lam m ≠ 0 := hlam0.ne'
    have hlam1 : lam m ≤ 1 := by dsimp [lam]; rw [div_le_one (by positivity)]; linarith
    let p₁ : (n → ℝ) × (n → ℝ) × ℝ :=
      ((1 / lam m) • x - (dotProduct d x / (d k * lam m)) • Pi.single k 1, fun _ ↦ 1, 0)
    let p₂ : (n → ℝ) × (n → ℝ) × ℝ := ((dotProduct d x / d k) • Pi.single k 1, z, t)
    have hp₁ : p₁ ∈ oneSidedRankOneSet d := by
      rw [mem_oneSidedRankOneSet]
      have hdot1 : dotProduct d p₁.1 = 0 := by
        simp only [p₁, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single]
        rw [one_div, inv_eq_one_div]; field_simp [hdk, hlam_ne]; ring
      exact ⟨fun _ ↦ Or.inr rfl, by rw [hdot1]; norm_num, fun l ↦ by simp⟩
    have hp₂ : p₂ ∈ convexHull ℝ (oneSidedRankOneSet d) := by
      apply hnonpos_mem
      · intro l; rcases eq_or_ne l k with rfl | hl
        · simpa [p₂] using hxk_nonpos
        · simp [hl]
      · exact hz
      · have hdot2 : dotProduct d p₂.1 = dotProduct d x := by
          simp [p₂, dotProduct_smul, smul_eq_mul, dotProduct_single, hdk]
        rw [hdot2]; exact ht
    have hcomb : lam m • p₁ + (1 - lam m) • p₂ = seq m := by
      refine Prod.ext (funext fun l ↦ ?_) (Prod.ext ?_ ?_)
      · simp only [p₁, p₂, seq, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul, one_div]
        rcases eq_or_ne l k with rfl | hl
        · simp only [Pi.single_eq_same, mul_one, inv_eq_one_div]; field_simp [hdk, hlam_ne]; ring
        · simp only [Pi.single_apply, hl, ↓reduceIte, mul_zero, sub_zero, add_zero, inv_eq_one_div]
          field_simp [hlam_ne]
      · simp [p₁, p₂, seq]
      · simp [p₁, p₂, seq]
    rw [← hcomb]
    exact (convex_convexHull ℝ (oneSidedRankOneSet d)).closure
      (subset_closure (subset_convexHull ℝ _ hp₁)) (subset_closure hp₂)
      hlam0.le (sub_nonneg.mpr hlam1) (by ring)
  have htend_lam : Tendsto lam atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [lam, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using h
  have htend : Tendsto seq atTop (𝓝 (x, z, t)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    have hx_t : Tendsto (fun m ↦ x - (lam m * (dotProduct d x / d k)) • Pi.single k (1 : ℝ))
        atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub
        ((htend_lam.mul_const (dotProduct d x / d k)).smul_const (Pi.single k (1 : ℝ)))
    have hz_t : Tendsto (fun m ↦ lam m • (fun _ : n ↦ (1 : ℝ)) + (1 - lam m) • z)
        atTop (𝓝 z) := by
      simpa using (htend_lam.smul_const (fun _ : n ↦ (1 : ℝ))).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_lam).smul_const z)
    have ht_t : Tendsto (fun m ↦ (1 - lam m) * t) atTop (𝓝 t) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_lam).mul_const t
    exact hx_t.prodMk (hz_t.prodMk ht_t)
  exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall hmem_seq)

end Papers.arxiv_2504_16330
