module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bernard Bonnéry, Julien Jamme,
   "Differential Privacy and Survey Sampling", arXiv:2506.14620,
   https://arxiv.org/abs/2506.14620v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14620.Defs
public import Papers.arxiv_2506_14620.LaplaceGeneral

/-!
# General Laplace-Perturbed Horvitz–Thompson Mechanism: Results 4–6 and Tail Limits

Formalization of Sections 2.2.1–2.2.2 and Section 2.3 tail limits (lines 319–492 and 816–828) of
Bonnéry and Jamme (*Differential Privacy and Survey Sampling*, `arXiv:2506.14620`): Result 4
(`δ_{Z_0, X}(0, x, x')` and disjoint-support equality), Result 5 (`ε_{Z_b, X}(0, x, x')` as the
logarithm of the supremum density ratio, with counterexample for the missing logarithm), Result 6
(finite joint support reduction and argmax attainment), and the tail limits `z → ±∞` (with
counterexample for the numerator placement typo).

## Main declarations (in `Papers.arxiv_2506_14620`)

* `result4_delta_ht_zero_at_eps_zero`, `result4_delta_ht_zero_at_eps_zero_mem_sum`,
  `result4_corollary_disjoint_supp`, `result4_corollary_disjoint_supp_minDelta`.
* `perturbedHTSupport_zero_eq`, `result5_eps_ht_laplace_at_delta_zero_of_not_subset`,
  `result5_eps_ht_laplace_at_delta_zero`, `result5_self_eq_zero`,
  `counterexample_result5_missing_log`.
* `result6_sup_density_ratio_eq_max_support`, `result6_argmax_mem_jointHTSupport`,
  `result6_sup_density_ratio_univ_eq_max_support`, `laplaceRatio_tendsto_atTop`,
  `laplaceRatio_tendsto_atBot`, `counterexample_tail_limit_numerator_typo`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_14620

private noncomputable def fin1SingletonPlan : Finset (Fin 1) → ℝ :=
  fun s ↦ if s = ({0} : Finset (Fin 1)) then 1 else 0

private lemma isSamplingPlan_fin1SingletonPlan : IsSamplingPlan fin1SingletonPlan :=
  ⟨fun s ↦ by dsimp [fin1SingletonPlan]; split_ifs <;> norm_num, by
    rw [Finset.sum_eq_single ({0} : Finset (Fin 1))
      (fun s _ hs ↦ by simp [fin1SingletonPlan, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [fin1SingletonPlan]⟩

private lemma inclProb₁_fin1SingletonPlan : inclProb₁ fin1SingletonPlan 0 = 1 := by
  rw [inclProb₁_def, Finset.sum_eq_single ({0} : Finset (Fin 1))
    (fun s _ hs ↦ by simp [fin1SingletonPlan, hs]) (fun h ↦ by simp at h)]
  simp [fin1SingletonPlan]

private lemma perturbedHTDensity_fin1SingletonPlan (b : ℝ) (y : Fin 1 → ℝ) (z : ℝ) :
    perturbedHTDensity fin1SingletonPlan b y z = laplaceKernelDensity b (z - y 0) := by
  rw [perturbedHTDensity_def, Finset.sum_eq_single ({0} : Finset (Fin 1))
    (fun s _ hs ↦ by simp [fin1SingletonPlan, hs]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [fin1SingletonPlan, htEstimator_def, inclProb₁_fin1SingletonPlan]

/-! ### 1. Result 4: `δ_{Z_0, X}(0, x, x')` at `b = 0, ε = 0` -/

/-- Result 4 (`arXiv:2506.14620`, Section 2.2): at `b = 0` and `ε = 0`, for adjacent vectors
`x' = Function.update x i v`, `δ_{Z_0, X}(0, x, x')` equals the positive-part sum over the support
of `f_{Z_0 | X = x}` and is bounded above by the first-order inclusion probability `p_i`. -/
theorem result4_delta_ht_zero_at_eps_zero {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) (i : U) (v : ℝ) :
    hockeyStickAt p 0 0 x (Function.update x i v) =
      ∑ z ∈ (@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x),
        max (perturbedHTDensity p 0 x z - perturbedHTDensity p 0 (Function.update x i v) z) 0 ∧
    hockeyStickAt p 0 0 x (Function.update x i v) ≤ inclProb₁ p i := by
  have heq : hockeyStickAt p 0 0 x (Function.update x i v) =
      ∑ z ∈ (@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x),
        max (perturbedHTDensity p 0 x z - perturbedHTDensity p 0 (Function.update x i v) z) 0 := by
    rw [hockeyStickAt_zero_eq_sum_supp hp 0 x (Function.update x i v)]; simp [Real.exp_zero]
  refine ⟨heq, ?_⟩; rw [heq]
  set suppX := (@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
    (htEstimator p x)
  have hpoint : ∀ z : ℝ,
      max (perturbedHTDensity p 0 x z - perturbedHTDensity p 0 (Function.update x i v) z) 0 ≤
        ∑ s : Finset U,
          if i ∈ s then p s * (if z - htEstimator p x s = 0 then 1 else 0) else 0 := by
    intro z; refine max_le ?_ (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> simp [hp.1 s])
    rw [perturbedHTDensity_def, perturbedHTDensity_def]
    simp_rw [laplaceKernelDensity_of_nonpos le_rfl]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases his : i ∈ s
    · simp only [his, ↓reduceIte]
      linarith [mul_nonneg (hp.1 s) (show 0 ≤ (if z - htEstimator p (Function.update x i v) s = 0
        then (1 : ℝ) else 0) by split_ifs <;> norm_num)]
    · simp only [his, ↓reduceIte, htEstimator_eq_of_notMem_update p x v his, sub_self, le_rfl]
  have hsum_le : ∀ s : Finset U,
      (∑ z ∈ suppX, if z - htEstimator p x s = 0 then (1 : ℝ) else 0) ≤ 1 := fun s ↦ by
    by_cases hmem : htEstimator p x s ∈ suppX
    · rw [Finset.sum_eq_single (htEstimator p x s) (fun z _ hzne ↦ by simp [sub_ne_zero.mpr hzne])
        (fun hnot ↦ absurd hmem hnot)]; simp
    · refine le_trans (Finset.sum_nonpos fun z hz ↦ ?_) zero_le_one
      by_cases hzeq : z - htEstimator p x s = 0
      · exact absurd (sub_eq_zero.mp hzeq ▸ hz) hmem
      · simp [hzeq]
  calc ∑ z ∈ suppX,
        max (perturbedHTDensity p 0 x z - perturbedHTDensity p 0 (Function.update x i v) z) 0
      ≤ ∑ z ∈ suppX, ∑ s : Finset U,
          if i ∈ s then p s * (if z - htEstimator p x s = 0 then 1 else 0) else 0 :=
        Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = ∑ s : Finset U, if i ∈ s then
          p s * ∑ z ∈ suppX, (if z - htEstimator p x s = 0 then 1 else 0) else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte, Finset.mul_sum]
        · simp only [his, ↓reduceIte, Finset.sum_const_zero]
    _ ≤ ∑ s : Finset U, if i ∈ s then p s else 0 :=
        Finset.sum_le_sum fun s _ ↦ by
          by_cases his : i ∈ s
          · simp only [his, ↓reduceIte]; exact mul_le_of_le_one_right (hp.1 s) (hsum_le s)
          · simp [his]
    _ = inclProb₁ p i := by
        rw [inclProb₁_def, Finset.sum_filter]
        exact Finset.sum_congr rfl fun s _ ↦ by by_cases his : i ∈ s <;> simp [his]

/-- Result 4 (`arXiv:2506.14620`, Section 2.2, `i ∈ s` sum form): at `b = 0` and `ε = 0`,
`δ_{Z_0, X}(0, x, Function.update x i v)` equals the positive-part sum over
`supp(f_{Z_0 | X = x})` restricted to samples `s` containing `i`. -/
theorem result4_delta_ht_zero_at_eps_zero_mem_sum {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) (i : U) (v : ℝ) :
    hockeyStickAt p 0 0 x (Function.update x i v) =
      ∑ z ∈ (@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x),
        max (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
          p s * ((if z = htEstimator p x s then 1 else 0) -
            (if z = htEstimator p (Function.update x i v) s then 1 else 0))) 0 := by
  rw [(result4_delta_ht_zero_at_eps_zero hp x i v).1]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; congr 1
  rw [perturbedHTDensity_def, perturbedHTDensity_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ i ∈ s)]
  have hnot : (∑ s ∈ Finset.univ.filter (fun s ↦ i ∉ s),
      (p s * laplaceKernelDensity 0 (z - htEstimator p x s) -
        p s * laplaceKernelDensity 0 (z - htEstimator p (Function.update x i v) s))) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [htEstimator_eq_of_notMem_update p x v (Finset.mem_filter.mp hs).2, sub_self]
  rw [hnot, add_zero]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [laplaceKernelDensity_of_nonpos le_rfl, laplaceKernelDensity_of_nonpos le_rfl, ← mul_sub]
  simp only [sub_eq_zero]

private lemma htEstimator_mem_perturbedHTSupport_zero {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (y : U → ℝ) {s : Finset U} (hps : 0 < p s) :
    htEstimator p y s ∈ perturbedHTSupport p 0 y := by
  rw [mem_perturbedHTSupport_iff, perturbedHTDensity_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun t _ ↦ mul_nonneg (hp.1 t) (laplaceKernelDensity_nonneg 0 _)) (Finset.mem_univ s))
  rw [laplaceKernelDensity_of_nonpos le_rfl]; simp [hps]

private lemma inclProb₁_eq_one_of_disjoint_supp {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) (i : U) (v : ℝ)
    (hdisj : Disjoint (perturbedHTSupport p 0 x)
      (perturbedHTSupport p 0 (Function.update x i v))) :
    inclProb₁ p i = 1 := by
  rw [inclProb₁_def, Finset.sum_filter, ← hp.2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases his : i ∈ s
  · simp [his]
  · have hp0 : p s = 0 := by
      by_contra hne
      have hps : 0 < p s := lt_of_le_of_ne (hp.1 s) (Ne.symm hne)
      have hx'm := htEstimator_mem_perturbedHTSupport_zero hp (Function.update x i v) hps
      rw [htEstimator_eq_of_notMem_update p x v his] at hx'm
      exact Set.disjoint_left.mp hdisj
        (htEstimator_mem_perturbedHTSupport_zero hp x hps) hx'm
    simp [his, hp0]

/-- Corollary to Result 4: if `f_{Z_0 | X = x}` and `f_{Z_0 | X = x'}` have disjoint supports,
then `δ_{Z_0, X}(0, x, x') = p_i` (with both equal to `1`). -/
theorem result4_corollary_disjoint_supp {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) (i : U) (v : ℝ)
    (hdisj : Disjoint (perturbedHTSupport p 0 x)
      (perturbedHTSupport p 0 (Function.update x i v))) :
    hockeyStickAt p 0 0 x (Function.update x i v) = inclProb₁ p i := by
  let : DecidablePred (fun s : Finset U ↦ 0 < p s) := Classical.decPred _
  rw [(result4_delta_ht_zero_at_eps_zero hp x i v).1,
    inclProb₁_eq_one_of_disjoint_supp hp x i v hdisj, Finset.sum_congr rfl fun z hz ↦ ?_]
  · exact sum_perturbedHTDensity_zero_eq_one hp x fun s hps ↦
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps⟩, rfl⟩
  · rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
    have hx'_not := Set.disjoint_left.mp hdisj
      (htEstimator_mem_perturbedHTSupport_zero hp x (Finset.mem_filter.mp hs).2)
    rw [mem_perturbedHTSupport_iff, not_lt] at hx'_not
    rw [le_antisymm hx'_not (perturbedHTDensity_nonneg hp 0 _ _), sub_zero]
    exact max_eq_left (perturbedHTDensity_nonneg hp 0 x _)

/-- Corollary to Result 4 (mechanism-level `minDelta` form): if `x ∈ X`,
`Function.update x i v ∈ X`, and `f_{Z_0 | X = x}` and `f_{Z_0 | X = x'}` have disjoint
supports, then `minDelta X (perturbedHTMeasure p 0) 0 = inclProb₁ p i`. -/
theorem result4_corollary_disjoint_supp_minDelta {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (X : Set (U → ℝ))
    (x : U → ℝ) (i : U) (v : ℝ)
    (hx : x ∈ X) (hx' : Function.update x i v ∈ X)
    (hdisj : Disjoint (perturbedHTSupport p 0 x)
      (perturbedHTSupport p 0 (Function.update x i v))) :
    minDelta X (perturbedHTMeasure p 0) 0 = inclProb₁ p i := by
  have hdist : hammingDist x (Function.update x i v) ≤ 1 := by
    refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq (Finset.card_singleton i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
    by_contra hne; exact hj (Function.update_of_ne hne v x).symm
  have hpair_ge : inclProb₁ p i ≤
      minDeltaPair (perturbedHTMeasure p 0) 0 x (Function.update x i v) := by
    rw [hockeyStickAt_eq_minDeltaPair hp le_rfl 0 x (Function.update x i v),
      result4_corollary_disjoint_supp hp x i v hdisj]
  have hpair_le : ∀ y y' : U → ℝ, minDeltaPair (perturbedHTMeasure p 0) 0 y y' ≤ 1 :=
    fun y y' ↦ by
      have : IsProbabilityMeasure (perturbedHTMeasure p 0 y) :=
        isProbabilityMeasure_perturbedHTMeasure hp le_rfl y
      refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, fun A _ ↦ ?_⟩
      linarith [measureReal_le_one (μ := perturbedHTMeasure p 0 y) (s := A),
        mul_nonneg (Real.exp_pos 0).le
          (measureReal_nonneg (μ := perturbedHTMeasure p 0 y') (s := A))]
  have hle : minDelta X (perturbedHTMeasure p 0) 0 ≤ inclProb₁ p i := by
    rw [inclProb₁_eq_one_of_disjoint_supp hp x i v hdisj]
    by_cases hS : {d : ℝ | ∃ y ∈ X, ∃ y' ∈ X, hammingDist y y' ≤ 1 ∧
        d = minDeltaPair (perturbedHTMeasure p 0) 0 y y'}.Nonempty
    · exact csSup_le hS fun d ⟨y, _, y', _, _, hd⟩ ↦ hd ▸ hpair_le y y'
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      change sSup _ ≤ 1; rw [hS, Real.sSup_empty]; exact zero_le_one
  exact le_antisymm hle (le_trans hpair_ge
    (le_csSup ⟨1, fun d ⟨y, _, y', _, _, hd⟩ ↦ hd ▸ hpair_le y y'⟩
      ⟨x, hx, Function.update x i v, hx', hdist, rfl⟩))

/-! ### 2. Result 5 & Result 6: `ε_{Z_b, X}(0, x, x')` and finite support reduction -/

/-- Support of `f_{Z_0 | X = x}` equals the image of `{s | p(s) > 0}` under `t̂(x, ·)`. -/
theorem perturbedHTSupport_zero_eq {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x : U → ℝ) :
    perturbedHTSupport p 0 x =
      ((@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
        (htEstimator p x) : Set ℝ) := by
  ext z; rw [mem_perturbedHTSupport_iff, Finset.mem_coe, Finset.mem_image, perturbedHTDensity_def]
  simp_rw [laplaceKernelDensity_of_nonpos le_rfl]; constructor
  · intro hpos; by_contra hall; push Not at hall
    have h0 : ∑ s : Finset U, p s * (if z - htEstimator p x s = 0 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hps : 0 < p s
      · simp [sub_ne_zero.mpr (Ne.symm (hall s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hps⟩)))]
      · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]
    linarith
  · rintro ⟨s, hs, rfl⟩; rw [Finset.mem_filter] at hs
    exact lt_of_lt_of_le (by simp [hs.2]) (Finset.single_le_sum
      (fun t _ ↦ mul_nonneg (hp.1 t) (by split_ifs <;> norm_num)) (Finset.mem_univ s))

private lemma perturbedHTSupport_nonempty {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x : U → ℝ) :
    (perturbedHTSupport p b x).Nonempty := by
  by_cases hpos : 0 < b
  · exact ⟨0, perturbedHTDensity_pos_of_pos hp hpos x 0⟩
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
    obtain ⟨s₀, hs₀⟩ := exists_pos_plan hp
    exact ⟨htEstimator p x s₀, htEstimator_mem_perturbedHTSupport_zero hp x hs₀⟩

private lemma perturbedHTDensity_pos_on_support {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) {x x' : U → ℝ}
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x')
    {z : ℝ} (hz : z ∈ perturbedHTSupport p b x) :
    0 < perturbedHTDensity p b x' z := by
  rcases hcond with hpos | hsub
  · exact perturbedHTDensity_pos_of_pos hp hpos x' z
  · by_cases hpos : 0 < b
    · exact perturbedHTDensity_pos_of_pos hp hpos x' z
    · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0; exact hsub hz

private lemma densityRatio_bddAbove {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x x' : U → ℝ) :
    BddAbove {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
      r = perturbedHTDensity p b x z / perturbedHTDensity p b x' z} := by
  by_cases hpos : 0 < b
  · set C : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun s : Finset U ↦ |htEstimator p x s - htEstimator p x' s|)
    refine ⟨Real.exp (C / b), ?_⟩; rintro r ⟨z, _, rfl⟩
    rw [div_le_iff₀ (perturbedHTDensity_pos_of_pos hp hpos x' z),
      perturbedHTDensity_def, perturbedHTDensity_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [laplaceKernelDensity_of_pos hpos, laplaceKernelDensity_of_pos hpos,
      TauCeti.Probability.laplacePDFReal_of_pos hpos,
      TauCeti.Probability.laplacePDFReal_of_pos hpos]
    simp only [sub_zero]
    have htri : |z - htEstimator p x' s| ≤ |z - htEstimator p x s| + C := by
      have h1 := abs_add_le (z - htEstimator p x s) (htEstimator p x s - htEstimator p x' s)
      rw [sub_add_sub_cancel] at h1
      have h2 : |htEstimator p x s - htEstimator p x' s| ≤ C :=
        Finset.le_sup' (fun s : Finset U ↦ |htEstimator p x s - htEstimator p x' s|)
          (Finset.mem_univ s)
      linarith
    have hexp_le : Real.exp (-|z - htEstimator p x s| / b) ≤
        Real.exp (C / b) * Real.exp (-|z - htEstimator p x' s| / b) := by
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hpos.le)
    calc p s * ((2 * b)⁻¹ * Real.exp (-|z - htEstimator p x s| / b))
        ≤ p s * ((2 * b)⁻¹ * (Real.exp (C / b) * Real.exp (-|z - htEstimator p x' s| / b))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le
            (inv_nonneg.mpr (by linarith))) (hp.1 s)
      _ = Real.exp (C / b) * (p s * ((2 * b)⁻¹ * Real.exp (-|z - htEstimator p x' s| / b))) := by
          ring
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
    rw [perturbedHTSupport_zero_eq hp]
    set S₀ := (@Finset.filter (Finset U) (fun s ↦ 0 < p s) (Classical.decPred _) Finset.univ).image
      (htEstimator p x)
    exact (S₀.finite_toSet.image
      (fun z ↦ perturbedHTDensity p 0 x z / perturbedHTDensity p 0 x' z)).subset
      (by rintro r ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩) |>.bddAbove

private lemma one_le_sSup_densityRatio {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) {x x' : U → ℝ}
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x') :
    1 ≤ sSup {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
      r = perturbedHTDensity p b x z / perturbedHTDensity p b x' z} := by
  by_contra hlt; push Not at hlt
  have hstrict : ∀ z ∈ perturbedHTSupport p b x,
      perturbedHTDensity p b x z < perturbedHTDensity p b x' z := fun z hz ↦
    (div_lt_one (perturbedHTDensity_pos_on_support hp hb hcond hz)).mp
      (lt_of_le_of_lt (le_csSup (densityRatio_bddAbove hp hb x x') ⟨z, hz, rfl⟩) hlt)
  by_cases hpos : 0 < b
  · have hall_lt : ∀ z : ℝ, perturbedHTDensity p b x z < perturbedHTDensity p b x' z :=
      fun z ↦ hstrict z (perturbedHTDensity_pos_of_pos hp hpos x z)
    have hdiff_pos : 0 < ∫ z : ℝ, (perturbedHTDensity p b x' z - perturbedHTDensity p b x z) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun z ↦ sub_nonneg.mpr (hall_lt z).le)
        ((integrable_perturbedHTDensity p hpos x').sub (integrable_perturbedHTDensity p hpos x)),
        show Function.support (fun z ↦ perturbedHTDensity p b x' z - perturbedHTDensity p b x z) =
          Set.univ by ext z; simp [sub_ne_zero.mpr (ne_of_gt (hall_lt z))]]
      simp
    rw [integral_sub (integrable_perturbedHTDensity p hpos x')
      (integrable_perturbedHTDensity p hpos x),
      integral_perturbedHTDensity hp hpos x', integral_perturbedHTDensity hp hpos x] at hdiff_pos
    linarith
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
    set supp := Finset.univ.image (htEstimator p x) ∪ Finset.univ.image (htEstimator p x')
    obtain ⟨s₀, hs₀⟩ := exists_pos_plan hp
    have hz₀ := htEstimator_mem_perturbedHTSupport_zero hp x hs₀
    have hle_all : ∀ z ∈ supp, perturbedHTDensity p 0 x z ≤ perturbedHTDensity p 0 x' z :=
      fun z _ ↦ by
        by_cases hz : z ∈ perturbedHTSupport p 0 x
        · exact (hstrict z hz).le
        · rw [mem_perturbedHTSupport_iff, not_lt] at hz
          exact le_trans hz (perturbedHTDensity_nonneg hp 0 x' z)
    have hsum_lt := Finset.sum_lt_sum hle_all ⟨htEstimator p x s₀,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s₀)), hstrict _ hz₀⟩
    rw [sum_perturbedHTDensity_zero_eq_one hp x
        (fun s _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))),
      sum_perturbedHTDensity_zero_eq_one hp x'
        (fun s _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)))]
      at hsum_lt
    exact lt_irrefl 1 hsum_lt

/-- Result 5 (`arXiv:2506.14620`, Section 2.2, `b = 0` unsupported case): if
`supp(f_{Z_0 | X = x}) ⊈ supp(f_{Z_0 | X = x'})`, then `ε_{Z_0, X}(0, x, x') = +∞`. -/
theorem result5_eps_ht_laplace_at_delta_zero_of_not_subset {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x x' : U → ℝ)
    (hsupp : ¬ (perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x')) :
    minEpsPair (perturbedHTMeasure p 0) 0 x x' = ⊤ := by
  rw [Set.not_subset] at hsupp; rcases hsupp with ⟨z₀, hz₀_in, hz₀_not⟩
  rw [mem_perturbedHTSupport_iff] at hz₀_in; rw [mem_perturbedHTSupport_iff, not_lt] at hz₀_not
  have hz₀_zero : perturbedHTDensity p 0 x' z₀ = 0 :=
    le_antisymm hz₀_not (perturbedHTDensity_nonneg hp 0 x' z₀)
  have hemp : {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧
      ApproxDPAt (perturbedHTMeasure p 0) ε₀ 0 x x'} = ∅ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro ε₀ _ hdp
    have hsing := hdp {z₀} (measurableSet_singleton z₀)
    rw [perturbedHTMeasure_zero_real_singleton hp x z₀,
      perturbedHTMeasure_zero_real_singleton hp x' z₀, hz₀_zero, mul_zero, add_zero] at hsing
    linarith
  change sInf _ = ⊤; rw [hemp]; exact _root_.sInf_empty

/-- Result 5 (`arXiv:2506.14620`, Section 2.2): when `b > 0` or
`supp(f_{Z_0 | X = x}) ⊆ supp(f_{Z_0 | X = x'})`, the `δ = 0` pairwise privacy loss equals the
logarithm of the supremum density ratio over `supp(f_{Z_b | X = x})`. -/
theorem result5_eps_ht_laplace_at_delta_zero {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x x' : U → ℝ)
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x') :
    minEpsPair (perturbedHTMeasure p b) 0 x x' =
      (Real.log (sSup {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
        r = perturbedHTDensity p b x z / perturbedHTDensity p b x' z}) : EReal) := by
  set R := {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
    r = perturbedHTDensity p b x z / perturbedHTDensity p b x' z}
  obtain ⟨z₀, hz₀⟩ := perturbedHTSupport_nonempty hp hb x
  have hR_ne : R.Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
  have hM_pos : 0 < sSup R := lt_of_lt_of_le zero_lt_one (one_le_sSup_densityRatio hp hb hcond)
  have hiff : ∀ ε₀ : ℝ, ApproxDPAt (perturbedHTMeasure p b) ε₀ 0 x x' ↔ Real.log (sSup R) ≤ ε₀ := by
    intro ε₀; rw [Real.log_le_iff_le_exp hM_pos]; constructor
    · intro hdp; refine csSup_le hR_ne ?_; rintro r ⟨z, hz, rfl⟩
      rw [div_le_iff₀ (perturbedHTDensity_pos_on_support hp hb hcond hz)]
      by_cases hpos : 0 < b
      · by_contra hgt; push Not at hgt
        set U_open := {w : ℝ | 0 < perturbedHTDensity p b x w -
          Real.exp ε₀ * perturbedHTDensity p b x' w}
        have hopen : IsOpen U_open := isOpen_lt continuous_const
          ((continuous_perturbedHTDensity p hpos x).sub
            ((continuous_perturbedHTDensity p hpos x').const_mul _))
        have hspec := hdp U_open hopen.measurableSet
        rw [perturbedHTMeasure_real_apply_of_pos hp hpos x hopen.measurableSet,
          perturbedHTMeasure_real_apply_of_pos hp hpos x' hopen.measurableSet, add_zero] at hspec
        set g : ℝ → ℝ := fun w ↦
          max (perturbedHTDensity p b x w - Real.exp ε₀ * perturbedHTDensity p b x' w) 0
        have hintg : IntegrableOn g U_open :=
          ((integrable_perturbedHTDensity p hpos x).mono'
            (((measurable_perturbedHTDensity p b x).sub
              ((measurable_perturbedHTDensity p b x').const_mul _)).max
                measurable_const).aestronglyMeasurable
            (Filter.Eventually.of_forall fun w ↦ by
              rw [Real.norm_of_nonneg (le_max_right _ _)]
              exact max_le
                (sub_le_self _ (mul_nonneg (Real.exp_pos ε₀).le
                  (perturbedHTDensity_nonneg hp b x' w)))
                (perturbedHTDensity_nonneg hp b x w))).integrableOn
        have hnn : 0 ≤ᵐ[volume.restrict U_open] g :=
          Filter.Eventually.of_forall fun _ ↦ le_max_right _ _
        have hpos_int : 0 < ∫ w in U_open, g w := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hintg]
          have hsub : U_open ⊆ Function.support g ∩ U_open := fun w hw ↦
            ⟨by rw [Function.mem_support]; dsimp only [g]; rw [max_eq_left hw.le]; exact hw.ne', hw⟩
          exact lt_of_lt_of_le (hopen.measure_pos volume ⟨z, sub_pos.mpr hgt⟩) (measure_mono hsub)
        have heq_int : ∫ w in U_open, g w = (∫ w in U_open, perturbedHTDensity p b x w) -
            Real.exp ε₀ * (∫ w in U_open, perturbedHTDensity p b x' w) := by
          rw [← integral_const_mul, ← integral_sub
            (integrable_perturbedHTDensity p hpos x).integrableOn
            ((integrable_perturbedHTDensity p hpos x').const_mul _).integrableOn]
          exact setIntegral_congr_fun hopen.measurableSet fun w hw ↦ max_eq_left hw.le
        linarith
      · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
        have hsing := hdp {z} (measurableSet_singleton z)
        rw [perturbedHTMeasure_zero_real_singleton hp x z,
          perturbedHTMeasure_zero_real_singleton hp x' z, add_zero] at hsing
        exact hsing
    · intro hle
      have hzero_all : ∀ z : ℝ,
          max (perturbedHTDensity p b x z - Real.exp ε₀ * perturbedHTDensity p b x' z) 0 = 0 := by
        intro z; refine max_eq_right (sub_nonpos.mpr ?_)
        by_cases hz : z ∈ perturbedHTSupport p b x
        · exact (div_le_iff₀ (perturbedHTDensity_pos_on_support hp hb hcond hz)).mp
            (le_trans (le_csSup (densityRatio_bddAbove hp hb x x') ⟨z, hz, rfl⟩) hle)
        · rw [mem_perturbedHTSupport_iff, not_lt] at hz
          exact le_trans hz (mul_nonneg (Real.exp_pos ε₀).le (perturbedHTDensity_nonneg hp b x' z))
      have hhs : hockeyStickAt p b ε₀ x x' = 0 := by
        rw [hockeyStickAt_def]; split_ifs
        · simp [hzero_all]
        · have hb0 : b = 0 := by rename_i hnot; exact le_antisymm (not_lt.mp hnot) hb
          subst hb0; simp [hzero_all]
      have hdp := approxDPAt_perturbedHTMeasure_hockeyStickAt hp hb ε₀ x x'
      rwa [hhs] at hdp
  change sInf _ = (Real.log (sSup R) : EReal)
  refine le_antisymm (sInf_le ⟨Real.log (sSup R), rfl, (hiff _).mpr le_rfl⟩) (le_sInf ?_)
  rintro e ⟨ε₀, rfl, hdp⟩; exact EReal.coe_le_coe_iff.mpr ((hiff ε₀).mp hdp)

/-- Sanity check for Result 5: for identical characteristic vectors `x' = x`, the `δ = 0`
pairwise privacy loss vanishes. -/
theorem result5_self_eq_zero {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x : U → ℝ) :
    minEpsPair (perturbedHTMeasure p b) 0 x x = 0 := by
  rw [result5_eps_ht_laplace_at_delta_zero hp hb x x (Or.inr Subset.rfl)]
  obtain ⟨z₀, hz₀⟩ := perturbedHTSupport_nonempty hp hb x
  have hR_eq : {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
      r = perturbedHTDensity p b x z / perturbedHTDensity p b x z} = {1} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ div_self (ne_of_gt hz),
      fun h ↦ ⟨z₀, hz₀, h ▸ (div_self (ne_of_gt hz₀)).symm⟩⟩
  rw [hR_eq, csSup_singleton, Real.log_one, EReal.coe_zero]

/-- Counterexample showing that omitting `Real.log` in Result 5 (`article_en.tex`, line 352)
fails: for `U = Fin 1`, `p {0} = 1`, `b = 1`, `x = ![1]`, and `x' = ![0]`,
`minEpsPair (perturbedHTMeasure p 1) 0 x x' = (1 : EReal)` whereas the unlogged supremum
density ratio equals `Real.exp 1`. -/
theorem counterexample_result5_missing_log :
    let p : Finset (Fin 1) → ℝ := fun s ↦ if s = ({0} : Finset (Fin 1)) then 1 else 0
    let x : Fin 1 → ℝ := ![1]
    let x' : Fin 1 → ℝ := ![0]
    IsSamplingPlan p ∧
      minEpsPair (perturbedHTMeasure p 1) 0 x x' = (1 : EReal) ∧
      sSup (Set.range fun z : ℝ ↦ perturbedHTDensity p 1 x z / perturbedHTDensity p 1 x' z) =
        Real.exp 1 ∧
      (1 : EReal) ≠ (Real.exp 1 : EReal) := by
  intro p x x'
  have hp_eq : p = fin1SingletonPlan := rfl
  have hp : IsSamplingPlan p := isSamplingPlan_fin1SingletonPlan
  have hratio : ∀ z : ℝ,
      perturbedHTDensity p 1 x z / perturbedHTDensity p 1 x' z = Real.exp (|z| - |z - 1|) := by
    intro z
    rw [hp_eq, perturbedHTDensity_fin1SingletonPlan, perturbedHTDensity_fin1SingletonPlan,
      laplaceKernelDensity_of_pos zero_lt_one, laplaceKernelDensity_of_pos zero_lt_one,
      TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one,
      TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, mul_div_mul_left _ _ (by norm_num),
      ← Real.exp_sub]
    simp only [x, x', Matrix.cons_val_zero, sub_zero]; ring_nf
  have hle1 : ∀ z : ℝ, Real.exp (|z| - |z - 1|) ≤ Real.exp 1 := fun z ↦
    Real.exp_le_exp.mpr (by simpa using abs_sub_abs_le_abs_sub z (z - 1))
  have hsup :
      sSup (Set.range fun z : ℝ ↦ perturbedHTDensity p 1 x z / perturbedHTDensity p 1 x' z) =
        Real.exp 1 := by
    simp_rw [hratio]
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hle1 z))
      (le_csSup ⟨Real.exp 1, by rintro _ ⟨z, rfl⟩; exact hle1 z⟩ ⟨1, by norm_num⟩)
  have heps : minEpsPair (perturbedHTMeasure p 1) 0 x x' = (1 : EReal) := by
    rw [result5_eps_ht_laplace_at_delta_zero hp zero_le_one x x' (Or.inl zero_lt_one),
      show {r : ℝ | ∃ z ∈ perturbedHTSupport p 1 x,
        r = perturbedHTDensity p 1 x z / perturbedHTDensity p 1 x' z} =
        Set.range fun z : ℝ ↦ perturbedHTDensity p 1 x z / perturbedHTDensity p 1 x' z by
        ext r; simp [perturbedHTDensity_pos_of_pos hp zero_lt_one x, eq_comm],
      hsup, Real.log_exp, EReal.coe_one]
  exact ⟨hp, heps, hsup, EReal.coe_ne_coe_iff.mpr (ne_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one))⟩

/-! ### 3. Result 6 and tail limits of the Laplace density ratio -/

private lemma frac_linear_le_max {A B C D t_a t_z t_c : ℝ}
    (ha_le : t_a ≤ t_z) (hc_le : t_z ≤ t_c)
    (hDa : 0 < C * t_a + D) (hDz : 0 < C * t_z + D) (hDc : 0 < C * t_c + D) :
    (A * t_z + B) / (C * t_z + D) ≤
      max ((A * t_a + B) / (C * t_a + D)) ((A * t_c + B) / (C * t_c + D)) := by
  rcases le_total 0 (A * D - B * C) with hdet | hdet
  · refine le_max_of_le_right ?_; rw [div_le_div_iff₀ hDz hDc]
    nlinarith [mul_nonneg hdet (sub_nonneg.mpr hc_le)]
  · refine le_max_of_le_left ?_; rw [div_le_div_iff₀ hDz hDa]
    nlinarith [mul_nonneg (neg_nonneg.mpr hdet) (sub_nonneg.mpr ha_le)]

private lemma perturbedHTDensity_eq_of_ge {U : Type*} [Fintype U] (p : Finset U → ℝ)
    {b : ℝ} (hb : 0 < b) (y : U → ℝ) {z : ℝ}
    (hz : ∀ s : Finset U, p s ≠ 0 → htEstimator p y s ≤ z) :
    perturbedHTDensity p b y z = ((2 * b)⁻¹ * Real.exp (-z / b)) *
      ∑ s : Finset U, p s * Real.exp (htEstimator p y s / b) := by
  rw [perturbedHTDensity_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : p s = 0
  · simp [hps]
  · rw [laplaceKernelDensity_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (hz s hps)),
      show -(z - htEstimator p y s) / b = -z / b + htEstimator p y s / b by ring, Real.exp_add]
    ring

private lemma perturbedHTDensity_eq_of_le {U : Type*} [Fintype U] (p : Finset U → ℝ)
    {b : ℝ} (hb : 0 < b) (y : U → ℝ) {z : ℝ}
    (hz : ∀ s : Finset U, p s ≠ 0 → z ≤ htEstimator p y s) :
    perturbedHTDensity p b y z = ((2 * b)⁻¹ * Real.exp (z / b)) *
      ∑ s : Finset U, p s * Real.exp (-htEstimator p y s / b) := by
  rw [perturbedHTDensity_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : p s = 0
  · simp [hps]
  · rw [laplaceKernelDensity_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr (hz s hps)),
      show - -(z - htEstimator p y s) / b = z / b + -htEstimator p y s / b by ring, Real.exp_add]
    ring

private lemma perturbedHTDensity_mid_eq {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (y : U → ℝ) (z ζ : ℝ)
    (hge : ∀ s : Finset U, 0 < p s → z < htEstimator p y s → ζ ≤ htEstimator p y s)
    (hle : ∀ s : Finset U, 0 < p s → htEstimator p y s ≤ z → htEstimator p y s ≤ ζ) :
    perturbedHTDensity p b y ζ = ((2 * b)⁻¹ * Real.exp (-ζ / b)) *
      ((∑ s : Finset U,
          if z < htEstimator p y s then p s * Real.exp (-htEstimator p y s / b) else 0) *
        Real.exp (2 * ζ / b) +
       ∑ s : Finset U,
          if htEstimator p y s ≤ z then p s * Real.exp (htEstimator p y s / b) else 0) := by
  rw [perturbedHTDensity_def, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hps : 0 < p s
  · rw [laplaceKernelDensity_of_pos hb, TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero]
    by_cases hgt : z < htEstimator p y s
    · simp only [hgt, not_le.mpr hgt, ↓reduceIte, add_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr (hge s hps hgt)),
        show Real.exp (- -(ζ - htEstimator p y s) / b) = Real.exp (-ζ / b) *
          (Real.exp (-htEstimator p y s / b) * Real.exp (2 * ζ / b)) by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf]; ring
    · have hles : htEstimator p y s ≤ z := not_lt.mp hgt
      simp only [hgt, hles, ↓reduceIte, zero_mul, zero_add]
      rw [abs_of_nonneg (sub_nonneg.mpr (hle s hps hles)),
        show Real.exp (-(ζ - htEstimator p y s) / b) =
          Real.exp (-ζ / b) * Real.exp (htEstimator p y s / b) by
          rw [← Real.exp_add]; ring_nf]; ring
  · simp [le_antisymm (not_lt.mp hps) (hp.1 s)]

/-- Result 6 (`arXiv:2506.14620`, Section 2.2): when `b > 0` or
`supp(f_{Z_0 | X = x}) ⊆ supp(f_{Z_0 | X = x'})`, the supremum of the density ratio
`f_{Z_b | X = x}(z) / f_{Z_b | X = x'}(z)` over `supp(f_{Z_b | X = x})` is attained on the
finite joint support `T̂_{x, x'}`. -/
theorem result6_sup_density_ratio_eq_max_support {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x x' : U → ℝ)
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x') :
    sSup {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
      r = perturbedHTDensity p b x z / perturbedHTDensity p b x' z} =
      (jointHTSupport p x x').sup' (jointHTSupport_nonempty hp x x')
        (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z) := by
  set R := {r : ℝ | ∃ z ∈ perturbedHTSupport p b x,
    r = perturbedHTDensity p b x z / perturbedHTDensity p b x' z}
  set T := jointHTSupport p x x'
  set hne := jointHTSupport_nonempty hp x x'
  set ratio : ℝ → ℝ := fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z
  obtain ⟨z₀, hz₀⟩ := perturbedHTSupport_nonempty hp hb x
  have hR_ne : R.Nonempty := ⟨_, ⟨z₀, hz₀, rfl⟩⟩
  have hR_bdd : BddAbove R := densityRatio_bddAbove hp hb x x'
  refine le_antisymm ?_ ?_
  · refine csSup_le hR_ne ?_; rintro r ⟨z, hz, rfl⟩
    by_cases hpos : 0 < b
    · by_cases hle_min : z ≤ T.min' hne
      · set zmin := T.min' hne
        have hz_le : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ ζ ≤ zmin, ∀ s, p s ≠ 0 →
            ζ ≤ htEstimator p y s := fun y hy ζ hζ s hps ↦ le_trans hζ (Finset.min'_le T _
          (mem_jointHTSupport_of_pos x x' hy (lt_of_le_of_ne (hp.1 s) (Ne.symm hps))))
        have hratio_eq : ratio z = ratio zmin := by
          dsimp only [ratio]
          rw [perturbedHTDensity_eq_of_le p hpos x (hz_le x (by simp) z hle_min),
            perturbedHTDensity_eq_of_le p hpos x' (hz_le x' (by simp) z hle_min),
            perturbedHTDensity_eq_of_le p hpos x (hz_le x (by simp) zmin le_rfl),
            perturbedHTDensity_eq_of_le p hpos x' (hz_le x' (by simp) zmin le_rfl),
            mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]
        exact le_trans hratio_eq.le (Finset.le_sup' ratio (Finset.min'_mem T hne))
      · by_cases hge_max : T.max' hne ≤ z
        · set zmax := T.max' hne
          have hz_ge : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ ζ : ℝ, zmax ≤ ζ → ∀ s, p s ≠ 0 →
              htEstimator p y s ≤ ζ := fun y hy ζ hζ s hps ↦ le_trans (Finset.le_max' T _
            (mem_jointHTSupport_of_pos x x' hy (lt_of_le_of_ne (hp.1 s) (Ne.symm hps)))) hζ
          have hratio_eq : ratio z = ratio zmax := by
            dsimp only [ratio]
            rw [perturbedHTDensity_eq_of_ge p hpos x (hz_ge x (by simp) z hge_max),
              perturbedHTDensity_eq_of_ge p hpos x' (hz_ge x' (by simp) z hge_max),
              perturbedHTDensity_eq_of_ge p hpos x (hz_ge x (by simp) zmax le_rfl),
              perturbedHTDensity_eq_of_ge p hpos x' (hz_ge x' (by simp) zmax le_rfl),
              mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]
          exact le_trans hratio_eq.le (Finset.le_sup' ratio (Finset.max'_mem T hne))
        · set T_le := T.filter (fun w ↦ w ≤ z); set T_gt := T.filter (fun w ↦ z < w)
          have hT_le : T_le.Nonempty := ⟨T.min' hne,
            Finset.mem_filter.mpr ⟨Finset.min'_mem T hne, (lt_of_not_ge hle_min).le⟩⟩
          have hT_gt : T_gt.Nonempty := ⟨T.max' hne,
            Finset.mem_filter.mpr ⟨Finset.max'_mem T hne, lt_of_not_ge hge_max⟩⟩
          set a := T_le.max' hT_le; set c := T_gt.min' hT_gt
          have ha := Finset.mem_filter.mp (Finset.max'_mem T_le hT_le)
          have hc := Finset.mem_filter.mp (Finset.min'_mem T_gt hT_gt)
          set u_plus : (U → ℝ) → ℝ := fun y ↦ ∑ s : Finset U,
            if z < htEstimator p y s then p s * Real.exp (-htEstimator p y s / b) else 0
          set u_minus : (U → ℝ) → ℝ := fun y ↦ ∑ s : Finset U,
            if htEstimator p y s ≤ z then p s * Real.exp (htEstimator p y s / b) else 0
          have hmid_rep : ∀ y ∈ ({x, x'} : Set (U → ℝ)), ∀ ζ : ℝ, a ≤ ζ → ζ ≤ c →
              perturbedHTDensity p b y ζ = ((2 * b)⁻¹ * Real.exp (-ζ / b)) *
                (u_plus y * Real.exp (2 * ζ / b) + u_minus y) := fun y hy ζ haζ hζc ↦
            perturbedHTDensity_mid_eq hp hpos y z ζ
              (fun s hps hgt ↦ le_trans hζc (Finset.min'_le T_gt _
                (Finset.mem_filter.mpr ⟨mem_jointHTSupport_of_pos x x' hy hps, hgt⟩)))
              (fun s hps hle ↦ le_trans (Finset.le_max' T_le _
                (Finset.mem_filter.mpr ⟨mem_jointHTSupport_of_pos x x' hy hps, hle⟩)) haζ)
          have hdenom_pos : ∀ t : ℝ, 0 < t → 0 < u_plus x' * t + u_minus x' := fun t ht ↦ by
            obtain ⟨s₀, hs₀⟩ := exists_pos_plan hp
            have hup : 0 ≤ u_plus x' := Finset.sum_nonneg fun s _ ↦ by
              split_ifs <;> [exact mul_nonneg (hp.1 s) (Real.exp_pos _).le; exact le_rfl]
            rcases lt_or_ge z (htEstimator p x' s₀) with hgt0 | hle0
            · have h1 := Finset.single_le_sum (f := fun s ↦ if z < htEstimator p x' s then
                p s * Real.exp (-htEstimator p x' s / b) else 0) (fun s _ ↦ by
                  split_ifs <;> [exact mul_nonneg (hp.1 s) (Real.exp_pos _).le; exact le_rfl])
                (Finset.mem_univ s₀)
              simp only [hgt0, ↓reduceIte] at h1
              have hum : 0 ≤ u_minus x' := Finset.sum_nonneg fun s _ ↦ by
                split_ifs <;> [exact mul_nonneg (hp.1 s) (Real.exp_pos _).le; exact le_rfl]
              nlinarith [mul_pos hs₀ (Real.exp_pos (-htEstimator p x' s₀ / b))]
            · have h2 := Finset.single_le_sum (f := fun s ↦ if htEstimator p x' s ≤ z then
                p s * Real.exp (htEstimator p x' s / b) else 0) (fun s _ ↦ by
                  split_ifs <;> [exact mul_nonneg (hp.1 s) (Real.exp_pos _).le; exact le_rfl])
                (Finset.mem_univ s₀)
              simp only [hle0, ↓reduceIte] at h2
              nlinarith [mul_pos hs₀ (Real.exp_pos (htEstimator p x' s₀ / b)), mul_nonneg hup ht.le]
          have hratio_mid : ∀ ζ : ℝ, a ≤ ζ → ζ ≤ c → ratio ζ =
              (u_plus x * Real.exp (2 * ζ / b) + u_minus x) /
                (u_plus x' * Real.exp (2 * ζ / b) + u_minus x') := fun ζ haζ hζc ↦ by
            dsimp only [ratio]; rw [hmid_rep x (by simp) ζ haζ hζc, hmid_rep x' (by simp) ζ haζ hζc]
            exact mul_div_mul_left _ _ (by positivity)
          have hfl := frac_linear_le_max (A := u_plus x) (B := u_minus x)
            (C := u_plus x') (D := u_minus x')
            (t_a := Real.exp (2 * a / b)) (t_z := Real.exp (2 * z / b))
            (t_c := Real.exp (2 * c / b))
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [ha.2]) hpos.le))
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hc.2]) hpos.le))
            (hdenom_pos _ (Real.exp_pos _)) (hdenom_pos _ (Real.exp_pos _))
            (hdenom_pos _ (Real.exp_pos _))
          have hrz := hratio_mid z ha.2 hc.2.le
          have hra := hratio_mid a le_rfl (le_trans ha.2 hc.2.le)
          have hrc := hratio_mid c (le_trans ha.2 hc.2.le) le_rfl
          rw [← hrz, ← hra, ← hrc] at hfl
          exact le_trans hfl (max_le (Finset.le_sup' ratio ha.1) (Finset.le_sup' ratio hc.1))
    · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
      rw [perturbedHTSupport_zero_eq hp, Finset.mem_coe] at hz
      exact Finset.le_sup' ratio (Finset.mem_union_left _ hz)
  · rw [Finset.sup'_le_iff]; intro z _
    by_cases hpos : 0 < b
    · exact le_csSup hR_bdd ⟨z, perturbedHTDensity_pos_of_pos hp hpos x z, rfl⟩
    · have hb0 : b = 0 := le_antisymm (not_lt.mp hpos) hb; subst hb0
      by_cases hz_supp : z ∈ perturbedHTSupport p 0 x
      · exact le_csSup hR_bdd ⟨z, hz_supp, rfl⟩
      · rw [mem_perturbedHTSupport_iff, not_lt] at hz_supp
        change ratio z ≤ sSup R
        simp only [ratio, le_antisymm hz_supp (perturbedHTDensity_nonneg hp 0 x z), zero_div]
        exact le_trans zero_le_one (one_le_sSup_densityRatio hp le_rfl hcond)

private lemma densityRatio_le_sup_jointHTSupport {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x x' : U → ℝ)
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x') (z : ℝ) :
    perturbedHTDensity p b x z / perturbedHTDensity p b x' z ≤
      (jointHTSupport p x x').sup' (jointHTSupport_nonempty hp x x')
        (fun w ↦ perturbedHTDensity p b x w / perturbedHTDensity p b x' w) := by
  rw [← result6_sup_density_ratio_eq_max_support hp hb x x' hcond]
  by_cases hz : z ∈ perturbedHTSupport p b x
  · exact le_csSup (densityRatio_bddAbove hp hb x x') ⟨z, hz, rfl⟩
  · rw [mem_perturbedHTSupport_iff, not_lt] at hz
    rw [le_antisymm hz (perturbedHTDensity_nonneg hp b x z), zero_div]
    exact le_trans zero_le_one (one_le_sSup_densityRatio hp hb hcond)

/-- Result 6 (argmax attainment): when `b > 0` or
`supp(f_{Z_0 | X = x}) ⊆ supp(f_{Z_0 | X = x'})`, the density ratio attains its global maximum on
`ℝ` at some point `z₀ ∈ jointHTSupport p x x'`. -/
theorem result6_argmax_mem_jointHTSupport {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x x' : U → ℝ)
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x') :
    ∃ z₀ ∈ jointHTSupport p x x',
      IsMaxOn (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z) Set.univ z₀ := by
  obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_mem_eq_sup' (jointHTSupport_nonempty hp x x')
    (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z)
  refine ⟨z₀, hz₀, fun z _ ↦ ?_⟩
  dsimp only; rw [← hmax]; exact densityRatio_le_sup_jointHTSupport hp hb x x' hcond z

/-- Result 6 (global range form): when `b > 0` or
`supp(f_{Z_0 | X = x}) ⊆ supp(f_{Z_0 | X = x'})`, the supremum of
`f_{Z_b | X = x}(z) / f_{Z_b | X = x'}(z)` over `z : ℝ` equals its maximum on
`jointHTSupport p x x'`. -/
theorem result6_sup_density_ratio_univ_eq_max_support {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 ≤ b) (x x' : U → ℝ)
    (hcond : 0 < b ∨ perturbedHTSupport p 0 x ⊆ perturbedHTSupport p 0 x') :
    sSup (Set.range fun z : ℝ ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z) =
      (jointHTSupport p x x').sup' (jointHTSupport_nonempty hp x x')
        (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z) := by
  have hle := densityRatio_le_sup_jointHTSupport hp hb x x' hcond
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hle z)) ?_
  obtain ⟨z₀, _, hmax⟩ := Finset.exists_mem_eq_sup' (jointHTSupport_nonempty hp x x')
    (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b x' z)
  rw [hmax]; exact le_csSup ⟨_, by rintro _ ⟨z, rfl⟩; exact hle z⟩ ⟨z₀, rfl⟩

private lemma sum_plan_mul_exp_update {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) {b : ℝ} (hb : b ≠ 0) (x : U → ℝ) {i : U} (hpi : inclProb₁ p i ≠ 0)
    (v c : ℝ) :
    (∑ s : Finset U, p s * Real.exp (c * htEstimator p (Function.update x i v) s / b)) =
      (∑ s ∈ Finset.univ.filter (fun s ↦ i ∉ s), p s * Real.exp (c * htEstimator p x s / b)) +
        Real.exp (c * (v - x i) / (b * inclProb₁ p i)) *
          ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s), p s * Real.exp (c * htEstimator p x s / b) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ i ∈ s), add_comm,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun s hs ↦
      by rw [htEstimator_eq_of_notMem_update p x v (Finset.mem_filter.mp hs).2]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [htEstimator_eq_add_of_mem p _ (Finset.mem_filter.mp hs).2,
      htEstimator_eq_add_of_mem p x (Finset.mem_filter.mp hs).2,
      htEstimatorLeaveOne_update_self, Function.update_self,
      show c * (htEstimatorLeaveOne p x i s + v / inclProb₁ p i) / b =
        c * (v - x i) / (b * inclProb₁ p i) +
          c * (htEstimatorLeaveOne p x i s + x i / inclProb₁ p i) / b by field_simp; ring,
      Real.exp_add]; ring

/-- Right-tail (`z → +∞`) limit of `f_{Z_b | X = x}(z) / f_{Z_b | X = x'}(z)` for
`x' = Function.update x i v`, `b > 0`, and `p_i > 0`. -/
theorem laplaceRatio_tendsto_atTop {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) {b : ℝ} (hb : 0 < b) (x : U → ℝ) {i : U} (hpi : 0 < inclProb₁ p i)
    (v : ℝ) :
    Tendsto
      (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b (Function.update x i v) z)
      atTop
      (nhds ((∑ s : Finset U, p s * Real.exp (htEstimator p x s / b)) /
        ((∑ s ∈ Finset.univ.filter (fun s ↦ i ∉ s), p s * Real.exp (htEstimator p x s / b)) +
          Real.exp ((v - x i) / (b * inclProb₁ p i)) *
            ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
              p s * Real.exp (htEstimator p x s / b)))) := by
  let x' := Function.update x i v
  let M := max (Finset.univ.sup' Finset.univ_nonempty (htEstimator p x))
    (Finset.univ.sup' Finset.univ_nonempty (htEstimator p x'))
  have hdenom := sum_plan_mul_exp_update p hb.ne' x hpi.ne' v 1
  simp only [one_mul] at hdenom
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun z hz ↦ ?_)
  change (∑ s : Finset U, p s * Real.exp (htEstimator p x s / b)) / _ =
    perturbedHTDensity p b x z / perturbedHTDensity p b x' z
  rw [perturbedHTDensity_eq_of_ge p hb x (fun s _ ↦ le_trans (Finset.le_sup' _ (Finset.mem_univ s))
      (le_trans (le_max_left _ _) hz)),
    perturbedHTDensity_eq_of_ge p hb x' (fun s _ ↦ le_trans (Finset.le_sup' _ (Finset.mem_univ s))
      (le_trans (le_max_right _ _) hz)),
    mul_div_mul_left _ _ (by positivity), hdenom]

/-- Left-tail (`z → -∞`) limit of `f_{Z_b | X = x}(z) / f_{Z_b | X = x'}(z)` for
`x' = Function.update x i v`, `b > 0`, and `p_i > 0`. -/
theorem laplaceRatio_tendsto_atBot {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) {b : ℝ} (hb : 0 < b) (x : U → ℝ) {i : U} (hpi : 0 < inclProb₁ p i)
    (v : ℝ) :
    Tendsto
      (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b (Function.update x i v) z)
      atBot
      (nhds ((∑ s : Finset U, p s * Real.exp (-htEstimator p x s / b)) /
        ((∑ s ∈ Finset.univ.filter (fun s ↦ i ∉ s), p s * Real.exp (-htEstimator p x s / b)) +
          Real.exp (-(v - x i) / (b * inclProb₁ p i)) *
            ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
              p s * Real.exp (-htEstimator p x s / b)))) := by
  let x' := Function.update x i v
  let m := min (Finset.univ.inf' Finset.univ_nonempty (htEstimator p x))
    (Finset.univ.inf' Finset.univ_nonempty (htEstimator p x'))
  have hdenom := sum_plan_mul_exp_update p hb.ne' x hpi.ne' v (-1)
  simp only [neg_mul, one_mul] at hdenom
  refine tendsto_const_nhds.congr' ((eventually_le_atBot m).mono fun z hz ↦ ?_)
  change (∑ s : Finset U, p s * Real.exp (-htEstimator p x s / b)) / _ =
    perturbedHTDensity p b x z / perturbedHTDensity p b x' z
  rw [perturbedHTDensity_eq_of_le p hb x (fun s _ ↦ le_trans hz
      (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ s)))),
    perturbedHTDensity_eq_of_le p hb x' (fun s _ ↦ le_trans hz
      (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ s)))),
    mul_div_mul_left _ _ (by positivity), hdenom]

/-- Counterexample showing that placing `exp((v - x_i) / (b * p_i))` in the numerator (as in
`article_en.tex`, lines 819–827) yields `exp (-1)` instead of the true `+∞` limit `exp 1`. -/
theorem counterexample_tail_limit_numerator_typo :
    let p : Finset (Fin 1) → ℝ := fun s ↦ if s = ({0} : Finset (Fin 1)) then 1 else 0
    let x : Fin 1 → ℝ := ![1]
    let v : ℝ := 0
    let b : ℝ := 1
    let f : Finset (Fin 1) → ℝ := fun s ↦ p s * Real.exp (htEstimator p x s / b)
    let paperExpr : ℝ :=
      ((∑ s ∈ Finset.univ.filter (fun s ↦ (0 : Fin 1) ∉ s), f s) +
        Real.exp ((v - x 0) / (b * inclProb₁ p 0)) *
          ∑ s ∈ Finset.univ.filter (fun s ↦ (0 : Fin 1) ∈ s), f s) /
      ((∑ s ∈ Finset.univ.filter (fun s ↦ (0 : Fin 1) ∉ s), f s) +
        ∑ s ∈ Finset.univ.filter (fun s ↦ (0 : Fin 1) ∈ s), f s)
    IsSamplingPlan p ∧
      Tendsto
        (fun z ↦ perturbedHTDensity p b x z / perturbedHTDensity p b (Function.update x 0 v) z)
        atTop (nhds (Real.exp 1)) ∧
      paperExpr = Real.exp (-1) ∧ paperExpr ≠ Real.exp 1 := by
  intro p x v b f paperExpr
  have hpi : inclProb₁ p 0 = 1 := inclProb₁_fin1SingletonPlan
  have htx : htEstimator p x {0} = 1 := by simp [htEstimator_def, x, hpi]
  have hnot0 : (∑ s ∈ Finset.univ.filter (fun s ↦ (0 : Fin 1) ∉ s), f s) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      simp [f, p, show s ≠ {0} from fun h ↦ (Finset.mem_filter.mp hs).2 (h ▸ by simp)]
  have hmem0 : (∑ s ∈ Finset.univ.filter (fun s ↦ (0 : Fin 1) ∈ s), f s) = Real.exp 1 := by
    rw [Finset.sum_eq_single {0} (fun s _ hs ↦ by simp [f, p, hs]) (fun h ↦ by simp at h)]
    simp [f, p, b, htx]
  have hnum : (∑ s : Finset (Fin 1), f s) = Real.exp 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ (0 : Fin 1) ∈ s),
      hmem0, hnot0, add_zero]
  have hx0 : x 0 = 1 := by simp [x]
  have hpaper : paperExpr = Real.exp (-1) := by
    dsimp [paperExpr]; rw [hnot0, hmem0, hpi, hx0]; simp [v, b, Real.exp_neg]
  have hlim := laplaceRatio_tendsto_atTop p (b := b) zero_lt_one x
    (hpi.symm ▸ zero_lt_one) v
  refine ⟨isSamplingPlan_fin1SingletonPlan, ?_, hpaper, ?_⟩
  · convert hlim using 2; rw [hnum, hnot0, hmem0, hpi, hx0]; simp [v, b, ← Real.exp_add]
  · rw [hpaper]; exact ne_of_lt (Real.exp_lt_exp.mpr (by norm_num))

end Papers.arxiv_2506_14620
