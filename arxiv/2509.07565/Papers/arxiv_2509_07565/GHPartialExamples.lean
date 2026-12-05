module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Suhail, Tauheed, Akhlad Iqbal, "On the
   Characterization of gH-partial derivatives and gH-Product for Interval-Valued Functions",
   arXiv:2509.07565, https://arxiv.org/abs/2509.07565v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2509_07565.GHPartialGradient

/-!
# Illustrative Examples for gH-Partial Derivatives (Examples 3.1–3.6)

This module formalizes and verifies all six worked examples in Section 3.1 of Suhail, Tauheed,
and Iqbal (`arXiv:2509.07565`, Examples 3.1–3.6), illustrating existence and non-existence of
gH-partial derivatives across all four cases of Theorem 3.1.

## Main declarations

* `example3_1_fun`, `example3_1_hasGHPartialDerivAt`: Example 3.1 (Theorem 3.1(i), $[-1, 1]$).
* `example3_2_fun`, `example3_2_not_hasGHPartialDerivAt`: Example 3.2 ($[-6, 2] \ne [-8, 0]$).
* `example3_3_fun`, `example3_3_hasGHPartialDerivAt`: Example 3.3 (`\label{example 3.2}`,
  Theorem 3.1(ii), left complementarity on $\{1, 2\}$).
* `example3_4_fun`, `example3_4_not_hasGHPartialDerivAt`: Example 3.4 (equal left cluster sets
  $\{1, 2\}$ without complementarity).
* `example3_5_rawL`, `example3_5_rawU`, `example3_5_raw_not_valid_on_R2`, `example3_5_domain`,
  `example3_5_domain_isOpen`, `zero_mem_example3_5_domain`, `example3_5_rawL_le_rawU_on_domain`,
  `example3_5_fun`, `example3_5_fun_eq_raw_on_domain`, `example3_5_hasGHPartialDerivAt`:
  Example 3.5 (refutation on $\mathbb{R}^2$ at $(-2, 0)$, sharp open-domain repair
  $\mathcal{S} = \{(x, y) : -1 - |y| < x\}$, and Theorem 3.1(iii) with right complementarity).
* `example3_6_fun`, `example3_6_hasGHPartialDerivAt`: Example 3.6 (Theorem 3.1(iv),
  simultaneous right and left complementarity on $\{1, 2\}$).

## Source correspondence & domain notes

* `Gradient.tex`, lines 370–855 (Examples 3.1–3.6).
* Example 3.5 (`Gradient.tex`, lines 783–817): the raw piecewise formula defines
  $\tilde{h}(x, y) = [x, 2x + 1 + |y|]$ for $x < 0$ on $\mathbb{R}^2$, which fails
  $\tilde{h}^L \le \tilde{h}^U$ for $x < -1 - |y|$ (e.g., at $(-2, 0)$ where $-3 < -2$).
  Restricting to $\mathcal{S} = \{(x, y) \in \mathbb{R}^2 : -1 - |y| < x\}$ repairs the domain
  while preserving $(0, 0) \in \mathcal{S}$ and $\frac{\partial \tilde{h}}{\partial x}(0, 0) =
  [1, 2]$.
-/

public section

namespace Papers.arxiv_2509_07565

open Filter Set Topology
open scoped NonemptyInterval

/-! ### Helpers for rational/irrational oscillation and one-sided limits -/

private lemma frequently_nhdsWithin_zero {S : Set ℝ} {P : ℝ → Prop}
    (h : ∀ ε > 0, ∃ x ∈ Metric.ball (0 : ℝ) ε ∩ S, P x) :
    ∃ᶠ t in 𝓝[S] 0, P t := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨x, hx, hPx⟩ := h ε hε
  exact ⟨x, hsub hx, hPx⟩

private lemma frequently_rat_Iio :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.range ((↑) : ℚ → ℝ) :=
  frequently_nhdsWithin_zero fun ε hε => by
    obtain ⟨q, hqε, hq0⟩ := exists_rat_btwn (neg_lt_zero.mpr hε)
    refine ⟨(q : ℝ), ⟨?_, hq0⟩, q, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hq0]; linarith

private lemma frequently_irrat_Iio :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), t ∉ Set.range ((↑) : ℚ → ℝ) :=
  frequently_nhdsWithin_zero fun ε hε => by
    obtain ⟨z, hzirr, hzε, hz0⟩ := exists_irrational_btwn (neg_lt_zero.mpr hε)
    refine ⟨z, ⟨?_, hz0⟩, hzirr⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hz0]; linarith

private lemma frequently_rat_Ioi :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.range ((↑) : ℚ → ℝ) :=
  frequently_nhdsWithin_zero fun ε hε => by
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    refine ⟨(q : ℝ), ⟨?_, hq0⟩, q, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]; linarith

private lemma frequently_irrat_Ioi :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∉ Set.range ((↑) : ℚ → ℝ) :=
  frequently_nhdsWithin_zero fun ε hε => by
    obtain ⟨z, hzirr, hz0, hzε⟩ := exists_irrational_btwn hε
    refine ⟨z, ⟨?_, hz0⟩, hzirr⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz0]; linarith

private lemma mapClusterPt_of_frequently_tendsto {l : Filter ℝ} {g h : ℝ → ℝ} {y : ℝ}
    (hfreq : ∃ᶠ t in l, g t = h t) (htend : Tendsto h l (𝓝 y)) :
    MapClusterPt y l g := by
  rw [mapClusterPt_def, clusterPt_iff_frequently]
  intro s hs
  rw [frequently_map]
  exact (hfreq.and_eventually (htend hs)).mono fun t ⟨hgh, hhs⟩ => hgh ▸ hhs

private lemma clusterSet_rat_osc {l : Filter ℝ} {p : ℝ → Prop} [DecidablePred p]
    {g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (ha : Tendsto g₁ l (𝓝 a)) (hb : Tendsto g₂ l (𝓝 b))
    (hrat : ∃ᶠ t in l, p t) (hirrat : ∃ᶠ t in l, ¬p t) :
    {y | MapClusterPt y l (fun t => if p t then g₁ t else g₂ t)} = {a, b} := by
  set u := fun t => if p t then g₁ t else g₂ t
  refine Subset.antisymm ?_ ?_
  · intro y hy
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    set ε := min |y - a| |y - b| / 2
    have hε : 0 < ε := half_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr hnot.1))
      (abs_pos.mpr (sub_ne_zero.mpr hnot.2)))
    have hfreq : ∃ᶠ t in l, |u t - y| < ε := by
      have hy' : MapClusterPt y l u := hy
      rw [mapClusterPt_def, clusterPt_iff_frequently] at hy'
      simpa [Metric.mem_ball, Real.dist_eq, frequently_map] using
        hy' (Metric.ball y ε) (Metric.ball_mem_nhds y hε)
    obtain ⟨t, hty, ht1, ht2⟩ := (hfreq.and_eventually
      ((by simpa [Real.dist_eq] using Metric.tendsto_nhds.mp ha ε hε : ∀ᶠ t in l, |g₁ t -
        a| < ε).and
       (by simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hb ε hε : ∀ᶠ t in l, |g₂ t -
         b| < ε))).exists
    have hε1 : ε ≤ |y - a| / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hε2 : ε ≤ |y - b| / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have htri : ∀ x c : ℝ, |y - c| ≤ |x - y| + |x - c| := fun x c => by
      rw [show y - c = (x - c) - (x - y) by ring]; exact (abs_sub _ _).trans_eq (add_comm _ _)
    by_cases hq : p t
    · simp only [u, ite_eq_left hq] at hty; linarith [htri (g₁ t) a]
    · simp only [u, ite_eq_right hq] at hty; linarith [htri (g₂ t) b]
  · intro y hy
    rcases hy with rfl | rfl
    · exact mapClusterPt_of_frequently_tendsto
        (hrat.mono fun t ht => by dsimp only [u]; exact ite_eq_left ht) ha
    · exact mapClusterPt_of_frequently_tendsto
        (hirrat.mono fun t ht => by dsimp only [u]; exact ite_eq_right ht) hb

private lemma tendsto_if_branches {l : Filter ℝ} (p : ℝ → Prop) [DecidablePred p]
    {f g : ℝ → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun t => if p t then f t else g t) l (𝓝 c) := by
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with t h1 h2
  split_ifs <;> assumption

private lemma complementary_of_osc {l : Filter ℝ} {p : ℝ → Prop} [DecidablePred p]
    {u₁ u₂ a₁ a₂ b₁ b₂ : ℝ → ℝ} {kL kU : ℝ} (hlt : kL < kU)
    (hu₁ : u₁ =ᶠ[l] fun t => if p t then a₁ t else b₁ t)
    (hu₂ : u₂ =ᶠ[l] fun t => if p t then b₂ t else a₂ t)
    (ha₁ : Tendsto a₁ l (𝓝 kL)) (ha₂ : Tendsto a₂ l (𝓝 kL))
    (hb₁ : Tendsto b₁ l (𝓝 kU)) (hb₂ : Tendsto b₂ l (𝓝 kU))
    (hp : ∃ᶠ t in l, p t) (hnp : ∃ᶠ t in l, ¬p t) :
    {y | MapClusterPt y l u₁} = {kL, kU} ∧
      {y | MapClusterPt y l u₂} = {kL, kU} ∧
      Tendsto (fun t => min (u₁ t) (u₂ t)) l (𝓝 kL) ∧
      Tendsto (fun t => max (u₁ t) (u₂ t)) l (𝓝 kU) := by
  have hc1 : {y | MapClusterPt y l u₁} = {kL, kU} := by
    ext y; rw [mem_ofPred_eq, hu₁.mapClusterPt_iff]
    exact Set.ext_iff.mp (clusterSet_rat_osc ha₁ hb₁ hp hnp) y
  have hc2 : {y | MapClusterPt y l u₂} = {kL, kU} := by
    ext y; rw [mem_ofPred_eq, hu₂.mapClusterPt_iff]
    simpa [Set.pair_comm] using Set.ext_iff.mp (clusterSet_rat_osc hb₂ ha₂ hp hnp) y
  have hmid : kL < (kL + kU) / 2 ∧ (kL + kU) / 2 < kU := ⟨by linarith, by linarith⟩
  refine ⟨hc1, hc2,
    (tendsto_if_branches p ha₁ ha₂).congr' ?_, (tendsto_if_branches p hb₂ hb₁).congr' ?_⟩ <;>
  · filter_upwards [hu₁, hu₂, ha₁ (Iio_mem_nhds hmid.1), ha₂ (Iio_mem_nhds hmid.1),
      hb₁ (Ioi_mem_nhds hmid.2), hb₂ (Ioi_mem_nhds hmid.2)] with t h1 h2 ha1 ha2 hb1 hb2
    simp only [mem_preimage, mem_Iio, mem_Ioi] at ha1 ha2 hb1 hb2
    rw [h1, h2]
    split_ifs
    · first | exact (min_eq_left (by linarith)).symm | exact (max_eq_right (by linarith)).symm
    · first | exact (min_eq_right (by linarith)).symm | exact (max_eq_left (by linarith)).symm

private lemma tendsto_linear_add_nhdsWithin (a b : ℝ) (S : Set ℝ) :
    Tendsto (fun t : ℝ => a * t + b) (𝓝[S] 0) (𝓝 b) := by
  have hc : Continuous (fun t : ℝ => a * t + b) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma complementary_quad_rat_osc {l : Filter ℝ} (Φ : ℝ → NonemptyInterval ℝ) (c : ℝ)
    (hne : ∀ᶠ t in l, (t : ℝ) ≠ 0) (h0L : (Φ 0).fst = 0) (h0U : (Φ 0).snd = 1)
    (hosc : ∀ᶠ t in l,
      (t ∈ Set.range ((↑) : ℚ → ℝ) →
        (Φ t).fst = t ∧ (Φ t).snd = c * t ^ 2 + 2 * t + 1) ∧
      (t ∉ Set.range ((↑) : ℚ → ℝ) →
        (Φ t).fst = 2 * t ∧ (Φ t).snd = c * t ^ 2 + t + 1))
    (ha₂ : Tendsto (fun t => c * t + 1) l (𝓝 1))
    (hb₂ : Tendsto (fun t => c * t + 2) l (𝓝 2))
    (hrat : ∃ᶠ t in l, t ∈ Set.range ((↑) : ℚ → ℝ))
    (hirrat : ∃ᶠ t in l, t ∉ Set.range ((↑) : ℚ → ℝ)) :
    {y | MapClusterPt y l (fun t => diffQuot (fun ζ => (Φ ζ).fst) 0 (0 + t))} = {1, 2} ∧
      {y | MapClusterPt y l (fun t => diffQuot (fun ζ => (Φ ζ).snd) 0 (0 + t))} = {1, 2} ∧
      Tendsto (fun t => min (diffQuot (fun ζ => (Φ ζ).fst) 0 (0 + t))
        (diffQuot (fun ζ => (Φ ζ).snd) 0 (0 + t))) l (𝓝 1) ∧
      Tendsto (fun t => max (diffQuot (fun ζ => (Φ ζ).fst) 0 (0 + t))
        (diffQuot (fun ζ => (Φ ζ).snd) 0 (0 + t))) l (𝓝 2) := by
  classical
  refine complementary_of_osc (by norm_num : (1 : ℝ) < 2) ?_ ?_
    tendsto_const_nhds ha₂ tendsto_const_nhds hb₂ hrat hirrat <;>
  · filter_upwards [hne, hosc] with t ht ⟨hr, hi⟩
    split_ifs with hq <;>
    · simp only [diffQuot_def, zero_add, h0L, h0U]
      first | rw [(hr hq).1] | rw [(hr hq).2] | rw [(hi hq).1] | rw [(hi hq).2]
      field_simp; ring

private lemma isLeftComplementary_of_rat_osc (Φ : ℝ → NonemptyInterval ℝ) (c : ℝ)
    (h0L : (Φ 0).fst = 0) (h0U : (Φ 0).snd = 1)
    (hosc : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      (t ∈ Set.range ((↑) : ℚ → ℝ) →
        (Φ t).fst = t ∧ (Φ t).snd = c * t ^ 2 + 2 * t + 1) ∧
      (t ∉ Set.range ((↑) : ℚ → ℝ) →
        (Φ t).fst = 2 * t ∧ (Φ t).snd = c * t ^ 2 + t + 1)) :
    IsLeftComplementary (diffQuot (fun ζ => (Φ ζ).fst) 0)
      (diffQuot (fun ζ => (Φ ζ).snd) 0) 0 1 2 := by
  rw [IsLeftComplementary_def, leftClusterSet_def, leftClusterSet_def]
  exact ⟨by norm_num, complementary_quad_rat_osc Φ c
    (Eventually.mono self_mem_nhdsWithin fun _ ht => ne_of_lt ht) h0L h0U hosc
    (tendsto_linear_add_nhdsWithin c 1 (Iio 0))
    (tendsto_linear_add_nhdsWithin c 2 (Iio 0))
    frequently_rat_Iio frequently_irrat_Iio⟩

private lemma isRightComplementary_of_rat_osc (Φ : ℝ → NonemptyInterval ℝ) (c : ℝ)
    (h0L : (Φ 0).fst = 0) (h0U : (Φ 0).snd = 1)
    (hosc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (t ∈ Set.range ((↑) : ℚ → ℝ) →
        (Φ t).fst = t ∧ (Φ t).snd = c * t ^ 2 + 2 * t + 1) ∧
      (t ∉ Set.range ((↑) : ℚ → ℝ) →
        (Φ t).fst = 2 * t ∧ (Φ t).snd = c * t ^ 2 + t + 1)) :
    IsRightComplementary (diffQuot (fun ζ => (Φ ζ).fst) 0)
      (diffQuot (fun ζ => (Φ ζ).snd) 0) 0 1 2 := by
  rw [IsRightComplementary_def, rightClusterSet_def, rightClusterSet_def]
  exact ⟨by norm_num, complementary_quad_rat_osc Φ c
    (Eventually.mono self_mem_nhdsWithin fun _ ht => ne_of_gt ht) h0L h0U hosc
    (tendsto_linear_add_nhdsWithin c 1 (Ioi 0))
    (tendsto_linear_add_nhdsWithin c 2 (Ioi 0))
    frequently_rat_Ioi frequently_irrat_Ioi⟩

private lemma not_tendsto_of_osc {l : Filter ℝ} {p : ℝ → Prop} [DecidablePred p]
    {u : ℝ → ℝ} {a b : ℝ} (hne : a ≠ b)
    (hu : u =ᶠ[l] fun t => if p t then a else b)
    (hp : ∃ᶠ t in l, p t) (hnp : ∃ᶠ t in l, ¬p t) (c : ℝ) :
    ¬Tendsto u l (𝓝 c) := by
  intro hc
  have hca : c = a := tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds
    ((hp.and_eventually hu).mono fun t ⟨hpt, hut⟩ => by simp [hut, hpt])
  have hcb : c = b := tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds
    ((hnp.and_eventually hu).mono fun t ⟨hpt, hut⟩ => by simp [hut, hpt])
  exact hne (hca.symm.trans hcb)

private lemma hasRightPartialDerivAt_of_eventually {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {i : Fin n} {d : ℝ} {x : Fin n → ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), diffQuot (fun ζ => f (Function.update x i ζ)) (x i) t = d) :
    HasRightPartialDerivAt f i d x := by
  rw [HasRightPartialDerivAt_def, HasRightDerivAt_def]
  exact tendsto_const_nhds.congr' (Eventually.mono h fun _ ht => ht.symm)

private lemma hasLeftPartialDerivAt_of_eventually {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {i : Fin n} {d : ℝ} {x : Fin n → ℝ}
    (h : ∀ᶠ t in 𝓝[<] (0 : ℝ), diffQuot (fun ζ => f (Function.update x i ζ)) (x i) t = d) :
    HasLeftPartialDerivAt f i d x := by
  rw [HasLeftPartialDerivAt_def, HasLeftDerivAt_def]
  exact tendsto_const_nhds.congr' (Eventually.mono h fun _ ht => ht.symm)

private lemma not_hasPartialDerivAt_of_right_ne_left {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {i : Fin n} {x : Fin n → ℝ} {dR dL : ℝ} (hne : dR ≠ dL)
    (hR : HasRightPartialDerivAt f i dR x) (hL : HasLeftPartialDerivAt f i dL x) :
    ¬∃ d, HasPartialDerivAt f i d x := by
  rintro ⟨d, hd⟩
  rw [HasPartialDerivAt_def] at hd
  rw [HasRightPartialDerivAt_def, HasRightDerivAt_def] at hR
  rw [HasLeftPartialDerivAt_def, HasLeftDerivAt_def] at hL
  obtain ⟨h1, h2⟩ := tendsto_diffQuot_iff_right_and_left.mp hd
  rw [HasRightDerivAt_def] at h1
  rw [HasLeftDerivAt_def] at h2
  exact hne ((tendsto_nhds_unique hR h1).trans (tendsto_nhds_unique h2 hL))

/-! ### Example 3.1 (`Gradient.tex`, lines 370–451) -/

/-- **Example 3.1** (`Gradient.tex`, lines 371–374):
$\tilde{h}(x, y) = [-|x| + y^2, |x| + y^2]$. -/
noncomputable def example3_1_fun (p : Fin 2 → ℝ) : NonemptyInterval ℝ :=
  ⟨(-|p 0| + (p 1) ^ 2, |p 0| + (p 1) ^ 2), by linarith [abs_nonneg (p 0)]⟩

/-- Verification of **Example 3.1** (`Gradient.tex`, lines 370–451):
the one-sided endpoint partial derivatives at $(0, 0)$ are $(-1, 1)$ and $(1, -1)$, so neither
ordinary partial derivative exists, whereas
$\frac{\partial \tilde{h}}{\partial x}(0, 0) = [-1, 1]$ by Theorem 3.1(i). -/
theorem example3_1_hasGHPartialDerivAt :
    HasRightPartialDerivAt (fun p => (example3_1_fun p).fst) 0 (-1) 0 ∧
      HasLeftPartialDerivAt (fun p => (example3_1_fun p).fst) 0 1 0 ∧
      HasRightPartialDerivAt (fun p => (example3_1_fun p).snd) 0 1 0 ∧
      HasLeftPartialDerivAt (fun p => (example3_1_fun p).snd) 0 (-1) 0 ∧
      HasGHPartialDerivAt example3_1_fun 0 ⟨(-1, 1), by norm_num⟩ 0 ∧
      (¬∃ d, HasPartialDerivAt (fun p => (example3_1_fun p).fst) 0 d 0) ∧
      (¬∃ d, HasPartialDerivAt (fun p => (example3_1_fun p).snd) 0 d 0) := by
  have hLp : HasRightPartialDerivAt (fun p => (example3_1_fun p).fst) 0 (-1) 0 :=
    hasRightPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [diffQuot_def, example3_1_fun, abs_of_pos ht, neg_div, div_self (ne_of_gt ht)]
  have hLm : HasLeftPartialDerivAt (fun p => (example3_1_fun p).fst) 0 1 0 :=
    hasLeftPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp [diffQuot_def, example3_1_fun, abs_of_neg ht, div_self (ne_of_lt ht)]
  have hUp : HasRightPartialDerivAt (fun p => (example3_1_fun p).snd) 0 1 0 :=
    hasRightPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [diffQuot_def, example3_1_fun, abs_of_pos ht, div_self (ne_of_gt ht)]
  have hUm : HasLeftPartialDerivAt (fun p => (example3_1_fun p).snd) 0 (-1) 0 :=
    hasLeftPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp [diffQuot_def, example3_1_fun, abs_of_neg ht, neg_div, div_self (ne_of_lt ht)]
  refine ⟨hLp, hLm, hUp, hUm, ?_,
    not_hasPartialDerivAt_of_right_ne_left (by norm_num) hLp hLm,
    not_hasPartialDerivAt_of_right_ne_left (by norm_num) hUp hUm⟩
  rw [hasGHPartialDerivAt_iff example3_1_fun 0]; left
  refine ⟨-1, 1, 1, -1, hLp, hUp, hLm, hUm, ?_, ?_⟩ <;> ext <;> simp

/-! ### Example 3.2 (`Gradient.tex`, lines 462–535) -/

/-- **Example 3.2** (`Gradient.tex`, lines 464–466):
$\tilde{h}(x, y) = [|x| + \sin x + y^2, |x| + \sin x + (x - 4)^2 + y^2]$. -/
noncomputable def example3_2_fun (p : Fin 2 → ℝ) : NonemptyInterval ℝ :=
  ⟨(|p 0| + Real.sin (p 0) + (p 1) ^ 2,
    |p 0| + Real.sin (p 0) + (p 0 - 4) ^ 2 + (p 1) ^ 2),
   by linarith [sq_nonneg (p 0 - 4)]⟩

/-- Verification of **Example 3.2** (`Gradient.tex`, lines 462–535):
at $(0, 0)$, the one-sided endpoint partial derivatives are $(2, 0)$ and $(-6, -8)$, yielding
$[-6, 2] \ne [-8, 0]$, so $\frac{\partial \tilde{h}}{\partial x}(0, 0)$ does not exist. -/
theorem example3_2_not_hasGHPartialDerivAt :
    HasRightPartialDerivAt (fun p => (example3_2_fun p).fst) 0 2 0 ∧
      HasLeftPartialDerivAt (fun p => (example3_2_fun p).fst) 0 0 0 ∧
      HasRightPartialDerivAt (fun p => (example3_2_fun p).snd) 0 (-6) 0 ∧
      HasLeftPartialDerivAt (fun p => (example3_2_fun p).snd) 0 (-8) 0 ∧
      ¬∃ L, HasGHPartialDerivAt example3_2_fun 0 L 0 := by
  have hsin : Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [Real.cos_zero] at hs
    exact hs.congr' (Eventually.mono self_mem_nhdsWithin fun t _ => by simp [div_eq_inv_mul])
  have h2R : Tendsto (fun t : ℝ => 1 + Real.sin t / t) (𝓝[>] 0) (𝓝 2) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add
      (hsin.mono_left (nhdsWithin_mono (s := Ioi 0) 0 fun t ht => ne_of_gt ht)) using 1; norm_num
  have h0L : Tendsto (fun t : ℝ => -1 + Real.sin t / t) (𝓝[<] 0) (𝓝 0) := by
    convert (tendsto_const_nhds (x := (-1 : ℝ))).add
      (hsin.mono_left (nhdsWithin_mono (s := Iio 0) 0 fun t ht => ne_of_lt ht)) using 1; norm_num
  have hLp : HasRightPartialDerivAt (fun p => (example3_2_fun p).fst) 0 2 0 := by
    rw [HasRightPartialDerivAt_def, HasRightDerivAt_def]
    refine h2R.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [diffQuot_def, example3_2_fun, abs_of_pos ht, add_div, div_self (ne_of_gt ht)]
  have hLm : HasLeftPartialDerivAt (fun p => (example3_2_fun p).fst) 0 0 0 := by
    rw [HasLeftPartialDerivAt_def, HasLeftDerivAt_def]
    refine h0L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have hdiv : -t / t = -1 := by rw [neg_div, div_self (ne_of_lt ht)]
    simp [diffQuot_def, example3_2_fun, abs_of_neg ht, add_div, hdiv]
  have hsnd : ∀ {t : ℝ}, t ≠ 0 →
      diffQuot (fun ζ => (example3_2_fun (Function.update 0 0 ζ)).snd) 0 t =
        (|t| + Real.sin t) / t + (1 * t + (-8)) := fun {t} hne => by
    simp only [diffQuot_def, example3_2_fun, Function.update_self, Pi.zero_apply, zero_add,
      abs_zero, Real.sin_zero, zero_sub, even_two, Even.neg_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Function.update_of_ne
      (show (1 : Fin 2) ≠ 0 by decide)]
    field_simp; ring
  have hUp : HasRightPartialDerivAt (fun p => (example3_2_fun p).snd) 0 (-6) 0 := by
    rw [HasRightPartialDerivAt_def, HasRightDerivAt_def]
    have hsum : Tendsto (fun t : ℝ => (1 : ℝ) + Real.sin t / t + (1 * t + (-8)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-6 : ℝ)) := by
      convert h2R.add (tendsto_linear_add_nhdsWithin 1 (-8) (Ioi 0)) using 1
      norm_num
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Pi.zero_apply, hsnd (ne_of_gt ht), abs_of_pos ht, add_div, div_self (ne_of_gt ht)]
  have hUm : HasLeftPartialDerivAt (fun p => (example3_2_fun p).snd) 0 (-8) 0 := by
    rw [HasLeftPartialDerivAt_def, HasLeftDerivAt_def]
    have hsum : Tendsto (fun t : ℝ => (-1 : ℝ) + Real.sin t / t + (1 * t + (-8)))
        (𝓝[<] (0 : ℝ)) (𝓝 (-8 : ℝ)) := by
      convert h0L.add (tendsto_linear_add_nhdsWithin 1 (-8) (Iio 0)) using 1
      norm_num
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [Pi.zero_apply, hsnd (ne_of_lt ht), abs_of_neg ht, add_div, neg_div, div_self (ne_of_lt ht)]
  refine ⟨hLp, hLm, hUp, hUm, ?_⟩
  rintro ⟨L, hL⟩
  rw [hasGHPartialDerivAt_iff_coordSlice, hasGHDerivAt_iff_right_and_left,
    hasRightGHDerivAt_iff_min_max, hasLeftGHDerivAt_iff_min_max] at hL
  simp only [coordSlice_def] at hL
  rw [HasRightPartialDerivAt_def, HasRightDerivAt_def] at hLp hUp
  rw [HasLeftPartialDerivAt_def, HasLeftDerivAt_def] at hLm hUm
  have h1 := tendsto_nhds_unique hL.1.1 (hLp.min hUp)
  have h2 := tendsto_nhds_unique hL.2.1 (hLm.min hUm)
  norm_num [min_def] at h1 h2; linarith

/-! ### Example 3.3 (`\label{example 3.2}`, `Gradient.tex`, lines 536–652) -/

/-- **Example 3.3** (`\label{example 3.2}`, `Gradient.tex`, lines 536–652):
piecewise interval-valued function whose right partial derivatives at $(0, 0)$ exist and whose
endpoint difference quotients are left complementary at $0$ with bounds $\{1, 2\}$. -/
noncomputable def example3_3_fun (p : Fin 2 → ℝ) : NonemptyInterval ℝ :=
  if hx_pos : 0 < p 0 then
    ⟨(p 0, 2 * p 0 + 1 + |p 1|), by linarith [abs_nonneg (p 1)]⟩
  else if hx_zero : p 0 = 0 then
    ⟨(0, 1 + |p 1|), by linarith [abs_nonneg (p 1)]⟩
  else
    @ite _ (p 0 ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _)
      ⟨(p 0, (p 0) ^ 2 + 2 * p 0 + 1), by nlinarith [sq_nonneg (p 0 + 1 / 2)]⟩
      ⟨(2 * p 0, (p 0) ^ 2 + p 0 + 1), by nlinarith [sq_nonneg (p 0 - 1 / 2)]⟩

/-- Verification of **Example 3.3** (`\label{example 3.2}`, `Gradient.tex`, lines 536–652):
the right partial derivatives at $(0, 0)$ are $(1, 2)$, the endpoint difference quotients are
left complementary at $0$ with bounds $\{1, 2\}$, and
$\frac{\partial \tilde{h}}{\partial x}(0, 0) = [1, 2]$ by Theorem 3.1(ii). -/
theorem example3_3_hasGHPartialDerivAt :
    HasRightPartialDerivAt (fun p => (example3_3_fun p).fst) 0 1 0 ∧
      HasRightPartialDerivAt (fun p => (example3_3_fun p).snd) 0 2 0 ∧
      IsLeftComplementary
        (diffQuot (fun ζ => (coordSlice example3_3_fun 0 0 ζ).fst) 0)
        (diffQuot (fun ζ => (coordSlice example3_3_fun 0 0 ζ).snd) 0) 0 1 2 ∧
      HasGHPartialDerivAt example3_3_fun 0 ⟨(1, 2), by norm_num⟩ 0 := by
  have hRp : HasRightPartialDerivAt (fun p => (example3_3_fun p).fst) 0 1 0 :=
    hasRightPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [diffQuot_def, example3_3_fun, ht, div_self (ne_of_gt ht)]
  have hUp : HasRightPartialDerivAt (fun p => (example3_3_fun p).snd) 0 2 0 :=
    hasRightPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [diffQuot_def, example3_3_fun, ht, mul_div_cancel_right₀ _ (ne_of_gt ht)]
  have hcomp : IsLeftComplementary
      (diffQuot (fun ζ => (coordSlice example3_3_fun 0 0 ζ).fst) 0)
      (diffQuot (fun ζ => (coordSlice example3_3_fun 0 0 ζ).snd) 0) 0 1 2 :=
    isLeftComplementary_of_rat_osc (coordSlice example3_3_fun 0 0) 1
      (by simp [coordSlice_def, example3_3_fun])
      (by simp [coordSlice_def, example3_3_fun]) <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have hnpos : ¬0 < t := not_lt.mpr ht.le
      have hne : t ≠ 0 := ne_of_lt ht
      exact ⟨fun hq => by simp [coordSlice_def, example3_3_fun, hnpos, hne, hq],
        fun hq => by simp [coordSlice_def, example3_3_fun, hnpos, hne, hq]⟩
  refine ⟨hRp, hUp, hcomp, ?_⟩
  rw [hasGHPartialDerivAt_iff example3_3_fun 0]; right; left
  refine ⟨1, 2, 1, 2, hRp, hUp, hcomp, ?_, rfl, rfl⟩; ext <;> norm_num

/-! ### Example 3.4 (`Gradient.tex`, lines 653–782) -/

/-- **Example 3.4** (`Gradient.tex`, lines 653–782):
piecewise interval-valued function with $C_{L(0)}(\gamma_{\tilde{h}^L}) =
C_{L(0)}(\gamma_{\tilde{h}^U}) = \{1, 2\}$, which fails left complementarity at $0$ and therefore
has no gH-partial derivative w.r.t. $x$ at $(0, 0)$. -/
noncomputable def example3_4_fun (p : Fin 2 → ℝ) : NonemptyInterval ℝ :=
  if hx_pos : 0 < p 0 then
    ⟨(p 0, 2 * p 0 + |p 1|), by linarith [abs_nonneg (p 1)]⟩
  else if hx_zero : p 0 = 0 then
    ⟨(0, |p 1|), abs_nonneg (p 1)⟩
  else
    @ite _ (p 0 ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _)
      ⟨(p 0, p 0 + |p 1|), by linarith [abs_nonneg (p 1)]⟩
      ⟨(2 * p 0, 2 * p 0 + |p 1|), by linarith [abs_nonneg (p 1)]⟩

/-- Verification of **Example 3.4** (`Gradient.tex`, lines 653–782):
the right partial derivatives at $(0, 0)$ are $(1, 2)$ and both left cluster sets equal
$\{1, 2\}$, yet $\gamma_{\tilde{h}^L}$ and $\gamma_{\tilde{h}^U}$ are not left complementary at
$0$ and $\frac{\partial \tilde{h}}{\partial x}(0, 0)$ does not exist. -/
theorem example3_4_not_hasGHPartialDerivAt :
    HasRightPartialDerivAt (fun p => (example3_4_fun p).fst) 0 1 0 ∧
      HasRightPartialDerivAt (fun p => (example3_4_fun p).snd) 0 2 0 ∧
      leftClusterSet (diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).fst) 0) 0 = {1, 2} ∧
      leftClusterSet (diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).snd) 0) 0 = {1, 2} ∧
      ¬IsLeftComplementary
        (diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).fst) 0)
        (diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).snd) 0) 0 1 2 ∧
      ¬∃ L, HasGHPartialDerivAt example3_4_fun 0 L 0 := by
  have hRp : HasRightPartialDerivAt (fun p => (example3_4_fun p).fst) 0 1 0 :=
    hasRightPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [diffQuot_def, example3_4_fun, ht, div_self (ne_of_gt ht)]
  have hUp : HasRightPartialDerivAt (fun p => (example3_4_fun p).snd) 0 2 0 :=
    hasRightPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [diffQuot_def, example3_4_fun, ht, mul_div_cancel_right₀ _ (ne_of_gt ht)]
  have hcongr : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).fst) 0 (0 + t) =
        @ite _ (t ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) (1 : ℝ) 2 ∧
      diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).snd) 0 (0 + t) =
        @ite _ (t ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) (1 : ℝ) 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have hnpos : ¬0 < t := not_lt.mpr ht.le
    have hne : t ≠ 0 := ne_of_lt ht
    rw [zero_add]
    by_cases hq : t ∈ Set.range ((↑) : ℚ → ℝ)
    · rw [ite_eq_left hq]
      constructor <;> simp [diffQuot_def, coordSlice_def, example3_4_fun, hnpos, hne, hq]
    · rw [ite_eq_right hq]
      constructor <;> simp [diffQuot_def, coordSlice_def, example3_4_fun, hnpos, hne, hq]
  have hbase := @clusterSet_rat_osc (𝓝[<] (0 : ℝ)) (fun t => t ∈ Set.range ((↑) : ℚ → ℝ))
    (fun t => Classical.propDecidable _) (fun _ => (1 : ℝ)) (fun _ => 2) 1 2
    tendsto_const_nhds tendsto_const_nhds frequently_rat_Iio frequently_irrat_Iio
  have hcl : ∀ u : ℝ → ℝ, u =ᶠ[𝓝[<] 0]
      (fun t => @ite _ (t ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) (1 : ℝ) 2) →
      {y | MapClusterPt y (𝓝[<] 0) u} = {1, 2} := fun u hu => by
    ext y; rw [mem_ofPred_eq, hu.mapClusterPt_iff]; exact Set.ext_iff.mp hbase y
  have hno_lim : ∀ c : ℝ,
      ¬Tendsto (fun t => min
          (diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).fst) 0 (0 + t))
          (diffQuot (fun ζ => (coordSlice example3_4_fun 0 0 ζ).snd) 0 (0 + t)))
        (𝓝[<] 0) (𝓝 c) :=
    @not_tendsto_of_osc (𝓝[<] (0 : ℝ)) (fun t => t ∈ Set.range ((↑) : ℚ → ℝ))
      (fun t => Classical.propDecidable _) _ 1 2 (by norm_num)
      (hcongr.mono fun t ⟨hf, hg⟩ => by simp only [zero_add] at hf hg; simp [hf, hg])
      frequently_rat_Iio frequently_irrat_Iio
  refine ⟨hRp, hUp,
    by rw [leftClusterSet_def]; exact hcl _ (hcongr.mono fun t h => h.1),
    by rw [leftClusterSet_def]; exact hcl _ (hcongr.mono fun t h => h.2),
    fun hcomp => hno_lim 1 ((IsLeftComplementary_def _ _ _ _ _).mp hcomp).2.2.2.1, ?_⟩
  rintro ⟨L, hL⟩
  rw [hasGHPartialDerivAt_iff_coordSlice, hasGHDerivAt_iff_right_and_left,
    hasLeftGHDerivAt_iff_min_max] at hL
  exact hno_lim L.fst (by simpa using hL.2.1)

/-! ### Example 3.5 (`Gradient.tex`, lines 783–817, with open-domain repair) -/

/-- Raw lower endpoint formula $\tilde{h}^L(x, y)$ from Example 3.5 (`Gradient.tex`,
lines 799–805). -/
noncomputable def example3_5_rawL (p : Fin 2 → ℝ) : ℝ :=
  if p 0 < 0 then p 0
  else if p 0 = 0 then 0
  else @ite _ (p 0 ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _) (p 0) (2 * p 0)

/-- Raw upper endpoint formula $\tilde{h}^U(x, y)$ from Example 3.5 (`Gradient.tex`,
lines 807–813). -/
noncomputable def example3_5_rawU (p : Fin 2 → ℝ) : ℝ :=
  if p 0 < 0 then 2 * p 0 + 1 + |p 1|
  else if p 0 = 0 then 1 + |p 1|
  else @ite _ (p 0 ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _)
    ((p 0) ^ 2 + 2 * p 0 + 1) ((p 0) ^ 2 + p 0 + 1)

/-- Counterexample witness for **Example 3.5** (`Gradient.tex`, lines 783–815):
the raw formulas fail $\tilde{h}^L(x, y) \le \tilde{h}^U(x, y)$ on $\mathbb{R}^2$, e.g., at
$(-2, 0)$ where $\tilde{h}^U(-2, 0) = -3 < -2 = \tilde{h}^L(-2, 0)$. -/
theorem example3_5_raw_not_valid_on_R2 :
    ∃ p : Fin 2 → ℝ, example3_5_rawU p < example3_5_rawL p :=
  ⟨![-2, 0], by simp [example3_5_rawL, example3_5_rawU]; norm_num⟩

/-- Sharp open domain $\mathcal{S} = \{(x, y) \in \mathbb{R}^2 : -1 - |y| < x\}$ on which the
interval formula of Example 3.5 is well-defined. -/
def example3_5_domain : Set (Fin 2 → ℝ) :=
  {p | -1 - |p 1| < p 0}

/-- The domain $\mathcal{S} = \{(x, y) \in \mathbb{R}^2 : -1 - |y| < x\}$ is open in
$\mathbb{R}^2$. -/
theorem example3_5_domain_isOpen : IsOpen example3_5_domain :=
  isOpen_lt (continuous_const.sub (continuous_abs.comp (continuous_apply 1))) (continuous_apply 0)

/-- The point $(0, 0)$ belongs to `example3_5_domain`. -/
theorem zero_mem_example3_5_domain : (0 : Fin 2 → ℝ) ∈ example3_5_domain := by
  simp [example3_5_domain]

/-- On `example3_5_domain`, the raw endpoint formulas satisfy
$\tilde{h}^L(x, y) \le \tilde{h}^U(x, y)$. -/
theorem example3_5_rawL_le_rawU_on_domain {p : Fin 2 → ℝ} (hp : p ∈ example3_5_domain) :
    example3_5_rawL p ≤ example3_5_rawU p := by
  classical
  rw [example3_5_domain, mem_ofPred_eq] at hp
  rcases lt_trichotomy (p 0) 0 with hneg | hzero | hpos
  · simp only [example3_5_rawL, example3_5_rawU, ite_eq_left hneg]; linarith
  · simp only [example3_5_rawL, example3_5_rawU, hzero, lt_self_iff_false, ↓reduceIte]
    linarith [abs_nonneg (p 1)]
  · have hnneg : ¬p 0 < 0 := not_lt.mpr hpos.le
    have hne : p 0 ≠ 0 := ne_of_gt hpos
    simp only [example3_5_rawL, example3_5_rawU, hnneg, ↓reduceIte, hne]
    split_ifs <;> [nlinarith [sq_nonneg (p 0 + 1 / 2)]; nlinarith [sq_nonneg (p 0 - 1 / 2)]]

/-- **Example 3.5** (`Gradient.tex`, lines 783–817):
interval-valued function agreeing with $[\tilde{h}^L(x, y), \tilde{h}^U(x, y)]$ on the sharp open
domain $\mathcal{S} = \{(x, y) \in \mathbb{R}^2 : -1 - |y| < x\}$. -/
noncomputable def example3_5_fun (p : Fin 2 → ℝ) : NonemptyInterval ℝ :=
  @dite _ (example3_5_rawL p ≤ example3_5_rawU p) (Classical.propDecidable _)
    (fun h => ⟨(example3_5_rawL p, example3_5_rawU p), h⟩)
    (fun _ => 0)

/-- On `example3_5_domain`, `example3_5_fun` has exact endpoints `example3_5_rawL` and
`example3_5_rawU`. -/
theorem example3_5_fun_eq_raw_on_domain {p : Fin 2 → ℝ} (hp : p ∈ example3_5_domain) :
    (example3_5_fun p).fst = example3_5_rawL p ∧
      (example3_5_fun p).snd = example3_5_rawU p := by
  rw [example3_5_fun, dite_eq_left (example3_5_rawL_le_rawU_on_domain hp)]; exact ⟨rfl, rfl⟩

private lemma example3_5_update_mem {t : ℝ} (ht : -1 < t) :
    Function.update (0 : Fin 2 → ℝ) 0 t ∈ example3_5_domain := by
  simp [example3_5_domain, ht]

/-- Verification of **Example 3.5** (`Gradient.tex`, lines 783–817):
the left partial derivatives at $(0, 0)$ are $(1, 2)$, the endpoint difference quotients are
right complementary at $0$ with bounds $\{1, 2\}$, and
$\frac{\partial \tilde{h}}{\partial x}(0, 0) = [1, 2]$ both within `example3_5_domain` and
unrestrictedly by Theorem 3.1(iii). -/
theorem example3_5_hasGHPartialDerivAt :
    HasLeftPartialDerivAt (fun p => (example3_5_fun p).fst) 0 1 0 ∧
      HasLeftPartialDerivAt (fun p => (example3_5_fun p).snd) 0 2 0 ∧
      IsRightComplementary
        (diffQuot (fun ζ => (coordSlice example3_5_fun 0 0 ζ).fst) 0)
        (diffQuot (fun ζ => (coordSlice example3_5_fun 0 0 ζ).snd) 0) 0 1 2 ∧
      HasGHPartialDerivWithinAt example3_5_fun example3_5_domain 0 ⟨(1, 2), by norm_num⟩ 0 ∧
      HasGHPartialDerivAt example3_5_fun 0 ⟨(1, 2), by norm_num⟩ 0 := by
  have h0 := example3_5_fun_eq_raw_on_domain zero_mem_example3_5_domain
  have h0L : (example3_5_fun 0).fst = 0 := by simpa [example3_5_rawL] using h0.1
  have h0U : (example3_5_fun 0).snd = 1 := by simpa [example3_5_rawU] using h0.2
  have hgt : Ioi (-1 : ℝ) ∈ 𝓝[<] (0 : ℝ) := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have hLm : HasLeftPartialDerivAt (fun p => (example3_5_fun p).fst) 0 1 0 :=
    hasLeftPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin, hgt] with t (ht0 : t < 0) (ht1 : -1 < t)
      have ht := (example3_5_fun_eq_raw_on_domain (example3_5_update_mem ht1)).1
      simp [diffQuot_def, h0L, ht, example3_5_rawL, ht0, div_self (ne_of_lt ht0)]
  have hUm : HasLeftPartialDerivAt (fun p => (example3_5_fun p).snd) 0 2 0 :=
    hasLeftPartialDerivAt_of_eventually <| by
      filter_upwards [self_mem_nhdsWithin, hgt] with t (ht0 : t < 0) (ht1 : -1 < t)
      have ht := (example3_5_fun_eq_raw_on_domain (example3_5_update_mem ht1)).2
      simp [diffQuot_def, h0U, ht, example3_5_rawU, ht0, mul_div_cancel_right₀ _ (ne_of_lt ht0)]
  have hcomp : IsRightComplementary
      (diffQuot (fun ζ => (coordSlice example3_5_fun 0 0 ζ).fst) 0)
      (diffQuot (fun ζ => (coordSlice example3_5_fun 0 0 ζ).snd) 0) 0 1 2 :=
    isRightComplementary_of_rat_osc (coordSlice example3_5_fun 0 0) 1
      (by simpa [coordSlice_def] using h0L) (by simpa [coordSlice_def] using h0U) <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hnneg : ¬t < 0 := not_lt.mpr ht.le
      have hne : t ≠ 0 := ne_of_gt ht
      obtain ⟨htL, htU⟩ := example3_5_fun_eq_raw_on_domain (example3_5_update_mem (by linarith))
      exact ⟨fun hq => by
          simp [coordSlice_def, htL, htU, example3_5_rawL, example3_5_rawU, hnneg, hne, hq],
        fun hq => by
          simp [coordSlice_def, htL, htU, example3_5_rawL, example3_5_rawU, hnneg, hne, hq]⟩
  have hGH : HasGHPartialDerivAt example3_5_fun 0 ⟨(1, 2), by norm_num⟩ 0 := by
    rw [hasGHPartialDerivAt_iff example3_5_fun 0]; right; right; left
    refine ⟨1, 2, 1, 2, hLm, hUm, hcomp, ?_, rfl, rfl⟩; ext <;> norm_num
  exact ⟨hLm, hUm, hcomp,
    (hasGHPartialDerivWithinAt_iff_hasGHPartialDerivAt
      example3_5_domain_isOpen zero_mem_example3_5_domain example3_5_fun 0 _).mpr hGH, hGH⟩

/-! ### Example 3.6 (`Gradient.tex`, lines 818–855) -/

/-- **Example 3.6** (`Gradient.tex`, lines 818–855):
interval-valued function whose endpoint difference quotients are both left and right
complementary at $0$ with bounds $\{1, 2\}$. -/
noncomputable def example3_6_fun (p : Fin 2 → ℝ) : NonemptyInterval ℝ :=
  if hx_pos : 0 < p 0 then
    @ite _ (p 0 ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _)
      ⟨(p 0, 2 * (p 0) ^ 2 + 2 * p 0 + 1 + |p 1|),
        by nlinarith [sq_nonneg (p 0), abs_nonneg (p 1)]⟩
      ⟨(2 * p 0, 2 * (p 0) ^ 2 + p 0 + 1 + |p 1|),
        by nlinarith [sq_nonneg (p 0 - 1 / 4), abs_nonneg (p 1)]⟩
  else if hx_zero : p 0 = 0 then
    ⟨(0, 1 + |p 1|), by linarith [abs_nonneg (p 1)]⟩
  else
    @ite _ (p 0 ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _)
      ⟨(p 0, (p 0) ^ 2 + 2 * p 0 + 1), by nlinarith [sq_nonneg (p 0 + 1 / 2)]⟩
      ⟨(2 * p 0, (p 0) ^ 2 + p 0 + 1), by nlinarith [sq_nonneg (p 0 - 1 / 2)]⟩

/-- Verification of **Example 3.6** (`Gradient.tex`, lines 818–855):
the endpoint difference quotients are both right and left complementary at $0$ with bounds
$\{1, 2\}$, and $\frac{\partial \tilde{h}}{\partial x}(0, 0) = [1, 2]$ by Theorem 3.1(iv). -/
theorem example3_6_hasGHPartialDerivAt :
    IsRightComplementary
        (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).fst) 0)
        (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).snd) 0) 0 1 2 ∧
      IsLeftComplementary
        (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).fst) 0)
        (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).snd) 0) 0 1 2 ∧
      HasGHPartialDerivAt example3_6_fun 0 ⟨(1, 2), by norm_num⟩ 0 := by
  have hcompR : IsRightComplementary
      (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).fst) 0)
      (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).snd) 0) 0 1 2 :=
    isRightComplementary_of_rat_osc (coordSlice example3_6_fun 0 0) 2
      (by simp [coordSlice_def, example3_6_fun])
      (by simp [coordSlice_def, example3_6_fun]) <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ⟨fun hq => by simp [coordSlice_def, example3_6_fun, ht, hq],
        fun hq => by simp [coordSlice_def, example3_6_fun, ht, hq]⟩
  have hcompL : IsLeftComplementary
      (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).fst) 0)
      (diffQuot (fun ζ => (coordSlice example3_6_fun 0 0 ζ).snd) 0) 0 1 2 :=
    isLeftComplementary_of_rat_osc (coordSlice example3_6_fun 0 0) 1
      (by simp [coordSlice_def, example3_6_fun])
      (by simp [coordSlice_def, example3_6_fun]) <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have hnpos : ¬0 < t := not_lt.mpr ht.le
      have hne : t ≠ 0 := ne_of_lt ht
      exact ⟨fun hq => by simp [coordSlice_def, example3_6_fun, hnpos, hne, hq],
        fun hq => by simp [coordSlice_def, example3_6_fun, hnpos, hne, hq]⟩
  refine ⟨hcompR, hcompL, ?_⟩
  rw [hasGHPartialDerivAt_iff example3_6_fun 0]; right; right; right
  exact ⟨1, 2, hcompR, hcompL, rfl, rfl⟩

end Papers.arxiv_2509_07565
