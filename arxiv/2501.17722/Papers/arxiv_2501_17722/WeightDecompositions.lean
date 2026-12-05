module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.LFunctionals

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Piecewise-Monotone Weight Decompositions and Reduction to Two Pieces

Piecewise-monotone difference decompositions of $L$-functional weights on $(0, 1)$ with endpoint
domination bounds at $0^+$ and $1^-$, reduction from arbitrary $K \ge 1$ (and $K \ge 3$) to
$K = 2$, irreducibility of $K = 2$ to $K = 1$ for the logistic location weight, and explicit
decompositions for $(1 - u)^\beta$ ($\beta \in \mathbb{R}$) and standard statistical weights.

## Main declarations

* `Papers.«arxiv-2501.17722».WeightDecomp`, `Papers.«arxiv-2501.17722».HasWeightDecomp`,
  `Papers.«arxiv-2501.17722».WeightDecomp.eq_sub_of_mem`.
* `Papers.«arxiv-2501.17722».HasWeightDecomp.reduce_two_of_three_le`,
  `Papers.«arxiv-2501.17722».HasWeightDecomp.reduce_two`.
* `Papers.«arxiv-2501.17722».hasWeightDecomp_logisticLocWeight_direct`,
  `Papers.«arxiv-2501.17722».hasWeightDecomp_logisticLocWeight_poly`,
  `Papers.«arxiv-2501.17722».not_hasWeightDecomp_logisticLocWeight_one`.
* `Papers.«arxiv-2501.17722».hasWeightDecomp_one_sub_rpow`,
  `Papers.«arxiv-2501.17722».hasWeightDecomp_normalScaleWeight`,
  `Papers.«arxiv-2501.17722».hasWeightDecomp_giniMeanDiffWeight`,
  `Papers.«arxiv-2501.17722».hasWeightDecomp_tailGiniWeight`,
  `Papers.«arxiv-2501.17722».hasWeightDecomp_giniShortfallWeight`.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`, Section 9 and Appendix A.5):
* Condition `(C_w)` (`\label{cond-w-diff}`, `\eqref{ccc-1a}`, `\eqref{ccc-1b}`, `\eqref{ccc-1}`):
  `WeightDecomp`, `HasWeightDecomp`.
* Theorem 9.2 (`\label{min-k}`, `\eqref{ccc-abc}`) and Appendix A.5 (`\label{min-w}`):
  `HasWeightDecomp.reduce_two_of_three_le`, `HasWeightDecomp.reduce_two`.
* Example 9.7 (`\label{example-28}`, `\eqref{decomp-w}`, line 2101):
  `hasWeightDecomp_logisticLocWeight_direct`, `hasWeightDecomp_logisticLocWeight_poly`,
  `not_hasWeightDecomp_logisticLocWeight_one`.
* Example 9.8 (`\label{ex-31}`): `hasWeightDecomp_one_sub_rpow`.
* Examples 9.1, 9.3–9.5 (`\label{example-loc}`, `\label{example-gmd}`, `\label{example-tg}`,
  `\label{example-gs}`): `hasWeightDecomp_normalScaleWeight`, `hasWeightDecomp_giniMeanDiffWeight`,
  `hasWeightDecomp_tailGiniWeight`, `hasWeightDecomp_giniShortfallWeight`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### Piecewise-monotone weight decompositions on `(0, 1)` -/

/-- Explicit partition and monotone right-continuous difference decomposition of a weight function
`w : ℝ → ℝ` on `(0, 1)` into `K ≥ 1` subintervals `[a_{k-1}, a_k)` with endpoint domination at
`0⁺` and `1⁻`. -/
structure WeightDecomp (w : ℝ → ℝ) (K : ℕ) where
  /-- Positivity of the number of subintervals `K`. -/
  pos_K : 0 < K
  /-- Strictly increasing partition knots `0 = a₀ < a₁ < ⋯ < a_K = 1`. -/
  pts : Fin (K + 1) → ℝ
  /-- Strict monotonicity of the partition knots. -/
  strictMono_pts : StrictMono pts
  /-- Left endpoint `a₀ = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint `a_K = 1`. -/
  pts_last : pts (Fin.last K) = 1
  /-- First monotone component family `w_{1,k}` on `(0, 1)`. -/
  w1 : Fin K → ℝ → ℝ
  /-- Second monotone component family `w_{2,k}` on `(0, 1)`. -/
  w2 : Fin K → ℝ → ℝ
  /-- Non-decreasing monotonicity of each `w1 k` on `(0, 1)`. -/
  mono_w1 : ∀ k : Fin K, MonotoneOn (w1 k) (Set.Ioo 0 1)
  /-- Non-decreasing monotonicity of each `w2 k` on `(0, 1)`. -/
  mono_w2 : ∀ k : Fin K, MonotoneOn (w2 k) (Set.Ioo 0 1)
  /-- Right-continuity of each `w1 k` on `(0, 1)`. -/
  rc_w1 : ∀ k : Fin K, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt (w1 k) (Set.Ici t) t
  /-- Right-continuity of each `w2 k` on `(0, 1)`. -/
  rc_w2 : ∀ k : Fin K, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt (w2 k) (Set.Ici t) t
  /-- Left-endpoint domination bound at `0⁺`. -/
  bound_zero : ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ u in 𝓝[>] (0 : ℝ), max |w1 ⟨0, pos_K⟩ u| |w2 ⟨0, pos_K⟩ u| ≤ c * |w u|
  /-- Right-endpoint domination bound at `1⁻`. -/
  bound_last : ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ u in 𝓝[<] (1 : ℝ),
      max |w1 ⟨K - 1, Nat.sub_lt pos_K Nat.one_pos⟩ u|
        |w2 ⟨K - 1, Nat.sub_lt pos_K Nat.one_pos⟩ u| ≤ c * |w u|
  /-- Subinterval indicator-sum decomposition
  `w = ∑ k, 1_{[a_k, a_{k+1})} (w1 k - w2 k)` on `(0, 1)`. -/
  eq_sub : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
    w u = ∑ k : Fin K, (Set.Ico (pts k.castSucc) (pts k.succ)).indicator
      (fun t ↦ w1 k t - w2 k t) u

/-- Existence of a `K`-piece monotone right-continuous difference decomposition of `w` on
`(0, 1)` with endpoint domination at `0⁺` and `1⁻`. -/
def HasWeightDecomp (w : ℝ → ℝ) (K : ℕ) : Prop := Nonempty (WeightDecomp w K)

theorem hasWeightDecomp_def (w : ℝ → ℝ) (K : ℕ) :
    HasWeightDecomp w K = Nonempty (WeightDecomp w K) := (rfl)

private lemma disjoint_pts_Ico {K : ℕ} {pts : Fin (K + 1) → ℝ} (hmono : StrictMono pts)
    {j k : Fin K} (hjk : j ≠ k) {u : ℝ} (hk : u ∈ Set.Ico (pts k.castSucc) (pts k.succ)) :
    u ∉ Set.Ico (pts j.castSucc) (pts j.succ) := by
  intro hj
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact hj.2.not_ge ((hmono.monotone hle).trans hk.1)
  · have hle : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact hk.2.not_ge ((hmono.monotone hle).trans hj.1)

private lemma exists_mem_pts_Ico {K : ℕ} {pts : Fin (K + 1) → ℝ}
    (h0 : pts 0 = 0) (hlast : pts (Fin.last K) = 1) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : Fin K, u ∈ Set.Ico (pts k.castSucc) (pts k.succ) := by
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ pts i ≤ u
  have h0_mem : (0 : Fin (K + 1)) ∈ S := by
    simp [S, h0, hu.1.le]
  let m : Fin (K + 1) := S.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  have hm_le : pts m ≤ u := (Finset.mem_filter.mp hm_mem).2
  have hm_ne_last : m ≠ Fin.last K := fun heq ↦ by
    rw [heq, hlast] at hm_le; exact hu.2.not_ge hm_le
  have hm_lt : m.val < K :=
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) fun hv ↦ hm_ne_last (Fin.ext hv)
  let k : Fin K := ⟨m.val, hm_lt⟩
  have hcast : k.castSucc = m := Fin.ext rfl
  have hsucc_not : k.succ ∉ S := fun hs ↦ by
    have hle : k.succ ≤ m := Finset.le_max' S k.succ hs
    exact (Nat.lt_succ_self m.val).not_ge (Fin.le_iff_val_le_val.mp hle)
  refine ⟨k, ?_, ?_⟩
  · rw [hcast]; exact hm_le
  · by_contra! hge
    exact hsucc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)

/-- On each partition subinterval `Set.Ico (d.pts k.castSucc) (d.pts k.succ)` inside `(0, 1)`,
`w u` coincides with `d.w1 k u - d.w2 k u`. -/
theorem WeightDecomp.eq_sub_of_mem {w : ℝ → ℝ} {K : ℕ} (d : WeightDecomp w K) {k : Fin K}
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hk : u ∈ Set.Ico (d.pts k.castSucc) (d.pts k.succ)) :
    w u = d.w1 k u - d.w2 k u := by
  rw [d.eq_sub u hu, Finset.sum_eq_single k
    (fun j _ hjk ↦ Set.indicator_of_notMem (disjoint_pts_Ico d.strictMono_pts hjk hk) _)
    (fun habs ↦ absurd (Finset.mem_univ k) habs), Set.indicator_of_mem hk]

/-- Smart constructor building a `WeightDecomp w K` from subintervalwise difference identities on
`(0, 1)`. -/
def WeightDecomp.ofPieces {w : ℝ → ℝ} {K : ℕ} (pos_K : 0 < K) (pts : Fin (K + 1) → ℝ)
    (strictMono_pts : StrictMono pts) (pts_zero : pts 0 = 0) (pts_last : pts (Fin.last K) = 1)
    (w1 w2 : Fin K → ℝ → ℝ)
    (mono_w1 : ∀ k : Fin K, MonotoneOn (w1 k) (Set.Ioo 0 1))
    (mono_w2 : ∀ k : Fin K, MonotoneOn (w2 k) (Set.Ioo 0 1))
    (rc_w1 : ∀ k : Fin K, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt (w1 k) (Set.Ici t) t)
    (rc_w2 : ∀ k : Fin K, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt (w2 k) (Set.Ici t) t)
    (bound_zero : ∃ c : ℝ, 0 ≤ c ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), max |w1 ⟨0, pos_K⟩ u| |w2 ⟨0, pos_K⟩ u| ≤ c * |w u|)
    (bound_last : ∃ c : ℝ, 0 ≤ c ∧
      ∀ᶠ u in 𝓝[<] (1 : ℝ),
        max |w1 ⟨K - 1, Nat.sub_lt pos_K Nat.one_pos⟩ u|
          |w2 ⟨K - 1, Nat.sub_lt pos_K Nat.one_pos⟩ u| ≤ c * |w u|)
    (h_sub : ∀ (k : Fin K) {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
      u ∈ Set.Ico (pts k.castSucc) (pts k.succ) → w u = w1 k u - w2 k u) :
    WeightDecomp w K where
  pos_K := pos_K
  pts := pts
  strictMono_pts := strictMono_pts
  pts_zero := pts_zero
  pts_last := pts_last
  w1 := w1
  w2 := w2
  mono_w1 := mono_w1
  mono_w2 := mono_w2
  rc_w1 := rc_w1
  rc_w2 := rc_w2
  bound_zero := bound_zero
  bound_last := bound_last
  eq_sub := fun u hu ↦ by
    obtain ⟨k, hk⟩ := exists_mem_pts_Ico pts_zero pts_last hu
    rw [Finset.sum_eq_single k
      (fun j _ hjk ↦ Set.indicator_of_notMem (disjoint_pts_Ico strictMono_pts hjk hk) _)
      (fun habs ↦ absurd (Finset.mem_univ k) habs), Set.indicator_of_mem hk]
    exact h_sub k hu hk

/-! ### Reduction from `K ≥ 3` (and arbitrary `K ≥ 1`) to `K = 2` -/

private lemma monotoneOn_ite_lt_shift {a₁ C : ℝ} (ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1) {f₀ f₁ : ℝ → ℝ}
    (hf₀ : MonotoneOn f₀ (Set.Ioo 0 1)) (hf₁ : MonotoneOn f₁ (Set.Ioo 0 1))
    (hC : f₀ a₁ - f₁ a₁ ≤ C) :
    MonotoneOn (fun u ↦ if u < a₁ then f₀ u else f₁ u + C) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  by_cases hxa : x < a₁ <;> by_cases hya : y < a₁
  · simp only [hxa, hya, ↓reduceIte]; exact hf₀ hx hy hxy
  · simp only [hxa, hya, ↓reduceIte]
    have h1 : f₀ x ≤ f₀ a₁ := hf₀ hx ha₁ hxa.le
    have h2 : f₁ a₁ ≤ f₁ y := hf₁ ha₁ hy (not_lt.mp hya)
    linarith
  · exact absurd (hxy.trans_lt hya) hxa
  · simp only [hxa, hya, ↓reduceIte]; linarith [hf₁ hx hy hxy]

private lemma continuousWithinAt_ite_lt_shift {a₁ C : ℝ} {f₀ f₁ : ℝ → ℝ}
    (hf₀ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f₀ (Set.Ici t) t)
    (hf₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f₁ (Set.Ici t) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (fun u ↦ if u < a₁ then f₀ u else f₁ u + C) (Set.Ici t) t := by
  by_cases hta : t < a₁
  · have hev : (fun u ↦ if u < a₁ then f₀ u else f₁ u + C) =ᶠ[𝓝[≥] t] f₀ := by
      filter_upwards [Ico_mem_nhdsGE hta] with u hu; simp [hu.2]
    exact (hf₀ t ht).congr_of_eventuallyEq hev (by simp [hta])
  · exact ((hf₁ t ht).add (continuousWithinAt_const (b := C))).congr
      (fun u (hu : t ≤ u) ↦ by simp [not_lt.mpr ((not_lt.mp hta).trans hu)])
      (by simp [hta])

private noncomputable def WeightDecomp.mergeStep {w : ℝ → ℝ} {m : ℕ}
    (d : WeightDecomp w (m + 3)) : WeightDecomp w (m + 2) := by
  let i0 : Fin (m + 3) := ⟨0, by omega⟩
  let i1 : Fin (m + 3) := ⟨1, by omega⟩
  let p1 : Fin (m + 3 + 1) := (0 : Fin (m + 3)).succ
  let a₁ : ℝ := d.pts p1
  have ha₁ : a₁ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [← d.pts_zero]; exact d.strictMono_pts (Fin.succ_pos 0)
    · rw [← d.pts_last]; exact d.strictMono_pts (Fin.mk_lt_mk.mpr (by simp))
  let C : ℝ := max (d.w1 i0 a₁ - d.w1 i1 a₁) (d.w2 i0 a₁ - d.w2 i1 a₁)
  let pts' : Fin (m + 3) → ℝ := Fin.cases (d.pts 0) (fun i : Fin (m + 2) ↦ d.pts i.succ.succ)
  have hpts_mono : StrictMono pts' := by
    refine Fin.cases ?_ ?_
    · refine Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j _ ↦ ?_)
      simpa [pts'] using d.strictMono_pts (Fin.succ_pos j.succ)
    · intro i
      refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun j hij ↦ ?_)
      simp only [pts', Fin.cases_succ]
      exact d.strictMono_pts
        (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mp hij)))
  have hpts_last : pts' (Fin.last (m + 2)) = 1 := by
    have heq : Fin.last (m + 2) = (Fin.last (m + 1)).succ := Fin.ext (by simp)
    rw [heq]; simp only [pts', Fin.cases_succ]
    have heq2 : (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) := Fin.ext (by simp)
    rw [heq2, d.pts_last]
  let w1' : Fin (m + 2) → ℝ → ℝ :=
    Fin.cases (fun u ↦ if u < a₁ then d.w1 i0 u else d.w1 i1 u + C) (fun j ↦ d.w1 j.succ.succ)
  let w2' : Fin (m + 2) → ℝ → ℝ :=
    Fin.cases (fun u ↦ if u < a₁ then d.w2 i0 u else d.w2 i1 u + C) (fun j ↦ d.w2 j.succ.succ)
  refine WeightDecomp.ofPieces (by omega) pts' hpts_mono (by simp [pts', d.pts_zero]) hpts_last
    w1' w2'
    (Fin.cases (monotoneOn_ite_lt_shift ha₁ (d.mono_w1 i0) (d.mono_w1 i1) (le_max_left _ _))
      (fun j ↦ d.mono_w1 j.succ.succ))
    (Fin.cases (monotoneOn_ite_lt_shift ha₁ (d.mono_w2 i0) (d.mono_w2 i1) (le_max_right _ _))
      (fun j ↦ d.mono_w2 j.succ.succ))
    (Fin.cases (fun _ ht ↦ continuousWithinAt_ite_lt_shift (d.rc_w1 i0) (d.rc_w1 i1) ht)
      (fun j ↦ d.rc_w1 j.succ.succ))
    (Fin.cases (fun _ ht ↦ continuousWithinAt_ite_lt_shift (d.rc_w2 i0) (d.rc_w2 i1) ht)
      (fun j ↦ d.rc_w2 j.succ.succ))
    ?_ ?_ ?_
  · obtain ⟨c, hc, h_ev⟩ := d.bound_zero
    refine ⟨c, hc, ?_⟩
    filter_upwards [h_ev, Ioo_mem_nhdsGT ha₁.1] with u hu hu_oo
    have h0_eq : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0_eq]; simp only [w1', w2', Fin.cases_zero, hu_oo.2, ↓reduceIte]
    exact hu
  · obtain ⟨c, hc, h_ev⟩ := d.bound_last
    refine ⟨c, hc, ?_⟩
    have hlast_eq : (⟨(m + 2) - 1, by omega⟩ : Fin (m + 2)) = (Fin.last m).succ :=
      Fin.ext (by simp)
    have hlast_eq2 : (Fin.last m).succ.succ = (⟨(m + 3) - 1, by omega⟩ : Fin (m + 3)) :=
      Fin.ext (by simp)
    rw [hlast_eq]; simp only [w1', w2', Fin.cases_succ, hlast_eq2]
    exact h_ev
  · refine Fin.cases ?_ ?_
    · intro u hu hmem
      simp only [w1', w2', Fin.cases_zero]
      have h0_pts : pts' (0 : Fin (m + 2)).castSucc = d.pts i0.castSucc := by
        have : (0 : Fin (m + 2)).castSucc = 0 := Fin.ext rfl
        rw [this]; simp only [pts', Fin.cases_zero]; exact congrArg d.pts (Fin.ext (by simp [i0]))
      have h1_pts : pts' (0 : Fin (m + 2)).succ = d.pts i1.succ := by
        simp only [pts', Fin.cases_succ]; exact congrArg d.pts (Fin.ext (by simp [i1]))
      have hp1_i0 : d.pts i0.succ = a₁ := congrArg d.pts (Fin.ext (by simp [i0, p1]))
      have hp1_i1 : d.pts i1.castSucc = a₁ := congrArg d.pts (Fin.ext (by simp [i1, p1]))
      rw [h0_pts, h1_pts] at hmem
      by_cases hua : u < a₁
      · simp only [hua, ↓reduceIte]
        exact d.eq_sub_of_mem hu ⟨hmem.1, hp1_i0 ▸ hua⟩
      · simp only [hua, ↓reduceIte]
        have hi1 : u ∈ Set.Ico (d.pts i1.castSucc) (d.pts i1.succ) :=
          ⟨hp1_i1 ▸ not_lt.mp hua, hmem.2⟩
        linarith [d.eq_sub_of_mem hu hi1]
    · intro j u hu hmem
      simp only [w1', w2', Fin.cases_succ]
      have hc1 : pts' j.succ.castSucc = d.pts j.succ.succ.castSucc := by
        have : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
        rw [this]; simp only [pts', Fin.cases_succ]; congr 1
      have hc2 : pts' j.succ.succ = d.pts j.succ.succ.succ := rfl
      rw [hc1, hc2] at hmem
      exact d.eq_sub_of_mem hu hmem

private noncomputable def WeightDecomp.reduceThreeAdd {w : ℝ → ℝ} :
    ∀ m : ℕ, WeightDecomp w (m + 2) → WeightDecomp w 2
  | 0, d => d
  | m + 1, d => WeightDecomp.reduceThreeAdd m d.mergeStep

/-- If `w` admits a piecewise-monotone decomposition with `K ≥ 3` pieces, then `w` also admits a
decomposition with `K = 2` pieces. -/
theorem HasWeightDecomp.reduce_two_of_three_le {w : ℝ → ℝ} {K : ℕ} (hK : 3 ≤ K)
    (h : HasWeightDecomp w K) : HasWeightDecomp w 2 := by
  rcases h with ⟨d⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 3 := ⟨K - 3, by omega⟩
  exact ⟨WeightDecomp.reduceThreeAdd (m + 1) d⟩

private def ptsTwo (a : ℝ) : Fin 3 → ℝ := ![0, a, 1]

private lemma strictMono_ptsTwo {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (ptsTwo a) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [ptsTwo] at hij ⊢ <;> linarith [ha.1, ha.2]

private noncomputable def WeightDecomp.splitOne {w : ℝ → ℝ} (d : WeightDecomp w 1) :
    WeightDecomp w 2 := by
  let i0 : Fin 1 := ⟨0, d.pos_K⟩
  have h_ico : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ Set.Ico (d.pts i0.castSucc) (d.pts i0.succ) := by
    intro u hu
    have hc : i0.castSucc = 0 := rfl
    have hs : i0.succ = Fin.last 1 := rfl
    rw [hc, hs, d.pts_zero, d.pts_last]; exact ⟨hu.1.le, hu.2⟩
  exact WeightDecomp.ofPieces Nat.zero_lt_two (ptsTwo (1 / 2))
    (strictMono_ptsTwo ⟨by norm_num, by norm_num⟩) (by simp [ptsTwo]) (by simp [ptsTwo])
    (fun _ ↦ d.w1 i0) (fun _ ↦ d.w2 i0)
    (fun _ ↦ d.mono_w1 i0) (fun _ ↦ d.mono_w2 i0)
    (fun _ ↦ d.rc_w1 i0) (fun _ ↦ d.rc_w2 i0)
    d.bound_zero d.bound_last
    (fun _ _ hu _ ↦ d.eq_sub_of_mem hu (h_ico _ hu))

/-- Every weight `w` satisfying `HasWeightDecomp w K` (for any `K`) also satisfies
`HasWeightDecomp w 2`. -/
theorem HasWeightDecomp.reduce_two {w : ℝ → ℝ} {K : ℕ} (h : HasWeightDecomp w K) :
    HasWeightDecomp w 2 := by
  rcases h with ⟨d⟩
  have hk := d.pos_K
  rcases K with _ | _ | m
  · omega
  · exact ⟨d.splitOne⟩
  · exact ⟨WeightDecomp.reduceThreeAdd m d⟩

/-! ### Constructors for `K = 1` and `K = 2` and explicit weight examples -/

private def mkWeightDecompOne (w w1 w2 : ℝ → ℝ)
    (hm1 : MonotoneOn w1 (Set.Ioo 0 1)) (hm2 : MonotoneOn w2 (Set.Ioo 0 1))
    (hrc1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt w1 (Set.Ici t) t)
    (hrc2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt w2 (Set.Ici t) t)
    (hb0 : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), max |w1 u| |w2 u| ≤ c * |w u|)
    (hb1 : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ u in 𝓝[<] (1 : ℝ), max |w1 u| |w2 u| ≤ c * |w u|)
    (hsub : ∀ u ∈ Set.Ioo (0 : ℝ) 1, w u = w1 u - w2 u) : WeightDecomp w 1 :=
  WeightDecomp.ofPieces Nat.one_pos ![0, 1]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    rfl rfl (fun _ ↦ w1) (fun _ ↦ w2) (fun _ ↦ hm1) (fun _ ↦ hm2)
    (fun _ ↦ hrc1) (fun _ ↦ hrc2) hb0 hb1 (fun _ _ hu _ ↦ hsub _ hu)

private def mkWeightDecompTwo {w : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (f10 f20 f11 f21 : ℝ → ℝ)
    (hm10 : MonotoneOn f10 (Set.Ioo 0 1)) (hm20 : MonotoneOn f20 (Set.Ioo 0 1))
    (hm11 : MonotoneOn f11 (Set.Ioo 0 1)) (hm21 : MonotoneOn f21 (Set.Ioo 0 1))
    (hrc10 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f10 (Set.Ici t) t)
    (hrc20 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f20 (Set.Ici t) t)
    (hrc11 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f11 (Set.Ici t) t)
    (hrc21 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f21 (Set.Ici t) t)
    (hb0 : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), max |f10 u| |f20 u| ≤ c * |w u|)
    (hb1 : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ u in 𝓝[<] (1 : ℝ), max |f11 u| |f21 u| ≤ c * |w u|)
    (hsub0 : ∀ u ∈ Set.Ioo (0 : ℝ) a, w u = f10 u - f20 u)
    (hsub1 : ∀ u ∈ Set.Ico a 1, w u = f11 u - f21 u) : WeightDecomp w 2 :=
  WeightDecomp.ofPieces Nat.zero_lt_two (ptsTwo a) (strictMono_ptsTwo ha)
    (by simp [ptsTwo]) (by simp [ptsTwo])
    ![f10, f11] ![f20, f21]
    (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption)
    (fun k ↦ by fin_cases k <;> assumption)
    (by simpa using hb0) (by simpa using hb1)
    (fun k u hu hmem ↦ by
      fin_cases k
      · simp only [ptsTwo, Fin.zero_eta, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero] at hmem ⊢
        exact hsub0 u ⟨hu.1, hmem.2⟩
      · simp only [ptsTwo, Fin.mk_one, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one] at hmem ⊢
        exact hsub1 u hmem)

/-- Direct `K = 2` monotone decomposition of `logisticLocWeight u = 6 * u * (1 - u)` on
`[0, 1/2)` and `[1/2, 1)` by clamping `logisticLocWeight` at `1 / 2` (`c = 1`). -/
theorem hasWeightDecomp_logisticLocWeight_direct : HasWeightDecomp logisticLocWeight 2 := by
  have hc0 : Continuous fun u : ℝ ↦ logisticLocWeight (min u (1 / 2)) := by
    simp only [logisticLocWeight_apply]; fun_prop
  have hc1 : Continuous fun u : ℝ ↦ -logisticLocWeight (max u (1 / 2)) := by
    simp only [logisticLocWeight_apply]; fun_prop
  refine ⟨mkWeightDecompTwo (a := 1 / 2) ⟨by norm_num, by norm_num⟩
    (fun u ↦ logisticLocWeight (min u (1 / 2))) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun u ↦ -logisticLocWeight (max u (1 / 2)))
    (fun x _ y _ hxy ↦ ?_) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ _ ↦ le_rfl) (fun x _ y _ hxy ↦ ?_)
    (fun _ _ ↦ hc0.continuousAt.continuousWithinAt) (fun _ _ ↦ continuousWithinAt_const)
    (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ hc1.continuousAt.continuousWithinAt)
    ⟨1, zero_le_one, ?_⟩ ⟨1, zero_le_one, ?_⟩
    (fun u hu ↦ by rw [min_eq_left hu.2.le, sub_zero])
    (fun u hu ↦ by rw [max_eq_left hu.1, zero_sub, neg_neg])⟩
  · have hm : min x (1 / 2) ≤ min y (1 / 2) := min_le_min_right _ hxy
    have hx2 : min x (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hy2 : min y (1 / 2) ≤ 1 / 2 := min_le_right _ _
    simp only [logisticLocWeight_apply]; nlinarith
  · have hm : max x (1 / 2) ≤ max y (1 / 2) := max_le_max_right _ hxy
    have hx2 : 1 / 2 ≤ max x (1 / 2) := le_max_right _ _
    have hy2 : 1 / 2 ≤ max y (1 / 2) := le_max_right _ _
    simp only [logisticLocWeight_apply]; nlinarith
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    rw [min_eq_left hu.2.le, abs_zero, max_eq_left (abs_nonneg _), one_mul]
  · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
    rw [max_eq_left hu.1.le, abs_zero, abs_neg, max_eq_right (abs_nonneg _), one_mul]

/-- Polynomial `K = 2` monotone decomposition of `logisticLocWeight u = 6 * u * (1 - u)` using
`(6u, 6u²)` on `[0, 1/2)` and `(-6(1-u)², -6(1-u))` on `[1/2, 1)` with endpoint constant `c = 2`. -/
theorem hasWeightDecomp_logisticLocWeight_poly : HasWeightDecomp logisticLocWeight 2 := by
  refine ⟨mkWeightDecompTwo (a := 1 / 2) ⟨by norm_num, by norm_num⟩
    (fun u ↦ 6 * u) (fun u ↦ 6 * u ^ 2)
    (fun u ↦ -6 * (1 - u) ^ 2) (fun u ↦ -6 * (1 - u))
    (fun _ _ _ _ hxy ↦ by linarith)
    (fun x hx y hy hxy ↦ by dsimp only; nlinarith [hx.1, hy.1, hxy])
    (fun x hx y hy hxy ↦ by dsimp only; nlinarith [hx.2, hy.2, hxy])
    (fun _ _ _ _ hxy ↦ by linarith)
    (fun _ _ ↦ (by fun_prop : Continuous fun u : ℝ ↦ 6 * u).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (by fun_prop : Continuous fun u : ℝ ↦ 6 * u ^ 2).continuousAt.continuousWithinAt)
    (fun _ _ ↦
      (by fun_prop : Continuous fun u : ℝ ↦ -6 * (1 - u) ^ 2).continuousAt.continuousWithinAt)
    (fun _ _ ↦
      (by fun_prop : Continuous fun u : ℝ ↦ -6 * (1 - u)).continuousAt.continuousWithinAt)
    ⟨2, zero_le_two, ?_⟩ ⟨2, zero_le_two, ?_⟩
    (fun u _ ↦ by rw [logisticLocWeight_apply]; ring)
    (fun u _ ↦ by rw [logisticLocWeight_apply]; ring)⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    have hw_nn : 0 ≤ 6 * u * (1 - u) := by nlinarith [hu.1, hu.2]
    rw [logisticLocWeight_apply, abs_of_nonneg hw_nn, abs_of_nonneg (by linarith [hu.1]),
      abs_of_nonneg (by positivity)]
    exact max_le (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
  · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
    have hw_nn : 0 ≤ 6 * u * (1 - u) := by nlinarith [hu.1, hu.2]
    have h1 : |-6 * (1 - u) ^ 2| = 6 * (1 - u) ^ 2 := by
      rw [show -6 * (1 - u) ^ 2 = -(6 * (1 - u) ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have h2 : |-6 * (1 - u)| = 6 * (1 - u) := by
      rw [show -6 * (1 - u) = -(6 * (1 - u)) by ring, abs_neg,
        abs_of_nonneg (by linarith [hu.2])]
    rw [logisticLocWeight_apply, abs_of_nonneg hw_nn, h1, h2]
    exact max_le (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])

/-- `logisticLocWeight` does not satisfy `HasWeightDecomp logisticLocWeight 1`: the endpoint
domination bounds at `0⁺` and `1⁻` force any globally monotone pair `(w₁, w₂)` on `(0, 1)` to
vanish identically, contradicting `logisticLocWeight (1 / 2) = 3 / 2`. -/
theorem not_hasWeightDecomp_logisticLocWeight_one : ¬ HasWeightDecomp logisticLocWeight 1 := by
  rintro ⟨d⟩
  let i0 : Fin 1 := ⟨0, d.pos_K⟩
  have hmid_oo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid_ico : (1 / 2 : ℝ) ∈ Set.Ico (d.pts i0.castSucc) (d.pts i0.succ) := by
    have hc : i0.castSucc = 0 := rfl
    have hs : i0.succ = Fin.last 1 := rfl
    rw [hc, hs, d.pts_zero, d.pts_last]; exact ⟨by norm_num, by norm_num⟩
  have hval : d.w1 i0 (1 / 2) - d.w2 i0 (1 / 2) = 3 / 2 := by
    have h := (d.eq_sub_of_mem hmid_oo hmid_ico).symm
    rw [logisticLocWeight_apply] at h; linarith
  have hcont_w : Continuous logisticLocWeight := by rw [logisticLocWeight_def]; fun_prop
  have hw_t0 : Tendsto (fun u ↦ |logisticLocWeight u|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont_w.abs.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hw_t1 : Tendsto (fun u ↦ |logisticLocWeight u|) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hcont_w.abs.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  obtain ⟨c₀, _, hb0⟩ := d.bound_zero
  obtain ⟨c₁, _, hb1⟩ := d.bound_last
  have ht0_1 : Tendsto (d.w1 i0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hb0.mono fun u hu ↦ (le_max_left _ _).trans hu) (by simpa using hw_t0.const_mul c₀)
  have ht0_2 : Tendsto (d.w2 i0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hb0.mono fun u hu ↦ (le_max_right _ _).trans hu) (by simpa using hw_t0.const_mul c₀)
  have ht1_1 : Tendsto (d.w1 i0) (𝓝[<] 1) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hb1.mono fun u hu ↦ (le_max_left _ _).trans hu) (by simpa using hw_t1.const_mul c₁)
  have ht1_2 : Tendsto (d.w2 i0) (𝓝[<] 1) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hb1.mono fun u hu ↦ (le_max_right _ _).trans hu) (by simpa using hw_t1.const_mul c₁)
  have hge1 : 0 ≤ d.w1 i0 (1 / 2) :=
    le_of_tendsto ht0_1 (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      fun u hu ↦ d.mono_w1 i0 ⟨hu.1, hu.2.trans hmid_oo.2⟩ hmid_oo hu.2.le)
  have hge2 : 0 ≤ d.w2 i0 (1 / 2) :=
    le_of_tendsto ht0_2 (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      fun u hu ↦ d.mono_w2 i0 ⟨hu.1, hu.2.trans hmid_oo.2⟩ hmid_oo hu.2.le)
  have hle1 : d.w1 i0 (1 / 2) ≤ 0 :=
    ge_of_tendsto ht1_1 (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      fun u hu ↦ d.mono_w1 i0 hmid_oo ⟨hmid_oo.1.trans hu.1, hu.2⟩ hu.1.le)
  have hle2 : d.w2 i0 (1 / 2) ≤ 0 :=
    ge_of_tendsto ht1_2 (eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      fun u hu ↦ d.mono_w2 i0 hmid_oo ⟨hmid_oo.1.trans hu.1, hu.2⟩ hu.1.le)
  linarith

/-- For every real exponent `β : ℝ`, `u ↦ (1 - u) ^ β` satisfies `HasWeightDecomp` with `K = 1`
via `w₁(u) = if β ≤ 0 then (1 - u) ^ β else 0` and
`w₂(u) = if β ≤ 0 then 0 else -((1 - u) ^ β)`. -/
theorem hasWeightDecomp_one_sub_rpow (β : ℝ) :
    HasWeightDecomp (fun u ↦ (1 - u) ^ β) 1 := by
  have hrc (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      ContinuousAt (fun u : ℝ ↦ (1 - u) ^ β) t :=
    (continuousAt_const.sub continuousAt_id).rpow continuousAt_const
      (Or.inl (sub_ne_zero.mpr ht.2.ne'))
  by_cases hβ : β ≤ 0
  · refine ⟨mkWeightDecompOne (fun u ↦ (1 - u) ^ β) (fun u ↦ (1 - u) ^ β) (fun _ ↦ 0)
      (fun _ _ _ hy hxy ↦
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1) hβ)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun t ht ↦ (hrc t ht).continuousWithinAt) (fun _ _ ↦ continuousWithinAt_const)
      ⟨1, zero_le_one, Eventually.of_forall fun u ↦ by simp [abs_nonneg]⟩
      ⟨1, zero_le_one, Eventually.of_forall fun u ↦ by simp [abs_nonneg]⟩
      (fun _ _ ↦ by ring)⟩
  · push Not at hβ
    refine ⟨mkWeightDecompOne (fun u ↦ (1 - u) ^ β) (fun _ ↦ 0) (fun u ↦ -((1 - u) ^ β))
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ _ _ hy hxy ↦ neg_le_neg
        (Real.rpow_le_rpow (sub_nonneg.mpr hy.2.le) (sub_le_sub_left hxy 1) hβ.le))
      (fun _ _ ↦ continuousWithinAt_const) (fun t ht ↦ (hrc t ht).neg.continuousWithinAt)
      ⟨1, zero_le_one, Eventually.of_forall fun u ↦ by simp [abs_nonneg]⟩
      ⟨1, zero_le_one, Eventually.of_forall fun u ↦ by simp [abs_nonneg]⟩
      (fun _ _ ↦ by ring)⟩

/-- `normalScaleWeight` satisfies `HasWeightDecomp` with `K = 1`. -/
theorem hasWeightDecomp_normalScaleWeight : HasWeightDecomp normalScaleWeight 1 :=
  ⟨mkWeightDecompOne normalScaleWeight normalScaleWeight (fun _ ↦ 0)
    (by rw [normalScaleWeight_def]; exact strictMonoOn_stdNormalQuantile.monotoneOn)
    (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ ht ↦ (continuousAt_normalScaleWeight ht).continuousWithinAt)
    (fun _ _ ↦ continuousWithinAt_const)
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp [abs_nonneg]⟩
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp [abs_nonneg]⟩
    (fun _ _ ↦ by ring)⟩

/-- `giniMeanDiffWeight` satisfies `HasWeightDecomp` with `K = 1`. -/
theorem hasWeightDecomp_giniMeanDiffWeight : HasWeightDecomp giniMeanDiffWeight 1 :=
  ⟨mkWeightDecompOne giniMeanDiffWeight giniMeanDiffWeight (fun _ ↦ 0)
    (fun _ _ _ _ hxy ↦ by simp only [giniMeanDiffWeight_apply]; linarith)
    (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ (by rw [giniMeanDiffWeight_def]; fun_prop :
      Continuous giniMeanDiffWeight).continuousAt.continuousWithinAt)
    (fun _ _ ↦ continuousWithinAt_const)
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp [abs_nonneg]⟩
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp [abs_nonneg]⟩
    (fun _ _ ↦ by ring)⟩

/-- At `p = 0`, `tailGiniWeight 0` satisfies `HasWeightDecomp` with `K = 1`. -/
theorem hasWeightDecomp_tailGiniWeight_zero : HasWeightDecomp (tailGiniWeight 0) 1 := by
  refine ⟨mkWeightDecompOne (tailGiniWeight 0) giniMeanDiffWeight (fun _ ↦ 0)
    (fun _ _ _ _ hxy ↦ by simp only [giniMeanDiffWeight_apply]; linarith)
    (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ ↦ (by rw [giniMeanDiffWeight_def]; fun_prop :
      Continuous giniMeanDiffWeight).continuousAt.continuousWithinAt)
    (fun _ _ ↦ continuousWithinAt_const)
    ⟨1, zero_le_one, ?_⟩ ⟨1, zero_le_one, ?_⟩ (fun u hu ↦ ?_)⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hmem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp [tailGiniWeight_apply, Set.indicator_of_mem hmem, giniMeanDiffWeight_apply, abs_nonneg]
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    have hmem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp [tailGiniWeight_apply, Set.indicator_of_mem hmem, giniMeanDiffWeight_apply, abs_nonneg]
  · have hmem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp [tailGiniWeight_apply, Set.indicator_of_mem hmem, giniMeanDiffWeight_apply]

/-- For every `p ∈ Set.Ico 0 1`, `tailGiniWeight p` satisfies `HasWeightDecomp` with `K = 2`. -/
theorem hasWeightDecomp_tailGiniWeight {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    HasWeightDecomp (tailGiniWeight p) 2 := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · exact hasWeightDecomp_tailGiniWeight_zero.reduce_two
  · let L : ℝ → ℝ := fun t ↦ (4 * t - 2 * (1 + p)) / (1 - p) ^ 2
    have hden : 0 < (1 - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp.2)
    have hL_cont : Continuous L := by unfold L; fun_prop
    refine ⟨mkWeightDecompTwo ⟨hp_pos, hp.2⟩
      (fun _ ↦ 0) (fun _ ↦ 0) L (fun _ ↦ 0)
      (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
      (fun x _ y _ hxy ↦ div_le_div_of_nonneg_right (by linarith) hden.le)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ continuousWithinAt_const)
      (fun _ _ ↦ hL_cont.continuousAt.continuousWithinAt) (fun _ _ ↦ continuousWithinAt_const)
      ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩
      ⟨1, zero_le_one, ?_⟩
      (fun u hu ↦ by
        have hnot : u ∉ Set.Ico p 1 := fun h ↦ hu.2.not_ge h.1
        rw [tailGiniWeight_apply, Set.indicator_of_notMem hnot]; ring)
      (fun u hu ↦ by simp [tailGiniWeight_apply, Set.indicator_of_mem hu, L])⟩
    filter_upwards [Ioo_mem_nhdsLT hp.2] with u hu
    have hmem : u ∈ Set.Ico p 1 := ⟨hu.1.le, hu.2⟩
    simp [tailGiniWeight_apply, Set.indicator_of_mem hmem, L, abs_nonneg]

/-- At `p = 0`, `giniShortfallWeight 0 lam` satisfies `HasWeightDecomp` with `K = 1` for every
`lam : ℝ`. -/
theorem hasWeightDecomp_giniShortfallWeight_zero (lam : ℝ) :
    HasWeightDecomp (giniShortfallWeight 0 lam) 1 := by
  let L : ℝ → ℝ := fun t ↦ 1 + 4 * lam * (t - 1 / 2)
  have hL_cont : Continuous L := by unfold L; fun_prop
  have heq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, giniShortfallWeight 0 lam u = L u := fun u hu ↦ by
    have hmem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    simp [giniShortfallWeight_apply, Set.indicator_of_mem hmem, L]
  by_cases hlam : 0 ≤ lam
  · refine ⟨mkWeightDecompOne (giniShortfallWeight 0 lam) L (fun _ ↦ 0)
      (fun _ _ _ _ hxy ↦ by dsimp only [L]; nlinarith)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ _ ↦ hL_cont.continuousAt.continuousWithinAt) (fun _ _ ↦ continuousWithinAt_const)
      ⟨1, zero_le_one, eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ by
        rw [heq u hu, abs_zero, max_eq_left (abs_nonneg _), one_mul]⟩
      ⟨1, zero_le_one, eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ by
        rw [heq u hu, abs_zero, max_eq_left (abs_nonneg _), one_mul]⟩
      (fun u hu ↦ by rw [heq u hu, sub_zero])⟩
  · push Not at hlam
    refine ⟨mkWeightDecompOne (giniShortfallWeight 0 lam) (fun _ ↦ 0) (fun u ↦ -L u)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ _ _ _ hxy ↦ by dsimp only [L]; nlinarith)
      (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ hL_cont.neg.continuousAt.continuousWithinAt)
      ⟨1, zero_le_one, eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ by
        rw [heq u hu, abs_zero, abs_neg, max_eq_right (abs_nonneg _), one_mul]⟩
      ⟨1, zero_le_one, eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ by
        rw [heq u hu, abs_zero, abs_neg, max_eq_right (abs_nonneg _), one_mul]⟩
      (fun u hu ↦ by rw [heq u hu, zero_sub, neg_neg])⟩

/-- For every `p ∈ Set.Ico 0 1` and `lam : ℝ`, `giniShortfallWeight p lam` satisfies
`HasWeightDecomp` with `K = 2`. -/
theorem hasWeightDecomp_giniShortfallWeight {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (lam : ℝ) :
    HasWeightDecomp (giniShortfallWeight p lam) 2 := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · exact (hasWeightDecomp_giniShortfallWeight_zero lam).reduce_two
  · let L : ℝ → ℝ := fun t ↦ (1 - p + 4 * lam * (t - (1 + p) / 2)) / (1 - p) ^ 2
    have hden : 0 < (1 - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp.2)
    have hL_cont : Continuous L := by unfold L; fun_prop
    by_cases hlam : 0 ≤ lam
    · refine ⟨mkWeightDecompTwo ⟨hp_pos, hp.2⟩
        (fun _ ↦ 0) (fun _ ↦ 0) L (fun _ ↦ 0)
        (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right (by nlinarith) hden.le)
        (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ continuousWithinAt_const)
        (fun _ _ ↦ hL_cont.continuousAt.continuousWithinAt) (fun _ _ ↦ continuousWithinAt_const)
        ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩
        ⟨1, zero_le_one, eventually_of_mem (Ioo_mem_nhdsLT hp.2) fun u hu ↦ by
          have hmem : u ∈ Set.Ico p 1 := ⟨hu.1.le, hu.2⟩
          rw [giniShortfallWeight_apply, Set.indicator_of_mem hmem, abs_zero,
            max_eq_left (abs_nonneg _), one_mul]⟩
        (fun u hu ↦ by
          have hnot : u ∉ Set.Ico p 1 := fun h ↦ hu.2.not_ge h.1
          rw [giniShortfallWeight_apply, Set.indicator_of_notMem hnot]; ring)
        (fun u hu ↦ by simp [giniShortfallWeight_apply, Set.indicator_of_mem hu, L])⟩
    · push Not at hlam
      refine ⟨mkWeightDecompTwo ⟨hp_pos, hp.2⟩
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun u ↦ -L u)
        (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ _ _ hxy ↦ neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hden.le))
        (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ continuousWithinAt_const)
        (fun _ _ ↦ continuousWithinAt_const) (fun _ _ ↦ hL_cont.neg.continuousAt.continuousWithinAt)
        ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩
        ⟨1, zero_le_one, eventually_of_mem (Ioo_mem_nhdsLT hp.2) fun u hu ↦ by
          have hmem : u ∈ Set.Ico p 1 := ⟨hu.1.le, hu.2⟩
          rw [giniShortfallWeight_apply, Set.indicator_of_mem hmem, abs_zero, abs_neg,
            max_eq_right (abs_nonneg _), one_mul]⟩
        (fun u hu ↦ by
          have hnot : u ∉ Set.Ico p 1 := fun h ↦ hu.2.not_ge h.1
          rw [giniShortfallWeight_apply, Set.indicator_of_notMem hnot]; ring)
        (fun u hu ↦ by simp [giniShortfallWeight_apply, Set.indicator_of_mem hu, L])⟩

end Papers.arxiv_2501_17722
