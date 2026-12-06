module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21379.Localization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Change-Point Isolation, Recursive Detection, and Termination (Steps 1.1, 1.3, 2)

Deterministic isolation and detection invariants for the NPID expanding-interval algorithm:
1. Grid-point existence in the isolating intervals `I_j^R` and `I_j^L` whenever `1 ≤ λ_T` and
   `3 * λ_T ≤ δ_T`, plus order preservation across `interleaveIntervals`.
2. Homogeneous termination (`Step 2`): on any interval `[s, e]` lying inside a single segment,
   `npid` returns `[]` under `GoodEmpiricalEvent` and `4 * √(log T) ≤ ζ_T`.
3. Recursive isolation and localization (`Steps 1.1` and `1.3`): starting from `[1, T]` with
   `1 ≤ N` change-points, `npidSorted` outputs exactly `N` strictly increasing estimates
   `r̂_1 < ... < r̂_N` satisfying `|r̂_j - r_j| < m₀ j` for every `j ∈ {1, ..., N}`.

## Main declarations

* `Papers.arxiv_2504_21379.npid_eq_nil_of_same_segment`
* `Papers.arxiv_2504_21379.npidSorted_eq_nil_of_no_cp`
* `Papers.arxiv_2504_21379.aggregation_gt_zeta_of_isolating`
* `Papers.arxiv_2504_21379.npidSorted_isolates_of_good`
* `Papers.arxiv_2504_21379.npidSorted_correct_of_good`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379v1`):
  * Supplement §S3 (`main_arxiv.tex:1669–1705, 1904–1981`, Proof of Theorem 1, Steps 1.1, 1.3,
    `(S.1)`–`(S.2)`, and Step 2).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_21379/Errata.lean`: Steps 1.1
and 1.3 require `λ_T ≤ δ_T / 3` (`3 * lam ≤ minSpacing N r`) rather than merely `0 < λ_T < δ_T`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2504_21379

/-! ### 1. Expanding-Grid Existence and Schedule Order -/

section GridAndSchedule

private lemma rightGridPoint_mono (T lam : ℕ) : Monotone (rightGridPoint T lam) := by
  intro a b hab
  simp only [rightGridPoint_def]
  exact min_le_min_right T (Nat.add_le_add_right (Nat.mul_le_mul_right lam hab) 1)

private lemma leftGridPoint_antitone (T lam : ℕ) : Antitone (leftGridPoint T lam) := by
  intro a b hab
  simp only [leftGridPoint_def]
  have hmul : a * lam + 1 ≤ b * lam + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right lam hab) 1
  split_ifs with ha hb
  · exact le_rfl
  · omega
  · omega
  · exact Nat.sub_le_sub_left (Nat.mul_le_mul_right lam hab) T

private lemma range'_one_pairwise_le (n : ℕ) : (List.range' 1 n).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range']
  omega

private lemma rightEndpoints_pairwise_le (T lam s e : ℕ) :
    (rightEndpoints T lam s e).Pairwise (· ≤ ·) := by
  rw [rightEndpoints_def]
  have hbase : ((List.range' 1 (numBlocks T lam)).map (rightGridPoint T lam)).Pairwise (· ≤ ·) :=
    (range'_one_pairwise_le (numBlocks T lam)).map (rightGridPoint T lam)
      (fun {_ _} h ↦ rightGridPoint_mono T lam h)
  have hfilt := hbase.filter (fun x ↦ decide (s < x ∧ x < e))
  refine List.pairwise_append.mpr ⟨hfilt, List.pairwise_singleton _ e, fun x hx y hy ↦ ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx.2.2.le

private lemma leftEndpoints_pairwise_ge (T lam s e : ℕ) :
    (leftEndpoints T lam s e).Pairwise (· ≥ ·) := by
  rw [leftEndpoints_def]
  have hbase : ((List.range' 1 (numBlocks T lam)).map (leftGridPoint T lam)).Pairwise (· ≥ ·) :=
    (range'_one_pairwise_le (numBlocks T lam)).map (leftGridPoint T lam)
      (fun {_ _} h ↦ leftGridPoint_antitone T lam h)
  have hfilt := hbase.filter (fun x ↦ decide (s < x ∧ x < e))
  refine List.pairwise_append.mpr ⟨hfilt, List.pairwise_singleton _ s, fun x hx y hy ↦ ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx.2.1.le

private lemma true_mem_interleaveIntervals {s e : ℕ} (R L_ep : List ℕ) {e₀ : ℕ}
    (he₀ : e₀ ∈ R) : (true, s, e₀) ∈ interleaveIntervals s e R L_ep := by
  induction R generalizing L_ep with
  | nil => simp at he₀
  | cons x xs ih =>
    cases L_ep with
    | nil =>
      simp only [interleaveIntervals_cons_nil, List.mem_cons]
      rcases List.mem_cons.mp he₀ with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (ih [] htail)
    | cons y ys =>
      simp only [interleaveIntervals_cons_cons, List.mem_cons]
      rcases List.mem_cons.mp he₀ with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ih ys htail))

private lemma false_mem_interleaveIntervals {s e : ℕ} (R L_ep : List ℕ) {s₀ : ℕ}
    (hs₀ : s₀ ∈ L_ep) : (false, s₀, e) ∈ interleaveIntervals s e R L_ep := by
  induction L_ep generalizing R with
  | nil => simp at hs₀
  | cons y ys ih =>
    cases R with
    | nil =>
      simp only [interleaveIntervals_nil_cons, List.mem_cons]
      rcases List.mem_cons.mp hs₀ with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (ih [] htail)
    | cons x xs =>
      simp only [interleaveIntervals_cons_cons, List.mem_cons]
      rcases List.mem_cons.mp hs₀ with rfl | htail
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ih xs htail))

private lemma find?_interleave_true_le (s e : ℕ) (R L_ep : List ℕ)
    (pred : Bool × ℕ × ℕ → Bool) (hR : R.Pairwise (· ≤ ·))
    {s' e' e₀ : ℕ} (he₀ : e₀ ∈ R) (hpred : pred (true, s, e₀) = true)
    (hfind : (interleaveIntervals s e R L_ep).find? pred = some (true, s', e')) :
    e' ≤ e₀ := by
  induction R generalizing L_ep with
  | nil => simp at he₀
  | cons x xs ih =>
    have hx_le : ∀ z ∈ xs, x ≤ z := (List.pairwise_cons.mp hR).1
    have hxs : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hR).2
    cases L_ep with
    | nil =>
      rw [interleaveIntervals_cons_nil, List.find?_cons] at hfind
      cases hpx : pred (true, s, x)
      · simp only [hpx] at hfind
        rcases List.mem_cons.mp he₀ with rfl | hmem
        · simp [hpx] at hpred
        · exact ih [] hxs hmem hfind
      · simp only [hpx, Option.some.injEq, Prod.mk.injEq] at hfind
        rcases List.mem_cons.mp he₀ with rfl | hmem
        · omega
        · exact hfind.2.2 ▸ hx_le e₀ hmem
    | cons y ys =>
      rw [interleaveIntervals_cons_cons, List.find?_cons] at hfind
      cases hpx : pred (true, s, x)
      · simp only [hpx, List.find?_cons] at hfind
        cases hpy : pred (false, y, e)
        · simp only [hpy] at hfind
          rcases List.mem_cons.mp he₀ with rfl | hmem
          · simp [hpx] at hpred
          · exact ih ys hxs hmem hfind
        · simp only [hpy] at hfind
          simp at hfind
      · simp only [hpx, Option.some.injEq, Prod.mk.injEq] at hfind
        rcases List.mem_cons.mp he₀ with rfl | hmem
        · omega
        · exact hfind.2.2 ▸ hx_le e₀ hmem

private lemma find?_interleave_false_ge (s e : ℕ) (R L_ep : List ℕ)
    (pred : Bool × ℕ × ℕ → Bool) (hL : L_ep.Pairwise (· ≥ ·))
    {s' e' s₀ : ℕ} (hs₀ : s₀ ∈ L_ep) (hpred : pred (false, s₀, e) = true)
    (hfind : (interleaveIntervals s e R L_ep).find? pred = some (false, s', e')) :
    s₀ ≤ s' := by
  induction L_ep generalizing R with
  | nil => simp at hs₀
  | cons y ys ih =>
    have hy_ge : ∀ z ∈ ys, z ≤ y := (List.pairwise_cons.mp hL).1
    have hys : ys.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hL).2
    cases R with
    | nil =>
      rw [interleaveIntervals_nil_cons, List.find?_cons] at hfind
      cases hpy : pred (false, y, e)
      · simp only [hpy] at hfind
        rcases List.mem_cons.mp hs₀ with rfl | hmem
        · simp [hpy] at hpred
        · exact ih [] hys hmem hfind
      · simp only [hpy, Option.some.injEq, Prod.mk.injEq] at hfind
        rcases List.mem_cons.mp hs₀ with rfl | hmem
        · omega
        · exact hfind.2.1 ▸ hy_ge s₀ hmem
    | cons x xs =>
      rw [interleaveIntervals_cons_cons, List.find?_cons] at hfind
      cases hpx : pred (true, s, x)
      · simp only [hpx, List.find?_cons] at hfind
        cases hpy : pred (false, y, e)
        · simp only [hpy] at hfind
          rcases List.mem_cons.mp hs₀ with rfl | hmem
          · simp [hpy] at hpred
          · exact ih xs hys hmem hfind
        · simp only [hpy, Option.some.injEq, Prod.mk.injEq] at hfind
          rcases List.mem_cons.mp hs₀ with rfl | hmem
          · omega
          · exact hfind.2.1 ▸ hy_ge s₀ hmem
      · simp only [hpx] at hfind
        simp at hfind

private lemma exists_rightGridPoint_in_Icc {T lam A B : ℕ} (hlam : 1 ≤ lam) (hA2 : 2 ≤ A)
    (hAB : A ≤ B) (hBT : B ≤ T) (hlen : lam ≤ B - A + 1) :
    ∃ k, 1 ≤ k ∧ k ≤ numBlocks T lam ∧ A ≤ rightGridPoint T lam k ∧
      rightGridPoint T lam k ≤ B := by
  let k := (B - 1) / lam
  have hk1 : 1 ≤ k := Nat.div_pos (by omega) hlam
  have hkK : k ≤ numBlocks T lam := by
    rw [numBlocks_def]
    exact Nat.div_le_div_right (by omega)
  have hdm : lam * k + (B - 1) % lam = B - 1 := Nat.div_add_mod (B - 1) lam
  have hcomm : lam * k = k * lam := mul_comm lam k
  have hmod : (B - 1) % lam < lam := Nat.mod_lt (B - 1) hlam
  have hmul_le : k * lam ≤ B - 1 := by omega
  have hlt_add : B - 1 < k * lam + lam := by omega
  have hgrid : rightGridPoint T lam k = k * lam + 1 := by
    rw [rightGridPoint_def]
    exact min_eq_left (by omega)
  refine ⟨k, hk1, hkK, ?_, ?_⟩ <;> rw [hgrid] <;> omega

private lemma exists_leftGridPoint_in_Icc {T lam A B : ℕ} (hlam : 1 ≤ lam) (hA1 : 1 ≤ A)
    (hAB : A ≤ B) (hBT : B + 1 ≤ T) (hlen : lam ≤ B - A + 1) :
    ∃ k, 1 ≤ k ∧ k ≤ numBlocks T lam ∧ A ≤ leftGridPoint T lam k ∧
      leftGridPoint T lam k ≤ B := by
  let k := (T - A) / lam
  have hk1 : 1 ≤ k := Nat.div_pos (by omega) hlam
  have hkK : k ≤ numBlocks T lam := by
    rw [numBlocks_def]
    exact Nat.div_le_div_right (by omega)
  have hdm : lam * k + (T - A) % lam = T - A := Nat.div_add_mod (T - A) lam
  have hcomm : lam * k = k * lam := mul_comm lam k
  have hmod : (T - A) % lam < lam := Nat.mod_lt (T - A) hlam
  have hmul_le : k * lam ≤ T - A := by omega
  have hlt_add : T - A < k * lam + lam := by omega
  refine ⟨k, hk1, hkK, ?_, ?_⟩
  · rw [leftGridPoint_def]
    split_ifs with hT <;> omega
  · rw [leftGridPoint_def]
    split_ifs with hT <;> omega

private lemma mem_rightEndpoints_of_gridPoint {T lam s e k : ℕ} (hk1 : 1 ≤ k)
    (hkK : k ≤ numBlocks T lam) (hs : s < rightGridPoint T lam k)
    (he : rightGridPoint T lam k < e) :
    rightGridPoint T lam k ∈ rightEndpoints T lam s e := by
  rw [rightEndpoints_def]
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩)
  · exact List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩
  · simp [hs, he]

private lemma mem_leftEndpoints_of_gridPoint {T lam s e k : ℕ} (hk1 : 1 ≤ k)
    (hkK : k ≤ numBlocks T lam) (hs : s < leftGridPoint T lam k)
    (he : leftGridPoint T lam k < e) :
    leftGridPoint T lam k ∈ leftEndpoints T lam s e := by
  rw [leftEndpoints_def]
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩)
  · exact List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩
  · simp [hs, he]

end GridAndSchedule

/-! ### 2. Homogeneous Stopping and Single-Interval Detection (`Steps 1.1, 2`) -/

section HomogeneousAndDetection

private lemma aggregation_le_of_same_segment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) {k s e : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) (hrs : r (k - 1) + 1 ≤ s) (_hse : s < e) (her : e ≤ r k)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    (b : ℕ) (hsb : s ≤ b) (hbe : b < e) :
    aggregation (fun t ↦ X t ω) T s e L b ≤ 4 * √(Real.log T) := by
  have hs1 : 1 ≤ s := by omega
  have heT : e ≤ T := by
    have hmono := hLaw.1.mono hk2 le_rfl
    rw [hLaw.1.2.1] at hmono
    exact her.trans hmono
  have hzero := L_popAggVec_eq_zero_of_same_segment hLaw hk1 hk2 hrs hsb hbe her L ω
  have hdiff := abs_L_aggVec_sub_L_popAggVec_le_cusumErrorSup P X hsb hbe L ω
  have herr := goodEmpiricalEvent_cusumErrorSup hgood hs1 hsb hbe heT
  rw [aggregation_def]
  linarith [(abs_le.mp (hdiff.trans herr)).2, hzero]

private lemma interleaveIntervals_mem_bounds' {T lam s e : ℕ} (hse : s < e)
    {isR : Bool} {s' e' : ℕ}
    (hp : (isR, s', e') ∈ interleaveIntervals s e
      (rightEndpoints T lam s e) (leftEndpoints T lam s e)) :
    (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
      (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) := by
  suffices h : ∀ R L_ep, (∀ x ∈ R, s < x ∧ x ≤ e) → (∀ y ∈ L_ep, s ≤ y ∧ y < e) →
      (isR, s', e') ∈ interleaveIntervals s e R L_ep →
      (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
        (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) from
    h _ _ (fun _ hx ↦ mem_rightEndpoints_bounds hse hx)
      (fun _ hy ↦ mem_leftEndpoints_bounds hse hy) hp
  intro R
  induction R with
  | nil =>
    intro L_ep _ hL hp'
    induction L_ep with
    | nil => simp at hp'
    | cons y ys ih =>
      simp only [interleaveIntervals_nil_cons, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
      · right; exact ⟨rfl, rfl, hL s' List.mem_cons_self⟩
      · exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail
  | cons x xs ihR =>
    intro L_ep hR hL hp'
    cases L_ep with
    | nil =>
      simp only [interleaveIntervals_cons_nil, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
      · left; exact ⟨rfl, rfl, hR e' List.mem_cons_self⟩
      · exact ihR [] (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
          (fun _ h ↦ by simp at h) htail
    | cons y ys =>
      simp only [interleaveIntervals_cons_cons, List.mem_cons, Prod.mk.injEq] at hp'
      rcases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | htail
      · left; exact ⟨rfl, rfl, hR e' List.mem_cons_self⟩
      · right; exact ⟨rfl, rfl, hL s' List.mem_cons_self⟩
      · exact ihR ys (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
          (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail

private lemma firstDetection_mem_bounds' {X : ℕ → ℝ} {T s e lam : ℕ} {zeta : ℝ}
    {L : MeanDominantNorm (Fin T)} (hse : s < e) {isR : Bool} {s' e' : ℕ}
    (hfd : firstDetection X T s e lam zeta L = some (isR, s', e')) :
    (isR = true ∧ s' = s ∧ s < e' ∧ e' ≤ e) ∨
      (isR = false ∧ e' = e ∧ s ≤ s' ∧ s' < e) := by
  rw [firstDetection_def] at hfd
  exact interleaveIntervals_mem_bounds' hse (List.mem_of_find?_eq_some hfd)

/-- **Homogeneous Stopping (`Step 2`):** On any interval `[s, e]` contained within a single
homogeneous segment `k`, `npid` terminates immediately with `[]` whenever `GoodEmpiricalEvent`
and `4 * √(log T) ≤ zeta` hold. -/
theorem npid_eq_nil_of_same_segment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) {k s e lam : ℕ} {zeta : ℝ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) (hrs : r (k - 1) + 1 ≤ s) (her : e ≤ r k)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    (hzeta : 4 * √(Real.log T) ≤ zeta) :
    npid (fun t ↦ X t ω) T s e lam zeta L = [] := by
  by_cases hse : s < e
  · have hnone : firstDetection (fun t ↦ X t ω) T s e lam zeta L = none := by
      rw [firstDetection_def, List.find?_eq_none]
      rintro ⟨isR, s', e'⟩ hp
      simp only [decide_eq_true_eq, not_and, not_lt]
      intro hs'e'
      have hsub : s ≤ s' ∧ e' ≤ e := by
        rcases interleaveIntervals_mem_bounds' hse hp with
          ⟨_, rfl, _, he'⟩ | ⟨_, rfl, hs', _⟩
        · exact ⟨le_rfl, he'⟩
        · exact ⟨hs', le_rfl⟩
      set bStar := intervalArgmax (fun t ↦ X t ω) T s' e' L
      have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hs'e'
      exact (aggregation_le_of_same_segment hLaw hk1 hk2 (hrs.trans hsub.1) hs'e'
        (hsub.2.trans her) L ω hgood bStar hbStar.1 hbStar.2).trans hzeta
    exact npid_eq_nil_of_none hse hnone
  · exact npid_eq_nil_of_not_lt hse

/-- **No-Change-Point Termination (`N = 0`):** When there are zero change-points, `npidSorted`
returns `[]` whenever `GoodEmpiricalEvent` and `4 * √(log T) ≤ zeta` hold. -/
theorem npidSorted_eq_nil_of_no_cp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T 0 r segDist) {lam : ℕ} {zeta : ℝ}
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    (hzeta : 4 * √(Real.log T) ≤ zeta) :
    npidSorted (fun t ↦ X t ω) T lam zeta L = [] := by
  have hr0 : r 0 = 0 := hLaw.1.1
  have hr1 : r 1 = T := hLaw.1.2.1
  have hnil := npid_eq_nil_of_same_segment hLaw (k := 1) (s := 1) (e := T) (lam := lam)
    le_rfl le_rfl (by simp only [Nat.sub_self]; omega) hr1.ge L ω hgood hzeta
  simp only [npidSorted_def, hnil, List.mergeSort_nil]

/-- **Single-Interval Threshold Exceedance (`Step 1.1` / `(S.2)`):** On an interval `[s, e]`
isolating change-point `r j` with one-third segment spacing bounds on both sides, under
`GoodEmpiricalEvent`, the empirical signal bound, and
`zeta < C_tilde * √min(δ_j, δ_{j+1}) / (gamma √6) - 4 √(log T)`,
the interval maximum contrast strictly exceeds `zeta`. -/
theorem aggregation_gt_zeta_of_isolating {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N j s e : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hscp : IsSingleCpInterval r j s e)
    (hL_len : segSpacing r j ≤ 3 * (r j - s + 1))
    (hR_len : segSpacing r (j + 1) ≤ 3 * (e - r j))
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    {C_tilde gamma zeta : ℝ} (hCpos : 0 ≤ C_tilde) (hgpos : 0 < gamma)
    (hvsig : C_tilde / gamma ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)))
    (hzeta : zeta <
      (C_tilde * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma) / √6 -
        4 * √(Real.log T)) :
    zeta < aggregation (fun t ↦ X t ω) T s e L
      (intervalArgmax (fun t ↦ X t ω) T s e L) := by
  have hs1 : 1 ≤ s := by have := hscp.1; omega
  have heT : e ≤ T := by
    have hmono := hLaw.1.mono (by omega : j + 1 ≤ N + 1) le_rfl
    rw [hLaw.1.2.1] at hmono
    exact hscp.2.2.2.trans hmono
  have hse : s < e := hscp.2.1.trans_lt hscp.2.2.1
  have hmax : aggregation (fun t ↦ X t ω) T s e L (r j) ≤
      aggregation (fun t ↦ X t ω) T s e L (intervalArgmax (fun t ↦ X t ω) T s e L) :=
    le_aggregation_intervalArgmax hse hscp.2.1 hscp.2.2.1
  have hdiff := abs_L_aggVec_sub_L_popAggVec_le_cusumErrorSup P X hscp.2.1 hscp.2.2.1 L ω
  have herr := goodEmpiricalEvent_cusumErrorSup hgood hs1 hscp.2.1 hscp.2.2.1 heT
  have hpop := L_popAggVec_single_cp_at_rj hLaw hj1 hjN hscp L ω
  set nL : ℝ := ((r j - s + 1 : ℕ) : ℝ)
  set nR : ℝ := ((e - r j : ℕ) : ℝ)
  have hnL : 0 < nL := Nat.cast_pos.mpr (by have := hscp.2.1; omega)
  have hnR : 0 < nR := Nat.cast_pos.mpr (by have := hscp.2.2.1; omega)
  have hl_eq : ((e - s + 1 : ℕ) : ℝ) = nL + nR := by
    dsimp only [nL, nR]
    exact_mod_cast (show e - s + 1 = (r j - s + 1) + (e - r j) by
      have := hscp.2.1; have := hscp.2.2.1; omega)
  have hL3 : ((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) / 3 ≤ nL := by
    have h1 : ((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) ≤ (segSpacing r j : ℝ) := by
      exact_mod_cast min_le_left (segSpacing r j) (segSpacing r (j + 1))
    have h2 : (segSpacing r j : ℝ) ≤ 3 * nL := by dsimp only [nL]; exact_mod_cast hL_len
    linarith
  have hR3 : ((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) / 3 ≤ nR := by
    have h1 : ((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) ≤
        (segSpacing r (j + 1) : ℝ) := by
      exact_mod_cast min_le_right (segSpacing r j) (segSpacing r (j + 1))
    have h2 : (segSpacing r (j + 1) : ℝ) ≤ 3 * nR := by dsimp only [nR]; exact_mod_cast hR_len
    linarith
  have hmin6 : ((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) / 6 ≤
      nL * nR / (nL + nR) := by
    have h1 : ((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) / 6 ≤ min nL nR / 2 := by
      have hmin3 := le_min hL3 hR3
      linarith
    exact h1.trans (min_div_two_le_mul_div_add hnL hnR)
  have hsqrt : √((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) / √6 ≤
      √(nL * nR / (nL + nR)) := by
    rw [← Real.sqrt_div (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hmin6
  have hsig_prod :
      (C_tilde * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma) / √6 ≤
        √(nL * nR / (nL + nR)) * L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) := by
    have heq : (C_tilde * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma) / √6 =
        (√((min (segSpacing r j) (segSpacing r (j + 1)) : ℕ) : ℝ) / √6) * (C_tilde / gamma) := by
      rw [Nat.cast_min]
      ring
    rw [heq]
    exact mul_le_mul hsqrt hvsig (div_nonneg hCpos hgpos.le) (Real.sqrt_nonneg _)
  rw [aggregation_def, aggregation_def] at hmax
  rw [aggregation_def]
  rw [hl_eq] at hpop
  have habs := (abs_le.mp (hdiff.trans herr)).1
  linarith [habs, hpop, hsig_prod, hmax, hzeta]

end HomogeneousAndDetection

/-! ### 3. Recursive Isolation Invariant and Correct Detection (`Steps 1.1–1.3`) -/

section RecursiveIsolation

private def ActiveIntervalInv (r : ℕ → ℕ) (a b s e : ℕ) : Prop :=
  r (a - 1) + 1 ≤ s ∧ s ≤ r a ∧ r b < e ∧ e ≤ r (b + 1) ∧
    segSpacing r a ≤ 3 * (r a - s + 1) ∧ segSpacing r (b + 1) ≤ 3 * (e - r b)

private lemma exists_rightEndpoint_isolating {T N a b s e lam : ℕ} {r : ℕ → ℕ}
    (hr : IsChangePointPartition T N r) (ha1 : 1 ≤ a) (hab : a < b) (hbN : b ≤ N)
    (hinv : ActiveIntervalInv r a b s e) (hlam1 : 1 ≤ lam)
    (hlam3 : 3 * lam ≤ minSpacing N r) :
    ∃ e₀ ∈ rightEndpoints T lam s e,
      IsSingleCpInterval r a s e₀ ∧
      segSpacing r (a + 1) ≤ 3 * (e₀ - r a) ∧
      segSpacing r (a + 1) ≤ 3 * (r (a + 1) - e₀ + 1) := by
  set δR := segSpacing r (a + 1)
  have hδR_ge : 3 * lam ≤ δR :=
    hlam3.trans (minSpacing_le (N := N) (r := r) (by omega) (by omega))
  have hδR3 : 3 ≤ δR := by omega
  have hr_prev_lt : r (a - 1) < r a := by
    have := hr.2.2 (a - 1) (by omega)
    rwa [show a - 1 + 1 = a by omega] at this
  have hr_1_a : 1 ≤ r a := by omega
  have hr_a_lt : r a < r (a + 1) := hr.2.2 a (by omega)
  have hδR_eq : r a + δR = r (a + 1) := by
    dsimp only [δR]
    rw [segSpacing_def]
    simp only [Nat.add_sub_cancel]
    omega
  have hr_next_le : r (a + 1) < e := by
    have hle : r (a + 1) ≤ r b := hr.mono (by omega) (by omega)
    exact hle.trans_lt hinv.2.2.1
  have he_le_T : e ≤ T := by
    have := hr.mono (by omega : b + 1 ≤ N + 1) le_rfl
    rw [hr.2.1] at this
    exact hinv.2.2.2.1.trans this
  let A : ℕ := r a + (δR + 2) / 3
  let B : ℕ := r a + (2 * δR) / 3
  have hA2 : 2 ≤ A := by dsimp only [A]; omega
  have hAB : A ≤ B := by dsimp only [A, B]; omega
  have hBT : B ≤ T := by dsimp only [B]; omega
  have hlen : lam ≤ B - A + 1 := by dsimp only [A, B]; omega
  obtain ⟨k, hk1, hkK, hAk, hkB⟩ := exists_rightGridPoint_in_Icc hlam1 hA2 hAB hBT hlen
  set e₀ := rightGridPoint T lam k
  have hs_lt : s < e₀ := by
    have := hinv.2.1
    dsimp only [A] at hAk
    omega
  have he₀_lt_ra1 : e₀ < r (a + 1) := by
    dsimp only [B] at hkB
    omega
  have he₀_lt_e : e₀ < e := he₀_lt_ra1.trans hr_next_le
  refine ⟨e₀, mem_rightEndpoints_of_gridPoint hk1 hkK hs_lt he₀_lt_e, ?_, ?_, ?_⟩
  · exact ⟨hinv.1, hinv.2.1, by dsimp only [A] at hAk; omega, he₀_lt_ra1.le⟩
  · dsimp only [A] at hAk
    omega
  · dsimp only [B] at hkB
    omega

private lemma exists_leftEndpoint_isolating {T N a b s e lam : ℕ} {r : ℕ → ℕ}
    (hr : IsChangePointPartition T N r) (ha1 : 1 ≤ a) (hab : a < b) (hbN : b ≤ N)
    (hinv : ActiveIntervalInv r a b s e) (hlam1 : 1 ≤ lam)
    (hlam3 : 3 * lam ≤ minSpacing N r) :
    ∃ s₀ ∈ leftEndpoints T lam s e,
      IsSingleCpInterval r b s₀ e ∧
      segSpacing r b ≤ 3 * (r b - s₀ + 1) ∧
      segSpacing r b ≤ 3 * (s₀ - r (b - 1)) := by
  set δL := segSpacing r b
  have hδL_ge : 3 * lam ≤ δL :=
    hlam3.trans (minSpacing_le (N := N) (r := r) (by omega) (by omega))
  have hδL3 : 3 ≤ δL := by omega
  have hr_prev_lt : r (b - 1) < r b := by
    have := hr.2.2 (b - 1) (by omega)
    rwa [show b - 1 + 1 = b by omega] at this
  have hδL_eq : r (b - 1) + δL = r b := by
    dsimp only [δL]
    rw [segSpacing_def]
    omega
  have hr_a_le : r a ≤ r (b - 1) := hr.mono (by omega) (by omega)
  have hr_b_lt_T : r b < T := by
    have := hr.2.2 b hbN
    have hle := hr.mono (by omega : b + 1 ≤ N + 1) le_rfl
    rw [hr.2.1] at hle
    exact this.trans_le hle
  let A : ℕ := r (b - 1) + (δL + 2) / 3
  let B : ℕ := r (b - 1) + (2 * δL) / 3
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hAB : A ≤ B := by dsimp only [A, B]; omega
  have hBT : B + 1 ≤ T := by dsimp only [B]; omega
  have hlen : lam ≤ B - A + 1 := by dsimp only [A, B]; omega
  obtain ⟨k, hk1, hkK, hAk, hkB⟩ := exists_leftGridPoint_in_Icc hlam1 hA1 hAB hBT hlen
  set s₀ := leftGridPoint T lam k
  have hs_lt : s < s₀ := by
    have := hinv.2.1
    dsimp only [A] at hAk
    omega
  have hs₀_lt_rb : s₀ < r b := by
    dsimp only [B] at hkB
    omega
  have hs₀_lt_e : s₀ < e := hs₀_lt_rb.trans hinv.2.2.1
  refine ⟨s₀, mem_leftEndpoints_of_gridPoint hk1 hkK hs_lt hs₀_lt_e, ?_, ?_, ?_⟩
  · exact ⟨by dsimp only [A] at hAk; omega, hs₀_lt_rb.le, hinv.2.2.1, hinv.2.2.2.1⟩
  · dsimp only [B] at hkB
    omega
  · dsimp only [A] at hAk
    omega

private lemma npid_isolates_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N lam : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hlam1 : 1 ≤ lam) (hlam3 : 3 * lam ≤ minSpacing N r)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    {C_tilde gamma : ℕ → ℝ} {zeta : ℝ} (hzeta4 : 4 * √(Real.log T) ≤ zeta)
    (hsig_ok : ∀ j, 1 ≤ j → j ≤ N →
      0 ≤ C_tilde j ∧ 0 < gamma j ∧
      C_tilde j / gamma j ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) ∧
      zeta < (C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j) / √6 -
        4 * √(Real.log T)) :
    ∀ d a b s e : ℕ, 1 ≤ a → a ≤ b → b ≤ N → b - a = d → ActiveIntervalInv r a b s e →
      ∃ L_est : List (ℕ × ℕ × ℕ),
        (npid (fun t ↦ X t ω) T s e lam zeta L).Perm (L_est.map Prod.fst) ∧
        L_est.length = b - a + 1 ∧
        (L_est.map Prod.fst).Pairwise (· < ·) ∧
        ∀ (k : ℕ) (hk : k < L_est.length),
          IsSingleCpInterval r (a + k) L_est[k].2.1 L_est[k].2.2 ∧
          zeta < aggregation (fun t ↦ X t ω) T L_est[k].2.1 L_est[k].2.2 L
            (intervalArgmax (fun t ↦ X t ω) T L_est[k].2.1 L_est[k].2.2 L) ∧
          L_est[k].1 = intervalArgmax (fun t ↦ X t ω) T L_est[k].2.1 L_est[k].2.2 L := by
  intro d
  induction d with
  | zero =>
    intro a b s e ha1 hab hbN hsub hinv
    obtain rfl : a = b := by omega
    have hscp_se : IsSingleCpInterval r a s e := ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1⟩
    have hse : s < e := hscp_se.2.1.trans_lt hscp_se.2.2.1
    obtain ⟨hC, hg, hvsig, hzc⟩ := hsig_ok a ha1 hbN
    have hex_se : zeta < aggregation (fun t ↦ X t ω) T s e L
        (intervalArgmax (fun t ↦ X t ω) T s e L) :=
      aggregation_gt_zeta_of_isolating hLaw ha1 hbN hscp_se hinv.2.2.2.2.1 hinv.2.2.2.2.2
        L ω hgood hC hg hvsig hzc
    have he_mem : e ∈ rightEndpoints T lam s e := by
      rw [rightEndpoints_def]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hmem_int : (true, s, e) ∈ interleaveIntervals s e
        (rightEndpoints T lam s e) (leftEndpoints T lam s e) :=
      true_mem_interleaveIntervals _ _ he_mem
    have hfd_ne : firstDetection (fun t ↦ X t ω) T s e lam zeta L ≠ none := by
      intro hnone
      rw [firstDetection_def, List.find?_eq_none] at hnone
      have hbad := hnone (true, s, e) hmem_int
      simp only [decide_eq_true_eq, not_and, not_lt] at hbad
      exact absurd hex_se (not_lt.mpr (hbad hse))
    cases hfd : firstDetection (fun t ↦ X t ω) T s e lam zeta L with
    | none => exact absurd hfd hfd_ne
    | some p =>
      rcases p with ⟨isR, s', e'⟩
      have hpred : s' < e' ∧ zeta < aggregation (fun t ↦ X t ω) T s' e' L
          (intervalArgmax (fun t ↦ X t ω) T s' e' L) := by
        rw [firstDetection_def] at hfd
        simpa only [decide_eq_true_eq] using List.find?_some hfd
      rcases firstDetection_mem_bounds' hse hfd with
        ⟨rfl, hss', _, he'_le⟩ | ⟨rfl, hee', hs'_ge, _⟩
      · rw [hss'] at hpred
        have hra_lt_e' : r a < e' := by
          by_contra hle
          push Not at hle
          set bStar := intervalArgmax (fun t ↦ X t ω) T s e' L
          have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hpred.1
          have hhom := aggregation_le_of_same_segment hLaw ha1 (by omega : a ≤ N + 1)
            hinv.1 hpred.1 hle L ω hgood bStar hbStar.1 hbStar.2
          linarith
        have hscp : IsSingleCpInterval r a s e' :=
          ⟨hinv.1, hinv.2.1, hra_lt_e', he'_le.trans hinv.2.2.2.1⟩
        have hnil : npid (fun t ↦ X t ω) T e' e lam zeta L = [] :=
          npid_eq_nil_of_same_segment hLaw (k := a + 1) (by omega) (by omega)
            (by simp only [Nat.add_sub_cancel]; omega) hinv.2.2.2.1 L ω hgood hzeta4
        set bStar := intervalArgmax (fun t ↦ X t ω) T s e' L
        refine ⟨[(bStar, s, e')], ?_, by simp, List.pairwise_singleton _ _, ?_⟩
        · rw [npid_eq_cons_true hse hfd, hss', hnil]
          exact List.Perm.refl _
        · intro k hk
          obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
          exact ⟨hscp, hpred.2, rfl⟩
      · rw [hee'] at hpred
        have hs'_le_ra : s' ≤ r a := by
          by_contra hlt
          push Not at hlt
          set bStar := intervalArgmax (fun t ↦ X t ω) T s' e L
          have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hpred.1
          have hhom := aggregation_le_of_same_segment hLaw (k := a + 1) (by omega) (by omega)
            (by simp only [Nat.add_sub_cancel]; omega) hpred.1 hinv.2.2.2.1 L ω hgood bStar
            hbStar.1 hbStar.2
          linarith
        have hscp : IsSingleCpInterval r a s' e :=
          ⟨hinv.1.trans hs'_ge, hs'_le_ra, hinv.2.2.1, hinv.2.2.2.1⟩
        have hnil : npid (fun t ↦ X t ω) T s s' lam zeta L = [] :=
          npid_eq_nil_of_same_segment hLaw ha1 (by omega) hinv.1 hs'_le_ra
            L ω hgood hzeta4
        set bStar := intervalArgmax (fun t ↦ X t ω) T s' e L
        refine ⟨[(bStar, s', e)], ?_, by simp, List.pairwise_singleton _ _, ?_⟩
        · rw [npid_eq_cons_false hse hfd, hee', hnil]
          exact List.Perm.refl _
        · intro k hk
          obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
          exact ⟨hscp, hpred.2, rfl⟩
  | succ d ih =>
    intro a b s e ha1 hab hbN hsub hinv
    have hab_lt : a < b := by omega
    have hse : s < e := by
      have := hLaw.1.strictMono hab_lt (by omega)
      have := hinv.2.1
      have := hinv.2.2.1
      omega
    obtain ⟨e₀, he₀_mem, hscp_e₀, hL_e₀, hR_e₀⟩ :=
      exists_rightEndpoint_isolating hLaw.1 ha1 hab_lt hbN hinv hlam1 hlam3
    obtain ⟨s₀, hs₀_mem, hscp_s₀, hL_s₀, hR_s₀⟩ :=
      exists_leftEndpoint_isolating hLaw.1 ha1 hab_lt hbN hinv hlam1 hlam3
    obtain ⟨hCa, hga, hvsiga, hzca⟩ := hsig_ok a ha1 (by omega)
    obtain ⟨hCb, hgb, hvsigb, hzcb⟩ := hsig_ok b (by omega) hbN
    have hex_e₀ : zeta < aggregation (fun t ↦ X t ω) T s e₀ L
        (intervalArgmax (fun t ↦ X t ω) T s e₀ L) :=
      aggregation_gt_zeta_of_isolating hLaw ha1 (by omega) hscp_e₀ hinv.2.2.2.2.1 hL_e₀
        L ω hgood hCa hga hvsiga hzca
    have hex_s₀ : zeta < aggregation (fun t ↦ X t ω) T s₀ e L
        (intervalArgmax (fun t ↦ X t ω) T s₀ e L) :=
      aggregation_gt_zeta_of_isolating hLaw (by omega) hbN hscp_s₀ hL_s₀ hinv.2.2.2.2.2
        L ω hgood hCb hgb hvsigb hzcb
    have he₀_se : s < e₀ := hscp_e₀.2.1.trans_lt hscp_e₀.2.2.1
    have hs₀_se : s₀ < e := hscp_s₀.2.1.trans_lt hscp_s₀.2.2.1
    have hmem_e₀ : (true, s, e₀) ∈ interleaveIntervals s e
        (rightEndpoints T lam s e) (leftEndpoints T lam s e) :=
      true_mem_interleaveIntervals _ _ he₀_mem
    have hfd_ne : firstDetection (fun t ↦ X t ω) T s e lam zeta L ≠ none := by
      intro hnone
      rw [firstDetection_def, List.find?_eq_none] at hnone
      have hbad := hnone (true, s, e₀) hmem_e₀
      simp only [decide_eq_true_eq, not_and, not_lt] at hbad
      exact absurd hex_e₀ (not_lt.mpr (hbad he₀_se))
    cases hfd : firstDetection (fun t ↦ X t ω) T s e lam zeta L with
    | none => exact absurd hfd hfd_ne
    | some p =>
      rcases p with ⟨isR, s', e'⟩
      have hpred : s' < e' ∧ zeta < aggregation (fun t ↦ X t ω) T s' e' L
          (intervalArgmax (fun t ↦ X t ω) T s' e' L) := by
        rw [firstDetection_def] at hfd
        simpa only [decide_eq_true_eq] using List.find?_some hfd
      rcases firstDetection_mem_bounds' hse hfd with
        ⟨rfl, hss', _, _⟩ | ⟨rfl, hee', _, _⟩
      · rw [hss'] at hpred
        have he'_le_e₀ : e' ≤ e₀ :=
          find?_interleave_true_le s e (rightEndpoints T lam s e) (leftEndpoints T lam s e)
            _ (rightEndpoints_pairwise_le T lam s e) he₀_mem
            (by simp only [decide_eq_true_eq]; exact ⟨he₀_se, hex_e₀⟩) hfd
        have hra_lt_e' : r a < e' := by
          by_contra hle
          push Not at hle
          set bStar := intervalArgmax (fun t ↦ X t ω) T s e' L
          have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hpred.1
          have hhom := aggregation_le_of_same_segment hLaw ha1 (by omega) hinv.1 hpred.1 hle
            L ω hgood bStar hbStar.1 hbStar.2
          linarith
        have hscp : IsSingleCpInterval r a s e' :=
          ⟨hinv.1, hinv.2.1, hra_lt_e', he'_le_e₀.trans hscp_e₀.2.2.2⟩
        have hinv_next : ActiveIntervalInv r (a + 1) b e' e := by
          refine ⟨by simp only [Nat.add_sub_cancel]; omega, ?_, hinv.2.2.1, hinv.2.2.2.1,
            ?_, hinv.2.2.2.2.2⟩
          · exact he'_le_e₀.trans hscp_e₀.2.2.2
          · exact hR_e₀.trans (Nat.mul_le_mul_left 3 (by omega))
        obtain ⟨L_rest, hperm, hlen, hpw, hprops⟩ :=
          ih (a + 1) b e' e (by omega) (by omega) hbN (by omega) hinv_next
        set bStar := intervalArgmax (fun t ↦ X t ω) T s e' L
        have hbStar_lt : bStar < e' :=
          (intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hpred.1).2
        refine ⟨(bStar, s, e') :: L_rest, ?_, ?_, ?_, ?_⟩
        · rw [npid_eq_cons_true hse hfd, hss', List.map_cons]
          exact hperm.cons bStar
        · simp only [List.length_cons, hlen]; omega
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun x hx ↦ ?_, hpw⟩
          have hx_mem : x ∈ npid (fun t ↦ X t ω) T e' e lam zeta L := hperm.symm.subset hx
          exact hbStar_lt.trans_le (npid_mem_Ico hx_mem).1
        · intro k hk
          cases k with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            exact ⟨hscp, hpred.2, rfl⟩
          | succ k =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simpa only [List.getElem_cons_succ, show a + (k + 1) = (a + 1) + k by omega]
              using hprops k hk
      · rw [hee'] at hpred
        have hs₀_le_s' : s₀ ≤ s' :=
          find?_interleave_false_ge s e (rightEndpoints T lam s e) (leftEndpoints T lam s e)
            _ (leftEndpoints_pairwise_ge T lam s e) hs₀_mem
            (by simp only [decide_eq_true_eq]; exact ⟨hs₀_se, hex_s₀⟩) hfd
        have hs'_le_rb : s' ≤ r b := by
          by_contra hlt
          push Not at hlt
          set bStar := intervalArgmax (fun t ↦ X t ω) T s' e L
          have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hpred.1
          have hhom := aggregation_le_of_same_segment hLaw (k := b + 1) (by omega) (by omega)
            (by simp only [Nat.add_sub_cancel]; omega) hpred.1 hinv.2.2.2.1 L ω hgood bStar
            hbStar.1 hbStar.2
          linarith
        have hscp : IsSingleCpInterval r b s' e :=
          ⟨hscp_s₀.1.trans hs₀_le_s', hs'_le_rb, hinv.2.2.1, hinv.2.2.2.1⟩
        have hinv_next : ActiveIntervalInv r a (b - 1) s s' := by
          refine ⟨hinv.1, hinv.2.1, ?_, by rwa [show b - 1 + 1 = b by omega],
            hinv.2.2.2.2.1, ?_⟩
          · have := hscp_s₀.1; omega
          · rw [show b - 1 + 1 = b by omega]
            exact hR_s₀.trans (Nat.mul_le_mul_left 3 (by omega))
        obtain ⟨L_rest, hperm, hlen, hpw, hprops⟩ :=
          ih a (b - 1) s s' ha1 (by omega) (by omega) (by omega) hinv_next
        set bStar := intervalArgmax (fun t ↦ X t ω) T s' e L
        have hbStar_ge : s' ≤ bStar :=
          (intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hpred.1).1
        refine ⟨L_rest ++ [(bStar, s', e)], ?_, ?_, ?_, ?_⟩
        · rw [npid_eq_cons_false hse hfd, hee', List.map_append, List.map_singleton]
          exact ((List.perm_append_singleton bStar _).symm).trans (hperm.append_right [bStar])
        · simp only [List.length_append, List.length_singleton, hlen]; omega
        · rw [List.map_append, List.map_singleton, List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
          simp only [List.mem_singleton] at hy
          subst hy
          have hx_mem : x ∈ npid (fun t ↦ X t ω) T s s' lam zeta L := hperm.symm.subset hx
          exact (npid_mem_Ico hx_mem).2.trans_le hbStar_ge
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hk_lt : k < L_rest.length
          · rw [List.getElem_append_left hk_lt]
            exact hprops k hk_lt
          · have hk_eq : k = L_rest.length := by omega
            subst hk_eq
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_singleton]
            have hidx : a + L_rest.length = b := by omega
            rw [hidx]
            exact ⟨hscp, hpred.2, rfl⟩

/-- **Exact-Count Change-Point Isolation (`Steps 1.1, 1.3, 2`):** When `1 ≤ N`, `1 ≤ λ_T`,
`3 * λ_T ≤ δ_T`, `GoodEmpiricalEvent` holds, `4 * √(log T) ≤ ζ_T`, and every change-point's
signal strength strictly exceeds `(ζ_T + 4 * √(log T)) * √6`, `npidSorted` outputs exact
length `N` and each `j`-th sorted estimate (`1 ≤ j ≤ N`) equals `intervalArgmax` on a single-CP
interval `[s_j, e_j]` isolating `r j` whose contrast exceeds `ζ_T`. -/
theorem npidSorted_isolates_of_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N lam : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hN : 1 ≤ N)
    (hlam1 : 1 ≤ lam) (hlam3 : 3 * lam ≤ minSpacing N r)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    {C_tilde gamma : ℕ → ℝ} {zeta : ℝ} (hzeta4 : 4 * √(Real.log T) ≤ zeta)
    (hsig_ok : ∀ j, 1 ≤ j → j ≤ N →
      0 ≤ C_tilde j ∧ 0 < gamma j ∧
      C_tilde j / gamma j ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) ∧
      zeta < (C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j) / √6 -
        4 * √(Real.log T)) :
    (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N ∧
    ∀ j, 1 ≤ j → j ≤ N →
      ∃ s_j e_j, IsSingleCpInterval r j s_j e_j ∧
        zeta < aggregation (fun t ↦ X t ω) T s_j e_j L
          (intervalArgmax (fun t ↦ X t ω) T s_j e_j L) ∧
        ∀ hj : j - 1 < (npidSorted (fun t ↦ X t ω) T lam zeta L).length,
          (npidSorted (fun t ↦ X t ω) T lam zeta L)[j - 1]'hj =
            intervalArgmax (fun t ↦ X t ω) T s_j e_j L := by
  have hinv : ActiveIntervalInv r 1 N 1 T := by
    have hr0 : r 0 = 0 := hLaw.1.1
    have hr1_lt : r 0 < r 1 := hLaw.1.2.2 0 (by omega)
    have hrN_lt : r N < r (N + 1) := hLaw.1.2.2 N le_rfl
    have hrT : r (N + 1) = T := hLaw.1.2.1
    refine ⟨by simp only [Nat.sub_self]; omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [segSpacing_def]; simp only [Nat.sub_self]; omega
    · rw [segSpacing_def]; simp only [Nat.add_sub_cancel]; omega
  obtain ⟨L_est, hperm, hlen, hpw, hprops⟩ :=
    npid_isolates_aux hLaw hlam1 hlam3 L ω hgood hzeta4 hsig_ok (N - 1) 1 N 1 T
      le_rfl hN le_rfl rfl hinv
  have hsorted_eq : npidSorted (fun t ↦ X t ω) T lam zeta L = L_est.map Prod.fst := by
    have hp1 : (npidSorted (fun t ↦ X t ω) T lam zeta L).Pairwise (· ≤ ·) := by
      simpa only [npidSorted_def, decide_eq_true_eq] using
        List.pairwise_mergeSort' (r := (· ≤ ·)) (npid (fun t ↦ X t ω) T 1 T lam zeta L)
    have hp2 : (L_est.map Prod.fst).Pairwise (· ≤ ·) := hpw.imp (fun h ↦ h.le)
    have hperm_s : (npidSorted (fun t ↦ X t ω) T lam zeta L).Perm (L_est.map Prod.fst) :=
      (List.mergeSort_perm _ _).trans hperm
    exact hperm_s.eq_of_pairwise' hp1 hp2
  have hlen_sorted : (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N := by
    rw [hsorted_eq, List.length_map, hlen]
    omega
  refine ⟨hlen_sorted, fun j hj1 hjN ↦ ?_⟩
  have hk_lt : j - 1 < L_est.length := by omega
  obtain ⟨hscp, hagg, hfst⟩ := hprops (j - 1) hk_lt
  rw [show 1 + (j - 1) = j by omega] at hscp
  refine ⟨L_est[j - 1].2.1, L_est[j - 1].2.2, hscp, hagg, fun hj ↦ ?_⟩
  simp only [hsorted_eq, List.getElem_map, hfst]

/-- **Deterministic End-to-End NPID Correctness (`Steps 1.1–1.3, 2`):** Under `GoodEmpiricalEvent`,
uniform signal lower bounds, `132 * √(log T) ≤ ζ_T`, `ζ_T < ...`, and non-bad left/right
peeling at `(m₀ j, C_tilde j / (32 * gamma j))`, `npidSorted` recovers exact change-point count
`N` and satisfies `|r̂_j - r_j| < m₀ j` for every `1 ≤ j ≤ N`. -/
theorem npidSorted_correct_of_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N lam : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hN : 1 ≤ N)
    (hlam1 : 1 ≤ lam) (hlam3 : 3 * lam ≤ minSpacing N r)
    (L : MeanDominantNorm (Fin T)) (ω : Ω) (hgood : GoodEmpiricalEvent P X T ω)
    {C_tilde gamma : ℕ → ℝ} {m₀ : ℕ → ℕ} {zeta : ℝ}
    (hzeta132 : 132 * √(Real.log T) ≤ zeta)
    (hm₀_pos : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ m₀ j)
    (hsig_ok : ∀ j, 1 ≤ j → j ≤ N →
      0 < C_tilde j ∧ 0 < gamma j ∧
      C_tilde j / gamma j ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) ∧
      zeta < (C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j) / √6 -
        4 * √(Real.log T))
    (hpeel : ∀ j, 1 ≤ j → j ≤ N →
      ¬ leftPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω ∧
      ¬ rightPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω) :
    (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N ∧
    ∀ j, 1 ≤ j → j ≤ N → ∀ hj : j - 1 < (npidSorted (fun t ↦ X t ω) T lam zeta L).length,
      (npidSorted (fun t ↦ X t ω) T lam zeta L)[j - 1]'hj - r j < m₀ j ∧
      r j - (npidSorted (fun t ↦ X t ω) T lam zeta L)[j - 1]'hj < m₀ j := by
  have hzeta4 : 4 * √(Real.log T) ≤ zeta :=
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)).trans hzeta132
  obtain ⟨hlen, hiso⟩ := npidSorted_isolates_of_good hLaw hN hlam1 hlam3 L ω hgood hzeta4
    (fun j hj1 hjN ↦ let h := hsig_ok j hj1 hjN; ⟨h.1.le, h.2.1, h.2.2.1, h.2.2.2⟩)
  refine ⟨hlen, fun j hj1 hjN hj ↦ ?_⟩
  obtain ⟨s_j, e_j, hscp, hagg, hget⟩ := hiso j hj1 hjN
  obtain ⟨hC, hg, hvsig, _⟩ := hsig_ok j hj1 hjN
  obtain ⟨hnotL, hnotR⟩ := hpeel j hj1 hjN
  rw [hget hj]
  exact abs_intervalArgmax_sub_lt_of_singleCp hLaw hj1 hjN hscp (hm₀_pos j hj1 hjN)
    L ω hgood hC hg hvsig (hzeta132.trans_lt hagg) hnotL hnotR

end RecursiveIsolation

end Papers.arxiv_2504_21379

end
