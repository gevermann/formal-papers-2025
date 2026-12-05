module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.Defs
public import Papers.arxiv_2509_16802.Volovikov
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Power Necklace Splitting with Bounded Interval Counts

Proves Theorem `thm:Jojic` (`main.tex:368-376`) of Jojić–Panina–Živaljević for continuous
non-additive set functions on unions of intervals in `[0, 1)`, using Volovikov's theorem on the
bounded-multiplicity word complex (`Volovikov.lean`):

- `intervalMeasure` and `isContinuousIntervalSetFn_intervalMeasure`: Lebesgue measure intersected
  with a half-open interval `[a, b)` is continuous on interval unions (also reused in
  `Rounding.lean` to embed indivisible items into `[0, 1)`).
- `jojic_necklace_splitting`: for any prime power `k = p^ν` and `n` continuous set functions `μ_i`,
  there exists an `IntervalPartition k` with at most `n * (k - 1)` cuts where every bundle has
  equal `μ_i`-value and at most `n * (k - 1) / k + 1` intervals.
- `jojic_strict_bound_counterexample`: for `n = 2, k = 2`, the strict inequality `< ⌊n(k-1)/k⌋ + 1`
  printed in `main.tex:374` (contradicted by `≤` on `main.tex:392`) fails for explicit continuous
  probability measures `μ₀, μ₁`.
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Interval Measures and Continuity on Interval Partitions -/

/-- Lebesgue measure of the intersection of a set `S ⊆ ℝ` with `[a, b)`, as a real number. -/
noncomputable def intervalMeasure (a b : ℝ) (S : Set ℝ) : ℝ :=
  (MeasureTheory.volume (S ∩ Set.Ico a b)).toReal

/-- Closed form for `intervalMeasure a b` on a single half-open interval `[c, d)`. -/
theorem intervalMeasure_Ico (a b c d : ℝ) :
    intervalMeasure a b (Set.Ico c d) = max 0 (min d b - max c a) := by
  unfold intervalMeasure
  rw [Set.Ico_inter_Ico, Real.volume_Ico]
  rcases le_total 0 (min d b - max c a) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

/-- `intervalMeasure a b S` is always nonnegative. -/
theorem intervalMeasure_nonneg (a b : ℝ) (S : Set ℝ) : 0 ≤ intervalMeasure a b S :=
  ENNReal.toReal_nonneg

/-- If `[a, b) ⊆ S` with `a ≤ b`, then `intervalMeasure a b S = b - a`. -/
theorem intervalMeasure_of_Ico_subset {a b : ℝ} (hab : a ≤ b) {S : Set ℝ}
    (hsub : Set.Ico a b ⊆ S) :
    intervalMeasure a b S = b - a := by
  unfold intervalMeasure
  rw [Set.inter_eq_right.mpr hsub, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- `intervalMeasure a b` sums additively over the `k` bundles of an `IntervalPartition k`. -/
theorem intervalMeasure_iUnion_bundles {k : ℕ} (P : IntervalPartition k) (a b : ℝ) :
    ∑ ℓ : Fin k, intervalMeasure a b (P.bundle ℓ) = intervalMeasure a b (Set.Ico 0 1) := by
  unfold intervalMeasure
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      fun ℓ ↦ P.bundle ℓ ∩ Set.Ico a b := by
    intro ℓ₁ _ ℓ₂ _ hne
    exact (P.pairwiseDisjoint_bundle hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ ℓ ∈ (Finset.univ : Finset (Fin k)),
      MeasurableSet (P.bundle ℓ ∩ Set.Ico a b) := fun ℓ _ ↦ by
    rw [IntervalPartition.bundle_eq_biUnion]
    exact (Finset.measurableSet_biUnion _ fun _ _ ↦ by
      rw [IntervalPartition.piece_eq_Ico]; exact measurableSet_Ico).inter measurableSet_Ico
  have hfin : ∀ ℓ ∈ (Finset.univ : Finset (Fin k)),
      MeasureTheory.volume (P.bundle ℓ ∩ Set.Ico a b) ≠ ⊤ := fun ℓ _ ↦ by
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono Set.inter_subset_right)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.toReal_sum hfin, ← MeasureTheory.measure_biUnion_finset hdisj hmeas]
  congr 2
  rw [← Set.iUnion₂_inter]
  congr 1
  rw [← P.iUnion_bundle_eq_Ico]
  ext x
  simp

/-- `intervalMeasure a b` of a bundle equals the sum over the pieces assigned to that bundle. -/
theorem intervalMeasure_bundle_eq_sum {k : ℕ} (P : IntervalPartition k) (ℓ : Fin k) (a b : ℝ) :
    intervalMeasure a b (P.bundle ℓ) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (P.numCuts + 1) ↦ P.assign r = ℓ),
        intervalMeasure a b (P.piece r) := by
  rw [IntervalPartition.bundle_eq_biUnion]
  unfold intervalMeasure
  rw [Set.iUnion₂_inter]
  have hdisj : ((Finset.univ.filter fun r ↦ P.assign r = ℓ) : Set (Fin (P.numCuts + 1)))
      |>.PairwiseDisjoint fun r ↦ P.piece r ∩ Set.Ico a b := by
    intro r₁ _ r₂ _ hne
    exact (P.pairwiseDisjoint_piece hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ r ∈ Finset.univ.filter (fun r ↦ P.assign r = ℓ),
      MeasurableSet (P.piece r ∩ Set.Ico a b) := fun _ _ ↦
    measurableSet_Ico.inter measurableSet_Ico
  have hfin : ∀ r ∈ Finset.univ.filter (fun r ↦ P.assign r = ℓ),
      MeasureTheory.volume (P.piece r ∩ Set.Ico a b) ≠ ⊤ := fun _ _ ↦ by
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono Set.inter_subset_right)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum hfin]

private theorem pairwiseDisjoint_prefixCut_Ico {d : ℕ} {t : Fin (d + 1) → ℝ}
    (ht : ∀ a, 0 ≤ t a) :
    Pairwise fun j₁ j₂ : Fin (d + 1) ↦
      Disjoint (Set.Ico (prefixCut t j₁.castSucc) (prefixCut t j₁.succ))
        (Set.Ico (prefixCut t j₂.castSucc) (prefixCut t j₂.succ)) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcut : prefixCut t j₁.succ ≤ prefixCut t j₂.castSucc := prefixCut_mono ht hlt
    linarith [hx₁.2, hx₂.1]
  · have hcut : prefixCut t j₂.succ ≤ prefixCut t j₁.castSucc := prefixCut_mono ht hgt
    linarith [hx₂.2, hx₁.1]

/-- Closed form for `intervalMeasure a b` on any finite union of prefix-cut intervals. -/
theorem intervalMeasure_biUnion_prefixCut {d : ℕ} (a b : ℝ) (J : Finset (Fin (d + 1)))
    {t : Fin (d + 1) → ℝ} (ht : ∀ i, 0 ≤ t i) :
    intervalMeasure a b (⋃ j ∈ J, Set.Ico (prefixCut t j.castSucc) (prefixCut t j.succ)) =
      ∑ j ∈ J, max 0 (min (prefixCut t j.succ) b - max (prefixCut t j.castSucc) a) := by
  unfold intervalMeasure
  rw [Set.iUnion₂_inter]
  have hdisj : (J : Set (Fin (d + 1))).PairwiseDisjoint fun j ↦
      Set.Ico (prefixCut t j.castSucc) (prefixCut t j.succ) ∩ Set.Ico a b := by
    intro j₁ _ j₂ _ hne
    exact ((pairwiseDisjoint_prefixCut_Ico ht) hne).mono Set.inter_subset_left
      Set.inter_subset_left
  have hmeas : ∀ j ∈ J,
      MeasurableSet (Set.Ico (prefixCut t j.castSucc) (prefixCut t j.succ) ∩ Set.Ico a b) :=
    fun _ _ ↦ measurableSet_Ico.inter measurableSet_Ico
  rw [MeasureTheory.measure_biUnion_finset hdisj hmeas]
  have hfin : ∀ j ∈ J,
      MeasureTheory.volume
        (Set.Ico (prefixCut t j.castSucc) (prefixCut t j.succ) ∩ Set.Ico a b) ≠ ⊤ := by
    intro j _
    rw [Set.Ico_inter_Ico, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa [intervalMeasure] using
    intervalMeasure_Ico a b (prefixCut t j.castSucc) (prefixCut t j.succ)

/-- `intervalMeasure a b` is a continuous set function on unions of intervals in `[0, 1)`. -/
theorem isContinuousIntervalSetFn_intervalMeasure (a b : ℝ) :
    IsContinuousIntervalSetFn (intervalMeasure a b) := by
  intro d J
  have heq : (fun t : probSimplex (d + 1) ↦
        intervalMeasure a b
          (⋃ j ∈ J, Set.Ico (prefixCut t.1 j.castSucc) (prefixCut t.1 j.succ))) =
      fun t : probSimplex (d + 1) ↦
        ∑ j ∈ J, max 0 (min (prefixCut t.1 j.succ) b - max (prefixCut t.1 j.castSucc) a) := by
    funext t
    exact intervalMeasure_biUnion_prefixCut a b J t.2.1
  rw [heq]
  have hterm : ∀ j : Fin (d + 1),
      Continuous fun t : probSimplex (d + 1) ↦
        max (0 : ℝ) (min (prefixCut t.1 j.succ) b - max (prefixCut t.1 j.castSucc) a) := by
    intro j
    have h1 : Continuous fun t : probSimplex (d + 1) ↦ prefixCut t.1 j.succ :=
      (continuous_prefixCut j.succ).comp continuous_subtype_val
    have h2 : Continuous fun t : probSimplex (d + 1) ↦ prefixCut t.1 j.castSucc :=
      (continuous_prefixCut j.castSucc).comp continuous_subtype_val
    exact continuous_const.max ((h1.min continuous_const).sub (h2.max continuous_const))
  exact Finset.induction_on J
    (by simpa using (continuous_const : Continuous fun _ : probSimplex (d + 1) ↦ (0 : ℝ)))
    fun j s hj ih ↦ ((hterm j).add ih).congr fun t ↦ by simp [Finset.sum_insert hj]

/-! ### 2. Word-Complex Bundle Map and Face Compatibility -/

private def wordBundle {G : Type} [DecidableEq G] {D r q : ℕ}
    (σ : (wordSimplicialSet G D r).Simplex q) (t : Fin (q + 1) → ℝ) (g : G) : Set ℝ :=
  ⋃ a ∈ Finset.univ.filter (fun a : Fin (q + 1) ↦ σ.word a = g),
    Set.Ico (prefixCut t a.castSucc) (prefixCut t a.succ)

private theorem prefixCut_const_of_zero_range {d : ℕ} (s : Fin (d + 1) → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ d + 1)
    (hz : ∀ k : Fin (d + 1), a ≤ k.val → k.val < b → s k = 0) :
    prefixCut s ⟨b, by omega⟩ = prefixCut s ⟨a, by omega⟩ := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b' ih =>
    by_cases hlt : a ≤ b'
    · have hsucc : (⟨b' + 1, by omega⟩ : Fin (d + 2)) = (⟨b', by omega⟩ : Fin (d + 1)).succ :=
        Fin.ext rfl
      have hcast : (⟨b', by omega⟩ : Fin (d + 1)).castSucc = (⟨b', by omega⟩ : Fin (d + 2)) :=
        Fin.ext rfl
      rw [hsucc, prefixCut_succ, hcast, hz ⟨b', by omega⟩ hlt (by simp), add_zero]
      exact ih hlt (by omega) fun k hk1 hk2 ↦ hz k hk1 (by omega)
    · have heq : a = b' + 1 := by omega
      subst heq; rfl

private theorem prefixCut_pushSimplex_castSucc {p q : ℕ} (β : Fin (p + 1) ↪o Fin (q + 1))
    (t : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    prefixCut (pushSimplex β t) (β i).castSucc = prefixCut t i.castSucc := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    have h0 : (⟨0, hn⟩ : Fin (p + 1)).castSucc = 0 := Fin.ext rfl
    rw [h0, prefixCut_zero]
    have hzero : ∀ k : Fin (q + 1), 0 ≤ k.val → k.val < (β ⟨0, hn⟩).val →
        pushSimplex β t k = 0 := fun k _ hk ↦
      pushSimplex_apply_of_notMem β t fun a heq ↦ by
        have hle : β ⟨0, hn⟩ ≤ β a := β.monotone (Fin.zero_le a)
        rw [heq] at hle
        exact not_le.mpr hk (Fin.le_def.mp hle)
    have hcast : (β ⟨0, hn⟩).castSucc = ⟨(β ⟨0, hn⟩).val, by omega⟩ := Fin.ext rfl
    rw [hcast, prefixCut_const_of_zero_range (pushSimplex β t) (Nat.zero_le _)
      (by omega) hzero]
    exact prefixCut_zero _
  | succ n ih =>
    let i₀ : Fin (p + 1) := ⟨n, by omega⟩
    let i₁ : Fin (p + 1) := ⟨n + 1, hn⟩
    have hi_lt : i₀ < i₁ := Fin.lt_def.mpr (by simp [i₀, i₁])
    have hβ_lt : (β i₀).val < (β i₁).val := Fin.lt_def.mp (β.strictMono hi_lt)
    have hzero : ∀ k : Fin (q + 1), (β i₀).val + 1 ≤ k.val → k.val < (β i₁).val →
        pushSimplex β t k = 0 := fun k hk1 hk2 ↦
      pushSimplex_apply_of_notMem β t fun a heq ↦ by
        by_cases ha : a.val ≤ n
        · have hle : β a ≤ β i₀ := β.monotone (Fin.le_def.mpr ha)
          rw [heq] at hle
          have := Fin.le_def.mp hle
          omega
        · have hle : β i₁ ≤ β a := β.monotone (Fin.le_def.mpr (by change n + 1 ≤ a.val; omega))
          rw [heq] at hle
          have := Fin.le_def.mp hle
          omega
    have hcast1 : (β i₁).castSucc = ⟨(β i₁).val, by omega⟩ := Fin.ext rfl
    have hsucc0 : (⟨(β i₀).val + 1, by omega⟩ : Fin (q + 2)) = (β i₀).succ := Fin.ext rfl
    have hstep : i₁.castSucc = i₀.succ := Fin.ext rfl
    change prefixCut (pushSimplex β t) (β i₁).castSucc = prefixCut t i₁.castSucc
    rw [hcast1, prefixCut_const_of_zero_range (pushSimplex β t) hβ_lt (by omega) hzero,
      hsucc0, prefixCut_succ, pushSimplex_apply_image, ih (by omega), hstep, prefixCut_succ]

private theorem prefixCut_pushSimplex_succ {p q : ℕ} (β : Fin (p + 1) ↪o Fin (q + 1))
    (t : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    prefixCut (pushSimplex β t) (β i).succ = prefixCut t i.succ := by
  rw [prefixCut_succ, prefixCut_succ, prefixCut_pushSimplex_castSucc, pushSimplex_apply_image]

private theorem wordBundle_map_eq {G : Type} [DecidableEq G] {D r p q : ℕ}
    (β : Fin (p + 1) ↪o Fin (q + 1)) (σ : (wordSimplicialSet G D r).Simplex q)
    (t : Fin (p + 1) → ℝ) (g : G) :
    wordBundle ((wordSimplicialSet G D r).map β σ) t g =
      wordBundle σ (pushSimplex β t) g := by
  ext x
  simp only [wordBundle, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, hword, hx⟩
    refine ⟨β a, hword, ?_⟩
    rwa [prefixCut_pushSimplex_castSucc, prefixCut_pushSimplex_succ]
  · rintro ⟨b, hword, hx⟩
    have hlt : prefixCut (pushSimplex β t) b.castSucc < prefixCut (pushSimplex β t) b.succ :=
      lt_of_le_of_lt hx.1 hx.2
    rw [prefixCut_succ] at hlt
    have hpos : pushSimplex β t b ≠ 0 := by linarith
    have hex : ∃ a : Fin (p + 1), β a = b := by
      by_contra hno
      push Not at hno
      exact hpos (pushSimplex_apply_of_notMem β t hno)
    obtain ⟨a, rfl⟩ := hex
    refine ⟨a, hword, ?_⟩
    rwa [← prefixCut_pushSimplex_castSucc, ← prefixCut_pushSimplex_succ]

private theorem wordBundle_act_eq {G : Type} [AddCommGroup G] [DecidableEq G] {D r q : ℕ}
    (h : G) (σ : (wordSimplicialSet G D r).Simplex q) (t : Fin (q + 1) → ℝ) (g : G) :
    wordBundle ((wordFreeGAction G D r).act h σ) t g = wordBundle σ t (g - h) := by
  ext x
  simp only [wordBundle, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, hword, hx⟩
    refine ⟨a, ?_, hx⟩
    change h + σ.word a = g at hword
    rw [← hword]
    abel
  · rintro ⟨a, hword, hx⟩
    refine ⟨a, ?_, hx⟩
    change h + σ.word a = g
    rw [hword]
    abel

/-! ### 3. Discrete Fourier Inversion on `(ZMod p)^ν` -/

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private def realChar {ν : ℕ} (γ g : Fin ν → ZMod 2) : ℝ :=
  if zmodDot γ g = 0 then 1 else -1

private theorem realChar_add_right {ν : ℕ} (γ u v : Fin ν → ZMod 2) :
    realChar γ (u + v) = realChar γ u * realChar γ v := by
  unfold realChar
  rw [zmodDot_add]
  rcases zmod2_cases (zmodDot γ u) with ha | ha <;>
    rcases zmod2_cases (zmodDot γ v) with hb | hb <;>
    simp [ha, hb]
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]

private theorem realChar_add_left {ν : ℕ} (γ₁ γ₂ u : Fin ν → ZMod 2) :
    realChar (γ₁ + γ₂) u = realChar γ₁ u * realChar γ₂ u := by
  unfold realChar
  rw [zmodDot_add_left]
  rcases zmod2_cases (zmodDot γ₁ u) with ha | ha <;>
    rcases zmod2_cases (zmodDot γ₂ u) with hb | hb <;>
    simp [ha, hb]
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]

private theorem sum_realChar_eq_zero {ν : ℕ} {u : Fin ν → ZMod 2} (hu : u ≠ 0) :
    ∑ γ : Fin ν → ZMod 2, realChar γ u = 0 := by
  have hex : ∃ idx : Fin ν, u idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨idx, hidx⟩ := hex
  have hidx1 : u idx = 1 := (zmod2_cases (u idx)).resolve_left hidx
  let e : Fin ν → ZMod 2 := Pi.single idx 1
  have hdot : zmodDot e u = 1 := by
    simp [e, zmodDot_single_left, hidx1]
  have hshift : ∑ γ : Fin ν → ZMod 2, realChar γ u =
      ∑ γ : Fin ν → ZMod 2, realChar (γ + e) u :=
    (Fintype.sum_equiv (Equiv.addRight e) (fun γ ↦ realChar (γ + e) u)
      (fun γ ↦ realChar γ u) fun _ ↦ rfl).symm
  have hneg : ∑ γ : Fin ν → ZMod 2, realChar (γ + e) u =
      -(∑ γ : Fin ν → ZMod 2, realChar γ u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [realChar_add_left]
    have he : realChar e u = -1 := by
      unfold realChar
      rw [hdot]
      norm_num
    rw [he]
    ring
  linarith

private theorem fourier_const_two {ν : ℕ} (f : (Fin ν → ZMod 2) → ℝ)
    (hzero : ∀ γ : Fin ν → ZMod 2, γ ≠ 0 → ∑ g : Fin ν → ZMod 2, realChar γ g * f g = 0)
    (g₁ g₂ : Fin ν → ZMod 2) :
    f g₁ = f g₂ := by
  let G := Fin ν → ZMod 2
  have heval : ∀ h : G, ((Fintype.card G : ℕ) : ℝ) * f h = ∑ g : G, f g := by
    intro h
    have hlhs : ∑ γ : G, realChar γ h * (∑ g : G, realChar γ g * f g) = ∑ g : G, f g := by
      rw [Finset.sum_eq_single (0 : G)]
      · have h0 : ∀ x : G, realChar 0 x = 1 := fun x ↦ by
          unfold realChar; rw [zmodDot_zero_left]; simp
        simp [h0]
      · intro γ _ hne
        rw [hzero γ hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hrhs : ∑ γ : G, realChar γ h * (∑ g : G, realChar γ g * f g) =
        ((Fintype.card G : ℕ) : ℝ) * f h := by
      calc ∑ γ : G, realChar γ h * (∑ g : G, realChar γ g * f g)
          = ∑ γ : G, ∑ g : G, realChar γ (h + g) * f g := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [realChar_add_right]; ring
        _ = ∑ g : G, (∑ γ : G, realChar γ (h + g)) * f g := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ((Fintype.card G : ℕ) : ℝ) * f h := by
            rw [Finset.sum_eq_single h]
            · have hhh : h + h = 0 := by
                funext i
                change h i + h i = 0
                rcases zmod2_cases (h i) with hi | hi
                · rw [hi]; decide
                · rw [hi]; decide
              rw [hhh]
              have h1 : ∀ γ : G, realChar γ 0 = 1 := fun γ ↦ by
                unfold realChar; rw [zmodDot_zero_right]; simp
              simp [h1]
            · intro g _ hne
              have hnz : h + g ≠ 0 := by
                intro h0
                apply hne
                funext i
                have hi := congrFun h0 i
                change h i + g i = 0 at hi
                rcases zmod2_cases (h i) with ha | ha <;>
                  rcases zmod2_cases (g i) with hb | hb <;>
                  simp [ha, hb] at hi ⊢
              rw [sum_realChar_eq_zero hnz, zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
    linarith
  have hcard : ((Fintype.card G : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard ((heval g₁).trans (heval g₂).symm)

private noncomputable def expZ (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp ((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) * Complex.I)

private theorem expZ_zero (p : ℕ) : expZ p 0 = 1 := by
  unfold expZ
  simp

private theorem expZ_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    expZ p (a + b) = expZ p a * expZ p b := by
  unfold expZ
  rw [← Complex.exp_add]
  have hp_pos : (0 : ℕ) < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : a.val + b.val = (a + b).val + p * ((a.val + b.val) / p) := by
    rw [ZMod.val_add]
    exact (Nat.mod_add_div (a.val + b.val) p).symm
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hval
  have hexp_arg :
      (2 * (Real.pi : ℂ) * (a.val : ℂ) / (p : ℂ)) * Complex.I +
        (2 * (Real.pi : ℂ) * (b.val : ℂ) / (p : ℂ)) * Complex.I =
      (2 * (Real.pi : ℂ) * ((a + b).val : ℂ) / (p : ℂ)) * Complex.I +
        (((a.val + b.val) / p : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 : (2 * (Real.pi : ℂ) * (a.val : ℂ) / (p : ℂ)) * Complex.I +
        (2 * (Real.pi : ℂ) * (b.val : ℂ) / (p : ℂ)) * Complex.I =
        (2 * (Real.pi : ℂ) * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ)) * Complex.I := by ring
    rw [h1, hcast]
    field_simp [hp_ne]
  push_cast
  rw [hexp_arg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem star_expZ (p : ℕ) [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (expZ p a) = expZ p (-a) := by
  have hmul : expZ p a * expZ p (-a) = 1 := by
    rw [← expZ_add, add_neg_cancel, expZ_zero]
  have hconj : starRingEnd ℂ (expZ p a) = (expZ p a)⁻¹ := by
    unfold expZ
    rw [← Complex.exp_conj, map_mul, map_div₀, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat, Complex.conj_I, ← Complex.exp_neg]
    congr 1
    ring
  rw [hconj]
  exact inv_eq_of_mul_eq_one_right hmul

private theorem expZ_one_ne_one (p : ℕ) [Fact p.Prime] : expZ p 1 ≠ 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold expZ
  rw [ZMod.val_one p]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreal : (2 * Real.pi * (1 : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi) := by
    have h1 := mul_right_cancel₀ hI (by simpa [mul_assoc] using hk :
      (2 * (Real.pi : ℂ) * ((1 : ℕ) : ℂ) / (p : ℂ)) * Complex.I =
        ((k : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I)
    simpa using h1
  have hreal' : (2 * Real.pi * 1 / (p : ℝ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hreal
  have hk_eq : (1 : ℝ) / (p : ℝ) = (k : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2pi
    calc (1 : ℝ) / (p : ℝ) * (2 * Real.pi) = 2 * Real.pi * 1 / (p : ℝ) := by ring
      _ = (k : ℝ) * (2 * Real.pi) := hreal'
  have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hk_eq]; positivity
  have h1 : (k : ℝ) < 1 := by
    rw [← hk_eq, div_lt_one (by positivity : (0 : ℝ) < (p : ℝ))]
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp2
    linarith
  have hk_gt : (0 : ℤ) < k := Int.cast_pos.mp h0
  have hk_lt : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using h1)
  omega

private noncomputable def complexChar (p : ℕ) {ν : ℕ} (γ g : Fin ν → ZMod p) : ℂ :=
  expZ p (zmodDot γ g)

private theorem complexChar_add_right (p : ℕ) [NeZero p] {ν : ℕ} (γ u v : Fin ν → ZMod p) :
    complexChar p γ (u + v) = complexChar p γ u * complexChar p γ v := by
  unfold complexChar
  rw [zmodDot_add, expZ_add]

private theorem complexChar_add_left (p : ℕ) [NeZero p] {ν : ℕ} (γ₁ γ₂ u : Fin ν → ZMod p) :
    complexChar p (γ₁ + γ₂) u = complexChar p γ₁ u * complexChar p γ₂ u := by
  unfold complexChar
  rw [zmodDot_add_left, expZ_add]

private theorem sum_complexChar_eq_zero (p : ℕ) [Fact p.Prime] {ν : ℕ} {u : Fin ν → ZMod p}
    (hu : u ≠ 0) :
    ∑ γ : Fin ν → ZMod p, complexChar p γ u = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hex : ∃ idx : Fin ν, u idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  obtain ⟨idx, hidx⟩ := hex
  let e : Fin ν → ZMod p := Pi.single idx (u idx)⁻¹
  have hdot : zmodDot e u = 1 := by
    simp [e, zmodDot_single_left, inv_mul_cancel₀ hidx]
  set S := ∑ γ : Fin ν → ZMod p, complexChar p γ u
  have hshift : S = ∑ γ : Fin ν → ZMod p, complexChar p (γ + e) u :=
    (Fintype.sum_equiv (Equiv.addRight e) (fun γ ↦ complexChar p (γ + e) u)
      (fun γ ↦ complexChar p γ u) fun _ ↦ rfl).symm
  have hmul : ∑ γ : Fin ν → ZMod p, complexChar p (γ + e) u = expZ p 1 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [complexChar_add_left, show complexChar p e u = expZ p 1 by unfold complexChar; rw [hdot]]
    ring
  have hzero : (1 - expZ p 1) * S = 0 := by linear_combination hshift + hmul
  have hne : (1 : ℂ) - expZ p 1 ≠ 0 := sub_ne_zero.mpr (expZ_one_ne_one p).symm
  exact (mul_eq_zero.mp hzero).resolve_left hne

private theorem fourier_const_odd (p : ℕ) [Fact p.Prime] {ν : ℕ} (f : (Fin ν → ZMod p) → ℝ)
    (hzero : ∀ γ : Fin ν → ZMod p, γ ≠ 0 →
      ∑ g : Fin ν → ZMod p, complexChar p γ g * (f g : ℂ) = 0)
    (g₁ g₂ : Fin ν → ZMod p) :
    f g₁ = f g₂ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let G := Fin ν → ZMod p
  have heval : ∀ h : G, ((Fintype.card G : ℕ) : ℂ) * (f h : ℂ) = ∑ g : G, (f g : ℂ) := by
    intro h
    have hlhs : ∑ γ : G, complexChar p γ (-h) * (∑ g : G, complexChar p γ g * (f g : ℂ)) =
        ∑ g : G, (f g : ℂ) := by
      rw [Finset.sum_eq_single (0 : G)]
      · have h0 : ∀ x : G, complexChar p 0 x = 1 := fun x ↦ by
          unfold complexChar; rw [zmodDot_zero_left, expZ_zero]
        simp [h0]
      · intro γ _ hne
        rw [hzero γ hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hrhs : ∑ γ : G, complexChar p γ (-h) * (∑ g : G, complexChar p γ g * (f g : ℂ)) =
        ((Fintype.card G : ℕ) : ℂ) * (f h : ℂ) := by
      calc ∑ γ : G, complexChar p γ (-h) * (∑ g : G, complexChar p γ g * (f g : ℂ))
          = ∑ γ : G, ∑ g : G, complexChar p γ (g - h) * (f g : ℂ) := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [sub_eq_add_neg, complexChar_add_right]; ring
        _ = ∑ g : G, (∑ γ : G, complexChar p γ (g - h)) * (f g : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ((Fintype.card G : ℕ) : ℂ) * (f h : ℂ) := by
            rw [Finset.sum_eq_single h]
            · rw [sub_self]
              have h1 : ∀ γ : G, complexChar p γ 0 = 1 := fun γ ↦ by
                unfold complexChar; rw [zmodDot_zero_right, expZ_zero]
              simp [h1]
            · intro g _ hne
              rw [sum_complexChar_eq_zero p (sub_ne_zero.mpr hne), zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [← hrhs, hlhs]
  have hcard : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Complex.ofReal_injective (mul_left_cancel₀ hcard ((heval g₁).trans (heval g₂).symm))

/-! ### 4. Half-Set of Nonzero Characters for Odd Primes -/

private def IsPosChar (p : ℕ) {ν : ℕ} (γ : Fin ν → ZMod p) : Prop :=
  ∃ i : Fin ν, (∀ j : Fin ν, j < i → γ j = 0) ∧ 0 < (γ i).val ∧ 2 * (γ i).val < p

private theorem isPosChar_ne_zero {p ν : ℕ} {γ : Fin ν → ZMod p} (h : IsPosChar p γ) : γ ≠ 0 := by
  obtain ⟨i, _, hpos, _⟩ := h
  intro h0
  rw [h0] at hpos
  simp at hpos

private theorem isPosChar_neg_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {ν : ℕ}
    {γ : Fin ν → ZMod p} (hγ : γ ≠ 0) :
    IsPosChar p (-γ) ↔ ¬ IsPosChar p γ := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hodd : p % 2 = 1 := by
    have := hp_prime.eq_two_or_odd
    rcases this with rfl | hodd
    · exact absurd rfl hp
    · exact hodd
  have hex : ∃ i : Fin ν, γ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hγ (funext hall)
  let S : Finset (Fin ν) := Finset.univ.filter fun i ↦ γ i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := S.min' hS
  have hi₀_ne : γ i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hi₀_min : ∀ j : Fin ν, j < i₀ → γ j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact absurd (Finset.min'_le S j hmem) (not_le.mpr hj)
  have hval_pos : 0 < (γ i₀).val :=
    Nat.pos_of_ne_zero fun h0 ↦ hi₀_ne ((ZMod.val_eq_zero (γ i₀)).mp h0)
  have hval_lt : (γ i₀).val < p := ZMod.val_lt (γ i₀)
  have hneg_val : (-γ i₀).val = p - (γ i₀).val := by
    rw [ZMod.neg_val]
    exact ite_eq_right hi₀_ne
  have hiff : ∀ (u : Fin ν → ZMod p), (∀ j < i₀, u j = 0) → u i₀ ≠ 0 →
      (IsPosChar p u ↔ 2 * (u i₀).val < p) := by
    intro u hmin hne
    constructor
    · rintro ⟨i, himin, hipos, hilt⟩
      have hi_eq : i = i₀ := by
        rcases lt_trichotomy i i₀ with hlt | rfl | hgt
        · exfalso
          have := hmin i hlt
          rw [this] at hipos
          simp at hipos
        · rfl
        · exfalso
          exact hne (himin i₀ hgt)
      rwa [← hi_eq]
    · intro hlt
      exact ⟨i₀, hmin, Nat.pos_of_ne_zero fun h0 ↦ hne ((ZMod.val_eq_zero _).mp h0), hlt⟩
  have hpos_iff := hiff γ hi₀_min hi₀_ne
  have hneg_min : ∀ j < i₀, (-γ) j = 0 := fun j hj ↦ by
    change -(γ j) = 0; rw [hi₀_min j hj, neg_zero]
  have hneg_ne : (-γ) i₀ ≠ 0 := neg_ne_zero.mpr hi₀_ne
  have hneg_iff := hiff (-γ) hneg_min hneg_ne
  rw [hpos_iff, hneg_iff]
  change 2 * (-γ i₀).val < p ↔ ¬ 2 * (γ i₀).val < p
  rw [hneg_val]
  omega

private theorem card_isPosChar (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (ν : ℕ)
    [DecidablePred (IsPosChar p (ν := ν))] :
    2 * Fintype.card {γ : Fin ν → ZMod p // IsPosChar p γ} =
      Fintype.card (Fin ν → ZMod p) - 1 := by
  let G := Fin ν → ZMod p
  let e : {γ : G // IsPosChar p γ} ≃ {γ : G // γ ≠ 0 ∧ ¬ IsPosChar p γ} :=
    { toFun := fun ⟨γ, hγ⟩ ↦
        ⟨-γ, neg_ne_zero.mpr (isPosChar_ne_zero hγ),
          fun hneg ↦ ((isPosChar_neg_iff p hp (isPosChar_ne_zero hγ)).mp hneg) hγ⟩
      invFun := fun ⟨γ, hne, hnot⟩ ↦
        ⟨-γ, (isPosChar_neg_iff p hp hne).mpr hnot⟩
      left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (neg_neg γ)
      right_inv := fun ⟨γ, _, _⟩ ↦ Subtype.ext (neg_neg γ) }
  have hcard_eq : Fintype.card {γ : G // IsPosChar p γ} =
      Fintype.card {γ : G // γ ≠ 0 ∧ ¬ IsPosChar p γ} := Fintype.card_congr e
  have hnz_card : Fintype.card {γ : G // γ ≠ 0} = Fintype.card G - 1 := by
    rw [Fintype.card_subtype_compl,
      show Fintype.card {γ : G // γ = 0} = 1 from Fintype.card_unique]
  have hsplit : Fintype.card {γ : G // γ ≠ 0} =
      Fintype.card {γ : G // IsPosChar p γ} +
        Fintype.card {γ : G // γ ≠ 0 ∧ ¬ IsPosChar p γ} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter fun γ : G ↦ IsPosChar p γ)
        (Finset.univ.filter fun γ : G ↦ γ ≠ 0 ∧ ¬ IsPosChar p γ) := by
      rw [Finset.disjoint_filter]
      intro γ _ h1 h2; exact h2.2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hne
      by_cases hpγ : IsPosChar p γ
      · left; exact hpγ
      · right; exact ⟨hne, hpγ⟩
    · rintro (hpos | ⟨hne, _⟩)
      · exact isPosChar_ne_zero hpos
      · exact hne
  rw [← hnz_card, hsplit, two_mul]
  congr 1

/-! ### 5. Prime-Power Necklace Splitting (`thm:Jojic`, repaired) -/

private theorem continuousOn_of_continuous_subtype {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {s : Set α} {f : α → β} (hf : Continuous fun x : s ↦ f x.1) :
    ContinuousOn f s :=
  continuousOn_iff_continuous_domRestrict.mpr hf

private theorem continuousOn_pi_fin {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {M : ℕ} {s : Set α} {f : α → Fin M → β}
    (hf : ∀ j : Fin M, ContinuousOn (fun x ↦ f x j) s) :
    ContinuousOn f s :=
  continuousOn_pi.mpr hf

private theorem continuousOn_sum_fin {α R : Type*} [TopologicalSpace α] [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] {ι : Type*} (S : Finset ι) {s : Set α} {f : ι → α → R}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α ↦ (0 : R)) s)
  | insert a t ha ih =>
    have ha' := hf a (Finset.mem_insert_self a t)
    have ht' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (ha'.add ht').congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

private def wordToPartition {G : Type} [DecidableEq G] {k D r q : ℕ}
    (eG : G ≃ Fin k) (σ : (wordSimplicialSet G D r).Simplex q)
    {t : Fin (q + 1) → ℝ} (ht : t ∈ probSimplex (q + 1)) : IntervalPartition k where
  numCuts := q
  cuts := prefixCut t
  cuts_zero := prefixCut_zero t
  cuts_last := prefixCut_last ht
  cuts_mono := prefixCut_mono ht.1
  assign a := eG (σ.word a)

private theorem wordToPartition_bundle {G : Type} [DecidableEq G] {k D r q : ℕ}
    (eG : G ≃ Fin k) (σ : (wordSimplicialSet G D r).Simplex q)
    {t : Fin (q + 1) → ℝ} (ht : t ∈ probSimplex (q + 1)) (ℓ : Fin k) :
    (wordToPartition eG σ ht).bundle ℓ = wordBundle σ t (eG.symm ℓ) := by
  ext x
  simp only [IntervalPartition.mem_bundle, IntervalPartition.mem_piece, wordToPartition, wordBundle,
    Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact ⟨a, by rw [← ha, Equiv.symm_apply_apply], hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨a, by rw [ha, Equiv.apply_symm_apply], hx⟩

private theorem wordToPartition_bundleIntervalCount_le {G : Type} [DecidableEq G] {k D r q : ℕ}
    (eG : G ≃ Fin k) (σ : (wordSimplicialSet G D r).Simplex q)
    {t : Fin (q + 1) → ℝ} (ht : t ∈ probSimplex (q + 1)) (ℓ : Fin k) :
    (wordToPartition eG σ ht).bundleIntervalCount ℓ ≤ r := by
  rw [IntervalPartition.bundleIntervalCount_eq_card_of_iff _ ℓ (fun a ↦ σ.word a = eG.symm ℓ)
    (fun a ↦ (eG.eq_symm_apply).symm)]
  exact σ.count_le (eG.symm ℓ)

/-- **Jojić–Panina–Živaljević prime-power necklace splitting for continuous non-additive set
functions** (`thm:Jojic`, `main.tex:368-376`, with the sharp `≤ n * (k - 1) / k + 1` interval
count bound used on `main.tex:392`). -/
theorem jojic_necklace_splitting {n k : ℕ} (hk : IsPrimePow k)
    (μ : Fin n → Set ℝ → ℝ) (hμ : ∀ i : Fin n, IsContinuousIntervalSetFn (μ i)) :
    ∃ P : IntervalPartition k,
      P.numCuts ≤ n * (k - 1) ∧
      (∀ (i : Fin n) (ℓ₁ ℓ₂ : Fin k), μ i (P.bundle ℓ₁) = μ i (P.bundle ℓ₂)) ∧
      ∀ ℓ : Fin k, P.bundleIntervalCount ℓ ≤ n * (k - 1) / k + 1 := by
  classical
  rw [isPrimePow_def] at hk
  obtain ⟨p, ν, hp_prime', hν_pos, hpk⟩ := hk
  have hp_nat : p.Prime := Nat.prime_iff.mpr hp_prime'
  have : Fact p.Prime := ⟨hp_nat⟩
  have hk2 : 2 ≤ k := by
    rw [← hpk]
    exact le_trans hp_nat.two_le (Nat.le_self_pow (Nat.ne_of_gt hν_pos) p)
  have hk_pos : 0 < k := by omega
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨{
      numCuts := 0
      cuts := fun i ↦ if i = 0 then 0 else 1
      cuts_zero := rfl
      cuts_last := by simp [Fin.last]
      cuts_mono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      assign := fun _ ↦ ⟨0, hk_pos⟩ }, Nat.zero_le _, fun i ↦ i.elim0, fun ℓ ↦ ?_⟩
    exact le_trans (IntervalPartition.bundleIntervalCount_le_numCuts_add_one _ ℓ) (by simp)
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let G := Fin ν → ZMod p
  have hcardG : Fintype.card G = k := by
    simp only [G, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact hpk
  let eG : G ≃ Fin k := Fintype.equivFinOfCardEq hcardG
  let D : ℕ := n * (k - 1)
  let r : ℕ := D / k + 1
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hcap : D + 1 ≤ Fintype.card G * r := by
    rw [hcardG]
    have hdiv := Nat.div_add_mod D k
    have hmod := Nat.mod_lt D hk_pos
    have : k * r = k * (D / k) + k := by dsimp only [r]; ring
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have hD_pos : 1 ≤ D := Nat.mul_pos hn_pos (by omega)
    let m : ℕ := D - 1
    have hDm : D = m + 1 := by omega
    have hcardNZ : Fintype.card {γ : G // γ ≠ 0} = k - 1 := by
      rw [Fintype.card_subtype_compl,
        show Fintype.card {γ : G // γ = 0} = 1 from Fintype.card_unique, hcardG]
    let eNZ : Fin (k - 1) ≃ {γ : G // γ ≠ 0} := (Fintype.equivFinOfCardEq hcardNZ).symm
    let eIdx : Fin (m + 1) ≃ Fin n × Fin (k - 1) :=
      (finCongr hDm.symm).trans finProdFinEquiv.symm
    let α : Fin (m + 1) → G := fun j ↦ (eNZ (eIdx j).2).val
    have hα : ∀ j : Fin (m + 1), α j ≠ 0 := fun j ↦ (eNZ (eIdx j).2).2
    let F : ∀ q : ℕ, (wordSimplicialSet G (m + 1) r).Simplex q →
        (Fin (q + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
      fun _ σ t j ↦ ∑ g : G, realChar (α j) g * μ (eIdx j).1 (wordBundle σ t g)
    have hcont : ∀ (q : ℕ) (σ : (wordSimplicialSet G (m + 1) r).Simplex q),
        ContinuousOn (F q σ) (probSimplex (q + 1)) := by
      intro q σ
      refine continuousOn_pi_fin fun j ↦ continuousOn_sum_fin Finset.univ fun g _ ↦ ?_
      refine continuousOn_const.mul (continuousOn_of_continuous_subtype ?_)
      exact hμ (eIdx j).1 q (Finset.univ.filter fun a : Fin (q + 1) ↦ σ.word a = g)
    have hcompat : ∀ {p' q : ℕ} (β : Fin (p' + 1) ↪o Fin (q + 1))
        (σ : (wordSimplicialSet G (m + 1) r).Simplex q) (t : Fin (p' + 1) → ℝ),
        t ∈ probSimplex (p' + 1) →
        F p' ((wordSimplicialSet G (m + 1) r).map β σ) t = F q σ (pushSimplex β t) := by
      intro p' q β σ t _
      funext j
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [wordBundle_map_eq]
    have hequiv : ∀ (q : ℕ) (h : G) (σ : (wordSimplicialSet G (m + 1) r).Simplex q)
        (t : Fin (q + 1) → ℝ) (j : Fin (m + 1)),
        F q ((wordFreeGAction G (m + 1) r).act h σ) t j =
          (if zmodDot (α j) h = 0 then (1 : ℝ) else -1) * F q σ t j := by
      intro q h σ t j
      dsimp only [F]
      simp_rw [wordBundle_act_eq]
      rw [Finset.mul_sum]
      calc ∑ g : G, realChar (α j) g * μ (eIdx j).1 (wordBundle σ t (g - h))
          = ∑ u : G, realChar (α j) (u + h) * μ (eIdx j).1 (wordBundle σ t u) := by
            refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun g ↦ ?_
            simp [Equiv.subRight_apply]
        _ = ∑ u : G, (if zmodDot (α j) h = 0 then (1 : ℝ) else -1) *
              (realChar (α j) u * μ (eIdx j).1 (wordBundle σ t u)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [realChar_add_right]
            change realChar (α j) u * realChar (α j) h * _ = realChar (α j) h * _
            ring
    obtain ⟨q, σ, t, ht, hzero⟩ :=
      volovikov_wordComplex_two hr (hDm ▸ hcap) α hα F hcont hcompat hequiv
    let P := wordToPartition eG σ ht
    refine ⟨P, by change q ≤ D; rw [hDm]; exact σ.le_dim, fun i ℓ₁ ℓ₂ ↦ ?_,
      fun ℓ ↦ wordToPartition_bundleIntervalCount_le eG σ ht ℓ⟩
    rw [wordToPartition_bundle, wordToPartition_bundle]
    refine fourier_const_two (fun g ↦ μ i (wordBundle σ t g)) (fun γ hγ ↦ ?_) _ _
    let j := eIdx.symm (i, eNZ.symm ⟨γ, hγ⟩)
    have hj := hzero j
    dsimp only [F, j, α] at hj
    simpa [Equiv.apply_symm_apply] using hj
  · have : NeZero p := ⟨hp_nat.ne_zero⟩
    have hpos_card : 2 * Fintype.card {γ : G // IsPosChar p γ} = k - 1 := by
      have h1 := card_isPosChar p hp2 ν
      rw [hcardG] at h1
      convert h1 using 2
    let h : ℕ := (k - 1) / 2
    have h2h : 2 * h = k - 1 := by omega
    have hcardPos : Fintype.card {γ : G // IsPosChar p γ} = h := by omega
    have hh_pos : 1 ≤ h := by
      have hp3 : 3 ≤ p := by have := hp_nat.two_le; omega
      have hk3 : 3 ≤ k := by
        rw [← hpk]; exact le_trans hp3 (Nat.le_self_pow (Nat.ne_of_gt hν_pos) p)
      omega
    have hnh_pos : 1 ≤ n * h := Nat.mul_pos hn_pos hh_pos
    let m : ℕ := n * h - 1
    have hnh : n * h = m + 1 := by omega
    have hDm : D = 2 * (m + 1) := by
      dsimp only [D]
      rw [← h2h, ← hnh]
      ring
    let ePos : Fin h ≃ {γ : G // IsPosChar p γ} := (Fintype.equivFinOfCardEq hcardPos).symm
    let eIdx : Fin (m + 1) ≃ Fin n × Fin h :=
      (finCongr hnh.symm).trans finProdFinEquiv.symm
    let α : Fin (m + 1) → G := fun j ↦ (ePos (eIdx j).2).val
    have hα : ∀ j : Fin (m + 1), α j ≠ 0 := fun j ↦ isPosChar_ne_zero (ePos (eIdx j).2).2
    let F : ∀ q : ℕ, (wordSimplicialSet G (2 * (m + 1)) r).Simplex q →
        (Fin (q + 1) → ℝ) → (Fin (m + 1) → ℂ) :=
      fun _ σ t j ↦ ∑ g : G, complexChar p (α j) g * (μ (eIdx j).1 (wordBundle σ t g) : ℂ)
    have hcont : ∀ (q : ℕ) (σ : (wordSimplicialSet G (2 * (m + 1)) r).Simplex q),
        ContinuousOn (F q σ) (probSimplex (q + 1)) := by
      intro q σ
      refine continuousOn_pi_fin fun j ↦ continuousOn_sum_fin Finset.univ fun g _ ↦ ?_
      refine continuousOn_const.mul (continuousOn_of_continuous_subtype ?_)
      exact Complex.continuous_ofReal.comp
        (hμ (eIdx j).1 q (Finset.univ.filter fun a : Fin (q + 1) ↦ σ.word a = g))
    have hcompat : ∀ {p' q : ℕ} (β : Fin (p' + 1) ↪o Fin (q + 1))
        (σ : (wordSimplicialSet G (2 * (m + 1)) r).Simplex q) (t : Fin (p' + 1) → ℝ),
        t ∈ probSimplex (p' + 1) →
        F p' ((wordSimplicialSet G (2 * (m + 1)) r).map β σ) t = F q σ (pushSimplex β t) := by
      intro p' q β σ t _
      funext j
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [wordBundle_map_eq]
    have hequiv : ∀ (q : ℕ) (g₀ : G) (σ : (wordSimplicialSet G (2 * (m + 1)) r).Simplex q)
        (t : Fin (q + 1) → ℝ) (j : Fin (m + 1)),
        F q ((wordFreeGAction G (2 * (m + 1)) r).act g₀ σ) t j =
          Complex.exp ((2 * Real.pi * ((zmodDot (α j) g₀).val : ℝ) / (p : ℝ)) * Complex.I) *
            F q σ t j := by
      intro q g₀ σ t j
      dsimp only [F]
      simp_rw [wordBundle_act_eq]
      rw [Finset.mul_sum]
      calc ∑ g : G, complexChar p (α j) g * (μ (eIdx j).1 (wordBundle σ t (g - g₀)) : ℂ)
          = ∑ u : G, complexChar p (α j) (u + g₀) * (μ (eIdx j).1 (wordBundle σ t u) : ℂ) := by
            refine Fintype.sum_equiv (Equiv.subRight g₀) _ _ fun g ↦ ?_
            simp [Equiv.subRight_apply]
        _ = ∑ u : G,
              Complex.exp ((2 * Real.pi * ((zmodDot (α j) g₀).val : ℝ) / (p : ℝ)) * Complex.I) *
                (complexChar p (α j) u * (μ (eIdx j).1 (wordBundle σ t u) : ℂ)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [complexChar_add_right]
            change complexChar p (α j) u * complexChar p (α j) g₀ * _ =
              complexChar p (α j) g₀ * _
            ring
    obtain ⟨q, σ, t, ht, hzero⟩ :=
      volovikov_wordComplex_odd p hp2 hr (hDm ▸ hcap) α hα F hcont hcompat hequiv
    let P := wordToPartition eG σ ht
    refine ⟨P, by change q ≤ D; rw [hDm]; exact σ.le_dim, fun i ℓ₁ ℓ₂ ↦ ?_,
      fun ℓ ↦ wordToPartition_bundleIntervalCount_le eG σ ht ℓ⟩
    rw [wordToPartition_bundle, wordToPartition_bundle]
    refine fourier_const_odd p (fun g ↦ μ i (wordBundle σ t g)) (fun γ hγ ↦ ?_) _ _
    by_cases hpos : IsPosChar p γ
    · let j := eIdx.symm (i, ePos.symm ⟨γ, hpos⟩)
      have hj := hzero j
      dsimp only [F, j, α] at hj
      simpa [Equiv.apply_symm_apply] using hj
    · have hnegPos : IsPosChar p (-γ) := (isPosChar_neg_iff p hp2 hγ).mpr hpos
      let j := eIdx.symm (i, ePos.symm ⟨-γ, hnegPos⟩)
      have hj := hzero j
      dsimp only [F, j, α] at hj
      have hj' : ∑ g : G, complexChar p (-γ) g * (μ i (wordBundle σ t g) : ℂ) = 0 := by
        simpa [Equiv.apply_symm_apply] using hj
      have hconj := congrArg (starRingEnd ℂ) hj'
      rw [map_sum, map_zero] at hconj
      rw [← hconj]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      unfold complexChar
      rw [zmodDot_neg_left, star_expZ, neg_neg]

/-! ### 6. Case-1 Counterexample to Strict Interval Bound (`main.tex:374`) -/

private theorem volume_inter_bundle_add (P : IntervalPartition 2) (a b : ℝ) :
    intervalMeasure a b (P.bundle 0) + intervalMeasure a b (P.bundle 1) =
      intervalMeasure a b (Set.Ico 0 1) := by
  unfold intervalMeasure
  have hdisj : Disjoint (P.bundle 0 ∩ Set.Ico a b) (P.bundle 1 ∩ Set.Ico a b) :=
    (P.pairwiseDisjoint_bundle (by decide : (0 : Fin 2) ≠ 1)).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ ℓ : Fin 2, MeasurableSet (P.bundle ℓ ∩ Set.Ico a b) := fun ℓ ↦ by
    rw [IntervalPartition.bundle_eq_biUnion]
    exact (Finset.measurableSet_biUnion _ fun _ _ ↦ by
      rw [IntervalPartition.piece_eq_Ico]; exact measurableSet_Ico).inter measurableSet_Ico
  have hunion : (P.bundle 0 ∩ Set.Ico a b) ∪ (P.bundle 1 ∩ Set.Ico a b) =
      Set.Ico 0 1 ∩ Set.Ico a b := by
    rw [← Set.union_inter_distrib_right]
    congr 1
    have hcov := P.iUnion_bundle_eq_Ico
    rw [← hcov]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩),
      fun ⟨ℓ, h⟩ ↦ by
        fin_cases ℓ
        · exact Or.inl h
        · exact Or.inr h⟩
  have hfin : ∀ ℓ : Fin 2, MeasureTheory.volume (P.bundle ℓ ∩ Set.Ico a b) ≠ ⊤ := fun ℓ ↦ by
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono Set.inter_subset_right)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.toReal_add (hfin 0) (hfin 1), ← MeasureTheory.measure_union hdisj (hmeas 1),
    hunion]

private theorem bundle_eq_piece_of_nonDegen_eq_one (P : IntervalPartition 2) (ℓ : Fin 2)
    (j₀ : Fin (P.numCuts + 1))
    (hj₀ : P.assign j₀ = ℓ ∧ P.cuts j₀.castSucc < P.cuts j₀.succ)
    (hcnt : P.bundleNonDegenCount ℓ ≤ 1) :
    P.bundle ℓ = P.piece j₀ := by
  ext x
  rw [IntervalPartition.mem_bundle]
  constructor
  · rintro ⟨j, hj_assign, hx⟩
    have hx' := P.mem_piece.mp hx
    have hj_pos : P.cuts j.castSucc < P.cuts j.succ := lt_of_le_of_lt hx'.1 hx'.2
    have heq : j = j₀ := P.eq_of_bundleNonDegenCount_le_one hcnt ⟨hj_assign, hj_pos⟩ hj₀
    rwa [← heq]
  · intro hx
    exact ⟨j₀, hj₀.1, hx⟩

private theorem Ico_partition_two {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : a₀ < b₀) (hmid : b₀ ≤ a₁) (hb₁ : a₁ < b₁) (hb₁_le : b₁ ≤ 1)
    (hcov : Set.Ico a₀ b₀ ∪ Set.Ico a₁ b₁ = Set.Ico 0 1) :
    a₀ = 0 ∧ b₀ = a₁ ∧ b₁ = 1 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico a₀ b₀ ∪ Set.Ico a₁ b₁ := by
    rw [hcov]; exact ⟨le_rfl, zero_lt_one⟩
  have ha₀_eq : a₀ = 0 := by
    rcases h0_mem with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;> linarith
  have hb₁_eq : b₁ = 1 := by
    by_contra hne
    have hlt : b₁ < 1 := lt_of_le_of_ne hb₁_le hne
    have hmem : b₁ ∈ Set.Ico a₀ b₀ ∪ Set.Ico a₁ b₁ := by
      rw [hcov]; exact ⟨by linarith, hlt⟩
    rcases hmem with ⟨_, hhi⟩ | ⟨_, hhi⟩ <;> linarith
  have hmid_eq : b₀ = a₁ := by
    by_contra hne
    have hlt : b₀ < a₁ := lt_of_le_of_ne hmid hne
    have hmem : b₀ ∈ Set.Ico a₀ b₀ ∪ Set.Ico a₁ b₁ := by
      rw [hcov]; exact ⟨by linarith, by linarith⟩
    rcases hmem with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
  exact ⟨ha₀_eq, hmid_eq, hb₁_eq⟩

/-- **Case-1 counterexample to the strict `< ⌊n(k-1)/k⌋ + 1` wording in `thm:Jojic`**
(`main.tex:374`): for `n = 2` and `k = 2` (so `2 * (2 - 1) / 2 + 1 = 2`), there exist two continuous
probability measures `μ₀, μ₁` on `[0, 1)` (uniform on `[1/4, 3/4)` and `[0, 1/2)`, respectively)
such that no `IntervalPartition 2` makes both bundles equal under `μ₀, μ₁` while giving each bundle
strictly fewer than `2` non-degenerate intervals. -/
theorem jojic_strict_bound_counterexample :
    ∃ μ : Fin 2 → Set ℝ → ℝ,
      (∀ i : Fin 2, IsContinuousIntervalSetFn (μ i)) ∧
      (∀ i : Fin 2, μ i (Set.Ico 0 1) = 1) ∧
      ¬ ∃ P : IntervalPartition 2,
          (∀ (i : Fin 2) (ℓ₁ ℓ₂ : Fin 2), μ i (P.bundle ℓ₁) = μ i (P.bundle ℓ₂)) ∧
          ∀ ℓ : Fin 2, P.bundleNonDegenCount ℓ < 2 * (2 - 1) / 2 + 1 := by
  let μ : Fin 2 → Set ℝ → ℝ := fun i S ↦
    if i = 0 then 2 * intervalMeasure (1 / 4) (3 / 4) S else 2 * intervalMeasure 0 (1 / 2) S
  refine ⟨μ, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · intro d J
      exact continuous_const.mul (isContinuousIntervalSetFn_intervalMeasure (1 / 4) (3 / 4) d J)
    · intro d J
      exact continuous_const.mul (isContinuousIntervalSetFn_intervalMeasure 0 (1 / 2) d J)
  · fin_cases i
    · change 2 * intervalMeasure (1 / 4) (3 / 4) (Set.Ico 0 1) = 1
      rw [intervalMeasure_Ico]; norm_num
    · change 2 * intervalMeasure 0 (1 / 2) (Set.Ico 0 1) = 1
      rw [intervalMeasure_Ico]; norm_num
  · rintro ⟨P, heq, hcnt⟩
    have hhalf0 : intervalMeasure (1 / 4) (3 / 4) (P.bundle 0) = 1 / 4 ∧
        intervalMeasure (1 / 4) (3 / 4) (P.bundle 1) = 1 / 4 := by
      have hsum := volume_inter_bundle_add P (1 / 4) (3 / 4)
      rw [intervalMeasure_Ico] at hsum
      have he0 : 2 * intervalMeasure (1 / 4) (3 / 4) (P.bundle 0) =
          2 * intervalMeasure (1 / 4) (3 / 4) (P.bundle 1) := heq 0 0 1
      norm_num at hsum
      constructor <;> linarith
    have hhalf1 : intervalMeasure 0 (1 / 2) (P.bundle 0) = 1 / 4 ∧
        intervalMeasure 0 (1 / 2) (P.bundle 1) = 1 / 4 := by
      have hsum := volume_inter_bundle_add P 0 (1 / 2)
      rw [intervalMeasure_Ico] at hsum
      have he1 : 2 * intervalMeasure 0 (1 / 2) (P.bundle 0) =
          2 * intervalMeasure 0 (1 / 2) (P.bundle 1) := heq 1 0 1
      norm_num at hsum
      constructor <;> linarith
    have hex_piece : ∀ ℓ : Fin 2, ∃ j : Fin (P.numCuts + 1),
        P.assign j = ℓ ∧ P.cuts j.castSucc < P.cuts j.succ := by
      intro ℓ
      by_contra hno
      push Not at hno
      have hemp : P.bundle ℓ = ∅ := by
        ext x
        simp only [IntervalPartition.mem_bundle, IntervalPartition.mem_piece,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, hassign, hx1, hx2⟩
        linarith [hno j hassign]
      have h0 : intervalMeasure (1 / 4) (3 / 4) (P.bundle ℓ) = 0 := by
        simp [intervalMeasure, hemp]
      have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by
        fin_cases ℓ
        · left; rfl
        · right; rfl
      rcases hℓ_cases with rfl | rfl <;> linarith [hhalf0.1, hhalf0.2]
    obtain ⟨j₀, hj₀⟩ := hex_piece 0
    obtain ⟨j₁, hj₁⟩ := hex_piece 1
    have hb0 : P.bundle 0 = P.piece j₀ :=
      bundle_eq_piece_of_nonDegen_eq_one P 0 j₀ hj₀ (Nat.lt_succ_iff.mp (hcnt 0))
    have hb1 : P.bundle 1 = P.piece j₁ :=
      bundle_eq_piece_of_nonDegen_eq_one P 1 j₁ hj₁ (Nat.lt_succ_iff.mp (hcnt 1))
    have hjne : j₀ ≠ j₁ := fun h ↦ by
      have := hj₀.1.symm.trans (h ▸ hj₁.1)
      exact (by decide : (0 : Fin 2) ≠ 1) this
    have hcov : P.piece j₀ ∪ P.piece j₁ = Set.Ico 0 1 := by
      rw [← hb0, ← hb1, ← P.iUnion_bundle_eq_Ico]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩),
        fun ⟨ℓ, h⟩ ↦ by
          fin_cases ℓ
          · exact Or.inl h
          · exact Or.inr h⟩
    have hcontra : ∀ (c : ℝ), 0 < c → c < 1 →
        intervalMeasure 0 (1 / 2) (Set.Ico 0 c) = 1 / 4 →
        intervalMeasure (1 / 4) (3 / 4) (Set.Ico 0 c) = 1 / 4 → False := by
      intro c hc0 hc1 hm1 hm0
      rw [intervalMeasure_Ico] at hm1 hm0
      have hc_eq : c = 1 / 4 := by
        have hmin : min c (1 / 2) = 1 / 4 := by
          have : max (0 : ℝ) (min c (1 / 2) - max 0 0) = min c (1 / 2) := by
            rw [max_self, sub_zero, max_eq_right (le_min hc0.le (by norm_num))]
          linarith
        rcases le_total c (1 / 2) with hle | hge
        · rw [min_eq_left hle] at hmin; exact hmin
        · rw [min_eq_right hge] at hmin; norm_num at hmin
      subst hc_eq
      norm_num at hm0
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have ⟨ha0, hmid, hb1_eq⟩ := Ico_partition_two
        (P.cuts_zero ▸ P.cuts_mono (Fin.zero_le j₀.castSucc)) hj₀.2
        (P.cuts_mono hlt) hj₁.2 (P.cuts_last ▸ P.cuts_mono (Fin.le_last j₁.succ)) hcov
      have hp0 : P.bundle 0 = Set.Ico 0 (P.cuts j₀.succ) := by
        rw [hb0, IntervalPartition.piece_eq_Ico, ha0]
      exact hcontra (P.cuts j₀.succ) (by linarith [hj₀.2]) (by linarith [hj₁.2])
        (hp0 ▸ hhalf1.1) (hp0 ▸ hhalf0.1)
    · have hcov' : P.piece j₁ ∪ P.piece j₀ = Set.Ico 0 1 := by rwa [Set.union_comm]
      have ⟨ha1, hmid, hb0_eq⟩ := Ico_partition_two
        (P.cuts_zero ▸ P.cuts_mono (Fin.zero_le j₁.castSucc)) hj₁.2
        (P.cuts_mono hgt) hj₀.2 (P.cuts_last ▸ P.cuts_mono (Fin.le_last j₀.succ)) hcov'
      have hp1 : P.bundle 1 = Set.Ico 0 (P.cuts j₁.succ) := by
        rw [hb1, IntervalPartition.piece_eq_Ico, ha1]
      exact hcontra (P.cuts j₁.succ) (by linarith [hj₁.2]) (by linarith [hj₀.2])
        (hp1 ▸ hhalf1.2) (hp1 ▸ hhalf0.2)

end Papers.arxiv_2509_16802
