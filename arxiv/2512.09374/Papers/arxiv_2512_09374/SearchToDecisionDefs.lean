module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticComposition
public import CslibFrontier.Computability.Complexity.Classes.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Search-to-Weighted-Decision Combinatorics, Exact Threshold Recovery, and Query Encodings

Formalizes the combinatorial core of Section 3 (`search.tex`):

1. **Subset Weights, Min-Isolation, and Threshold Elements** (`search.tex:36-123`): `subsetWeight`,
   `IsMinIsolating`, `IsThresholdElement`, `minSubsetWeight`, and `WeightedDecisionLang`.
2. **Claim 1 (`claim1_threshold_of_not_minIsolating`, `search.tex:167-185`)**, its **exact converse
   under strictly positive weights** (`thresholdTest_iff_isThresholdElement`), unique-minimum bit
   recovery (`unique_min_mem_iff_not_weightedDecision`), and **Recompute (`alg:recomp`) exact
   weight recovery** (`recomp_weight_recovery`, `search.tex:221-231`).
3. **Input-Weighted Combination (`search.tex:237-250`)**: `combinedWeight` preserving input-weight
   minimality while strictly shifting catalytic weights to `[1, 2^b]`.
4. **Source Subtlety Witnesses**: compiling counterexample theorems witnessing the inverted
   membership test in `alg:search` line 23 (`search.tex:448`) and the zero-weight false-threshold
   edge case (`search.tex:154, 439`).
5. **Fixed-Width Query Encoding (`encWeightedQuery`)**: strictly-length-monotone prefix-free
   encoding of `(x, W, w₀)` shared by `SearchToDecision` and `SearchApplications`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Subset Weights, Min-Isolation, and Threshold Elements -/

section IsolationCombinatorics

/-- Weight `W(y) = ∑_{i : y_i = 1} W(i)` of a candidate witness `y : Fin m → Bool`. -/
@[expose] def subsetWeight {m : ℕ} (W : Fin m → ℕ) (y : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if y i = true then W i else 0

theorem subsetWeight_eq {m : ℕ} (W : Fin m → ℕ) (y : Fin m → Bool) :
    subsetWeight W y = ∑ i : Fin m, if y i = true then W i else 0 := rfl

theorem subsetWeight_le_mul {m B : ℕ} {W : Fin m → ℕ} (hW : ∀ i, W i ≤ B)
    (y : Fin m → Bool) : subsetWeight W y ≤ m * B := by
  unfold subsetWeight
  calc ∑ i : Fin m, (if y i = true then W i else 0)
      ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => by
        by_cases h : y i = true
        · simp [h, hW i]
        · simp [h]
    _ = m * B := by simp

theorem subsetWeight_update_true {m : ℕ} (W : Fin m → ℕ) (e : Fin m) (v : ℕ)
    {y : Fin m → Bool} (hy : y e = true) :
    subsetWeight (Function.update W e v) y + W e = subsetWeight W y + v := by
  unfold subsetWeight
  have h1 := Finset.add_sum_erase Finset.univ
    (fun i => if y i = true then Function.update W e v i else 0) (Finset.mem_univ e)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => if y i = true then W i else 0)
    (Finset.mem_univ e)
  have hrest : ∑ i ∈ Finset.univ.erase e, (if y i = true then Function.update W e v i else 0) =
      ∑ i ∈ Finset.univ.erase e, (if y i = true then W i else 0) :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ e := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hne]
  rw [← h1, ← h2, hrest]
  simp [hy]
  omega

theorem subsetWeight_update_false {m : ℕ} (W : Fin m → ℕ) (e : Fin m) (v : ℕ)
    {y : Fin m → Bool} (hy : y e = false) :
    subsetWeight (Function.update W e v) y = subsetWeight W y := by
  unfold subsetWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = e
  · subst h; simp [hy]
  · simp [Function.update_of_ne h]

theorem subsetWeight_update_zero_le {m : ℕ} (W : Fin m → ℕ) (e : Fin m) (y : Fin m → Bool) :
    subsetWeight W y ≤ subsetWeight (Function.update W e 0) y + W e := by
  cases hy : y e with
  | false => rw [subsetWeight_update_false W e 0 hy]; omega
  | true =>
    have h := subsetWeight_update_true W e 0 hy
    omega

theorem subsetWeight_update_ge_of_true {m : ℕ} (W : Fin m → ℕ) (e : Fin m) (v : ℕ)
    {y : Fin m → Bool} (hy : y e = true) :
    v ≤ subsetWeight (Function.update W e v) y := by
  have h := Finset.single_le_sum (f := fun i => if y i = true then Function.update W e v i else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  simpa [subsetWeight, hy] using h

/-- `y` is a minimum-`W`-weight member of `F`. -/
@[expose] def IsMinWitness {m : ℕ} (F : Set (Fin m → Bool)) (W : Fin m → ℕ)
    (y : Fin m → Bool) : Prop :=
  y ∈ F ∧ ∀ z ∈ F, subsetWeight W y ≤ subsetWeight W z

/-- `W` min-isolates `F`: there is a unique minimum-`W`-weight witness in `F` (`search.tex:89-91`).
-/
@[expose] def IsMinIsolating {m : ℕ} (F : Set (Fin m → Bool)) (W : Fin m → ℕ) : Prop :=
  ∃! y : Fin m → Bool, IsMinWitness F W y

/-- `e` is a threshold element for `(F, W)`: there exist minimum-`W`-weight witnesses `y, z ∈ F`
with `y e = true` and `z e = false` (`search.tex:92-95`). -/
@[expose] def IsThresholdElement {m : ℕ} (F : Set (Fin m → Bool)) (W : Fin m → ℕ)
    (e : Fin m) : Prop :=
  ∃ y z : Fin m → Bool, IsMinWitness F W y ∧ IsMinWitness F W z ∧ y e = true ∧ z e = false

/-- Minimum weight achieved on a nonempty set `F : Set (Fin m → Bool)` (or `0` if `F = ∅`). -/
noncomputable def minSubsetWeight {m : ℕ} (F : Set (Fin m → Bool)) (W : Fin m → ℕ) : ℕ :=
  @dite _ (∃ w, ∃ y ∈ F, subsetWeight W y = w) (Classical.propDecidable _)
    (fun h => @Nat.find _ (fun _ => Classical.propDecidable _) h) (fun _ => 0)

theorem minSubsetWeight_spec {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    (hne : F.Nonempty) :
    (∃ y ∈ F, subsetWeight W y = minSubsetWeight F W) ∧
    (∀ y ∈ F, minSubsetWeight F W ≤ subsetWeight W y) := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hex : ∃ w, ∃ y ∈ F, subsetWeight W y = w := ⟨subsetWeight W y₀, y₀, hy₀, rfl⟩
  unfold minSubsetWeight
  rw [dite_eq_left hex]
  exact ⟨@Nat.find_spec _ (fun _ => Classical.propDecidable _) hex,
    fun y hy => @Nat.find_min' _ (fun _ => Classical.propDecidable _) hex _ ⟨y, hy, rfl⟩⟩

theorem isMinWitness_iff_weight_eq {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    {y : Fin m → Bool} (hy : y ∈ F) :
    IsMinWitness F W y ↔ subsetWeight W y = minSubsetWeight F W := by
  obtain ⟨⟨z, hz, hzw⟩, hle⟩ := minSubsetWeight_spec ⟨y, hy⟩ (W := W)
  constructor
  · intro hmin
    have h1 := hmin.2 z hz
    have h2 := hle y hy
    omega
  · intro heq
    exact ⟨hy, fun u hu => heq ▸ hle u hu⟩

theorem minSubsetWeight_eq_iff {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    (hne : F.Nonempty) (w : ℕ) :
    minSubsetWeight F W = w ↔
      (∃ y ∈ F, subsetWeight W y ≤ w) ∧ ∀ w' < w, ¬ ∃ y ∈ F, subsetWeight W y ≤ w' := by
  obtain ⟨⟨y₀, hy₀, hy₀w⟩, hle⟩ := minSubsetWeight_spec hne (W := W)
  constructor
  · rintro rfl
    refine ⟨⟨y₀, hy₀, hy₀w.le⟩, fun w' hw' ⟨y, hy, hyw⟩ => ?_⟩
    have := hle y hy
    omega
  · rintro ⟨⟨y, hy, hyw⟩, hlt⟩
    have h1 := hle y hy
    by_contra hne'
    have hlt' : minSubsetWeight F W < w := by omega
    exact hlt (minSubsetWeight F W) hlt' ⟨y₀, hy₀, hy₀w.le⟩

/-- **Claim 1 (`claim:1`, `search.tex:167-185`)**: if `F` is nonempty and `W` does not min-isolate
`F`, then there exists a threshold element `e : Fin m` with `W e ≤ W^{min}` passing both
weighted-decision oracle tests with `W'(e) = W^{min} + 1` and `W''(e) = 0`. -/
theorem claim1_threshold_of_not_minIsolating {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    (hne : F.Nonempty) (hnot : ¬ IsMinIsolating F W) :
    ∃ e : Fin m, IsThresholdElement F W e ∧ W e ≤ minSubsetWeight F W ∧
      (∃ z ∈ F, subsetWeight (Function.update W e (minSubsetWeight F W + 1)) z ≤
        minSubsetWeight F W) ∧
      (∃ y ∈ F, subsetWeight (Function.update W e 0) y ≤ minSubsetWeight F W - W e) := by
  obtain ⟨⟨y₁, hy₁, hy₁w⟩, _⟩ := minSubsetWeight_spec hne (W := W)
  have hmin₁ : IsMinWitness F W y₁ := (isMinWitness_iff_weight_eq hy₁).mpr hy₁w
  have hne₂ : ∃ y₂, IsMinWitness F W y₂ ∧ y₂ ≠ y₁ := by
    by_contra hall
    push Not at hall
    exact hnot ⟨y₁, hmin₁, fun y₂ h₂ => hall y₂ h₂⟩
  obtain ⟨y₂, hmin₂, hne12⟩ := hne₂
  have hdiff : ∃ e : Fin m, y₁ e ≠ y₂ e := by
    by_contra hall; push Not at hall
    exact hne12 (funext fun e => (hall e).symm)
  obtain ⟨e, he⟩ := hdiff
  have hpair : ∃ y z : Fin m → Bool, IsMinWitness F W y ∧ IsMinWitness F W z ∧
      y e = true ∧ z e = false := by
    cases h1 : y₁ e <;> cases h2 : y₂ e
    · exact absurd (h1.trans h2.symm) he
    · exact ⟨y₂, y₁, hmin₂, hmin₁, h2, h1⟩
    · exact ⟨y₁, y₂, hmin₁, hmin₂, h1, h2⟩
    · exact absurd (h1.trans h2.symm) he
  obtain ⟨y, z, hmy, hmz, hye, hze⟩ := hpair
  have hyw : subsetWeight W y = minSubsetWeight F W := (isMinWitness_iff_weight_eq hmy.1).mp hmy
  have hzw : subsetWeight W z = minSubsetWeight F W := (isMinWitness_iff_weight_eq hmz.1).mp hmz
  have hWe_le : W e ≤ minSubsetWeight F W := by
    rw [← hyw]
    have hsingle := Finset.single_le_sum (f := fun i => if y i = true then W i else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    simpa [subsetWeight, hye] using hsingle
  refine ⟨e, ⟨y, z, hmy, hmz, hye, hze⟩, hWe_le, ?_, ?_⟩
  · refine ⟨z, hmz.1, ?_⟩
    rw [subsetWeight_update_false W e _ hze, hzw]
  · refine ⟨y, hmy.1, ?_⟩
    have hupd := subsetWeight_update_true W e 0 hye
    omega

/-- **Exact Converse under Strictly Positive Weights**: when `∀ i, 0 < W i`, `W e ≤ W^{min}`
together with the two-query threshold test at `e` holds *iff* `e` is a genuine threshold element
(`IsThresholdElement F W e`). -/
theorem thresholdTest_iff_isThresholdElement {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    (hne : F.Nonempty) (hpos : ∀ i, 0 < W i) (e : Fin m) :
    (W e ≤ minSubsetWeight F W ∧
     (∃ z ∈ F, subsetWeight (Function.update W e (minSubsetWeight F W + 1)) z ≤
        minSubsetWeight F W) ∧
     (∃ y ∈ F, subsetWeight (Function.update W e 0) y ≤ minSubsetWeight F W - W e)) ↔
      IsThresholdElement F W e := by
  obtain ⟨_, hle⟩ := minSubsetWeight_spec hne (W := W)
  constructor
  · rintro ⟨hWe_le, ⟨z, hzF, hzw⟩, ⟨y, hyF, hyw⟩⟩
    have hze : z e = false := by
      cases hz : z e with
      | false => rfl
      | true =>
        have hge := subsetWeight_update_ge_of_true W e (minSubsetWeight F W + 1) hz
        omega
    have hzw_orig : subsetWeight W z = minSubsetWeight F W := by
      rw [subsetWeight_update_false W e _ hze] at hzw
      have := hle z hzF
      omega
    have hye : y e = true := by
      cases hy : y e with
      | true => rfl
      | false =>
        rw [subsetWeight_update_false W e 0 hy] at hyw
        have h1 := hle y hyF
        have h2 := hpos e
        omega
    have hyw_orig : subsetWeight W y = minSubsetWeight F W := by
      have hupd := subsetWeight_update_true W e 0 hye
      have h1 := hle y hyF
      omega
    exact ⟨y, z, (isMinWitness_iff_weight_eq hyF).mpr hyw_orig,
      (isMinWitness_iff_weight_eq hzF).mpr hzw_orig, hye, hze⟩
  · rintro ⟨y, z, hmy, hmz, hye, hze⟩
    have hyw := (isMinWitness_iff_weight_eq hmy.1).mp hmy
    have hzw := (isMinWitness_iff_weight_eq hmz.1).mp hmz
    have hWe_le : W e ≤ minSubsetWeight F W := by
      rw [← hyw]
      have hsingle := Finset.single_le_sum (f := fun i => if y i = true then W i else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      simpa [subsetWeight, hye] using hsingle
    refine ⟨hWe_le, ⟨z, hmz.1, ?_⟩, ⟨y, hmy.1, ?_⟩⟩
    · rw [subsetWeight_update_false W e _ hze, hzw]
    · have hupd := subsetWeight_update_true W e 0 hye
      omega

theorem exists_thresholdTest_iff_not_minIsolating {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    (hne : F.Nonempty) (hpos : ∀ i, 0 < W i) :
    (∃ e : Fin m,
      W e ≤ minSubsetWeight F W ∧
      (∃ z ∈ F, subsetWeight (Function.update W e (minSubsetWeight F W + 1)) z ≤
        minSubsetWeight F W) ∧
      (∃ y ∈ F, subsetWeight (Function.update W e 0) y ≤ minSubsetWeight F W - W e)) ↔
      ¬ IsMinIsolating F W := by
  constructor
  · rintro ⟨e, hleW, h1, h2⟩ hiso
    obtain ⟨y, z, hmy, hmz, hye, hze⟩ :=
      (thresholdTest_iff_isThresholdElement hne hpos e).mp ⟨hleW, h1, h2⟩
    obtain ⟨u, _, huniq⟩ := hiso
    have hyu : y = u := huniq y hmy
    have hzu : z = u := huniq z hmz
    rw [hyu] at hye; rw [hzu] at hze
    simp [hye] at hze
  · intro hnot
    obtain ⟨e, _, hleW, h1, h2⟩ := claim1_threshold_of_not_minIsolating hne hnot
    exact ⟨e, hleW, h1, h2⟩

/-- **Unique-Minimum Bit Extraction (`search.tex:120-121`)**: if `W` min-isolates `F` with unique
minimum witness `y*`, then `y* e = true ↔ ¬ ∃ z ∈ F, W_e(z) ≤ W^{min}` where
`W_e = Function.update W e (W^{min} + 1)`. -/
theorem unique_min_mem_iff_not_weightedDecision {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ}
    {y : Fin m → Bool} (hmin : IsMinWitness F W y)
    (huniq : ∀ z, IsMinWitness F W z → z = y) (e : Fin m) :
    y e = true ↔
      ¬ ∃ z ∈ F, subsetWeight (Function.update W e (minSubsetWeight F W + 1)) z ≤
        minSubsetWeight F W := by
  have hyw : subsetWeight W y = minSubsetWeight F W := (isMinWitness_iff_weight_eq hmin.1).mp hmin
  obtain ⟨_, hle⟩ := minSubsetWeight_spec ⟨y, hmin.1⟩ (W := W)
  constructor
  · intro hye ⟨z, hzF, hzw⟩
    have hze : z e = false := by
      cases hz : z e with
      | false => rfl
      | true =>
        have hge := subsetWeight_update_ge_of_true W e (minSubsetWeight F W + 1) hz
        omega
    rw [subsetWeight_update_false W e _ hze] at hzw
    have hzw_eq : subsetWeight W z = minSubsetWeight F W := le_antisymm hzw (hle z hzF)
    have hzy : z = y := huniq z ((isMinWitness_iff_weight_eq hzF).mpr hzw_eq)
    rw [hzy] at hze
    simp [hye] at hze
  · intro hnot
    cases hye : y e with
    | true => rfl
    | false =>
      exfalso
      refine hnot ⟨y, hmin.1, ?_⟩
      rw [subsetWeight_update_false W e _ hye, hyw]

/-- **Exact `Recompute` Weight Recovery (`alg:recomp`, `search.tex:221-231`)**: if `e` is a
threshold element of `(F, W)` and `M_hi > minSubsetWeight F W`, then setting
`W' = Function.update W e M_hi` and `W'' = Function.update W e 0` yields
`minSubsetWeight F W' = minSubsetWeight F W`,
`minSubsetWeight F W'' = minSubsetWeight F W - W e`, and therefore
`W e = minSubsetWeight F W' - minSubsetWeight F W''`. -/
theorem recomp_weight_recovery {m : ℕ} {F : Set (Fin m → Bool)} {W : Fin m → ℕ} {e : Fin m}
    (hth : IsThresholdElement F W e) {Mhi : ℕ} (hMhi : minSubsetWeight F W < Mhi) :
    let W' := Function.update W e Mhi
    let W'' := Function.update W e 0
    minSubsetWeight F W' = minSubsetWeight F W ∧
    minSubsetWeight F W'' = minSubsetWeight F W - W e ∧
    W e = minSubsetWeight F W' - minSubsetWeight F W'' := by
  obtain ⟨y, z, hmy, hmz, hye, hze⟩ := hth
  have hne : F.Nonempty := ⟨y, hmy.1⟩
  have hyw : subsetWeight W y = minSubsetWeight F W := (isMinWitness_iff_weight_eq hmy.1).mp hmy
  have hzw : subsetWeight W z = minSubsetWeight F W := (isMinWitness_iff_weight_eq hmz.1).mp hmz
  obtain ⟨_, hle⟩ := minSubsetWeight_spec hne (W := W)
  have hWe_le : W e ≤ minSubsetWeight F W := by
    rw [← hyw]
    have hsingle := Finset.single_le_sum (f := fun i => if y i = true then W i else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    simpa [subsetWeight, hye] using hsingle
  have hW' : minSubsetWeight F (Function.update W e Mhi) = minSubsetWeight F W := by
    rw [minSubsetWeight_eq_iff hne]
    refine ⟨⟨z, hmz.1, ?_⟩, fun w' hw' ⟨u, huF, huw⟩ => ?_⟩
    · rw [subsetWeight_update_false W e Mhi hze, hzw]
    · cases hu : u e with
      | true =>
        have hge := subsetWeight_update_ge_of_true W e Mhi hu
        omega
      | false =>
        rw [subsetWeight_update_false W e Mhi hu] at huw
        have := hle u huF
        omega
  have hW'' : minSubsetWeight F (Function.update W e 0) = minSubsetWeight F W - W e := by
    rw [minSubsetWeight_eq_iff hne]
    refine ⟨⟨y, hmy.1, ?_⟩, fun w' hw' ⟨u, huF, huw⟩ => ?_⟩
    · have hupd := subsetWeight_update_true W e 0 hye
      omega
    · have h1 := subsetWeight_update_zero_le W e u
      have h2 := hle u huF
      omega
  refine ⟨hW', hW'', by omega⟩

/-! ### 2. Input-Weighted Combination (`search.tex:237-250`) -/

/-- Lexicographic weight combination `W_comb(e) = W_in(e) * B_in + (v_cat(e) + 1)`: strictly
positive (`≥ 1`) and preserves `W_in`-minimality whenever `m * (2^b) < B_in`. -/
@[expose] def combinedWeight {m : ℕ} (wIn vCat : Fin m → ℕ) (Bin : ℕ) : Fin m → ℕ :=
  fun e => wIn e * Bin + (vCat e + 1)

theorem combinedWeight_apply {m : ℕ} (wIn vCat : Fin m → ℕ) (Bin : ℕ) (e : Fin m) :
    combinedWeight wIn vCat Bin e = wIn e * Bin + (vCat e + 1) := rfl

theorem combinedWeight_eq {m : ℕ} (wIn vCat : Fin m → ℕ) (Bin : ℕ) :
    combinedWeight wIn vCat Bin = fun e => wIn e * Bin + (vCat e + 1) := rfl

theorem combinedWeight_pos {m : ℕ} (wIn vCat : Fin m → ℕ) (Bin : ℕ) (e : Fin m) :
    0 < combinedWeight wIn vCat Bin e := by
  unfold combinedWeight; omega

theorem subsetWeight_combinedWeight {m : ℕ} (wIn vCat : Fin m → ℕ) (Bin : ℕ) (y : Fin m → Bool) :
    subsetWeight (combinedWeight wIn vCat Bin) y =
      subsetWeight wIn y * Bin + subsetWeight (fun e => vCat e + 1) y := by
  unfold subsetWeight combinedWeight
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases y i <;> simp

theorem isMinWitness_wIn_of_combinedWeight {m : ℕ} {F : Set (Fin m → Bool)}
    {wIn vCat : Fin m → ℕ} {Bin Vmax : ℕ} (hv : ∀ e, vCat e + 1 ≤ Vmax)
    (hBin : m * Vmax < Bin) {y : Fin m → Bool}
    (hmin : IsMinWitness F (combinedWeight wIn vCat Bin) y) :
    IsMinWitness F wIn y := by
  refine ⟨hmin.1, fun z hz => ?_⟩
  have hle := hmin.2 z hz
  rw [subsetWeight_combinedWeight, subsetWeight_combinedWeight] at hle
  have hcat_z : subsetWeight (fun e => vCat e + 1) z ≤ m * Vmax := subsetWeight_le_mul hv z
  by_contra hgt
  push Not at hgt
  have hstep : (subsetWeight wIn z + 1) * Bin ≤ subsetWeight wIn y * Bin :=
    Nat.mul_le_mul_right Bin hgt
  rw [Nat.add_mul, one_mul] at hstep
  omega

/-! ### 3. Compiling Source-Subtlety Witnesses (`search.tex:154, 439, 448`) -/

/-- **Witness for `search.tex:448` (`alg:search` line 23)**: on `m = 1`, `F = {fun _ => true}`,
`W = fun _ => 1`, the unique minimum witness `y*` satisfies `y* 0 = true` and `W^{min} = 1`, yet
raising `W(0)` to `W^{min} + 1 = 2` makes `(x, W', W^{min}) ∉ L_w` (matching the prose at
`search.tex:120-121` and refuting the inverted `∈ L_w` test at `search.tex:448`). -/
theorem search_alg_line448_typo_witness :
    let F : Set (Fin 1 → Bool) := {fun _ => true}
    let W : Fin 1 → ℕ := fun _ => 1
    let yStar : Fin 1 → Bool := fun _ => true
    IsMinWitness F W yStar ∧
    (∀ z, IsMinWitness F W z → z = yStar) ∧
    yStar 0 = true ∧
    ¬ (∃ z ∈ F, subsetWeight (Function.update W 0 (minSubsetWeight F W + 1)) z ≤
        minSubsetWeight F W) := by
  intro F W yStar
  have hmin : IsMinWitness F W yStar := ⟨rfl, fun z hz => by rw [hz]⟩
  have huniq : ∀ z, IsMinWitness F W z → z = yStar := fun z hz => hz.1
  exact ⟨hmin, huniq, rfl, (unique_min_mem_iff_not_weightedDecision hmin huniq 0).mp rfl⟩

/-- **Witness for Zero-Weight False-Threshold Edge Case (`search.tex:154, 439`)**: on `m = 1`,
`F = {fun _ => false}`, `W = fun _ => 0`, `W` *is* min-isolating with unique minimum witness
`fun _ => false`, yet `e = 0` satisfies both oracle tests in `alg:search` line 14
(`search.tex:439`). Shifting catalytic weights to `v_i(e) + 1 ∈ [1, 2^b]` eliminates this false
positive. -/
theorem search_zero_weight_false_threshold_witness :
    let F : Set (Fin 1 → Bool) := {fun _ => false}
    let W : Fin 1 → ℕ := fun _ => 0
    IsMinIsolating F W ∧
    (∃ z ∈ F, subsetWeight (Function.update W 0 (minSubsetWeight F W + 1)) z ≤
        minSubsetWeight F W) ∧
    (∃ y ∈ F, subsetWeight (Function.update W 0 0) y ≤ minSubsetWeight F W - W 0) := by
  intro F W
  have hmin : IsMinWitness F W (fun _ => false) := ⟨rfl, fun z hz => by rw [hz]⟩
  have hiso : IsMinIsolating F W := ⟨fun _ => false, hmin, fun z hz => hz.1⟩
  have hw0 : minSubsetWeight F W = 0 := by
    have h := (isMinWitness_iff_weight_eq (F := F) (W := W)
      (y := fun _ => false) rfl).mp hmin
    simpa [subsetWeight] using h.symm
  refine ⟨hiso, ⟨fun _ => false, rfl, ?_⟩, ⟨fun _ => false, rfl, ?_⟩⟩
  · simp [subsetWeight, hw0]
  · simp [subsetWeight, hw0]

end IsolationCombinatorics

/-! ### 4. Fixed-Width Weighted Decision Query Encoding (`encWeightedQuery`) -/

section WeightedQueryEncoding

/-- Fixed-width little-endian `b`-bit encoding of a natural number `v`. -/
@[expose] def encFixedBits (b v : ℕ) : List Bool :=
  List.ofFn fun i : Fin b => Nat.testBit v i.val

theorem length_encFixedBits (b v : ℕ) : (encFixedBits b v).length = b := by
  simp [encFixedBits]

theorem getElem_encFixedBits {b v i : ℕ} (hi : i < b) :
    (encFixedBits b v)[i]'(by rw [length_encFixedBits]; exact hi) = Nat.testBit v i := by
  simp [encFixedBits]

theorem encFixedBits_injective {b v₁ v₂ : ℕ} (h₁ : v₁ < 2 ^ b) (h₂ : v₂ < 2 ^ b)
    (heq : encFixedBits b v₁ = encFixedBits b v₂) : v₁ = v₂ := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < b
  · have h := congrArg (fun l : List Bool => l[i]?) heq
    simp only [encFixedBits, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at h
    exact h
  · have hlt1 : v₁ < 2 ^ i := lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : v₂ < 2 ^ i := lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- A weighted decision query `(x, W, w₀)` relative to monotone length-indexed parameter functions
`(mFn, bFn, bwFn)` of `n = (enc x).length`. -/
structure WeightedQuery (α : Type) (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ) where
  /-- Underlying search-problem instance. -/
  inst : α
  /-- Nonnegative integer weight vector on the ground set. -/
  weights : Fin (mFn (enc inst).length) → ℕ
  /-- Decision threshold queried against the minimum witness weight. -/
  threshold : ℕ
  weights_lt : ∀ e, weights e < 2 ^ bFn (enc inst).length
  threshold_lt : threshold < 2 ^ bwFn (enc inst).length

/-- Flattened fixed-width bitstring encoding of a `WeightedQuery`. -/
@[expose] def encWeightedQueryFun {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (q : WeightedQuery α enc mFn bFn bwFn) : List Bool :=
  let n := (enc q.inst).length
  enc q.inst ++
    (List.ofFn fun e : Fin (mFn n) => encFixedBits (bFn n) (q.weights e)).flatten ++
    encFixedBits (bwFn n) q.threshold

theorem length_encWeightedQueryFun {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (q : WeightedQuery α enc mFn bFn bwFn) :
    (encWeightedQueryFun enc mFn bFn bwFn q).length =
      (enc q.inst).length + mFn (enc q.inst).length * bFn (enc q.inst).length +
        bwFn (enc q.inst).length := by
  unfold encWeightedQueryFun
  simp only [List.length_append, List.length_flatten, List.map_ofFn, Function.comp_def,
    length_encFixedBits]
  have hsum : (List.ofFn fun _ : Fin (mFn (enc q.inst).length) => bFn (enc q.inst).length).sum =
      mFn (enc q.inst).length * bFn (enc q.inst).length := by
    rw [show (List.ofFn fun _ : Fin (mFn (enc q.inst).length) => bFn (enc q.inst).length) =
      List.replicate (mFn (enc q.inst).length) (bFn (enc q.inst).length) by
        refine List.ext_getElem (by simp) fun i h1 h2 => by simp]
    simp [List.sum_replicate, smul_eq_mul]
  rw [hsum]

theorem getElem?_encWeightedQueryFun {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (q : WeightedQuery α enc mFn bFn bwFn) (pos : ℕ) :
    let n := (enc q.inst).length
    let m := mFn n
    let b := bFn n
    let bw := bwFn n
    (encWeightedQueryFun enc mFn bFn bwFn q)[pos]? =
      if h1 : pos < n then some ((enc q.inst)[pos]'h1)
      else if h2 : pos < n + m * b then
        if 0 < b then
          let e := (pos - n) / b
          let bit := (pos - n) % b
          some (Nat.testBit (q.weights ⟨e, Nat.div_lt_of_lt_mul (by
            have : pos - n < m * b := by omega
            rwa [mul_comm])⟩) bit)
        else none
      else if pos < n + m * b + bw then
        some (Nat.testBit q.threshold (pos - n - m * b))
      else none := by
  intro n m b bw
  unfold encWeightedQueryFun
  set wList := (List.ofFn fun e : Fin m => encFixedBits b (q.weights e)).flatten
  have hwLen : wList.length = m * b := by
    simp only [wList, List.length_flatten, List.map_ofFn, Function.comp_def, length_encFixedBits]
    rw [show (List.ofFn fun _ : Fin m => b) = List.replicate m b by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp]
    simp [List.sum_replicate, smul_eq_mul]
  by_cases h1 : pos < n
  · simp only [h1, ↓reduceDIte]
    rw [List.append_assoc, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
  · simp only [h1, ↓reduceDIte]
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    by_cases h2 : pos < n + m * b
    · simp only [h2, ↓reduceDIte]
      have hb : 0 < b := by
        by_contra hb0
        have hbEq : b = 0 := by omega
        rw [hbEq, mul_zero, add_zero] at h2; omega
      simp only [hb, ↓reduceIte]
      have hlt : pos - n < wList.length := by omega
      rw [List.getElem?_append_left hlt]
      have hflat : ∀ (k : ℕ) (f : Fin k → ℕ) (idx : ℕ) (hidx : idx < k * b),
          ((List.ofFn fun e : Fin k => encFixedBits b (f e)).flatten)[idx]? =
            some (Nat.testBit (f ⟨idx / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ hidx)⟩)
              (idx % b)) := by
        intro k
        induction k with
        | zero => intro _ _ hidx; simp at hidx
        | succ k ih =>
          intro f idx hidx
          rw [List.ofFn_succ, List.flatten_cons]
          by_cases hi : idx < b
          · rw [List.getElem?_append_left (by rw [length_encFixedBits]; exact hi),
              List.getElem?_eq_getElem (by rw [length_encFixedBits]; exact hi),
              getElem_encFixedBits hi]
            have hdiv : idx / b = 0 := Nat.div_eq_of_lt hi
            have hmod : idx % b = idx := Nat.mod_eq_of_lt hi
            simp [hdiv, hmod]
          · rw [List.getElem?_append_right (by rw [length_encFixedBits]; omega),
              length_encFixedBits]
            have hidx' : idx - b < k * b := by
              rw [Nat.succ_mul] at hidx; omega
            rw [ih (fun e => f e.succ) (idx - b) hidx']
            have hdiv : idx / b = (idx - b) / b + 1 := by
              have h1' : idx = (idx - b) + b := by omega
              conv_lhs => rw [h1', Nat.add_div_right _ hb]
            have hmod : idx % b = (idx - b) % b := by
              have h1' : idx = (idx - b) + b := by omega
              conv_lhs => rw [h1', Nat.add_mod_right]
            congr 1; congr 1
            · exact congrArg f (Fin.ext (by dsimp; omega))
            · exact hmod.symm
      exact hflat m q.weights (pos - n) (by omega)
    · simp only [h2, ↓reduceDIte]
      change (wList ++ encFixedBits bw q.threshold)[pos - n]? = _
      rw [List.getElem?_append_right (by omega), hwLen]
      by_cases h3 : pos < n + m * b + bw
      · simp only [h3, ↓reduceIte]
        have hlt : pos - n - m * b < (encFixedBits bw q.threshold).length := by
          rw [length_encFixedBits]; omega
        rw [List.getElem?_eq_getElem hlt, getElem_encFixedBits (by omega)]
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_eq_none (by rw [length_encFixedBits]; omega)]

/-- Prefix-free `Embedding` for `WeightedQuery` whenever `mFn`, `bFn`, `bwFn` are monotone in `n`.
-/
@[expose] def encWeightedQuery {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (hm : Monotone mFn) (hb : Monotone bFn) (hbw : Monotone bwFn) :
    WeightedQuery α enc mFn bFn bwFn ↪ List Bool where
  toFun := encWeightedQueryFun enc mFn bFn bwFn
  inj' q₁ q₂ h := by
    have hlen := congrArg List.length h
    rw [length_encWeightedQueryFun, length_encWeightedQueryFun] at hlen
    have hn : (enc q₁.inst).length = (enc q₂.inst).length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hm hlt.le; have h2 := hb hlt.le; have h3 := hbw hlt.le
        have hmul := Nat.mul_le_mul h1 h2; omega
      · have h1 := hm hgt.le; have h2 := hb hgt.le; have h3 := hbw hgt.le
        have hmul := Nat.mul_le_mul h1 h2; omega
    have hinst_bits : enc q₁.inst = enc q₂.inst := by
      refine List.ext_getElem hn fun i hi₁ hi₂ => ?_
      have hg := congrArg (fun l : List Bool => l[i]?) h
      rw [getElem?_encWeightedQueryFun, getElem?_encWeightedQueryFun] at hg
      simp only [hi₁, hi₂, ↓reduceDIte, Option.some.injEq] at hg
      exact hg
    have hinst : q₁.inst = q₂.inst := enc.injective hinst_bits
    rcases q₁ with ⟨x₁, W₁, w₁, hW₁, hw₁⟩
    rcases q₂ with ⟨x₂, W₂, w₂, hW₂, hw₂⟩
    dsimp only at hinst h
    subst hinst
    have hW : W₁ = W₂ := by
      funext e
      refine encFixedBits_injective (hW₁ e) (hW₂ e) ?_
      refine List.ext_getElem (by simp [length_encFixedBits]) fun bit hb₁ _ => ?_
      rw [length_encFixedBits] at hb₁
      have hb0 : 0 < bFn (enc x₁).length := by omega
      have hpos_ge : ¬ (enc x₁).length + (e.val * bFn (enc x₁).length + bit) < (enc x₁).length := by
        omega
      have hpos_lt : (enc x₁).length + (e.val * bFn (enc x₁).length + bit) <
          (enc x₁).length + mFn (enc x₁).length * bFn (enc x₁).length := by
        have h1 : (e.val + 1) * bFn (enc x₁).length ≤ mFn (enc x₁).length * bFn (enc x₁).length :=
          Nat.mul_le_mul_right _ e.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
      have hg := congrArg
        (fun l : List Bool => l[(enc x₁).length + (e.val * bFn (enc x₁).length + bit)]?) h
      rw [getElem?_encWeightedQueryFun, getElem?_encWeightedQueryFun] at hg
      simp only [hpos_ge, hpos_lt, hb0, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left,
        Option.some.injEq] at hg
      have hdiv : (e.val * bFn (enc x₁).length + bit) / bFn (enc x₁).length = e.val := by
        rw [mul_comm e.val, Nat.mul_add_div hb0, Nat.div_eq_of_lt hb₁, add_zero]
      have hmod : (e.val * bFn (enc x₁).length + bit) % bFn (enc x₁).length = bit := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₁]
      rw [getElem_encFixedBits hb₁, getElem_encFixedBits hb₁]
      simpa [hdiv, hmod] using hg
    have hw : w₁ = w₂ := by
      refine encFixedBits_injective hw₁ hw₂ ?_
      refine List.ext_getElem (by simp [length_encFixedBits]) fun bit hb₁ _ => ?_
      rw [length_encFixedBits] at hb₁
      let base := (enc x₁).length + mFn (enc x₁).length * bFn (enc x₁).length
      have hge1 : ¬ base + bit < (enc x₁).length := by omega
      have hge2 : ¬ base + bit < base := by omega
      have hlt3 : base + bit < base + bwFn (enc x₁).length := by omega
      have hg := congrArg (fun l : List Bool => l[base + bit]?) h
      rw [getElem?_encWeightedQueryFun, getElem?_encWeightedQueryFun] at hg
      simp only [base, hge1, hge2, hlt3, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hg
      have hsub : (enc x₁).length + mFn (enc x₁).length * bFn (enc x₁).length + bit -
          (enc x₁).length - mFn (enc x₁).length * bFn (enc x₁).length = bit := by omega
      rw [getElem_encFixedBits hb₁, getElem_encFixedBits hb₁]
      simpa [hsub] using hg
    subst hW hw
    rfl

/-- Weighted decision language `L_w` for witness relation `R` (`search.tex:52-56`):
`(x, W, w₀) ∈ L_w ↔ ∃ y : Fin m → Bool, R(x, List.ofFn y) ∧ W(y) ≤ w₀`. -/
@[expose] def WeightedDecisionLang {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (R : α × List Bool → Prop) : Set (WeightedQuery α enc mFn bFn bwFn) :=
  {q | ∃ y : Fin (mFn (enc q.inst).length) → Bool,
    R (q.inst, List.ofFn y) ∧ subsetWeight q.weights y ≤ q.threshold}

theorem mem_weightedDecisionLang_iff {α : Type} {enc : α ↪ List Bool}
    {mFn bFn bwFn : ℕ → ℕ} {R : α × List Bool → Prop}
    {q : WeightedQuery α enc mFn bFn bwFn} :
    q ∈ WeightedDecisionLang enc mFn bFn bwFn R ↔
      ∃ y : Fin (mFn (enc q.inst).length) → Bool,
        R (q.inst, List.ofFn y) ∧ subsetWeight q.weights y ≤ q.threshold := Iff.rfl

/-- Bitstring image of `WeightedDecisionLang` under `encWeightedQuery`, used as the oracle `L_w`.
-/
@[expose] def WeightedDecisionOracle {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (hm : Monotone mFn) (hb : Monotone bFn) (hbw : Monotone bwFn)
    (R : α × List Bool → Prop) : Set (List Bool) :=
  encWeightedQuery enc mFn bFn bwFn hm hb hbw '' WeightedDecisionLang enc mFn bFn bwFn R

theorem mem_weightedDecisionOracle_iff {α : Type} (enc : α ↪ List Bool) (mFn bFn bwFn : ℕ → ℕ)
    (hm : Monotone mFn) (hb : Monotone bFn) (hbw : Monotone bwFn)
    (R : α × List Bool → Prop) (q : WeightedQuery α enc mFn bFn bwFn) :
    encWeightedQuery enc mFn bFn bwFn hm hb hbw q ∈
        WeightedDecisionOracle enc mFn bFn bwFn hm hb hbw R ↔
      q ∈ WeightedDecisionLang enc mFn bFn bwFn R :=
  (encWeightedQuery enc mFn bFn bwFn hm hb hbw).injective.mem_set_image

end WeightedQueryEncoding

end Papers.arxiv_2512_09374
