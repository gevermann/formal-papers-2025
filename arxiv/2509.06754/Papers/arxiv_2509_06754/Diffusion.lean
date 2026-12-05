module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tang, "Image Encryption Scheme Based
   on Hyper-Chaotic Map and Self-Adaptive Diffusion", arXiv:2509.06754,
   https://arxiv.org/abs/2509.06754. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06754.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3 & Section 6.2: Self-Adaptive Diffusion, Chaotic Optimization, and Limitations

Formalization of Sections 3 and 6.2 of Yiqi Tang, *"Image Encryption Scheme Based on Hyper-Chaotic
Map and Self-Adaptive Diffusion"* (`arXiv:2509.06754`), proved under standard Lean axioms.

## Main results

- `predIdx_coords_col_pos`, `predIdx_coords_col_zero`, `predIdx_coordSum_succ`: the row-major
  predecessor order (`main.tex`, Section 3.1.1) forms a spanning tree rooted at `(0, 0)` where
  every step increments the Manhattan distance `i + j` by `1`.
- `radialKey_injective`, `radialOrder_zero`, `diffusionStepPerm_at_pred`,
  `diffusionStepPerm_weight_le_of_dist_lt`, `freqOrder_tie_break`: uniqueness, bijectivity,
  tie-breaking, and distance-frequency monotonicity of the single-step self-adaptive diffusion
  mapping (`main.tex`, Section 3.1.2).
- `freqOrder_chaotic_preserves_strict_count_order`, `count_comp_freqOrder_chaotic_eq`,
  `diffusionStepPerm_at_pred_min_count`: chaotic initialization in `[0, 1)` preserves all strict
  integer-count inequalities and leaves the sorted integer-count profile invariant, altering only
  equal-count tie-breaking (`main.tex`, Section 3.2).
- `adaptiveUndiffuse_adaptiveDiffuse`, `adaptiveDiffuse_adaptiveUndiffuse`, `adaptiveDiffuseEquiv`:
  exact two-sided lossless reversibility of self-adaptive diffusion (`main.tex`, Section 4.5).
- `adaptiveDiffuse_constImage_balanced`, `adaptiveDiffuse_constImage_uniform_of_dvd`: histogram
  balance `|hist(g₁) - hist(g₂)| ≤ 1` and exact uniformity when `L ∣ M * N` on constant images
  (`main.tex`, Section 3.1).
- `adaptiveDiffuse_chessboardImage`: exact collapse of the extreme `(0, L - 1)` chessboard image
  to the constant `0` image under any `[0, 1)` chaotic initialization (`main.tex`, Section 6.2.2).
- `adaptiveUndiffuse_crop_origin_propagates`: a single-pixel cropping perturbation at `(0, 0)`
  propagates to the undamaged neighbor `(0, 1)` during decryption (`main.tex`, Section 6.2.1).
-/

public section

namespace Papers.arxiv_2509_06754

/-! ### 1. Row-Major Predecessor Spanning Tree (Section 3.1.1) -/

/-- For a pixel `(i, j)` with `j > 0`, its row-major predecessor is `(i, j - 1)` (`main.tex`,
Section 3.1.1). -/
theorem predIdx_coords_col_pos {M N : ℕ} (i : Fin M) (j : Fin N) (hj : 0 < j.val) :
    have hk : 0 < (finProdFinEquiv (i, j)).val := by
      simp only [finProdFinEquiv_apply_val]
      omega
    finProdFinEquiv.symm (predIdx (finProdFinEquiv (i, j)) hk) =
      (i, ⟨j.val - 1, by omega⟩) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [predIdx_val, predNat_eq, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  dsimp only
  have hmod : (j.val + N * i.val) % N = j.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hne : (j.val + N * i.val) % N ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  omega

/-- For a pixel `(i, 0)` with `i > 0`, its row-major predecessor is `(i - 1, 0)` (`main.tex`,
Section 3.1.1). -/
theorem predIdx_coords_col_zero {M N : ℕ} [NeZero N] (i : Fin M) (hi : 0 < i.val) :
    have hk : 0 < (finProdFinEquiv (i, (⟨0, NeZero.pos N⟩ : Fin N))).val := by
      simp only [finProdFinEquiv_apply_val, zero_add]
      exact Nat.mul_pos (NeZero.pos N) hi
    finProdFinEquiv.symm (predIdx (finProdFinEquiv (i, (⟨0, NeZero.pos N⟩ : Fin N))) hk) =
      (⟨i.val - 1, by omega⟩, ⟨0, NeZero.pos N⟩) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [predIdx_val, predNat_eq, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  simp only [zero_add]
  have hmod : (N * i.val) % N = 0 := Nat.mul_mod_right N i.val
  simp only [hmod, ↓reduceIte]
  have hmul : N * (i.val - 1) + N = N * i.val := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
  omega

/-- Every non-origin pixel increases the coordinate sum `i + j` by exactly `1` over its
row-major predecessor. -/
theorem predIdx_coordSum_succ {M N : ℕ} (k : Fin (M * N)) (hk : 0 < k.val) :
    let p := finProdFinEquiv.symm k
    let q := finProdFinEquiv.symm (predIdx k hk)
    q.1.val + q.2.val + 1 = p.1.val + p.2.val := by
  have hN : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    have := k.isLt
    simp [hN0] at this
  let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
  set p := finProdFinEquiv.symm k with hp
  have hk_eq : k = finProdFinEquiv p := (Equiv.apply_symm_apply finProdFinEquiv k).symm
  rcases p with ⟨i, j⟩
  by_cases hj : 0 < j.val
  · have hstep := predIdx_coords_col_pos i j hj
    have hq : finProdFinEquiv.symm (predIdx k hk) = (i, ⟨j.val - 1, by omega⟩) := by
      convert hstep using 2
      exact Fin.ext (by rw [predIdx_val, predIdx_val, hk_eq])
    dsimp only
    rw [hq]
    dsimp only
    omega
  · have hjval : j.val = 0 := by omega
    have hj0 : j = ⟨0, hN⟩ := Fin.ext hjval
    have hi : 0 < i.val := by
      have hk_val : k.val = j.val + N * i.val := by
        have := congrArg Fin.val hk_eq
        simpa only [finProdFinEquiv_apply_val] using this
      rw [hjval, zero_add] at hk_val
      by_contra hi0
      have hi_eq : i.val = 0 := by omega
      rw [hi_eq, mul_zero] at hk_val
      omega
    have hstep := predIdx_coords_col_zero (N := N) i hi
    have hq : finProdFinEquiv.symm (predIdx k hk) = (⟨i.val - 1, by omega⟩, ⟨0, hN⟩) := by
      convert hstep using 2
      apply Fin.ext
      rw [predIdx_val, predIdx_val, hk_eq, hj0]
    dsimp only
    rw [hq, hj0]
    dsimp only
    omega

/-! ### 2. Single-Step Radial-Frequency Permutation (Section 3.1.2) -/

private lemma sort_symm_eq_last_of_strict_max {α : Type*} [LinearOrder α] {L : ℕ} (hL : 0 < L)
    (f : Fin L → α) (m : Fin L) (hm : ∀ x : Fin L, x ≠ m → f x < f m) :
    (Tuple.sort f).symm m = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  set r := (Tuple.sort f).symm m
  set last : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  by_contra hne
  have hlt : r < last := lt_of_le_of_ne (by change r.val ≤ L - 1; omega) hne
  have hmono : f (Tuple.sort f r) ≤ f (Tuple.sort f last) := Tuple.monotone_sort f hlt.le
  have hrm : Tuple.sort f r = m := Equiv.apply_symm_apply _ m
  have hyne : Tuple.sort f last ≠ m := by
    intro heq
    have : last = r := (Tuple.sort f).injective (heq.trans hrm.symm)
    exact hne this.symm
  rw [hrm] at hmono
  exact not_lt_of_ge hmono (hm (Tuple.sort f last) hyne)

private lemma sort_eq_last_of_strict_max {α : Type*} [LinearOrder α] {L : ℕ} (hL : 0 < L)
    (f : Fin L → α) (m : Fin L) (hm : ∀ x : Fin L, x ≠ m → f x < f m) :
    Tuple.sort f ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = m := by
  have h := sort_symm_eq_last_of_strict_max hL f m hm
  rw [← h, Equiv.apply_symm_apply]

/-- The radial placement key is injective: distinct grayscale slots never receive the same
`(distance, side)` key (`main.tex`, Section 3.1.2). -/
theorem radialKey_injective {L : ℕ} (leftFirst : Bool) (p : Fin L) :
    Function.Injective (radialKey leftFirst p) := by
  intro x y hxy
  rw [radialKey_eq, radialKey_eq] at hxy
  have hpair := congrArg ofLex hxy
  simp only [ofLex_toLex, Prod.mk.injEq] at hpair
  rcases hpair with ⟨hdist, hside⟩
  rw [natDist_eq, natDist_eq] at hdist
  apply Fin.ext
  cases leftFirst
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide] at hside
    omega
  · simp only [↓reduceIte, decide_eq_decide] at hside
    omega

/-- The predicted grayscale value `p` always occupies radial rank `0` (`main.tex`, Section 3.1.2).
-/
theorem radialOrder_zero {L : ℕ} [NeZero L] (leftFirst : Bool) (p : Fin L) :
    radialOrder leftFirst p ⟨0, NeZero.pos L⟩ = p := by
  rw [radialOrder_eq]
  set r := (Tuple.sort (radialKey leftFirst p)).symm p
  have hle : radialKey leftFirst p (Tuple.sort (radialKey leftFirst p) ⟨0, NeZero.pos L⟩) ≤
      radialKey leftFirst p (Tuple.sort (radialKey leftFirst p) r) :=
    Tuple.monotone_sort (radialKey leftFirst p) (Fin.zero_le r)
  rw [Equiv.apply_symm_apply] at hle
  have hpkey : radialKey leftFirst p p = toLex (0, false) := by
    rw [radialKey_eq, natDist_eq]
    cases leftFirst <;> simp
  rw [hpkey] at hle
  have hbot : toLex ((0 : ℕ), false) ≤
      radialKey leftFirst p (Tuple.sort (radialKey leftFirst p) ⟨0, NeZero.pos L⟩) := by
    rw [radialKey_eq]
    refine Prod.Lex.toLex_le_toLex.mpr ?_
    by_cases h0 : natDist (Tuple.sort (radialKey leftFirst p) ⟨0, NeZero.pos L⟩).val p.val = 0
    · right
      exact ⟨h0.symm, Bool.false_le _⟩
    · left
      exact Nat.pos_of_ne_zero h0
  have heq : radialKey leftFirst p (Tuple.sort (radialKey leftFirst p) ⟨0, NeZero.pos L⟩) =
      radialKey leftFirst p p := by
    rw [hpkey]
    exact le_antisymm hle hbot
  exact radialKey_injective leftFirst p heq

/-- Inverse radial rank of `p` is `0`. -/
theorem radialOrder_symm_self {L : ℕ} [NeZero L] (leftFirst : Bool) (p : Fin L) :
    (radialOrder leftFirst p).symm p = ⟨0, NeZero.pos L⟩ := by
  rw [Equiv.symm_apply_eq]
  exact (radialOrder_zero leftFirst p).symm

/-- Slots strictly closer to `p` have strictly smaller radial rank (`main.tex`, Section 3.1.2). -/
theorem radialOrder_symm_lt_of_dist_lt {L : ℕ} (leftFirst : Bool) (p x y : Fin L)
    (hxy : natDist x.val p.val < natDist y.val p.val) :
    (radialOrder leftFirst p).symm x < (radialOrder leftFirst p).symm y := by
  rw [radialOrder_eq]
  by_contra hnot
  have hle : (Tuple.sort (radialKey leftFirst p)).symm y ≤
      (Tuple.sort (radialKey leftFirst p)).symm x := not_lt.mp hnot
  have hmono := Tuple.monotone_sort (radialKey leftFirst p) hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  have hlt : radialKey leftFirst p x < radialKey leftFirst p y := by
    rw [radialKey_eq, radialKey_eq]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hxy)
  exact not_lt_of_ge hmono hlt

/-- The predicted grayscale value `p` is always mapped to the minimum-weight grayscale level
(`main.tex`, Section 3.1.2). -/
theorem diffusionStepPerm_at_pred {L : ℕ} [NeZero L] (leftFirst : Bool) (w : Fin L → ℝ)
    (p : Fin L) :
    diffusionStepPerm leftFirst w p p = freqOrder w ⟨0, NeZero.pos L⟩ := by
  rw [diffusionStepPerm_apply, radialOrder_symm_self]

/-- Distance-frequency monotonicity (`main.tex`, Section 3.1.2): grayscale slots closer to the
predicted value `p` are assigned lower (or equal) frequency weights. -/
theorem diffusionStepPerm_weight_le_of_dist_lt {L : ℕ} (leftFirst : Bool) (w : Fin L → ℝ)
    (p x y : Fin L) (hxy : natDist x.val p.val < natDist y.val p.val) :
    w (diffusionStepPerm leftFirst w p x) ≤ w (diffusionStepPerm leftFirst w p y) := by
  rw [diffusionStepPerm_apply, diffusionStepPerm_apply, freqOrder_eq]
  exact Tuple.monotone_sort w (radialOrder_symm_lt_of_dist_lt leftFirst p x y hxy).le

/-- Tie-breaking uniqueness (`main.tex`, Section 3.1.2): among grayscale values with equal weight,
the smaller grayscale value takes precedence in `freqOrder`. -/
theorem freqOrder_tie_break {L : ℕ} (w : Fin L → ℝ) {g₁ g₂ : Fin L} (h : w g₁ = w g₂) :
    g₁ ≤ g₂ ↔ (freqOrder w).symm g₁ ≤ (freqOrder w).symm g₂ := by
  rw [freqOrder_eq]
  exact (Tuple.isStable_iff w (Tuple.sort w)).mp (Tuple.isStable_sort w) h

/-- When `p = 0` and `2 ≤ L`, the farthest slot `L - 1` receives the last radial rank `L - 1`. -/
theorem radialOrder_symm_last_of_zero {L : ℕ} (hL : 2 ≤ L) (leftFirst : Bool) :
    (radialOrder leftFirst (⟨0, by omega⟩ : Fin L)).symm ⟨L - 1, by omega⟩ =
      ⟨L - 1, by omega⟩ := by
  rw [radialOrder_eq]
  refine sort_symm_eq_last_of_strict_max (by omega) _ _ fun x hx ↦ ?_
  rw [radialKey_eq, radialKey_eq]
  refine Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
  rw [natDist_eq, natDist_eq]
  have hxval : x.val ≠ L - 1 := fun h ↦ hx (Fin.ext h)
  have hxlt : x.val < L := x.isLt
  dsimp only
  omega

/-- When `p = L - 1` and `2 ≤ L`, the farthest slot `0` receives the last radial rank `L - 1`. -/
theorem radialOrder_symm_last_of_max {L : ℕ} (hL : 2 ≤ L) (leftFirst : Bool) :
    (radialOrder leftFirst (⟨L - 1, by omega⟩ : Fin L)).symm ⟨0, by omega⟩ =
      ⟨L - 1, by omega⟩ := by
  rw [radialOrder_eq]
  refine sort_symm_eq_last_of_strict_max (by omega) _ _ fun x hx ↦ ?_
  rw [radialKey_eq, radialKey_eq]
  refine Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
  rw [natDist_eq, natDist_eq]
  have hxval : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
  have hxlt : x.val < L := x.isLt
  dsimp only
  omega

/-! ### 3. Chaotic Sequence Initialization Optimization (Section 3.2) -/

/-- Any initial perturbation `init : Fin L → ℝ` in `[0, 1)` strictly preserves every strict
inequality between integer grayscale occurrence counts (`main.tex`, Section 3.2). -/
theorem histogramWeight_lt_of_count_lt {L : ℕ} (count : Fin L → ℕ) {init : Fin L → ℝ}
    (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) {g₁ g₂ : Fin L} (hlt : count g₁ < count g₂) :
    histogramWeight count init g₁ < histogramWeight count init g₂ := by
  rw [histogramWeight_apply, histogramWeight_apply]
  have h1 : (count g₁ : ℝ) + 1 ≤ (count g₂ : ℝ) := by exact_mod_cast hlt
  linarith [(hinit g₁).2, (hinit g₂).1]

/-- For equal integer counts, the perturbed weight order reduces solely to the chaotic
initialization order (`main.tex`, Section 3.2). -/
theorem histogramWeight_lt_iff_init_lt_of_count_eq {L : ℕ} (count : Fin L → ℕ)
    (init : Fin L → ℝ) {g₁ g₂ : Fin L} (heq : count g₁ = count g₂) :
    histogramWeight count init g₁ < histogramWeight count init g₂ ↔ init g₁ < init g₂ := by
  rw [histogramWeight_apply, histogramWeight_apply, heq, add_lt_add_iff_left]

/-- Chaotic initialization in `[0, 1)` preserves the strict ordering of unequal integer counts
inside `freqOrder` (`main.tex`, Section 3.2). -/
theorem freqOrder_chaotic_preserves_strict_count_order {L : ℕ} (count : Fin L → ℕ)
    {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) {g₁ g₂ : Fin L}
    (hlt : count g₁ < count g₂) :
    (freqOrder (histogramWeight count init)).symm g₁ <
      (freqOrder (histogramWeight count init)).symm g₂ := by
  rw [freqOrder_eq]
  by_contra hnot
  have hle : (Tuple.sort (histogramWeight count init)).symm g₂ ≤
      (Tuple.sort (histogramWeight count init)).symm g₁ := not_lt.mp hnot
  have hmono := Tuple.monotone_sort (histogramWeight count init) hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  exact not_lt_of_ge hmono (histogramWeight_lt_of_count_lt count hinit hlt)

/-- The integer count sequence sorted by chaotic-initialized weights is monotone (`main.tex`,
Section 3.2). -/
theorem count_comp_freqOrder_chaotic_monotone {L : ℕ} (count : Fin L → ℕ) {init : Fin L → ℝ}
    (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) :
    Monotone (count ∘ freqOrder (histogramWeight count init)) := by
  intro i j hij
  by_contra hnot
  have hlt : count (freqOrder (histogramWeight count init) j) <
      count (freqOrder (histogramWeight count init) i) := not_le.mp hnot
  have hw := histogramWeight_lt_of_count_lt count hinit hlt
  have hmono := Tuple.monotone_sort (histogramWeight count init) hij
  rw [freqOrder_eq] at hw
  exact not_lt_of_ge hmono hw

/-- Chaotic initialization in `[0, 1)` leaves the sorted integer-count profile completely
unchanged (`main.tex`, Section 3.2): `count ∘ freqOrder (count + init) = count ∘ freqOrder count`.
-/
theorem count_comp_freqOrder_chaotic_eq {L : ℕ} (count : Fin L → ℕ) {init : Fin L → ℝ}
    (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) :
    count ∘ freqOrder (histogramWeight count init) =
      count ∘ freqOrder (fun g ↦ (count g : ℝ)) := by
  have h0 : ∀ _ : Fin L, 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 1 := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hm1 : Monotone (count ∘ freqOrder (histogramWeight count init)) :=
    count_comp_freqOrder_chaotic_monotone count hinit
  have hm2 : Monotone (count ∘ freqOrder (fun g ↦ (count g : ℝ))) := by
    have hfun : (fun g ↦ (count g : ℝ)) = histogramWeight count (fun _ ↦ 0) := by
      funext g
      rw [histogramWeight_apply, add_zero]
    rw [hfun]
    exact count_comp_freqOrder_chaotic_monotone count h0
  exact Tuple.unique_monotone hm1 hm2

/-- Under any chaotic initialization in `[0, 1)`, the predicted grayscale value `p` always maps to
a grayscale level attaining the global minimum integer count (`main.tex`, Sections 3.1.2 & 3.2). -/
theorem diffusionStepPerm_at_pred_min_count {L : ℕ} [NeZero L] (leftFirst : Bool)
    (count : Fin L → ℕ) {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1)
    (p g : Fin L) :
    count (diffusionStepPerm leftFirst (histogramWeight count init) p p) ≤ count g := by
  rw [diffusionStepPerm_at_pred]
  have hm := count_comp_freqOrder_chaotic_monotone count hinit
  have h0le : (⟨0, NeZero.pos L⟩ : Fin L) ≤ (freqOrder (histogramWeight count init)).symm g :=
    Fin.zero_le _
  have hle := hm h0le
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hle

/-- If a unique grayscale level `g₀` has strictly larger integer count than all other levels, then
even under arbitrary `[0, 1)` chaotic initialization `freqOrder` places `g₀` at the last rank. -/
theorem freqOrder_last_unique_max {L : ℕ} (hL : 0 < L) (count : Fin L → ℕ) {init : Fin L → ℝ}
    (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) (g₀ : Fin L)
    (hmax : ∀ g : Fin L, g ≠ g₀ → count g < count g₀) :
    freqOrder (histogramWeight count init) ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = g₀ := by
  rw [freqOrder_eq]
  exact sort_eq_last_of_strict_max hL _ g₀ fun x hx ↦
    histogramWeight_lt_of_count_lt count hinit (hmax x hx)

/-! ### 4. Prefix Invariants and Lossless Reversibility (Sections 3 & 4.5) -/

/-- Once written at step `m < t₁`, a diffused pixel is never modified by subsequent steps. -/
theorem diffusePrefix_out_eq_of_lt {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ M * N)
    {m : Fin (M * N)} (hm : m.val < t₁) :
    (diffusePrefix leftFirst init plain t₂ h2).2 m =
      (diffusePrefix leftFirst init plain t₁ (le_trans h12 h2)).2 m := by
  induction t₂ with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have h1t : t₁ ≤ t := Nat.le_of_lt_succ hlt
      have hne : m ≠ ⟨t, h2⟩ := fun h ↦ by
        have hv : m.val = t := congrArg Fin.val h
        omega
      by_cases ht0 : t = 0
      · omega
      · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
        rw [diffusePrefix_succ_pos leftFirst init plain hpos h2]
        dsimp only
        rw [Function.update_of_ne hne]
        exact ih h1t (Nat.le_of_succ_le h2)

/-- Once recovered at step `m < t₁`, an undiffused pixel is never modified by subsequent steps. -/
theorem undiffusePrefix_out_eq_of_lt {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Fin (M * N) → Fin L) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ M * N)
    {m : Fin (M * N)} (hm : m.val < t₁) :
    (undiffusePrefix leftFirst init cipher t₂ h2).2 m =
      (undiffusePrefix leftFirst init cipher t₁ (le_trans h12 h2)).2 m := by
  induction t₂ with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have h1t : t₁ ≤ t := Nat.le_of_lt_succ hlt
      have hne : m ≠ ⟨t, h2⟩ := fun h ↦ by
        have hv : m.val = t := congrArg Fin.val h
        omega
      by_cases ht0 : t = 0
      · omega
      · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
        rw [undiffusePrefix_succ_pos leftFirst init cipher hpos h2]
        dsimp only
        rw [Function.update_of_ne hne]
        exact ih h1t (Nat.le_of_succ_le h2)

/-- At step `t`, the running histogram of `diffusePrefix` equals the exact occurrence count of
grayscale `g` among the first `t` diffused pixels. -/
theorem diffusePrefix_hist_eq_card {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) (t : ℕ) (ht : t ≤ M * N) (g : Fin L) :
    (diffusePrefix leftFirst init plain t ht).1 g =
      (Finset.univ.filter fun m : Fin (M * N) ↦
        m.val < t ∧ (diffusePrefix leftFirst init plain t ht).2 m = g).card := by
  induction t generalizing g with
  | zero =>
    simp [diffusePrefix_zero]
  | succ t ih =>
    have htle : t ≤ M * N := Nat.le_of_succ_le ht
    let k : Fin (M * N) := ⟨t, ht⟩
    set st := diffusePrefix leftFirst init plain t htle
    let y : Fin L :=
      if h0 : t = 0 then plain k
      else diffusionStepPerm leftFirst (histogramWeight st.1 init)
        (plain (predIdx k (Nat.pos_of_ne_zero h0))) (plain k)
    have hstep : diffusePrefix leftFirst init plain (t + 1) ht =
        (Function.update st.1 y (st.1 y + 1), Function.update st.2 k y) := by
      by_cases h0 : t = 0
      · subst h0
        simpa [y, st, k] using diffusePrefix_succ_zero leftFirst init plain ht
      · have hpos : 0 < t := Nat.pos_of_ne_zero h0
        simpa [y, st, k, h0] using diffusePrefix_succ_pos leftFirst init plain hpos ht
    rw [hstep]
    dsimp only
    have hfilt_lt :
        (Finset.univ.filter fun m : Fin (M * N) ↦ m.val < t ∧ Function.update st.2 k y m = g) =
          (Finset.univ.filter fun m : Fin (M * N) ↦ m.val < t ∧ st.2 m = g) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hm, heq⟩
      · have hne : m ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega
        rw [Function.update_of_ne hne] at heq
        exact ⟨hm, heq⟩
      · have hne : m ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega
        rw [Function.update_of_ne hne]
        exact ⟨hm, heq⟩
    by_cases hgy : g = y
    · rw [hgy, Function.update_self, ih htle y]
      have hset : (Finset.univ.filter fun m : Fin (M * N) ↦
          m.val < t + 1 ∧ Function.update st.2 k y m = y) =
          insert k (Finset.univ.filter fun m : Fin (M * N) ↦
            m.val < t ∧ Function.update st.2 k y m = y) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hm, heq⟩
          by_cases hmk : m = k
          · exact Or.inl hmk
          · right
            have : m.val ≠ t := fun h ↦ hmk (Fin.ext h)
            exact ⟨by omega, heq⟩
        · rintro (rfl | ⟨hm, heq⟩)
          · exact ⟨Nat.lt_succ_self t, Function.update_self k y st.2⟩
          · exact ⟨Nat.lt_succ_of_lt hm, heq⟩
      have hk_not : k ∉ (Finset.univ.filter fun m : Fin (M * N) ↦
          m.val < t ∧ Function.update st.2 k y m = y) := by
        simp [k]
      rw [hset, Finset.card_insert_of_notMem hk_not]
      rw [hgy] at hfilt_lt
      rw [hfilt_lt]
    · rw [Function.update_of_ne hgy, ih htle g]
      have hset : (Finset.univ.filter fun m : Fin (M * N) ↦
          m.val < t + 1 ∧ Function.update st.2 k y m = g) =
          (Finset.univ.filter fun m : Fin (M * N) ↦
            m.val < t ∧ Function.update st.2 k y m = g) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hm, heq⟩
          by_cases hmk : m = k
          · subst hmk
            rw [Function.update_self] at heq
            exact False.elim (hgy heq.symm)
          · have : m.val ≠ t := fun h ↦ hmk (Fin.ext h)
            exact ⟨by omega, heq⟩
        · rintro ⟨hm, heq⟩
          exact ⟨Nat.lt_succ_of_lt hm, heq⟩
      rw [hset, hfilt_lt]

/-- At completion `t = M * N`, the final histogram of `diffusePrefix` equals `imageHistogram` of
the diffused image. -/
theorem diffusePrefix_final_hist_eq_imageHistogram {M N L : ℕ} (leftFirst : Bool)
    (init : Fin L → ℝ) (img : Image M N L) (g : Fin L) :
    (diffusePrefix leftFirst init (imageToLinear img) (M * N) le_rfl).1 g =
      imageHistogram (adaptiveDiffuse leftFirst init img) g := by
  rw [imageHistogram_eq_linearHistogram, adaptiveDiffuse_eq, imageToLinear_linearToImage,
    linearHistogram_eq, diffusePrefix_hist_eq_card]
  congr 1
  ext m
  simp

private lemma undiffusePrefix_diffusePrefix_inv {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (plain : Fin (M * N) → Fin L) :
    let cipher := (diffusePrefix leftFirst init plain (M * N) le_rfl).2
    ∀ (t : ℕ) (ht : t ≤ M * N),
      (undiffusePrefix leftFirst init cipher t ht).1 =
          (diffusePrefix leftFirst init plain t ht).1 ∧
        ∀ m : Fin (M * N), m.val < t →
          (undiffusePrefix leftFirst init cipher t ht).2 m = plain m := by
  intro cipher t ht
  induction t with
  | zero =>
    rw [undiffusePrefix_zero, diffusePrefix_zero]
    refine ⟨rfl, fun m hm ↦ (Nat.not_lt_zero m.val hm).elim⟩
  | succ t ih =>
    have htle : t ≤ M * N := Nat.le_of_succ_le ht
    obtain ⟨hhist, hrec⟩ := ih htle
    let k : Fin (M * N) := ⟨t, ht⟩
    have hck : cipher k = (diffusePrefix leftFirst init plain (t + 1) ht).2 k :=
      diffusePrefix_out_eq_of_lt leftFirst init plain ht le_rfl (Nat.lt_succ_self t)
    by_cases ht0 : t = 0
    · subst ht0
      rw [undiffusePrefix_succ_zero, diffusePrefix_succ_zero]
      have hck0 : cipher ⟨0, ht⟩ = plain ⟨0, ht⟩ := by
        rw [hck, diffusePrefix_succ_zero]
        dsimp only
        exact Function.update_self (⟨0, ht⟩ : Fin (M * N)) (plain ⟨0, ht⟩) plain
      refine ⟨by simp [hck0], fun m hm ↦ ?_⟩
      have hm0 : m = ⟨0, ht⟩ := Fin.ext (Nat.lt_one_iff.mp hm)
      subst hm0
      simp [hck0]
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      rw [undiffusePrefix_succ_pos leftFirst init cipher hpos ht,
        diffusePrefix_succ_pos leftFirst init plain hpos ht]
      dsimp only
      have hpred_lt : (predIdx k hpos).val < t := predIdx_val_lt k hpos
      have hpred_eq :
          (undiffusePrefix leftFirst init cipher t htle).2 (predIdx k hpos) =
            plain (predIdx k hpos) := hrec (predIdx k hpos) hpred_lt
      have hck_val : cipher k =
          diffusionStepPerm leftFirst
            (histogramWeight (diffusePrefix leftFirst init plain t htle).1 init)
            (plain (predIdx k hpos)) (plain k) := by
        rw [hck, diffusePrefix_succ_pos leftFirst init plain hpos ht]
        dsimp only
        exact Function.update_self k _ _
      rw [hhist, hpred_eq, hck_val, Equiv.symm_apply_apply]
      refine ⟨rfl, fun m hm ↦ ?_⟩
      by_cases hmk : m = k
      · rw [hmk, Function.update_self]
      · rw [Function.update_of_ne hmk]
        have : m.val ≠ t := fun h ↦ hmk (Fin.ext h)
        exact hrec m (by omega)

/-- Left inverse of self-adaptive diffusion (`main.tex`, Section 4.5): `adaptiveUndiffuse`
losslessly recovers every plaintext image. -/
theorem adaptiveUndiffuse_adaptiveDiffuse {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (img : Image M N L) :
    adaptiveUndiffuse leftFirst init (adaptiveDiffuse leftFirst init img) = img := by
  rw [adaptiveUndiffuse_eq, adaptiveDiffuse_eq, imageToLinear_linearToImage]
  have h := (undiffusePrefix_diffusePrefix_inv leftFirst init (imageToLinear img) (M * N) le_rfl).2
  have hlin : (undiffusePrefix leftFirst init
      (diffusePrefix leftFirst init (imageToLinear img) (M * N) le_rfl).2 (M * N) le_rfl).2 =
      imageToLinear img := funext fun m ↦ h m m.isLt
  rw [hlin, linearToImage_imageToLinear]

private lemma diffusePrefix_undiffusePrefix_inv {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Fin (M * N) → Fin L) :
    let plain := (undiffusePrefix leftFirst init cipher (M * N) le_rfl).2
    ∀ (t : ℕ) (ht : t ≤ M * N),
      (diffusePrefix leftFirst init plain t ht).1 =
          (undiffusePrefix leftFirst init cipher t ht).1 ∧
        ∀ m : Fin (M * N), m.val < t →
          (diffusePrefix leftFirst init plain t ht).2 m = cipher m := by
  intro plain t ht
  induction t with
  | zero =>
    rw [diffusePrefix_zero, undiffusePrefix_zero]
    refine ⟨rfl, fun m hm ↦ (Nat.not_lt_zero m.val hm).elim⟩
  | succ t ih =>
    have htle : t ≤ M * N := Nat.le_of_succ_le ht
    obtain ⟨hhist, hdiff⟩ := ih htle
    let k : Fin (M * N) := ⟨t, ht⟩
    have hpk : plain k = (undiffusePrefix leftFirst init cipher (t + 1) ht).2 k :=
      undiffusePrefix_out_eq_of_lt leftFirst init cipher ht le_rfl (Nat.lt_succ_self t)
    by_cases ht0 : t = 0
    · subst ht0
      rw [diffusePrefix_succ_zero, undiffusePrefix_succ_zero]
      have hpk0 : plain ⟨0, ht⟩ = cipher ⟨0, ht⟩ := by
        rw [hpk, undiffusePrefix_succ_zero]
        dsimp only
        exact Function.update_self (⟨0, ht⟩ : Fin (M * N)) (cipher ⟨0, ht⟩) cipher
      refine ⟨by simp [hpk0], fun m hm ↦ ?_⟩
      have hm0 : m = ⟨0, ht⟩ := Fin.ext (Nat.lt_one_iff.mp hm)
      subst hm0
      simp [hpk0]
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      rw [diffusePrefix_succ_pos leftFirst init plain hpos ht,
        undiffusePrefix_succ_pos leftFirst init cipher hpos ht]
      dsimp only
      have hpred_lt : (predIdx k hpos).val < t := predIdx_val_lt k hpos
      have hpred_eq : plain (predIdx k hpos) =
          (undiffusePrefix leftFirst init cipher t htle).2 (predIdx k hpos) :=
        undiffusePrefix_out_eq_of_lt leftFirst init cipher htle le_rfl hpred_lt
      have hpk_val : plain k =
          (diffusionStepPerm leftFirst
            (histogramWeight (undiffusePrefix leftFirst init cipher t htle).1 init)
            ((undiffusePrefix leftFirst init cipher t htle).2 (predIdx k hpos))).symm
            (cipher k) := by
        rw [hpk, undiffusePrefix_succ_pos leftFirst init cipher hpos ht]
        dsimp only
        exact Function.update_self k _ _
      rw [hhist, hpred_eq, hpk_val, Equiv.apply_symm_apply]
      refine ⟨rfl, fun m hm ↦ ?_⟩
      by_cases hmk : m = k
      · rw [hmk, Function.update_self]
      · rw [Function.update_of_ne hmk]
        have : m.val ≠ t := fun h ↦ hmk (Fin.ext h)
        exact hdiff m (by omega)

/-- Right inverse of self-adaptive diffusion (`main.tex`, Section 4.5): `adaptiveDiffuse` is
surjective and strictly two-sided invertible. -/
theorem adaptiveDiffuse_adaptiveUndiffuse {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ)
    (cipher : Image M N L) :
    adaptiveDiffuse leftFirst init (adaptiveUndiffuse leftFirst init cipher) = cipher := by
  rw [adaptiveDiffuse_eq, adaptiveUndiffuse_eq, imageToLinear_linearToImage]
  have h :=
    (diffusePrefix_undiffusePrefix_inv leftFirst init (imageToLinear cipher) (M * N) le_rfl).2
  have hlin : (diffusePrefix leftFirst init
      (undiffusePrefix leftFirst init (imageToLinear cipher) (M * N) le_rfl).2 (M * N) le_rfl).2 =
      imageToLinear cipher := funext fun m ↦ h m m.isLt
  rw [hlin, linearToImage_imageToLinear]

/-- Self-adaptive diffusion packaged as a permutation (bijection) on `Image M N L`. -/
noncomputable def adaptiveDiffuseEquiv {M N L : ℕ} (leftFirst : Bool) (init : Fin L → ℝ) :
    Equiv.Perm (Image M N L) where
  toFun := adaptiveDiffuse leftFirst init
  invFun := adaptiveUndiffuse leftFirst init
  left_inv := adaptiveUndiffuse_adaptiveDiffuse leftFirst init
  right_inv := adaptiveDiffuse_adaptiveUndiffuse leftFirst init

/-! ### 5. Constant-Image Histogram Balance and Exact Uniformity (Section 3.1) -/

private lemma diffusePrefix_const_balanced {M N L : ℕ} [NeZero L] (leftFirst : Bool)
    {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) (c : Fin L) :
    ∀ (t : ℕ) (ht : t ≤ M * N),
      ∀ g₁ g₂ : Fin L,
        (diffusePrefix leftFirst init (fun _ ↦ c) t ht).1 g₁ ≤
          (diffusePrefix leftFirst init (fun _ ↦ c) t ht).1 g₂ + 1 := by
  intro t ht
  induction t with
  | zero =>
    intro g₁ g₂
    simp [diffusePrefix_zero]
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      intro g₁ g₂
      rw [diffusePrefix_succ_zero]
      dsimp only
      by_cases h1 : g₁ = c <;> by_cases h2 : g₂ = c <;> simp [h1, h2]
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      have htle : t ≤ M * N := Nat.le_of_succ_le ht
      have hbal := ih htle
      rw [diffusePrefix_succ_pos leftFirst init (fun _ ↦ c) hpos ht]
      dsimp only
      set st := diffusePrefix leftFirst init (fun _ ↦ c) t htle
      set y := diffusionStepPerm leftFirst (histogramWeight st.1 init) c c
      have hy_min : ∀ g : Fin L, st.1 y ≤ st.1 g :=
        diffusionStepPerm_at_pred_min_count leftFirst st.1 hinit c
      intro g₁ g₂
      by_cases h1 : g₁ = y
      · subst h1
        rw [Function.update_self]
        by_cases h2 : g₂ = y
        · subst h2
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne h2]
          have := hy_min g₂
          omega
      · rw [Function.update_of_ne h1]
        by_cases h2 : g₂ = y
        · subst h2
          rw [Function.update_self]
          have := hbal g₁ y
          omega
        · rw [Function.update_of_ne h2]
          exact hbal g₁ g₂

/-- Constant-image histogram balance (`main.tex`, Section 3.1): after self-adaptive diffusion with
any `[0, 1)` chaotic initialization, every pair of grayscale occurrence counts differs by at most
`1`. -/
theorem adaptiveDiffuse_constImage_balanced {M N L : ℕ} [NeZero L] (leftFirst : Bool)
    {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) (c : Fin L) (g₁ g₂ : Fin L) :
    imageHistogram (adaptiveDiffuse leftFirst init (constImage M N c)) g₁ ≤
      imageHistogram (adaptiveDiffuse leftFirst init (constImage M N c)) g₂ + 1 := by
  rw [← diffusePrefix_final_hist_eq_imageHistogram, ← diffusePrefix_final_hist_eq_imageHistogram]
  have hlin : imageToLinear (constImage M N c) = fun _ ↦ c :=
    funext fun _ ↦ by rw [imageToLinear_apply, constImage_apply]
  rw [hlin]
  exact diffusePrefix_const_balanced leftFirst hinit c (M * N) le_rfl g₁ g₂

/-- Total sum of the image histogram equals the total number of pixels `M * N`. -/
theorem sum_imageHistogram {M N L : ℕ} (img : Image M N L) :
    ∑ g : Fin L, imageHistogram img g = M * N := by
  have hpart :
      ∑ g : Fin L, (Finset.univ.filter fun p : Fin M × Fin N ↦ img p.1 p.2 = g).card =
        (Finset.univ : Finset (Fin M × Fin N)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  simpa [imageHistogram_eq, Fintype.card_prod, Fintype.card_fin] using hpart

/-- Exact grayscale uniformity on constant images (`main.tex`, Section 3.1): whenever `L ∣ M * N`
(for example, any `256 × 256` or `512 × 512` 8-bit grayscale image), self-adaptive diffusion with
any `[0, 1)` chaotic initialization makes every grayscale level occur exactly `(M * N) / L` times.
-/
theorem adaptiveDiffuse_constImage_uniform_of_dvd {M N L : ℕ} [NeZero L] (leftFirst : Bool)
    {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) (c : Fin L) (hdvd : L ∣ M * N)
    (g : Fin L) :
    imageHistogram (adaptiveDiffuse leftFirst init (constImage M N c)) g = (M * N) / L := by
  set h := imageHistogram (adaptiveDiffuse leftFirst init (constImage M N c))
  set q := (M * N) / L
  have hsum : ∑ x : Fin L, h x = L * q := by
    rw [sum_imageHistogram, Nat.mul_div_cancel' hdvd]
  have hbal : ∀ x y : Fin L, h x ≤ h y + 1 :=
    adaptiveDiffuse_constImage_balanced leftFirst hinit c
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ∀ x : Fin L, h x ≤ q := by
      intro x
      have := hbal x g
      omega
    have hstrict : ∑ x : Fin L, h x < ∑ _x : Fin L, q :=
      Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨g, Finset.mem_univ g, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
    omega
  · have hge : ∀ x : Fin L, q ≤ h x := by
      intro x
      have := hbal g x
      omega
    have hstrict : ∑ _x : Fin L, q < ∑ x : Fin L, h x :=
      Finset.sum_lt_sum (fun x _ ↦ hge x) ⟨g, Finset.mem_univ g, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
    omega

/-! ### 6. Formalization of Paper Limitations (Section 6.2) -/

private lemma diffusePrefix_chessboard_collapse {M N L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (leftFirst : Bool) {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) :
    let plain := imageToLinear (chessboardImage M N L)
    ∀ (t : ℕ) (ht : t ≤ M * N),
      (diffusePrefix leftFirst init plain t ht).1 ⟨0, NeZero.pos L⟩ = t ∧
      (∀ g : Fin L, g ≠ ⟨0, NeZero.pos L⟩ → (diffusePrefix leftFirst init plain t ht).1 g = 0) ∧
      (∀ m : Fin (M * N), m.val < t →
        (diffusePrefix leftFirst init plain t ht).2 m = ⟨0, NeZero.pos L⟩) := by
  intro plain t ht
  induction t with
  | zero =>
    rw [diffusePrefix_zero]
    refine ⟨rfl, fun _ _ ↦ rfl, fun m hm ↦ (Nat.not_lt_zero m.val hm).elim⟩
  | succ t ih =>
    have htle : t ≤ M * N := Nat.le_of_succ_le ht
    obtain ⟨h0cnt, hother, hout⟩ := ih htle
    let k : Fin (M * N) := ⟨t, ht⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [diffusePrefix_succ_zero]
      have hp0 : plain ⟨0, ht⟩ = ⟨0, NeZero.pos L⟩ := by
        have hN : 0 < N := by
          by_contra h
          have hN0 : N = 0 := by omega
          simp [hN0] at ht
        have hM : 0 < M := by
          by_contra h
          have hM0 : M = 0 := by omega
          simp [hM0] at ht
        have hsymm : finProdFinEquiv.symm (⟨0, ht⟩ : Fin (M * N)) = (⟨0, hM⟩, ⟨0, hN⟩) := by
          apply finProdFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          simp [finProdFinEquiv_apply_val]
        dsimp only [plain]
        rw [imageToLinear_apply, hsymm]
        exact chessboardImage_apply_even M N L ⟨0, hM⟩ ⟨0, hN⟩ (by simp)
      rw [hp0]
      refine ⟨by dsimp only; exact Function.update_self _ _ _, fun g hg ↦ ?_, fun m hm ↦ ?_⟩
      · dsimp only
        rw [Function.update_of_ne hg]
      · have hm0 : m = ⟨0, ht⟩ := Fin.ext (Nat.lt_one_iff.mp hm)
        subst hm0
        dsimp only
        exact Function.update_self (⟨0, ht⟩ : Fin (M * N)) (⟨0, NeZero.pos L⟩ : Fin L) plain
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      rw [diffusePrefix_succ_pos leftFirst init plain hpos ht]
      dsimp only
      set st := diffusePrefix leftFirst init plain t htle
      have hstep_sum := predIdx_coordSum_succ k hpos
      dsimp only at hstep_sum
      set p := finProdFinEquiv.symm k
      set q := finProdFinEquiv.symm (predIdx k hpos)
      have hrad_last :
          (radialOrder leftFirst (plain (predIdx k hpos))).symm (plain k) =
            ⟨L - 1, by omega⟩ := by
        dsimp only [plain]
        rw [imageToLinear_apply, imageToLinear_apply]
        by_cases hq_even : (q.1.val + q.2.val) % 2 = 0
        · have hp_odd : (p.1.val + p.2.val) % 2 ≠ 0 := by omega
          rw [chessboardImage_apply_even M N L q.1 q.2 hq_even,
            chessboardImage_apply_odd M N L p.1 p.2 hp_odd]
          exact radialOrder_symm_last_of_zero hL leftFirst
        · have hp_even : (p.1.val + p.2.val) % 2 = 0 := by omega
          rw [chessboardImage_apply_odd M N L q.1 q.2 hq_even,
            chessboardImage_apply_even M N L p.1 p.2 hp_even]
          exact radialOrder_symm_last_of_max hL leftFirst
      have hmax0 : ∀ g : Fin L, g ≠ ⟨0, NeZero.pos L⟩ → st.1 g < st.1 ⟨0, NeZero.pos L⟩ := by
        intro g hg
        rw [hother g hg, h0cnt]
        exact hpos
      have hy0 : diffusionStepPerm leftFirst (histogramWeight st.1 init)
          (plain (predIdx k hpos)) (plain k) = ⟨0, NeZero.pos L⟩ := by
        rw [diffusionStepPerm_apply, hrad_last]
        exact freqOrder_last_unique_max (NeZero.pos L) st.1 hinit ⟨0, NeZero.pos L⟩ hmax0
      rw [hy0]
      refine ⟨by rw [Function.update_self, h0cnt], fun g hg ↦ by
        rw [Function.update_of_ne hg]; exact hother g hg, fun m hm ↦ ?_⟩
      by_cases hmk : m = k
      · subst hmk
        exact Function.update_self k _ _
      · rw [Function.update_of_ne hmk]
        have : m.val ≠ t := fun h ↦ hmk (Fin.ext h)
        exact hout m (by omega)

/-- Extreme chessboard degradation theorem (`main.tex`, Section 6.2.2): on the extreme `(0, L - 1)`
chessboard image (`L ≥ 2`), self-adaptive diffusion maps every pixel to `0` under any `[0, 1)`
chaotic initialization, collapsing the grayscale distribution to a single peak. -/
theorem adaptiveDiffuse_chessboardImage {M N L : ℕ} [NeZero L] (hL : 2 ≤ L) (leftFirst : Bool)
    {init : Fin L → ℝ} (hinit : ∀ g, 0 ≤ init g ∧ init g < 1) :
    adaptiveDiffuse leftFirst init (chessboardImage M N L) = constImage M N ⟨0, NeZero.pos L⟩ := by
  rw [adaptiveDiffuse_eq]
  have hout := (diffusePrefix_chessboard_collapse hL leftFirst hinit (M * N) le_rfl).2.2
  funext i j
  rw [linearToImage_apply, constImage_apply]
  exact hout (finProdFinEquiv (i, j)) (finProdFinEquiv (i, j)).isLt

/-- Single-pixel cropping error propagation theorem (`main.tex`, Section 6.2.1): corrupting pixel
`(0, 0)` of the diffused constant-`0` image from `0` to `2` (`L ≥ 4`, `1 ≤ M`, `2 ≤ N`, zero
initialization) causes decryption to fail not only at `(0, 0)` but also at the undamaged adjacent
pixel `(0, 1)`, for both radial tie-breaking conventions `leftFirst`. -/
theorem adaptiveUndiffuse_crop_origin_propagates {M N L : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    (hL : 4 ≤ L) (leftFirst : Bool) :
    let zero : Fin L := ⟨0, by omega⟩
    let two : Fin L := ⟨2, by omega⟩
    let plain := constImage M N zero
    let cipher := adaptiveDiffuse leftFirst (fun _ ↦ 0) plain
    let cropped : Image M N L := fun i j ↦
      if i.val = 0 ∧ j.val = 0 then two else cipher i j
    adaptiveUndiffuse leftFirst (fun _ ↦ 0) cropped ⟨0, hM⟩ ⟨0, by omega⟩ ≠
        plain ⟨0, hM⟩ ⟨0, by omega⟩ ∧
      adaptiveUndiffuse leftFirst (fun _ ↦ 0) cropped ⟨0, hM⟩ ⟨1, hN⟩ ≠
        plain ⟨0, hM⟩ ⟨1, hN⟩ := by
  intro zero two plain cipher cropped
  have hMN2 : 2 ≤ M * N := by nlinarith
  have hMN1 : 1 ≤ M * N := by omega
  let idx0 : Fin (M * N) := ⟨0, by omega⟩
  let idx1 : Fin (M * N) := ⟨1, by omega⟩
  have hpair0 : finProdFinEquiv ((⟨0, hM⟩ : Fin M), (⟨0, by omega⟩ : Fin N)) = idx0 := by
    apply Fin.ext; simp [finProdFinEquiv_apply_val, idx0]
  have hpair1 : finProdFinEquiv ((⟨0, hM⟩ : Fin M), (⟨1, hN⟩ : Fin N)) = idx1 := by
    apply Fin.ext; simp [finProdFinEquiv_apply_val, idx1]
  have hpred1 : predIdx idx1 (by simp [idx1]) = idx0 := by
    apply Fin.ext
    rw [predIdx_val, predNat_eq]
    have hmod : (1 : ℕ) % N = 1 := Nat.mod_eq_of_lt hN
    simp [idx1, idx0, hmod]
  -- Compute `cipher (0, 1) = 1`.
  have hcipher1 : imageToLinear cipher idx1 = ⟨1, by omega⟩ := by
    dsimp only [cipher]
    rw [adaptiveDiffuse_eq, imageToLinear_linearToImage]
    have hout1 := diffusePrefix_out_eq_of_lt leftFirst (fun _ ↦ 0) (imageToLinear plain)
      hMN2 le_rfl (m := idx1) (by simp [idx1])
    rw [hout1, diffusePrefix_succ_pos leftFirst (fun _ ↦ 0) (imageToLinear plain)
      (by norm_num : 0 < 1) hMN2]
    dsimp only
    rw [Function.update_self]
    have hpl : imageToLinear plain = fun _ ↦ zero :=
      funext fun _ ↦ by dsimp only [plain]; rw [imageToLinear_apply, constImage_apply]
    have hst1 : (diffusePrefix leftFirst (fun _ ↦ 0) (imageToLinear plain) 1 hMN1).1 =
        Function.update (fun _ ↦ 0) zero 1 := by
      rw [diffusePrefix_succ_zero, hpl]
    rw [hst1, hpl]
    dsimp only
    let _ : NeZero L := ⟨by omega⟩
    rw [diffusionStepPerm_at_pred]
    have hmin1 : freqOrder (histogramWeight (Function.update (fun _ ↦ 0) zero 1) (fun _ ↦ 0))
        ⟨0, NeZero.pos L⟩ = ⟨1, by omega⟩ := by
      set w := histogramWeight (Function.update (fun _ ↦ 0) zero 1) (fun _ ↦ 0)
      set g1 : Fin L := ⟨1, by omega⟩
      set a := freqOrder w ⟨0, NeZero.pos L⟩
      have ha_le : w a ≤ w g1 := by
        dsimp only [a]
        rw [freqOrder_eq]
        have h0le : (⟨0, NeZero.pos L⟩ : Fin L) ≤ (Tuple.sort w).symm g1 := Fin.zero_le _
        have := Tuple.monotone_sort w h0le
        simpa [freqOrder_eq] using this
      have hg1_val : w g1 = 0 := by
        have hne : g1 ≠ zero := by intro h; have := congrArg Fin.val h; simp [g1, zero] at this
        simp [w, histogramWeight_apply, hne]
      have ha_ne0 : a ≠ zero := by
        intro h
        rw [h] at ha_le
        have h0 : w zero = 1 := by simp [w, histogramWeight_apply]
        linarith
      have ha_val : w a = 0 := by
        simp [w, histogramWeight_apply, ha_ne0]
      have htie := (freqOrder_tie_break w (ha_val.trans hg1_val.symm)).mpr
        (by
          have : (freqOrder w).symm a = ⟨0, NeZero.pos L⟩ := Equiv.symm_apply_apply _ _
          rw [this]
          exact Fin.zero_le _)
      exact Fin.ext (by
        have h2 : a.val ≠ 0 := fun h ↦ ha_ne0 (Fin.ext h)
        exact le_antisymm htie (Nat.pos_of_ne_zero h2))
    exact hmin1
  -- Compute `cropped` at `idx0` and `idx1`.
  have hcrop0 : imageToLinear cropped idx0 = two := by
    rw [imageToLinear_apply]
    have hsymm : finProdFinEquiv.symm idx0 = (⟨0, hM⟩, ⟨0, by omega⟩) := by
      rw [← hpair0, Equiv.symm_apply_apply]
    rw [hsymm]
    simp [cropped]
  have hcrop1 : imageToLinear cropped idx1 = ⟨1, by omega⟩ := by
    have heq : imageToLinear cropped idx1 = imageToLinear cipher idx1 := by
      rw [imageToLinear_apply, imageToLinear_apply]
      have hsymm : finProdFinEquiv.symm idx1 = (⟨0, hM⟩, ⟨1, hN⟩) := by
        rw [← hpair1, Equiv.symm_apply_apply]
      rw [hsymm]
      simp [cropped]
    exact heq.trans hcipher1
  -- First conjunct: pixel `(0, 0)` decrypts to `2 ≠ 0`.
  have hdec0 : adaptiveUndiffuse leftFirst (fun _ ↦ 0) cropped ⟨0, hM⟩ ⟨0, by omega⟩ = two := by
    rw [adaptiveUndiffuse_eq, linearToImage_apply, hpair0]
    have hout0 := undiffusePrefix_out_eq_of_lt leftFirst (fun _ ↦ 0) (imageToLinear cropped)
      hMN1 le_rfl (m := idx0) (by simp [idx0])
    rw [hout0, undiffusePrefix_succ_zero]
    dsimp only
    rw [Function.update_self]
    exact hcrop0
  refine ⟨?_, ?_⟩
  · dsimp only [plain]
    rw [hdec0, constImage_apply]
    intro h
    have := congrArg Fin.val h
    simp [two, zero] at this
  · -- Second conjunct: pixel `(0, 1)` decrypts to `radialOrder leftFirst 2 1 ∈ {1, 3}`, never `0`.
    dsimp only [plain]
    rw [adaptiveUndiffuse_eq, linearToImage_apply, hpair1, constImage_apply]
    have hout1 := undiffusePrefix_out_eq_of_lt leftFirst (fun _ ↦ 0) (imageToLinear cropped)
      hMN2 le_rfl (m := idx1) (by simp [idx1])
    rw [hout1, undiffusePrefix_succ_pos leftFirst (fun _ ↦ 0) (imageToLinear cropped)
      (by norm_num : 0 < 1) hMN2]
    dsimp only
    rw [Function.update_self]
    have hst1_hist : (undiffusePrefix leftFirst (fun _ ↦ 0) (imageToLinear cropped) 1 hMN1).1 =
        Function.update (fun _ ↦ 0) two 1 := by
      rw [undiffusePrefix_succ_zero, hcrop0]
    have hst1_out : (undiffusePrefix leftFirst (fun _ ↦ 0) (imageToLinear cropped) 1 hMN1).2
        (predIdx idx1 (by simp [idx1])) = two := by
      rw [hpred1, undiffusePrefix_succ_zero]
      dsimp only
      rw [Function.update_self]
      exact hcrop0
    rw [hst1_hist, hst1_out, hcrop1, diffusionStepPerm_symm_apply]
    set w2 := histogramWeight (Function.update (fun _ ↦ 0) two 1) (fun _ ↦ 0)
    -- Show `(freqOrder w2).symm 1 = 1` (since `w2 0 = 0`, `w2 1 = 0`, `w2 2 = 1`, `w2 g ≥ 0`).
    set one : Fin L := ⟨1, by omega⟩
    have hrank1 : (freqOrder w2).symm one = one := by
      have hw0 : w2 zero = 0 := by
        have hne : zero ≠ two := by intro h; have := congrArg Fin.val h; simp [zero, two] at this
        simp [w2, histogramWeight_apply, hne]
      have hw1 : w2 one = 0 := by
        have hne : one ≠ two := by
          intro h; have := congrArg Fin.val h; simp [one, two] at this
        simp [w2, histogramWeight_apply, hne]
      have h0lt1 : (freqOrder w2).symm zero < (freqOrder w2).symm one := by
        have hle := (freqOrder_tie_break w2 (hw0.trans hw1.symm)).mp (by
          change zero.val ≤ one.val; simp [zero, one])
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have := congrArg Fin.val ((freqOrder w2).symm.injective heq)
        simp [zero, one] at this
      have hle1 : ((freqOrder w2).symm one).val ≤ 1 := by
        by_contra hgt
        set r0 : Fin L := ⟨0, by omega⟩
        set r1 : Fin L := ⟨1, by omega⟩
        have hle_w : ∀ r : Fin L, r < (freqOrder w2).symm one →
            w2 (freqOrder w2 r) = 0 := by
          intro r hr
          have hmono : w2 (freqOrder w2 r) ≤ w2 one := by
            rw [freqOrder_eq]
            have := Tuple.monotone_sort w2 hr.le
            simpa [freqOrder_eq] using this
          have hnn : 0 ≤ w2 (freqOrder w2 r) := by
            dsimp only [w2]
            rw [histogramWeight_apply, add_zero]
            exact Nat.cast_nonneg _
          linarith
        have hr0_lt : r0 < (freqOrder w2).symm one := by
          have hr0v : r0.val = 0 := rfl
          change r0.val < ((freqOrder w2).symm one).val
          omega
        have hr1_lt : r1 < (freqOrder w2).symm one := by
          have hr1v : r1.val = 1 := rfl
          change r1.val < ((freqOrder w2).symm one).val
          omega
        have ha0_lt : freqOrder w2 r0 < one := by
          have htie := (freqOrder_tie_break w2 ((hle_w r0 hr0_lt).trans hw1.symm)).mpr
            (by simpa [Equiv.symm_apply_apply] using hr0_lt.le)
          refine lt_of_le_of_ne htie fun heq ↦ ?_
          have : r0 = (freqOrder w2).symm one := by
            rw [← heq, Equiv.symm_apply_apply]
          exact ne_of_lt hr0_lt this
        have ha1_lt : freqOrder w2 r1 < one := by
          have htie := (freqOrder_tie_break w2 ((hle_w r1 hr1_lt).trans hw1.symm)).mpr
            (by simpa [Equiv.symm_apply_apply] using hr1_lt.le)
          refine lt_of_le_of_ne htie fun heq ↦ ?_
          have : r1 = (freqOrder w2).symm one := by
            rw [← heq, Equiv.symm_apply_apply]
          exact ne_of_lt hr1_lt this
        have ha0_eq : freqOrder w2 r0 = zero := Fin.ext (by
          have : (freqOrder w2 r0).val < 1 := ha0_lt; simp [zero]; omega)
        have ha1_eq : freqOrder w2 r1 = zero := Fin.ext (by
          have : (freqOrder w2 r1).val < 1 := ha1_lt; simp [zero]; omega)
        have : r0 = r1 := (freqOrder w2).injective (ha0_eq.trans ha1_eq.symm)
        have := congrArg Fin.val this
        simp [r0, r1] at this
      exact Fin.ext (by
        have hpos1 : 0 < ((freqOrder w2).symm one).val :=
          lt_of_le_of_lt (Nat.zero_le _) h0lt1
        have h1v : one.val = 1 := rfl
        omega)
    change radialOrder leftFirst two ((freqOrder w2).symm one) ≠ zero
    rw [hrank1]
    intro heq
    have hsymm0 : (radialOrder leftFirst two).symm zero = one := by
      rw [← heq, Equiv.symm_apply_apply]
    have hlt1 : (radialOrder leftFirst two).symm one <
        (radialOrder leftFirst two).symm zero :=
      radialOrder_symm_lt_of_dist_lt leftFirst two one zero (by
        rw [natDist_eq, natDist_eq]; simp [one, two, zero])
    let _ : NeZero L := ⟨by omega⟩
    have h20 : (radialOrder leftFirst two).symm two = ⟨0, NeZero.pos L⟩ :=
      radialOrder_symm_self leftFirst two
    rw [hsymm0] at hlt1
    have h1eq0 : (radialOrder leftFirst two).symm one = ⟨0, NeZero.pos L⟩ :=
      Fin.ext (by
        have hlt1' : ((radialOrder leftFirst two).symm one).val < 1 := hlt1
        dsimp only
        omega)
    have h12 : one = two :=
      (radialOrder leftFirst two).symm.injective (h1eq0.trans h20.symm)
    have := congrArg Fin.val h12
    simp [one, two] at this

end Papers.arxiv_2509_06754

end
