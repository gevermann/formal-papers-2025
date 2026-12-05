module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14403.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Manoeuvres: Averaging, Strong Inequality, and Redistribution

This module proves the elementary power and hypergrid API, the Averaging Inequality (AI),
the Strong Inequality (SI), and the Redistribution lemma in Section 3 of *On exponential
Freiman dimension* (`arXiv:2512.14403`).

## Main declarations

* `Papers.arxiv_2512_14403.pow_add_ge_pow_add`,
  `Papers.arxiv_2512_14403.pow_add_ge_of_le`: elementary convexity bounds for $(a + b)^r$.
* `Papers.arxiv_2512_14403.toGrid_add_apply`, `Papers.arxiv_2512_14403.toGrid_inj`,
  `Papers.arxiv_2512_14403.hammingWeight_comp`, `Papers.arxiv_2512_14403.sliceSum_comp`,
  `Papers.arxiv_2512_14403.sum_sliceSum_eq`,
  `Papers.arxiv_2512_14403.ValidCubeSeq.reindex`,
  `Papers.arxiv_2512_14403.ValidCubeSeq.of_x_nonneg`,
  `Papers.arxiv_2512_14403.sliceSum_nonneg`: hypergrid and slice-sum API.
* `Papers.arxiv_2512_14403.avgIneq`: the Averaging Inequality.
* `Papers.arxiv_2512_14403.strongIneq`: the Strong Inequality.
* `Papers.arxiv_2512_14403.redistribution_mul`,
  `Papers.arxiv_2512_14403.redistribution`: weight redistribution between adjacent slices.

## Source correspondence

From `A+A_cubes_arxiv.tex`, Section 3:
* `\label{lem:avgineq}`: `avgIneq`.
* `\label{lem:strongineq}`: `strongIneq`.
* `\label{lem:redistribution}`: `redistribution_mul`, `redistribution`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2512_14403

/-! ### Section 1: Elementary Power and Hypergrid API -/

/-- For $a, b \ge 0$ and $r \ge 1$, $a^r + b^r \le (a + b)^r$. -/
theorem pow_add_ge_pow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℕ} (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r :=
  pow_add_pow_le ha hb (by omega)

/-- For $0 \le b \le a$ and $r \ge 1$, $a^r + (2^r - 1) b^r \le (a + b)^r$. -/
theorem pow_add_ge_of_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {r : ℕ} (hr : 1 ≤ r) :
    a ^ r + ((2 : ℝ) ^ r - 1) * b ^ r ≤ (a + b) ^ r := by
  have ha : 0 ≤ a := hb.trans hba
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ r - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      linarith
    have hstep1 : b ^ (r + 1) ≤ b * a ^ r := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba r) hb
    have hstep2 : ((2 : ℝ) ^ r - 1) * b ^ (r + 1) ≤ ((2 : ℝ) ^ r - 1) * (a * b ^ r) := by
      apply mul_le_mul_of_nonneg_left _ h2
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hba (pow_nonneg hb r)
    have hmul : (a + b) * (a ^ r + ((2 : ℝ) ^ r - 1) * b ^ r) ≤ (a + b) * (a + b) ^ r :=
      mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    calc
      a ^ (r + 1) + ((2 : ℝ) ^ (r + 1) - 1) * b ^ (r + 1)
          = a * a ^ r + b ^ (r + 1) + ((2 : ℝ) ^ r - 1) * b ^ (r + 1) +
              ((2 : ℝ) ^ r - 1) * (b * b ^ r) := by
            rw [pow_succ' a r, pow_succ' (2 : ℝ) r, pow_succ' b r]
            ring
      _ ≤ a * a ^ r + b * a ^ r + ((2 : ℝ) ^ r - 1) * (a * b ^ r) +
            ((2 : ℝ) ^ r - 1) * (b * b ^ r) := by
            linarith
      _ = (a + b) * (a ^ r + ((2 : ℝ) ^ r - 1) * b ^ r) := by ring
      _ ≤ (a + b) * (a + b) ^ r := hmul
      _ = (a + b) ^ (r + 1) := (pow_succ' (a + b) r).symm

/-- Coordinatewise addition of embedded binary vectors in $\{0, 1, 2\}^k$ does not wrap
modulo $3$. -/
theorem toGrid_add_apply {k : ℕ} (u v : Fin k → Fin 2) (i : Fin k) :
    ((toGrid u + toGrid v) i).val = (u i).val + (v i).val := by
  rw [Pi.add_apply, Fin.val_add, toGrid_apply, toGrid_apply]
  have hu : (u i).val < 2 := (u i).2
  have hv : (v i).val < 2 := (v i).2
  omega

/-- The inclusion `toGrid : (Fin k → Fin 2) → (Fin k → Fin 3)` is injective. -/
theorem toGrid_inj {k : ℕ} : Function.Injective (toGrid (k := k)) := by
  intro u v h
  ext i
  have hi := congrArg (fun f ↦ (f i).val) h
  simpa [toGrid_apply] using hi

/-- Hamming weight is invariant under coordinate permutation. -/
@[scoped simp]
theorem hammingWeight_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Fin k → Fin 2) :
    hammingWeight (u ∘ σ) = hammingWeight u := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
  exact Equiv.sum_comp σ (fun i ↦ (u i).val)

/-- Slice sums are invariant under coordinate permutation. -/
@[simp]
theorem sliceSum_comp {k r : ℕ} (x : (Fin k → Fin 2) → ℝ) (σ : Equiv.Perm (Fin k)) (s : ℕ) :
    sliceSum k r (fun u ↦ x (u ∘ σ)) s = sliceSum k r x s := by
  rw [sliceSum_def, sliceSum_def]
  refine Finset.sum_nbij (fun u ↦ u ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨Finset.mem_univ _, by simpa using hu.2⟩
  · intro u₁ _ u₂ _ h
    funext i
    simpa using congrFun h (σ.symm i)
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    refine ⟨v ∘ σ.symm, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · simpa using hv.2
    · funext i
      simp

private theorem sum_weight_mul_sliceSum_eq (k r : ℕ) (w : ℕ → ℝ) (x : (Fin k → Fin 2) → ℝ) :
    ∑ s ∈ Finset.range (k + 1), w s * sliceSum k r x s =
      ∑ u : Fin k → Fin 2, w (hammingWeight u) * (x u) ^ r := by
  have hcongr : ∑ s ∈ Finset.range (k + 1), w s * sliceSum k r x s =
      ∑ s ∈ Finset.range (k + 1),
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin 2 ↦ hammingWeight u = s),
          w (hammingWeight u) * (x u) ^ r := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sliceSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
  rw [hcongr, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp [hammingWeight_le]
  · intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Finset.mem_filter] at hu₁ hu₂
    exact hne (hu₁.2.symm.trans hu₂.2)

/-- Partition of $\sum_{u \in \{0, 1\}^k} x_u^r$ by Hamming weight into slice sums. -/
theorem sum_sliceSum_eq (k r : ℕ) (x : (Fin k → Fin 2) → ℝ) :
    ∑ s ∈ Finset.range (k + 1), sliceSum k r x s = ∑ u : Fin k → Fin 2, (x u) ^ r := by
  simpa using sum_weight_mul_sliceSum_eq k r (fun _ ↦ 1) x

/-- `ValidCubeSeq` is invariant under coordinate permutation. -/
theorem ValidCubeSeq.reindex {k : ℕ} {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ}
    (h : ValidCubeSeq k x y) (σ : Equiv.Perm (Fin k)) :
    ValidCubeSeq k (fun u ↦ x (u ∘ σ)) (fun w ↦ y (w ∘ σ)) where
  x_nonneg u := h.x_nonneg (u ∘ σ)
  y_nonneg w := h.y_nonneg (w ∘ σ)
  sum_le u v := by
    have heq : toGrid (u ∘ σ) + toGrid (v ∘ σ) = (toGrid u + toGrid v) ∘ σ := by
      ext i
      simp only [Pi.add_apply, Function.comp_apply, Fin.val_add, toGrid_apply]
    simpa [heq] using h.sum_le (u ∘ σ) (v ∘ σ)
  mono u v huv := h.mono (u ∘ σ) (v ∘ σ) fun i ↦ huv (σ i)

private def wMinus {k : ℕ} (w : Fin k → Fin 3) : Fin k → Fin 2 :=
  fun i ↦ if w i = 2 then 1 else 0

private def wPlus {k : ℕ} (w : Fin k → Fin 3) : Fin k → Fin 2 :=
  fun i ↦ if w i = 0 then 0 else 1

private theorem toGrid_wMinus_add_wPlus {k : ℕ} (w : Fin k → Fin 3) :
    toGrid (wMinus w) + toGrid (wPlus w) = w := by
  ext i
  rw [toGrid_add_apply]
  simp only [wMinus, wPlus]
  suffices h : ∀ a : Fin 3,
      (if a = 2 then (1 : Fin 2) else 0).val +
        (if a = 0 then (0 : Fin 2) else 1).val = a.val from h (w i)
  decide

private theorem wMinus_le_wPlus {k : ℕ} (w : Fin k → Fin 3) : wMinus w ≤ wPlus w := by
  intro i
  simp only [wMinus, wPlus]
  suffices h : ∀ a : Fin 3,
      (if a = 2 then (1 : Fin 2) else 0) ≤ (if a = 0 then (0 : Fin 2) else 1) from h (w i)
  decide

/-- Construct a `ValidCubeSeq k x y` from non-negativity of `x`, the sum inequality
$x_u + x_v \le y_{u+v}$, and coordinatewise anti-monotonicity of `x`, deducing `y_nonneg`
via the canonical decomposition $w = w^- + w^+$. -/
theorem ValidCubeSeq.of_x_nonneg {k : ℕ} {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ}
    (hx : ∀ u, 0 ≤ x u) (hsum : ∀ u v, x u + x v ≤ y (toGrid u + toGrid v))
    (hmono : ∀ u v, u ≤ v → x v ≤ x u) : ValidCubeSeq k x y where
  x_nonneg := hx
  y_nonneg w := by
    have hle := hsum (wMinus w) (wPlus w)
    rw [toGrid_wMinus_add_wPlus w] at hle
    linarith [hx (wMinus w), hx (wPlus w)]
  sum_le := hsum
  mono := hmono

/-- Every slice sum $X_s$ is non-negative when $x_u \ge 0$ for all $u \in \{0, 1\}^k$. -/
theorem sliceSum_nonneg {k r : ℕ} {x : (Fin k → Fin 2) → ℝ} (hx : ∀ u, 0 ≤ x u) (s : ℕ) :
    0 ≤ sliceSum k r x s := by
  rw [sliceSum_def]
  exact Finset.sum_nonneg fun u _ ↦ pow_nonneg (hx u) r

/-! ### Section 2: Averaging Inequality (`lem:avgineq`) and Strong Inequality (`lem:strongineq`) -/

private def repSet {k : ℕ} (w : Fin k → Fin 3) :
    Finset ((Fin k → Fin 2) × (Fin k → Fin 2)) :=
  Finset.univ.filter fun p ↦ toGrid p.1 + toGrid p.2 = w

private def repCount {k : ℕ} (w : Fin k → Fin 3) : ℕ :=
  (repSet w).card

private theorem repCount_pos {k : ℕ} (w : Fin k → Fin 3) : 0 < repCount w := by
  rw [repCount, Finset.card_pos]
  exact ⟨(wMinus w, wPlus w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, toGrid_wMinus_add_wPlus w⟩⟩

private theorem repCount_toGrid_add {k : ℕ} (u v : Fin k → Fin 2) :
    repCount (toGrid u + toGrid v) = 2 ^ hammingDist u v := by
  classical
  rw [repCount, repSet]
  let S := {i : Fin k // u i ≠ v i}
  have hcard : Fintype.card (S → Fin 2) = 2 ^ hammingDist u v := by
    rw [Fintype.card_fun, Fintype.card_fin, hammingDist, Fintype.card_subtype]
  rw [← hcard]
  refine Finset.card_bij (fun p _ i ↦ p.1 i.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ hfun
    rw [Finset.mem_filter] at hp₁ hp₂
    have heq₁ : toGrid p₁.1 + toGrid p₁.2 = toGrid u + toGrid v := hp₁.2
    have heq₂ : toGrid p₂.1 + toGrid p₂.2 = toGrid u + toGrid v := hp₂.2
    have hcoord : ∀ i : Fin k, p₁.1 i = p₂.1 i ∧ p₁.2 i = p₂.2 i := by
      intro i
      have h1 := congrArg (fun f ↦ (f i).val) heq₁
      have h2 := congrArg (fun f ↦ (f i).val) heq₂
      rw [toGrid_add_apply, toGrid_add_apply] at h1 h2
      have h11 : (p₁.1 i).val < 2 := (p₁.1 i).2
      have h12 : (p₁.2 i).val < 2 := (p₁.2 i).2
      have h21 : (p₂.1 i).val < 2 := (p₂.1 i).2
      have h22 : (p₂.2 i).val < 2 := (p₂.2 i).2
      have hu : (u i).val < 2 := (u i).2
      have hv : (v i).val < 2 := (v i).2
      by_cases hi : u i ≠ v i
      · have ha : p₁.1 i = p₂.1 i := congrFun hfun ⟨i, hi⟩
        have ha' : (p₁.1 i).val = (p₂.1 i).val := congrArg Fin.val ha
        exact ⟨ha, Fin.ext (by omega)⟩
      · push Not at hi
        have huv : (u i).val = (v i).val := congrArg Fin.val hi
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    exact Prod.ext (funext fun i ↦ (hcoord i).1) (funext fun i ↦ (hcoord i).2)
  · intro f _
    let a : Fin k → Fin 2 := fun i ↦ if hi : u i ≠ v i then f ⟨i, hi⟩ else u i
    let b : Fin k → Fin 2 := fun i ↦ if hi : u i ≠ v i then 1 - f ⟨i, hi⟩ else u i
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext i
      rw [toGrid_add_apply, toGrid_add_apply]
      by_cases hi : u i ≠ v i
      · have hne : (u i).val ≠ (v i).val := fun hc ↦ hi (Fin.ext hc)
        have hu : (u i).val < 2 := (u i).2
        have hv : (v i).val < 2 := (v i).2
        have hcomp : ∀ x : Fin 2, x.val + (1 - x).val = 1 := by decide
        have hfx := hcomp (f ⟨i, hi⟩)
        have hai : a i = f ⟨i, hi⟩ := by simp [a, hi]
        have hbi : b i = 1 - f ⟨i, hi⟩ := by simp [b, hi]
        dsimp only
        rw [hai, hbi]
        omega
      · push Not at hi
        have huv : (u i).val = (v i).val := congrArg Fin.val hi
        have hai : a i = u i := by simp [a, hi]
        have hbi : b i = u i := by simp [b, hi]
        dsimp only
        rw [hai, hbi]
        omega
    · funext ⟨i, hi⟩
      simp [a, hi]

private theorem sum_inv_repCount_eq {k : ℕ} (u : Fin k → Fin 2) :
    ∑ v : Fin k → Fin 2, (repCount (toGrid u + toGrid v) : ℝ)⁻¹ = ((3 : ℝ) / 2) ^ k := by
  have hterm : ∀ v : Fin k → Fin 2,
      (repCount (toGrid u + toGrid v) : ℝ)⁻¹ =
        ∏ i : Fin k, if u i ≠ v i then (2 : ℝ)⁻¹ else 1 := by
    intro v
    rw [repCount_toGrid_add, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, hammingDist]
    rw [← Finset.prod_filter (p := fun i : Fin k ↦ u i ≠ v i) (f := fun _ ↦ (2 : ℝ)⁻¹)]
    rw [Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (b : Fin 2) ↦ if u i ≠ b then (2 : ℝ)⁻¹ else 1)]
  have hcoord : ∀ i : Fin k, (∑ b : Fin 2, if u i ≠ b then (2 : ℝ)⁻¹ else 1) = (3 : ℝ) / 2 := by
    intro i
    rw [Fin.sum_univ_two]
    by_cases hui : u i = 0
    · simp [hui]
      norm_num
    · have hu1 : u i = 1 := by
        have hlt := (u i).2
        have hne0 : (u i).val ≠ 0 := Fin.val_ne_of_ne hui
        exact Fin.ext (by omega)
      simp [hu1]
      norm_num
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Averaging Inequality (AI)**. Under `ValidCubeSeq k x y` and
$k < d$,
$$\sum_{w \in \{0, 1, 2\}^k} y_w^{d - k} \ge \left(2(3/2)^k + 2^{d - k} - 2\right)
  \sum_{u \in \{0, 1\}^k} x_u^{d - k}.$$ -/
theorem avgIneq {d k : ℕ} (hkd : k < d) {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ}
    (h : ValidCubeSeq k x y) :
    (2 * ((3 : ℝ) / 2) ^ k + (2 : ℝ) ^ (d - k) - 2) * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  classical
  have hr : 1 ≤ d - k := by omega
  let term : (Fin k → Fin 2) → (Fin k → Fin 2) → ℝ := fun u v ↦
    if u = v then (2 : ℝ) ^ (d - k) * (x u) ^ (d - k)
    else (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * ((x u) ^ (d - k) + (x v) ^ (d - k))
  have hw_le : ∀ w : Fin k → Fin 3, ∑ p ∈ repSet w, term p.1 p.2 ≤ (y w) ^ (d - k) := by
    intro w
    have hrc_pos : (0 : ℝ) < (repCount w : ℝ) := Nat.cast_pos.mpr (repCount_pos w)
    have hpt : ∀ p ∈ repSet w, (repCount w : ℝ) * term p.1 p.2 ≤ (y w) ^ (d - k) := by
      intro p hp
      have hsum_eq : toGrid p.1 + toGrid p.2 = w := (Finset.mem_filter.mp hp).2
      have hy_ge : x p.1 + x p.2 ≤ y w := by
        simpa [hsum_eq] using h.sum_le p.1 p.2
      have hpow_y : (x p.1 + x p.2) ^ (d - k) ≤ (y w) ^ (d - k) :=
        pow_le_pow_left₀ (add_nonneg (h.x_nonneg p.1) (h.x_nonneg p.2)) hy_ge (d - k)
      by_cases hp_eq : p.1 = p.2
      · have hrc1 : repCount w = 1 := by
          rw [← hsum_eq, hp_eq, repCount_toGrid_add, hammingDist_self, pow_zero]
        have hterm_eq : term p.1 p.2 = (2 : ℝ) ^ (d - k) * (x p.1) ^ (d - k) := by
          simp [term, hp_eq]
        rw [hrc1, Nat.cast_one, one_mul, hterm_eq, ← mul_pow]
        have htwo : 2 * x p.1 = x p.1 + x p.2 := by rw [hp_eq]; ring
        rw [htwo]
        exact hpow_y
      · have hrc_ne : (repCount w : ℝ) ≠ 0 := ne_of_gt hrc_pos
        have hterm_eq : term p.1 p.2 =
            (repCount w : ℝ)⁻¹ * ((x p.1) ^ (d - k) + (x p.2) ^ (d - k)) := by
          simp [term, hp_eq, hsum_eq]
        rw [hterm_eq, ← mul_assoc, mul_inv_cancel₀ hrc_ne, one_mul]
        exact (pow_add_ge_pow_add (h.x_nonneg p.1) (h.x_nonneg p.2) hr).trans hpow_y
    have hsum_mul : (repCount w : ℝ) * ∑ p ∈ repSet w, term p.1 p.2 ≤
        (repCount w : ℝ) * (y w) ^ (d - k) := by
      rw [Finset.mul_sum]
      calc
        ∑ p ∈ repSet w, (repCount w : ℝ) * term p.1 p.2
            ≤ ∑ _p ∈ repSet w, (y w) ^ (d - k) := Finset.sum_le_sum hpt
        _ = (repCount w : ℝ) * (y w) ^ (d - k) := by
            rw [Finset.sum_const, nsmul_eq_mul, repCount]
    exact le_of_mul_le_mul_left hsum_mul hrc_pos
  have htotal : ∑ p : (Fin k → Fin 2) × (Fin k → Fin 2), term p.1 p.2 ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset ((Fin k → Fin 2) × (Fin k → Fin 2)))
      (fun p ↦ toGrid p.1 + toGrid p.2) (fun p ↦ term p.1 p.2)
    rw [← hfib]
    exact Finset.sum_le_sum fun w _ ↦ hw_le w
  have hterm_split : ∀ u v : Fin k → Fin 2, term u v =
      (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * (x u) ^ (d - k) +
      (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * (x v) ^ (d - k) +
      if u = v then ((2 : ℝ) ^ (d - k) - 2) * (x u) ^ (d - k) else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have h1 : repCount (toGrid u + toGrid u) = 1 := by
        rw [repCount_toGrid_add, hammingDist_self, pow_zero]
      simp [term, h1]
      ring
    · simp [term, huv]
      ring
  have hsum_eval : ∑ p : (Fin k → Fin 2) × (Fin k → Fin 2), term p.1 p.2 =
      (2 * ((3 : ℝ) / 2) ^ k + (2 : ℝ) ^ (d - k) - 2) *
        ∑ u : Fin k → Fin 2, (x u) ^ (d - k) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hterm_split, Finset.sum_add_distrib]
    have h1 : ∑ u : Fin k → Fin 2,
          ∑ v : Fin k → Fin 2, (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * (x u) ^ (d - k) =
        ((3 : ℝ) / 2) ^ k * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) := by
      have hinner : ∀ u : Fin k → Fin 2,
          ∑ v : Fin k → Fin 2, (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * (x u) ^ (d - k) =
            ((3 : ℝ) / 2) ^ k * (x u) ^ (d - k) := fun u ↦ by
        rw [← Finset.sum_mul, sum_inv_repCount_eq]
      simp_rw [hinner, ← Finset.mul_sum]
    have h2 : ∑ u : Fin k → Fin 2,
          ∑ v : Fin k → Fin 2, (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * (x v) ^ (d - k) =
        ((3 : ℝ) / 2) ^ k * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) := by
      rw [Finset.sum_comm]
      have hcomm : ∀ v u : Fin k → Fin 2,
          (repCount (toGrid u + toGrid v) : ℝ)⁻¹ * (x v) ^ (d - k) =
            (repCount (toGrid v + toGrid u) : ℝ)⁻¹ * (x v) ^ (d - k) := fun v u ↦ by
        rw [repCount_toGrid_add, repCount_toGrid_add, hammingDist_comm]
      simp_rw [hcomm]
      exact h1
    have h3 : ∑ u : Fin k → Fin 2,
          ∑ v : Fin k → Fin 2, (if u = v then ((2 : ℝ) ^ (d - k) - 2) * (x u) ^ (d - k) else 0) =
        ((2 : ℝ) ^ (d - k) - 2) * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) := by
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  linarith

private theorem hammingWeight_eq_card_eq_one {k : ℕ} (u : Fin k → Fin 2) :
    hammingWeight u = (Finset.univ.filter fun i : Fin k ↦ u i = 1).card := by
  have hiff : ∀ a : Fin 2, a ≠ 0 ↔ a = 1 := by decide
  change hammingNorm u = _
  rw [← hammingDist_zero_right, hammingDist]
  simp only [Pi.zero_apply, hiff]

private theorem card_coord_eq_zero {k : ℕ} (u : Fin k → Fin 2) :
    (Finset.univ.filter fun i : Fin k ↦ u i = 0).card = k - hammingWeight u := by
  have hsum : (Finset.univ.filter fun i : Fin k ↦ u i = 0).card + hammingWeight u = k := by
    rw [Finset.card_filter, hammingWeight_eq_card_eq_one, Finset.card_filter,
      ← Finset.sum_add_distrib]
    calc
      ∑ i : Fin k, ((if u i = 0 then 1 else 0) + (if u i = 1 then 1 else 0))
          = ∑ _i : Fin k, 1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : u i = 0
            · simp [hi]
            · have hlt := (u i).2
              have hne : (u i).val ≠ 0 := Fin.val_ne_of_ne hi
              have h1 : u i = 1 := Fin.ext (by omega)
              simp [h1]
      _ = k := by simp
  omega

private theorem sum_comp_fiber {k r : ℕ} (x : (Fin k → Fin 2) → ℝ)
    (φ : (Fin k → Fin 3) → (Fin k → Fin 2))
    (F : (Fin k → Fin 2) → (Fin k → Finset (Fin 3)))
    (hmem : ∀ u w, (∀ i, w i ∈ F u i) ↔ φ w = u) :
    ∑ w : Fin k → Fin 3, (x (φ w)) ^ r =
      ∑ u : Fin k → Fin 2, (∏ i : Fin k, ((F u i).card : ℝ)) * (x u) ^ r := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → Fin 3)) φ (fun w ↦ (x (φ w)) ^ r)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconst : ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin 3 ↦ φ w = u), (x (φ w)) ^ r =
      ∑ _w ∈ Finset.univ.filter (fun w : Fin k → Fin 3 ↦ φ w = u), (x u) ^ r :=
    Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  have heq : (Finset.univ.filter fun w : Fin k → Fin 3 ↦ φ w = u) = Fintype.piFinset (F u) := by
    ext w
    simp [Fintype.mem_piFinset, hmem]
  rw [hconst, Finset.sum_const, heq, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod]

/-- **Strong Inequality (SI)**. Under `ValidCubeSeq k x y` and $k < d$,
$$\sum_{s=0}^k D_s X_s \le \sum_{w \in \{0, 1, 2\}^k} y_w^{d - k}.$$ -/
theorem strongIneq {d k : ℕ} (hkd : k < d) {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ}
    (h : ValidCubeSeq k x y) :
    ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  have hr : 1 ≤ d - k := by omega
  have hpt : ∀ w : Fin k → Fin 3,
      (x (wMinus w)) ^ (d - k) + ((2 : ℝ) ^ (d - k) - 1) * (x (wPlus w)) ^ (d - k) ≤
        (y w) ^ (d - k) := by
    intro w
    have hle : x (wPlus w) ≤ x (wMinus w) := h.mono (wMinus w) (wPlus w) (wMinus_le_wPlus w)
    have hxy : x (wMinus w) + x (wPlus w) ≤ y w := by
      simpa [toGrid_wMinus_add_wPlus w] using h.sum_le (wMinus w) (wPlus w)
    calc
      (x (wMinus w)) ^ (d - k) + ((2 : ℝ) ^ (d - k) - 1) * (x (wPlus w)) ^ (d - k)
          ≤ (x (wMinus w) + x (wPlus w)) ^ (d - k) :=
            pow_add_ge_of_le (h.x_nonneg (wPlus w)) hle hr
      _ ≤ (y w) ^ (d - k) :=
            pow_le_pow_left₀ (add_nonneg (h.x_nonneg _) (h.x_nonneg _)) hxy (d - k)
  have hsum_y : ∑ w : Fin k → Fin 3, (x (wMinus w)) ^ (d - k) +
      ((2 : ℝ) ^ (d - k) - 1) * ∑ w : Fin k → Fin 3, (x (wPlus w)) ^ (d - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ ↦ hpt w
  have hm_sum : ∑ w : Fin k → Fin 3, (x (wMinus w)) ^ (d - k) =
      ∑ u : Fin k → Fin 2, (2 : ℝ) ^ (k - hammingWeight u) * (x u) ^ (d - k) := by
    let Fm : (Fin k → Fin 2) → (Fin k → Finset (Fin 3)) :=
      fun u i ↦ if u i = 0 then {0, 1} else {2}
    have hmem : ∀ u w, (∀ i, w i ∈ Fm u i) ↔ wMinus w = u := fun u w ↦ by
      rw [funext_iff]
      refine forall_congr' fun i ↦ ?_
      have h1 : ∀ (a : Fin 3) (b : Fin 2),
          (a ∈ if b = 0 then ({0, 1} : Finset (Fin 3)) else {2}) ↔
            ((if a = 2 then (1 : Fin 2) else 0) = b) := by decide
      exact h1 (w i) (u i)
    rw [sum_comp_fiber x wMinus Fm hmem]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcard : ∀ i : Fin k, ((Fm u i).card : ℝ) = if u i = 0 then (2 : ℝ) else 1 := fun i ↦ by
      by_cases hi : u i = 0 <;> simp [Fm, hi]
    simp_rw [hcard]
    rw [← Finset.prod_filter (p := fun i : Fin k ↦ u i = 0) (f := fun _ ↦ (2 : ℝ)),
      Finset.prod_const, card_coord_eq_zero]
  have hp_sum : ∑ w : Fin k → Fin 3, (x (wPlus w)) ^ (d - k) =
      ∑ u : Fin k → Fin 2, (2 : ℝ) ^ hammingWeight u * (x u) ^ (d - k) := by
    let Fp : (Fin k → Fin 2) → (Fin k → Finset (Fin 3)) :=
      fun u i ↦ if u i = 1 then {1, 2} else {0}
    have hmem : ∀ u w, (∀ i, w i ∈ Fp u i) ↔ wPlus w = u := fun u w ↦ by
      rw [funext_iff]
      refine forall_congr' fun i ↦ ?_
      have h1 : ∀ (a : Fin 3) (b : Fin 2),
          (a ∈ if b = 1 then ({1, 2} : Finset (Fin 3)) else {0}) ↔
            ((if a = 0 then (0 : Fin 2) else 1) = b) := by decide
      exact h1 (w i) (u i)
    rw [sum_comp_fiber x wPlus Fp hmem]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcard : ∀ i : Fin k, ((Fp u i).card : ℝ) = if u i = 1 then (2 : ℝ) else 1 := fun i ↦ by
      by_cases hi : u i = 1 <;> simp [Fp, hi]
    simp_rw [hcard]
    rw [← Finset.prod_filter (p := fun i : Fin k ↦ u i = 1) (f := fun _ ↦ (2 : ℝ)),
      Finset.prod_const, ← hammingWeight_eq_card_eq_one]
  have hcombine : ∑ w : Fin k → Fin 3, (x (wMinus w)) ^ (d - k) +
      ((2 : ℝ) ^ (d - k) - 1) * ∑ w : Fin k → Fin 3, (x (wPlus w)) ^ (d - k) =
      ∑ s ∈ Finset.range (k + 1), strongCoeff d k s * sliceSum k (d - k) x s := by
    rw [hm_sum, hp_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      sum_weight_mul_sliceSum_eq k (d - k) (strongCoeff d k) x]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [strongCoeff_def]
    ring
  linarith

/-! ### Section 3: Redistribution Lemma (`lem:redistribution`) -/

private theorem hammingWeight_update_one {k : ℕ} {u : Fin k → Fin 2} {i : Fin k}
    (hi : u i = 0) : hammingWeight (Function.update u i 1) = hammingWeight u + 1 := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j ↦ (u j).val)
    (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update u i 1 j).val =
      ∑ j ∈ Finset.univ.erase i, (u j).val :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hrest, hi]
  simp only [Fin.val_one, Fin.val_zero]
  omega

private theorem hammingWeight_update_zero {k : ℕ} {v : Fin k → Fin 2} {i : Fin k}
    (hi : v i = 1) : hammingWeight (Function.update v i 0) + 1 = hammingWeight v := by
  rw [hammingWeight_eq_sum, hammingWeight_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j ↦ (v j).val)
    (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update v i 0 j).val =
      ∑ j ∈ Finset.univ.erase i, (v j).val :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hrest, hi]
  simp only [Fin.val_one, Fin.val_zero]
  omega

private theorem le_update_one {k : ℕ} {u : Fin k → Fin 2} {i : Fin k} (hi : u i = 0) :
    u ≤ Function.update u i 1 := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [Function.update_of_ne hj]

private theorem sum_slice_coord_eq {k r : ℕ} (x : (Fin k → Fin 2) → ℝ) (m : ℕ) (b : Fin 2) :
    ∑ p ∈ Finset.univ.filter (fun p : (Fin k → Fin 2) × Fin k ↦
        hammingWeight p.1 = m ∧ p.1 p.2 = b), (x p.1) ^ r =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin 2 ↦ hammingWeight u = m),
        ((Finset.univ.filter fun i : Fin k ↦ u i = b).card : ℝ) * (x u) ^ r := by
  let S := (Finset.univ.filter fun u : Fin k → Fin 2 ↦ hammingWeight u = m).sigma
    fun u ↦ Finset.univ.filter fun i : Fin k ↦ u i = b
  have hbij : ∑ p ∈ Finset.univ.filter (fun p : (Fin k → Fin 2) × Fin k ↦
        hammingWeight p.1 = m ∧ p.1 p.2 = b), (x p.1) ^ r = ∑ q ∈ S, (x q.1) ^ r := by
    refine Finset.sum_nbij (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2⟩⟩
    · intro p₁ _ p₂ _ hq
      exact Prod.ext (congrArg Sigma.fst hq) (by
        have := congrArg Sigma.snd hq
        simpa using this)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hq
      exact ⟨(q.1, q.2), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hq.1.2, hq.2.2⟩), rfl⟩
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **Redistribution** (`\label{lem:redistribution}`, multiplicative form).
For all $s \in \mathbb{N}$, $(s + 1) X_{s+1} \le (k - s) X_s$. -/
theorem redistribution_mul {k r : ℕ} {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ}
    (h : ValidCubeSeq k x y) (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) * sliceSum k r x (s + 1) ≤ ((k - s : ℕ) : ℝ) * sliceSum k r x s := by
  classical
  let A : Finset ((Fin k → Fin 2) × Fin k) :=
    Finset.univ.filter fun p ↦ hammingWeight p.1 = s ∧ p.1 p.2 = 0
  let B : Finset ((Fin k → Fin 2) × Fin k) :=
    Finset.univ.filter fun p ↦ hammingWeight p.1 = s + 1 ∧ p.1 p.2 = 1
  have hle_sum : ∑ p ∈ A, (x (Function.update p.1 p.2 1)) ^ r ≤ ∑ p ∈ A, (x p.1) ^ r := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp0 : p.1 p.2 = 0 := (Finset.mem_filter.mp hp).2.2
    exact pow_le_pow_left₀ (h.x_nonneg _) (h.mono _ _ (le_update_one hp0)) r
  have hA_eq : ∑ p ∈ A, (x p.1) ^ r = ((k - s : ℕ) : ℝ) * sliceSum k r x s := by
    rw [sum_slice_coord_eq x s 0, sliceSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [card_coord_eq_zero, (Finset.mem_filter.mp hu).2]
  have hB_eq : ∑ q ∈ B, (x q.1) ^ r = ((s + 1 : ℕ) : ℝ) * sliceSum k r x (s + 1) := by
    rw [sum_slice_coord_eq x (s + 1) 1, sliceSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← hammingWeight_eq_card_eq_one, (Finset.mem_filter.mp hv).2]
  have hAB : ∑ p ∈ A, (x (Function.update p.1 p.2 1)) ^ r = ∑ q ∈ B, (x q.1) ^ r := by
    refine Finset.sum_nbij (fun p ↦ (Function.update p.1 p.2 1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_, Function.update_self _ _ _⟩
      rw [hammingWeight_update_one hp.2.2, hp.2.1]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have ⟨hu, hi⟩ := Prod.mk.inj heq
      ext1
      · ext j
        by_cases hj : j = p₁.2
        · subst hj
          rw [hp₁.2.2, hi, hp₂.2.2]
        · have hj2 : j ≠ p₂.2 := hi ▸ hj
          have hup := congrFun hu j
          rw [Function.update_of_ne hj, Function.update_of_ne hj2] at hup
          exact congrArg Fin.val hup
      · exact hi
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      let u := Function.update q.1 q.2 0
      have hwu : hammingWeight u = s := by
        dsimp [u]
        have hstep := hammingWeight_update_zero hq.2.2
        omega
      refine ⟨(u, q.2), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hwu, Function.update_self _ _ _⟩), ?_⟩
      ext1
      · dsimp only [u]
        rw [Function.update_idem, Function.update_eq_self_iff.mpr hq.2.2.symm]
      · rfl
  linarith

/-- **Redistribution**. For $0 \le s < k$,
$$\frac{s + 1}{k - s} X_{s+1} \le X_s.$$ -/
theorem redistribution {k r : ℕ} {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ}
    (h : ValidCubeSeq k x y) {s : ℕ} (hs : s < k) :
    ((s + 1 : ℝ) / (k - s : ℝ)) * sliceSum k r x (s + 1) ≤ sliceSum k r x s := by
  have hmul := redistribution_mul (r := r) h s
  have hks_pos : (0 : ℝ) < (k : ℝ) - (s : ℝ) := by
    have : (s : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hs
    linarith
  have hcast : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
  rw [hcast] at hmul
  rw [div_mul_eq_mul_div, div_le_iff₀ hks_pos]
  calc
    ((s : ℝ) + 1) * sliceSum k r x (s + 1)
        = ((s + 1 : ℕ) : ℝ) * sliceSum k r x (s + 1) := by push_cast; ring
    _ ≤ ((k : ℝ) - (s : ℝ)) * sliceSum k r x s := hmul
    _ = sliceSum k r x s * ((k : ℝ) - (s : ℝ)) := mul_comm _ _

end Papers.arxiv_2512_14403
