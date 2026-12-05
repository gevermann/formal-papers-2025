module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09931.CapacityGenerating
public import Papers.arxiv_2501_09931.BinaryBlocks

import Mathlib.Tactic.Ring

/-!
# Capacity Sign Balance on $\mathcal{B}_n$: Generating-Function and Double-Involution Proofs

Formalization of Theorem 3 of Mark Shattuck (`arXiv:2501.09931v1`), under standard Lean axioms:
$|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}| = \sum_{k=0}^n (-1)^k w(n, k) =
2n - 4 + (-1)^n f_{n-6}$ (`n ≥ 0`), via the Section 2.2 generating function $F(x, -1)$
(`capBalance_eq_of_gf`) and Section 2.3 double involution on $\mathcal{K}_n$ and $\mathcal{K}_n'$
(`capBalance_eq`, `sum_neg_one_pow_mul_w`; `main.tex` L251–273, L319–334).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Internal algebraic, Fibonacci, and `{1, 2}`-list helpers -/

private lemma eq_mul_invOfUnit_of_mul_eq {R : Type*} [CommRing R] {A B U : PowerSeries R}
    (hU : PowerSeries.constantCoeff U = (1 : Rˣ)) (h : A * U = B) :
    A = B * PowerSeries.invOfUnit U 1 := by
  rw [← h, mul_assoc, PowerSeries.mul_invOfUnit U 1 hU, mul_one]

private lemma coeff_invOfUnit_one_sub_X (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1) = 1 := by
  let G : PowerSeries R := PowerSeries.mk fun _ ↦ 1
  have hmul : G * (1 - PowerSeries.X) = 1 := by
    ext (_ | k)
    · simp [G]
    · rw [mul_sub, mul_one, map_sub, mul_comm G, PowerSeries.coeff_succ_X_mul]
      simp [G, PowerSeries.coeff_one]
  rw [← (eq_mul_invOfUnit_of_mul_eq (by simp) hmul).trans (one_mul _), PowerSeries.coeff_mk]

private lemma coeff_invOfUnit_one_sub_X_sq (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m
      (PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries R) ^ 2) 1) = (m + 1 : R) := by
  let G : PowerSeries R := PowerSeries.mk fun k ↦ (k + 1 : R)
  have hmul : G * (1 - PowerSeries.X : PowerSeries R) ^ 2 = 1 := by
    rw [show (1 - PowerSeries.X : PowerSeries R) ^ 2 =
      1 - PowerSeries.C (2 : R) * PowerSeries.X + PowerSeries.X ^ 2 by rw [map_ofNat]; ring]
    ext k; rw [mul_add, mul_sub, map_add, map_sub, mul_one,
      show G * (PowerSeries.C (2 : R) * PowerSeries.X) = PowerSeries.C (2 : R) * (PowerSeries.X * G)
        by ring,
      PowerSeries.coeff_C_mul, mul_comm G (PowerSeries.X ^ 2), PowerSeries.coeff_X_pow_mul']
    rcases k with _ | _ | k
    · simp [G]
    · simp [G, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]; ring
    · simp [G, show 2 ≤ k + 2 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]; ring
  rw [← (eq_mul_invOfUnit_of_mul_eq (by simp) hmul).trans (one_mul _), PowerSeries.coeff_mk]

private lemma fibSeqZ_neg_vals :
    fibSeqZ (-2) = 1 ∧ fibSeqZ (-3) = -1 ∧ fibSeqZ (-4) = 2 ∧
      fibSeqZ (-5) = -3 ∧ fibSeqZ (-6) = 5 := by
  have h2 := @fibSeqZ_neg_natCast 2 (by decide); have h3 := @fibSeqZ_neg_natCast 3 (by decide)
  have h4 := @fibSeqZ_neg_natCast 4 (by decide); have h5 := @fibSeqZ_neg_natCast 5 (by decide)
  have h6 := @fibSeqZ_neg_natCast 6 (by decide)
  norm_num [fibSeq_two, fibSeq_three, fibSeq_four] at h2 h3 h4 h5 h6; exact ⟨h2, h3, h4, h5, h6⟩

private lemma fibSeqZ_step_four (z : ℤ) :
    fibSeqZ (z + 4) - fibSeqZ (z + 2) - 2 * fibSeqZ (z + 1) = fibSeqZ z := by
  have h1 := fibSeqZ_add_two (z + 2); have h2 := fibSeqZ_add_two (z + 1)
  have h3 := fibSeqZ_add_two z
  simp only [add_assoc] at h1 h2; norm_num at h1 h2; omega

private abbrev outerBlocks (x y : ℕ) (α : List ℕ) : List ℕ :=
  List.replicate x 1 ++ [2] ++ α ++ [2] ++ List.replicate y 1

private lemma isBinList_append {l₁ l₂ : List ℕ}
    (h₁ : ∀ b ∈ l₁, b = 1 ∨ b = 2) (h₂ : ∀ b ∈ l₂, b = 1 ∨ b = 2) :
    ∀ b ∈ l₁ ++ l₂, b = 1 ∨ b = 2 := fun b hb ↦ (List.mem_append.mp hb).elim (h₁ b) (h₂ b)

private lemma isBinList_outer {x y : ℕ} {α : List ℕ} (hα : ∀ c ∈ α, c = 1 ∨ c = 2) :
    ∀ c ∈ outerBlocks x y α, c = 1 ∨ c = 2 := isBinList_append (isBinList_append
  (isBinList_append (isBinList_append (fun _ hb ↦ Or.inl (List.eq_of_mem_replicate hb))
    (by decide)) hα) (by decide)) (fun _ hb ↦ Or.inl (List.eq_of_mem_replicate hb))

private lemma eq_append_singleton_of_ne_nil {α : List ℕ} (h : α ≠ []) :
    ∃ (α' : List ℕ) (b : ℕ), α = α' ++ [b] := by
  induction α using List.reverseRecOn with
  | nil => exact absurd rfl h | append_singleton t b _ => exact ⟨t, b, rfl⟩

private lemma dropWhile_ones_replicate_two (x : ℕ) (t : List ℕ) :
    (List.replicate x 1 ++ [2] ++ t).dropWhile (· == 1) = 2 :: t := by
  rw [show List.replicate x 1 ++ [2] ++ t = List.replicate x 1 ++ 2 :: t by simp,
    List.dropWhile_append_of_pos (fun _ hb ↦ by rw [List.eq_of_mem_replicate hb]; rfl)]; simp

private lemma reverse_dropWhile_ones_outer (x y : ℕ) (α : List ℕ) :
    (outerBlocks x y α).reverse.dropWhile (· == 1) =
      2 :: (α.reverse ++ [2] ++ List.replicate x 1) := by
  rw [show (outerBlocks x y α).reverse = List.replicate y 1 ++ [2] ++
      (α.reverse ++ [2] ++ List.replicate x 1) by
    simp [outerBlocks, List.reverse_append, List.append_assoc], dropWhile_ones_replicate_two]

private lemma dropWhile_mid_outer (x y : ℕ) (α : List ℕ) :
    ((outerBlocks x y α).dropWhile (· == 1)).reverse.dropWhile (· == 1) =
      2 :: (α.reverse ++ [2]) := by
  rw [show outerBlocks x y α = List.replicate x 1 ++ [2] ++ (α ++ [2] ++ List.replicate y 1) by
      simp [outerBlocks, List.append_assoc], dropWhile_ones_replicate_two,
    show (2 :: (α ++ [2] ++ List.replicate y 1)).reverse = List.replicate y 1 ++ [2] ++
      (α.reverse ++ [2]) by simp [List.reverse_append, List.append_assoc],
    dropWhile_ones_replicate_two]

private def mkOuterComp {n : ℕ} (x y : ℕ) (α : List ℕ) (hα : ∀ c ∈ α, c = 1 ∨ c = 2)
    (hsum : x + α.sum + y + 4 = n) : Composition n :=
  mkComposition (outerBlocks x y α)
    (fun b hb ↦ by rcases isBinList_outer hα b hb with rfl | rfl <;> omega)
    (by simp only [outerBlocks, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      List.sum_singleton]; omega)

private lemma outer_mid_isBin {n x y : ℕ} {π : Composition n} {α : List ℕ}
    (hbin : π ∈ binCompositions n) (hblk : π.blocks = outerBlocks x y α) :
    ∀ c ∈ α, c = 1 ∨ c = 2 := fun c hc ↦
  (mem_binCompositions_iff π).mp hbin c (by rw [hblk]; simp [outerBlocks, hc])

private lemma sum_outer_eq {n x y : ℕ} {π : Composition n} {α : List ℕ}
    (hblk : π.blocks = outerBlocks x y α) : x + α.sum + y + 4 = n := by
  have h := π.blocks_sum; rw [hblk] at h
  simp only [outerBlocks, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
    List.sum_singleton] at h; omega

private lemma sum_outer_swap_zero {n : ℕ} (T : Finset (Composition n))
    (hT_bin : T ⊆ binCompositions n) (dx dy : ℕ) (hxy : dx + dy = 1)
    (sfx : List ℕ) (hsfx : ∀ c ∈ sfx, c = 1 ∨ c = 2) (P : ℕ → ℕ → List ℕ → Prop)
    (hT_mem : ∀ {x y : ℕ} {α : List ℕ} (hα : ∀ c ∈ α, c = 1 ∨ c = 2)
      (hsum : x + dx + (α ++ [1] ++ sfx).sum + (y + dy) + 4 = n), P x y α →
      mkOuterComp (x + dx) (y + dy) (α ++ [1] ++ sfx)
        (isBinList_append (isBinList_append hα (by decide)) hsfx) hsum ∈ T ∧
      mkOuterComp x y (α ++ [2] ++ sfx) (isBinList_append (isBinList_append hα (by decide)) hsfx)
        (by simp only [List.sum_append, List.sum_singleton] at hsum ⊢; omega) ∈ T)
    (hT_cov : ∀ π ∈ T, ∃ x y α, P x y α ∧
      (π.blocks = outerBlocks (x + dx) (y + dy) (α ++ [1] ++ sfx) ∨
       π.blocks = outerBlocks x y (α ++ [2] ++ sfx))) :
    ∑ π ∈ T, (-1 : ℤ) ^ cap π = 0 := by
  classical
  let S₁ := T.filter fun π ↦ ∃ x y α, P x y α ∧
    π.blocks = outerBlocks (x + dx) (y + dy) (α ++ [1] ++ sfx)
  let S₂ := T.filter fun π ↦ ∃ x y α, P x y α ∧ π.blocks = outerBlocks x y (α ++ [2] ++ sfx)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun π h1 h2 ↦ by
    obtain ⟨_, _, _, α₁, _, hb1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, _, α₂, _, hb2⟩ := Finset.mem_filter.mp h2
    have := congrArg List.getLast? (List.append_cancel_right (by simpa [List.append_assoc] using
      (outer_ones_two_mid_two_inj (hb1.symm.trans hb2)).2.2) : α₁ ++ [1] = α₂ ++ [2])
    simp at this
  have hunion : S₁ ∪ S₂ = T := by
    ext π; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hπ ↦ ?_⟩
    obtain ⟨x, y, α, hP, h1 | h2⟩ := hT_cov π hπ
    exacts [Or.inl ⟨hπ, x, y, α, hP, h1⟩, Or.inr ⟨hπ, x, y, α, hP, h2⟩]
  let R (π σ : Composition n) : Prop := ∃ x y α, P x y α ∧
    π.blocks = outerBlocks (x + dx) (y + dy) (α ++ [1] ++ sfx) ∧
    σ.blocks = outerBlocks x y (α ++ [2] ++ sfx)
  have hL : ∀ π ∈ S₁, ∃ σ ∈ S₂, R π σ ∧ (-1 : ℤ) ^ cap σ = -((-1 : ℤ) ^ cap π) := by
    intro π hπ; obtain ⟨hπT, x, y, α, hP, hblk⟩ := Finset.mem_filter.mp hπ
    have hα (c) (hc : c ∈ α) := outer_mid_isBin (hT_bin hπT) hblk c (by simp [hc])
    have hsum := sum_outer_eq hblk
    refine ⟨mkOuterComp x y (α ++ [2] ++ sfx)
        (isBinList_append (isBinList_append hα (by decide)) hsfx)
        (by simp only [List.sum_append, List.sum_singleton] at hsum ⊢; omega),
      Finset.mem_filter.mpr ⟨(hT_mem hα hsum hP).2, x, y, α, hP, rfl⟩,
      ⟨x, y, α, hP, hblk, rfl⟩, ?_⟩
    rw [cap_outer_ones_two_mid_two (isBinList_append (isBinList_append hα (by decide)) hsfx) hblk,
      cap_outer_ones_two_mid_two (isBinList_append (isBinList_append hα (by decide)) hsfx) rfl]
    simp [List.count_append, pow_add]
  have hR : ∀ σ ∈ S₂, ∃ π ∈ S₁, R π σ := by
    intro σ hσ; obtain ⟨hσT, x, y, α, hP, hblk⟩ := Finset.mem_filter.mp hσ
    have hα (c) (hc : c ∈ α) := outer_mid_isBin (hT_bin hσT) hblk c (by simp [hc])
    have hsum : x + dx + (α ++ [1] ++ sfx).sum + (y + dy) + 4 = n := by
      have := sum_outer_eq hblk; simp only [List.sum_append, List.sum_singleton] at this ⊢; omega
    exact ⟨mkOuterComp (x + dx) (y + dy) (α ++ [1] ++ sfx)
      (isBinList_append (isBinList_append hα (by decide)) hsfx) hsum,
      Finset.mem_filter.mpr ⟨(hT_mem hα hsum hP).1, x, y, α, hP, rfl⟩, ⟨x, y, α, hP, rfl, hblk⟩⟩
  have hmid : ∀ {b : ℕ} {a₁ a₂ : List ℕ}, a₁ ++ [b] ++ sfx = a₂ ++ [b] ++ sfx → a₁ = a₂ :=
    fun h ↦ List.append_cancel_right (List.append_cancel_right h : _ ++ [_] = _ ++ [_])
  have hfun : ∀ {π σ₁ σ₂}, R π σ₁ → R π σ₂ → σ₁ = σ₂ := by
    rintro π σ₁ σ₂ ⟨x₁, y₁, α₁, _, hp1, hs1⟩ ⟨x₂, y₂, α₂, _, hp2, hs2⟩
    obtain ⟨hx, hy, hα⟩ := outer_ones_two_mid_two_inj (hp1.symm.trans hp2)
    exact Composition.ext (hs1.trans (by
      rw [show x₁ = x₂ by omega, show y₁ = y₂ by omega, hmid hα]; exact hs2.symm))
  have hinj : ∀ {π₁ π₂ σ}, R π₁ σ → R π₂ σ → π₁ = π₂ := by
    rintro π₁ π₂ σ ⟨x₁, y₁, α₁, _, hp1, hs1⟩ ⟨x₂, y₂, α₂, _, hp2, hs2⟩
    obtain ⟨rfl, rfl, hα⟩ := outer_ones_two_mid_two_inj (hs1.symm.trans hs2)
    exact Composition.ext (hp1.trans (by rw [hmid hα]; exact hp2.symm))
  rw [← hunion, Finset.sum_union hdisj, add_eq_zero_iff_eq_neg]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun π hπ ↦ (hL π hπ).choose) (fun π hπ ↦ (hL π hπ).choose_spec.1)
    (fun _ h₁ _ h₂ heq ↦ hinj (hL _ h₁).choose_spec.2.1 (heq ▸ (hL _ h₂).choose_spec.2.1))
    (fun σ hσ ↦ let ⟨π, hπ, hr⟩ := hR σ hσ; ⟨π, hπ, hfun (hL π hπ).choose_spec.2.1 hr⟩)
    (fun π hπ ↦ by rw [(hL π hπ).choose_spec.2.2, neg_neg])

/-! ### Section 2.2: Generating-function proof of Theorem 3 -/

/-- Sign balance $|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}| = \sum_{k=0}^n (-1)^k w(n, k)$. -/
theorem card_binCompositionsEven_sub_odd_eq_sum (n : ℕ) :
    ((binCompositionsEven n).card : ℤ) - (binCompositionsOdd n).card =
      ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ k * (w n k : ℤ) := card_binCompositionsEven_sub_odd n

/-- Sign balance $|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}|$ equals $b_n(-1)$. -/
theorem card_binCompositionsEven_sub_odd_eq_eval (n : ℕ) :
    ((binCompositionsEven n).card : ℤ) - (binCompositionsOdd n).card =
      (capDistPoly ℤ n).eval (-1) := (eval_neg_one_capDistPoly ℤ n).symm

/-- Rational denominator relation $(1 - x)^2 (1 + x - x^2) F(x, -1) = 1 - x^2 + 2 x^3$. -/
theorem eval_neg_one_capBivGenSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2) *
        PowerSeries.map (Polynomial.evalRingHom (-1 : R)) (capBivGenSeries R) =
      1 - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 := by
  have hm := congrArg (PowerSeries.map (Polynomial.evalRingHom (-1 : R)))
    (capBivGenSeries_mul_denom R)
  simp only [map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.map_X, PowerSeries.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, map_neg] at hm
  rw [mul_comm, show (1 - PowerSeries.X : PowerSeries R) ^ 2 *
      (1 + PowerSeries.X - PowerSeries.X ^ 2) = (1 - PowerSeries.X) ^ 2 *
      (1 - (-1 : PowerSeries R) * PowerSeries.X - PowerSeries.X ^ 2) by ring, hm]; ring

/-- Closed rational form $F(x, -1) = (1 - x^2 + 2 x^3) / ((1 - x)^2 (1 + x - x^2))$. -/
theorem map_eval_neg_one_capBivGenSeries (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom (-1 : R)) (capBivGenSeries R) =
      (1 - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * PowerSeries.invOfUnit
        ((1 - PowerSeries.X : PowerSeries R) ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2)) 1 :=
  eq_mul_invOfUnit_of_mul_eq (by simp) (by rw [mul_comm]; exact eval_neg_one_capBivGenSeries R)

/-- Coefficient extraction $[x^m] (1 + x - x^2)^{-1} = (-1)^m f_m$. -/
theorem coeff_invOfUnit_one_add_X_sub_X_sq (R : Type*) [CommRing R] (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOfUnit (1 + PowerSeries.X -
        PowerSeries.X ^ 2 : PowerSeries R) 1) = (-1 : R) ^ m * (fibSeq m : R) := by
  let G : PowerSeries R := PowerSeries.mk fun k ↦ (-1 : R) ^ k * (fibSeq k : R)
  have hmul : G * (1 + PowerSeries.X - PowerSeries.X ^ 2) = 1 := by
    ext k; rcases k with _ | k
    · simp [G]
    · rw [mul_sub, mul_add, mul_one, map_sub, map_add, mul_comm G PowerSeries.X,
        PowerSeries.coeff_succ_X_mul, mul_comm G (PowerSeries.X ^ 2), PowerSeries.coeff_X_pow_mul']
      rcases k with _ | k
      · simp [G, fibSeq_zero, fibSeq_one, PowerSeries.coeff_one]
      · simp [G, show 2 ≤ k + 2 by omega, fibSeq_add_two k, PowerSeries.coeff_one, pow_succ]; ring
  rw [← (eq_mul_invOfUnit_of_mul_eq (by simp) hmul).trans (one_mul _), PowerSeries.coeff_mk]

/-- Partial-fraction identity for $((1 - x)^2 (1 + x - x^2))^{-1}$ over `[CommRing R]`. -/
theorem signBalance_den_partial_fraction (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X : PowerSeries R) ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2)) *
        (PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries R) ^ 2) 1 -
          PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 +
          PowerSeries.X ^ 2 * PowerSeries.invOfUnit
            (1 + PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries R) 1) = 1 := by
  let x : PowerSeries R := PowerSeries.X
  linear_combination (1 + x - x ^ 2) * PowerSeries.mul_invOfUnit ((1 - x) ^ 2) 1 (by simp [x]) -
    x * (1 - x) * (1 + x - x ^ 2) * PowerSeries.mul_invOfUnit (1 - x) 1 (by simp [x]) +
    x ^ 2 * (1 - x) ^ 2 * PowerSeries.mul_invOfUnit (1 + x - x ^ 2) 1 (by simp [x])

/-- Partial-fraction decomposition of `invOfUnit ((1 - X)^2 * (1 + X - X^2)) 1`. -/
theorem invOfUnit_signBalance_den_eq (R : Type*) [CommRing R] :
    PowerSeries.invOfUnit
        ((1 - PowerSeries.X : PowerSeries R) ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2)) 1 =
      PowerSeries.invOfUnit ((1 - PowerSeries.X : PowerSeries R) ^ 2) 1 -
        PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1 +
        PowerSeries.X ^ 2 *
          PowerSeries.invOfUnit (1 + PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries R) 1 :=
  ((eq_mul_invOfUnit_of_mul_eq (by simp)
    (by rw [mul_comm]; exact signBalance_den_partial_fraction R)).trans (one_mul _)).symm

/-- Coefficient extraction $[x^n] ((1 - x)^2 (1 + x - x^2))^{-1} = n + (-1)^n f_{n-2}$. -/
theorem coeff_invOfUnit_signBalance_den (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit
      ((1 - PowerSeries.X : PowerSeries R) ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2)) 1) =
      (n : R) + (-1 : R) ^ n * (fibSeqZ ((n : ℤ) - 2) : R) := by
  rw [invOfUnit_signBalance_den_eq R, map_add, map_sub]
  rcases n with _ | _ | m
  · simp [coeff_invOfUnit_one_sub_X_sq, fibSeqZ_neg_vals.1]
  · simp [coeff_invOfUnit_one_sub_X_sq, PowerSeries.coeff_succ_X_mul, coeff_invOfUnit_one_sub_X,
      PowerSeries.coeff_X_pow_mul', fibSeqZ_neg_one]
  · rw [coeff_invOfUnit_one_sub_X_sq, PowerSeries.coeff_succ_X_mul, coeff_invOfUnit_one_sub_X,
      PowerSeries.coeff_X_pow_mul']
    simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 - 2 = m by omega,
      coeff_invOfUnit_one_add_X_sub_X_sq, show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
      fibSeqZ_natCast]
    push_cast; rw [show (-1 : R) ^ (m + 2) = (-1 : R) ^ m by rw [pow_add]; simp]; ring

/-- Generating-function proof of the sign balance of water capacity on $\mathcal{B}_n$:
for all `n : ℕ`, $|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}| = 2n - 4 + (-1)^n f_{n-6}$. -/
theorem capBalance_eq_of_gf (n : ℕ) :
    ((binCompositionsEven n).card : ℤ) - (binCompositionsOdd n).card =
      2 * (n : ℤ) - 4 + (-1 : ℤ) ^ n * fibSeqZ ((n : ℤ) - 6) := by
  let S : PowerSeries ℤ := PowerSeries.invOfUnit
    ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2)) 1
  have hcoeff : ((binCompositionsEven n).card : ℤ) - (binCompositionsOdd n).card =
      PowerSeries.coeff n
        (S - PowerSeries.X ^ 2 * S + PowerSeries.C 2 * (PowerSeries.X ^ 3 * S)) := by
    rw [card_binCompositionsEven_sub_odd_eq_eval, ← coeff_capBivGenSeries ℤ n,
      ← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map, map_eval_neg_one_capBivGenSeries ℤ]
    congr 1; simp only [S, map_ofNat]; ring
  rw [hcoeff, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n <;>
      simp [S, coeff_invOfUnit_signBalance_den, fibSeqZ_neg_one, fibSeqZ_neg_vals]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    have hc := coeff_invOfUnit_signBalance_den ℤ
    simp only [S, show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ↓reduceIte,
      show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, hc (m + 3), hc (m + 1), hc m]
    rw [show ((m + 3 : ℕ) : ℤ) - 2 = (m : ℤ) - 3 + 4 by omega,
      show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 3 + 2 by omega,
      show (m : ℤ) - 2 = (m : ℤ) - 3 + 1 by omega,
      show ((m + 3 : ℕ) : ℤ) - 6 = (m : ℤ) - 3 by omega,
      show (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) by rw [pow_succ]; ring,
      show (-1 : ℤ) ^ (m + 3) = -((-1 : ℤ) ^ m) by rw [pow_add]; ring]
    push_cast; linear_combination -((-1 : ℤ) ^ m) * fibSeqZ_step_four ((m : ℤ) - 3)

/-! ### Section 2.3: Subsets $\mathcal{K}_n$, $\mathcal{K}_n'$ and zero-capacity complement -/

/-- Subset $\mathcal{K}_n \subseteq \mathcal{B}_n$ of `{1, 2}`-compositions with at least two `2`s
and at least one part strictly between the first and last `2`s. -/
def binCompositionsK (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦
    2 ≤ π.blocks.count 2 ∧ (π.blocks.dropWhile (· == 1)).reverse.dropWhile (· == 1) ≠ [2, 2]

/-- Unfolding equation for `binCompositionsK`. -/
theorem binCompositionsK_def (n : ℕ) :
    binCompositionsK n = (binCompositions n).filter fun π ↦ 2 ≤ π.blocks.count 2 ∧
      (π.blocks.dropWhile (· == 1)).reverse.dropWhile (· == 1) ≠ [2, 2] := by rfl

/-- Characterization `π ∈ binCompositionsK n` iff `π ∈ binCompositions n` and
`π.blocks = 1^x ++ [2] ++ α ++ [2] ++ 1^y` for some nonempty `α`. -/
@[simp, grind =] theorem mem_binCompositionsK_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompositionsK n ↔ π ∈ binCompositions n ∧
      ∃ (x y : ℕ) (α : List ℕ), α ≠ [] ∧
        π.blocks = List.replicate x 1 ++ [2] ++ α ++ [2] ++ List.replicate y 1 := by
  rw [binCompositionsK_def, Finset.mem_filter]; refine ⟨?_, ?_⟩
  · rintro ⟨hbin, hc2, hne⟩
    obtain ⟨x, y, α, hblk, _⟩ := binCompositions_outer_ones_two_mid_two hbin hc2
    exact ⟨hbin, x, y, α, fun hnil ↦ hne (by rw [hblk, hnil, dropWhile_mid_outer]; rfl), hblk⟩
  · rintro ⟨hbin, x, y, α, hne, hblk⟩
    refine ⟨hbin, by rw [hblk]; simp [List.count_append, List.count_replicate], ?_⟩
    rw [hblk, dropWhile_mid_outer]; intro heq; have hlen := congrArg List.length heq
    simp only [List.length_cons, List.length_append, List.length_reverse] at hlen
    exact hne (List.length_eq_zero_iff.mp (by omega))

/-- Equivalence of `binCompositionsK n` with having at least two `2`s and not $1^x 2^2 1^y$. -/
theorem mem_binCompositionsK_iff_not_adjacent {n : ℕ} (π : Composition n) :
    π ∈ binCompositionsK n ↔ π ∈ binCompositions n ∧ 2 ≤ π.blocks.count 2 ∧
      ¬ ∃ x y : ℕ, π.blocks = List.replicate x 1 ++ [2, 2] ++ List.replicate y 1 := by
  rw [mem_binCompositionsK_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hbin, x, y, α, hne, hblk⟩
    refine ⟨hbin, by rw [hblk]; simp [List.count_append, List.count_replicate],
      fun ⟨x', y', hblk'⟩ ↦ hne (outer_ones_two_mid_two_inj (by
        simpa [List.append_assoc] using hblk.symm.trans hblk' :
          outerBlocks x y α = outerBlocks x' y' [])).2.2⟩
  · rintro ⟨hbin, hc2, hno⟩
    obtain ⟨x, y, α, hblk, _⟩ := binCompositions_outer_ones_two_mid_two hbin hc2
    exact ⟨hbin, x, y, α,
      fun hnil ↦ hno ⟨x, y, by simpa [hnil, List.append_assoc] using hblk⟩, hblk⟩

/-- Every element of `binCompositions n \ binCompositionsK n` has zero water capacity. -/
theorem cap_eq_zero_of_mem_sdiff_K {n : ℕ} {π : Composition n}
    (hπ : π ∈ binCompositions n \ binCompositionsK n) : cap π = 0 := by
  obtain ⟨hbin, hnotK⟩ := Finset.mem_sdiff.mp hπ
  rw [mem_binCompositionsK_iff_not_adjacent] at hnotK
  by_cases hc2 : 2 ≤ π.blocks.count 2
  · obtain ⟨x, y, hblk⟩ := not_not.mp fun hno ↦ hnotK ⟨hbin, hc2, hno⟩
    rw [cap_outer_ones_two_mid_two (α := []) (by decide)
      (by simpa [List.append_assoc] using hblk)]; simp
  · rw [cap_eq_listCap]
    exact listCap_eq_zero_of_count_two_le_one ((mem_binCompositions_iff π).mp hbin) (by omega)

/-- For `n ≤ 4`, the subset $\mathcal{K}_n$ is empty. -/
theorem binCompositionsK_eq_empty_of_le_four {n : ℕ} (hn : n ≤ 4) : binCompositionsK n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro π hπ
  obtain ⟨hbin, x, y, α, hne, hblk⟩ := (mem_binCompositionsK_iff π).mp hπ
  obtain ⟨α', b, rfl⟩ := eq_append_singleton_of_ne_nil hne
  have hs := π.blocks_sum; rw [hblk] at hs
  rcases (mem_binCompositions_iff π).mp hbin b (by rw [hblk]; simp) with rfl | rfl <;>
    (simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      List.sum_singleton] at hs; omega)

/-- For `4 ≤ n`, $|\mathcal{B}_n \setminus \mathcal{K}_n| = 2n - 3$. -/
theorem card_binCompositions_sdiff_K {n : ℕ} (hn : 4 ≤ n) :
    (binCompositions n \ binCompositionsK n).card = 2 * n - 3 := by
  classical
  let S_le := (binCompositions n).filter fun π ↦ π.blocks.count 2 ≤ 1
  let S_adj := (binCompositions n).filter fun π ↦
    ∃ x y : ℕ, π.blocks = List.replicate x 1 ++ [2, 2] ++ List.replicate y 1
  have hpart : binCompositions n \ binCompositionsK n = S_le ∪ S_adj := by
    ext π; simp only [Finset.mem_sdiff, mem_binCompositionsK_iff_not_adjacent, S_le, S_adj,
      Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hb, hnotK⟩ ↦ (le_or_gt (π.blocks.count 2) 1).elim (fun hc ↦ Or.inl ⟨hb, hc⟩)
        (fun _ ↦ Or.inr ⟨hb, not_not.mp fun hno ↦ hnotK ⟨hb, by omega, hno⟩⟩),
      fun h ↦ h.elim (fun ⟨hb, hc⟩ ↦ ⟨hb, fun ⟨_, hc2, _⟩ ↦ by omega⟩)
        (fun ⟨hb, x, y, hblk⟩ ↦ ⟨hb, fun ⟨_, _, hno⟩ ↦ hno ⟨x, y, hblk⟩⟩)⟩
  have hdisj : Disjoint S_le S_adj := Finset.disjoint_left.mpr fun π h1 h2 ↦ by
    obtain ⟨_, hc⟩ := Finset.mem_filter.mp h1; obtain ⟨_, x, y, hblk⟩ := Finset.mem_filter.mp h2
    rw [hblk] at hc; simp [List.count_append, List.count_replicate] at hc
  have hcard_adj : S_adj.card = n - 3 := by
    rw [← Finset.card_range (n - 3)]; symm
    refine Finset.card_bij (fun x hx ↦ mkOuterComp x (n - 4 - x) [] (by decide)
      (by rw [Finset.mem_range] at hx; simp; omega)) ?_ ?_ ?_
    · exact fun x _ ↦ Finset.mem_filter.mpr ⟨(mem_binCompositions_iff _).mpr
        (isBinList_outer (by decide)), x, n - 4 - x, by simp [mkOuterComp, List.append_assoc]⟩
    · intro x₁ _ x₂ _ heq
      have hblk := congrArg Composition.blocks heq
      simp only [mkOuterComp, blocks_mkComposition] at hblk
      exact (outer_ones_two_mid_two_inj hblk).1
    · intro π hπ; obtain ⟨_, x, y, hblk⟩ := Finset.mem_filter.mp hπ
      have hs := sum_outer_eq (α := []) (by simpa [outerBlocks, List.append_assoc] using hblk)
      refine ⟨x, Finset.mem_range.mpr (by simp at hs; omega), Composition.ext ?_⟩
      rw [mkOuterComp, blocks_mkComposition, hblk, show n - 4 - x = y by simp at hs; omega]
      simp [outerBlocks, List.append_assoc]
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_binCompositions_count_two_le_one (by omega),
    hcard_adj]; omega

/-- Subset $\mathcal{K}_n' \subseteq \mathcal{K}_n$ of survivors of the preliminary involution:
`{1, 2}`-compositions of `n` of the form $2 (\alpha' 1) 2 1^y$. -/
def binCompositionsKPrime (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦
    2 ≤ π.blocks.count 2 ∧ π.blocks.head? = some 2 ∧
      [2, 1] <+: π.blocks.reverse.dropWhile (· == 1)

/-- Unfolding equation for `binCompositionsKPrime`. -/
theorem binCompositionsKPrime_def (n : ℕ) : binCompositionsKPrime n = (binCompositions n).filter
    fun π ↦ 2 ≤ π.blocks.count 2 ∧ π.blocks.head? = some 2 ∧
      [2, 1] <+: π.blocks.reverse.dropWhile (· == 1) := by rfl

/-- Characterization `π ∈ binCompositionsKPrime n` iff `π ∈ binCompositions n` and
`π.blocks = 2 :: (α' ++ [1, 2]) ++ 1^y`. -/
@[simp, grind =] theorem mem_binCompositionsKPrime_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompositionsKPrime n ↔ π ∈ binCompositions n ∧
      ∃ (α' : List ℕ) (y : ℕ), π.blocks = 2 :: (α' ++ [1, 2]) ++ List.replicate y 1 := by
  rw [binCompositionsKPrime_def, Finset.mem_filter]; refine ⟨?_, ?_⟩
  · rintro ⟨hbin, hc2, hhd, hp⟩
    obtain ⟨x, y, α, hblk, _⟩ := binCompositions_outer_ones_two_mid_two hbin hc2
    rcases x with _ | x
    · rw [hblk, List.replicate_zero, List.nil_append, show [2] ++ α ++ [2] ++ List.replicate y 1 =
        outerBlocks 0 y α by rfl, reverse_dropWhile_ones_outer] at hp
      obtain ⟨t, ht⟩ := hp
      have ht' : 1 :: t = α.reverse ++ [2] := by simpa [List.cons_append] using ht
      have hne : α ≠ [] := by rintro rfl; simp at ht'
      obtain ⟨α', b, rfl⟩ := eq_append_singleton_of_ne_nil hne
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at ht'
      obtain ⟨rfl, _⟩ := List.cons.inj ht'
      exact ⟨hbin, α', y, by simpa [List.append_assoc] using hblk⟩
    · rw [hblk, List.replicate_succ, List.cons_append] at hhd; simp at hhd
  · rintro ⟨hbin, α', y, hblk⟩
    have hblk' : π.blocks = outerBlocks 0 y (α' ++ [1]) := by
      simpa [outerBlocks, List.append_assoc] using hblk
    refine ⟨hbin, by rw [hblk']; simp [outerBlocks, List.count_append, List.count_replicate],
      by rw [hblk]; rfl, ?_⟩
    rw [hblk', reverse_dropWhile_ones_outer]; exact ⟨α'.reverse ++ [2], by simp⟩

/-- Every element of $\mathcal{K}_n'$ belongs to $\mathcal{K}_n$. -/
theorem binCompositionsKPrime_subset_K (n : ℕ) :
    binCompositionsKPrime n ⊆ binCompositionsK n := fun π hπ ↦ by
  obtain ⟨hbin, α', y, hblk⟩ := (mem_binCompositionsKPrime_iff π).mp hπ
  exact (mem_binCompositionsK_iff π).mpr
    ⟨hbin, 0, y, α' ++ [1], by simp, by simpa [List.append_assoc] using hblk⟩

/-! ### Section 2.3: Sign-changing involutions on $\mathcal{K}_n$ and $\mathcal{K}_n'$ -/

private lemma mem_K_of_outer {n : ℕ} {π : Composition n} (x y : ℕ) (α : List ℕ)
    (hα : ∀ c ∈ α, c = 1 ∨ c = 2) (hne : α ≠ []) (hblk : π.blocks = outerBlocks x y α) :
    π ∈ binCompositionsK n := (mem_binCompositionsK_iff π).mpr
  ⟨(mem_binCompositions_iff π).mpr (by rw [hblk]; exact isBinList_outer hα), x, y, α, hne, hblk⟩

private lemma mem_KPrime_of_outer {n : ℕ} {π : Composition n} (y : ℕ) (α' : List ℕ)
    (hα' : ∀ c ∈ α', c = 1 ∨ c = 2) (hblk : π.blocks = outerBlocks 0 y (α' ++ [1])) :
    π ∈ binCompositionsKPrime n := (mem_binCompositionsKPrime_iff π).mpr
  ⟨(mem_binCompositions_iff π).mpr
    (by rw [hblk]; exact isBinList_outer (isBinList_append hα' (by decide))),
    α', y, by simpa [outerBlocks, List.append_assoc] using hblk⟩

/-- Preliminary involution on $\mathcal{K}_n$: the sign sum over $\mathcal{K}_n$ equals the sum
over $\mathcal{K}_n'$. -/
theorem sum_sign_binCompositionsK_eq_KPrime (n : ℕ) :
    ∑ π ∈ binCompositionsK n, (-1 : ℤ) ^ cap π =
      ∑ π ∈ binCompositionsKPrime n, (-1 : ℤ) ^ cap π := by
  have hzero : ∑ π ∈ binCompositionsK n \ binCompositionsKPrime n, (-1 : ℤ) ^ cap π = 0 := by
    refine sum_outer_swap_zero (binCompositionsK n \ binCompositionsKPrime n)
      (fun π hπ ↦ (mem_binCompositionsK_iff π).mp (Finset.mem_sdiff.mp hπ).1 |>.1)
      1 0 rfl [] (by decide) (fun _ _ _ ↦ True) ?_ ?_
    · intro x y α hα hsum _
      refine ⟨Finset.mem_sdiff.mpr ⟨mem_K_of_outer (x + 1) y (α ++ [1])
            (isBinList_append hα (by decide)) (by simp) (by simp [mkOuterComp]), fun hKp ↦ ?_⟩,
          Finset.mem_sdiff.mpr ⟨mem_K_of_outer x y (α ++ [2])
            (isBinList_append hα (by decide)) (by simp) (by simp [mkOuterComp]), fun hKp ↦ ?_⟩⟩
      · obtain ⟨_, β', y', hblk'⟩ := (mem_binCompositionsKPrime_iff _).mp hKp
        have hx := (outer_ones_two_mid_two_inj (by
          simpa [mkOuterComp, outerBlocks, List.append_assoc] using hblk' :
            outerBlocks (x + 1) y (α ++ [1]) = outerBlocks 0 y' (β' ++ [1]))).1; omega
      · obtain ⟨_, β', y', hblk'⟩ := (mem_binCompositionsKPrime_iff _).mp hKp
        have hlast := congrArg List.getLast? (outer_ones_two_mid_two_inj (by
          simpa [mkOuterComp, outerBlocks, List.append_assoc] using hblk' :
            outerBlocks x y (α ++ [2]) = outerBlocks 0 y' (β' ++ [1]))).2.2; simp at hlast
    · intro π hπ; obtain ⟨hK, hnotKp⟩ := Finset.mem_sdiff.mp hπ
      obtain ⟨hbin, x, y, α, hne, hblk⟩ := (mem_binCompositionsK_iff π).mp hK
      obtain ⟨α', b, rfl⟩ := eq_append_singleton_of_ne_nil hne
      rcases (mem_binCompositions_iff π).mp hbin b (by rw [hblk]; simp) with rfl | rfl
      · rcases x with _ | x
        · exact absurd ((mem_binCompositionsKPrime_iff π).mpr
            ⟨hbin, α', y, by simpa [List.append_assoc] using hblk⟩) hnotKp
        · exact ⟨x, y, α', trivial, Or.inl (by simpa [outerBlocks, List.append_assoc] using hblk)⟩
      · exact ⟨x, y, α', trivial, Or.inr (by simpa [outerBlocks, List.append_assoc] using hblk)⟩
  rw [← Finset.sum_sdiff (binCompositionsKPrime_subset_K n) (f := fun π ↦ (-1 : ℤ) ^ cap π),
    hzero, zero_add]

/-- Second involution on $\mathcal{K}_n'$ (`6 ≤ n`): sign sum equals $-1 + (-1)^n f_{n-6}$. -/
theorem sum_sign_binCompositionsKPrime {n : ℕ} (hn : 6 ≤ n) :
    ∑ π ∈ binCompositionsKPrime n, (-1 : ℤ) ^ cap π = -1 + (-1 : ℤ) ^ n * fibSeq (n - 6) := by
  classical
  let ρ : Composition n := mkOuterComp 0 (n - 5) [1] (by decide) (by simp; omega)
  let wrap (β : Composition (n - 6)) : Composition n :=
    if h : β ∈ binCompositions (n - 6) then mkOuterComp 0 0 (β.blocks ++ [1, 1])
      (isBinList_append ((mem_binCompositions_iff β).mp h) (by decide))
      (by simp [β.blocks_sum]; omega)
    else ρ
  have hwrap_out : ∀ {β}, β ∈ binCompositions (n - 6) →
      (wrap β).blocks = outerBlocks 0 0 (β.blocks ++ [1, 1]) := fun hβ ↦ by
    simp only [wrap, hβ, ↓reduceDIte, mkOuterComp, blocks_mkComposition]
  let Surv₂ := (binCompositions (n - 6)).image wrap; let Surv := insert ρ Surv₂
  have hρ_not_Surv₂ : ρ ∉ Surv₂ := fun hmem ↦ by
    obtain ⟨β, hβ, heq⟩ := Finset.mem_image.mp hmem
    have hy := (outer_ones_two_mid_two_inj
      ((congrArg Composition.blocks heq.symm).trans (hwrap_out hβ))).2.1; omega
  have hSurv_sub : Surv ⊆ binCompositionsKPrime n := fun π hπ ↦ by
    rcases Finset.mem_insert.mp hπ with rfl | hmem
    · exact mem_KPrime_of_outer (n - 5) [] (by decide) rfl
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hmem
      exact mem_KPrime_of_outer 0 (β.blocks ++ [1])
        (isBinList_append ((mem_binCompositions_iff β).mp hβ) (by decide))
        (by rw [hwrap_out hβ]; simp [outerBlocks, List.append_assoc])
  have hzero : ∑ π ∈ binCompositionsKPrime n \ Surv, (-1 : ℤ) ^ cap π = 0 := by
    refine sum_outer_swap_zero (binCompositionsKPrime n \ Surv)
      (fun π hπ ↦ (mem_binCompositionsKPrime_iff π).mp (Finset.mem_sdiff.mp hπ).1 |>.1)
      0 1 rfl [1] (by decide) (fun x _ _ ↦ x = 0) ?_ ?_
    · have hnot_Surv : ∀ {b y' : ℕ} {α : List ℕ} {hbin} {hsum}, b = 2 ∨ 0 < y' →
          mkOuterComp 0 y' (α ++ [b] ++ [1]) hbin hsum ∉ Surv :=
        fun {b y' α _ _} hne hmem ↦ by
        rcases Finset.mem_insert.mp hmem with heq | hmem
        · have h := congrArg List.length
            (outer_ones_two_mid_two_inj (congrArg Composition.blocks heq)).2.2; simp at h
        · obtain ⟨β, hβ, heq⟩ := Finset.mem_image.mp hmem
          have hinj := outer_ones_two_mid_two_inj
            ((congrArg Composition.blocks heq.symm).trans (hwrap_out hβ))
          rcases hne with rfl | hy
          · have h := congrArg List.getLast? (List.append_cancel_right
              (by simpa [List.append_assoc] using hinj.2.2) : α ++ [2] = β.blocks ++ [1])
            simp at h
          · exact absurd hinj.2.1 (by omega)
      rintro x y α hα hsum rfl
      exact ⟨Finset.mem_sdiff.mpr ⟨mem_KPrime_of_outer (y + 1) (α ++ [1])
          (isBinList_append hα (by decide)) (by simp [mkOuterComp, outerBlocks, List.append_assoc]),
          hnot_Surv (Or.inr (by omega))⟩,
        Finset.mem_sdiff.mpr ⟨mem_KPrime_of_outer y (α ++ [2])
          (isBinList_append hα (by decide)) (by simp [mkOuterComp, outerBlocks, List.append_assoc]),
          hnot_Surv (Or.inl rfl)⟩⟩
    · intro π hπ; obtain ⟨hKp, hnotS⟩ := Finset.mem_sdiff.mp hπ
      obtain ⟨hbin, α', y, hblk⟩ := (mem_binCompositionsKPrime_iff π).mp hKp
      rcases eq_or_ne α' [] with rfl | hne
      · refine False.elim (hnotS (Finset.mem_insert.mpr (Or.inl (Composition.ext ?_))))
        have hs := π.blocks_sum; rw [hblk] at hs; simp at hs
        rw [hblk]; simp [ρ, mkOuterComp, outerBlocks, show y = n - 5 by omega]
      · obtain ⟨α'', b, rfl⟩ := eq_append_singleton_of_ne_nil hne
        have hα'' : ∀ c ∈ α'', c = 1 ∨ c = 2 :=
          fun c hc ↦ (mem_binCompositions_iff π).mp hbin c (by rw [hblk]; simp [hc])
        rcases (mem_binCompositions_iff π).mp hbin b (by rw [hblk]; simp) with rfl | rfl
        · rcases y with _ | y
          · refine False.elim (hnotS (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ?_))))
            have hs := π.blocks_sum; rw [hblk] at hs; simp at hs
            have hβ : mkComposition α'' (fun c hc ↦ by rcases hα'' c hc with rfl | rfl <;> omega)
                (by omega) ∈ binCompositions (n - 6) := (mem_binCompositions_iff _).mpr hα''
            exact ⟨_, hβ, Composition.ext
              (by rw [hwrap_out hβ, hblk]; simp [outerBlocks, List.append_assoc])⟩
          · exact ⟨0, y, α'', rfl, Or.inl (by simpa [outerBlocks, List.append_assoc] using hblk)⟩
        · exact ⟨0, y, α'', rfl, Or.inr (by simpa [outerBlocks, List.append_assoc] using hblk)⟩
  rw [← Finset.sum_sdiff hSurv_sub (f := fun π ↦ (-1 : ℤ) ^ cap π), hzero, zero_add,
    Finset.sum_insert hρ_not_Surv₂, show cap ρ = 1 by
      rw [cap_outer_ones_two_mid_two (by decide) rfl]; simp, pow_one]
  suffices ∑ π ∈ Surv₂, (-1 : ℤ) ^ cap π = (-1 : ℤ) ^ n * fibSeq (n - 6) by rw [this]
  rw [Finset.sum_image (fun β₁ h₁ β₂ h₂ heq ↦ Composition.ext (by
      have hblk := congrArg Composition.blocks heq; rw [hwrap_out h₁, hwrap_out h₂] at hblk
      simpa using (outer_ones_two_mid_two_inj hblk).2.2)),
    Finset.sum_congr (g := fun _ ↦ (-1 : ℤ) ^ n) rfl fun β hβ ↦ by
      have hcap : cap (wrap β) = β.blocks.count 1 + 2 := by
        rw [cap_outer_ones_two_mid_two
          (isBinList_append ((mem_binCompositions_iff β).mp hβ) (by decide)) (hwrap_out hβ)]; simp
      have htau := tau_add_two_mul_count_two hβ; rw [tau_def] at htau
      conv_rhs => rw [show n = cap (wrap β) + 2 * (β.blocks.count 2 + 2) by omega]
      rw [pow_add, pow_mul, neg_one_pow_two, one_pow, mul_one],
    Finset.sum_const, nsmul_eq_mul, card_binCompositions, mul_comm]

/-- Combinatorial double-involution proof of the sign balance of water capacity on $\mathcal{B}_n$:
for all `n : ℕ`, $|\mathcal{B}_n^{(e)}| - |\mathcal{B}_n^{(o)}| = 2n - 4 + (-1)^n f_{n-6}$. -/
theorem capBalance_eq (n : ℕ) :
    ((binCompositionsEven n).card : ℤ) - (binCompositionsOdd n).card =
      2 * (n : ℤ) - 4 + (-1 : ℤ) ^ n * fibSeqZ ((n : ℤ) - 6) := by
  rw [← eval_neg_one_capDistPoly ℤ n, capDistPoly_def, Polynomial.eval_finsetSum]
  simp only [Int.reduceNeg, Polynomial.eval_pow, Polynomial.eval_X]
  have hK_sub (m : ℕ) : binCompositionsK m ⊆ binCompositions m :=
    fun _ hπ ↦ ((mem_binCompositionsK_iff _).mp hπ).1
  have hsdiff_sum {m : ℕ} (hm : 4 ≤ m) :
      ∑ π ∈ binCompositions m \ binCompositionsK m, (-1 : ℤ) ^ cap π = 2 * (m : ℤ) - 3 := by
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [cap_eq_zero_of_mem_sdiff_K hπ, pow_zero],
      Finset.sum_const, nsmul_one, card_binCompositions_sdiff_K hm]; omega
  rcases le_or_gt n 5 with hn5 | hn6
  · rcases le_or_gt n 4 with hn4 | hn5'
    · have hzero : ∀ π ∈ binCompositions n, (-1 : ℤ) ^ cap π = 1 := fun π hπ ↦ by
        rw [show cap π = 0 from by_contra fun h0 ↦
          absurd (cap_add_four_le_of_pos hπ (Nat.pos_of_ne_zero h0)) (by omega), pow_zero]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const, nsmul_one, card_binCompositions]
      interval_cases n <;> simp [fibSeq_two, fibSeq_three, fibSeq_four, fibSeqZ_neg_vals]
    · obtain rfl : n = 5 := by omega
      have hKp5 : binCompositionsKPrime 5 = {fig2Comp5} := by
        ext π; simp only [mem_binCompositionsKPrime_iff, Finset.mem_singleton]
        refine ⟨fun ⟨_, α', y, hblk⟩ ↦ Composition.ext ?_,
          fun h ↦ h ▸ ⟨(mem_binCompositions_iff _).mpr (by decide), [], 0, rfl⟩⟩
        have hs := π.blocks_sum; rw [hblk] at hs; simp at hs
        rcases α' with _ | ⟨a, t⟩
        · rw [hblk, show y = 0 by omega]; rfl
        · have := π.blocks_pos (i := a) (by rw [hblk]; simp); simp only [List.sum_cons] at hs; omega
      have hK5 : ∑ π ∈ binCompositionsK 5, (-1 : ℤ) ^ cap π = -1 := by
        rw [sum_sign_binCompositionsK_eq_KPrime, hKp5, Finset.sum_singleton, cap_eq_listCap,
          show fig2Comp5.blocks = [2] ++ [1] ++ [2] from rfl,
          listCap_two_append_two (α := [1]) (by decide)]; norm_num
      rw [← Finset.sum_sdiff (hK_sub 5) (f := fun π ↦ (-1 : ℤ) ^ cap π), hK5,
        hsdiff_sum (by omega)]; simp [fibSeqZ_neg_one]
  · rw [← Finset.sum_sdiff (hK_sub n) (f := fun π ↦ (-1 : ℤ) ^ cap π), hsdiff_sum (by omega),
      sum_sign_binCompositionsK_eq_KPrime, sum_sign_binCompositionsKPrime hn6,
      show (n : ℤ) - 6 = ((n - 6 : ℕ) : ℤ) by omega, fibSeqZ_natCast]; ring

/-- Alternating weighted capacity sum identity:
$\sum_{k=0}^n (-1)^k w(n, k) = 2n - 4 + (-1)^n f_{n-6}$ for all `n : ℕ`. -/
theorem sum_neg_one_pow_mul_w (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, (-1 : ℤ) ^ k * (w n k : ℤ) =
    2 * (n : ℤ) - 4 + (-1 : ℤ) ^ n * fibSeqZ ((n : ℤ) - 6) := by
  rw [← card_binCompositionsEven_sub_odd_eq_sum, capBalance_eq]

end Papers.arxiv_2501_09931
