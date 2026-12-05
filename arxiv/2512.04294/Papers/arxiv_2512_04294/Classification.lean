module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294, https://arxiv.org/abs/2512.04294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04294.ClassificationGG

/-!
# Complete Classification of Homogeneous Odd Rota--Baxter Operators on `ModifiedWitt`

This module completes the classification of homogeneous odd weight-zero Rota--Baxter operators
`oddOp k f g` on the modified Witt-type Lie superalgebra `ModifiedWitt K` over any field `K` of
characteristic zero, classifies the paired functional equations `(LL)` and `(LG)` across all
branches of `g` from `ClassificationGG`, proves universal-negation refutations over `ℂ` of the
source paper's `f = 0` lemma and main classification theorem (both directions), and repairs the
two worked examples of Section 2.5.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.eq_zero_of_g_zero_ne_zero_k_ne_neg_one`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLL_and_isLG_deltaShift_iff`,
  `Papers.arxiv_2512_04294.ModifiedWitt.eq_zero_of_deltaShift_k_eq_one`,
  `Papers.arxiv_2512_04294.ModifiedWitt.eq_zero_of_deltaShift_k_eq_two`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLL_and_isLG_negOne_deltaZero_iff`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLL_and_isLG_negOne_twoPoint_iff`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isLL_and_isLG_negOne_periodicRational_iff`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_oddOp_classification`: repaired
  analysis of `f` and complete if-and-only-if classification of
  `IsWeightZeroRotaBaxter (oddOp k f g)`.
- `Papers.arxiv_2512_04294.ModifiedWitt.lem_fZero_kZero_deltaOne_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_fZero_kThree_deltaNegTwo_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_fZero_kNegOne_deltaTwo_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_fZero_kNegOne_deltaZero_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_fZero_kNegOne_twoPoint_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_fZero_kNegOne_infiniteSupport_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_lem_fZero`: nontrivial pairs `(f, g)` with `f ≠ 0`
  and `g ≠ 0` defining genuine weight-zero Rota--Baxter operators, and the universal negation of
  `g ≠ 0 → f = 0`.
- `Papers.arxiv_2512_04294.ModifiedWitt.PaperMainClassificationCond`,
  `Papers.arxiv_2512_04294.ModifiedWitt.paperMainClassificationCond_def`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_thm_main_forward`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_thm_main_backward`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_thm_main`: exact statement of the source paper's
  claimed main classification disjunction and universal-negation disproofs of both implications
  and the biconditional.
- `Papers.arxiv_2512_04294.ModifiedWitt.example1_unshifted_not_rotaBaxter`,
  `Papers.arxiv_2512_04294.ModifiedWitt.example1_repaired_isWeightZeroRotaBaxter`,
  `Papers.arxiv_2512_04294.ModifiedWitt.example2_unshifted_not_rotaBaxter`,
  `Papers.arxiv_2512_04294.ModifiedWitt.example2_shifted_pole_not_rotaBaxter`,
  `Papers.arxiv_2512_04294.ModifiedWitt.example2_repaired_isWeightZeroRotaBaxter`: verification
  and repair of Section 2.5 Examples 1 and 2 over `ℂ`.

## Source correspondence

- `main.tex` (arXiv:2512.04294):
  - Section 2.3: `eq_zero_of_g_zero_ne_zero_k_ne_neg_one`,
    `isLL_and_isLG_deltaShift_iff`, `eq_zero_of_deltaShift_k_eq_one`,
    `eq_zero_of_deltaShift_k_eq_two`, `isLL_and_isLG_negOne_deltaZero_iff`,
    `isLL_and_isLG_negOne_twoPoint_iff`, `isLL_and_isLG_negOne_periodicRational_iff`, the six
    `lem_fZero_*_counterexample` theorems, and `not_lem_fZero`.
  - Section 2.4: `isWeightZeroRotaBaxter_oddOp_classification`,
    `PaperMainClassificationCond`, `not_thm_main_forward`, `not_thm_main_backward`, and
    `not_thm_main`.
  - Section 2.5 (Examples 1 and 2): `example1_unshifted_not_rotaBaxter`,
    `example1_repaired_isWeightZeroRotaBaxter`, `example2_unshifted_not_rotaBaxter`,
    `example2_shifted_pole_not_rotaBaxter`, and `example2_repaired_isWeightZeroRotaBaxter`.

## Formalization Notes

- Section 2.3: claims `g ≠ 0 → f = 0` (`not_lem_fZero`), which holds only
  when `g 0 ≠ 0` with `k ≠ -1`, or when `g = c δ_{1 - k}` with `k ∈ {1, 2}`. Every remaining
  branch admits nontrivial `f ≠ 0` solutions (all six counterexamples over `ℂ` are proved here);
  in the `g 0 = 0` proof, evaluating `(LG)` at `m = 1` and `m = 0` omits the case `k ∈ {-1, 0}`
  and assumes `f` vanishes by recurrence without justifying the base values.
- Section 2.4: fails in both directions (`not_thm_main_forward`,
  `not_thm_main_backward`, `not_thm_main`): it omits nontrivial `f ≠ 0` solutions and even `k`
  in both the `δ₀` and infinite-support branches, and in the infinite-support branch claims
  `supp(g) = ℤ \ {1 - k}` with rational formula `((k - 1) c) / (m + k - 1)` off `1 - k`, which
  fails `(GG)` when `m + n = 1 - k`, whereas the exact support is a proper subgroup `(d : ℤ) ∣ m`
  with `2 ≤ d` and `¬ ((d : ℤ) ∣ 1 - k)`.
- Section 2.5 (Examples 1 and 2): both examples write the unshifted generator formula
  `G_n ↦ g(n) L_{n + k}` instead of `g(n + k) L_{n + k}` (`example1_unshifted_not_rotaBaxter`
  and `example2_unshifted_not_rotaBaxter` fail the Rota--Baxter identity), and Example 2's
  full-support formula still fails after shifting (`example2_shifted_pole_not_rotaBaxter`);
  restricting the support to `3 ∣ m` yields a genuine weight-zero Rota--Baxter operator
  (`example2_repaired_isWeightZeroRotaBaxter`).
-/

public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section ClassificationFG

/-- When `g 0 ≠ 0` and `k ≠ -1` over a characteristic-zero field `K`, the `(LG)` equation forces
`f = 0`. -/
theorem eq_zero_of_g_zero_ne_zero_k_ne_neg_one {K : Type*} [Field K] [CharZero K]
    {k : ℤ} {f g : ℤ → K} (hLG : IsLG k f g) (h0 : g 0 ≠ 0) (hk : k ≠ -1) : f = 0 := by
  ext m
  have h := hLG m 0
  simp only [sub_zero, add_zero] at h
  have hprod : ((k + 1 : ℤ) : K) * f m * g 0 = 0 := by
    push_cast at h ⊢
    calc ((k : K) + 1) * f m * g 0
        = ((m : K) + 1) * f m * g 0 - ((m : K) - (k : K)) * f m * g 0 := by ring
      _ = 0 := sub_eq_zero.mpr h
  have hkK : ((k + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  rcases mul_eq_zero.mp hprod with hleft | hg0
  · exact (mul_eq_zero.mp hleft).resolve_left hkK
  · exact False.elim (h0 hg0)

/-- Characterization of `(LL)` and `(LG)` when `g` is a nonzero multiple of the shifted delta
function at `1 - k`. -/
theorem isLL_and_isLG_deltaShift_iff {K : Type*} [Field K] [CharZero K] {k : ℤ}
    {f g : ℤ → K} {c : K} (hc : c ≠ 0) (hg : ∀ m : ℤ, g m = if m = 1 - k then c else 0) :
    IsLL k f g ∧ IsLG k f g ↔
      (∀ t : ℤ, f (1 - k - t) = -f (1 - k + t)) ∧
        (∀ t : ℤ, ((t + 1 : ℤ) : K) * f (1 - k + t) =
          ((t - k : ℤ) : K) * f (1 - k + t + (1 - k))) := by
  have hLG_iff : IsLG k f g ↔
      ∀ t : ℤ, ((t + 1 : ℤ) : K) * f (1 - k + t) =
        ((t - k : ℤ) : K) * f (1 - k + t + (1 - k)) := by
    constructor
    · intro hLG t
      have h := hLG (1 - k + t) (1 - k)
      simp only [hg (1 - k), ite_true] at h
      have hm1 : 1 - k + t - (1 - k) + 1 = t + 1 := by omega
      have hm2 : 1 - k + t - (1 - k) - k = t - k := by omega
      rw [hm1, hm2] at h
      exact mul_right_cancel₀ hc h
    · intro hrec m n
      rw [hg n]
      split_ifs with hn
      · subst n
        have h := hrec (m - (1 - k))
        rw [show 1 - k + (m - (1 - k)) = m by omega] at h
        rw [h]
      · simp
  constructor
  · rintro ⟨hLL, hLG⟩
    have hrec := hLG_iff.mp hLG
    refine ⟨fun t ↦ ?_, hrec⟩
    by_cases ht1 : t = 1
    · subst t
      by_cases hk1 : k = 1
      · subst hk1
        have hg0 : g 0 = c := by simp [hg 0]
        have h1 : f (-1) = 0 := by
          have h := hLG (-1) 0
          rw [hg0] at h
          norm_num at h
          exact h.resolve_right hc
        have h2 : f 1 = 0 := by
          have h := hLG 1 0
          rw [hg0] at h
          norm_num at h
          exact h.resolve_right hc
        rw [show 1 - 1 - 1 = (-1 : ℤ) by rfl, show 1 - 1 + 1 = (1 : ℤ) by rfl, h1, h2, neg_zero]
      · have hlg_neg1 := hLG (-1) (1 - k)
        simp only [hg (1 - k), ite_true, show (-1 : ℤ) - (1 - k) + 1 = k - 1 by omega,
          show (-1 : ℤ) - (1 - k) - k = -2 by omega, show (-1 : ℤ) + (1 - k) = -k by omega]
          at hlg_neg1
        have hlg_cancel := mul_right_cancel₀ hc hlg_neg1
        have hll_val := hLL (2 - k) (-1)
        simp only [show (2 - k : ℤ) + -1 = 1 - k by omega, hg (1 - k), ite_true] at hll_val
        have hll_cancel := mul_eq_zero.mp hll_val |>.resolve_left hc
        rw [show 2 - k - -1 + k + 1 = (4 : ℤ) by omega,
          show 2 - k - -1 - k - 1 = 2 - 2 * k by omega] at hll_cancel
        have hsum0 : (2 : K) * (f (-k) + f (2 - k)) = 0 := by
          push_cast at hlg_cancel hll_cancel
          calc (2 : K) * (f (-k) + f (2 - k))
              = (1 / 2 : K) * (4 * f (2 - k) + (2 - 2 * (k : K)) * f (-1)) +
                  (((k : K) - 1) * f (-1) - (-2 : K) * f (-k)) := by ring
            _ = 0 := by rw [hll_cancel, hlg_cancel]; ring
        have h2 : (2 : K) ≠ 0 := by norm_num
        have hadd0 := (mul_eq_zero.mp hsum0).resolve_left h2
        rw [show 1 - k - 1 = -k by omega, show 1 - k + 1 = 2 - k by omega]
        exact eq_neg_of_add_eq_zero_left hadd0
    · have hlg_t := hLG t (1 - k)
      simp only [hg (1 - k), ite_true, show t - (1 - k) + 1 = t + k by omega,
        show t - (1 - k) - k = t - 1 by omega] at hlg_t
      have hlg_cancel := mul_right_cancel₀ hc hlg_t
      rw [add_comm t (1 - k)] at hlg_cancel
      have hll_t := hLL t (1 - k - t)
      simp only [show t + (1 - k - t) = 1 - k by omega, hg (1 - k), ite_true] at hll_t
      have hll_cancel := (mul_eq_zero.mp hll_t).resolve_left hc
      rw [show t - (1 - k - t) + k + 1 = 2 * (t + k) by omega,
        show t - (1 - k - t) - k - 1 = 2 * (t - 1) by omega] at hll_cancel
      have hprod : (2 : K) * ((t - 1 : ℤ) : K) * (f (1 - k + t) + f (1 - k - t)) = 0 := by
        push_cast at hlg_cancel hll_cancel ⊢
        calc (2 : K) * ((t : K) - 1) * (f (1 - k + t) + f (1 - k - t))
            = (2 * ((t : K) + (k : K)) * f t + 2 * ((t : K) - 1) * f (1 - k - t)) -
                2 * (((t : K) + (k : K)) * f t - ((t : K) - 1) * f (1 - k + t)) := by ring
          _ = 0 := by rw [hll_cancel, sub_eq_zero.mpr hlg_cancel]; ring
      have htK : ((t - 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have h2 : (2 : K) ≠ 0 := by norm_num
      have hadd0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h2 htK)
      exact eq_neg_of_add_eq_zero_right hadd0
  · rintro ⟨hodd, hrec⟩
    refine ⟨fun m n ↦ ?_, hLG_iff.mpr hrec⟩
    rw [hg (m + n)]
    split_ifs with hmn
    · have ht := hrec (m - (1 - k))
      rw [show 1 - k + (m - (1 - k)) = m by omega] at ht
      have hodd_val := hodd (m - (1 - k) + (1 - k))
      rw [show 1 - k - (m - (1 - k) + (1 - k)) = n by omega,
        show 1 - k + (m - (1 - k) + (1 - k)) = m + (1 - k) by omega] at hodd_val
      have hcoef : ((m - n + k + 1 : ℤ) : K) * f m + ((m - n - k - 1 : ℤ) : K) * f n = 0 := by
        push_cast at ht ⊢
        have h1 : ((m : K) - (n : K) + (k : K) + 1) * f m +
            ((m : K) - (n : K) - (k : K) - 1) * f n =
            2 * (((m : K) - (1 - (k : K)) + 1) * f m -
              ((m : K) - (1 - (k : K)) - (k : K)) * f (m + (1 - k))) := by
          rw [hodd_val]
          have hmnK : (n : K) = 1 - (k : K) - (m : K) := by
            have : n = 1 - k - m := by omega
            exact_mod_cast this
          rw [hmnK]
          ring
        rw [h1, sub_eq_zero.mpr ht, mul_zero]
      rw [hcoef, mul_zero]
    · simp

/-- When `k = 1` and `g` is a nonzero multiple of `δ₀`, the `(LG)` equation forces `f = 0`. -/
theorem eq_zero_of_deltaShift_k_eq_one {K : Type*} [Field K] [CharZero K]
    {f g : ℤ → K} {c : K} (hLG : IsLG 1 f g) (hc : c ≠ 0)
    (hg : ∀ m : ℤ, g m = if m = 1 - 1 then c else 0) : f = 0 :=
  eq_zero_of_g_zero_ne_zero_k_ne_neg_one hLG (by simpa [hg 0] using hc) (by decide)

/-- When `k = 2` and `g` is a nonzero multiple of `δ_{-1}`, the equations `(LL)` and `(LG)`
force `f = 0`. -/
theorem eq_zero_of_deltaShift_k_eq_two {K : Type*} [Field K] [CharZero K]
    {f g : ℤ → K} {c : K} (hLL : IsLL 2 f g) (hLG : IsLG 2 f g) (hc : c ≠ 0)
    (hg : ∀ m : ℤ, g m = if m = 1 - 2 then c else 0) : f = 0 := by
  obtain ⟨hodd, hrec⟩ := (isLL_and_isLG_deltaShift_iff hc hg).mp ⟨hLL, hLG⟩
  have hnonneg : ∀ n : ℕ, f ((n : ℤ) - 1) = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 := hodd 0
      simp only [sub_zero, add_zero] at h0
      have h2 : (2 : K) * f (1 - 2) = 0 := by
        calc (2 : K) * f (1 - 2) = f (1 - 2) + f (1 - 2) := by ring
          _ = 0 := by rw [← eq_neg_iff_add_eq_zero.mp h0]
      have hf : f (-1) = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
      simpa using hf
    | succ n ih =>
      have hstep := hrec (n + 1)
      rw [show (1 - 2 : ℤ) + (n + 1) = (n : ℤ) by omega,
        show (n + 1 : ℤ) + 1 = (n + 2 : ℤ) by omega,
        show (n + 1 : ℤ) - 2 = (n : ℤ) - 1 by omega,
        show (n : ℤ) + (1 - 2) = (n : ℤ) - 1 by omega] at hstep
      rw [ih, mul_zero] at hstep
      have hnK : ((n + 2 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hfn := (mul_eq_zero.mp hstep).resolve_left hnK
      simpa [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] using hfn
  ext m
  by_cases hm : -1 ≤ m
  · have hm_eq : m = ((m + 1).toNat : ℤ) - 1 := by omega
    rw [hm_eq]
    exact hnonneg (m + 1).toNat
  · have hnn : 0 ≤ -m - 1 := by omega
    have hto : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg hnn
    have h0 := hodd (-1 - m)
    rw [show 1 - 2 - (-1 - m) = m by omega,
      show 1 - 2 + (-1 - m) = (-m - 1) - 1 by omega, ← hto, hnonneg (-m - 1).toNat, neg_zero]
      at h0
    exact h0

/-- Characterization of `(LL)` and `(LG)` when `k = -1` and `g` is a nonzero multiple of `δ₀`. -/
theorem isLL_and_isLG_negOne_deltaZero_iff {K : Type*} [Field K] [CharZero K]
    {f g : ℤ → K} {c : K} (hc : c ≠ 0) (hg : ∀ m : ℤ, g m = if m = 0 then c else 0) :
    IsLL (-1) f g ∧ IsLG (-1) f g ↔ ∀ m : ℤ, m ≠ 0 → f (-m) = -f m := by
  constructor
  · rintro ⟨hLL, _⟩ m hm
    have h := hLL m (-m)
    simp only [add_neg_cancel, hg 0, ite_true] at h
    have hcancel := (mul_eq_zero.mp h).resolve_left hc
    rw [show m - -m + -1 + 1 = 2 * m by omega,
      show m - -m - -1 - 1 = 2 * m by omega] at hcancel
    have hprod : ((2 * m : ℤ) : K) * (f m + f (-m)) = 0 := by
      push_cast at hcancel ⊢
      calc (2 * (m : K)) * (f m + f (-m))
          = 2 * (m : K) * f m + 2 * (m : K) * f (-m) := by ring
        _ = 0 := hcancel
    have hmK : ((2 * m : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hprod).resolve_left hmK)
  · intro hodd
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
    · rw [hg (m + n)]
      split_ifs with hmn
      · have hn : n = -m := by omega
        subst n
        by_cases hm0 : m = 0
        · subst m; simp
        · simp [hodd m hm0]
      · simp
    · rw [hg n]
      split_ifs with hn
      · subst n; simp
      · simp

/-- Characterization of `(LL)` and `(LG)` when `k = -1` and `g = c (δ₀ + 2 δ₁)`. -/
theorem isLL_and_isLG_negOne_twoPoint_iff {K : Type*} [Field K] [CharZero K]
    {f g : ℤ → K} {c : K} (hc : c ≠ 0)
    (hg : ∀ m : ℤ, g m = if m = 0 then c else if m = 1 then 2 * c else 0) :
    IsLL (-1) f g ∧ IsLG (-1) f g ↔ ∃ a : K, ∀ m : ℤ, f m = if m ≤ 0 then a else -a := by
  have hg1 : g 1 = 2 * c := by simp [hg 1]
  have h2c : 2 * c ≠ 0 := mul_ne_zero (by norm_num) hc
  constructor
  · rintro ⟨hLL, hLG⟩
    have hstep : ∀ m : ℤ, m ≠ 0 → f (m + 1) = f m := by
      intro m hm
      have h := hLG m 1
      rw [hg1, show m - 1 + 1 = m by omega, show m - 1 - (-1 : ℤ) = m by omega] at h
      have hcancel := mul_right_cancel₀ h2c h
      exact (mul_left_cancel₀ (Int.cast_ne_zero.mpr hm) hcancel).symm
    have hle : ∀ n : ℕ, f (-(n : ℤ)) = f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hstep (-(n + 1 : ℤ)) (by omega)
        rw [show -(n + 1 : ℤ) + 1 = -(n : ℤ) by omega] at h1
        rw [Nat.cast_succ, ← ih, ← h1]
    have hge : ∀ n : ℕ, f ((n : ℤ) + 1) = f 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hstep ((n : ℤ) + 1) (by omega)
        rw [Nat.cast_succ, show (n : ℤ) + 1 + 1 = (n : ℤ) + 1 + 1 by rfl, h1, ih]
    have h01 : f 1 = -f 0 := by
      have h := hLL 0 1
      rw [show (0 + 1 : ℤ) = 1 by rfl, hg1] at h
      have hcancel := (mul_eq_zero.mp h).resolve_left h2c
      rw [show (0 - 1 + (-1) + 1 : ℤ) = -1 by rfl,
        show (0 - 1 - (-1) - 1 : ℤ) = -1 by rfl] at hcancel
      have hadd : f 0 + f 1 = 0 := by
        push_cast at hcancel
        calc f 0 + f 1 = -((-1 : K) * f 0 + (-1 : K) * f 1) := by ring
          _ = 0 := by rw [hcancel, neg_zero]
      exact eq_neg_of_add_eq_zero_right hadd
    refine ⟨f 0, fun m ↦ ?_⟩
    split_ifs with hm
    · rw [show m = -((-m).toNat : ℤ) by omega]
      exact hle (-m).toNat
    · rw [show m = ((m - 1).toNat : ℤ) + 1 by omega, hge (m - 1).toNat, h01]
  · rintro ⟨a, hf⟩
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
    · rw [hg (m + n)]
      split_ifs with h0 h1
      · have hn : n = -m := by omega
        subst n
        by_cases hm0 : m = 0
        · subst m; simp
        · by_cases hm_le : m ≤ 0
          · have hn_le : ¬ (-m ≤ 0) := by omega
            simp [hf m, hf (-m), hm_le, hn_le]
          · have hn_le : -m ≤ 0 := by omega
            simp [hf m, hf (-m), hm_le, hn_le]
      · have hn : n = 1 - m := by omega
        subst n
        by_cases hm_le : m ≤ 0
        · have hn_le : ¬ (1 - m ≤ 0) := by omega
          rw [hf m, hf (1 - m)]
          simp only [hm_le, hn_le, ite_true, ite_false]
          push_cast
          ring
        · have hn_le : 1 - m ≤ 0 := by omega
          rw [hf m, hf (1 - m)]
          simp only [hm_le, hn_le, ite_true, ite_false]
          push_cast
          ring
      · simp
    · rw [hg n]
      split_ifs with h0 h1
      · subst n; simp
      · subst n
        by_cases hm0 : m = 0
        · subst m; simp
        · by_cases hm_le : m ≤ 0
          · have hm1_le : m + 1 ≤ 0 := by omega
            simp [hf m, hf (m + 1), hm_le, hm1_le]
          · have hm1_le : ¬ (m + 1 ≤ 0) := by omega
            simp [hf m, hf (m + 1), hm_le, hm1_le]
      · simp

/-- Characterization of `(LL)` and `(LG)` when `k = -1` and `g` is a periodic rational sequence
supported on `(d : ℤ) ∣ m` (`2 ≤ d`, `¬ ((d : ℤ) ∣ 2)`). -/
theorem isLL_and_isLG_negOne_periodicRational_iff {K : Type*} [Field K] [CharZero K]
    {f g : ℤ → K} {c : K} (hc : c ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hd2 : ¬ ((d : ℤ) ∣ 2))
    (hg : ∀ m : ℤ, g m = if (d : ℤ) ∣ m then (-2 : K) * c / ((m - 2 : ℤ) : K) else 0) :
    IsLL (-1) f g ∧ IsLG (-1) f g ↔
      (∀ m : ℤ, f (m + d) = f m) ∧ (∀ m : ℤ, f (-m) = -f m) := by
  have hd_ne2 : (d : ℤ) - 2 ≠ 0 := fun h ↦ hd2 (by rw [show (d : ℤ) = 2 by omega])
  have hgd : g d ≠ 0 := by
    simp only [hg d, dvd_refl, ite_true]
    exact div_ne_zero (mul_ne_zero (by norm_num) hc) (Int.cast_ne_zero.mpr hd_ne2)
  have hg_negd : g (-d) ≠ 0 := by
    simp only [hg (-d), dvd_neg.mpr (dvd_refl _), ite_true]
    exact div_ne_zero (mul_ne_zero (by norm_num) hc) (Int.cast_ne_zero.mpr (by omega))
  have hg0 : g 0 ≠ 0 := by
    simp only [hg 0, dvd_zero, ite_true]
    exact div_ne_zero (mul_ne_zero (by norm_num) hc) (Int.cast_ne_zero.mpr (by decide))
  constructor
  · rintro ⟨hLL, hLG⟩
    have hper_ne : ∀ m : ℤ, m ≠ d - 1 → f (m + d) = f m := by
      intro m hm
      have h := hLG m d
      rw [show m - d - (-1 : ℤ) = m - d + 1 by omega] at h
      have hcancel := mul_right_cancel₀ hgd h
      exact (mul_left_cancel₀ (Int.cast_ne_zero.mpr (by omega : m - d + 1 ≠ 0)) hcancel).symm
    have hper_at : f ((d - 1 : ℤ) + d) = f (d - 1) := by
      have h := hLG (2 * d - 1) (-d)
      rw [show 2 * d - 1 - -d + 1 = (3 * d : ℤ) by omega,
        show 2 * d - 1 - -d - (-1 : ℤ) = (3 * d : ℤ) by omega,
        show 2 * d - 1 + -d = (d - 1 : ℤ) by omega] at h
      have hcancel := mul_right_cancel₀ hg_negd h
      have h3d : ((3 * d : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have heq := mul_left_cancel₀ h3d hcancel
      rwa [show (d - 1 : ℤ) + d = 2 * d - 1 by omega]
    have hper : ∀ m : ℤ, f (m + d) = f m := fun m ↦
      if hm : m = (d : ℤ) - 1 then hm ▸ hper_at else hper_ne m hm
    have hodd_ne : ∀ m : ℤ, m ≠ 0 → f (-m) = -f m := by
      intro m hm
      have h := hLL m (-m)
      rw [add_neg_cancel] at h
      have hcancel := (mul_eq_zero.mp h).resolve_left hg0
      rw [show m - -m + -1 + 1 = 2 * m by omega,
        show m - -m - -1 - 1 = 2 * m by omega] at hcancel
      have hprod : ((2 * m : ℤ) : K) * (f m + f (-m)) = 0 := by
        push_cast at hcancel ⊢
        calc (2 * (m : K)) * (f m + f (-m))
            = 2 * (m : K) * f m + 2 * (m : K) * f (-m) := by ring
          _ = 0 := hcancel
      exact eq_neg_of_add_eq_zero_right
        ((mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr (by omega)))
    have hf0 : f 0 = 0 := by
      have h1 := hLL 0 d
      rw [zero_add] at h1
      have hcancel := (mul_eq_zero.mp h1).resolve_left hgd
      rw [show (0 - d + -1 + 1 : ℤ) = -d by omega,
        show (0 - d - -1 - 1 : ℤ) = -d by omega] at hcancel
      have hsum : ((-d : ℤ) : K) * (f 0 + f d) = 0 := by
        push_cast at hcancel ⊢
        calc -(d : K) * (f 0 + f d) = -(d : K) * f 0 + -(d : K) * f d := by ring
          _ = 0 := hcancel
      have hfd : f d = -f 0 :=
        eq_neg_of_add_eq_zero_right
          ((mul_eq_zero.mp hsum).resolve_left (Int.cast_ne_zero.mpr (by omega)))
      have hper0 := hper 0
      rw [zero_add] at hper0
      have h2f0 : (2 : K) * f 0 = 0 := by
        calc (2 : K) * f 0 = f 0 + f d := by rw [hper0]; ring
          _ = 0 := by rw [hfd, add_neg_cancel]
      exact (mul_eq_zero.mp h2f0).resolve_left (by norm_num)
    refine ⟨hper, fun m ↦ ?_⟩
    by_cases hm : m = 0
    · subst m; simp [hf0]
    · exact hodd_ne m hm
  · rintro ⟨hper, hodd⟩
    have hshift : ∀ m q : ℤ, f (m + (d : ℤ) * q) = f m := by
      intro m q
      have hnat : ∀ n : ℕ, f (m + (d : ℤ) * (n : ℤ)) = f m := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hper, ih]
      have hneg : ∀ r : ℤ, f (r - d) = f r := fun r ↦ by
        have hr := hper (r - d)
        rw [sub_add_cancel] at hr
        exact hr.symm
      have hneg_nat : ∀ k : ℕ, f (m - (d : ℤ) * (k : ℤ)) = f m := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.cast_succ, mul_add, mul_one,
            show m - ((d : ℤ) * k + d) = (m - (d : ℤ) * k) - d by omega, hneg, ihk]
      cases q with
      | ofNat n => exact hnat n
      | negSucc n =>
        rw [Int.negSucc_eq, mul_neg, ← sub_eq_add_neg]
        exact hneg_nat (n + 1)
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
    · rw [hg (m + n)]
      split_ifs with hdiv
      · obtain ⟨q, hq⟩ := hdiv
        have hn : n = -m + (d : ℤ) * q := by omega
        rw [hn, hshift (-m) q, hodd m, show m - (-m + (d : ℤ) * q) + -1 + 1 =
          m - (-m + (d : ℤ) * q) by omega, show m - (-m + (d : ℤ) * q) - -1 - 1 =
          m - (-m + (d : ℤ) * q) by omega]
        ring
      · simp
    · rw [hg n]
      split_ifs with hdiv
      · obtain ⟨q, rfl⟩ := hdiv
        rw [hshift m q, show m - (d : ℤ) * q - (-1 : ℤ) = m - (d : ℤ) * q + 1 by omega]
      · simp

/-- Complete classification of homogeneous odd weight-zero Rota--Baxter operators `oddOp k f g`
over any characteristic-zero field `K`. -/
theorem isWeightZeroRotaBaxter_oddOp_classification {K : Type*} [Field K] [CharZero K]
    {k : ℤ} {f g : ℤ → K} :
    IsWeightZeroRotaBaxter (oddOp (R := K) k f g) ↔
      (g = 0) ∨
      (∃ c : K, c ≠ 0 ∧ (∀ m : ℤ, g m = if m = 1 - k then c else 0) ∧
        (k = 1 → f = 0) ∧ (k = 2 → f = 0) ∧
        (∀ t : ℤ, f (1 - k - t) = -f (1 - k + t)) ∧
        (∀ t : ℤ, ((t + 1 : ℤ) : K) * f (1 - k + t) =
          ((t - k : ℤ) : K) * f (1 - k + t + (1 - k)))) ∨
      (k ≠ 1 ∧ ∃ c : K, c ≠ 0 ∧ (∀ m : ℤ, g m = if m = 0 then c else 0) ∧
        (k ≠ -1 → f = 0) ∧ (k = -1 → ∀ m : ℤ, m ≠ 0 → f (-m) = -f m)) ∨
      (k ≠ 1 ∧ Odd k ∧ ∃ c : K, c ≠ 0 ∧ ∃ p : ℤ, 2 * p = 1 - k ∧
        (∀ m : ℤ, g m = if m = 0 then c else if m = p then 2 * c else 0) ∧
        (k ≠ -1 → f = 0) ∧
        (k = -1 → ∃ a : K, ∀ m : ℤ, f m = if m ≤ 0 then a else -a)) ∨
      (k ≠ 1 ∧ ∃ c : K, c ≠ 0 ∧ ∃ d : ℕ, 2 ≤ d ∧ ¬ ((d : ℤ) ∣ 1 - k) ∧
        (∀ m : ℤ, g m =
          if (d : ℤ) ∣ m then ((k - 1 : ℤ) : K) * c / ((m + k - 1 : ℤ) : K) else 0) ∧
        (k ≠ -1 → f = 0) ∧
        (k = -1 → (∀ m : ℤ, f (m + d) = f m) ∧ (∀ m : ℤ, f (-m) = -f m))) := by
  rw [isWeightZeroRotaBaxter_oddOp_iff]
  constructor
  · rintro ⟨hLL, hGG, hLG⟩
    rcases isGG_iff_cases.mp hGG with rfl | ⟨c, hc, hg⟩ | ⟨hk, c, hc, hg⟩ |
      ⟨hk, hodd, c, hc, p, hp, hg⟩ | ⟨hk, c, hc, d, hd2, hd_ndvd, hg⟩
    · exact Or.inl rfl
    · obtain ⟨h1, h2⟩ := (isLL_and_isLG_deltaShift_iff hc hg).mp ⟨hLL, hLG⟩
      refine Or.inr (Or.inl ⟨c, hc, hg, ?_, ?_, h1, h2⟩)
      · rintro rfl
        exact eq_zero_of_deltaShift_k_eq_one hLG hc hg
      · rintro rfl
        exact eq_zero_of_deltaShift_k_eq_two hLL hLG hc hg
    · have hg0 : g 0 ≠ 0 := by simpa [hg 0] using hc
      refine Or.inr (Or.inr (Or.inl ⟨hk, c, hc, hg,
        fun hk1 ↦ eq_zero_of_g_zero_ne_zero_k_ne_neg_one hLG hg0 hk1, ?_⟩))
      rintro rfl
      exact (isLL_and_isLG_negOne_deltaZero_iff hc hg).mp ⟨hLL, hLG⟩
    · have hg0 : g 0 ≠ 0 := by simpa [hg 0] using hc
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hodd, c, hc, p, hp, hg,
        fun hk1 ↦ eq_zero_of_g_zero_ne_zero_k_ne_neg_one hLG hg0 hk1, ?_⟩)))
      rintro rfl
      have hp1 : p = 1 := by omega
      subst p
      exact (isLL_and_isLG_negOne_twoPoint_iff hc hg).mp ⟨hLL, hLG⟩
    · have hg0 : g 0 ≠ 0 := by
        simp only [hg 0, dvd_zero, ite_true]
        exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hc)
          (Int.cast_ne_zero.mpr (by omega))
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, c, hc, d, hd2, hd_ndvd, hg,
        fun hk1 ↦ eq_zero_of_g_zero_ne_zero_k_ne_neg_one hLG hg0 hk1, ?_⟩)))
      rintro rfl
      have hg' : ∀ m : ℤ, g m =
          if (d : ℤ) ∣ m then (-2 : K) * c / ((m - 2 : ℤ) : K) else 0 := by
        intro m
        rw [hg m]
        split_ifs
        · congr 1
          · norm_num
          · push_cast; ring
        · rfl
      exact (isLL_and_isLG_negOne_periodicRational_iff hc hd2 hd_ndvd hg').mp ⟨hLL, hLG⟩
  · rintro (rfl | ⟨c, hc, hg, _, _, h1, h2⟩ | ⟨hk, c, hc, hg, hk1, hneg1⟩ |
      ⟨hk, hodd, c, hc, p, hp, hg, hk1, hneg1⟩ |
      ⟨hk, c, hc, d, hd2, hd_ndvd, hg, hk1, hneg1⟩)
    · refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · obtain ⟨hLL, hLG⟩ := (isLL_and_isLG_deltaShift_iff hc hg).mpr ⟨h1, h2⟩
      exact ⟨hLL, isGG_iff_cases.mpr (Or.inr (Or.inl ⟨c, hc, hg⟩)), hLG⟩
    · have hGG := isGG_iff_cases.mpr (Or.inr (Or.inr (Or.inl ⟨hk, c, hc, hg⟩)))
      by_cases hkm1 : k = -1
      · subst k
        obtain ⟨hLL, hLG⟩ := (isLL_and_isLG_negOne_deltaZero_iff hc hg).mpr (hneg1 rfl)
        exact ⟨hLL, hGG, hLG⟩
      · have hf0 := hk1 hkm1
        subst f
        exact ⟨fun _ _ ↦ by simp, hGG, fun _ _ ↦ by simp⟩
    · have hGG :=
        isGG_iff_cases.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hodd, c, hc, p, hp, hg⟩))))
      by_cases hkm1 : k = -1
      · subst k
        have hp1 : p = 1 := by omega
        subst p
        obtain ⟨hLL, hLG⟩ := (isLL_and_isLG_negOne_twoPoint_iff hc hg).mpr (hneg1 rfl)
        exact ⟨hLL, hGG, hLG⟩
      · have hf0 := hk1 hkm1
        subst f
        exact ⟨fun _ _ ↦ by simp, hGG, fun _ _ ↦ by simp⟩
    · have hGG := isGG_iff_cases.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, c, hc, d, hd2, hd_ndvd, hg⟩))))
      by_cases hkm1 : k = -1
      · subst k
        have hg' : ∀ m : ℤ, g m =
            if (d : ℤ) ∣ m then (-2 : K) * c / ((m - 2 : ℤ) : K) else 0 := by
          intro m
          rw [hg m]
          split_ifs
          · congr 1
            · norm_num
            · push_cast; ring
          · rfl
        obtain ⟨hLL, hLG⟩ :=
          (isLL_and_isLG_negOne_periodicRational_iff hc hd2 hd_ndvd hg').mpr (hneg1 rfl)
        exact ⟨hLL, hGG, hLG⟩
      · have hf0 := hk1 hkm1
        subst f
        exact ⟨fun _ _ ↦ by simp, hGG, fun _ _ ↦ by simp⟩

/-- Counterexample to `g ≠ 0 → f = 0` at `k = 0`: `g = δ₁` and `f m = (1 - m : ℂ)`. -/
theorem lem_fZero_kZero_deltaOne_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 1 then 1 else 0
    let f : ℤ → ℂ := fun m ↦ ((1 - m : ℤ) : ℂ)
    g ≠ 0 ∧ f ≠ 0 ∧ IsWeightZeroRotaBaxter (oddOp (R := ℂ) 0 f g) := by
  dsimp only
  refine ⟨fun h ↦ by have h1 := congrArg (· (1 : ℤ)) h; simp at h1,
    fun h ↦ by have h1 := congrArg (· (0 : ℤ)) h; simp at h1, ?_⟩
  rw [isWeightZeroRotaBaxter_oddOp_classification]
  refine Or.inr (Or.inl ⟨1, one_ne_zero, fun _ ↦ rfl, fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun t ↦ by push_cast; ring, fun t ↦ by push_cast; ring⟩)

/-- Counterexample to `g ≠ 0 → f = 0` at `k = 3`: `g = δ_{-2}` and `f = δ_{-1} - δ_{-3}`. -/
theorem lem_fZero_kThree_deltaNegTwo_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = -2 then 1 else 0
    let f : ℤ → ℂ := fun m ↦ (if m = -1 then 1 else 0) - (if m = -3 then 1 else 0)
    g ≠ 0 ∧ f ≠ 0 ∧ IsWeightZeroRotaBaxter (oddOp (R := ℂ) 3 f g) := by
  dsimp only
  refine ⟨fun h ↦ by have h1 := congrArg (· (-2 : ℤ)) h; simp at h1,
    fun h ↦ by have h1 := congrArg (· (-1 : ℤ)) h; simp at h1, ?_⟩
  rw [isWeightZeroRotaBaxter_oddOp_classification]
  refine Or.inr (Or.inl ⟨1, one_ne_zero, fun _ ↦ rfl, fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun t ↦ ?_, fun t ↦ ?_⟩)
  · split_ifs <;> first | (norm_num; done) | omega
  · rw [show 1 - 3 + t = -2 + t by omega, show -2 + t + (1 - 3) = -4 + t by omega]
    by_cases ht1 : t = 1
    · subst t; norm_num
    · by_cases htm1 : t = -1
      · subst t; norm_num
      · by_cases ht3 : t = 3
        · subst t; norm_num
        · have h1 : ¬ (-2 + t = -1) := by omega
          have h2 : ¬ (-2 + t = -3) := by omega
          have h3 : ¬ (-4 + t = -1) := by omega
          have h4 : ¬ (-4 + t = -3) := by omega
          simp [h1, h2, h3, h4]

/-- Counterexample to `g ≠ 0 → f = 0` at `k = -1`: `g = δ₂` and
`f m = if Even m then 0 else if m ≤ 1 then 1 else -1`. -/
theorem lem_fZero_kNegOne_deltaTwo_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 2 then 1 else 0
    let f : ℤ → ℂ := fun m ↦ if Even m then 0 else if m ≤ 1 then 1 else -1
    g ≠ 0 ∧ f ≠ 0 ∧ IsWeightZeroRotaBaxter (oddOp (R := ℂ) (-1) f g) := by
  dsimp only
  refine ⟨fun h ↦ by have h1 := congrArg (· (2 : ℤ)) h; simp at h1,
    fun h ↦ by have h1 := congrArg (· (1 : ℤ)) h; simp at h1, ?_⟩
  rw [isWeightZeroRotaBaxter_oddOp_classification]
  refine Or.inr (Or.inl ⟨1, one_ne_zero, fun _ ↦ rfl, fun h ↦ absurd h (by decide),
    fun h ↦ absurd h (by decide), fun t ↦ ?_, fun t ↦ ?_⟩)
  · rw [show 1 - (-1 : ℤ) - t = 2 - t by omega, show 1 - (-1 : ℤ) + t = 2 + t by omega]
    by_cases ht : Even t
    · have h1 : Even (2 - t) := by obtain ⟨r, rfl⟩ := ht; exact ⟨1 - r, by omega⟩
      have h2 : Even (2 + t) := by obtain ⟨r, rfl⟩ := ht; exact ⟨1 + r, by omega⟩
      simp [h1, h2]
    · have h1 : ¬ Even (2 - t) := fun ⟨r, hr⟩ ↦ ht ⟨1 - r, by omega⟩
      have h2 : ¬ Even (2 + t) := fun ⟨r, hr⟩ ↦ ht ⟨r - 1, by omega⟩
      have ht0 : t ≠ 0 := fun h0 ↦ ht (h0 ▸ ⟨0, rfl⟩)
      by_cases ht1 : 1 ≤ t
      · simp [h1, h2, show 2 - t ≤ 1 by omega, show ¬ (2 + t ≤ 1) by omega]
      · simp [h1, h2, show ¬ (2 - t ≤ 1) by omega, show 2 + t ≤ 1 by omega]
  · rw [show 1 - (-1 : ℤ) + t = 2 + t by omega, show 2 + t + (1 - (-1 : ℤ)) = 4 + t by omega]
    by_cases ht1 : t = -1
    · subst t; norm_num
    · by_cases ht : Even (2 + t)
      · have h2 : Even (4 + t) := by obtain ⟨r, hr⟩ := ht; exact ⟨r + 1, by omega⟩
        simp [ht, h2]
      · have h2 : ¬ Even (4 + t) := fun ⟨r, hr⟩ ↦ ht ⟨r - 1, by omega⟩
        have ht_ne_neg2 : t ≠ -2 := fun h0 ↦ ht (h0 ▸ ⟨0, rfl⟩)
        have ht_ne_zero : t ≠ 0 := fun h0 ↦ ht (h0 ▸ ⟨1, rfl⟩)
        by_cases hle : t ≤ -2
        · simp [ht, h2, show 2 + t ≤ 1 by omega, show 4 + t ≤ 1 by omega]
        · have ht_pos : 1 ≤ t := by omega
          simp [ht, h2, show ¬ (2 + t ≤ 1) by omega, show ¬ (4 + t ≤ 1) by omega]

/-- Counterexample to `g ≠ 0 → f = 0` at `k = -1`: `g = δ₀` and `f = δ₀`. -/
theorem lem_fZero_kNegOne_deltaZero_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    let f : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    g ≠ 0 ∧ f ≠ 0 ∧ IsWeightZeroRotaBaxter (oddOp (R := ℂ) (-1) f g) := by
  dsimp only
  refine ⟨fun h ↦ by have h1 := congrArg (· (0 : ℤ)) h; simp at h1,
    fun h ↦ by have h1 := congrArg (· (0 : ℤ)) h; simp at h1, ?_⟩
  rw [isWeightZeroRotaBaxter_oddOp_classification]
  refine Or.inr (Or.inr (Or.inl ⟨by decide, 1, one_ne_zero, fun _ ↦ rfl,
    fun h ↦ False.elim (h rfl), fun _ m hm ↦ ?_⟩))
  simp [hm]

/-- Counterexample to `g ≠ 0 → f = 0` at `k = -1`: `g = δ₀ + 2 δ₁` and
`f m = if m ≤ 0 then 1 else -1`. -/
theorem lem_fZero_kNegOne_twoPoint_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 then 2 else 0
    let f : ℤ → ℂ := fun m ↦ if m ≤ 0 then 1 else -1
    g ≠ 0 ∧ f ≠ 0 ∧ IsWeightZeroRotaBaxter (oddOp (R := ℂ) (-1) f g) := by
  dsimp only
  refine ⟨fun h ↦ by have h1 := congrArg (· (0 : ℤ)) h; simp at h1,
    fun h ↦ by have h1 := congrArg (· (0 : ℤ)) h; simp at h1, ?_⟩
  rw [isWeightZeroRotaBaxter_oddOp_classification]
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, ⟨-1, rfl⟩, 1, one_ne_zero, 1, rfl,
    fun m ↦ by simp, fun h ↦ False.elim (h rfl), fun _ ↦ ⟨1, fun _ ↦ rfl⟩⟩)))

/-- Infinite-support counterexample to `g ≠ 0 → f = 0` at `k = -1` (`d = 3`):
`g m = if 3 ∣ m then -2 / (m - 2) else 0` and
`f m = if 3 ∣ m then 0 else if m % 3 = 1 then 1 else -1`. -/
theorem lem_fZero_kNegOne_infiniteSupport_counterexample :
    let g : ℤ → ℂ := fun m ↦ if (3 : ℤ) ∣ m then (-2 : ℂ) / ((m - 2 : ℤ) : ℂ) else 0
    let f : ℤ → ℂ := fun m ↦ if (3 : ℤ) ∣ m then 0 else if m % 3 = 1 then 1 else -1
    g ≠ 0 ∧ f ≠ 0 ∧ Set.Infinite {m : ℤ | g m ≠ 0} ∧
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) (-1) f g) := by
  dsimp only
  refine ⟨fun h ↦ by have h1 := congrArg (· (0 : ℤ)) h; simp at h1,
    fun h ↦ by have h1 := congrArg (· (1 : ℤ)) h; simp at h1, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (3 * n : ℤ))
      (fun a b h ↦ Int.ofNat.inj (mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h)) fun n ↦ ?_
    have hdiv : (3 : ℤ) ∣ (3 * (n : ℤ)) := ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, hdiv, ite_true, ne_eq, div_eq_zero_iff]
    push Not
    refine ⟨by norm_num, ?_⟩
    have hne : ((3 * (n : ℤ) - 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    simpa using hne
  · rw [isWeightZeroRotaBaxter_oddOp_classification]
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, 1, one_ne_zero, 3, by decide, by decide,
      fun m ↦ ?_, fun h ↦ False.elim (h rfl), fun _ ↦ ⟨fun m ↦ ?_, fun m ↦ ?_⟩⟩)))
    · push_cast
      split_ifs
      · ring
      · rfl
    · have hdvd : (3 : ℤ) ∣ m + 3 ↔ (3 : ℤ) ∣ m :=
        ⟨fun ⟨q, hq⟩ ↦ ⟨q - 1, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q + 1, by omega⟩⟩
      have hmod : (m + 3) % 3 = m % 3 := by omega
      simp [hdvd, hmod]
    · have hdvd : (3 : ℤ) ∣ -m ↔ (3 : ℤ) ∣ m := dvd_neg
      by_cases hm : (3 : ℤ) ∣ m
      · simp [hdvd.mpr hm, hm]
      · have hm0 : m % 3 ≠ 0 := fun h0 ↦ hm (Int.dvd_of_emod_eq_zero h0)
        have hneg_mod : (-m) % 3 = 3 - m % 3 := by omega
        by_cases hm1 : m % 3 = 1
        · have hneg1 : (-m) % 3 ≠ 1 := by omega
          simp [hm, hdvd, hm1, hneg1]
        · have hm2 : m % 3 = 2 := by omega
          have hneg1 : (-m) % 3 = 1 := by omega
          simp [hm, hdvd, hm1, hneg1]

/-- Universal negation of the vanishing claim `g ≠ 0 → f = 0` for homogeneous odd weight-zero
Rota--Baxter operators on `ModifiedWitt ℂ`. -/
theorem not_lem_fZero :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
        IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) → g ≠ 0 → f = 0 := fun h ↦
  lem_fZero_kZero_deltaOne_counterexample.2.1
    (h 0 (fun m ↦ ((1 - m : ℤ) : ℂ)) (fun m ↦ if m = 1 then 1 else 0)
      lem_fZero_kZero_deltaOne_counterexample.2.2
      lem_fZero_kZero_deltaOne_counterexample.1)

/-- The classification disjunction for homogeneous odd weight-zero Rota--Baxter operators
`oddOp k f g` over `ℂ` as claimed in the source paper's main classification statement. -/
def PaperMainClassificationCond (k : ℤ) (f g : ℤ → ℂ) : Prop :=
  g = 0 ∨
  (g ≠ 0 ∧ f = 0 ∧
    ((g 0 = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 1 - k then c else 0) ∨
     (g 0 ≠ 0 ∧ Odd k ∧
       ((k = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 0 then c else 0) ∨
        (k ≠ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ,
          g m = if m = 0 then c else if m = (1 - k) / 2 then 2 * c else 0) ∨
        (k ≠ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ,
          g m = if m = 1 - k then 0
            else ((k - 1 : ℤ) : ℂ) * c / ((m + k - 1 : ℤ) : ℂ))))))

/-- Definitional unfolding of `PaperMainClassificationCond`. -/
theorem paperMainClassificationCond_def (k : ℤ) (f g : ℤ → ℂ) :
    PaperMainClassificationCond k f g =
      (g = 0 ∨
      (g ≠ 0 ∧ f = 0 ∧
        ((g 0 = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 1 - k then c else 0) ∨
         (g 0 ≠ 0 ∧ Odd k ∧
           ((k = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 0 then c else 0) ∨
            (k ≠ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ,
              g m = if m = 0 then c else if m = (1 - k) / 2 then 2 * c else 0) ∨
            (k ≠ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℤ,
              g m = if m = 1 - k then 0
                else ((k - 1 : ℤ) : ℂ) * c / ((m + k - 1 : ℤ) : ℂ))))))) := by rfl

/-- Universal negation of the forward implication of the claimed main classification: there exists
a homogeneous odd weight-zero Rota--Baxter operator `oddOp k f g` over `ℂ` violating
`PaperMainClassificationCond k f g`. -/
theorem not_thm_main_forward :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
        IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) → PaperMainClassificationCond k f g := by
  intro h
  obtain ⟨hg, hf, hRB⟩ := lem_fZero_kZero_deltaOne_counterexample
  have hcond := h 0 _ _ hRB
  rw [paperMainClassificationCond_def] at hcond
  rcases hcond with hg0 | ⟨_, hf0, _⟩
  · exact hg hg0
  · exact hf hf0

/-- Universal negation of the backward implication of the claimed main classification: there exists
`(k, f, g)` satisfying `PaperMainClassificationCond k f g` whose operator `oddOp k f g` fails to be
a weight-zero Rota--Baxter operator on `ModifiedWitt ℂ`. -/
theorem not_thm_main_backward :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
        PaperMainClassificationCond k f g → IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) := by
  intro h
  let gBad : ℤ → ℂ := fun m ↦ if m = -2 then 0 else (2 : ℂ) / ((m + 2 : ℤ) : ℂ)
  have hgBad0 : gBad 0 ≠ 0 := by simp [gBad]
  have hgBad_ne : gBad ≠ 0 := fun h0 ↦ hgBad0 (congrArg (· (0 : ℤ)) h0)
  have hcond : PaperMainClassificationCond 3 0 gBad := by
    rw [paperMainClassificationCond_def]
    refine Or.inr ⟨hgBad_ne, rfl, Or.inr ⟨hgBad0, ⟨1, rfl⟩, Or.inr (Or.inr ⟨by decide, 1,
      one_ne_zero, fun m ↦ ?_⟩)⟩⟩
    dsimp only [gBad]
    rw [show (1 - 3 : ℤ) = -2 by rfl]
    split_ifs
    · rfl
    · rw [show (3 - 1 : ℤ) = 2 by rfl, show m + 3 - 1 = m + 2 by omega]
      simp only [Int.cast_ofNat, mul_one]
  exact thm_main_fullSupportFormula_counterexample.2 (h 3 0 gBad hcond)

/-- Universal negation of the claimed biconditional main classification over `ℂ`. -/
theorem not_thm_main :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
        IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) ↔ PaperMainClassificationCond k f g :=
  fun h ↦ not_thm_main_forward fun k f g hRB ↦ (h k f g).mp hRB

end ClassificationFG

section ExplicitExamples

/-- The unshifted operator `L_m ↦ 0`, `G_n ↦ c δ_{n, 0} L_{n + 1}` fails the weight-zero
Rota--Baxter identity on `(G ℂ 0, G ℂ (-1))` whenever `c ≠ 0`. -/
theorem example1_unshifted_not_rotaBaxter {c : ℂ} (hc : c ≠ 0) :
    ¬ IsWeightZeroRotaBaxter
      (liftLG (fun _ ↦ 0) (fun n ↦ if n = 0 then c • L ℂ (n + 1) else 0)) := by
  intro hRB
  have hval := hRB.map_bracket (G ℂ 0) (G ℂ (-1))
  simp only [liftLG_G, ite_true, show (-1 : ℤ) ≠ 0 by decide, ite_false, lie_zero,
    smul_lie, lie_L_G, map_smul, add_zero] at hval
  have h0 : ((c * c) • L ℂ 1).evenPart 1 = 0 := by
    have := congrArg (fun x : ModifiedWitt ℂ ↦ x.evenPart 1) hval
    simpa [smul_smul] using this.symm
  simp only [smul_evenPart, L_evenPart, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_eq_zero] at h0
  exact hc (h0.elim id id)

/-- Repaired first explicit operator: for every `c : ℂ`,
`oddOp 1 0 (fun m ↦ if m = 0 then c else 0)` is a genuine weight-zero Rota--Baxter operator on
`ModifiedWitt ℂ`. -/
theorem example1_repaired_isWeightZeroRotaBaxter (c : ℂ) :
    IsWeightZeroRotaBaxter (oddOp (R := ℂ) 1 0 (fun m ↦ if m = 0 then c else 0)) := by
  rw [isWeightZeroRotaBaxter_oddOp_iff]
  exact ⟨fun _ _ ↦ by simp, isGG_deltaZero_const 1 c, fun _ _ ↦ by simp⟩

/-- The unshifted operator `L_m ↦ 0`, `G_n ↦ (2 c / (n + 2)) L_{n + 3}` (`0` at `n = -2`) fails
the weight-zero Rota--Baxter identity on `(G ℂ 0, G ℂ (-1))` whenever `c ≠ 0`. -/
theorem example2_unshifted_not_rotaBaxter {c : ℂ} (hc : c ≠ 0) :
    ¬ IsWeightZeroRotaBaxter
      (liftLG (fun _ ↦ 0)
        (fun n ↦ if n = -2 then 0 else ((2 * c) / ((n + 2 : ℤ) : ℂ)) • L ℂ (n + 3))) := by
  intro hRB
  have hval := hRB.map_bracket (G ℂ 0) (G ℂ (-1))
  simp only [liftLG_G, show (0 : ℤ) ≠ -2 by decide, show (-1 : ℤ) ≠ -2 by decide, ite_false,
    show (-1 + 2 : ℤ) = 1 by rfl, show (0 + 3 : ℤ) = 3 by rfl, show (-1 + 3 : ℤ) = 2 by rfl,
    smul_lie, lie_smul, lie_L_L, lie_L_G, lie_G_L,
    show (3 - 2 : ℤ) = 1 by rfl, show (3 + 2 : ℤ) = 5 by rfl,
    show (3 - (-1) - 1 : ℤ) = 3 by rfl, show (3 + (-1) : ℤ) = 2 by rfl,
    show (0 - 2 + 1 : ℤ) = -1 by rfl, show (0 + 2 : ℤ) = 2 by rfl,
    map_add, map_smul, show (2 : ℤ) ≠ -2 by decide,
    show (2 + 2 : ℤ) = 4 by rfl, show (2 + 3 : ℤ) = 5 by rfl] at hval
  have h5 := congrArg (fun x : ModifiedWitt ℂ ↦ x.evenPart 5) hval
  norm_num at h5
  have hdiff : (3 / 2 : ℂ) * (c * c) = 0 := by
    calc (3 / 2 : ℂ) * (c * c)
        = (2 * c * c) - (c * (3 * (2 * c / 4)) + -(2 * c * (2 * c / 4))) := by ring
      _ = 0 := sub_eq_zero.mpr h5
  have hc2 : c * c = 0 := (mul_eq_zero.mp hdiff).resolve_left (by norm_num)
  exact hc ((mul_eq_zero.mp hc2).elim id id)

/-- Even after shifting indices (`oddOp 3`), the full-support rational formula fails
`IsWeightZeroRotaBaxter` whenever `c ≠ 0` (the `(GG)` equation fails at `(2, -2)`). -/
theorem example2_shifted_pole_not_rotaBaxter {c : ℂ} (hc : c ≠ 0) :
    ¬ IsWeightZeroRotaBaxter
      (oddOp (R := ℂ) 3 0 (fun m ↦ if m = -2 then 0 else (2 * c) / ((m + 2 : ℤ) : ℂ))) := by
  intro hRB
  have hgg := (isWeightZeroRotaBaxter_oddOp_iff.mp hRB).2.1 2 (-2)
  norm_num at hgg
  exact hc hgg

/-- Repaired infinite-support operator at `k = 3`: restricting the support of `g` to multiples of
`3` yields a genuine infinite-support weight-zero Rota--Baxter operator `oddOp 3 0 g` over `ℂ`. -/
theorem example2_repaired_isWeightZeroRotaBaxter (c : ℂ) :
    IsWeightZeroRotaBaxter
      (oddOp (R := ℂ) 3 0 (fun m ↦ if (3 : ℤ) ∣ m then (2 * c) / ((m + 2 : ℤ) : ℂ) else 0)) ∧
      (c ≠ 0 → Set.Infinite
        {m : ℤ | (if (3 : ℤ) ∣ m then (2 * c) / ((m + 2 : ℤ) : ℂ) else 0) ≠ 0}) := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rw [isWeightZeroRotaBaxter_oddOp_iff]
    refine ⟨fun _ _ ↦ by simp, ?_, fun _ _ ↦ by simp⟩
    have hgg := isGG_periodicRational (K := ℂ) (k := 3) (d := 3) (by decide) c
    have hfn : (fun m : ℤ ↦ if (3 : ℤ) ∣ m then ((3 - 1 : ℤ) : ℂ) * c / ((m + 3 - 1 : ℤ) : ℂ)
        else 0) = fun m : ℤ ↦ if (3 : ℤ) ∣ m then (2 * c) / ((m + 2 : ℤ) : ℂ) else 0 := by
      ext m
      split_ifs
      · rw [show (3 - 1 : ℤ) = 2 by rfl, show m + 3 - 1 = m + 2 by omega]
        norm_num
      · rfl
    rwa [← hfn]
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (3 * n : ℤ))
      (fun a b h ↦ by simp at h; omega) fun n ↦ ?_
    have hdiv : (3 : ℤ) ∣ (3 * (n : ℤ)) := ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, hdiv, ite_true, ne_eq, div_eq_zero_iff]
    push Not
    refine ⟨mul_ne_zero (by norm_num) hc, ?_⟩
    have hne : ((3 * (n : ℤ) + 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    simpa using hne

end ExplicitExamples

end ModifiedWitt

end Papers.arxiv_2512_04294
