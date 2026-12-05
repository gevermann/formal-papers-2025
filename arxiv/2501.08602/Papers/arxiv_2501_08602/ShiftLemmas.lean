module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kittipong Subwattanachai, "Formulas for the
   Generalized Frobenius Number of Triangular Numbers", arXiv:2501.08602,
   https://arxiv.org/abs/2501.08602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.Order.WithBot

/-!
# Beck–Kifer Reduction, Denumerant Splitting, and Shifted Comparison Lemmas

This module develops the 3-variable and 2-variable denumerant and generalized Frobenius number
lemmas needed to analyze three consecutive triangular numbers and related triples:

1. Tuple greatest-common-divisor identities (`univ_gcd_vecTwo`, `univ_gcd_vecThree`) and the
   3-variable specialization of the Beck–Kifer reduction theorem
   (`genFrobenius_vecThree_eq_mul_div_gcd`).
2. Head-splitting and step recurrences for 2- and 3-variable denumerants
   (`denumerant_vecThree_eq_sum`, `denumerant_tri_reduced_eq_sum`, `denumerant_pair_step_eq`,
   `denumerant_vecThree_step_eq`).
3. The extended two-variable generalized Frobenius convention `twoVarGenFrobeniusExt` in
   `WithBot ℤ` (setting $\mathrm{g}(a, b; -1) = -\infty$ via `⊥`), together with its
   interval characterization of $\mathrm{d}(\mathrm{g}(a, b; s) + jc; a, b) = i$.
4. The shifted two-variable denumerant comparison inequality (`denumerant_pair_sub_mul_ge`) and
   its 3-variable extremality consequences (`denumerant_vecThree_gt_of_gt`,
   `genFrobenius_vecThree_eq_of_denumerant_eq`).

## Main declarations

- `univ_gcd_vecTwo`, `univ_gcd_vecThree`, `genFrobenius_vecThree_eq_mul_div_gcd`.
- `denumerant_vecThree_eq_sum`, `denumerant_tri_reduced_eq_sum`,
  `denumerant_pair_step_eq`, `denumerant_vecThree_step_eq`.
- `twoVarGenFrobeniusExt`, `twoVarGenFrobeniusExt_def`, `twoVarGenFrobeniusExt_of_neg`,
  `twoVarGenFrobeniusExt_of_nonneg`, `twoVarGenFrobeniusExt_neg_one`,
  `twoVarGenFrobeniusExt_zero`, `twoVarGenFrobeniusExt_natCast`,
  `twoVarGenFrobeniusExt_succ_sub_one`, `twoVarGenFrobeniusExt_mono`.
- `denumerant_pair_add_mul_le_of_le`, `denumerant_pair_add_mul_eq_iff`,
  `denumerant_pair_add_mul_eq_zero_iff`, `denumerant_pair_add_mul_eq_succ_iff`,
  `denumerant_pair_add_mul_eq_of_pos_iff`.
- `denumerant_pair_sub_mul_ge`, `denumerant_vecThree_gt_of_gt`,
  `genFrobenius_vecThree_eq_of_denumerant_eq`.

## Source correspondence

- `main.tex`:
  - Lemma 6: `genFrobenius_vecThree_eq_mul_div_gcd`
    (specializing `Nat.genFrobenius_eq_mul_reduceTailGcd`).
  - Lemma 7: `denumerant_vecThree_eq_sum` and
    `denumerant_tri_reduced_eq_sum`.
  - Lemma 8:
    `twoVarGenFrobeniusExt`, `denumerant_pair_add_mul_eq_iff`, and its integer specializations
    `denumerant_pair_add_mul_eq_zero_iff`, `denumerant_pair_add_mul_eq_succ_iff`,
    `denumerant_pair_add_mul_eq_of_pos_iff`. GENERALIZES: the unused positivity assumption `0 < c`
    is omitted.
  - Lemma 9: `denumerant_pair_sub_mul_ge` (using
    `denumerant_pair_step_eq`). GENERALIZES: the unused ordering assumption `a < b` is omitted.
  - Comparison step for `\label{thm: g(t1,t2d1,t3d1) = g(xs)+ystn}`:
    `denumerant_vecThree_gt_of_gt` and `genFrobenius_vecThree_eq_of_denumerant_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08602

open PaperLib

/-! ### 1. Tuple gcd utilities and Beck–Kifer reduction -/

/-- The gcd of a 2-element tuple `![a, b]` over `Finset.univ` equals `Nat.gcd a b`. -/
theorem univ_gcd_vecTwo (a b : ℕ) : Finset.univ.gcd ![a, b] = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      (Finset.gcd_dvd (f := ![a, b]) (Finset.mem_univ 0))
      (Finset.gcd_dvd (f := ![a, b]) (Finset.mem_univ 1))
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    fin_cases i
    · exact Nat.gcd_dvd_left a b
    · exact Nat.gcd_dvd_right a b

/-- The gcd of a 3-element tuple `![a₁, a₂, a₃]` over `Finset.univ` equals
`Nat.gcd a₁ (Nat.gcd a₂ a₃)`. -/
theorem univ_gcd_vecThree (a₁ a₂ a₃ : ℕ) :
    Finset.univ.gcd ![a₁, a₂, a₃] = Nat.gcd a₁ (Nat.gcd a₂ a₃) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      (Finset.gcd_dvd (f := ![a₁, a₂, a₃]) (Finset.mem_univ 0))
      (Nat.dvd_gcd
        (Finset.gcd_dvd (f := ![a₁, a₂, a₃]) (Finset.mem_univ 1))
        (Finset.gcd_dvd (f := ![a₁, a₂, a₃]) (Finset.mem_univ 2)))
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    fin_cases i
    · exact Nat.gcd_dvd_left a₁ (Nat.gcd a₂ a₃)
    · exact dvd_trans (Nat.gcd_dvd_right a₁ (Nat.gcd a₂ a₃)) (Nat.gcd_dvd_left a₂ a₃)
    · exact dvd_trans (Nat.gcd_dvd_right a₁ (Nat.gcd a₂ a₃)) (Nat.gcd_dvd_right a₂ a₃)

/-- **Three-variable Beck–Kifer reduction**: for positive integers `a₁, a₂, a₃` with
`Nat.gcd a₁ (Nat.gcd a₂ a₃) = 1`, `Nat.genFrobenius ![a₁, a₂, a₃] s` reduces via
`d = Nat.gcd a₂ a₃` to `d * Nat.genFrobenius ![a₁, a₂ / d, a₃ / d] s + a₁ * (d - 1)`. -/
theorem genFrobenius_vecThree_eq_mul_div_gcd {a₁ a₂ a₃ : ℕ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hgcd : Nat.gcd a₁ (Nat.gcd a₂ a₃) = 1) (s : ℕ) :
    Nat.genFrobenius ![a₁, a₂, a₃] s =
      (Nat.gcd a₂ a₃ : ℤ) *
          Nat.genFrobenius ![a₁, a₂ / Nat.gcd a₂ a₃, a₃ / Nat.gcd a₂ a₃] s +
        (a₁ : ℤ) * ((Nat.gcd a₂ a₃ : ℤ) - 1) := by
  have ha : ∀ i : Fin 3, 0 < ![a₁, a₂, a₃] i := fun i ↦ by
    fin_cases i <;> assumption
  have hgcd' : Finset.univ.gcd ![a₁, a₂, a₃] = 1 := by
    rw [univ_gcd_vecThree]; exact hgcd
  have hred := Nat.genFrobenius_eq_mul_reduceTailGcd (k := 3) (by decide) ha hgcd' s
  simpa [Nat.tailGcd_vecThree, Nat.reduceTailGcd_vecThree] using hred

private lemma polygonalNumber_three_pos {n : ℕ} (hn : 0 < n) :
    0 < Nat.polygonalNumber 3 n := by
  rw [Nat.polygonalNumber_three_left]
  exact Nat.div_pos (by nlinarith) (by decide)

/-- **Three-variable head-splitting decomposition**: for positive `a₁, b₂, b₃` and `0 ≤ m`,
`Nat.denumerant ![a₁, b₂, b₃] m` equals the sum over `j ≤ m.toNat / a₁` of
`Nat.denumerant ![b₂, b₃] (m - j * a₁)`. -/
theorem denumerant_vecThree_eq_sum {a₁ b₂ b₃ : ℕ}
    (ha₁ : 0 < a₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) {m : ℤ} (hm : 0 ≤ m) :
    Nat.denumerant ![a₁, b₂, b₃] m =
      ∑ j ∈ Finset.Iic (m.toNat / a₁), Nat.denumerant ![b₂, b₃] (m - (j : ℤ) * a₁) := by
  have hcons : Fin.cons a₁ ![b₂, b₃] = ![a₁, b₂, b₃] := by
    ext i; fin_cases i <;> rfl
  have hb : ∀ i : Fin 2, 0 < ![b₂, b₃] i := fun i ↦ by
    fin_cases i <;> assumption
  rw [← hcons]
  exact Nat.denumerant_cons ha₁ hb hm

/-- **Triangular head-splitting decomposition**: for `0 < n` and `0 ≤ m`, setting
`t k = Nat.polygonalNumber 3 k` and `d₁ = Nat.gcd t_{n+1} t_{n+2}`, the 3-variable denumerant
of `(t_n, t_{n+1} / d₁, t_{n+2} / d₁)` splits as a sum of 2-variable denumerants. -/
theorem denumerant_tri_reduced_eq_sum {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : 0 ≤ m) :
    Nat.denumerant ![Nat.polygonalNumber 3 n,
        Nat.polygonalNumber 3 (n + 1) /
          Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2)),
        Nat.polygonalNumber 3 (n + 2) /
          Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2))] m =
      ∑ j ∈ Finset.Iic (m.toNat / Nat.polygonalNumber 3 n),
        Nat.denumerant
          ![Nat.polygonalNumber 3 (n + 1) /
              Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2)),
            Nat.polygonalNumber 3 (n + 2) /
              Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2))]
          (m - (j : ℤ) * Nat.polygonalNumber 3 n) := by
  have ht0 : 0 < Nat.polygonalNumber 3 n := polygonalNumber_three_pos hn
  have ht1 : 0 < Nat.polygonalNumber 3 (n + 1) := polygonalNumber_three_pos (Nat.succ_pos n)
  have ht2 : 0 < Nat.polygonalNumber 3 (n + 2) := polygonalNumber_three_pos (Nat.succ_pos (n + 1))
  have hd_pos : 0 < Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2)) :=
    Nat.gcd_pos_of_pos_left _ ht1
  have hb1 : 0 < Nat.polygonalNumber 3 (n + 1) /
      Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2)) :=
    Nat.div_pos (Nat.le_of_dvd ht1 (Nat.gcd_dvd_left _ _)) hd_pos
  have hb2 : 0 < Nat.polygonalNumber 3 (n + 2) /
      Nat.gcd (Nat.polygonalNumber 3 (n + 1)) (Nat.polygonalNumber 3 (n + 2)) :=
    Nat.div_pos (Nat.le_of_dvd ht2 (Nat.gcd_dvd_right _ _)) hd_pos
  exact denumerant_vecThree_eq_sum ht0 hb1 hb2 hm

/-! ### 2. Two-variable and three-variable denumerant step recurrences -/

private lemma sum_Iic_succ {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Iic (q + 1), f j = f 0 + ∑ j ∈ Finset.Iic q, f (j + 1) := by
  let succEmb : ℕ ↪ ℕ := ⟨fun x ↦ x + 1, fun x y h ↦ by dsimp at h; omega⟩
  have hIic : Finset.Iic (q + 1) = insert 0 ((Finset.Iic q).map succEmb) := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_map, succEmb]
    rcases x with _ | y
    · simp
    · refine ⟨fun _ ↦ Or.inr ⟨y, by omega, rfl⟩, ?_⟩
      rintro (h0 | ⟨z, hz, hzy⟩)
      · omega
      · change z + 1 = y + 1 at hzy; omega
  rw [hIic, Finset.sum_insert (by simp [succEmb]), Finset.sum_map]
  rfl

/-- **Two-variable step recurrence**: for positive `a, b` and `0 ≤ m`, splitting representations
of `m` by whether the `a`-coordinate vanishes yields
`Nat.denumerant ![a, b] m = Nat.denumerant ![a, b] (m - a) + if (b : ℤ) ∣ m then 1 else 0`. -/
theorem denumerant_pair_step_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 0 ≤ m) :
    Nat.denumerant ![a, b] m =
      Nat.denumerant ![a, b] (m - a) + if (b : ℤ) ∣ m then 1 else 0 := by
  classical
  have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  have hfin := Nat.finite_coinRepSet ha_pos m
  let S₁ : Set (Fin 2 → ℕ) := {x ∈ Nat.coinRepSet ![a, b] m | 1 ≤ x 0}
  let S₀ : Set (Fin 2 → ℕ) := {x ∈ Nat.coinRepSet ![a, b] m | x 0 = 0}
  have hunion : Nat.coinRepSet ![a, b] m = S₁ ∪ S₀ := by
    ext x
    simp only [S₁, S₀, Set.mem_union, Set.mem_sep_iff]
    constructor
    · intro hx
      rcases Nat.eq_zero_or_pos (x 0) with h0 | h1
      · exact Or.inr ⟨hx, h0⟩
      · exact Or.inl ⟨hx, h1⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint S₁ S₀ :=
    Set.disjoint_left.mpr fun _ h1 h0 ↦ by
      have hge := h1.2
      have hzero := h0.2
      omega
  have hS₁ : S₁.ncard = Nat.denumerant ![a, b] (m - a) := by
    rw [Nat.denumerant_def]
    refine Set.BijOn.ncard_eq (f := fun x ↦ ![x 0 - 1, x 1]) ⟨?_, ?_, ?_⟩
    · rintro x ⟨hx, hx1⟩
      rw [Nat.mem_coinRepSet_iff, Fin.sum_univ_two] at hx ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx ⊢
      rw [Nat.cast_sub hx1]
      push_cast
      linarith
    · rintro x ⟨_, hx1⟩ y ⟨_, hy1⟩ heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      ext i
      fin_cases i
      · change x 0 = y 0; omega
      · exact h1
    · intro y hy
      refine ⟨![y 0 + 1, y 1], ⟨?_, by simp⟩, funext fun i ↦ by fin_cases i <;> simp⟩
      rw [Nat.mem_coinRepSet_iff, Fin.sum_univ_two] at hy ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.cast_add, Nat.cast_one] at hy ⊢
      linarith
  have hS₀ : S₀.ncard = if (b : ℤ) ∣ m then 1 else 0 := by
    by_cases hdvd : (b : ℤ) ∣ m
    · rw [ite_eq_left hdvd]
      obtain ⟨q, hq⟩ := hdvd
      have hbz : (0 : ℤ) < b := mod_cast hb
      have hq0 : 0 ≤ q := by nlinarith
      let w : Fin 2 → ℕ := ![0, q.toNat]
      have hS₀_eq : S₀ = {w} := by
        apply Set.Subset.antisymm
        · rintro x ⟨hx, hx0⟩
          rw [Set.mem_singleton_iff]
          rw [Nat.mem_coinRepSet_iff, Fin.sum_univ_two] at hx
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
          rw [hx0, Nat.cast_zero, mul_zero, zero_add] at hx
          have hbx : (b : ℤ) * (x 1 : ℤ) = (b : ℤ) * (q.toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hq0, ← hq, hx]
          have hx1 : x 1 = q.toNat :=
            Nat.cast_inj.mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne') hbx)
          ext i
          fin_cases i <;> simp [w, hx0, hx1]
        · rw [Set.singleton_subset_iff]
          refine ⟨?_, by simp [w]⟩
          rw [Nat.mem_coinRepSet_iff, Fin.sum_univ_two]
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Nat.cast_zero, mul_zero, zero_add, Int.toNat_of_nonneg hq0]
          exact hq.symm
      rw [hS₀_eq, Set.ncard_singleton]
    · rw [ite_eq_right hdvd]
      have hS₀_eq : S₀ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hx0⟩
        apply hdvd
        refine ⟨(x 1 : ℤ), ?_⟩
        rw [Nat.mem_coinRepSet_iff, Fin.sum_univ_two] at hx
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
        rw [hx0, Nat.cast_zero, mul_zero, zero_add] at hx
        exact hx.symm
      rw [hS₀_eq, Set.ncard_empty]
  rw [Nat.denumerant_def, hunion, Set.ncard_union_eq hdisj (hfin.subset (Set.sep_subset _ _))
    (hfin.subset (Set.sep_subset _ _)), hS₁, hS₀]

/-- **Three-variable step recurrence**: for positive `a₁, b₂, b₃` and `0 ≤ m`, splitting on the
`a₁`-coordinate gives `Nat.denumerant ![a₁, b₂, b₃] m =`
`Nat.denumerant ![b₂, b₃] m + Nat.denumerant ![a₁, b₂, b₃] (m - a₁)`. -/
theorem denumerant_vecThree_step_eq {a₁ b₂ b₃ : ℕ}
    (ha₁ : 0 < a₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) {m : ℤ} (hm : 0 ≤ m) :
    Nat.denumerant ![a₁, b₂, b₃] m =
      Nat.denumerant ![b₂, b₃] m + Nat.denumerant ![a₁, b₂, b₃] (m - a₁) := by
  rcases lt_or_ge m a₁ with hlt | hge
  · have hm_neg : m - a₁ < 0 := by omega
    have hdiv : m.toNat / a₁ = 0 := Nat.div_eq_of_lt (by omega)
    have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := by ext j; simp
    rw [Nat.denumerant_of_neg ![a₁, b₂, b₃] hm_neg, add_zero,
      denumerant_vecThree_eq_sum ha₁ hb₂ hb₃ hm, hdiv, hIic0, Finset.sum_singleton]
    simp
  · have hm_sub : 0 ≤ m - a₁ := by omega
    have hsub_toNat : (m - a₁).toNat = m.toNat - a₁ := by omega
    have hdiv : m.toNat / a₁ = (m - a₁).toNat / a₁ + 1 := by
      rw [Nat.div_eq_sub_div ha₁ (by omega : a₁ ≤ m.toNat), hsub_toNat]
    rw [denumerant_vecThree_eq_sum ha₁ hb₂ hb₃ hm, hdiv, sum_Iic_succ,
      denumerant_vecThree_eq_sum ha₁ hb₂ hb₃ hm_sub]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (Nat.denumerant ![b₂, b₃]) ?_
    push_cast
    ring

/-! ### 3. Extended two-variable Frobenius number and interval characterization -/

/-- Extended two-variable generalized Frobenius number in `WithBot ℤ`, returning `⊥` ($-\infty$)
for `m < 0` (in particular at `m = -1`) and `(Nat.genFrobenius ![a, b] m.toNat : WithBot ℤ)` for
`0 ≤ m`. -/
noncomputable def twoVarGenFrobeniusExt (a b : ℕ) (m : ℤ) : WithBot ℤ :=
  if m < 0 then ⊥ else (Nat.genFrobenius ![a, b] m.toNat : WithBot ℤ)

/-- Definitional expansion of `twoVarGenFrobeniusExt`. -/
theorem twoVarGenFrobeniusExt_def (a b : ℕ) (m : ℤ) :
    twoVarGenFrobeniusExt a b m =
      if m < 0 then ⊥ else (Nat.genFrobenius ![a, b] m.toNat : WithBot ℤ) := rfl

/-- At every negative index `m < 0`, `twoVarGenFrobeniusExt a b m` equals `⊥`. -/
@[simp, grind =]
theorem twoVarGenFrobeniusExt_of_neg (a b : ℕ) {m : ℤ} (hm : m < 0) :
    twoVarGenFrobeniusExt a b m = ⊥ := by
  rw [twoVarGenFrobeniusExt_def, ite_eq_left hm]

/-- At every nonnegative index `0 ≤ m`, `twoVarGenFrobeniusExt a b m` equals
`(Nat.genFrobenius ![a, b] m.toNat : WithBot ℤ)`. -/
@[simp, grind =]
theorem twoVarGenFrobeniusExt_of_nonneg (a b : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    twoVarGenFrobeniusExt a b m = (Nat.genFrobenius ![a, b] m.toNat : WithBot ℤ) := by
  rw [twoVarGenFrobeniusExt_def, ite_eq_right (not_lt_of_ge hm)]

/-- At `m = -1`, `twoVarGenFrobeniusExt a b (-1) = ⊥`. -/
theorem twoVarGenFrobeniusExt_neg_one (a b : ℕ) :
    twoVarGenFrobeniusExt a b (-1) = ⊥ :=
  twoVarGenFrobeniusExt_of_neg a b (by decide)

/-- At `m = 0`, `twoVarGenFrobeniusExt a b 0 = (Nat.genFrobenius ![a, b] 0 : WithBot ℤ)`. -/
theorem twoVarGenFrobeniusExt_zero (a b : ℕ) :
    twoVarGenFrobeniusExt a b 0 = (Nat.genFrobenius ![a, b] 0 : WithBot ℤ) := by
  simp

/-- At every natural number cast `(m : ℤ)`, `twoVarGenFrobeniusExt a b m` equals
`(Nat.genFrobenius ![a, b] m : WithBot ℤ)`. -/
theorem twoVarGenFrobeniusExt_natCast (a b m : ℕ) :
    twoVarGenFrobeniusExt a b (m : ℤ) = (Nat.genFrobenius ![a, b] m : WithBot ℤ) := by
  simp

/-- At `((i + 1 : ℕ) : ℤ) - 1`, `twoVarGenFrobeniusExt a b` agrees with
`(Nat.genFrobenius ![a, b] i : WithBot ℤ)`. -/
theorem twoVarGenFrobeniusExt_succ_sub_one (a b i : ℕ) :
    twoVarGenFrobeniusExt a b (((i + 1 : ℕ) : ℤ) - 1) =
      (Nat.genFrobenius ![a, b] i : WithBot ℤ) := by
  have hcast : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
  rw [hcast, twoVarGenFrobeniusExt_natCast]

/-- For positive coprime `a` and `b`, `twoVarGenFrobeniusExt a b : ℤ → WithBot ℤ` is monotone
nondecreasing. -/
theorem twoVarGenFrobeniusExt_mono {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) : Monotone (twoVarGenFrobeniusExt a b) := by
  intro m n hmn
  rcases lt_or_ge m 0 with hm | hm
  · rw [twoVarGenFrobeniusExt_of_neg a b hm]
    exact bot_le
  · have hn : 0 ≤ n := hm.trans hmn
    rw [twoVarGenFrobeniusExt_of_nonneg a b hm, twoVarGenFrobeniusExt_of_nonneg a b hn,
      WithBot.coe_le_coe]
    have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
    have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
    have hgcd : Finset.univ.gcd ![a, b] = 1 := by rw [univ_gcd_vecTwo, hcop.gcd_eq_one]
    exact Nat.genFrobenius_mono hcard ha_pos hgcd (by omega : m.toNat ≤ n.toNat)

/-- **Shifted monotonicity along a multiple of `a` or `b`**: for positive `a, b`, if
`a ∣ c ∨ b ∣ c` and `j₁ ≤ j₂`, then
`Nat.denumerant ![a, b] (m + j₁ * c) ≤ Nat.denumerant ![a, b] (m + j₂ * c)`. -/
theorem denumerant_pair_add_mul_le_of_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {c : ℕ} (hdvd : a ∣ c ∨ b ∣ c) (m : ℤ) {j₁ j₂ : ℤ} (hj : j₁ ≤ j₂) :
    Nat.denumerant ![a, b] (m + j₁ * c) ≤ Nat.denumerant ![a, b] (m + j₂ * c) := by
  have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  have hdiff : m + j₁ * (c : ℤ) = (m + j₂ * (c : ℤ)) - (j₂ - j₁) * (c : ℤ) := by ring
  have hj0 : 0 ≤ j₂ - j₁ := sub_nonneg.mpr hj
  rw [hdiff]
  rcases hdvd with hca | hcb
  · exact Nat.denumerant_sub_le_of_dvd ha_pos (r := 0) hca hj0 (m + j₂ * c)
  · exact Nat.denumerant_sub_le_of_dvd ha_pos (r := 1) hcb hj0 (m + j₂ * c)

private lemma denumerant_pair_add_mul_le_of_le_genFrobenius {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) {c : ℕ} (hdvd : a ∣ c ∨ b ∣ c)
    (s k : ℕ) (j : ℤ)
    (hle : Nat.genFrobenius ![a, b] s + j * c ≤ Nat.genFrobenius ![a, b] k) :
    Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + j * c) ≤ k := by
  have ha_pos : ∀ r : Fin 2, 0 < ![a, b] r := fun r ↦ by fin_cases r <;> assumption
  have hgs := Nat.genFrobenius_pair ha hb hcop s
  have hgk := Nat.genFrobenius_pair ha hb hcop k
  have hdiff : Nat.genFrobenius ![a, b] k - (Nat.genFrobenius ![a, b] s + j * c) =
      ((k : ℤ) - s) * a * b - j * c := by
    rw [hgs, hgk]; ring
  rcases hdvd with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · let q : ℤ := ((k : ℤ) - s) * b - j * u
    have hq_eq : Nat.genFrobenius ![a, b] k - (Nat.genFrobenius ![a, b] s + j * (a * u : ℕ)) =
        q * a := by
      rw [hdiff]; dsimp only [q]; push_cast; ring
    have haz : (0 : ℤ) < a := mod_cast ha
    have hq0 : 0 ≤ q := by nlinarith
    have hsub : Nat.genFrobenius ![a, b] s + j * ((a * u : ℕ) : ℤ) =
        Nat.genFrobenius ![a, b] k - q * a := by linarith
    rw [hsub]
    calc
      Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] k - q * a)
        ≤ Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] k) :=
          Nat.denumerant_sub_le_of_dvd ha_pos (r := 0) (dvd_refl a) hq0 _
      _ = k := Nat.denumerant_pair_genFrobenius ha hb hcop k
  · let q : ℤ := ((k : ℤ) - s) * a - j * u
    have hq_eq : Nat.genFrobenius ![a, b] k - (Nat.genFrobenius ![a, b] s + j * (b * u : ℕ)) =
        q * b := by
      rw [hdiff]; dsimp only [q]; push_cast; ring
    have hbz : (0 : ℤ) < b := mod_cast hb
    have hq0 : 0 ≤ q := by nlinarith
    have hsub : Nat.genFrobenius ![a, b] s + j * ((b * u : ℕ) : ℤ) =
        Nat.genFrobenius ![a, b] k - q * b := by linarith
    rw [hsub]
    calc
      Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] k - q * b)
        ≤ Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] k) :=
          Nat.denumerant_sub_le_of_dvd ha_pos (r := 1) (dvd_refl b) hq0 _
      _ = k := Nat.denumerant_pair_genFrobenius ha hb hcop k

/-- **Two-variable shifted denumerant interval characterization**: for positive coprime `a, b`,
`c : ℕ` divisible by `a` or `b`, `i, s : ℕ`, and `j : ℤ`, we have
`Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + j * c) = i` if and only if
`twoVarGenFrobeniusExt a b ((i : ℤ) - 1) < ↑(Nat.genFrobenius ![a, b] s + j * c)` and
`↑(Nat.genFrobenius ![a, b] s + j * c) ≤ twoVarGenFrobeniusExt a b i`. -/
theorem denumerant_pair_add_mul_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) {c : ℕ} (hdvd : a ∣ c ∨ b ∣ c) (i s : ℕ) (j : ℤ) :
    Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + j * c) = i ↔
      twoVarGenFrobeniusExt a b ((i : ℤ) - 1) <
          ((Nat.genFrobenius ![a, b] s + j * c : ℤ) : WithBot ℤ) ∧
        ((Nat.genFrobenius ![a, b] s + j * c : ℤ) : WithBot ℤ) ≤
          twoVarGenFrobeniusExt a b i := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have ha_pos : ∀ r : Fin 2, 0 < ![a, b] r := fun r ↦ by fin_cases r <;> assumption
  have hgcd : Finset.univ.gcd ![a, b] = 1 := by rw [univ_gcd_vecTwo, hcop.gcd_eq_one]
  let N : ℤ := Nat.genFrobenius ![a, b] s + j * c
  change Nat.denumerant ![a, b] N = i ↔
    twoVarGenFrobeniusExt a b ((i : ℤ) - 1) < (N : WithBot ℤ) ∧
      (N : WithBot ℤ) ≤ twoVarGenFrobeniusExt a b i
  constructor
  · intro hN
    refine ⟨?_, ?_⟩
    · rcases i with _ | k
      · simp only [Nat.cast_zero, zero_sub, twoVarGenFrobeniusExt_neg_one]
        exact WithBot.bot_lt_coe N
      · rw [twoVarGenFrobeniusExt_succ_sub_one, WithBot.coe_lt_coe]
        by_contra hle
        push Not at hle
        have hd_le := denumerant_pair_add_mul_le_of_le_genFrobenius ha hb hcop hdvd s k j hle
        change Nat.denumerant ![a, b] N ≤ k at hd_le
        omega
    · rw [twoVarGenFrobeniusExt_natCast, WithBot.coe_le_coe]
      exact Nat.le_genFrobenius_of_denumerant_le hcard ha_pos hgcd hN.le
  · rintro ⟨hlo, hhi⟩
    rw [twoVarGenFrobeniusExt_natCast, WithBot.coe_le_coe] at hhi
    have hd_le := denumerant_pair_add_mul_le_of_le_genFrobenius ha hb hcop hdvd s i j hhi
    change Nat.denumerant ![a, b] N ≤ i at hd_le
    rcases i with _ | k
    · exact Nat.eq_zero_of_le_zero hd_le
    · rw [twoVarGenFrobeniusExt_succ_sub_one, WithBot.coe_lt_coe] at hlo
      have hk_lt := Nat.lt_denumerant_of_genFrobenius_lt hcard ha_pos hgcd hlo
      change k < Nat.denumerant ![a, b] N at hk_lt
      omega

/-- Zero-representation specialization of `denumerant_pair_add_mul_eq_iff` in `ℤ`. -/
theorem denumerant_pair_add_mul_eq_zero_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) {c : ℕ} (hdvd : a ∣ c ∨ b ∣ c) (s : ℕ) (j : ℤ) :
    Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + j * c) = 0 ↔
      Nat.genFrobenius ![a, b] s + j * c ≤ Nat.genFrobenius ![a, b] 0 := by
  rw [denumerant_pair_add_mul_eq_iff ha hb hcop hdvd 0 s j]
  simp only [Nat.cast_zero, zero_sub, twoVarGenFrobeniusExt_neg_one, WithBot.bot_lt_coe,
    true_and, twoVarGenFrobeniusExt_zero, WithBot.coe_le_coe]

/-- Successor-representation specialization of `denumerant_pair_add_mul_eq_iff` in `ℤ`. -/
theorem denumerant_pair_add_mul_eq_succ_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) {c : ℕ} (hdvd : a ∣ c ∨ b ∣ c) (i s : ℕ) (j : ℤ) :
    Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + j * c) = i + 1 ↔
      Nat.genFrobenius ![a, b] i < Nat.genFrobenius ![a, b] s + j * c ∧
        Nat.genFrobenius ![a, b] s + j * c ≤ Nat.genFrobenius ![a, b] (i + 1) := by
  rw [denumerant_pair_add_mul_eq_iff ha hb hcop hdvd (i + 1) s j,
    twoVarGenFrobeniusExt_succ_sub_one, twoVarGenFrobeniusExt_natCast,
    WithBot.coe_lt_coe, WithBot.coe_le_coe]

/-- Positive-representation specialization of `denumerant_pair_add_mul_eq_iff` in `ℤ`. -/
theorem denumerant_pair_add_mul_eq_of_pos_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) {c : ℕ} (hdvd : a ∣ c ∨ b ∣ c) {i : ℕ} (hi : 0 < i)
    (s : ℕ) (j : ℤ) :
    Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + j * c) = i ↔
      Nat.genFrobenius ![a, b] (i - 1) < Nat.genFrobenius ![a, b] s + j * c ∧
        Nat.genFrobenius ![a, b] s + j * c ≤ Nat.genFrobenius ![a, b] i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simpa using denumerant_pair_add_mul_eq_succ_iff ha hb hcop hdvd k s j

/-! ### 4. Shifted denumerant comparison and extremality -/

/-- **Shifted two-variable denumerant comparison**: for positive coprime `a, b`, `s, k : ℕ`,
and any `m : ℤ` with `Nat.genFrobenius ![a, b] s + k * a < m`, every downward shift by `j * a`
(`j : ℕ`) satisfies
`denumerant ![a, b] (g(a, b; s) + (k - j) * a) ≤ denumerant ![a, b] (m - j * a)`. -/
theorem denumerant_pair_sub_mul_ge {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (s k : ℕ) {m : ℤ}
    (hm : Nat.genFrobenius ![a, b] s + (k : ℤ) * a < m) (j : ℕ) :
    Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + ((k : ℤ) - j) * a) ≤
      Nat.denumerant ![a, b] (m - (j : ℤ) * a) := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have ha_pos : ∀ r : Fin 2, 0 < ![a, b] r := fun r ↦ by fin_cases r <;> assumption
  have hgcd : Finset.univ.gcd ![a, b] = 1 := by rw [univ_gcd_vecTwo, hcop.gcd_eq_one]
  induction j with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, zero_mul]
    rcases eq_or_ne (Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + (k : ℤ) * a)) 0
      with h0 | hne
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hlt := ((denumerant_pair_add_mul_eq_succ_iff ha hb hcop (Or.inl (dvd_refl a))
        l s k).mp hl).1
      have hlt_m : Nat.genFrobenius ![a, b] l < m := hlt.trans hm
      have hl_lt := Nat.lt_denumerant_of_genFrobenius_lt hcard ha_pos hgcd hlt_m
      omega
  | succ j ih =>
    by_contra hlt
    push Not at hlt
    let l : ℕ := Nat.denumerant ![a, b] (m - ((j + 1 : ℕ) : ℤ) * a)
    have hpos_lhs : 0 < Nat.denumerant ![a, b]
        (Nat.genFrobenius ![a, b] s + ((k : ℤ) - (j + 1 : ℕ)) * a) :=
      lt_of_le_of_lt (Nat.zero_le l) hlt
    have hlhs_nonneg : 0 ≤ Nat.genFrobenius ![a, b] s + ((k : ℤ) - (j + 1 : ℕ)) * a := by
      by_contra hneg
      push Not at hneg
      rw [Nat.denumerant_of_neg ![a, b] hneg] at hpos_lhs
      omega
    have hsub_pos : 0 < m - ((j + 1 : ℕ) : ℤ) * a := by
      have hstep : Nat.genFrobenius ![a, b] s + ((k : ℤ) - (j + 1 : ℕ)) * a <
          m - ((j + 1 : ℕ) : ℤ) * a := by
        push_cast; linarith
      linarith
    have hm_j_nonneg : 0 ≤ m - (j : ℤ) * a := by
      have haz : (0 : ℤ) < a := mod_cast ha
      have heq : m - (j : ℤ) * a = (m - ((j + 1 : ℕ) : ℤ) * a) + a := by push_cast; ring
      linarith
    have hstep_m := denumerant_pair_step_eq ha hb hm_j_nonneg
    have hrew_m : (m - (j : ℤ) * a) - a = m - ((j + 1 : ℕ) : ℤ) * a := by push_cast; ring
    rw [hrew_m] at hstep_m
    have hmono := denumerant_pair_add_mul_le_of_le ha hb (Or.inl (dvd_refl a))
      (Nat.genFrobenius ![a, b] s) (j₁ := (k : ℤ) - (j + 1 : ℕ)) (j₂ := (k : ℤ) - j)
      (by push_cast; omega)
    change Nat.denumerant ![a, b]
        (Nat.genFrobenius ![a, b] s + ((k : ℤ) - (j + 1 : ℕ)) * a) ≤
      Nat.denumerant ![a, b] (Nat.genFrobenius ![a, b] s + ((k : ℤ) - j) * a) at hmono
    by_cases hdiv : (b : ℤ) ∣ m - (j : ℤ) * a
    · rw [ite_eq_left hdiv] at hstep_m
      have heq_l1 : Nat.denumerant ![a, b]
          (Nat.genFrobenius ![a, b] s + ((k : ℤ) - (j + 1 : ℕ)) * a) = l + 1 := by
        change l < _ at hlt
        omega
      have hlt_l := ((denumerant_pair_add_mul_eq_succ_iff ha hb hcop (Or.inl (dvd_refl a))
        l s ((k : ℤ) - (j + 1 : ℕ))).mp heq_l1).1
      have hlt_m_sub : Nat.genFrobenius ![a, b] l < m - ((j + 1 : ℕ) : ℤ) * a := by
        push_cast at hlt_l ⊢; linarith
      have hl_lt := Nat.lt_denumerant_of_genFrobenius_lt hcard ha_pos hgcd hlt_m_sub
      change l < l at hl_lt
      exact absurd hl_lt (lt_irrefl l)
    · rw [ite_eq_right hdiv] at hstep_m
      change l < _ at hlt
      omega

/-- **Three-variable strict denumerant monotonicity above `g(a, b; xs) + y * a₁`**: if
`a₁, a, b` are positive with `Nat.Coprime a b` and `a ∣ a₁`, then every integer
`m > Nat.genFrobenius ![a, b] xs + y * a₁` has strictly larger 3-variable denumerant
`Nat.denumerant ![a₁, a, b] m` than `Nat.genFrobenius ![a, b] xs + y * a₁`. -/
theorem denumerant_vecThree_gt_of_gt {a₁ a b : ℕ}
    (ha₁ : 0 < a₁) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hdvd : a ∣ a₁) (xs y : ℕ) {m : ℤ}
    (hm : Nat.genFrobenius ![a, b] xs + (y : ℤ) * a₁ < m) :
    Nat.denumerant ![a₁, a, b] (Nat.genFrobenius ![a, b] xs + (y : ℤ) * a₁) <
      Nat.denumerant ![a₁, a, b] m := by
  let N : ℤ := Nat.genFrobenius ![a, b] xs + (y : ℤ) * a₁
  have hcard2 : 2 ≤ Fintype.card (Fin 2) := by simp
  have hab_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  have hgcd2 : Finset.univ.gcd ![a, b] = 1 := by rw [univ_gcd_vecTwo, hcop.gcd_eq_one]
  have hg_ge : -1 ≤ Nat.genFrobenius ![a, b] xs :=
    Nat.neg_one_le_genFrobenius hcard2 hab_pos hgcd2 xs
  have hm_sub : 0 ≤ m - (y : ℤ) * a₁ := by linarith
  have hy_nonneg : (0 : ℤ) ≤ (y : ℤ) * a₁ := by positivity
  have hm0 : 0 ≤ m := by linarith
  have hy_le_div : y ≤ m.toNat / a₁ :=
    (Nat.le_div_iff_mul_le ha₁).mpr
      (Nat.cast_le.mp (by rw [Int.toNat_of_nonneg hm0]; push_cast; linarith))
  have hy_mem : y ∈ Finset.Iic (m.toNat / a₁) := Finset.mem_Iic.mpr hy_le_div
  have hlt_g : Nat.genFrobenius ![a, b] xs < m - (y : ℤ) * a₁ := by linarith
  have hlt_xs := Nat.lt_denumerant_of_genFrobenius_lt hcard2 hab_pos hgcd2 hlt_g
  have hpos_y : 0 < Nat.denumerant ![a, b] (m - (y : ℤ) * a₁) :=
    lt_of_le_of_lt (Nat.zero_le xs) hlt_xs
  change Nat.denumerant ![a₁, a, b] N < Nat.denumerant ![a₁, a, b] m
  rcases lt_or_ge N 0 with hN_neg | hN_nonneg
  · rw [Nat.denumerant_of_neg ![a₁, a, b] hN_neg, denumerant_vecThree_eq_sum ha₁ ha hb hm0]
    exact lt_of_lt_of_le hpos_y
      (Finset.single_le_sum (f := fun j : ℕ ↦ Nat.denumerant ![a, b] (m - (j : ℤ) * a₁))
        (fun _ _ ↦ Nat.zero_le _) hy_mem)
  · rw [denumerant_vecThree_eq_sum ha₁ ha hb hN_nonneg, denumerant_vecThree_eq_sum ha₁ ha hb hm0]
    have hsub : Finset.Iic (N.toNat / a₁) ⊆ Finset.Iic (m.toNat / a₁) := by
      intro j hj
      rw [Finset.mem_Iic] at hj ⊢
      have hNm : N.toNat ≤ m.toNat := by omega
      exact hj.trans (Nat.div_le_div_right hNm)
    obtain ⟨q, hq⟩ := hdvd
    have hterm : ∀ j : ℕ,
        Nat.denumerant ![a, b] (N - (j : ℤ) * a₁) ≤
          Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) := fun j ↦ by
      have hm' : Nat.genFrobenius ![a, b] xs + ((y * q : ℕ) : ℤ) * a < m := by
        have hyq : ((y * q : ℕ) : ℤ) * a = (y : ℤ) * a₁ := by
          rw [hq]; push_cast; ring
        rw [hyq]; exact hm
      have hge := denumerant_pair_sub_mul_ge ha hb hcop xs (y * q) hm' (j * q)
      have hN_eq : Nat.genFrobenius ![a, b] xs + (((y * q : ℕ) : ℤ) - (j * q : ℕ)) * a =
          N - (j : ℤ) * a₁ := by
        dsimp only [N]; rw [hq]; push_cast; ring
      have hm_eq : m - ((j * q : ℕ) : ℤ) * a = m - (j : ℤ) * a₁ := by
        rw [hq]; push_cast; ring
      rwa [hN_eq, hm_eq] at hge
    by_cases hyN : y ≤ N.toNat / a₁
    · have hy_memN : y ∈ Finset.Iic (N.toNat / a₁) := Finset.mem_Iic.mpr hyN
      have hy_lt : Nat.denumerant ![a, b] (N - (y : ℤ) * a₁) <
          Nat.denumerant ![a, b] (m - (y : ℤ) * a₁) := by
        have hNy : N - (y : ℤ) * a₁ = Nat.genFrobenius ![a, b] xs := by
          dsimp only [N]; ring
        rw [hNy, Nat.denumerant_pair_genFrobenius ha hb hcop xs]
        exact hlt_xs
      calc
        ∑ j ∈ Finset.Iic (N.toNat / a₁), Nat.denumerant ![a, b] (N - (j : ℤ) * a₁)
          < ∑ j ∈ Finset.Iic (N.toNat / a₁), Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) :=
            Finset.sum_lt_sum (fun j _ ↦ hterm j) ⟨y, hy_memN, hy_lt⟩
        _ ≤ ∑ j ∈ Finset.Iic (m.toNat / a₁), Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    · have hy_not_mem : y ∉ Finset.Iic (N.toNat / a₁) := by
        rw [Finset.mem_Iic]; exact hyN
      calc
        ∑ j ∈ Finset.Iic (N.toNat / a₁), Nat.denumerant ![a, b] (N - (j : ℤ) * a₁)
          ≤ ∑ j ∈ Finset.Iic (N.toNat / a₁), Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ < Nat.denumerant ![a, b] (m - (y : ℤ) * a₁) +
              ∑ j ∈ Finset.Iic (N.toNat / a₁), Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) :=
            Nat.lt_add_of_pos_left hpos_y
        _ = ∑ j ∈ insert y (Finset.Iic (N.toNat / a₁)),
              Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) :=
            (Finset.sum_insert (f := fun j : ℕ ↦ Nat.denumerant ![a, b] (m - (j : ℤ) * a₁))
              hy_not_mem).symm
        _ ≤ ∑ j ∈ Finset.Iic (m.toNat / a₁), Nat.denumerant ![a, b] (m - (j : ℤ) * a₁) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hy_mem hsub)
              (fun _ _ _ ↦ Nat.zero_le _)

/-- **Three-variable generalized Frobenius identification from exact denumerant count**: under
`0 < a₁, a, b`, `Nat.Coprime a b`, and `a ∣ a₁`, if
`Nat.denumerant ![a₁, a, b] (g(a, b; xs) + y * a₁) = s`, then
`Nat.genFrobenius ![a₁, a, b] s = g(a, b; xs) + y * a₁`. -/
theorem genFrobenius_vecThree_eq_of_denumerant_eq {a₁ a b : ℕ}
    (ha₁ : 0 < a₁) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hdvd : a ∣ a₁) (xs y s : ℕ)
    (hs : Nat.denumerant ![a₁, a, b] (Nat.genFrobenius ![a, b] xs + (y : ℤ) * a₁) = s) :
    Nat.genFrobenius ![a₁, a, b] s = Nat.genFrobenius ![a, b] xs + (y : ℤ) * a₁ := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by simp
  have ha_pos : ∀ i : Fin 3, 0 < ![a₁, a, b] i := fun i ↦ by fin_cases i <;> assumption
  have hgcd : Finset.univ.gcd ![a₁, a, b] = 1 := by
    rw [univ_gcd_vecThree, hcop.gcd_eq_one, Nat.gcd_one_right]
  rw [Nat.genFrobenius_eq_iff hcard ha_pos hgcd]
  refine ⟨hs.le, fun m hm ↦ ?_⟩
  rw [← hs]
  exact denumerant_vecThree_gt_of_gt ha₁ ha hb hcop hdvd xs y hm

end Papers.arxiv_2501_08602
