module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_03927.FSeriesBase

/-!
# Basic 3-Dissection Identities for $f_1^2 / f_2$, $f_2^2 / f_1$, $f_1 f_2$, and $f_1^3$

This module derives the four foundational 3-dissections from Section 1 of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`) via
Ramanujan's $\varphi(-q)$, $\psi(q)$, and the Jacobi triple product.

## Main declarations

* `Papers.arxiv_2508_03927.fSeries_one_sq_mul_invFSeries_two`: 3-dissection of $f_1^2 / f_2$.
* `Papers.arxiv_2508_03927.fSeries_two_sq_mul_invFSeries_one`: 3-dissection of $f_2^2 / f_1$.
* `Papers.arxiv_2508_03927.fSeries_one_mul_fSeries_two`: 3-dissection of $f_1 f_2$.
* `Papers.arxiv_2508_03927.fSeries_one_cube_dissect_three`: 3-dissection of $f_1^3$.

## Source correspondence

Corresponds to Section 1 (lines 208–221) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* `\eqref{f12/f2}` (line 210): `fSeries_one_sq_mul_invFSeries_two`.
* `\eqref{f22/f1_d}` (line 211): `fSeries_two_sq_mul_invFSeries_one`.
* `\eqref{f1f2}` (line 213): `fSeries_one_mul_fSeries_two`.
* `\eqref{f13d}` (line 214): `fSeries_one_cube_dissect_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

private def equivFin3ProdInt : Fin 3 × ℤ ≃ ℤ where
  toFun p := 3 * p.2 + (p.1 : ℤ)
  invFun k := (⟨(k % 3).toNat, by omega⟩, k / 3)
  left_inv p := by
    rcases p with ⟨r, m⟩
    have hr : (r : ℤ) < 3 := by exact_mod_cast r.isLt
    have hr0 : 0 ≤ (r : ℤ) := Int.natCast_nonneg _
    ext
    · simp only
      omega
    · dsimp only
      omega
  right_inv k := by
    dsimp only
    omega

private def equivFin3ProdNat : Fin 3 × ℕ ≃ ℕ where
  toFun p := 3 * p.2 + p.1
  invFun n := (⟨n % 3, Nat.mod_lt n (by decide)⟩, n / 3)
  left_inv p := by
    rcases p with ⟨r, m⟩
    ext
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    · simp only [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt r.isLt, add_zero]
  right_inv n := Nat.div_add_mod n 3

private def equivIntNegSubOne : ℤ ≃ ℤ where
  toFun m := -m - 1
  invFun m := -m - 1
  left_inv m := by dsimp only; omega
  right_inv m := by dsimp only; omega

private def equivIntSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  left_inv k := by cases k <;> rfl
  right_inv x := by cases x <;> rfl

private lemma tsum_split_three_int {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [CompleteSpace R] [T2Space R] {f : ℤ → R⟦X⟧} (hf : Summable f) :
    (∑' k : ℤ, f k) =
      (∑' m : ℤ, f (3 * m)) + (∑' m : ℤ, f (3 * m + 1)) + (∑' m : ℤ, f (3 * m + 2)) := by
  have hcomp : Summable (f ∘ equivFin3ProdInt) := equivFin3ProdInt.summable_iff.mpr hf
  have hrow : ∀ r : Fin 3, Summable (fun m : ℤ ↦ f (equivFin3ProdInt (r, m))) := fun r ↦
    hf.comp_injective fun a b hab ↦ by dsimp [equivFin3ProdInt] at hab; omega
  rw [← equivFin3ProdInt.tsum_eq f]
  change (∑' p : Fin 3 × ℤ, (f ∘ equivFin3ProdInt) p) = _
  rw [hcomp.tsum_prod' hrow, tsum_fintype, Fin.sum_univ_three]
  dsimp only [Function.comp_def, equivFin3ProdInt, Equiv.coe_fn_mk]
  congr 1
  congr 1
  exact tsum_congr fun m ↦ by simp

private lemma tsum_split_three_nat {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [CompleteSpace R] [T2Space R] {f : ℕ → R⟦X⟧} (hf : Summable f) :
    (∑' n : ℕ, f n) =
      (∑' m : ℕ, f (3 * m)) + (∑' m : ℕ, f (3 * m + 1)) + (∑' m : ℕ, f (3 * m + 2)) := by
  have hcomp : Summable (f ∘ equivFin3ProdNat) := equivFin3ProdNat.summable_iff.mpr hf
  have hrow : ∀ r : Fin 3, Summable (fun m : ℕ ↦ f (equivFin3ProdNat (r, m))) := fun r ↦
    hf.comp_injective fun a b hab ↦ by dsimp [equivFin3ProdNat] at hab; omega
  rw [← equivFin3ProdNat.tsum_eq f]
  change (∑' p : Fin 3 × ℕ, (f ∘ equivFin3ProdNat) p) = _
  rw [hcomp.tsum_prod' hrow, tsum_fintype, Fin.sum_univ_three]
  rfl

private lemma tsum_int_eq_add_negSucc {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] {f : ℤ → R⟦X⟧} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (Int.negSucc n)) := by
  have h1 : Summable ((f ∘ equivIntSumNat.symm) ∘ Sum.inl) :=
    hf.comp_injective fun a b hab ↦ Int.ofNat.inj hab
  have h2 : Summable ((f ∘ equivIntSumNat.symm) ∘ Sum.inr) :=
    hf.comp_injective fun a b hab ↦ Int.negSucc.inj hab
  rw [← equivIntSumNat.symm.tsum_eq f]
  exact h1.tsum_sum h2

private lemma negOnePow_three_mul (m : ℤ) : (3 * m).negOnePow = m.negOnePow := by
  rw [Int.negOnePow_eq_iff]
  exact ⟨m, by ring⟩

private lemma negOnePow_three_mul_add_one (m : ℤ) :
    (3 * m + 1).negOnePow = -m.negOnePow := by
  rw [Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, neg_inj]
  exact negOnePow_three_mul m

private lemma jacobiTerm_neg_five_neg (m : ℤ) :
    jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m =
      m.negOnePow • (PowerSeries.X : ℤ⟦X⟧) ^ (3 * m ^ 2 + 2 * m).toNat := by
  rw [jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  congr 1
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have hnat : (3 : ℤ) * (n : ℤ) ^ 2 + 2 * (n : ℤ) = ((3 * n ^ 2 + 2 * n : ℕ) : ℤ) := by
      push_cast; ring
    rw [hnat, Int.toNat_natCast]
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 5, h1, h2]
    rcases n with _ | n' <;> simp; ring
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
    have hnat : (3 : ℤ) * (Int.negSucc n) ^ 2 + 2 * Int.negSucc n =
        ((3 * (n + 1) ^ 2 - 2 * (n + 1) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]
      have hge : 2 * (n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
      zify [hge]
      ring
    rw [hnat, Int.toNat_natCast]
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 5, h1, h2]
    have hge : 2 * (n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
    zify [hge]
    ring

private lemma jacobiTerm_X_sq_X (m : ℤ) :
    jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m =
      (PowerSeries.X : ℤ⟦X⟧) ^ (match m with
        | Int.ofNat n => n * (3 * n + 1) / 2
        | Int.negSucc n => (n + 1) * (3 * n + 2) / 2) := by
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have h3 := Nat.mul_div_cancel' (even_iff_two_dvd.mp
      (show Even (n * (3 * n + 1)) from by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact ⟨k * (3 * (2 * k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩))
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 2, h1, h2, h3]
    rcases n with _ | n' <;> simp; ring
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
    have h3 := Nat.mul_div_cancel' (even_iff_two_dvd.mp
      (show Even ((n + 1) * (3 * n + 2)) from by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
        · exact ⟨(k + 1) * (3 * (2 * k + 1) + 2), by ring⟩))
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_add, mul_left_comm 2 2, h1, h2, h3]
    ring

private lemma fSeries_one_sq_mul_invFSeries_two_int :
    fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ =
      fSeries 9 ℤ ^ 2 * invFSeries 18 ℤ -
        2 * PowerSeries.X * fSeries 3 ℤ * fSeries 18 ℤ ^ 2 * invFSeries 6 ℤ * invFSeries 9 ℤ := by
  let : UniformSpace ℤ := ⊥
  have : DiscreteUniformity ℤ := ⟨rfl⟩
  have hphi : fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ =
      PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) := by
    have hm : PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) * fSeries 2 ℤ =
        fSeries 1 ℤ ^ 2 := by
      have ht := PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)
      rw [PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, fSeries_def 2, fSeries_one]
      calc (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) ^ 2 *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)
          = ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
              PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) ^ 2 := by ring
        _ = PowerSeries.pentagonalSeries ℤ ^ 2 := by rw [ht]
    calc fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ
        = PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) *
            (fSeries 2 ℤ * invFSeries 2 ℤ) := by rw [← hm]; ring
      _ = PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) := by
          rw [fSeries_mul_invFSeries, mul_one]
  have hexp9 : fSeries 9 ℤ ^ 2 * invFSeries 18 ℤ =
      PowerSeries.expand 9 (NeZero.ne 9)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) := by
    have h9 := congrArg (PowerSeries.expand 9 (NeZero.ne 9)) hphi
    rw [map_mul, map_pow, expand_fSeries, expand_invFSeries] at h9
    simpa only [Nat.reduceMul] using h9
  let g : ℤ → ℤ⟦X⟧ := fun k ↦ k.negOnePow • (PowerSeries.X : ℤ⟦X⟧) ^ k.natAbs ^ 2
  have hg_sum : HasSum g (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) :=
    PowerSeries.hasSum_rescale_neg_one_ramanujanPhi
  have hg_summ : Summable g := hg_sum.summable
  have hsplit : PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) =
      (∑' m : ℤ, g (3 * m)) + (∑' m : ℤ, g (3 * m + 1)) + (∑' m : ℤ, g (3 * m + 2)) := by
    rw [← hg_sum.tsum_eq]
    exact tsum_split_three_int hg_summ
  have hr0 : (∑' m : ℤ, g (3 * m)) = fSeries 9 ℤ ^ 2 * invFSeries 18 ℤ := by
    rw [hexp9, ← hg_sum.tsum_eq, PowerSeries.expand_tsum hg_summ 9 (NeZero.ne 9)]
    refine tsum_congr fun m ↦ ?_
    have hnat : (3 * m).natAbs ^ 2 = 9 * m.natAbs ^ 2 := by
      rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by rfl]; ring
    simp only [g, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_pow,
      PowerSeries.expand_X, ← pow_mul, negOnePow_three_mul, hnat]
  have hr21 : (∑' m : ℤ, g (3 * m + 2)) = ∑' m : ℤ, g (3 * m + 1) := by
    rw [← equivIntNegSubOne.tsum_eq (fun m ↦ g (3 * m + 2))]
    refine tsum_congr fun m ↦ ?_
    dsimp only [equivIntNegSubOne, Equiv.coe_fn_mk, g]
    have heq : 3 * (-m - 1) + 2 = -(3 * m + 1) := by ring
    rw [heq, Int.negOnePow_neg, Int.natAbs_neg]
  have ha0 : PowerSeries.constantCoeff (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) = 0 := by simp
  have hb0 : PowerSeries.constantCoeff (-PowerSeries.X : ℤ⟦X⟧) = 0 := by simp
  have hr1 : (∑' m : ℤ, g (3 * m + 1)) =
      -(PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
        (∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m)) := by
    have hj_summ : Summable (jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X)) :=
      PowerSeries.summable_jacobiTerm ha0 hb0
    have hj_summ_exp : Summable (fun m : ℤ ↦
        PowerSeries.expand 3 (NeZero.ne 3)
          (jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m)) :=
      (PowerSeries.hasSum_expand hj_summ.hasSum 3 (NeZero.ne 3)).summable
    rw [PowerSeries.expand_tsum hj_summ 3 (NeZero.ne 3), ← hj_summ_exp.tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    have hnat : (3 * m + 1).natAbs ^ 2 = 3 * (3 * m ^ 2 + 2 * m).toNat + 1 := by
      zify
      rw [sq_abs, Int.toNat_of_nonneg (by nlinarith : 0 ≤ 3 * m ^ 2 + 2 * m)]
      ring
    rw [jacobiTerm_neg_five_neg]
    simp only [g, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_pow,
      PowerSeries.expand_X, negOnePow_three_mul_add_one, Units.val_neg, Int.cast_neg]
    rw [← pow_mul, hnat, pow_succ']
    ring
  have hj_prod : (∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m) =
      fSeries 1 ℤ * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ * invFSeries 3 ℤ := by
    have htp := (PowerSeries.jacobi_triple_product ha0 hb0).symm
    have hprod_id :
        (∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m) *
          fSeries 2 ℤ * fSeries 3 ℤ = fSeries 1 ℤ * fSeries 6 ℤ ^ 2 := by
      have hab : (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) * (-PowerSeries.X) = PowerSeries.X ^ 6 := by ring
      have hp0 : (∏' n : ℕ, (1 - (PowerSeries.X ^ 6 : ℤ⟦X⟧) ^ (n + 1))) = fSeries 6 ℤ := by
        rw [fSeries_eq_tprod]
        exact tprod_congr fun n ↦ by rw [← pow_mul]
      have hp1 : (∏' n : ℕ, (1 + (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) * (PowerSeries.X ^ 6) ^ n)) =
          ∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 5)) :=
        tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_add, add_comm 5, ← sub_eq_add_neg]
      have hp2 : (∏' n : ℕ, (1 + (-PowerSeries.X : ℤ⟦X⟧) * (PowerSeries.X ^ 6) ^ n)) =
          ∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 1)) :=
        tprod_congr fun n ↦ by rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
      rw [hab, hp0, hp1, hp2] at htp
      have hsplit_odd : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) =
          (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 1))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 3))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 5))) := by
        have hs := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
          (g := fun i : ℕ ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * i + 1)) fun d ↦
            ⟨d + 1, fun i hi ↦ by
              rw [sub_sub_cancel_left]
              exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) (by omega))⟩
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs
        rw [hs]
        congr 1
        · congr 1
          · exact tprod_congr fun n ↦ by congr 2; omega
          · exact tprod_congr fun n ↦ by congr 2; omega
        · exact tprod_congr fun n ↦ by congr 2; omega
      have hf3 : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 3))) * fSeries 6 ℤ =
          fSeries 3 ℤ := by
        have h3 := congrArg (PowerSeries.expand 3 (NeZero.ne 3))
          (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ))
        have hm_odd : Multipliable fun n : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1)) :=
          (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
            (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
              rw [sub_sub_cancel_left]
              exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧)
                (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega))).multipliable
        rw [map_mul, PowerSeries.expand_tprod hm_odd, ← fSeries_def 2, expand_fSeries,
          ← fSeries_one, expand_fSeries] at h3
        simpa only [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul, mul_one,
          show ∀ n : ℕ, 3 * (2 * n + 1) = 6 * n + 3 from fun n ↦ by omega] using h3
      have hf1 : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) * fSeries 2 ℤ =
          fSeries 1 ℤ := by
        rw [fSeries_def 2, fSeries_one, PowerSeries.tprod_one_sub_odd_mul_expand_two]
      calc (∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m) *
            fSeries 2 ℤ * fSeries 3 ℤ
          = (fSeries 6 ℤ * (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 5))) *
              (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 1)))) *
              fSeries 2 ℤ * ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * n + 3))) *
                fSeries 6 ℤ) := by rw [htp, hf3]
        _ = ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) * fSeries 2 ℤ) *
              fSeries 6 ℤ ^ 2 := by rw [hsplit_odd]; ring
        _ = fSeries 1 ℤ * fSeries 6 ℤ ^ 2 := by rw [hf1]
    calc (∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m)
        = (∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m) *
            (fSeries 2 ℤ * invFSeries 2 ℤ) * (fSeries 3 ℤ * invFSeries 3 ℤ) := by
          simp only [fSeries_mul_invFSeries, mul_one]
      _ = ((∑' m : ℤ, jacobiTerm (-(PowerSeries.X : ℤ⟦X⟧) ^ 5) (-PowerSeries.X) m) *
            fSeries 2 ℤ * fSeries 3 ℤ) * invFSeries 2 ℤ * invFSeries 3 ℤ := by ring
      _ = fSeries 1 ℤ * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ * invFSeries 3 ℤ := by rw [hprod_id]
  rw [hphi, hsplit, hr0, hr21, hr1, hj_prod]
  simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
  ring

private lemma fSeries_two_sq_mul_invFSeries_one_int :
    fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ =
      fSeries 6 ℤ * fSeries 9 ℤ ^ 2 * invFSeries 3 ℤ * invFSeries 18 ℤ +
        PowerSeries.X * fSeries 18 ℤ ^ 2 * invFSeries 9 ℤ := by
  let : UniformSpace ℤ := ⊥
  have : DiscreteUniformity ℤ := ⟨rfl⟩
  have hpsi : fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ = PowerSeries.ramanujanPsi ℤ := by
    have hm : fSeries 1 ℤ * PowerSeries.ramanujanPsi ℤ = fSeries 2 ℤ ^ 2 := by
      rw [fSeries_one, fSeries_def 2, PowerSeries.pentagonalSeries_mul_ramanujanPsi]
    calc fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ
        = PowerSeries.ramanujanPsi ℤ * (fSeries 1 ℤ * invFSeries 1 ℤ) := by rw [← hm]; ring
      _ = PowerSeries.ramanujanPsi ℤ := by rw [fSeries_mul_invFSeries, mul_one]
  have hexp9 : fSeries 18 ℤ ^ 2 * invFSeries 9 ℤ =
      PowerSeries.expand 9 (NeZero.ne 9) (PowerSeries.ramanujanPsi ℤ) := by
    have h9 := congrArg (PowerSeries.expand 9 (NeZero.ne 9)) hpsi
    rw [map_mul, map_pow, expand_fSeries, expand_invFSeries] at h9
    simpa only [Nat.reduceMul] using h9
  let g : ℕ → ℤ⟦X⟧ := fun k ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (k * (k + 1) / 2)
  have hg_sum : HasSum g (PowerSeries.ramanujanPsi ℤ) := PowerSeries.hasSum_ramanujanPsi
  have hg_summ : Summable g := hg_sum.summable
  have hsplit : PowerSeries.ramanujanPsi ℤ =
      (∑' m : ℕ, g (3 * m)) + (∑' m : ℕ, g (3 * m + 1)) + (∑' m : ℕ, g (3 * m + 2)) := by
    rw [← hg_sum.tsum_eq]
    exact tsum_split_three_nat hg_summ
  have hr1 : (∑' m : ℕ, g (3 * m + 1)) =
      PowerSeries.X * fSeries 18 ℤ ^ 2 * invFSeries 9 ℤ := by
    have hg_exp : Summable (fun m : ℕ ↦ PowerSeries.expand 9 (NeZero.ne 9) (g m)) :=
      (PowerSeries.hasSum_expand hg_sum 9 (NeZero.ne 9)).summable
    rw [mul_assoc, hexp9, ← hg_sum.tsum_eq, PowerSeries.expand_tsum hg_summ 9 (NeZero.ne 9),
      ← hg_exp.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [g, map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_succ']
    congr 1
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (3 * m + 1)))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [h1, Nat.mul_add 2, mul_left_comm 2 9, h2]
    ring
  have ha0 : PowerSeries.constantCoeff ((PowerSeries.X : ℤ⟦X⟧) ^ 2) = 0 := by simp
  have hb0 : PowerSeries.constantCoeff (PowerSeries.X : ℤ⟦X⟧) = 0 := by simp
  have hj_summ : Summable (jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X) :=
    PowerSeries.summable_jacobiTerm ha0 hb0
  have hr02 : (∑' m : ℕ, g (3 * m)) + (∑' m : ℕ, g (3 * m + 2)) =
      PowerSeries.expand 3 (NeZero.ne 3)
        (∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m) := by
    have hj_exp_summ : Summable (fun m : ℤ ↦
        PowerSeries.expand 3 (NeZero.ne 3)
          (jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m)) :=
      (PowerSeries.hasSum_expand hj_summ.hasSum 3 (NeZero.ne 3)).summable
    rw [PowerSeries.expand_tsum hj_summ 3 (NeZero.ne 3), tsum_int_eq_add_negSucc hj_exp_summ]
    congr 1
    · refine tsum_congr fun m ↦ ?_
      rw [jacobiTerm_X_sq_X, map_pow, PowerSeries.expand_X, ← pow_mul]
      dsimp only [g]
      congr 1
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (3 * m)))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp
        (show Even (m * (3 * m + 1)) from by
          rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
          · exact ⟨k * (3 * (2 * k) + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩))
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [mul_left_comm 2 3, h1, h2]
      ring
    · refine tsum_congr fun m ↦ ?_
      rw [jacobiTerm_X_sq_X, map_pow, PowerSeries.expand_X, ← pow_mul]
      dsimp only [g]
      congr 1
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (3 * m + 2)))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp
        (show Even ((m + 1) * (3 * m + 2)) from by
          rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
          · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩
          · exact ⟨(k + 1) * (3 * (2 * k + 1) + 2), by ring⟩))
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      rw [mul_left_comm 2 3, h1, h2]
      ring
  have hj_prod : (∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m) =
      fSeries 2 ℤ * fSeries 3 ℤ ^ 2 * invFSeries 1 ℤ * invFSeries 6 ℤ := by
    have htp := (PowerSeries.jacobi_triple_product ha0 hb0).symm
    have hprod_id :
        (∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m) *
          fSeries 1 ℤ * fSeries 6 ℤ = fSeries 2 ℤ * fSeries 3 ℤ ^ 2 := by
      have hab : (PowerSeries.X : ℤ⟦X⟧) ^ 2 * PowerSeries.X = PowerSeries.X ^ 3 := by ring
      have hp0 : (∏' n : ℕ, (1 - (PowerSeries.X ^ 3 : ℤ⟦X⟧) ^ (n + 1))) = fSeries 3 ℤ := by
        rw [fSeries_eq_tprod]
        exact tprod_congr fun n ↦ by rw [← pow_mul]
      have hp1 : (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2 * (PowerSeries.X ^ 3) ^ n)) =
          ∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * n + 2)) :=
        tprod_congr fun n ↦ by rw [← pow_mul, ← pow_add, add_comm 2]
      have hp2 : (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) * (PowerSeries.X ^ 3) ^ n)) =
          ∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * n + 1)) :=
        tprod_congr fun n ↦ by rw [← pow_mul, ← pow_succ']
      rw [hab, hp0, hp1, hp2] at htp
      have hsplit_add : (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) =
          (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * n + 1))) *
            (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * n + 2))) *
            (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (n + 1)))) := by
        have hs := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
          (g := fun i : ℕ ↦ 1 + (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) fun d ↦
            ⟨d + 1, fun i hi ↦ by
              rw [add_sub_cancel_left]
              exact pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) (by omega)⟩
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hs
        rw [hs]
        rfl
      have hf6 : (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (n + 1)))) * fSeries 3 ℤ =
          fSeries 6 ℤ := by
        have h3 := congrArg (PowerSeries.expand 3 (NeZero.ne 3))
          (PowerSeries.tprod_one_add_succ_mul_pentagonalSeries (R := ℤ))
        have hm_add : Multipliable fun n : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1)) :=
          (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
            (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
              rw [add_sub_cancel_left]
              exact pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧)
                (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega)).multipliable
        rw [map_mul, PowerSeries.expand_tprod hm_add, ← fSeries_def 2, ← fSeries_one,
          expand_fSeries, expand_fSeries] at h3
        simpa only [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul, mul_one,
          Nat.reduceMul] using h3
      have hf2 : (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) * fSeries 1 ℤ =
          fSeries 2 ℤ := by
        rw [fSeries_one, fSeries_def 2, PowerSeries.tprod_one_add_succ_mul_pentagonalSeries]
      calc (∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m) *
            fSeries 1 ℤ * fSeries 6 ℤ
          = (fSeries 3 ℤ * (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * n + 2))) *
              (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * n + 1)))) *
              fSeries 1 ℤ * ((∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * (n + 1)))) *
                fSeries 3 ℤ) := by rw [htp, hf6]
        _ = ((∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) * fSeries 1 ℤ) *
              fSeries 3 ℤ ^ 2 := by rw [hsplit_add]; ring
        _ = fSeries 2 ℤ * fSeries 3 ℤ ^ 2 := by rw [hf2]
    calc (∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m)
        = (∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m) *
            (fSeries 1 ℤ * invFSeries 1 ℤ) * (fSeries 6 ℤ * invFSeries 6 ℤ) := by
          simp only [fSeries_mul_invFSeries, mul_one]
      _ = ((∑' m : ℤ, jacobiTerm ((PowerSeries.X : ℤ⟦X⟧) ^ 2) PowerSeries.X m) *
            fSeries 1 ℤ * fSeries 6 ℤ) * invFSeries 1 ℤ * invFSeries 6 ℤ := by ring
      _ = fSeries 2 ℤ * fSeries 3 ℤ ^ 2 * invFSeries 1 ℤ * invFSeries 6 ℤ := by rw [hprod_id]
  rw [hpsi, hsplit]
  calc (∑' m : ℕ, g (3 * m)) + (∑' m : ℕ, g (3 * m + 1)) + (∑' m : ℕ, g (3 * m + 2))
      = ((∑' m : ℕ, g (3 * m)) + (∑' m : ℕ, g (3 * m + 2))) + (∑' m : ℕ, g (3 * m + 1)) := by ring
    _ = PowerSeries.expand 3 (NeZero.ne 3)
          (fSeries 2 ℤ * fSeries 3 ℤ ^ 2 * invFSeries 1 ℤ * invFSeries 6 ℤ) +
          PowerSeries.X * fSeries 18 ℤ ^ 2 * invFSeries 9 ℤ := by rw [hr02, hj_prod, hr1]
    _ = fSeries 6 ℤ * fSeries 9 ℤ ^ 2 * invFSeries 3 ℤ * invFSeries 18 ℤ +
          PowerSeries.X * fSeries 18 ℤ ^ 2 * invFSeries 9 ℤ := by
        simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]

/-- **3-dissection of $f_1^2 / f_2$**: over any commutative ring `R`,
$f_1^2 / f_2 = f_9^2 / f_{18} - 2 X f_3 f_{18}^2 / (f_6 f_9)$. -/
theorem fSeries_one_sq_mul_invFSeries_two (R : Type*) [CommRing R] :
    fSeries 1 R ^ 2 * invFSeries 2 R =
      fSeries 9 R ^ 2 * invFSeries 18 R -
        2 * PowerSeries.X * fSeries 3 R * fSeries 18 R ^ 2 * invFSeries 6 R * invFSeries 9 R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_one_sq_mul_invFSeries_two_int
  simpa only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries,
    map_invFSeries] using h

/-- **3-dissection of $f_2^2 / f_1$**: over any commutative ring `R`,
$f_2^2 / f_1 = f_6 f_9^2 / (f_3 f_{18}) + X f_{18}^2 / f_9$. -/
theorem fSeries_two_sq_mul_invFSeries_one (R : Type*) [CommRing R] :
    fSeries 2 R ^ 2 * invFSeries 1 R =
      fSeries 6 R * fSeries 9 R ^ 2 * invFSeries 3 R * invFSeries 18 R +
        PowerSeries.X * fSeries 18 R ^ 2 * invFSeries 9 R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_two_sq_mul_invFSeries_one_int
  simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_fSeries, map_invFSeries] using h

/-- **3-dissection of $f_1 f_2$**: over any commutative ring `R`,
$f_1 f_2 = f_6 f_9^4 / (f_3 f_{18}^2) - X f_9 f_{18} - 2 X^2 f_3 f_{18}^4 / (f_6 f_9^2)$. -/
theorem fSeries_one_mul_fSeries_two (R : Type*) [CommRing R] :
    fSeries 1 R * fSeries 2 R =
      fSeries 6 R * fSeries 9 R ^ 4 * invFSeries 3 R * invFSeries 18 R ^ 2 -
        PowerSeries.X * fSeries 9 R * fSeries 18 R -
        2 * PowerSeries.X ^ 2 * fSeries 3 R * fSeries 18 R ^ 4 *
          invFSeries 6 R * invFSeries 9 R ^ 2 := by
  have hprod : fSeries 1 R * fSeries 2 R =
      (fSeries 1 R ^ 2 * invFSeries 2 R) * (fSeries 2 R ^ 2 * invFSeries 1 R) := by
    calc fSeries 1 R * fSeries 2 R
        = (fSeries 1 R * fSeries 2 R) *
            (fSeries 1 R * invFSeries 1 R) * (fSeries 2 R * invFSeries 2 R) := by
          simp only [fSeries_mul_invFSeries, mul_one]
      _ = _ := by ring
  rw [hprod, fSeries_one_sq_mul_invFSeries_two R, fSeries_two_sq_mul_invFSeries_one R]
  set f3 := fSeries 3 R; set i3 := invFSeries 3 R
  set f6 := fSeries 6 R; set i6 := invFSeries 6 R
  set f9 := fSeries 9 R; set i9 := invFSeries 9 R
  set f18 := fSeries 18 R; set i18 := invFSeries 18 R
  have hi3 : f3 * i3 = 1 := fSeries_mul_invFSeries 3 R
  have hi6 : f6 * i6 = 1 := fSeries_mul_invFSeries 6 R
  have hi9 : f9 * i9 = 1 := fSeries_mul_invFSeries 9 R
  have hi18 : f18 * i18 = 1 := fSeries_mul_invFSeries 18 R
  calc (f9 ^ 2 * i18 - 2 * PowerSeries.X * f3 * f18 ^ 2 * i6 * i9) *
        (f6 * f9 ^ 2 * i3 * i18 + PowerSeries.X * f18 ^ 2 * i9)
      = f6 * f9 ^ 4 * i3 * i18 ^ 2 +
          PowerSeries.X * f9 * f18 * (f9 * i9) * (f18 * i18) -
          2 * PowerSeries.X * f9 * f18 * (f3 * i3) * (f6 * i6) * (f9 * i9) * (f18 * i18) -
          2 * PowerSeries.X ^ 2 * f3 * f18 ^ 4 * i6 * i9 ^ 2 := by ring
    _ = f6 * f9 ^ 4 * i3 * i18 ^ 2 - PowerSeries.X * f9 * f18 -
          2 * PowerSeries.X ^ 2 * f3 * f18 ^ 4 * i6 * i9 ^ 2 := by
        rw [hi3, hi6, hi9, hi18]; ring

/-- **3-dissection of $f_1^3$**: over any commutative ring `R`,
$f_1^3 = f_6 f_9^6 / (f_3 f_{18}^3) - 3 X f_9^3 + 4 X^3 f_3^2 f_{18}^6 / (f_6^2 f_9^3)$. -/
theorem fSeries_one_cube_dissect_three (R : Type*) [CommRing R] :
    fSeries 1 R ^ 3 =
      fSeries 6 R * fSeries 9 R ^ 6 * invFSeries 3 R * invFSeries 18 R ^ 3 -
        3 * PowerSeries.X * fSeries 9 R ^ 3 +
        4 * PowerSeries.X ^ 3 * fSeries 3 R ^ 2 * fSeries 18 R ^ 6 *
          invFSeries 6 R ^ 2 * invFSeries 9 R ^ 3 := by
  have hprod : fSeries 1 R ^ 3 =
      (fSeries 1 R ^ 2 * invFSeries 2 R) * (fSeries 1 R * fSeries 2 R) := by
    calc fSeries 1 R ^ 3
        = fSeries 1 R ^ 3 * (fSeries 2 R * invFSeries 2 R) := by
          rw [fSeries_mul_invFSeries, mul_one]
      _ = _ := by ring
  rw [hprod, fSeries_one_sq_mul_invFSeries_two R, fSeries_one_mul_fSeries_two R]
  set f3 := fSeries 3 R; set i3 := invFSeries 3 R
  set f6 := fSeries 6 R; set i6 := invFSeries 6 R
  set f9 := fSeries 9 R; set i9 := invFSeries 9 R
  set f18 := fSeries 18 R; set i18 := invFSeries 18 R
  have hi3 : f3 * i3 = 1 := fSeries_mul_invFSeries 3 R
  have hi6 : f6 * i6 = 1 := fSeries_mul_invFSeries 6 R
  have hi9 : f9 * i9 = 1 := fSeries_mul_invFSeries 9 R
  have hi18 : f18 * i18 = 1 := fSeries_mul_invFSeries 18 R
  calc (f9 ^ 2 * i18 - 2 * PowerSeries.X * f3 * f18 ^ 2 * i6 * i9) *
        (f6 * f9 ^ 4 * i3 * i18 ^ 2 - PowerSeries.X * f9 * f18 -
          2 * PowerSeries.X ^ 2 * f3 * f18 ^ 4 * i6 * i9 ^ 2)
      = f6 * f9 ^ 6 * i3 * i18 ^ 3 -
          PowerSeries.X * f9 ^ 3 * (f18 * i18) -
          2 * PowerSeries.X * f9 ^ 3 * (f3 * i3) * (f6 * i6) * (f9 * i9) * (f18 * i18) ^ 2 -
          2 * PowerSeries.X ^ 2 * f3 * f18 ^ 3 * i6 * (f18 * i18) * (f9 * i9) ^ 2 +
          2 * PowerSeries.X ^ 2 * f3 * f18 ^ 3 * i6 * (f9 * i9) +
          4 * PowerSeries.X ^ 3 * f3 ^ 2 * f18 ^ 6 * i6 ^ 2 * i9 ^ 3 := by ring
    _ = f6 * f9 ^ 6 * i3 * i18 ^ 3 - 3 * PowerSeries.X * f9 ^ 3 +
          4 * PowerSeries.X ^ 3 * f3 ^ 2 * f18 ^ 6 * i6 ^ 2 * i9 ^ 3 := by
        rw [hi3, hi6, hi9, hi18]; ring

end Papers.arxiv_2508_03927
