module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.QRealSeries

import Mathlib.Tactic.LinearCombination

/-!
# $q$-Real Numbers: Valuation Orders, Leading Coefficients, and Integer-Part Recovery

Determines the exact `orderTop`, `order`, and `leadingCoeff` of `[x]_q` for every irrational
`x : ℝ` across the three cases `1 ≤ x`, `0 < x < 1`, and `x < 0` (paper lines 1121–1128),
proves nonvanishing of `[x]_q` and `(q - 1) [x]_q + 1`, and defines integer-part recovery
`coeffFloor` with `coeffFloor (qReal x) = ⌊x⌋`.

## Main declarations

* `coeff_toLaurentSeries_qIntLaurent_nat`, `coeff_toLaurentSeries_qIntLaurent_neg`.
* `orderTop_qReal_of_one_le`, `orderTop_qReal_of_mem_Ioo`, `orderTop_qReal_of_neg`.
* `qReal_ne_zero`, `sub_one_mul_qReal_add_one_eq`, `sub_one_mul_qReal_add_one_ne_zero`.
* `coeffFloor`, `coeffFloor_def`, `coeffFloor_qReal`.

## Source correspondence

* Section 4.1 (lines 1267–1287) and Section 4.2 (lines 1356–1380) of `arXiv:2503.02122v2`
  (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Filter Topology HahnSeries
open scoped LaurentSeries OnePoint Polynomial LaurentPolynomial RatFunc

private lemma coeff_single_one_mul {R : Type*} [NonAssocSemiring R] (a b : ℤ)
    (x : HahnSeries ℤ R) : (HahnSeries.single a (1 : R) * x).coeff b = x.coeff (b - a) := by
  simpa [sub_add_cancel] using
    HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := x) (a := b - a) (b := a)

theorem coeff_toLaurentSeries_qIntLaurent_nat (k : ℕ) (z : ℤ) :
    (LaurentPolynomial.toLaurentSeries (qIntLaurent (k : ℤ))).coeff z =
      if 0 ≤ z ∧ z < (k : ℤ) then 1 else 0 := by
  induction k with
  | zero => simp [qIntLaurent_def, qIntZ_zero]
  | succ k ih =>
    have hsucc : qIntLaurent ((k + 1 : ℕ) : ℤ) =
        qIntLaurent (k : ℤ) + LaurentPolynomial.T (k : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, qIntLaurent_def, qIntZ_succ, val_qLaurentUnit_zpow,
        ← qIntLaurent_def]
    rw [hsucc, map_add, LaurentPolynomial.toLaurentSeries_T, HahnSeries.coeff_add, ih,
      HahnSeries.coeff_single]
    split_ifs with h1 h2 h2 <;> omega

theorem coeff_toLaurentSeries_qIntLaurent_neg (k : ℕ) (z : ℤ) :
    (LaurentPolynomial.toLaurentSeries (qIntLaurent (-(k : ℤ)))).coeff z =
      if -(k : ℤ) ≤ z ∧ z < 0 then -1 else 0 := by
  have hneg : qIntLaurent (-(k : ℤ)) =
      -(LaurentPolynomial.T (-(k : ℤ)) * qIntLaurent (k : ℤ)) := by
    rw [qIntLaurent_def, qIntZ_neg, val_qLaurentUnit_zpow, ← qIntLaurent_def]
  rw [hneg, map_neg, map_mul, LaurentPolynomial.toLaurentSeries_T, HahnSeries.coeff_neg,
    coeff_single_one_mul, coeff_toLaurentSeries_qIntLaurent_nat]
  split_ifs with h1 <;> omega

private lemma orderTop_single_one_mul_qRealUnit {a₀ : ℤ} {f : ℝ} :
    ((a₀ + 1 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single a₀ (1 : ℤ) * qRealUnit f).orderTop := by
  refine le_trans ?_ HahnSeries.orderTop_add_le_mul
  rw [HahnSeries.orderTop_single one_ne_zero]
  have h1 := one_le_orderTop_qRealUnit f
  simpa [WithTop.coe_add] using add_le_add_right h1 (a₀ : WithTop ℤ)

private lemma coeff_single_one_mul_qRealUnit_of_le (a₀ : ℤ) (f : ℝ) {k : ℤ} (hk : k ≤ a₀) :
    (HahnSeries.single a₀ (1 : ℤ) * qRealUnit f).coeff k = 0 :=
  (HahnSeries.le_orderTop_iff_forall.mp orderTop_single_one_mul_qRealUnit) k
    (WithTop.coe_lt_coe.mpr (by omega))

theorem orderTop_qReal_of_one_le {x : ℝ} (hx : Irrational x) (hx1 : 1 ≤ x) :
    (∀ k < (0 : ℤ), (qReal x).coeff k = 0) ∧
      (∀ k : ℤ, 0 ≤ k → k < ⌊x⌋ → (qReal x).coeff k = 1) ∧
      (qReal x).coeff ⌊x⌋ = 0 ∧
      (qReal x).orderTop = 0 ∧ (qReal x).order = 0 ∧ (qReal x).leadingCoeff = 1 := by
  have ha0 : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx1)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ⌊x⌋)
  have hqr := qReal_of_irrational hx
  have hlt0 : ∀ k < (0 : ℤ), (qReal x).coeff k = 0 := fun k hk ↦ by
    rw [hqr, HahnSeries.coeff_add, coeff_single_one_mul_qRealUnit_of_le _ _ (by omega),
      zero_add, hm, coeff_toLaurentSeries_qIntLaurent_nat]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
  have hmid : ∀ k : ℤ, 0 ≤ k → k < ⌊x⌋ → (qReal x).coeff k = 1 := fun k hk0 hklt ↦ by
    rw [hqr, HahnSeries.coeff_add, coeff_single_one_mul_qRealUnit_of_le _ _ (by omega),
      zero_add, hm, coeff_toLaurentSeries_qIntLaurent_nat]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk0, by omega⟩ h
  have hfl : (qReal x).coeff ⌊x⌋ = 0 := by
    rw [hqr, HahnSeries.coeff_add, coeff_single_one_mul_qRealUnit_of_le _ _ le_rfl, zero_add,
      hm, coeff_toLaurentSeries_qIntLaurent_nat]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hc0 : (qReal x).coeff 0 = 1 := hmid 0 le_rfl (by omega)
  have htop : (qReal x).orderTop = 0 := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc0]; decide)) ?_
    rw [HahnSeries.le_orderTop_iff_forall]
    exact fun k hk ↦ hlt0 k (WithTop.coe_lt_coe.mp hk)
  have hne : qReal x ≠ 0 := fun h0 ↦ by simp [h0] at htop
  have hord : (qReal x).order = 0 := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, htop, WithTop.coe_zero]
  have hlc : (qReal x).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hord, hc0]
  exact ⟨hlt0, hmid, hfl, htop, hord, hlc⟩

private lemma posCF_four_num_head_pow (a₁ a₂ a₃ : ℤ) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (ha₃ : 1 ≤ a₃) :
    ∃ Q : ℤ[X], posCFNumSharp [0, a₁, a₂, a₃] = Polynomial.X ^ a₁.toNat * Q ∧
      Q.eval 0 = 1 := by
  have ha1n : 1 ≤ a₁.toNat := by omega
  have ha2n : 1 ≤ a₂.toNat := by omega
  have ha3n : 1 ≤ a₃.toNat := by omega
  let Q : ℤ[X] := polyQRight a₃.toNat * polyQRight a₂.toNat +
    Polynomial.X ^ (a₂.toNat + a₃.toNat - 1)
  refine ⟨Q, ?_, ?_⟩
  · have hu : posCFNumSharp [0, a₁, a₂, a₃] =
        polyQRight a₃.toNat * (Polynomial.X * polyQRight a₂.toNat *
          (polyQRight a₁.toNat * (posCFSharpHead 0).1 +
            Polynomial.X ^ ((0 : ℤ).toNat + a₁.toNat - 1)) + (posCFSharpHead 0).1) +
          Polynomial.X ^ (a₂.toNat + a₃.toNat) * (polyQRight a₁.toNat * (posCFSharpHead 0).1 +
            Polynomial.X ^ ((0 : ℤ).toNat + a₁.toNat - 1)) := by
      rw [posCFNumSharp_cons_cons, posCFSharpPairAux_cons_cons, posCFSharpPairAux_nil]
    rw [hu, posCFSharpHead_nonneg le_rfl]
    have hx1 : (Polynomial.X : ℤ[X]) * Polynomial.X ^ (a₁.toNat - 1) =
        Polynomial.X ^ a₁.toNat := by
      rw [← pow_succ', Nat.sub_add_cancel ha1n]
    have hx2 : (Polynomial.X : ℤ[X]) ^ (a₂.toNat + a₃.toNat) * Polynomial.X ^ (a₁.toNat - 1) =
        Polynomial.X ^ a₁.toNat * Polynomial.X ^ (a₂.toNat + a₃.toNat - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    simp only [polyQRight_zero, mul_zero, Int.toNat_zero, zero_add, add_zero]
    calc
      polyQRight a₃.toNat * (Polynomial.X * polyQRight a₂.toNat *
            Polynomial.X ^ (a₁.toNat - 1)) +
          Polynomial.X ^ (a₂.toNat + a₃.toNat) * Polynomial.X ^ (a₁.toNat - 1)
          = polyQRight a₃.toNat * polyQRight a₂.toNat *
              (Polynomial.X * Polynomial.X ^ (a₁.toNat - 1)) +
              Polynomial.X ^ a₁.toNat * Polynomial.X ^ (a₂.toNat + a₃.toNat - 1) := by
            rw [hx2]; ring
      _ = Polynomial.X ^ a₁.toNat * Q := by rw [hx1]; dsimp [Q]; ring
  · have hexp : a₂.toNat + a₃.toNat - 1 ≠ 0 := by omega
    simp [Q, polyQRight_eval_zero ha3n, polyQRight_eval_zero ha2n, hexp]

theorem orderTop_qReal_of_mem_Ioo {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ k < ⌊1 / x⌋, (qReal x).coeff k = 0) ∧
      (qReal x).coeff ⌊1 / x⌋ = 1 ∧
      (qReal x).orderTop = (⌊1 / x⌋ : WithTop ℤ) ∧
      (qReal x).order = ⌊1 / x⌋ ∧ (qReal x).leadingCoeff = 1 := by
  set a := GenContFract.cfDigit x
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hx
  have ha1_eq : (a 1 : ℤ) = ⌊1 / x⌋ := by
    have h := GenContFract.cfDigit_succ_cast_int ⟨hx0.le, hx1⟩ 0
    simpa [a, one_div, GenContFract.gaussDigit_eq_floor_inv] using h
  let p : List ℤ := [0, (a 1 : ℤ), (a 2 : ℤ), (a 3 : ℤ)]
  have hp_pos : IsPosCF p := by
    rw [isPosCF_cons_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl | rfl) <;> exact_mod_cast ha _ (by omega)
  have hp_ev : Even p.length := ⟨2, by simp [p]⟩
  have hp_len : 2 ≤ p.length := by simp [p]
  have hp_head : p.head (isPosCF_ne_nil hp_pos) = 0 := rfl
  set rp := GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))
  have ha_ge1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast ha 1 le_rfl
  have ha_ge2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast ha 2 (by omega)
  have ha_ge3 : 1 ≤ (a 3 : ℤ) := by exact_mod_cast ha 3 (by omega)
  have hdiff_ord : (((a 1 : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
      (qReal x - rightQIntLaurent rp).orderTop := by
    have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0.le, by simpa using hx1⟩
    have hqr_unit : qReal x = qRealUnit x := by
      rw [qReal_of_irrational hx, hfl0, Int.cast_zero, sub_zero,
        HahnSeries.single_zero_mul_eq_smul, one_smul, qIntLaurent_def, qIntZ_zero, map_zero,
        add_zero]
    rw [hqr_unit]
    have htail := (tendsto_laurentDist_iff_orderTop_sub _ _).mp (tendsto_qRealUnit hx0 hx1 hx)
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htail ((a 1 : ℤ) + 1))
    let m := max m₀ 3
    have hbr : GenContFract.finEvalInt 0 a (2 * 2) < (finEvalRat 0 a (2 * m) : ℝ) ∧
        (finEvalRat 0 a (2 * m) : ℝ) < GenContFract.finEvalInt 0 a (2 * 2 + 1) := by
      rw [cast_finEvalRat]
      exact ⟨GenContFract.strictMono_finEvalInt_even 0 ha (by omega),
        GenContFract.finEvalInt_even_lt_odd 0 ha m 2⟩
    obtain ⟨t, ht_ne, ht_pos, hrt⟩ :=
      exists_append_of_between_finEvalInt hx0.le hx1 hx (by omega : 1 ≤ 2) hbr.1 hbr.2
    have hpeq : (0 :: (List.range (2 * 2 - 1)).map fun i ↦ (a (i + 1) : ℤ)) = p := by
      simp [p, List.range_succ]
    rw [hpeq] at hrt
    have hcas := prefix_cassini_orderTop hp_pos hp_ev hp_len hp_head ht_ne ht_pos
    rw [← hrt] at hcas
    have hsum : (((a 1 : ℤ) + 1 : ℤ) : WithTop ℤ) ≤ ((p.tail.sum - 1 : ℤ) : WithTop ℤ) := by
      have hts : p.tail.sum = (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ) := by simp [p]; ring
      exact_mod_cast (by linarith : (a 1 : ℤ) + 1 ≤ p.tail.sum - 1)
    have heq : qRealUnit x - rightQIntLaurent rp =
        (rightQIntLaurent (finEvalRat 0 a (2 * m)) - rightQIntLaurent rp) -
          (rightQIntLaurent (finEvalRat 0 a (2 * m)) - qRealUnit x) := by ring
    rw [heq, sub_eq_add_neg]
    refine le_trans (le_min (hsum.trans hcas.1) ?_) HahnSeries.min_orderTop_le_orderTop_add
    rw [orderTop_neg_eq]
    exact hm₀ m (le_max_left _ _)
  have hrp_lt1 : rp < 1 := by
    have hsub :
        0 < GenContFract.evalCF (([(a 2 : ℤ), (a 3 : ℤ)] : List ℤ).map (Int.cast : ℤ → ℚ)) :=
      GenContFract.evalCF_pos_of_pos (by simp) fun z hz ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> [exact_mod_cast ha_ge2; exact_mod_cast ha_ge3]
    have hp1 : 1 < GenContFract.evalCF
        (([(a 1 : ℤ), (a 2 : ℤ), (a 3 : ℤ)] : List ℤ).map (Int.cast : ℤ → ℚ)) := by
      simp only [List.map_cons, List.map_nil, GenContFract.evalCF_cons_cons] at hsub ⊢
      have ha1q : (1 : ℚ) ≤ (a 1 : ℤ) := by exact_mod_cast ha_ge1
      linarith [inv_pos.mpr hsub]
    have hrp_eq : rp = (GenContFract.evalCF
        (([(a 1 : ℤ), (a 2 : ℤ), (a 3 : ℤ)] : List ℤ).map (Int.cast : ℤ → ℚ)))⁻¹ := by
      simp [rp, p, GenContFract.evalCF_cons_cons]
    rw [hrp_eq]
    exact inv_lt_one_of_one_lt₀ hp1
  have hvp0 : (posCFDenSharp p).eval 0 = 1 :=
    (posCF_sharp_eval_zero_of_zero_head_lt_one hp_pos hrp_lt1).2
  have hrp_eq : rightQIntLaurent rp =
      (((posCFNumSharp p : PowerSeries ℤ) *
        invPowerSeriesOfEvalZeroOne (posCFDenSharp p) : PowerSeries ℤ) : LaurentSeries ℤ) := by
    apply intLaurentToRat_injective
    rw [intLaurentToRat_rightQIntLaurent, rightQRatVal_posCF hp_pos, PowerSeries.coe_mul,
      map_mul, ← polyToLaurentZ_apply, intLaurentToRat_polyToLaurentZ,
      intLaurentToRat_invPowerSeries hvp0, ← map_mul, div_eq_mul_inv]
  obtain ⟨Q, hQ_eq, hQ0⟩ := posCF_four_num_head_pow _ _ _ ha_ge1 ha_ge2 ha_ge3
  have hfact : rightQIntLaurent rp = HahnSeries.single (a 1 : ℤ) (1 : ℤ) *
      (((Q : PowerSeries ℤ) * invPowerSeriesOfEvalZeroOne (posCFDenSharp p) :
        PowerSeries ℤ) : LaurentSeries ℤ) := by
    have hpow : (((Polynomial.X ^ (a 1 : ℤ).toNat : ℤ[X]) : PowerSeries ℤ) : LaurentSeries ℤ) =
        HahnSeries.single (a 1 : ℤ) (1 : ℤ) := by
      rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_pow, PowerSeries.coe_X,
        HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, Int.toNat_natCast]
    rw [hrp_eq, hQ_eq, Polynomial.coe_mul, mul_assoc, PowerSeries.coe_mul, hpow,
      PowerSeries.coe_mul]
  have hrp_coeff : ∀ k : ℤ, k < (a 1 : ℤ) → (rightQIntLaurent rp).coeff k = 0 := fun k hk ↦ by
    rw [hfact, coeff_single_one_mul]
    have hk_lt : k - (a 1 : ℤ) < 0 := by omega
    exact (HahnSeries.le_orderTop_iff_forall.mp
      (orderTop_coe_powerSeries_nonneg _)) _ (WithTop.coe_lt_coe.mpr hk_lt)
  have hrp_coeff_a1 : (rightQIntLaurent rp).coeff (a 1 : ℤ) = 1 := by
    rw [hfact, coeff_single_one_mul, sub_self, PowerSeries.coeff_coe]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_invPowerSeriesOfEvalZeroOne, Polynomial.coeff_zero_eq_eval_zero, hQ0]
  have hagree : ∀ k : ℤ, k ≤ (a 1 : ℤ) → (qReal x).coeff k = (rightQIntLaurent rp).coeff k := by
    intro k hk
    have hz := (HahnSeries.le_orderTop_iff_forall.mp hdiff_ord) k
      (WithTop.coe_lt_coe.mpr (by omega : k < (a 1 : ℤ) + 1))
    rwa [HahnSeries.coeff_sub, sub_eq_zero] at hz
  have hlt_a1 : ∀ k < ⌊1 / x⌋, (qReal x).coeff k = 0 := fun k hk ↦ by
    rw [← ha1_eq] at hk
    rw [hagree k hk.le, hrp_coeff k hk]
  have hc_a1 : (qReal x).coeff ⌊1 / x⌋ = 1 := by
    rw [← ha1_eq, hagree _ le_rfl, hrp_coeff_a1]
  have htop : (qReal x).orderTop = (⌊1 / x⌋ : WithTop ℤ) := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc_a1]; decide)) ?_
    rw [HahnSeries.le_orderTop_iff_forall]
    exact fun k hk ↦ hlt_a1 k (WithTop.coe_lt_coe.mp hk)
  have hne : qReal x ≠ 0 := fun h0 ↦ by simp [h0] at htop
  have hord : (qReal x).order = ⌊1 / x⌋ := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, htop]
  have hlc : (qReal x).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, hord, hc_a1]
  exact ⟨hlt_a1, hc_a1, htop, hord, hlc⟩

theorem orderTop_qReal_of_neg {x : ℝ} (hx : Irrational x) (hx0 : x < 0) :
    (∀ k < ⌊x⌋, (qReal x).coeff k = 0) ∧
      (qReal x).coeff ⌊x⌋ = -1 ∧
      (qReal x).orderTop = (⌊x⌋ : WithTop ℤ) ∧
      (qReal x).order = ⌊x⌋ ∧ (qReal x).leadingCoeff = -1 := by
  have ha0 : ⌊x⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hx0)
  let m : ℕ := (-⌊x⌋).toNat
  have hm : ⌊x⌋ = -(m : ℤ) := by omega
  have hqr := qReal_of_irrational hx
  have hlt : ∀ k < ⌊x⌋, (qReal x).coeff k = 0 := fun k hk ↦ by
    rw [hqr, HahnSeries.coeff_add, coeff_single_one_mul_qRealUnit_of_le _ _ (by omega),
      zero_add, hm, coeff_toLaurentSeries_qIntLaurent_neg]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)
  have hc : (qReal x).coeff ⌊x⌋ = -1 := by
    rw [hqr, HahnSeries.coeff_add, coeff_single_one_mul_qRealUnit_of_le _ _ le_rfl, zero_add,
      hm, coeff_toLaurentSeries_qIntLaurent_neg]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, by omega⟩ h
  have htop : (qReal x).orderTop = (⌊x⌋ : WithTop ℤ) := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc]; decide)) ?_
    rw [HahnSeries.le_orderTop_iff_forall]
    exact fun k hk ↦ hlt k (WithTop.coe_lt_coe.mp hk)
  have hne : qReal x ≠ 0 := fun h0 ↦ by simp [h0] at htop
  have hord : (qReal x).order = ⌊x⌋ := by
    apply WithTop.coe_injective
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne, htop]
  have hlc : (qReal x).leadingCoeff = -1 := by
    rw [HahnSeries.leadingCoeff_eq, hord, hc]
  exact ⟨hlt, hc, htop, hord, hlc⟩

theorem qReal_ne_zero {x : ℝ} (hx : Irrational x) : qReal x ≠ 0 := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · intro h0
    have := (orderTop_qReal_of_neg hx hx0).2.2.1
    simp [h0] at this
  · exact absurd rfl hx.ne_zero
  · by_cases hx1 : x < 1
    · intro h0
      have := (orderTop_qReal_of_mem_Ioo hx hx0 hx1).2.2.1
      simp [h0] at this
    · intro h0
      have := (orderTop_qReal_of_one_le hx (not_lt.mp hx1)).2.2.2.1
      simp [h0] at this

theorem sub_one_mul_qReal_add_one_eq (x : ℝ) :
    (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1 =
      HahnSeries.single ⌊x⌋ (1 : ℤ) *
        ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal (Int.fract x) + 1) := by
  have hqint : (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) *
      LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋) + 1 =
      HahnSeries.single ⌊x⌋ (1 : ℤ) := by
    have hid := congrArg LaurentPolynomial.toLaurentSeries
      (sub_one_mul_qIntZ_add_one qLaurentUnit ⌊x⌋)
    simpa [qIntLaurent_def, LaurentPolynomial.toLaurentSeries_T, val_qLaurentUnit_zpow] using hid
  calc
    (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1
        = (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) *
            (HahnSeries.single ⌊x⌋ 1 * qReal (Int.fract x) +
              LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋)) + 1 := by
          rw [qReal_fract_shift x]
    _ = HahnSeries.single ⌊x⌋ (1 : ℤ) *
          ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal (Int.fract x)) +
          ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) *
            LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋) + 1) := by ring
    _ = HahnSeries.single ⌊x⌋ (1 : ℤ) *
          ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal (Int.fract x) + 1) := by
          rw [hqint]; ring

theorem sub_one_mul_qReal_add_one_ne_zero {x : ℝ} (hx : Irrational x) :
    (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal x + 1 ≠ 0 := by
  rw [sub_one_mul_qReal_add_one_eq x]
  refine mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) ?_
  have hf_irr : Irrational (Int.fract x) := by
    rintro ⟨r, hr⟩
    exact hx ⟨r + ⌊x⌋, by
      have h1 : (r : ℝ) = Int.fract x := hr
      rw [Int.fract] at h1; push_cast; linarith⟩
  have hf0 : 0 < Int.fract x :=
    lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hf_irr.ne_zero)
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hord_f : (1 : WithTop ℤ) ≤ (qReal (Int.fract x)).orderTop := by
    have hfl : (1 : ℤ) ≤ ⌊1 / Int.fract x⌋ :=
      Int.le_floor.mpr (by exact_mod_cast (one_lt_one_div hf0 hf1).le)
    rw [(orderTop_qReal_of_mem_Ioo hf_irr hf0 hf1).2.2.1]
    exact_mod_cast hfl
  have hord_q1m : (0 : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) (1 : ℤ) - 1).orderTop := by
    rw [sub_eq_add_neg]
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · rw [HahnSeries.orderTop_single one_ne_zero]; exact by decide
    · rw [orderTop_neg_eq, HahnSeries.orderTop_one]
  have hord_mul : (1 : WithTop ℤ) ≤
      ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal (Int.fract x)).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hord_q1m hord_f
  intro h0
  have hc0 := congrArg (fun g : LaurentSeries ℤ ↦ g.coeff 0) h0
  have hcz : ((HahnSeries.single (1 : ℤ) (1 : ℤ) - 1) * qReal (Int.fract x)).coeff 0 = 0 :=
    (HahnSeries.le_orderTop_iff_forall.mp hord_mul) 0 (by decide)
  simp [hcz] at hc0

/-- Integer-part recovery functional on `LaurentSeries ℤ` (Theorem 2 of Morier-Genoud--Ovsienko):
returns `g.order` when `g.order < 0`, `0` when `0 < g.order`, and the first natural index `k` with
`g.coeff k ≠ 1` when `g.order = 0`. -/
noncomputable def coeffFloor (g : LaurentSeries ℤ) : ℤ :=
  if g.order < 0 then g.order
  else if 0 < g.order then 0
  else @dite ℤ (∃ k : ℕ, g.coeff (k : ℤ) ≠ 1) (Classical.propDecidable _)
    (fun h ↦ (Nat.find h : ℤ)) (fun _ ↦ 0)

theorem coeffFloor_def (g : LaurentSeries ℤ) :
    coeffFloor g = if g.order < 0 then g.order else if 0 < g.order then 0
      else @dite ℤ (∃ k : ℕ, g.coeff (k : ℤ) ≠ 1) (Classical.propDecidable _)
        (fun h ↦ (Nat.find h : ℤ)) (fun _ ↦ 0) := by
  rfl

theorem coeffFloor_qReal {x : ℝ} (hx : Irrational x) : coeffFloor (qReal x) = ⌊x⌋ := by
  classical
  rw [coeffFloor_def]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have h := orderTop_qReal_of_neg hx hx0
    have hlt : (qReal x).order < 0 := by
      rw [h.2.2.2.1]; exact Int.floor_lt.mpr (by exact_mod_cast hx0)
    rw [ite_eq_left_iff.mpr fun h1 ↦ absurd hlt h1, h.2.2.2.1]
  · exact absurd rfl hx.ne_zero
  · by_cases hx1 : x < 1
    · have h := orderTop_qReal_of_mem_Ioo hx hx0 hx1
      have hpos : 0 < (qReal x).order := by
        rw [h.2.2.2.1, Int.floor_pos]
        exact le_of_lt (one_lt_one_div hx0 hx1)
      have hnlt : ¬ (qReal x).order < 0 := by omega
      have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0.le, by simpa using hx1⟩
      rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnlt,
        ite_eq_left_iff.mpr fun h1 ↦ absurd hpos h1, hfl0]
    · have hxge : 1 ≤ x := not_lt.mp hx1
      have h := orderTop_qReal_of_one_le hx hxge
      have hord0 : (qReal x).order = 0 := h.2.2.2.2.1
      rw [hord0]
      simp only [lt_irrefl, ↓reduceIte]
      have ha0 : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hxge)
      have hex : ∃ k : ℕ, (qReal x).coeff (k : ℤ) ≠ 1 :=
        ⟨⌊x⌋.toNat, by rw [Int.toNat_of_nonneg (by omega), h.2.2.1]; decide⟩
      rw [dite_eq_left hex]
      have hfind : Nat.find hex = ⌊x⌋.toNat := by
        refine (Nat.find_eq_iff hex).mpr
          ⟨by rw [Int.toNat_of_nonneg (by omega), h.2.2.1]; decide,
            fun n hn ↦ not_not.mpr (h.2.1 (n : ℤ) (Int.natCast_nonneg n) (by omega))⟩
      rw [hfind, Int.toNat_of_nonneg (by omega)]

end Papers.arxiv_2503_02122
