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

public import Papers.arxiv_2503_02122.QRealCassini

import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# $q$-Real Numbers: Convergence and Definition of $[x]_q$

Proves Cauchyness of the rational approximations `[r_n]^\sharp` in `LaurentSeries ℤ` via
convergent-prefix bracketing and Cassini valuation bounds, defines the $q$-real quantization
`qReal : ℝ → LaurentSeries ℤ`, and establishes right convergence (Prop. `\ref{right_convergence}`),
vanishing of `[x_n]^\sharp - [x_n]^\flat`, left convergence (Cor. `\ref{left_convergence}`),
and the integer shift law `[k + x]_q = q^k [x]_q + [k]_q^\sharp`.

## Main declarations

* `cauchy_convergents_rat`, `qRealUnit`, `one_le_orderTop_qRealUnit`, `tendsto_qRealUnit`.
* `qReal`, `qReal_def`, `qReal_ratCast`, `qReal_of_irrational`, `qReal_fract_shift`,
  `qReal_int_add`.
* `right_convergence`, `rightQIntLaurent_sub_leftQIntLaurent_tendsto_zero`, `left_convergence`.

## Source correspondence

* Section 4.1 (`\label{right_convergence}`, lines 1251–1293)
  of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Filter Topology HahnSeries
open scoped LaurentSeries OnePoint Polynomial LaurentPolynomial

private lemma finEvalRat_mem_Ioo_of_one_le {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hf_irr : Irrational f) {n : ℕ} (hn : 1 ≤ n) :
    0 < finEvalRat 0 (GenContFract.cfDigit f) (2 * n) ∧
      finEvalRat 0 (GenContFract.cfDigit f) (2 * n) < 1 := by
  set a := GenContFract.cfDigit f
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hf0.le, hf1⟩).mp hf_irr
  have hlt : GenContFract.finEvalInt 0 a 0 < (finEvalRat 0 a (2 * n) : ℝ) := by
    rw [cast_finEvalRat]
    exact GenContFract.strictMono_finEvalInt_even 0 ha (by omega : 0 < n)
  have hlt_inf : (finEvalRat 0 a (2 * n) : ℝ) < GenContFract.infEvalInt 0 a := by
    rw [cast_finEvalRat]
    exact GenContFract.finEvalInt_even_lt_infEvalInt 0 ha n
  have hinf : GenContFract.infEvalInt 0 a = f :=
    (GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨hf0.le, hf1⟩ ha).symm
  have h0_val : GenContFract.finEvalInt 0 a 0 = 0 := by simp
  rw [h0_val] at hlt
  rw [hinf] at hlt_inf
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hlt_inf.trans hf1⟩

/-- Cauchyness in `LaurentSeries ℚ` of the even convergent quantizations `[x_{2n}]^\sharp` for
an irrational `f ∈ (0, 1)`. -/
theorem cauchy_convergents_rat {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hf_irr : Irrational f) :
    CauchySeq (fun n ↦ intLaurentToRat
      (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * n)))) := by
  set a := GenContFract.cfDigit f
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hf0.le, hf1⟩).mp hf_irr
  have hmono := GenContFract.strictMono_finEvalInt_even 0 ha
  refine cauchySeq_intLaurentToRat_of_orderTop_sub fun D ↦ ?_
  let k : ℕ := max 2 (D.toNat + 2)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hDk : (D : WithTop ℤ) ≤ (k : WithTop ℤ) := by
    exact_mod_cast (by omega : D ≤ (k : ℤ))
  refine ⟨k + 1, fun m hm n hn ↦ ?_⟩
  have hbracket (j : ℕ) (hj : k + 1 ≤ j) :
      GenContFract.finEvalInt 0 a (2 * k) < (finEvalRat 0 a (2 * j) : ℝ) ∧
        (finEvalRat 0 a (2 * j) : ℝ) < GenContFract.finEvalInt 0 a (2 * k + 1) := by
    rw [cast_finEvalRat]
    exact ⟨hmono (by omega), GenContFract.finEvalInt_even_lt_odd 0 ha j k⟩
  obtain ⟨tm, htm_ne, htm_pos, hrm⟩ :=
    exists_append_of_between_finEvalInt hf0.le hf1 hf_irr hk1 (hbracket m hm).1 (hbracket m hm).2
  obtain ⟨tn, htn_ne, htn_pos, hrn⟩ :=
    exists_append_of_between_finEvalInt hf0.le hf1 hf_irr hk1 (hbracket n hn).1 (hbracket n hn).2
  set p : List ℤ := 0 :: (List.range (2 * k - 1)).map fun i ↦ (a (i + 1) : ℤ)
  have hp_pos : IsPosCF p := by
    rw [isPosCF_cons_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact_mod_cast ha (i + 1) (by omega)
  have hp_len_eq : p.length = 2 * k := by simp [p]; omega
  have hp_ev : Even p.length := ⟨k, by omega⟩
  have hp_len : 2 ≤ p.length := by omega
  have hp_head : p.head (isPosCF_ne_nil hp_pos) = 0 := rfl
  have hpm := prefix_cassini_orderTop hp_pos hp_ev hp_len hp_head htm_ne htm_pos
  have hpn := prefix_cassini_orderTop hp_pos hp_ev hp_len hp_head htn_ne htn_pos
  rw [← hrm] at hpm
  rw [← hrn] at hpn
  set rp := GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))
  have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
  have hm_ord : (k : WithTop ℤ) ≤
      (rightQIntLaurent (finEvalRat 0 a (2 * m)) - rightQIntLaurent rp).orderTop := by
    refine le_trans ?_ hpm.1
    have hlen_p := hpm.2.2
    rw [hp_len_eq] at hlen_p
    push_cast at hlen_p
    exact_mod_cast (by linarith : (k : ℤ) ≤ p.tail.sum - 1)
  have hn_ord : (k : WithTop ℤ) ≤
      (rightQIntLaurent (finEvalRat 0 a (2 * n)) - rightQIntLaurent rp).orderTop := by
    refine le_trans ?_ hpn.1
    have hlen_p := hpn.2.2
    rw [hp_len_eq] at hlen_p
    push_cast at hlen_p
    exact_mod_cast (by linarith : (k : ℤ) ≤ p.tail.sum - 1)
  have heq : rightQIntLaurent (finEvalRat 0 a (2 * m)) -
      rightQIntLaurent (finEvalRat 0 a (2 * n)) =
      (rightQIntLaurent (finEvalRat 0 a (2 * m)) - rightQIntLaurent rp) -
        (rightQIntLaurent (finEvalRat 0 a (2 * n)) - rightQIntLaurent rp) := by ring
  rw [heq, sub_eq_add_neg]
  refine hDk.trans (le_trans (le_min hm_ord ?_) HahnSeries.min_orderTop_le_orderTop_add)
  rwa [orderTop_neg_eq]

private noncomputable def qRealLim (f : ℝ) : LaurentSeries ℚ :=
  limUnder atTop fun n ↦
    intLaurentToRat (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * n)))

private noncomputable def qRealUnitFun (f : ℝ) (k : ℤ) : ℤ :=
  if k < 1 then 0 else ((qRealLim f).coeff k).num

private lemma bddBelow_qRealUnitFun (f : ℝ) :
    BddBelow (Function.support (qRealUnitFun f)) :=
  ⟨1, fun k hk ↦ by
    by_contra hlt
    exact hk (ite_eq_left_iff.mpr fun h ↦ absurd (not_le.mp hlt) h)⟩

/-- Limit of `[x_{2n}]^\sharp` in `LaurentSeries ℤ` for an irrational `f ∈ (0, 1)`. -/
noncomputable def qRealUnit (f : ℝ) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (qRealUnitFun f) (bddBelow_qRealUnitFun f)

@[simp, grind =]
theorem coeff_qRealUnit (f : ℝ) (k : ℤ) :
    (qRealUnit f).coeff k =
      if k < 1 then 0
      else ((limUnder atTop fun n ↦
        intLaurentToRat
          (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * n)))).coeff k).num := by
  rw [qRealUnit, HahnSeries.ofSuppBddBelow_coeff]
  rfl

theorem one_le_orderTop_qRealUnit (f : ℝ) :
    (1 : WithTop ℤ) ≤ (qRealUnit f).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro k hk
  have hk1 : k < 1 := WithTop.coe_lt_coe.mp hk
  rw [coeff_qRealUnit]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk1 h

private lemma intLaurentToRat_qRealUnit {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hf_irr : Irrational f) :
    intLaurentToRat (qRealUnit f) = limUnder atTop (fun n ↦
      intLaurentToRat (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * n)))) := by
  set s : ℕ → LaurentSeries ℚ := fun n ↦
    intLaurentToRat (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * n)))
  set L : LaurentSeries ℚ := limUnder atTop s
  have hconv : Tendsto s atTop (nhds L) :=
    (cauchy_convergents_rat hf0 hf1 hf_irr).tendsto_limUnder
  have hcoeff := (TauCeti.tendsto_laurentSeries_iff_coeff s L).mp hconv |>.2
  ext k
  rw [coeff_intLaurentToRat, coeff_qRealUnit]
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (hcoeff k))
  let m := max 1 N
  have hm_mem := finEvalRat_mem_Ioo_of_one_le hf0 hf1 hf_irr (le_max_left 1 N)
  have hm_eq := hN m (le_max_right 1 N)
  by_cases hk : k < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Int.cast_zero, ← hm_eq]
    have hord := one_le_orderTop_rightQIntLaurent_of_mem_Ico hm_mem.1.le hm_mem.2
    have h0 : (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * m))).coeff k = 0 :=
      (HahnSeries.le_orderTop_iff_forall.mp hord) k (WithTop.coe_lt_coe.mpr hk)
    dsimp only [s]
    rw [coeff_intLaurentToRat, h0, Int.cast_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hrat_int : L.coeff k =
        ((rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * m))).coeff k : ℚ) := by
      rw [← hm_eq]
      dsimp only [s]
      rw [coeff_intLaurentToRat]
    change (((L.coeff k).num : ℤ) : ℚ) = L.coeff k
    rw [hrat_int, Rat.num_intCast]

theorem tendsto_qRealUnit {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (hf_irr : Irrational f) :
    Tendsto (fun n ↦ laurentDist
      (rightQIntLaurent (finEvalRat 0 (GenContFract.cfDigit f) (2 * n))) (qRealUnit f))
      atTop (nhds 0) := by
  rw [tendsto_laurentDist_iff_tendsto_rat, intLaurentToRat_qRealUnit hf0 hf1 hf_irr]
  exact (cauchy_convergents_rat hf0 hf1 hf_irr).tendsto_limUnder

/-- The $q$-real quantization `[x]_q ∈ ℤ[[q]][q⁻¹]` (`[r]^\sharp` on rationals, limit of
`[x_n]^\sharp` on irrationals). -/
noncomputable def qReal (x : ℝ) : LaurentSeries ℤ :=
  @dite (LaurentSeries ℤ) (∃ r : ℚ, (r : ℝ) = x) (Classical.propDecidable _)
    (fun h ↦ rightQIntLaurent h.choose)
    (fun _ ↦ let a₀ : ℤ := ⌊x⌋
      HahnSeries.single a₀ 1 * qRealUnit (x - (a₀ : ℝ)) +
        LaurentPolynomial.toLaurentSeries (qIntLaurent a₀))

theorem qReal_def (x : ℝ) :
    qReal x = @dite (LaurentSeries ℤ) (∃ r : ℚ, (r : ℝ) = x) (Classical.propDecidable _)
      (fun h ↦ rightQIntLaurent h.choose)
      (fun _ ↦ let a₀ : ℤ := ⌊x⌋
        HahnSeries.single a₀ 1 * qRealUnit (x - (a₀ : ℝ)) +
          LaurentPolynomial.toLaurentSeries (qIntLaurent a₀)) := by
  rfl

theorem qReal_ratCast (r : ℚ) : qReal (r : ℝ) = rightQIntLaurent r := by
  classical
  rw [qReal_def]
  split_ifs with h
  · congr 1
    exact Rat.cast_injective h.choose_spec
  · exact absurd ⟨r, rfl⟩ h

theorem qReal_of_irrational {x : ℝ} (hx : Irrational x) :
    qReal x = HahnSeries.single ⌊x⌋ 1 * qRealUnit (x - (⌊x⌋ : ℝ)) +
      LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋) := by
  classical
  rw [qReal_def]
  have hnot : ¬ ∃ r : ℚ, (r : ℝ) = x := fun ⟨r, hr⟩ ↦ hx ⟨r, hr⟩
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma toLaurentSeries_qIntLaurent_add (k m : ℤ) :
    LaurentPolynomial.toLaurentSeries (qIntLaurent (k + m)) =
      LaurentPolynomial.toLaurentSeries (qIntLaurent k) +
        HahnSeries.single k 1 * LaurentPolynomial.toLaurentSeries (qIntLaurent m) := by
  have hadd : qIntLaurent (k + m) = qIntLaurent k + LaurentPolynomial.T k * qIntLaurent m := by
    simpa [qIntLaurent_def, val_qLaurentUnit_zpow] using qIntZ_add qLaurentUnit k m
  rw [hadd, map_add, map_mul, LaurentPolynomial.toLaurentSeries_T]

theorem qReal_fract_shift (x : ℝ) :
    qReal x = HahnSeries.single ⌊x⌋ 1 * qReal (Int.fract x) +
      LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋) := by
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = x
  · obtain ⟨r, rfl⟩ := hrat
    have hfl : ⌊(r : ℝ)⌋ = ⌊r⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast Int.floor_le r, by exact_mod_cast Int.lt_floor_add_one r⟩
    have hfr : Int.fract (r : ℝ) = ((r - (⌊r⌋ : ℚ) : ℚ) : ℝ) := by
      rw [Int.fract, hfl]
      push_cast
      rfl
    rw [hfl, hfr, qReal_ratCast, qReal_ratCast, ← rightQIntLaurent_int_add]
    congr 1
    ring
  · have hx : Irrational x := hrat
    have hfr_irr : Irrational (Int.fract x) := by
      rintro ⟨r, hr⟩
      exact hx ⟨r + ⌊x⌋, by
        have h1 : (r : ℝ) = x - (⌊x⌋ : ℝ) := hr
        push_cast
        linarith⟩
    rw [qReal_of_irrational hx, qReal_of_irrational hfr_irr, Int.floor_fract, Int.cast_zero,
      sub_zero, HahnSeries.single_zero_mul_eq_smul, one_smul, Int.fract]
    simp [qIntLaurent_def, qIntZ_zero]

theorem qReal_int_add (k : ℤ) (x : ℝ) :
    qReal ((k : ℝ) + x) = HahnSeries.single k 1 * qReal x +
      LaurentPolynomial.toLaurentSeries (qIntLaurent k) := by
  rw [qReal_fract_shift ((k : ℝ) + x), qReal_fract_shift x, Int.floor_intCast_add,
    Int.fract_intCast_add, toLaurentSeries_qIntLaurent_add, mul_add, ← mul_assoc,
    HahnSeries.single_mul_single, one_mul]
  ring

private lemma tendsto_between_finEvalInt {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hf_irr : Irrational f) {x_n : ℕ → ℚ} (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds f))
    (k : ℕ) :
    ∀ᶠ n in atTop, GenContFract.finEvalInt 0 (GenContFract.cfDigit f) (2 * k) < (x_n n : ℝ) ∧
      (x_n n : ℝ) < GenContFract.finEvalInt 0 (GenContFract.cfDigit f) (2 * k + 1) := by
  set a := GenContFract.cfDigit f
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hf0.le, hf1⟩).mp hf_irr
  have hinf : GenContFract.infEvalInt 0 a = f :=
    (GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨hf0.le, hf1⟩ ha).symm
  have hlo : GenContFract.finEvalInt 0 a (2 * k) < f := by
    rw [← hinf]
    exact GenContFract.finEvalInt_even_lt_infEvalInt 0 ha k
  have hhi : f < GenContFract.finEvalInt 0 a (2 * k + 1) := by
    rw [← hinf]
    exact GenContFract.infEvalInt_lt_finEvalInt_odd 0 ha k
  exact ht (Ioo_mem_nhds hlo hhi)

private lemma convergence_unit_Ioo {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) (hf_irr : Irrational f)
    {x_n : ℕ → ℚ} (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds f)) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n)) (qRealUnit f)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ laurentDist (leftQIntLaurent (x_n n : OnePoint ℚ)) (qRealUnit f))
        atTop (nhds 0) := by
  set a := GenContFract.cfDigit f
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hf0.le, hf1⟩).mp hf_irr
  have htail := (tendsto_laurentDist_iff_orderTop_sub _ _).mp (tendsto_qRealUnit hf0 hf1 hf_irr)
  have hboth : ∀ D : ℤ, ∀ᶠ n in atTop,
      (D : WithTop ℤ) ≤ (rightQIntLaurent (x_n n) - qRealUnit f).orderTop ∧
        (D : WithTop ℤ) ≤ (leftQIntLaurent (x_n n : OnePoint ℚ) - qRealUnit f).orderTop := by
    intro D
    let k : ℕ := max 2 (D.toNat + 2)
    have hk2 : 2 ≤ k := le_max_left _ _
    have hk1 : 1 ≤ k := by omega
    have hDk : (D : WithTop ℤ) ≤ (k : WithTop ℤ) := by
      exact_mod_cast (by omega : D ≤ (k : ℤ))
    set p : List ℤ := 0 :: (List.range (2 * k - 1)).map fun i ↦ (a (i + 1) : ℤ)
    have hp_pos : IsPosCF p := by
      rw [isPosCF_cons_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact_mod_cast ha (i + 1) (by omega)
    have hp_len_eq : p.length = 2 * k := by simp [p]; omega
    have hp_ev : Even p.length := ⟨k, by omega⟩
    have hp_len : 2 ≤ p.length := by omega
    have hp_head : p.head (isPosCF_ne_nil hp_pos) = 0 := rfl
    set rp := GenContFract.evalCF (p.map (Int.cast : ℤ → ℚ))
    have hconv_ev : ∀ᶠ m in atTop,
        (k : WithTop ℤ) ≤
          (rightQIntLaurent (finEvalRat 0 a (2 * m)) - qRealUnit f).orderTop :=
      htail k
    have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
    have hconv_br : ∀ m ≥ k + 1,
        (k : WithTop ℤ) ≤
          (rightQIntLaurent (finEvalRat 0 a (2 * m)) - rightQIntLaurent rp).orderTop := by
      intro m hm
      have hbr : GenContFract.finEvalInt 0 a (2 * k) < (finEvalRat 0 a (2 * m) : ℝ) ∧
          (finEvalRat 0 a (2 * m) : ℝ) < GenContFract.finEvalInt 0 a (2 * k + 1) := by
        rw [cast_finEvalRat]
        exact ⟨GenContFract.strictMono_finEvalInt_even 0 ha (by omega),
          GenContFract.finEvalInt_even_lt_odd 0 ha m k⟩
      obtain ⟨t, ht_ne, ht_pos, hrt⟩ :=
        exists_append_of_between_finEvalInt hf0.le hf1 hf_irr hk1 hbr.1 hbr.2
      have hcas := prefix_cassini_orderTop hp_pos hp_ev hp_len hp_head ht_ne ht_pos
      rw [← hrt] at hcas
      refine le_trans ?_ hcas.1
      have hlen_p := hcas.2.2
      rw [hp_len_eq] at hlen_p
      push_cast at hlen_p
      exact_mod_cast (by linarith : (k : ℤ) ≤ p.tail.sum - 1)
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hconv_ev
    let m := max m₀ (k + 1)
    have hm_ord : (k : WithTop ℤ) ≤ (rightQIntLaurent rp - qRealUnit f).orderTop := by
      have heq : rightQIntLaurent rp - qRealUnit f =
          (rightQIntLaurent (finEvalRat 0 a (2 * m)) - qRealUnit f) -
            (rightQIntLaurent (finEvalRat 0 a (2 * m)) - rightQIntLaurent rp) := by ring
      rw [heq, sub_eq_add_neg]
      refine le_trans (le_min (hm₀ m (le_max_left _ _)) ?_) HahnSeries.min_orderTop_le_orderTop_add
      rw [orderTop_neg_eq]
      exact hconv_br m (le_max_right _ _)
    filter_upwards [tendsto_between_finEvalInt hf0 hf1 hf_irr ht k] with n hn
    obtain ⟨t, ht_ne, ht_pos, hrt⟩ :=
      exists_append_of_between_finEvalInt hf0.le hf1 hf_irr hk1 hn.1 hn.2
    have hcas := prefix_cassini_orderTop hp_pos hp_ev hp_len hp_head ht_ne ht_pos
    rw [← hrt] at hcas
    have hplen : (k : WithTop ℤ) ≤ ((p.tail.sum - 1 : ℤ) : WithTop ℤ) := by
      have hlen_p := hcas.2.2
      rw [hp_len_eq] at hlen_p
      push_cast at hlen_p
      exact_mod_cast (by linarith : (k : ℤ) ≤ p.tail.sum - 1)
    constructor
    · have heq : rightQIntLaurent (x_n n) - qRealUnit f =
          (rightQIntLaurent (x_n n) - rightQIntLaurent rp) +
            (rightQIntLaurent rp - qRealUnit f) := by ring
      rw [heq]
      exact hDk.trans (le_trans (le_min (hplen.trans hcas.1) hm_ord)
        HahnSeries.min_orderTop_le_orderTop_add)
    · have heq : leftQIntLaurent (x_n n : OnePoint ℚ) - qRealUnit f =
          (leftQIntLaurent (x_n n : OnePoint ℚ) - rightQIntLaurent rp) +
            (rightQIntLaurent rp - qRealUnit f) := by ring
      rw [heq]
      exact hDk.trans (le_trans (le_min (hplen.trans hcas.2.1) hm_ord)
        HahnSeries.min_orderTop_le_orderTop_add)
  exact ⟨(tendsto_laurentDist_iff_orderTop_sub _ _).mpr fun D ↦ (hboth D).mono fun _ h ↦ h.1,
    (tendsto_laurentDist_iff_orderTop_sub _ _).mpr fun D ↦ (hboth D).mono fun _ h ↦ h.2⟩

private lemma convergence_unit_Ioo_of_irrational {x : ℝ} (hx : Irrational x) {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds x)) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n - ⌊x⌋))
      (qRealUnit (x - (⌊x⌋ : ℝ)))) atTop (nhds 0) ∧
    Tendsto (fun n ↦ laurentDist (leftQIntLaurent ((x_n n - ⌊x⌋ : ℚ) : OnePoint ℚ))
      (qRealUnit (x - (⌊x⌋ : ℝ)))) atTop (nhds 0) := by
  let a₀ : ℤ := ⌊x⌋
  let f : ℝ := x - (a₀ : ℝ)
  have hf_irr : Irrational f := by
    rintro ⟨r, hr⟩
    exact hx ⟨r + a₀, by have h1 : (r : ℝ) = x - (a₀ : ℝ) := hr; push_cast; linarith⟩
  have hf0 : 0 < f := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le x)) (Ne.symm hf_irr.ne_zero)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hshift_ht : Tendsto (fun n ↦ ((x_n n - a₀ : ℚ) : ℝ)) atTop (nhds f) := by
    simpa [f] using ht.sub_const (a₀ : ℝ)
  exact convergence_unit_Ioo hf0 hf1 hf_irr hshift_ht

/-- **Proposition (`\ref{right_convergence}`)**: for every irrational `x : ℝ` and every rational
sequence `x_n → x`, the right $q$-rationals `[x_n]^\sharp` converge in `laurentDist` to
`qReal x = [x]_q`. -/
theorem right_convergence {x : ℝ} (hx : Irrational x) {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds x)) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n)) (qReal x)) atTop (nhds 0) := by
  have hmul := tendsto_laurentDist_mul_single_add ⌊x⌋
    (LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋))
    (convergence_unit_Ioo_of_irrational hx ht).1
  rw [qReal_of_irrational hx]
  refine hmul.congr fun n ↦ ?_
  have harg : (x_n n : ℚ) = (⌊x⌋ : ℚ) + (x_n n - ⌊x⌋) := by ring
  conv_rhs => rw [harg, rightQIntLaurent_int_add]

/-- For every irrational `x : ℝ` and rational sequence `x_n → x`, the difference
`[x_n]^\sharp - [x_n]^\flat` tends to `0` in `laurentDist`. -/
theorem rightQIntLaurent_sub_leftQIntLaurent_tendsto_zero {x : ℝ} (hx : Irrational x)
    {x_n : ℕ → ℚ} (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds x)) :
    Tendsto (fun n ↦ laurentDist (rightQIntLaurent (x_n n) -
      leftQIntLaurent (x_n n : OnePoint ℚ)) 0) atTop (nhds 0) := by
  have hpair := convergence_unit_Ioo_of_irrational hx ht
  have hsub := tendsto_laurentDist_sub hpair.1 hpair.2
  rw [sub_self] at hsub
  have hmul := tendsto_laurentDist_mul_single_add ⌊x⌋ 0 hsub
  simp only [mul_zero, zero_add] at hmul
  refine hmul.congr fun n ↦ ?_
  have harg : (x_n n : ℚ) = (⌊x⌋ : ℚ) + (x_n n - ⌊x⌋) := by ring
  conv_rhs => rw [harg, rightQIntLaurent_int_add, leftQIntLaurent_int_add]
  congr 2
  ring

/-- **Corollary (`\ref{left_convergence}`)**: for every irrational `x : ℝ` and every rational
sequence `x_n → x`, the left $q$-rationals `[x_n]^\flat` also converge in `laurentDist` to
`qReal x = [x]_q`. -/
theorem left_convergence {x : ℝ} (hx : Irrational x) {x_n : ℕ → ℚ}
    (ht : Tendsto (fun n ↦ (x_n n : ℝ)) atTop (nhds x)) :
    Tendsto (fun n ↦ laurentDist (leftQIntLaurent (x_n n : OnePoint ℚ)) (qReal x))
      atTop (nhds 0) := by
  have hmul := tendsto_laurentDist_mul_single_add ⌊x⌋
    (LaurentPolynomial.toLaurentSeries (qIntLaurent ⌊x⌋))
    (convergence_unit_Ioo_of_irrational hx ht).2
  rw [qReal_of_irrational hx]
  refine hmul.congr fun n ↦ ?_
  have harg : (x_n n : ℚ) = (⌊x⌋ : ℚ) + (x_n n - ⌊x⌋) := by ring
  conv_rhs => rw [harg, leftQIntLaurent_int_add]

end Papers.arxiv_2503_02122
