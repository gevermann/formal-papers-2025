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

public import Papers.arxiv_2503_02122.QRealMetric

/-!
# Rational Laurent Embeddings $[r]^\sharp$ and $[x]^\flat$ in $\mathbb{Z}[[q]][q^{-1}]$

Embeds the right and left $q$-rational numbers $[r]^\sharp$ ($r \in \mathbb{Q}$) and
$[x]^\flat$ ($x \in \mathbb{P}^1(\mathbb{Q})$) into `LaurentSeries ℤ`, proves their integer shift
laws, positivity of orders on $[0, 1)$ and $[1, \infty)$, and strict separation $[r]^\sharp \ne
[r]^\flat$.

## Main declarations

* `rightQIntLaurent`, `leftQIntLaurent`, `intLaurentToRat_rightQIntLaurent`,
  `intLaurentToRat_leftQIntLaurent`.
* `rightQIntLaurent_intCast`, `leftQIntLaurent_intCast`, `leftQIntLaurent_infty_eq`,
  `mul_leftQIntLaurent_infty`, `rightQIntLaurent_int_add`, `leftQIntLaurent_int_add`.
* `one_le_orderTop_rightQIntLaurent_of_mem_Ico`, `one_le_orderTop_leftQIntLaurent_of_mem_Ioo`,
  `zero_le_orderTop_rightQIntLaurent_of_one_le`, `zero_le_orderTop_leftQIntLaurent_of_one_le`,
  `rightQIntLaurent_ne_leftQIntLaurent`.

## Source correspondence

* Section 4.1 (lines 1251–1258) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open HahnSeries
open scoped LaurentSeries MatrixGroups OnePoint Polynomial LaurentPolynomial RatFunc

private lemma head_evenRegularCF_zero_of_mem_Ioo {f : ℚ} (hf0 : 0 < f) (hf1 : f < 1) :
    (evenRegularCF f).head (isPosCF_ne_nil (isPosCF_evenRegularCF f)) = 0 := by
  have hl : IsPosCF (evenRegularCF f) := isPosCF_evenRegularCF f
  have hlen : 2 ≤ (evenRegularCF f).length := evenRegularCF_length_ge_two f
  have hev : GenContFract.evalCF ((evenRegularCF f).map (Int.cast : ℤ → ℚ)) = f :=
    evalCF_evenRegularCF f
  obtain ⟨a₀, tl₀, hls⟩ := List.exists_cons_of_ne_nil (isPosCF_ne_nil hl)
  have htl0_ne : tl₀ ≠ [] := by
    intro hnil
    rw [hls, hnil] at hlen
    simp at hlen
  obtain ⟨a₁, tl, htl⟩ := List.exists_cons_of_ne_nil htl0_ne
  have hls' : evenRegularCF f = a₀ :: a₁ :: tl := by rw [hls, htl]
  rw [hls'] at hl hev
  have hpos : ∀ x ∈ a₁ :: tl, 1 ≤ x := isPosCF_cons_iff.mp hl
  have ha1 : 1 ≤ a₁ := hpos a₁ List.mem_cons_self
  have hgt : (a₀ : ℚ) < f := by
    have htail : 0 < GenContFract.evalCF ((a₁ :: tl).map (Int.cast : ℤ → ℚ)) :=
      GenContFract.evalCF_pos_of_pos (List.cons_ne_nil a₁ tl) fun x hx ↦ by
        have := hpos x hx; omega
    have hcf : GenContFract.evalCF ((a₀ :: a₁ :: tl).map (Int.cast : ℤ → ℚ)) =
        (a₀ : ℚ) + (GenContFract.evalCF ((a₁ :: tl).map (Int.cast : ℤ → ℚ)))⁻¹ := by
      simp [GenContFract.evalCF_cons_cons]
    rw [← hev, hcf]
    linarith [inv_pos.mpr htail]
  have hlt : f ≤ (a₀ : ℚ) + 1 := by
    cases tl with
    | nil =>
      have h1a1 : (1 : ℚ) ≤ a₁ := by exact_mod_cast ha1
      have hinv : (GenContFract.evalCF (([a₁] : List ℤ).map (Int.cast : ℤ → ℚ)))⁻¹ ≤ 1 := by
        simpa using inv_le_one_of_one_le₀ h1a1
      have hcf : GenContFract.evalCF (([a₀, a₁] : List ℤ).map (Int.cast : ℤ → ℚ)) =
          (a₀ : ℚ) +
            (GenContFract.evalCF (([a₁] : List ℤ).map (Int.cast : ℤ → ℚ)))⁻¹ := by
        simp [GenContFract.evalCF_cons_cons]
      rw [← hev, hcf]
      linarith
    | cons b rest =>
      have hb : 1 ≤ b := hpos b (by simp)
      have htail : 0 < GenContFract.evalCF ((b :: rest).map (Int.cast : ℤ → ℚ)) :=
        GenContFract.evalCF_pos_of_pos (List.cons_ne_nil b rest) fun x hx ↦ by
          have := hpos x (List.mem_cons_of_mem a₁ hx); omega
      have hgt1 : 1 < GenContFract.evalCF ((a₁ :: b :: rest).map (Int.cast : ℤ → ℚ)) := by
        have ha1q : (1 : ℚ) ≤ a₁ := by exact_mod_cast ha1
        simp only [List.map_cons, GenContFract.evalCF_cons_cons] at htail ⊢
        linarith [inv_pos.mpr htail]
      have hcf : GenContFract.evalCF ((a₀ :: a₁ :: b :: rest).map (Int.cast : ℤ → ℚ)) =
          (a₀ : ℚ) +
            (GenContFract.evalCF ((a₁ :: b :: rest).map (Int.cast : ℤ → ℚ)))⁻¹ := by
        simp [GenContFract.evalCF_cons_cons]
      rw [← hev, hcf]
      linarith [(inv_lt_one₀ (by linarith)).mpr hgt1]
  have ha0_lt : a₀ < 1 := Int.cast_lt (R := ℚ).mp (by push_cast; linarith)
  have ha0_gt : -1 < a₀ := Int.cast_lt (R := ℚ).mp (by push_cast; linarith)
  simp only [hls', List.head_cons]
  omega

private lemma eval_zero_sharp_of_mem_Ioo {f : ℚ} (hf0 : 0 < f) (hf1 : f < 1) :
    (posCFNumSharp (evenRegularCF f)).eval 0 = 0 ∧
      (posCFDenSharp (evenRegularCF f)).eval 0 = 1 := by
  have hl : IsPosCF (evenRegularCF f) := isPosCF_evenRegularCF f
  have hhd := head_evenRegularCF_zero_of_mem_Ioo hf0 hf1
  obtain ⟨a₀, rest, hls⟩ := List.exists_cons_of_ne_nil (isPosCF_ne_nil hl)
  simp only [hls, List.head_cons] at hhd
  subst hhd
  rw [hls] at hl
  have hev : GenContFract.evalCF ((0 :: rest).map (Int.cast : ℤ → ℚ)) < 1 := by
    have h := evalCF_evenRegularCF f
    rw [hls] at h
    linarith
  simpa [hls] using posCF_sharp_eval_zero_of_zero_head_lt_one hl hev

private lemma eval_zero_flat_of_mem_Ioo {f : ℚ} (hf0 : 0 < f) (hf1 : f < 1) :
    (posCFNumFlat (evenRegularCF f)).eval 0 = 0 ∧
      (posCFDenFlat (evenRegularCF f)).eval 0 = 1 := by
  have hl : IsPosCF (evenRegularCF f) := isPosCF_evenRegularCF f
  have heven : Even (evenRegularCF f).length := evenRegularCF_even f
  have hlen : 2 ≤ (evenRegularCF f).length := evenRegularCF_length_ge_two f
  have hhd := head_evenRegularCF_zero_of_mem_Ioo hf0 hf1
  rw [posCF_bbl_num heven hlen, posCF_bbl_den heven hlen]
  have hdl : (posCFNumSharp (evenRegularCF f).dropLast).eval 0 = 0 ∧
      (posCFDenSharp (evenRegularCF f).dropLast).eval 0 = 1 := by
    have hl_dl : IsPosCF (evenRegularCF f).dropLast := isPosCF_dropLast hl hlen
    obtain ⟨a₀, tl₀, hls0⟩ := List.exists_cons_of_ne_nil (isPosCF_ne_nil hl)
    have htl0_ne : tl₀ ≠ [] := fun hnil ↦ by
      rw [hls0, hnil] at hlen; simp at hlen
    obtain ⟨a₁, rest, htl0⟩ := List.exists_cons_of_ne_nil htl0_ne
    have hls : evenRegularCF f = a₀ :: a₁ :: rest := by rw [hls0, htl0]
    simp only [hls, List.head_cons] at hhd
    subst hhd
    rw [hls] at hl heven hl_dl
    cases rest with
    | nil =>
      simp [hls, posCFNumSharp_singleton_nonneg (le_refl 0),
        posCFDenSharp_singleton_nonneg (le_refl 0)]
    | cons b tl =>
      have hlt_dl :
          GenContFract.evalCF ((0 :: a₁ :: (b :: tl).dropLast).map (Int.cast : ℤ → ℚ)) < 1 := by
        have hev' : GenContFract.evalCF
            ((0 :: a₁ :: (b :: tl).dropLast).map (Int.cast : ℤ → ℚ)) =
            (GenContFract.evalCF ((a₁ :: (b :: tl).dropLast).map (Int.cast : ℤ → ℚ)))⁻¹ := by
          simp [GenContFract.evalCF_cons_cons]
        have hpos_tail : ∀ x ∈ a₁ :: (b :: tl).dropLast, 1 ≤ x := by
          intro x hx
          have hx' : x ∈ a₁ :: b :: tl := by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a₁ (List.mem_of_mem_dropLast hx1)
          exact (isPosCF_cons_iff.mp hl) x hx'
        cases hbt : (b :: tl).dropLast with
        | nil =>
          have hlt_a1 : a₁ ≠ 1 → 1 < a₁ := fun h ↦ by
            have := hpos_tail a₁ List.mem_cons_self; omega
          by_cases ha1_eq : a₁ = 1
          · subst ha1_eq
            exfalso
            have htl_nil : tl = [] := by
              cases tl with
              | nil => rfl
              | cons z zs => simp at hbt
            rw [htl_nil] at heven
            simp only [List.length_cons, List.length_nil] at heven
            exact (by decide : ¬ Even 3) heven
          · have ha1_gt : (1 : ℚ) < a₁ := by exact_mod_cast hlt_a1 ha1_eq
            rw [hbt] at hev'
            rw [hev']
            simpa using inv_lt_one_of_one_lt₀ ha1_gt
        | cons c cs =>
          have hc : 1 ≤ c := hpos_tail c (by rw [hbt]; simp)
          have htail_pos : 0 < GenContFract.evalCF ((c :: cs).map (Int.cast : ℤ → ℚ)) :=
            GenContFract.evalCF_pos_of_pos (List.cons_ne_nil c cs) fun x hx ↦ by
              have := hpos_tail x (by rw [hbt]; exact List.mem_cons_of_mem a₁ hx); omega
          have ha1q : (1 : ℚ) ≤ a₁ := by exact_mod_cast hpos_tail a₁ List.mem_cons_self
          have hgt1 : 1 < GenContFract.evalCF ((a₁ :: c :: cs).map (Int.cast : ℤ → ℚ)) := by
            simp only [List.map_cons, GenContFract.evalCF_cons_cons] at htail_pos ⊢
            linarith [inv_pos.mpr htail_pos]
          rw [hbt] at hev'
          rw [hev']
          exact inv_lt_one_of_one_lt₀ hgt1
      simpa [hls] using posCF_sharp_eval_zero_of_zero_head_lt_one hl_dl hlt_dl
  simp [hdl.1, hdl.2]

/-- Canonical embedding of right $q$-rationals `[r]^\sharp` into `LaurentSeries ℤ`. -/
noncomputable def rightQIntLaurent (r : ℚ) : LaurentSeries ℤ :=
  let a₀ : ℤ := ⌊r⌋
  let f : ℚ := r - (a₀ : ℚ)
  if f = 0 then LaurentPolynomial.toLaurentSeries (qIntLaurent a₀)
  else
    HahnSeries.single a₀ 1 *
      (((posCFNumSharp (evenRegularCF f) : PowerSeries ℤ) *
        invPowerSeriesOfEvalZeroOne (posCFDenSharp (evenRegularCF f)) : PowerSeries ℤ) :
        LaurentSeries ℤ) +
      LaurentPolynomial.toLaurentSeries (qIntLaurent a₀)

/-- Canonical embedding of left $q$-rationals `[x]^\flat` (`x ∈ ℙ¹(ℚ)`) into
`LaurentSeries ℤ`. -/
noncomputable def leftQIntLaurent : OnePoint ℚ → LaurentSeries ℤ
  | OnePoint.infty => ((invPowerSeriesOfEvalZeroOne (1 - Polynomial.X) : PowerSeries ℤ) :
      LaurentSeries ℤ)
  | OnePoint.some r =>
    let a₀ : ℤ := ⌊r⌋
    let f : ℚ := r - (a₀ : ℚ)
    if f = 0 then LaurentPolynomial.toLaurentSeries (qFlatLaurent a₀)
    else
      HahnSeries.single a₀ 1 *
        (((posCFNumFlat (evenRegularCF f) : PowerSeries ℤ) *
          invPowerSeriesOfEvalZeroOne (posCFDenFlat (evenRegularCF f)) : PowerSeries ℤ) :
          LaurentSeries ℤ) +
        LaurentPolynomial.toLaurentSeries (qIntLaurent a₀)

theorem ratFunc_single_mul_add (a₀ : ℤ) (g c : RatFunc ℚ) :
    ((HahnSeries.single a₀ (1 : ℚ) : LaurentSeries ℚ) * (g : LaurentSeries ℚ) +
      (c : LaurentSeries ℚ)) = ((RatFunc.X ^ a₀ * g + c : RatFunc ℚ) : LaurentSeries ℚ) := by
  have hs : (HahnSeries.single a₀ (1 : ℚ) : LaurentSeries ℚ) =
      ((RatFunc.X ^ a₀ : RatFunc ℚ) : LaurentSeries ℚ) := by
    rw [RatFunc.single_zpow, map_zpow₀, RatFunc.coe_X]
  rw [hs, ← map_mul, ← map_add]

@[simp]
theorem intLaurentToRat_rightQIntLaurent (r : ℚ) :
    intLaurentToRat (rightQIntLaurent r) = (rightQRatVal r : LaurentSeries ℚ) := by
  dsimp only [rightQIntLaurent]
  set a₀ : ℤ := ⌊r⌋
  set f : ℚ := r - (a₀ : ℚ)
  by_cases hf : f = 0
  · have hr : r = (a₀ : ℚ) := by linarith [show f = r - (a₀ : ℚ) from rfl]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h, intLaurentToRat_toLaurentSeries, hr,
      rightQRatVal_intCast_eq_toRatFunc, ← toRatFunc_laurentToLambda,
      laurentToLambda_qIntLaurent]
  · have hf0 : 0 < f :=
      lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le r)) (Ne.symm hf)
    have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
    have hden0 := (eval_zero_sharp_of_mem_Ioo hf0 hf1).2
    have hpos : rightQRatVal f =
        polyIntToRatFunc (posCFNumSharp (evenRegularCF f)) /
          polyIntToRatFunc (posCFDenSharp (evenRegularCF f)) := by
      have h := rightQRatVal_posCF (isPosCF_evenRegularCF f)
      rwa [evalCF_evenRegularCF f] at h
    have hr_add : r = f + (a₀ : ℚ) := by simp [f]
    have hshift : rightQRatVal r =
        RatFunc.X ^ a₀ * rightQRatVal f + toRatFunc (qIntZ qUnit a₀) := by
      have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ a₀) •
          (f : OnePoint ℚ) = (r : OnePoint ℚ) := by
        rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, ← hr_add]
      have hsm := psl2qPerm_rightQRat ((ModularGroup.T : PSL(2, ℤ)) ^ a₀) (f : OnePoint ℚ)
      rw [hT, ← coe_rightQRatVal, ← coe_rightQRatVal, psl2qPerm_apply, map_zpow,
        ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT,
        pglRq_zpow_smul_coe, OnePoint.coe_eq_coe] at hsm
      exact hsm.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf, map_add, map_mul, intLaurentToRat_single,
      Int.cast_one, PowerSeries.coe_mul, map_mul, ← polyToLaurentZ_apply,
      intLaurentToRat_polyToLaurentZ, intLaurentToRat_invPowerSeries hden0,
      ← map_mul, ← div_eq_mul_inv,
      ← hpos, intLaurentToRat_toLaurentSeries, ratFunc_single_mul_add,
      ← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent, ← hshift]

@[simp]
theorem intLaurentToRat_leftQIntLaurent (x : OnePoint ℚ) :
    intLaurentToRat (leftQIntLaurent x) = (leftQRatVal x : LaurentSeries ℚ) := by
  cases x using OnePoint.rec with
  | infty =>
    have hev : (1 - Polynomial.X : ℤ[X]).eval 0 = 1 := by simp
    have hpoly : polyIntToRatFunc (1 - Polynomial.X) = 1 - RatFunc.X := by simp
    have hinf : leftQRatVal ∞ = (1 - RatFunc.X)⁻¹ :=
      OnePoint.coe_eq_coe.mp (by rw [coe_leftQRatVal, leftQRat_infty, inftyFlat_def])
    rw [leftQIntLaurent.eq_def, intLaurentToRat_invPowerSeries hev, hpoly, hinf]
  | coe r =>
    rw [leftQIntLaurent.eq_def]
    dsimp only
    set a₀ : ℤ := ⌊r⌋
    set f : ℚ := r - (a₀ : ℚ)
    by_cases hf : f = 0
    · have hr : r = (a₀ : ℚ) := by linarith [show f = r - (a₀ : ℚ) from rfl]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hf h, intLaurentToRat_toLaurentSeries, hr,
        leftQRatVal_intCast_eq_toRatFunc, ← toRatFunc_laurentToLambda,
        laurentToLambda_qFlatLaurent]
    · have hf0 : 0 < f :=
        lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le r)) (Ne.symm hf)
      have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
      have hden0 := (eval_zero_flat_of_mem_Ioo hf0 hf1).2
      have hpos : leftQRatVal (f : OnePoint ℚ) =
          polyIntToRatFunc (posCFNumFlat (evenRegularCF f)) /
            polyIntToRatFunc (posCFDenFlat (evenRegularCF f)) := by
        have h := leftQRatVal_posCF (isPosCF_evenRegularCF f)
        rwa [evalCF_evenRegularCF f] at h
      have hr_add : r = f + (a₀ : ℚ) := by simp [f]
      have hshift : leftQRatVal (r : OnePoint ℚ) =
          RatFunc.X ^ a₀ * leftQRatVal (f : OnePoint ℚ) + toRatFunc (qIntZ qUnit a₀) := by
        have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ a₀) •
            (f : OnePoint ℚ) = (r : OnePoint ℚ) := by
          rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, ← hr_add]
        have hsm := psl2qPerm_leftQRat ((ModularGroup.T : PSL(2, ℤ)) ^ a₀) (f : OnePoint ℚ)
        rw [hT, ← coe_leftQRatVal, ← coe_leftQRatVal, psl2qPerm_apply, map_zpow,
          ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT,
          pglRq_zpow_smul_coe, OnePoint.coe_eq_coe] at hsm
        exact hsm.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf, map_add, map_mul, intLaurentToRat_single,
        Int.cast_one, PowerSeries.coe_mul, map_mul, ← polyToLaurentZ_apply,
        intLaurentToRat_polyToLaurentZ, intLaurentToRat_invPowerSeries hden0,
        ← map_mul, ← div_eq_mul_inv,
        ← hpos, intLaurentToRat_toLaurentSeries, ratFunc_single_mul_add,
        ← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent, ← hshift]

theorem rightQIntLaurent_intCast (n : ℤ) :
    rightQIntLaurent (n : ℚ) = LaurentPolynomial.toLaurentSeries (qIntLaurent n) := by
  apply intLaurentToRat_injective
  rw [intLaurentToRat_rightQIntLaurent, intLaurentToRat_toLaurentSeries,
    rightQRatVal_intCast_eq_toRatFunc, ← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent]

@[simp]
theorem rightQIntLaurent_zero : rightQIntLaurent 0 = 0 := by
  have h := rightQIntLaurent_intCast 0
  rw [Int.cast_zero] at h
  rw [h, qIntLaurent_def, qIntZ_zero, map_zero]

theorem leftQIntLaurent_intCast (n : ℤ) :
    leftQIntLaurent ((n : ℚ) : OnePoint ℚ) =
      LaurentPolynomial.toLaurentSeries (qFlatLaurent n) := by
  apply intLaurentToRat_injective
  rw [intLaurentToRat_leftQIntLaurent, intLaurentToRat_toLaurentSeries,
    leftQRatVal_intCast_eq_toRatFunc, ← toRatFunc_laurentToLambda, laurentToLambda_qFlatLaurent]

@[simp]
theorem leftQIntLaurent_zero :
    leftQIntLaurent ((0 : ℚ) : OnePoint ℚ) = 1 - HahnSeries.single (-1) 1 := by
  have h := leftQIntLaurent_intCast 0
  rw [Int.cast_zero] at h
  rw [h, qFlatLaurent_def, qFlatInt_zero, val_qLaurentUnit_inv, map_sub, map_one,
    LaurentPolynomial.toLaurentSeries_T]

theorem leftQIntLaurent_infty_eq :
    leftQIntLaurent ∞ = ((invPowerSeriesOfEvalZeroOne (1 - Polynomial.X) : PowerSeries ℤ) :
      LaurentSeries ℤ) := by rfl

theorem mul_leftQIntLaurent_infty :
    (1 - HahnSeries.single (1 : ℤ) 1) * leftQIntLaurent ∞ = 1 := by
  have hsub : (1 : LaurentSeries ℤ) - HahnSeries.single (1 : ℤ) 1 =
      polyToLaurentZ (1 - Polynomial.X) := by simp
  rw [leftQIntLaurent_infty_eq, hsub, polyToLaurentZ_apply, ← PowerSeries.coe_mul,
    mul_invPowerSeriesOfEvalZeroOne (by simp), PowerSeries.coe_one]

theorem rightQIntLaurent_int_add (k : ℤ) (r : ℚ) :
    rightQIntLaurent ((k : ℚ) + r) =
      HahnSeries.single k 1 * rightQIntLaurent r +
        LaurentPolynomial.toLaurentSeries (qIntLaurent k) := by
  apply intLaurentToRat_injective
  rw [map_add, map_mul, intLaurentToRat_single, Int.cast_one, intLaurentToRat_rightQIntLaurent,
    intLaurentToRat_rightQIntLaurent, intLaurentToRat_toLaurentSeries, ratFunc_single_mul_add]
  congr 1
  have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ k) • (r : OnePoint ℚ) =
      (((k : ℚ) + r : ℚ) : OnePoint ℚ) := by
    rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, add_comm]
  have hsm := psl2qPerm_rightQRat ((ModularGroup.T : PSL(2, ℤ)) ^ k) (r : OnePoint ℚ)
  rw [hT, ← coe_rightQRatVal, ← coe_rightQRatVal, psl2qPerm_apply, map_zpow,
    ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT, pglRq_zpow_smul_coe,
    OnePoint.coe_eq_coe] at hsm
  rw [← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent]
  exact hsm.symm

theorem leftQIntLaurent_int_add (k : ℤ) (r : ℚ) :
    leftQIntLaurent (((k : ℚ) + r : ℚ) : OnePoint ℚ) =
      HahnSeries.single k 1 * leftQIntLaurent (r : OnePoint ℚ) +
        LaurentPolynomial.toLaurentSeries (qIntLaurent k) := by
  apply intLaurentToRat_injective
  rw [map_add, map_mul, intLaurentToRat_single, Int.cast_one, intLaurentToRat_leftQIntLaurent,
    intLaurentToRat_leftQIntLaurent, intLaurentToRat_toLaurentSeries, ratFunc_single_mul_add]
  congr 1
  have hT : ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ k) • (r : OnePoint ℚ) =
      (((k : ℚ) + r : ℚ) : OnePoint ℚ) := by
    rw [ModularGroup.psl2zToPSL2_T_zpow_smul_coe, add_comm]
  have hsm := psl2qPerm_leftQRat ((ModularGroup.T : PSL(2, ℤ)) ^ k) (r : OnePoint ℚ)
  rw [hT, ← coe_leftQRatVal, ← coe_leftQRatVal, psl2qPerm_apply, map_zpow,
    ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow, pgl2qHom_pglT, pglRq_zpow_smul_coe,
    OnePoint.coe_eq_coe] at hsm
  rw [← toRatFunc_laurentToLambda, laurentToLambda_qIntLaurent]
  exact hsm.symm

theorem one_le_orderTop_rightQIntLaurent_of_mem_Ico {f : ℚ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    (1 : WithTop ℤ) ≤ (rightQIntLaurent f).orderTop := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hfl : ⌊f⌋ = 0 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hf0, by exact_mod_cast hf1⟩
    have hfp : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hf)
    have hnum0 := (eval_zero_sharp_of_mem_Ioo hfp hf1).1
    rw [rightQIntLaurent.eq_def]
    dsimp only
    rw [hfl, Int.cast_zero, sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hf,
      qIntLaurent_def, qIntZ_zero, map_zero, add_zero, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single one_ne_zero, WithTop.coe_zero, zero_add]
    refine orderTop_coe_powerSeries_pos_of_const_zero ?_
    simp [map_mul, Polynomial.coeff_zero_eq_eval_zero, hnum0]

theorem one_le_orderTop_leftQIntLaurent_of_mem_Ioo {f : ℚ} (hf0 : 0 < f) (hf1 : f < 1) :
    (1 : WithTop ℤ) ≤ (leftQIntLaurent (f : OnePoint ℚ)).orderTop := by
  have hfl : ⌊f⌋ = 0 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hf0.le, by exact_mod_cast hf1⟩
  have hnum0 := (eval_zero_flat_of_mem_Ioo hf0 hf1).1
  rw [leftQIntLaurent.eq_def]
  dsimp only
  rw [hfl, Int.cast_zero, sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hf0.ne',
    qIntLaurent_def, qIntZ_zero, map_zero, add_zero, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_single one_ne_zero, WithTop.coe_zero, zero_add]
  refine orderTop_coe_powerSeries_pos_of_const_zero ?_
  simp [map_mul, Polynomial.coeff_zero_eq_eval_zero, hnum0]

private lemma zero_le_orderTop_qIntLaurent_nat {k : ℕ} :
    (0 : WithTop ℤ) ≤ (LaurentPolynomial.toLaurentSeries (qIntLaurent (k : ℤ))).orderTop := by
  rw [← toLaurent_polyQRight, LaurentPolynomial.toLaurentSeries_toLaurent]
  exact orderTop_coe_powerSeries_nonneg _

theorem zero_le_orderTop_rightQIntLaurent_of_one_le {y : ℚ} (hy : 1 ≤ y) :
    (0 : WithTop ℤ) ≤ (rightQIntLaurent y).orderTop := by
  set a₀ := ⌊y⌋
  have ha0 : 1 ≤ a₀ := Int.le_floor.mpr (by exact_mod_cast hy)
  set f := y - (a₀ : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le y)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
  have hy_eq : y = (a₀ : ℚ) + f := by simp [f]
  rw [hy_eq, rightQIntLaurent_int_add]
  refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
  refine le_min ?_ ?_
  · rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero]
    have hle := add_le_add_right (one_le_orderTop_rightQIntLaurent_of_mem_Ico hf0 hf1)
      (a₀ : WithTop ℤ)
    have h0 : (0 : WithTop ℤ) ≤ (a₀ : WithTop ℤ) + (1 : WithTop ℤ) := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      omega
    exact h0.trans hle
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a₀)
    rw [hk]
    exact zero_le_orderTop_qIntLaurent_nat

theorem zero_le_orderTop_leftQIntLaurent_of_one_le {y : ℚ} (hy : 1 ≤ y) :
    (0 : WithTop ℤ) ≤ (leftQIntLaurent (y : OnePoint ℚ)).orderTop := by
  set a₀ := ⌊y⌋
  have ha0 : 1 ≤ a₀ := Int.le_floor.mpr (by exact_mod_cast hy)
  set f := y - (a₀ : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le y)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
  have hy_eq : y = (a₀ : ℚ) + f := by simp [f]
  rw [hy_eq, leftQIntLaurent_int_add]
  refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
  refine le_min ?_ ?_
  · rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero]
    by_cases hf : f = 0
    · rw [hf, leftQIntLaurent_zero]
      have hord0 : (-1 : WithTop ℤ) ≤ (1 - HahnSeries.single (-1 : ℤ) (1 : ℤ)).orderTop := by
        refine le_trans (le_min ?_ ?_)
          (by rw [sub_eq_add_neg]; exact HahnSeries.min_orderTop_le_orderTop_add)
        · rw [HahnSeries.orderTop_one]; exact by decide
        · rw [orderTop_neg_eq]
          exact HahnSeries.orderTop_single_le
      have hle := add_le_add_right hord0 (a₀ : WithTop ℤ)
      have h0 : (0 : WithTop ℤ) ≤ (a₀ : WithTop ℤ) + (-1 : WithTop ℤ) := by
        rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl,
          ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
        omega
      exact h0.trans hle
    · have hfp : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hf)
      have hle := add_le_add_right (one_le_orderTop_leftQIntLaurent_of_mem_Ioo hfp hf1)
        (a₀ : WithTop ℤ)
      have h0 : (0 : WithTop ℤ) ≤ (a₀ : WithTop ℤ) + (1 : WithTop ℤ) := by
        rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
        omega
      exact h0.trans hle
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a₀)
    rw [hk]
    exact zero_le_orderTop_qIntLaurent_nat

theorem rightQIntLaurent_ne_leftQIntLaurent (r : ℚ) :
    rightQIntLaurent r ≠ leftQIntLaurent (r : OnePoint ℚ) := by
  intro h
  have hrat := congrArg intLaurentToRat h
  rw [intLaurentToRat_rightQIntLaurent, intLaurentToRat_leftQIntLaurent] at hrat
  have hrf : rightQRatVal r = leftQRatVal (r : OnePoint ℚ) :=
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective hrat
  set l := evenRegularCF r
  have hl : IsPosCF l := isPosCF_evenRegularCF r
  have hev : Even l.length := evenRegularCF_even r
  have hu := rightQRatVal_posCF hl
  have hv := leftQRatVal_posCF hl
  rw [evalCF_evenRegularCF r] at hu hv
  rw [hu, hv] at hrf
  have hvs_ne : polyIntToRatFunc (posCFDenSharp l) ≠ 0 :=
    polyIntToRatFunc_ne_zero_of_eval_one_ne_zero (posCF_sharp_eval_one hl).2.2.ne'
  have hvf_ne : polyIntToRatFunc (posCFDenFlat l) ≠ 0 :=
    polyIntToRatFunc_ne_zero_of_eval_one_ne_zero (posCF_flat_eval_one hl).2.2.ne'
  have hcross : polyIntToRatFunc (posCFNumSharp l * posCFDenFlat l -
      posCFDenSharp l * posCFNumFlat l) = 0 := by
    rw [map_sub, map_mul, map_mul]
    linear_combination (div_eq_div_iff hvs_ne hvf_ne).mp hrf
  rw [posCF_bbl_cross_cassini hl hev, map_mul, map_sub, map_one, map_pow,
    polyIntToRatFunc_X] at hcross
  have h1X : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
    exact RatFunc.algebraMap_ne_zero fun hp ↦ by
      have := congrArg (Polynomial.eval (0 : ℚ)) hp
      norm_num at this
  exact mul_ne_zero h1X (pow_ne_zero _ RatFunc.X_ne_zero) hcross

end Papers.arxiv_2503_02122
