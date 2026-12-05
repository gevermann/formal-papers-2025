module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Papers.arxiv_2504_14829.Defs
import Mathlib.Order.Zorn

/-!
# Basic Properties, Quotient and Unitization Calculus, and Socle of Ring M-Ideals

Abundance examples, quotient/unitization transport, and the socle characterization for Blecher &
Goswami, *M-ideals: from Banach spaces to rings* (`arXiv:2504.14829v3`,
`paper.tex`, lines 170–320).

## Source correspondence

* `Proposition \ref{bpmi}(2)–(5)` (`paper.tex`, 170–189): `localMaximalIdeal`,
  `isMIdeal_localMaximalIdeal`, `isMIdeal_maximalIdeal_toTwoSided`, `isMIdeal_of_noZeroDivisors`,
  `isMIdeal_span_singleton_of_mem_center_algebra`, `isMIdeal_span_singleton_of_mem_center_isUnit`.
* `Proposition \ref{jk}` & counterexample (`paper.tex`, 232–244):
  `not_isMIdeal_quotient_int_two_mod_thirty`, `IsMIdeal.map_quotientMk_of_disjoint`,
  `IsMIdeal.map_quotientMk_of_isCompl`, `isMIdeal_map_quotientMk_iff`.
* Essential Dorroh unitization `R^1 = D(R)/K` & `Corollary \ref{uni}` (`paper.tex`, 250–272), plus
  raw `Unitization ℤ R` and field `Unitization k R` criteria: `essentialUnitizationHom`,
  `exists_maximal_disjoint_unitizationEmbedIdeal`, `essentialUnitization`,
  `essentialUnitizationMk`, `essentialUnitizationEmbed`, `essentialUnitization_isEssential`,
  `essentialUnitization_isMIdeal`, `isMIdeal_iff_isMIdeal_map_essentialUnitizationHom`,
  `isMIdeal_iff_isMIdeal_map_essentialUnitizationEmbed`,
  `setOf_isMIdeal_essentialUnitization_le_range`,
  `setOf_isMIdeal_eq_range_comap_essentialUnitization`,
  `isEssential_unitizationEmbedIdeal_top_iff`, `isEssential_ker_unitization_fstHom_iff`.
* `Theorem` on `Soc(R)` (`paper.tex`, 313–315): `ringSocle`, `ringSocle_le_iInf_isEssential`,
  `isMIdeal_ringSocle_of_encard_le_one`, `isMIdeal_ringSocle_iff_isEssential_of_two_le_encard`.
-/

public section

namespace Papers.arxiv_2504_14829

open TwoSidedIdeal

/-! ### 1. Abundance of M-ideals: local rings, domains, and central generators -/

section Abundance

private theorem exists_mem_ne_zero_of_ne_bot {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra! h; exact hI (eq_bot_iff.mpr fun x hx ↦ (mem_bot R).mpr (h x hx))
private theorem ne_bot_of_mem_ne_zero {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} {x : R} (hx : x ∈ I) (hx0 : x ≠ 0) : I ≠ ⊥ :=
  fun h0 ↦ hx0 ((mem_bot R).mp (h0 ▸ hx))
private theorem isUnit_of_mul_eq_one_of_isLocalRing {R : Type*} [Ring R] [IsLocalRing R]
    {a b : R} (hba : b * a = 1) : IsUnit b ∧ IsUnit a := by
  have ha : IsUnit a := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (a * b) with ⟨u, hu⟩ | ⟨w, hw⟩
    · refine isUnit_iff_exists.mpr ⟨b * (↑u⁻¹ : R), by rw [← mul_assoc, ← hu, Units.mul_inv], ?_⟩
      have hbu : b * (↑u⁻¹ : R) = b := by
        calc b * (↑u⁻¹ : R) = (b * a) * (b * (↑u⁻¹ : R)) := by rw [hba, one_mul]
          _ = b * ((a * b) * (↑u⁻¹ : R)) := by simp only [mul_assoc]
          _ = b := by rw [← hu, Units.mul_inv, mul_one]
      rwa [hbu]
    · have hwa : (w : R) * a = 0 := by rw [hw, sub_mul, one_mul, mul_assoc, hba, mul_one, sub_self]
      have ha0 : a = 0 := by rw [← one_mul a, ← Units.inv_mul w, mul_assoc, hwa, mul_zero]
      exact False.elim (zero_ne_one (by rwa [ha0, mul_zero] at hba))
  rcases ha with ⟨u, rfl⟩
  exact ⟨⟨u⁻¹, by rw [← mul_one b, ← Units.mul_inv u, ← mul_assoc, hba, one_mul]⟩, u.isUnit⟩

/-- In any (possibly noncommutative) local ring `R`, `nonunits R` forms a two-sided ideal. -/
def localMaximalIdeal (R : Type*) [Ring R] [IsLocalRing R] : TwoSidedIdeal R :=
  mk' (nonunits R) (zero_mem_nonunits.mpr zero_ne_one)
    (fun {_ _} ha hb ↦ IsLocalRing.nonunits_add ha hb) (fun {_} ha ⟨u, hu⟩ ↦ ha ⟨-u, by simp [hu]⟩)
    (fun {r _} ha ⟨u, hu⟩ ↦ ha (isUnit_of_mul_eq_one_of_isLocalRing
      (b := (↑u⁻¹ : R) * r) (by rw [mul_assoc, ← hu, Units.inv_mul])).2)
    (fun {_ r} ha ⟨u, hu⟩ ↦ ha (isUnit_of_mul_eq_one_of_isLocalRing
      (a := r * (↑u⁻¹ : R)) (by rw [← mul_assoc, ← hu, Units.mul_inv])).1)
@[simp, grind =]
theorem mem_localMaximalIdeal {R : Type*} [Ring R] [IsLocalRing R] {x : R} :
    x ∈ localMaximalIdeal R ↔ ¬ IsUnit x :=
  (mem_mk' (nonunits R) _ _ _ _ _ x).trans mem_nonunits_iff
private theorem le_localMaximalIdeal_of_ne_top {R : Type*} [Ring R] [IsLocalRing R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊤) : I ≤ localMaximalIdeal R := fun x hx ↦
  mem_localMaximalIdeal.mpr fun ⟨u, hu⟩ ↦
    hI ((one_mem_iff I).mp (by simpa [← hu] using I.mul_mem_left (↑u⁻¹ : R) x hx))
/-- Whenever `localMaximalIdeal R` is nonzero, it is an essential two-sided ideal of `R`. -/
theorem isEssential_localMaximalIdeal_of_ne_bot {R : Type*} [Ring R] [IsLocalRing R]
    (hne : localMaximalIdeal R ≠ ⊥) : IsEssential (localMaximalIdeal R) :=
  isEssential_iff.mpr ⟨hne, fun I hI ↦ by
    by_cases hItop : I = ⊤
    · simpa [hItop] using hne
    · rwa [inf_eq_right.mpr (le_localMaximalIdeal_of_ne_top hItop)]⟩
/-- The unique maximal two-sided ideal `localMaximalIdeal R` of any local ring is an `M`-ideal. -/
theorem isMIdeal_localMaximalIdeal (R : Type*) [Ring R] [IsLocalRing R] :
    IsMIdeal (localMaximalIdeal R) := by
  classical exact if h : localMaximalIdeal R = ⊥ then h ▸ isMIdeal_bot
    else (isEssential_localMaximalIdeal_of_ne_bot h).isMIdeal
/-- Over a commutative local ring `R`, `(IsLocalRing.maximalIdeal R).toTwoSided` coincides with
`localMaximalIdeal R`. -/
theorem maximalIdeal_toTwoSided_eq_localMaximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    (IsLocalRing.maximalIdeal R).toTwoSided = localMaximalIdeal R := by
  ext x; simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
/-- Over a commutative local ring, `(IsLocalRing.maximalIdeal R).toTwoSided ≠ ⊥` is essential. -/
theorem isEssential_maximalIdeal_toTwoSided_of_ne_bot {R : Type*} [CommRing R] [IsLocalRing R]
    (hne : (IsLocalRing.maximalIdeal R).toTwoSided ≠ ⊥) :
    IsEssential (IsLocalRing.maximalIdeal R).toTwoSided := by
  rw [maximalIdeal_toTwoSided_eq_localMaximalIdeal] at hne ⊢
  exact isEssential_localMaximalIdeal_of_ne_bot hne
/-- Over a commutative local ring `R`, `(IsLocalRing.maximalIdeal R).toTwoSided` is an `M`-ideal. -/
theorem isMIdeal_maximalIdeal_toTwoSided (R : Type*) [CommRing R] [IsLocalRing R] :
    IsMIdeal (IsLocalRing.maximalIdeal R).toTwoSided := by
  rw [maximalIdeal_toTwoSided_eq_localMaximalIdeal]; exact isMIdeal_localMaximalIdeal R

/-- In a ring without zero divisors, a two-sided ideal is essential if and only if it is nonzero. -/
theorem isEssential_iff_ne_bot_of_noZeroDivisors {R : Type*} [NonUnitalNonAssocRing R]
    [NoZeroDivisors R] {J : TwoSidedIdeal R} : IsEssential J ↔ J ≠ ⊥ := by
  refine ⟨IsEssential.ne_bot, fun hJ ↦ isEssential_iff.mpr ⟨hJ, fun I hI ↦ ?_⟩⟩
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_ne_bot hI
  exact ne_bot_of_mem_ne_zero
    ((mem_inf R).mpr ⟨J.mul_mem_right x y hx, I.mul_mem_left x y hy⟩) (mul_ne_zero hx0 hy0)
/-- Every two-sided ideal of a ring without zero divisors is an `M`-ideal. -/
theorem isMIdeal_of_noZeroDivisors {R : Type*} [NonUnitalNonAssocRing R] [NoZeroDivisors R]
    (J : TwoSidedIdeal R) : IsMIdeal J := by
  classical exact if hJ : J = ⊥ then hJ ▸ isMIdeal_bot
    else (isEssential_iff_ne_bot_of_noZeroDivisors.mpr hJ).isMIdeal
/-- Every ideal of a commutative integral domain is an `M`-ideal as a two-sided ideal. -/
theorem isMIdeal_ideal_of_isDomain {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) :
    IsMIdeal I.toTwoSided := isMIdeal_of_noZeroDivisors I.toTwoSided

private theorem mem_span_singleton_of_comm {R : Type*} [Ring R] {e z : R}
    (hcomm : ∀ r : R, r * e = e * r) : z ∈ span ({e} : Set R) ↔ ∃ r : R, z = e * r := by
  let S : TwoSidedIdeal R := mk' {w : R | ∃ r : R, w = e * r} ⟨0, (mul_zero e).symm⟩
    (fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by rw [hr₁, hr₂, mul_add]⟩)
    (fun ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, mul_neg]⟩)
    (fun {s _} ⟨r, hr⟩ ↦ ⟨s * r, by rw [hr, ← mul_assoc, hcomm s, mul_assoc]⟩)
    (fun {_ s} ⟨r, hr⟩ ↦ ⟨r * s, by rw [hr, mul_assoc]⟩)
  have hspan : span ({e} : Set R) = S := le_antisymm
    (span_le.mpr (Set.singleton_subset_iff.mpr ((mem_mk' _ _ _ _ _ _ _).mpr ⟨1, (mul_one e).symm⟩)))
    fun w hw ↦ let ⟨r, hr⟩ := (mem_mk' _ _ _ _ _ _ w).mp hw
      hr ▸ (span ({e} : Set R)).mul_mem_right e r (subset_span rfl)
  rw [hspan]; exact mem_mk' _ _ _ _ _ _ z
private theorem span_zero_eq_bot_ring {R : Type*} [NonUnitalNonAssocRing R] :
    span ({(0 : R)} : Set R) = ⊥ :=
  eq_bot_iff.mpr (span_le.mpr (Set.singleton_subset_iff.mpr (⊥ : TwoSidedIdeal R).zero_mem))
/-- If `e ≠ 0` lies in the center of a `k`-algebra `R` (`k` a field) with `e * R ⊆ k • e`, then
`TwoSidedIdeal.span {e}` is minimal (`IsAtom`). -/
theorem isAtom_span_singleton_of_mem_center_algebra {k R : Type*} [Field k] [Ring R] [Algebra k R]
    {e : R} (he0 : e ≠ 0) (he : e ∈ Subalgebra.center k R)
    (hmin : ∀ x : R, ∃ c : k, e * x = c • e) : IsAtom (span ({e} : Set R)) := by
  refine ⟨ne_bot_of_mem_ne_zero (subset_span rfl) he0, fun J hJ ↦ by_contra fun hJne ↦ ?_⟩
  obtain ⟨z, hzJ, hz0⟩ := exists_mem_ne_zero_of_ne_bot hJne
  obtain ⟨r, rfl⟩ := (mem_span_singleton_of_comm (Subalgebra.mem_center_iff.mp he)).mp (hJ.le hzJ)
  obtain ⟨c, hc⟩ := hmin r
  have hc0 : c ≠ 0 := fun h0 ↦ hz0 (by rwa [h0, zero_smul] at hc)
  have hsmul : algebraMap k R c⁻¹ * (e * r) ∈ J := J.mul_mem_left _ _ hzJ
  rw [hc, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsmul
  exact hJ.not_ge (span_le.mpr (Set.singleton_subset_iff.mpr hsmul))
/-- If `e` lies in the center of a `k`-algebra `R` (`k` a field) with `e * R ⊆ k • e`, then
`TwoSidedIdeal.span {e}` is an `M`-ideal of `R`. -/
theorem isMIdeal_span_singleton_of_mem_center_algebra {k R : Type*} [Field k] [Ring R]
    [Algebra k R] {e : R} (he : e ∈ Subalgebra.center k R)
    (hmin : ∀ x : R, ∃ c : k, e * x = c • e) : IsMIdeal (span ({e} : Set R)) := by
  by_cases he0 : e = 0
  · rw [he0, span_zero_eq_bot_ring]; exact isMIdeal_bot
  · exact isMIdeal_of_isAtom (isAtom_span_singleton_of_mem_center_algebra he0 he hmin)
/-- If `e` is a central idempotent in a `k`-algebra `R` (`k` a field) with `e * R * e ⊆ k • e`,
then `TwoSidedIdeal.span {e}` is an `M`-ideal of `R`. -/
theorem isMIdeal_span_singleton_of_isIdempotentElem_mem_center_algebra {k R : Type*} [Field k]
    [Ring R] [Algebra k R] {e : R} (hidem : IsIdempotentElem e) (he : e ∈ Subalgebra.center k R)
    (hcorner : ∀ x : R, ∃ c : k, e * x * e = c • e) : IsMIdeal (span ({e} : Set R)) := by
  have hcomm := Subalgebra.mem_center_iff.mp he
  refine isMIdeal_span_singleton_of_mem_center_algebra he fun x ↦ ?_
  obtain ⟨c, hc⟩ := hcorner x
  exact ⟨c, by conv_lhs => rw [← hidem.eq]; rw [mul_assoc, ← hcomm x, ← mul_assoc, hc]⟩

/-- If `e ≠ 0` lies in the center of `R` and every nonzero `e * x` equals `u * e` for a unit `u`,
then `TwoSidedIdeal.span {e}` is minimal (`IsAtom`). -/
theorem isAtom_span_singleton_of_mem_center_isUnit {R : Type*} [Ring R] {e : R} (he0 : e ≠ 0)
    (he : e ∈ Subring.center R) (hunit : ∀ x : R, e * x = 0 ∨ ∃ u : Rˣ, e * x = (u : R) * e) :
    IsAtom (span ({e} : Set R)) := by
  refine ⟨ne_bot_of_mem_ne_zero (subset_span rfl) he0, fun J hJ ↦ by_contra fun hJne ↦ ?_⟩
  obtain ⟨z, hzJ, hz0⟩ := exists_mem_ne_zero_of_ne_bot hJne
  obtain ⟨r, rfl⟩ := (mem_span_singleton_of_comm (Subring.mem_center_iff.mp he)).mp (hJ.le hzJ)
  rcases hunit r with hr0 | ⟨u, hu⟩
  · exact hz0 hr0
  · have hmul : (↑u⁻¹ : R) * (e * r) ∈ J := J.mul_mem_left _ _ hzJ
    rw [hu, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact hJ.not_ge (span_le.mpr (Set.singleton_subset_iff.mpr hmul))
/-- If `e` lies in the center of `R` and every `e * x` is `0` or `u * e` (`u : Rˣ`), then
`TwoSidedIdeal.span {e}` is an `M`-ideal of `R`. -/
theorem isMIdeal_span_singleton_of_mem_center_isUnit {R : Type*} [Ring R] {e : R}
    (he : e ∈ Subring.center R) (hunit : ∀ x : R, e * x = 0 ∨ ∃ u : Rˣ, e * x = (u : R) * e) :
    IsMIdeal (span ({e} : Set R)) := by
  by_cases he0 : e = 0
  · rw [he0, span_zero_eq_bot_ring]; exact isMIdeal_bot
  · exact isMIdeal_of_isAtom (isAtom_span_singleton_of_mem_center_isUnit he0 he hunit)
/-- Variant for central unit-multiple generators with units drawn from `(Subring.center R)ˣ`. -/
theorem isMIdeal_span_singleton_of_mem_center_units_center {R : Type*} [Ring R] {e : R}
    (he : e ∈ Subring.center R)
    (hunit : ∀ x : R, e * x = 0 ∨ ∃ u : (Subring.center R)ˣ, e * x = (u : R) * e) :
    IsMIdeal (span ({e} : Set R)) :=
  isMIdeal_span_singleton_of_mem_center_isUnit he fun x ↦
    (hunit x).imp id fun ⟨u, hu⟩ ↦ ⟨Units.map (Subring.center R).subtype.toMonoidHom u, hu⟩
/-- Non-vacuity witness on `ℚ × ℤ`: `e = (1, 0)` satisfies the central-unit-multiple hypothesis in
`(Subring.center (ℚ × ℤ))ˣ` and generates an `M`-ideal. -/
theorem isMIdeal_span_fst_rat_prod_int :
    let e : ℚ × ℤ := (1, 0)
    e ∈ Subring.center (ℚ × ℤ) ∧
      (∀ x : ℚ × ℤ, e * x = 0 ∨ ∃ u : (Subring.center (ℚ × ℤ))ˣ, e * x = (u : ℚ × ℤ) * e) ∧
      IsMIdeal (span ({e} : Set (ℚ × ℤ))) := by
  have hcent (y : ℚ × ℤ) : y ∈ Subring.center (ℚ × ℤ) :=
    Subring.mem_center_iff.mpr fun z ↦ by ext <;> simp [mul_comm]
  have hunit : ∀ x : ℚ × ℤ, ((1 : ℚ), (0 : ℤ)) * x = 0 ∨
      ∃ u : (Subring.center (ℚ × ℤ))ˣ, ((1 : ℚ), (0 : ℤ)) * x = (u : ℚ × ℤ) * (1, 0) := fun ⟨q, _⟩ ↦
    if hq : q = 0 then Or.inl (by ext <;> simp [hq])
    else Or.inr ⟨⟨⟨(q, 1), hcent _⟩, ⟨(q⁻¹, 1), hcent _⟩,
      by ext <;> simp [mul_inv_cancel₀ hq], by ext <;> simp [inv_mul_cancel₀ hq]⟩, by ext <;> simp⟩
  exact ⟨hcent _, hunit, isMIdeal_span_singleton_of_mem_center_units_center (hcent _) hunit⟩

end Abundance

/-! ### 2. Quotient calculus: direct-summand preservation and `ℤ/(30)` counterexample -/

section QuotientCalculus

/-- The direct-summand hypothesis of `Proposition \ref{jk}` (`paper.tex`, line 244) cannot be
omitted: `(2)` is an `M`-ideal of `ℤ` containing `(30)`, yet `(2)/(30)` fails in `ℤ/(30)`. -/
theorem not_isMIdeal_quotient_int_two_mod_thirty :
    let J : TwoSidedIdeal ℤ := (Ideal.span {(2 : ℤ)}).toTwoSided
    let K : TwoSidedIdeal ℤ := (Ideal.span {(30 : ℤ)}).toTwoSided
    IsMIdeal J ∧ K ≤ J ∧ ¬ IsMIdeal (J.map (TwoSidedIdeal.Quotient.mk K)) := by
  intro J K; have hKJ : K ≤ J := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
    exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨15 * c, by ring⟩)
  refine ⟨isMIdeal_of_noZeroDivisors J, hKJ, fun hqM ↦ ?_⟩
  let q := TwoSidedIdeal.Quotient.mk K
  have hsurj : Function.Surjective q := TwoSidedIdeal.Quotient.mk_surjective K
  let spanZ (d : ℤ) : TwoSidedIdeal ℤ := (Ideal.span {d}).toTwoSided
  have hK_le (d : ℤ) : d ∣ 30 → ker q ≤ spanZ d := fun ⟨c, hc⟩ x hx ↦ by
    rw [TwoSidedIdeal.Quotient.ker_mk] at hx
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hx)
    exact Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ⟨c * t, by rw [← mul_assoc, ← hc]⟩)
  have hq_ne {a b m : ℤ} (ha : a ∣ m) (hb : b ∣ m) (hm : ¬ ((30 : ℤ) ∣ m)) :
      (spanZ a).map q ⊓ (spanZ b).map q ≠ ⊥ :=
    ne_bot_of_mem_ne_zero (x := q m) ((mem_inf _).mpr
      ⟨subset_span ⟨m, Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr ha), rfl⟩,
       subset_span ⟨m, Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr hb), rfl⟩⟩)
      fun h0 ↦ hm (Ideal.mem_span_singleton.mp
        (Ideal.mem_toTwoSided.mp (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp h0)))
  refine hqM.inf_ne_bot (hq_ne (a := 3) (b := 5) (m := 15) ⟨5, rfl⟩ ⟨3, rfl⟩ (by omega))
    (hq_ne (a := 2) (b := 3) (m := 6) ⟨3, rfl⟩ ⟨2, rfl⟩ (by omega))
    (hq_ne (a := 2) (b := 5) (m := 10) ⟨5, rfl⟩ ⟨2, rfl⟩ (by omega)) (eq_bot_iff.mpr fun y hy ↦ ?_)
  obtain ⟨x, rfl⟩ := hsurj y
  rcases (mem_inf _).mp hy with ⟨hxJ, hx12⟩; rcases (mem_inf _).mp hx12 with ⟨hx1, hx2⟩
  have hdvd {d : ℤ} (hd : d ∣ 30) (hqx : q x ∈ (spanZ d).map q) : d ∣ x := by
    rw [← mem_comap, comap_map_eq_self_of_ker_le q hsurj (hK_le d hd)] at hqx
    exact Ideal.mem_span_singleton.mp (Ideal.mem_toTwoSided.mp hqx)
  have hd2 := hdvd ⟨15, rfl⟩ hxJ; have hd3 := hdvd ⟨10, rfl⟩ hx1; have hd5 := hdvd ⟨6, rfl⟩ hx2
  exact (mem_bot _).mpr (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_toTwoSided.mpr (Ideal.mem_span_singleton.mpr (by omega : (30 : ℤ) ∣ x))))

private theorem comap_ne_bot_of_surjective {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    (f : F) (hf : Function.Surjective f) {M : TwoSidedIdeal S} (hM : M ≠ ⊥) : M.comap f ≠ ⊥ := by
  obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_ne_bot hM; obtain ⟨x, rfl⟩ := hf y
  exact ne_bot_of_mem_ne_zero ((mem_comap f).mpr hy) fun hx0 ↦ hy0 (by rw [hx0, map_zero])

/-- Pulling back an essential ideal along a surjective ring hom yields an essential ideal. -/
theorem IsEssential.comap_of_surjective {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    {L : TwoSidedIdeal S} (hL : IsEssential L) (f : F) (hf : Function.Surjective f) :
    IsEssential (L.comap f) := by
  refine isEssential_iff.mpr ⟨comap_ne_bot_of_surjective f hf hL.ne_bot, fun I hI ↦ ?_⟩
  by_cases hker : I ≤ ker f
  · rwa [inf_eq_right.mpr (hker.trans (comap_bot_eq_ker f ▸ comap_le_comap f bot_le))]
  · have ⟨a, haI, hfa⟩ : ∃ a ∈ I, f a ≠ 0 := by
      by_contra! h; exact hker fun x hx ↦ (mem_ker f).mpr (h x hx)
    obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_ne_bot
      (hL.inf_ne_bot (ne_bot_of_mem_ne_zero (I := I.map f) (subset_span ⟨a, haI, rfl⟩) hfa))
    rcases (mem_inf S).mp hy with ⟨hyL, hyI⟩
    obtain ⟨x, hxI, rfl⟩ := (mem_map_iff_of_surjective f hf).mp hyI
    exact ne_bot_of_mem_ne_zero ((mem_inf R).mpr ⟨(mem_comap f).mpr hyL, hxI⟩)
      fun hx0 ↦ hy0 (by rw [hx0, map_zero])
/-- Pulling back an essential two-sided ideal of `R ⧸ K` produces an essential ideal of `R`. -/
theorem IsEssential.comap_quotientMk {R : Type*} [NonUnitalRing R] {K : TwoSidedIdeal R}
    {L : TwoSidedIdeal (R ⧸ K)} (hL : IsEssential L) :
    IsEssential (L.comap (TwoSidedIdeal.Quotient.mk K)) :=
  hL.comap_of_surjective (TwoSidedIdeal.Quotient.mk K) (TwoSidedIdeal.Quotient.mk_surjective K)

/-- Surjective image of an `M`-ideal `J` disjoint from `ker f` is an `M`-ideal. -/
theorem IsMIdeal.map_of_surjective_of_disjoint {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    {J : TwoSidedIdeal R} (hJ : IsMIdeal J) (f : F) (hf : Function.Surjective f)
    (hdisj : Disjoint J (ker f)) : IsMIdeal (J.map f) := by
  rw [isMIdeal_iff_two']; intro I₁ I₂ h12 hJ1 hJ2
  have hpull {M : TwoSidedIdeal S} (hJM : J.map f ⊓ M ≠ ⊥) : J ⊓ M.comap f ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_ne_bot hJM
    rcases (mem_inf S).mp hy with ⟨hyJ, hyM⟩
    obtain ⟨x, hxJ, rfl⟩ := (mem_map_iff_of_surjective f hf).mp hyJ
    exact ne_bot_of_mem_ne_zero ((mem_inf R).mpr ⟨hxJ, (mem_comap f).mpr hyM⟩)
      fun hx0 ↦ hy0 (by rw [hx0, map_zero])
  have hL12 : I₁.comap f ⊓ I₂.comap f ≠ ⊥ := by
    rw [← comap_inf]; exact comap_ne_bot_of_surjective f hf h12
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot (hJ.inf_ne_bot hL12 (hpull hJ1) (hpull hJ2))
  rcases (mem_inf R).mp hx with ⟨hxJ, hx12⟩; rcases (mem_inf R).mp hx12 with ⟨hx1, hx2⟩
  refine ne_bot_of_mem_ne_zero (x := f x) ((mem_inf S).mpr ⟨subset_span ⟨x, hxJ, rfl⟩,
    (mem_inf S).mpr ⟨(mem_comap f).mp hx1, (mem_comap f).mp hx2⟩⟩) fun hfx0 ↦
    hx0 ((mem_bot R).mp (hdisj.eq_bot ▸ (mem_inf R).mpr ⟨hxJ, (mem_ker f).mpr hfx0⟩))
/-- Quotient image of an `M`-ideal `J` disjoint from `K` is an `M`-ideal of `R ⧸ K`. -/
theorem IsMIdeal.map_quotientMk_of_disjoint {R : Type*} [NonUnitalRing R]
    {J K : TwoSidedIdeal R} (hJ : IsMIdeal J) (hdisj : Disjoint J K) :
    IsMIdeal (J.map (TwoSidedIdeal.Quotient.mk K)) :=
  hJ.map_of_surjective_of_disjoint (TwoSidedIdeal.Quotient.mk K)
    (TwoSidedIdeal.Quotient.mk_surjective K) (by rwa [TwoSidedIdeal.Quotient.ker_mk])

/-- Direct-summand surjective quotient preservation (`Proposition \ref{jk}`): if `f : R → S` is
surjective, `J` is an `M`-ideal of `R` containing `ker f`, and `IsCompl (ker f) C`, then
`J.map f` is an `M`-ideal of `S`. -/
theorem IsMIdeal.map_of_surjective_of_isCompl {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [FunLike F R S] [NonUnitalRingHomClass F R S]
    {J C : TwoSidedIdeal R} (hJ : IsMIdeal J) (f : F) (hf : Function.Surjective f)
    (hker : ker f ≤ J) (hC : IsCompl (ker f) C) : IsMIdeal (J.map f) := by
  rw [isMIdeal_iff_two']; intro I₁ I₂ h12 hJ1 hJ2
  have h_inf_C {M : TwoSidedIdeal S} (hM : M ≠ ⊥) : M.comap f ⊓ C ≠ ⊥ := fun hbot ↦ by
    have hkerM : ker f ≤ M.comap f := comap_bot_eq_ker f ▸ comap_le_comap f bot_le
    have hmod : M.comap f = ker f := by
      calc M.comap f = (ker f ⊔ C) ⊓ M.comap f := by rw [hC.codisjoint.eq_top, top_inf_eq]
        _ = ker f ⊔ (C ⊓ M.comap f) := TwoSidedIdeal.sup_inf_assoc_of_le C hkerM
        _ = ker f := by rw [inf_comm, hbot, sup_bot_eq]
    exact hM (by rw [← map_comap_of_surjective f hf M, hmod, ← comap_bot_eq_ker f,
      map_comap_of_surjective f hf ⊥])
  have h12C : (I₁.comap f ⊓ C) ⊓ (I₂.comap f ⊓ C) ≠ ⊥ := by
    have h := h_inf_C h12
    rwa [comap_inf, show (I₁.comap f ⊓ I₂.comap f) ⊓ C = (I₁.comap f ⊓ C) ⊓ (I₂.comap f ⊓ C) by
      ext x; simp only [mem_inf]; tauto] at h
  have hJ1C : J ⊓ (I₁.comap f ⊓ C) ≠ ⊥ := by
    simpa [comap_inf, comap_map_eq_self_of_ker_le f hf hker, inf_assoc] using h_inf_C hJ1
  have hJ2C : J ⊓ (I₂.comap f ⊓ C) ≠ ⊥ := by
    simpa [comap_inf, comap_map_eq_self_of_ker_le f hf hker, inf_assoc] using h_inf_C hJ2
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot (hJ.inf_ne_bot h12C hJ1C hJ2C)
  rcases (mem_inf R).mp hx with ⟨hxJ, hx12⟩; rcases (mem_inf R).mp hx12 with ⟨hx1C, hx2C⟩
  rcases (mem_inf R).mp hx1C with ⟨hx1, hxC⟩; rcases (mem_inf R).mp hx2C with ⟨hx2, -⟩
  refine ne_bot_of_mem_ne_zero (x := f x) ((mem_inf S).mpr ⟨subset_span ⟨x, hxJ, rfl⟩,
    (mem_inf S).mpr ⟨(mem_comap f).mp hx1, (mem_comap f).mp hx2⟩⟩) fun hfx0 ↦
    hx0 ((mem_bot R).mp (hC.disjoint.eq_bot ▸ (mem_inf R).mpr ⟨(mem_ker f).mpr hfx0, hxC⟩))
/-- Direct-summand quotient preservation (`Proposition \ref{jk}`, `paper.tex`, lines 232–242):
if `IsMIdeal J`, `K ≤ J`, and `IsCompl K C`, then `J.map (Quotient.mk K)` is an `M`-ideal. -/
theorem IsMIdeal.map_quotientMk_of_isCompl {R : Type*} [NonUnitalRing R]
    {J K C : TwoSidedIdeal R} (hJ : IsMIdeal J) (hKJ : K ≤ J) (hC : IsCompl K C) :
    IsMIdeal (J.map (TwoSidedIdeal.Quotient.mk K)) :=
  hJ.map_of_surjective_of_isCompl (TwoSidedIdeal.Quotient.mk K)
    (TwoSidedIdeal.Quotient.mk_surjective K)
    ((TwoSidedIdeal.Quotient.ker_mk K).trans_le hKJ) (by rwa [TwoSidedIdeal.Quotient.ker_mk])
/-- Lattice criterion for quotient `M`-ideals (`K ≤ J`): `J.map (Quotient.mk K)` is `M`-ideal iff
every `L₁, L₂ ≥ K` meeting each other and `J` strictly above `K` satisfy `K < J ⊓ (L₁ ⊓ L₂)`. -/
theorem isMIdeal_map_quotientMk_iff {R : Type*} [NonUnitalRing R] {J K : TwoSidedIdeal R}
    (hKJ : K ≤ J) : IsMIdeal (J.map (TwoSidedIdeal.Quotient.mk K)) ↔
      ∀ ⦃L₁ L₂ : TwoSidedIdeal R⦄, K ≤ L₁ → K ≤ L₂ →
        K < L₁ ⊓ L₂ → K < J ⊓ L₁ → K < J ⊓ L₂ → K < J ⊓ (L₁ ⊓ L₂) := by
  let q := TwoSidedIdeal.Quotient.mk K; have hsurj := TwoSidedIdeal.Quotient.mk_surjective K
  have hker : ker q = K := TwoSidedIdeal.Quotient.ker_mk K
  have hle_c (M : TwoSidedIdeal (R ⧸ K)) : K ≤ M.comap q := fun x hx ↦
    (mem_comap q).mpr ((TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ M.zero_mem)
  have hne_c (M : TwoSidedIdeal (R ⧸ K)) : M ≠ ⊥ ↔ K < M.comap q := by
    rw [lt_iff_le_and_ne]; refine ⟨fun hM ↦ ⟨hle_c M, fun hEq ↦ hM ?_⟩, fun ⟨_, hne⟩ hM ↦ hne ?_⟩
    · rw [← map_comap_of_surjective q hsurj M, ← hEq]
      exact eq_bot_iff.mpr (span_le.mpr fun y ⟨x, hx, hy⟩ ↦
        (mem_bot _).mpr (hy ▸ TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx))
    · rw [hM, comap_bot_eq_ker, hker]
  have hJc : (J.map q).comap q = J := comap_map_eq_self_of_ker_le q hsurj (hker.trans_le hKJ)
  rw [isMIdeal_iff_two']
  refine ⟨fun h L₁ L₂ hKL₁ hKL₂ h12 hJ1 hJ2 ↦ ?_, fun h I₁ I₂ h12 hJ1 hJ2 ↦ ?_⟩
  · have hL₁ : (L₁.map q).comap q = L₁ := comap_map_eq_self_of_ker_le q hsurj (hker.trans_le hKL₁)
    have hL₂ : (L₂.map q).comap q = L₂ := comap_map_eq_self_of_ker_le q hsurj (hker.trans_le hKL₂)
    have hm := h ((hne_c (L₁.map q ⊓ L₂.map q)).mpr (by rwa [comap_inf, hL₁, hL₂]))
      ((hne_c (J.map q ⊓ L₁.map q)).mpr (by rwa [comap_inf, hJc, hL₁]))
      ((hne_c (J.map q ⊓ L₂.map q)).mpr (by rwa [comap_inf, hJc, hL₂]))
    rwa [hne_c, comap_inf, comap_inf, hJc, hL₁, hL₂] at hm
  · rw [hne_c, comap_inf, comap_inf, hJc]
    exact h (hle_c I₁) (hle_c I₂) (by rwa [← comap_inf, ← hne_c])
      (by rwa [← hJc, ← comap_inf, ← hne_c]) (by rwa [← hJc, ← comap_inf, ← hne_c])

end QuotientCalculus

/-! ### 3. Unitization calculus: raw Dorroh, field-algebra, and essential unitizations -/

section UnitizationCalculus

private theorem nsmul_mul_eq {R : Type*} [NonUnitalNonAssocRing R] (a b : R) :
    ∀ k : ℕ, (k • a) * b = k • (a * b)
  | 0 => by simp
  | k + 1 => by rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul, add_mul, nsmul_mul_eq a b k]
private theorem zsmul_mul_eq {R : Type*} [NonUnitalNonAssocRing R] (a b : R) :
    ∀ n : ℤ, (n • a) * b = n • (a * b)
  | (k : ℕ) => by simpa using nsmul_mul_eq a b k
  | Int.negSucc k => by rw [negSucc_zsmul, negSucc_zsmul, neg_mul, nsmul_mul_eq]

/-- Canonical embedding of `I : TwoSidedIdeal R` as `{0} × I` inside `Unitization ℤ R`. -/
def unitizationEmbedIdeal {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) :
    TwoSidedIdeal (Unitization ℤ R) :=
  mk' {z : Unitization ℤ R | z.fst = 0 ∧ z.snd ∈ I} ⟨rfl, I.zero_mem⟩
    (fun {_ _} ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦ ⟨by simp [hx1, hy1], by simpa using I.add_mem hx2 hy2⟩)
    (fun {_} ⟨hx1, hx2⟩ ↦ ⟨by simp [hx1], by simpa using I.neg_mem hx2⟩)
    (fun {r x} ⟨hx1, hx2⟩ ↦ ⟨by simp [hx1], by
      simp only [Unitization.snd_mul, hx1, zero_smul, add_zero]
      exact I.add_mem (I.zsmul_mem r.fst hx2) (I.mul_mem_left r.snd x.snd hx2)⟩)
    (fun {x r} ⟨hx1, hx2⟩ ↦ ⟨by simp [hx1], by
      simp only [Unitization.snd_mul, hx1, zero_smul, zero_add]
      exact I.add_mem (I.zsmul_mem r.fst hx2) (I.mul_mem_right x.snd r.snd hx2)⟩)

@[grind =] theorem mem_unitizationEmbedIdeal {R : Type*} [NonUnitalRing R]
    {I : TwoSidedIdeal R} {z : Unitization ℤ R} :
    z ∈ unitizationEmbedIdeal I ↔ z.fst = 0 ∧ z.snd ∈ I := by
  unfold unitizationEmbedIdeal; exact mem_mk' _ _ _ _ _ _ z

/-- Pullback of `J : TwoSidedIdeal (Unitization ℤ R)` along `Unitization.inrNonUnitalAlgHom ℤ R`. -/
def unitizationPullbackIdeal {R : Type*} [NonUnitalRing R] (J : TwoSidedIdeal (Unitization ℤ R)) :
    TwoSidedIdeal R := J.comap (Unitization.inrNonUnitalAlgHom ℤ R)
/-- Definitional expansion of `unitizationPullbackIdeal`. -/
theorem unitizationPullbackIdeal_def {R : Type*} [NonUnitalRing R]
    (J : TwoSidedIdeal (Unitization ℤ R)) :
    unitizationPullbackIdeal J = J.comap (Unitization.inrNonUnitalAlgHom ℤ R) := by rfl
@[simp, grind =] theorem mem_unitizationPullbackIdeal {R : Type*} [NonUnitalRing R]
    {J : TwoSidedIdeal (Unitization ℤ R)} {x : R} :
    x ∈ unitizationPullbackIdeal J ↔ (x : Unitization ℤ R) ∈ J := by
  rw [unitizationPullbackIdeal_def]; rfl
@[simp] theorem unitizationPullbackIdeal_unitizationEmbedIdeal {R : Type*} [NonUnitalRing R]
    (I : TwoSidedIdeal R) : unitizationPullbackIdeal (unitizationEmbedIdeal I) = I := by
  ext; simp [mem_unitizationEmbedIdeal]
@[simp] theorem unitizationEmbedIdeal_unitizationPullbackIdeal {R : Type*} [NonUnitalRing R]
    (J : TwoSidedIdeal (Unitization ℤ R)) :
    unitizationEmbedIdeal (unitizationPullbackIdeal J) = J ⊓ unitizationEmbedIdeal ⊤ := by
  ext z
  simp only [mem_unitizationEmbedIdeal, mem_unitizationPullbackIdeal, mem_inf, mem_top, and_true]
  exact ⟨fun ⟨hz0, hzs⟩ ↦ ⟨(by simpa [hz0] using Unitization.inl_fst_add_inr_snd_eq z) ▸ hzs, hz0⟩,
    fun ⟨hzJ, hz0⟩ ↦ ⟨hz0, (by simpa [hz0] using Unitization.inl_fst_add_inr_snd_eq z :
      ((z.snd : R) : Unitization ℤ R) = z).symm ▸ hzJ⟩⟩
@[simp] theorem unitizationEmbedIdeal_inf {R : Type*} [NonUnitalRing R] (I₁ I₂ : TwoSidedIdeal R) :
    unitizationEmbedIdeal (I₁ ⊓ I₂) = unitizationEmbedIdeal I₁ ⊓ unitizationEmbedIdeal I₂ := by
  ext z; simp only [mem_unitizationEmbedIdeal, mem_inf]; tauto
@[simp] theorem unitizationEmbedIdeal_eq_bot_iff {R : Type*} [NonUnitalRing R]
    {I : TwoSidedIdeal R} : unitizationEmbedIdeal I = ⊥ ↔ I = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ (mem_bot R).mpr ?_, fun h ↦ ?_⟩
  · exact congrArg (fun w : Unitization ℤ R ↦ w.snd) ((mem_bot _).mp
      (h ▸ mem_unitizationEmbedIdeal.mpr ⟨rfl, hx⟩) : ((x : R) : Unitization ℤ R) = 0)
  · subst h; ext z; simp only [mem_unitizationEmbedIdeal, mem_bot]
    exact ⟨fun ⟨h1, h2⟩ ↦ Unitization.ext h1 h2, fun h0 ↦ ⟨by simp [h0], by simp [h0]⟩⟩

private theorem isMIdeal_comap_of_embed {R S : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S]
    (mapI : TwoSidedIdeal R → TwoSidedIdeal S) (comapI : TwoSidedIdeal S → TwoSidedIdeal R)
    (hmono : ∀ ⦃A B : TwoSidedIdeal R⦄, A ≤ B → mapI A ≤ mapI B)
    (hmap_comap : ∀ J, mapI (comapI J) = J ⊓ mapI ⊤)
    (hinf : ∀ I₁ I₂, mapI (I₁ ⊓ I₂) = mapI I₁ ⊓ mapI I₂)
    (hbot : ∀ {I}, mapI I = ⊥ ↔ I = ⊥) {J : TwoSidedIdeal S} (hJ : IsMIdeal J) :
    IsMIdeal (comapI J) := by
  have h_eq (A : TwoSidedIdeal R) : J ⊓ mapI A = mapI (comapI J ⊓ A) := by
    rw [hinf, hmap_comap]; exact le_antisymm (le_inf (le_inf inf_le_left
      (inf_le_right.trans (hmono le_top))) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  rw [isMIdeal_iff_two']; intro I₁ I₂ h12 hJ1 hJ2
  have hm := hJ.inf_ne_bot (hinf I₁ I₂ ▸ hbot.not.mpr h12)
    (h_eq I₁ ▸ hbot.not.mpr hJ1) (h_eq I₂ ▸ hbot.not.mpr hJ2)
  rwa [← hinf, h_eq (I₁ ⊓ I₂), Ne, hbot] at hm

private theorem isMIdeal_iff_of_embed {R S : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S]
    (mapI : TwoSidedIdeal R → TwoSidedIdeal S) (comapI : TwoSidedIdeal S → TwoSidedIdeal R)
    (hmono : ∀ ⦃A B : TwoSidedIdeal R⦄, A ≤ B → mapI A ≤ mapI B)
    (hcomap_map : ∀ I, comapI (mapI I) = I) (hmap_comap : ∀ J, mapI (comapI J) = J ⊓ mapI ⊤)
    (hinf : ∀ I₁ I₂, mapI (I₁ ⊓ I₂) = mapI I₁ ⊓ mapI I₂)
    (hbot : ∀ {I}, mapI I = ⊥ ↔ I = ⊥) (hRtop : IsMIdeal (mapI ⊤)) (I : TwoSidedIdeal R) :
    IsMIdeal I ↔ IsMIdeal (mapI I) := by
  refine ⟨fun hI ↦ ?_, fun hMI ↦
    hcomap_map I ▸ isMIdeal_comap_of_embed mapI comapI hmono hmap_comap hinf hbot hMI⟩
  rw [isMIdeal_iff_two']; intro N₁ N₂ h12 hI1 hI2
  have hle : mapI I ≤ mapI ⊤ := hmono le_top
  have hP12 : comapI N₁ ⊓ comapI N₂ ≠ ⊥ := by
    rw [Ne, ← hbot, hinf, hmap_comap, hmap_comap, show (N₁ ⊓ mapI ⊤) ⊓ (N₂ ⊓ mapI ⊤) =
      mapI ⊤ ⊓ (N₁ ⊓ N₂) by ext z; simp only [mem_inf]; tauto]
    exact hRtop.inf_ne_bot h12
      (fun h0 ↦ hI1 (le_bot_iff.mp ((inf_le_inf_right N₁ hle).trans_eq h0)))
      (fun h0 ↦ hI2 (le_bot_iff.mp ((inf_le_inf_right N₂ hle).trans_eq h0)))
  have hIN {N : TwoSidedIdeal S} (hIN' : mapI I ⊓ N ≠ ⊥) : I ⊓ comapI N ≠ ⊥ := by
    rwa [Ne, ← hbot, hinf, hmap_comap, show mapI I ⊓ (N ⊓ mapI ⊤) = mapI I ⊓ N from le_antisymm
      (inf_le_inf_left _ inf_le_left) (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans hle)))]
  have hm := hI.inf_ne_bot hP12 (hIN hI1) (hIN hI2)
  rwa [Ne, ← hbot, hinf, hinf, hmap_comap, hmap_comap,
    show mapI I ⊓ ((N₁ ⊓ mapI ⊤) ⊓ (N₂ ⊓ mapI ⊤)) = mapI I ⊓ (N₁ ⊓ N₂) by
      ext z; simp only [mem_inf]; exact ⟨fun h ↦ ⟨h.1, h.2.1.1, h.2.2.1⟩,
        fun h ↦ ⟨h.1, ⟨h.2.1, hle h.1⟩, ⟨h.2.2, hle h.1⟩⟩⟩] at hm
/-- Pullback in the raw Dorroh unitization `Unitization ℤ R`: for every non-unital ring `R` and
every `M`-ideal `J` of `Unitization ℤ R`, `unitizationPullbackIdeal J` is an `M`-ideal of `R`. -/
theorem IsMIdeal.unitizationPullbackIdeal {R : Type*} [NonUnitalRing R]
    {J : TwoSidedIdeal (Unitization ℤ R)} (hJ : IsMIdeal J) :
    IsMIdeal (Papers.arxiv_2504_14829.unitizationPullbackIdeal J) :=
  isMIdeal_comap_of_embed unitizationEmbedIdeal
    Papers.arxiv_2504_14829.unitizationPullbackIdeal
    (fun _ _ h _ hz ↦ mem_unitizationEmbedIdeal.mpr
      ⟨(mem_unitizationEmbedIdeal.mp hz).1, h (mem_unitizationEmbedIdeal.mp hz).2⟩)
    unitizationEmbedIdeal_unitizationPullbackIdeal unitizationEmbedIdeal_inf
    unitizationEmbedIdeal_eq_bot_iff hJ

/-- Raw `Unitization ℤ R` essentiality: `0 × R` is essential iff `R` is nontrivial and no
element of `R` acts as two-sided multiplication by a nonzero integer `n`. -/
theorem isEssential_unitizationEmbedIdeal_top_iff {R : Type*} [NonUnitalRing R] :
    IsEssential (unitizationEmbedIdeal (⊤ : TwoSidedIdeal R)) ↔
      Nontrivial R ∧ ∀ n : ℤ, n ≠ 0 → ¬ ∃ e : R, ∀ x : R, n • x = e * x ∧ n • x = x * e := by
  refine ⟨fun hess ↦ ⟨?_, fun n hn ⟨e, he⟩ ↦ ?_⟩, fun ⟨⟨a, b, hab⟩, hno⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hz0⟩ := exists_mem_ne_zero_of_ne_bot hess.ne_bot
    exact ⟨⟨z.snd, 0, fun hs0 ↦ hz0 (Unitization.ext (mem_unitizationEmbedIdeal.mp hz).1 hs0)⟩⟩
  · let L : TwoSidedIdeal (Unitization ℤ R) :=
      mk' {z : Unitization ℤ R | ∃ k : ℤ, z.fst = k * n ∧ z.snd = -(k • e)} ⟨0, by simp, by simp⟩
        (fun ⟨k₁, hf₁, hs₁⟩ ⟨k₂, hf₂, hs₂⟩ ↦ ⟨k₁ + k₂,
          by rw [Unitization.fst_add, hf₁, hf₂, add_mul],
          by rw [Unitization.snd_add, hs₁, hs₂, add_zsmul]; abel⟩)
        (fun ⟨k, hf, hs⟩ ↦ ⟨-k, by rw [Unitization.fst_neg, hf, neg_mul],
          by rw [Unitization.snd_neg, hs, neg_zsmul, neg_neg]⟩)
        (fun {r z} ⟨k, hf, hs⟩ ↦ ⟨r.fst * k, by rw [Unitization.fst_mul, hf, mul_assoc], by
          rw [Unitization.snd_mul, hf, hs, zsmul_neg, ← mul_smul r.fst k e, mul_smul k n r.snd,
            (he r.snd).2, mul_neg, mul_smul_comm k r.snd e]; abel⟩)
        (fun {z r} ⟨k, hf, hs⟩ ↦ ⟨k * r.fst, by rw [Unitization.fst_mul, hf, mul_right_comm], by
          rw [Unitization.snd_mul, hf, hs, mul_smul k n r.snd, (he r.snd).1, zsmul_neg,
            ← mul_smul r.fst k e, mul_comm r.fst k, neg_mul, zsmul_mul_eq e r.snd k]; abel⟩)
    have hL_ne : L ≠ ⊥ := ne_bot_of_mem_ne_zero (x := Unitization.mk (n, -e))
      ((mem_mk' _ _ _ _ _ _ _).mpr ⟨1, (one_mul n).symm, by simp⟩)
      fun h0 ↦ hn (congrArg (fun w : Unitization ℤ R ↦ w.fst) h0)
    refine hess.inf_ne_bot hL_ne (eq_bot_iff.mpr fun z hz ↦ ?_)
    rcases (mem_inf _).mp hz with ⟨hzU, hzL⟩
    have hzf : z.fst = 0 := (mem_unitizationEmbedIdeal.mp hzU).1
    obtain ⟨k, hkf, hks⟩ := (mem_mk' _ _ _ _ _ _ z).mp hzL
    rw [(mul_eq_zero.mp (hkf.symm.trans hzf)).resolve_right hn, zero_zsmul, neg_zero] at hks
    exact (mem_bot _).mpr (Unitization.ext hzf hks)
  · have htop_ne : unitizationEmbedIdeal (⊤ : TwoSidedIdeal R) ≠ ⊥ :=
      ne_bot_of_mem_ne_zero (x := ((a - b : R) : Unitization ℤ R))
        (mem_unitizationEmbedIdeal.mpr ⟨rfl, mem_top R⟩)
        fun h0 ↦ sub_ne_zero.mpr hab (congrArg (fun w : Unitization ℤ R ↦ w.snd) h0)
    refine isEssential_iff.mpr ⟨htop_ne, fun I hI hdisj ↦ ?_⟩
    obtain ⟨z, hzI, hz0⟩ := exists_mem_ne_zero_of_ne_bot hI
    have hzf : z.fst ≠ 0 := fun hf0 ↦ hz0 ((mem_bot _).mp
      (hdisj ▸ (mem_inf _).mpr ⟨mem_unitizationEmbedIdeal.mpr ⟨hf0, mem_top R⟩, hzI⟩))
    refine hno z.fst hzf ⟨-z.snd, fun x ↦ ⟨?_, ?_⟩⟩
    · have hs := congrArg (fun w : Unitization ℤ R ↦ w.snd) ((mem_bot _).mp (hdisj ▸
        (mem_inf _).mpr ⟨mem_unitizationEmbedIdeal.mpr ⟨by simp, mem_top R⟩,
          I.mul_mem_right z (x : Unitization ℤ R) hzI⟩))
      simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr, zero_smul,
        add_zero, Unitization.snd_zero] at hs; rwa [neg_mul, eq_neg_iff_add_eq_zero]
    · have hs := congrArg (fun w : Unitization ℤ R ↦ w.snd) ((mem_bot _).mp (hdisj ▸
        (mem_inf _).mpr ⟨mem_unitizationEmbedIdeal.mpr ⟨by simp, mem_top R⟩,
          I.mul_mem_left (x : Unitization ℤ R) z hzI⟩))
      simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr, zero_smul,
        zero_add, Unitization.snd_zero] at hs; rwa [mul_neg, eq_neg_iff_add_eq_zero]

/-- Raw Dorroh equivalence: whenever `unitizationEmbedIdeal ⊤` is an `M`-ideal of
`Unitization ℤ R`, `IsMIdeal I ↔ IsMIdeal (unitizationEmbedIdeal I)`. -/
theorem isMIdeal_iff_isMIdeal_unitizationEmbedIdeal {R : Type*} [NonUnitalRing R]
    (hRtop : IsMIdeal (unitizationEmbedIdeal (⊤ : TwoSidedIdeal R))) (I : TwoSidedIdeal R) :
    IsMIdeal I ↔ IsMIdeal (unitizationEmbedIdeal I) :=
  isMIdeal_iff_of_embed unitizationEmbedIdeal unitizationPullbackIdeal
    (fun _ _ h _ hz ↦ mem_unitizationEmbedIdeal.mpr
      ⟨(mem_unitizationEmbedIdeal.mp hz).1, h (mem_unitizationEmbedIdeal.mp hz).2⟩)
    unitizationPullbackIdeal_unitizationEmbedIdeal
    unitizationEmbedIdeal_unitizationPullbackIdeal unitizationEmbedIdeal_inf
    unitizationEmbedIdeal_eq_bot_iff hRtop I

/-- In `Unitization ℤ R`, when `0 × R` is an `M`-ideal, the `M`-ideals of `R` are precisely
the intersections with `R` of the `M`-ideals of `Unitization ℤ R`. -/
theorem setOf_isMIdeal_eq_range_unitizationPullbackIdeal {R : Type*} [NonUnitalRing R]
    (hRtop : IsMIdeal (unitizationEmbedIdeal (⊤ : TwoSidedIdeal R))) :
    {I : TwoSidedIdeal R | IsMIdeal I} =
      Set.range (fun J : {J : TwoSidedIdeal (Unitization ℤ R) // IsMIdeal J} ↦
        unitizationPullbackIdeal J.1) := by
  ext I; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  exact ⟨fun hI ↦ ⟨unitizationEmbedIdeal I,
      (isMIdeal_iff_isMIdeal_unitizationEmbedIdeal hRtop I).mp hI,
      unitizationPullbackIdeal_unitizationEmbedIdeal I⟩,
    fun ⟨_, hJ, hEq⟩ ↦ hEq ▸ hJ.unitizationPullbackIdeal⟩

/-- Field-algebra unitization essentiality (`k` field): `ker (Unitization.fstHom k R)` is
essential in `Unitization k R` iff `R` is nontrivial and has no two-sided identity. -/
theorem isEssential_ker_unitization_fstHom_iff {k R : Type*} [Field k] [NonUnitalRing R]
    [Module k R] [IsScalarTower k R R] [SMulCommClass k R R] :
    IsEssential (ker (Unitization.fstHom k R)) ↔
      Nontrivial R ∧ ¬ ∃ e : R, ∀ x : R, e * x = x ∧ x * e = x := by
  refine ⟨fun hess ↦ ⟨?_, fun ⟨e, he⟩ ↦ ?_⟩, fun ⟨⟨a, b, hab⟩, hno⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hz0⟩ := exists_mem_ne_zero_of_ne_bot hess.ne_bot
    exact ⟨⟨z.snd, 0, fun hs0 ↦ hz0 (Unitization.ext ((mem_ker _).mp hz) hs0)⟩⟩
  · let L : TwoSidedIdeal (Unitization k R) :=
      mk' {z : Unitization k R | z.snd = -(z.fst • e)} (by simp)
        (fun {x y} hx hy ↦ by change (x + y).snd = -((x + y).fst • e); rw [Unitization.snd_add,
          Unitization.fst_add, hx, hy, add_smul]; abel)
        (fun {x} hx ↦ by change (-x).snd = -((-x).fst • e); rw [Unitization.snd_neg,
          Unitization.fst_neg, hx, neg_smul, neg_neg])
        (fun {r z} hz ↦ by change (r * z).snd = -((r * z).fst • e); rw [Unitization.snd_mul,
          Unitization.fst_mul, hz, smul_neg, mul_smul, mul_neg, mul_smul_comm, (he r.snd).2]; abel)
        (fun {z r} hz ↦ by change (z * r).snd = -((z * r).fst • e); rw [Unitization.snd_mul,
          Unitization.fst_mul, hz, smul_neg, mul_comm z.fst r.fst, mul_smul, neg_mul,
          smul_mul_assoc, (he r.snd).1]; abel)
    have hL_ne : L ≠ ⊥ := ne_bot_of_mem_ne_zero (x := Unitization.mk (1, -e))
      ((mem_mk' _ _ _ _ _ _ _).mpr (by simp))
      fun h0 ↦ one_ne_zero (congrArg (fun w : Unitization k R ↦ w.fst) h0)
    refine hess.inf_ne_bot hL_ne (eq_bot_iff.mpr fun z hz ↦ ?_)
    rcases (mem_inf _).mp hz with ⟨hzK, hzL⟩; have hzf : z.fst = 0 := (mem_ker _).mp hzK
    have hzs : z.snd = -(z.fst • e) := (mem_mk' _ _ _ _ _ _ z).mp hzL
    rw [hzf, zero_smul, neg_zero] at hzs; exact (mem_bot _).mpr (Unitization.ext hzf hzs)
  · have hker_ne : ker (Unitization.fstHom k R) ≠ ⊥ :=
      ne_bot_of_mem_ne_zero (x := ((a - b : R) : Unitization k R)) ((mem_ker _).mpr rfl)
        fun h0 ↦ sub_ne_zero.mpr hab (congrArg (fun w : Unitization k R ↦ w.snd) h0)
    refine isEssential_iff.mpr ⟨hker_ne, fun I hI hdisj ↦ ?_⟩
    obtain ⟨z, hzI, hz0⟩ := exists_mem_ne_zero_of_ne_bot hI
    have hzf : z.fst ≠ 0 := fun hf0 ↦
      hz0 ((mem_bot _).mp (hdisj ▸ (mem_inf _).mpr ⟨(mem_ker _).mpr hf0, hzI⟩))
    refine hno ⟨-(z.fst⁻¹ • z.snd), fun x ↦ ⟨?_, ?_⟩⟩
    · have hs := congrArg (fun w : Unitization k R ↦ w.snd) ((mem_bot _).mp (hdisj ▸
        (mem_inf _).mpr ⟨(mem_ker _).mpr (by simp), I.mul_mem_right z (x : Unitization k R) hzI⟩))
      simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr, zero_smul,
        add_zero, Unitization.snd_zero] at hs
      rw [neg_mul, smul_mul_assoc, eq_neg_of_add_eq_zero_right hs, smul_neg, neg_neg,
        inv_smul_smul₀ hzf]
    · have hs := congrArg (fun w : Unitization k R ↦ w.snd) ((mem_bot _).mp (hdisj ▸
        (mem_inf _).mpr ⟨(mem_ker _).mpr (by simp), I.mul_mem_left (x : Unitization k R) z hzI⟩))
      simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr, zero_smul,
        zero_add, Unitization.snd_zero] at hs
      rw [mul_neg, mul_smul_comm, eq_neg_of_add_eq_zero_right hs, smul_neg, neg_neg,
        inv_smul_smul₀ hzf]

/-- Canonical non-unital ring homomorphism from `R` into `(Unitization ℤ R) ⧸ K`. -/
def essentialUnitizationHom {R : Type*} [NonUnitalRing R]
    (K : TwoSidedIdeal (Unitization ℤ R)) : R →ₙ+* (Unitization ℤ R) ⧸ K where
  toFun x := TwoSidedIdeal.Quotient.mk K (x : Unitization ℤ R)
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp
theorem essentialUnitizationHom_apply {R : Type*} [NonUnitalRing R]
    (K : TwoSidedIdeal (Unitization ℤ R)) (x : R) :
    essentialUnitizationHom K x = TwoSidedIdeal.Quotient.mk K (x : Unitization ℤ R) := by rfl
/-- The image of `I : TwoSidedIdeal R` under `essentialUnitizationHom K` is a two-sided ideal. -/
theorem mem_map_essentialUnitizationHom_iff {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} {I : TwoSidedIdeal R} {z : (Unitization ℤ R) ⧸ K} :
    z ∈ I.map (essentialUnitizationHom K) ↔ ∃ x ∈ I, essentialUnitizationHom K x = z := by
  let ι := essentialUnitizationHom K; let M : TwoSidedIdeal ((Unitization ℤ R) ⧸ K) :=
    mk' {w | ∃ x ∈ I, ι x = w} ⟨0, I.zero_mem, map_zero ι⟩
      (fun ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩ ↦ ⟨a + b, I.add_mem ha hb, by rw [map_add, hae, hbe]⟩)
      (fun ⟨a, ha, hae⟩ ↦ ⟨-a, I.neg_mem ha, by rw [map_neg, hae]⟩)
      (fun {y _} ⟨a, ha, hae⟩ ↦ by
        obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective K y
        refine ⟨r.fst • a + r.snd * a, I.add_mem (I.zsmul_mem r.fst ha) (I.mul_mem_left _ _ ha),
          ?_⟩
        have hm : (r * (a : Unitization ℤ R)) =
            ((r.fst • a + r.snd * a : R) : Unitization ℤ R) :=
          Unitization.ext (by simp) (by
            simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr,
              zero_smul, add_zero])
        dsimp only [ι] at hae ⊢
        rw [← hae, essentialUnitizationHom_apply, essentialUnitizationHom_apply, ← map_mul, hm])
      (fun {_ y} ⟨a, ha, hae⟩ ↦ by
        obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective K y
        refine ⟨r.fst • a + a * r.snd, I.add_mem (I.zsmul_mem r.fst ha) (I.mul_mem_right _ _ ha),
          ?_⟩
        have hm : ((a : Unitization ℤ R) * r) =
            ((r.fst • a + a * r.snd : R) : Unitization ℤ R) :=
          Unitization.ext (by simp) (by
            simp only [Unitization.snd_mul, Unitization.fst_inr, Unitization.snd_inr,
              zero_smul, zero_add])
        dsimp only [ι] at hae ⊢
        rw [← hae, essentialUnitizationHom_apply, essentialUnitizationHom_apply, ← map_mul, hm])
  have hmap : I.map ι = M := le_antisymm
    (span_le.mpr fun w ⟨x, hx, hxw⟩ ↦ (mem_mk' _ _ _ _ _ _ w).mpr ⟨x, hx, hxw⟩)
    fun w hw ↦ let ⟨x, hx, hxw⟩ := (mem_mk' _ _ _ _ _ _ w).mp hw; hxw ▸ subset_span ⟨x, hx, rfl⟩
  rw [hmap]; exact mem_mk' _ _ _ _ _ _ z

/-- If `K ⊓ unitizationEmbedIdeal ⊤ = ⊥`, then `essentialUnitizationHom K` is injective. -/
theorem essentialUnitizationHom_injective {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥) :
    Function.Injective (essentialUnitizationHom K) := fun x y hxy ↦ by
  have hK : ((x - y : R) : Unitization ℤ R) ∈ K := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
    (by rw [← essentialUnitizationHom_apply, map_sub, hxy, sub_self])
  exact sub_eq_zero.mp (Unitization.inr_injective ((mem_bot _).mp
    (hdisj ▸ (mem_inf _).mpr ⟨hK, mem_unitizationEmbedIdeal.mpr ⟨rfl, mem_top R⟩⟩)))
/-- Pulling back `I.map (essentialUnitizationHom K)` recovers `I` when `K ⊓ 0 × R = ⊥`. -/
theorem comap_map_essentialUnitizationHom {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    (I : TwoSidedIdeal R) :
    (I.map (essentialUnitizationHom K)).comap (essentialUnitizationHom K) = I := by
  ext x; rw [mem_comap, mem_map_essentialUnitizationHom_iff]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦ essentialUnitizationHom_injective hdisj hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
/-- Mapping back `J.comap (essentialUnitizationHom K)` equals `J ⊓ ⊤.map ι`. -/
@[simp] theorem map_comap_essentialUnitizationHom {R : Type*} [NonUnitalRing R]
    (K : TwoSidedIdeal (Unitization ℤ R)) (J : TwoSidedIdeal ((Unitization ℤ R) ⧸ K)) :
    (J.comap (essentialUnitizationHom K)).map (essentialUnitizationHom K) =
      J ⊓ (⊤ : TwoSidedIdeal R).map (essentialUnitizationHom K) := by
  ext z; simp only [mem_map_essentialUnitizationHom_iff, mem_comap, mem_inf, mem_top, true_and]
  exact ⟨fun ⟨x, hxJ, hxz⟩ ↦ ⟨hxz ▸ hxJ, ⟨x, hxz⟩⟩, fun ⟨hzJ, x, hxz⟩ ↦ ⟨x, hxz ▸ hzJ, hxz⟩⟩
/-- Mapping along an injective `essentialUnitizationHom K` preserves binary intersections. -/
theorem map_essentialUnitizationHom_inf {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    (I₁ I₂ : TwoSidedIdeal R) : (I₁ ⊓ I₂).map (essentialUnitizationHom K) =
      I₁.map (essentialUnitizationHom K) ⊓ I₂.map (essentialUnitizationHom K) := by
  ext z; simp only [mem_map_essentialUnitizationHom_iff, mem_inf]
  exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxz⟩ ↦ ⟨⟨x, hx1, hxz⟩, ⟨x, hx2, hxz⟩⟩,
    fun ⟨⟨x₁, hx₁, hxz₁⟩, ⟨_, hx₂, hxz₂⟩⟩ ↦ ⟨x₁,
      ⟨hx₁, essentialUnitizationHom_injective hdisj (hxz₁.trans hxz₂.symm) ▸ hx₂⟩, hxz₁⟩⟩
/-- When `K ⊓ unitizationEmbedIdeal ⊤ = ⊥`, `I.map (essentialUnitizationHom K) = ⊥ ↔ I = ⊥`. -/
theorem map_essentialUnitizationHom_eq_bot_iff {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    {I : TwoSidedIdeal R} : I.map (essentialUnitizationHom K) = ⊥ ↔ I = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ (mem_bot R).mpr ?_,
    fun h ↦ by rw [h, TwoSidedIdeal.map_bot]⟩
  refine essentialUnitizationHom_injective hdisj ?_
  rw [map_zero]
  exact (mem_bot _).mp (h ▸ mem_map_essentialUnitizationHom_iff.mpr ⟨x, hx, rfl⟩)

/-- Zorn existence of an ideal `K` in `Unitization ℤ R` maximal disjoint from `0 × R`. -/
theorem exists_maximal_disjoint_unitizationEmbedIdeal (R : Type*) [NonUnitalRing R] :
    ∃ K : TwoSidedIdeal (Unitization ℤ R), K ⊓ unitizationEmbedIdeal ⊤ = ⊥ ∧
      ∀ L, K ≤ L → L ⊓ unitizationEmbedIdeal ⊤ = ⊥ → L = K := by
  let U := unitizationEmbedIdeal (⊤ : TwoSidedIdeal R)
  let 𝒞 : Set (TwoSidedIdeal (Unitization ℤ R)) := {K | K ⊓ U = ⊥}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒞, ∀ z ∈ c, z ≤ ub := fun c hcsub hch ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
    · exact ⟨⊥, bot_inf_eq U, by simp⟩
    · let W : TwoSidedIdeal (Unitization ℤ R) := mk' {x | ∃ K ∈ c, x ∈ K} ⟨K₀, hK₀, K₀.zero_mem⟩
        (fun ⟨K₁, hK₁, hx₁⟩ ⟨K₂, hK₂, hy₂⟩ ↦ let ⟨K₃, hK₃, h13, h23⟩ := hch.directedOn K₁ hK₁ K₂ hK₂
          ⟨K₃, hK₃, K₃.add_mem (h13 hx₁) (h23 hy₂)⟩)
        (fun ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.neg_mem hx⟩)
        (fun {r x} ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.mul_mem_left r x hx⟩)
        (fun {x r} ⟨K, hK, hx⟩ ↦ ⟨K, hK, K.mul_mem_right x r hx⟩)
      have hmemW (x : Unitization ℤ R) : x ∈ W ↔ ∃ K ∈ c, x ∈ K := mem_mk' _ _ _ _ _ _ x
      refine ⟨W, eq_bot_iff.mpr fun x hx ↦ ?_, fun z hz x hx ↦ (hmemW x).mpr ⟨z, hz, hx⟩⟩
      rcases (mem_inf _).mp hx with ⟨hxW, hxU⟩; obtain ⟨K, hKc, hxK⟩ := (hmemW x).mp hxW
      exact hcsub hKc ▸ (mem_inf _).mpr ⟨hxK, hxU⟩
  obtain ⟨K, hK⟩ := zorn_le₀ 𝒞 hchain
  exact ⟨K, hK.1, fun L hKL hL ↦ le_antisymm (hK.2 hL hKL) hKL⟩
/-- Chosen maximal two-sided ideal of `Unitization ℤ R` disjoint from `0 × R`. -/
noncomputable def essentialUnitizationKernel (R : Type*) [NonUnitalRing R] :
    TwoSidedIdeal (Unitization ℤ R) :=
      Classical.choose (exists_maximal_disjoint_unitizationEmbedIdeal R)
/-- Disjointness of `essentialUnitizationKernel R` from `unitizationEmbedIdeal ⊤`. -/
theorem essentialUnitizationKernel_inf_eq_bot (R : Type*) [NonUnitalRing R] :
    essentialUnitizationKernel R ⊓ unitizationEmbedIdeal ⊤ = ⊥ :=
  (Classical.choose_spec (exists_maximal_disjoint_unitizationEmbedIdeal R)).1
/-- Maximality of `essentialUnitizationKernel R` among ideals disjoint from `0 × R`. -/
theorem essentialUnitizationKernel_maximal (R : Type*) [NonUnitalRing R]
    {L : TwoSidedIdeal (Unitization ℤ R)} (hKL : essentialUnitizationKernel R ≤ L)
    (hL : L ⊓ unitizationEmbedIdeal ⊤ = ⊥) : L = essentialUnitizationKernel R :=
  (Classical.choose_spec (exists_maximal_disjoint_unitizationEmbedIdeal R)).2 L hKL hL
/-- Essential Dorroh unitization `R¹ = D(R) / K` of a non-unital ring `R`. -/
@[expose] noncomputable def essentialUnitization (R : Type*) [NonUnitalRing R] : Type _ :=
  Unitization ℤ R ⧸ essentialUnitizationKernel R

/-- Canonical unital ring structure on the essential Dorroh unitization `essentialUnitization R`. -/
noncomputable instance instRingEssentialUnitization (R : Type*) [NonUnitalRing R] :
    Ring (essentialUnitization R) :=
  @TwoSidedIdeal.Quotient.ring (Unitization ℤ R) Unitization.instRing
    (essentialUnitizationKernel R)

/-- Canonical surjective unital quotient map `Unitization ℤ R →+* essentialUnitization R`. -/
noncomputable def essentialUnitizationMk (R : Type*) [NonUnitalRing R] :
    Unitization ℤ R →+* essentialUnitization R where
  toFun x := TwoSidedIdeal.Quotient.mk (essentialUnitizationKernel R) x
  map_one' := TwoSidedIdeal.Quotient.mk_one (essentialUnitizationKernel R)
  map_mul' _ _ := map_mul _ _ _
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _
/-- `essentialUnitizationMk R` is surjective onto `essentialUnitization R`. -/
theorem essentialUnitizationMk_surjective (R : Type*) [NonUnitalRing R] :
    Function.Surjective (essentialUnitizationMk R) := fun y ↦
  TwoSidedIdeal.Quotient.mk_surjective (essentialUnitizationKernel R) y
/-- The kernel of `essentialUnitizationMk R` is `essentialUnitizationKernel R`. -/
theorem ker_essentialUnitizationMk (R : Type*) [NonUnitalRing R] :
    ker (essentialUnitizationMk R).toNonUnitalRingHom = essentialUnitizationKernel R := by
  ext x
  rw [mem_ker]
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem

/-- Canonical non-unital ring embedding `R →ₙ+* essentialUnitization R`. -/
noncomputable def essentialUnitizationEmbed (R : Type*) [NonUnitalRing R] :
    R →ₙ+* essentialUnitization R :=
  essentialUnitizationHom (essentialUnitizationKernel R)
/-- `essentialUnitizationEmbed R` acts via `essentialUnitizationMk R` on `(x : Unitization ℤ R)`. -/
theorem essentialUnitizationEmbed_apply (R : Type*) [NonUnitalRing R] (x : R) :
    essentialUnitizationEmbed R x = essentialUnitizationMk R (x : Unitization ℤ R) := by
  rfl
/-- The canonical embedding `essentialUnitizationEmbed R : R →ₙ+* essentialUnitization R`
is injective. -/
theorem essentialUnitizationEmbed_injective (R : Type*) [NonUnitalRing R] :
    Function.Injective (essentialUnitizationEmbed R) :=
  essentialUnitizationHom_injective (essentialUnitizationKernel_inf_eq_bot R)
/-- Membership characterization for images of ideals along `essentialUnitizationEmbed R`. -/
theorem mem_map_essentialUnitizationEmbed_iff {R : Type*} [NonUnitalRing R]
    {I : TwoSidedIdeal R} {z : essentialUnitization R} :
    z ∈ I.map (essentialUnitizationEmbed R) ↔ ∃ x ∈ I, essentialUnitizationEmbed R x = z :=
  mem_map_essentialUnitizationHom_iff
/-- Pulling back `I.map (essentialUnitizationEmbed R)` along `essentialUnitizationEmbed R`
recovers `I`. -/
theorem comap_map_essentialUnitizationEmbed {R : Type*} [NonUnitalRing R] (I : TwoSidedIdeal R) :
    (I.map (essentialUnitizationEmbed R)).comap (essentialUnitizationEmbed R) = I :=
  comap_map_essentialUnitizationHom (essentialUnitizationKernel_inf_eq_bot R) I
/-- Mapping back `J.comap (essentialUnitizationEmbed R)` equals `J ⊓ ⊤.map _`. -/
@[simp] theorem map_comap_essentialUnitizationEmbed {R : Type*} [NonUnitalRing R]
    (J : TwoSidedIdeal (essentialUnitization R)) :
    (J.comap (essentialUnitizationEmbed R)).map (essentialUnitizationEmbed R) =
      J ⊓ (⊤ : TwoSidedIdeal R).map (essentialUnitizationEmbed R) :=
  map_comap_essentialUnitizationHom (essentialUnitizationKernel R) J
/-- `essentialUnitizationEmbed R` preserves binary intersections of two-sided ideals. -/
theorem map_essentialUnitizationEmbed_inf {R : Type*} [NonUnitalRing R]
    (I₁ I₂ : TwoSidedIdeal R) : (I₁ ⊓ I₂).map (essentialUnitizationEmbed R) =
      I₁.map (essentialUnitizationEmbed R) ⊓ I₂.map (essentialUnitizationEmbed R) :=
  map_essentialUnitizationHom_inf (essentialUnitizationKernel_inf_eq_bot R) I₁ I₂
/-- An ideal `I` of `R` maps to `⊥` in `essentialUnitization R` iff `I = ⊥`. -/
theorem map_essentialUnitizationEmbed_eq_bot_iff {R : Type*} [NonUnitalRing R]
    {I : TwoSidedIdeal R} : I.map (essentialUnitizationEmbed R) = ⊥ ↔ I = ⊥ :=
  map_essentialUnitizationHom_eq_bot_iff (essentialUnitizationKernel_inf_eq_bot R)

/-- For any ideal `K` maximal disjoint from `0 × R` and nontrivial `R`, the canonical image of `R`
in `(Unitization ℤ R) ⧸ K` is an essential two-sided ideal. -/
theorem isEssential_map_essentialUnitizationHom_top {R : Type*} [NonUnitalRing R] [Nontrivial R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    (hmax : ∀ L, K ≤ L → L ⊓ unitizationEmbedIdeal ⊤ = ⊥ → L = K) :
    IsEssential ((⊤ : TwoSidedIdeal R).map (essentialUnitizationHom K)) := by
  let ι := essentialUnitizationHom K; let q := TwoSidedIdeal.Quotient.mk K
  refine isEssential_iff.mpr ⟨(map_essentialUnitizationHom_eq_bot_iff hdisj).not.mpr top_ne_bot,
    fun M hM hMdisj ↦ hM ?_⟩
  let L : TwoSidedIdeal (Unitization ℤ R) := M.comap q
  have hKL : K ≤ L := fun x hx ↦
    (mem_comap q).mpr ((TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ M.zero_mem)
  have hLdisj : L ⊓ unitizationEmbedIdeal ⊤ = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
    rcases (mem_inf _).mp hz with ⟨hzL, hzU⟩
    have hzf : z.fst = 0 := (mem_unitizationEmbedIdeal.mp hzU).1
    have hzM : ι z.snd ∈ M := (mem_comap q).mp ((show ((z.snd : R) : Unitization ℤ R) = z by
      simpa [hzf] using Unitization.inl_fst_add_inr_snd_eq z).symm ▸ hzL)
    have hztop : ι z.snd ∈ (⊤ : TwoSidedIdeal R).map ι :=
      mem_map_essentialUnitizationHom_iff.mpr ⟨z.snd, mem_top R, rfl⟩
    exact (mem_bot _).mpr (Unitization.ext hzf (essentialUnitizationHom_injective hdisj
      (((mem_bot _).mp (hMdisj ▸ (mem_inf _).mpr ⟨hztop, hzM⟩)).trans (map_zero ι).symm)))
  rw [← map_comap_of_surjective q (TwoSidedIdeal.Quotient.mk_surjective K) M]
  change L.map q = ⊥; rw [hmax L hKL hLdisj]
  exact eq_bot_iff.mpr (span_le.mpr fun _ ⟨_, hx, hy⟩ ↦
    (mem_bot _).mpr (hy ▸ TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx))
/-- Any nontrivial non-unital ring `R` embeds as an essential ideal in `essentialUnitization R`. -/
theorem essentialUnitization_isEssential (R : Type*) [NonUnitalRing R] [Nontrivial R] :
    IsEssential ((⊤ : TwoSidedIdeal R).map (essentialUnitizationEmbed R)) :=
  isEssential_map_essentialUnitizationHom_top (essentialUnitizationKernel_inf_eq_bot R)
    (fun _ ↦ essentialUnitizationKernel_maximal R)
/-- For `K` maximal disjoint from `0 × R`, `R` maps to an `M`-ideal in `(Unitization ℤ R) ⧸ K`. -/
theorem isMIdeal_map_essentialUnitizationHom_top {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    (hmax : ∀ L, K ≤ L → L ⊓ unitizationEmbedIdeal ⊤ = ⊥ → L = K) :
    IsMIdeal ((⊤ : TwoSidedIdeal R).map (essentialUnitizationHom K)) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [show (⊤ : TwoSidedIdeal R) = ⊥ from eq_bot_iff.mpr fun x _ ↦
      (mem_bot R).mpr (@Subsingleton.elim R hsub x 0), TwoSidedIdeal.map_bot]; exact isMIdeal_bot
  · exact (@isEssential_map_essentialUnitizationHom_top R _ hnt K hdisj hmax).isMIdeal
/-- For every `[NonUnitalRing R]`, the image of `R` in `essentialUnitization R` is an `M`-ideal. -/
theorem essentialUnitization_isMIdeal (R : Type*) [NonUnitalRing R] :
    IsMIdeal ((⊤ : TwoSidedIdeal R).map (essentialUnitizationEmbed R)) :=
  isMIdeal_map_essentialUnitizationHom_top (essentialUnitizationKernel_inf_eq_bot R)
    (fun _ ↦ essentialUnitizationKernel_maximal R)

/-- Pullback along `essentialUnitizationHom K` preserves `M`-ideals when `K ⊓ 0 × R = ⊥`. -/
theorem isMIdeal_comap_essentialUnitizationHom_of_isMIdeal {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    {J : TwoSidedIdeal ((Unitization ℤ R) ⧸ K)} (hJ : IsMIdeal J) :
    IsMIdeal (J.comap (essentialUnitizationHom K)) :=
  isMIdeal_comap_of_embed (TwoSidedIdeal.map (essentialUnitizationHom K))
    (TwoSidedIdeal.comap (essentialUnitizationHom K)) (fun _ _ h ↦ TwoSidedIdeal.map_mono _ h)
    (map_comap_essentialUnitizationHom K) (map_essentialUnitizationHom_inf hdisj)
    (map_essentialUnitizationHom_eq_bot_iff hdisj) hJ
/-- `M`-ideal equivalence along `essentialUnitizationHom K` (`Corollary \ref{uni}`, `paper.tex`,
lines 257–262): `IsMIdeal I ↔ IsMIdeal (I.map (essentialUnitizationHom K))`. -/
theorem isMIdeal_iff_isMIdeal_map_essentialUnitizationHom {R : Type*} [NonUnitalRing R]
    {K : TwoSidedIdeal (Unitization ℤ R)} (hdisj : K ⊓ unitizationEmbedIdeal ⊤ = ⊥)
    (hmax : ∀ L, K ≤ L → L ⊓ unitizationEmbedIdeal ⊤ = ⊥ → L = K)
    (I : TwoSidedIdeal R) : IsMIdeal I ↔ IsMIdeal (I.map (essentialUnitizationHom K)) :=
  isMIdeal_iff_of_embed (TwoSidedIdeal.map (essentialUnitizationHom K))
    (TwoSidedIdeal.comap (essentialUnitizationHom K)) (fun _ _ h ↦ TwoSidedIdeal.map_mono _ h)
    (comap_map_essentialUnitizationHom hdisj) (map_comap_essentialUnitizationHom K)
    (map_essentialUnitizationHom_inf hdisj) (map_essentialUnitizationHom_eq_bot_iff hdisj)
    (isMIdeal_map_essentialUnitizationHom_top hdisj hmax) I
/-- Pullback along `essentialUnitizationEmbed R` preserves `M`-ideals. -/
theorem isMIdeal_comap_essentialUnitizationEmbed_of_isMIdeal {R : Type*} [NonUnitalRing R]
    {J : TwoSidedIdeal (essentialUnitization R)} (hJ : IsMIdeal J) :
    IsMIdeal (J.comap (essentialUnitizationEmbed R)) :=
  isMIdeal_comap_essentialUnitizationHom_of_isMIdeal (essentialUnitizationKernel_inf_eq_bot R) hJ
/-- `M`-ideal equivalence along `essentialUnitizationEmbed R` (`Corollary \ref{uni}`, `paper.tex`,
lines 257–262): `IsMIdeal I ↔ IsMIdeal (I.map (essentialUnitizationEmbed R))`. -/
theorem isMIdeal_iff_isMIdeal_map_essentialUnitizationEmbed {R : Type*} [NonUnitalRing R]
    (I : TwoSidedIdeal R) : IsMIdeal I ↔ IsMIdeal (I.map (essentialUnitizationEmbed R)) :=
  isMIdeal_iff_isMIdeal_map_essentialUnitizationHom (essentialUnitizationKernel_inf_eq_bot R)
    (fun _ ↦ essentialUnitizationKernel_maximal R) I
/-- `Corollary \ref{uni}` (`paper.tex:257–262`): `M`-ideals of `R¹` in `R` are images from `R`. -/
theorem setOf_isMIdeal_essentialUnitization_le_range (R : Type*) [NonUnitalRing R] :
    {J : TwoSidedIdeal (essentialUnitization R) |
        IsMIdeal J ∧ J ≤ (⊤ : TwoSidedIdeal R).map (essentialUnitizationEmbed R)} =
      Set.range (fun I : {I : TwoSidedIdeal R // IsMIdeal I} ↦
        I.1.map (essentialUnitizationEmbed R)) := by
  ext J; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨hJ, hle⟩ ↦ ⟨J.comap (essentialUnitizationEmbed R),
      isMIdeal_comap_essentialUnitizationEmbed_of_isMIdeal hJ,
      by rw [map_comap_essentialUnitizationEmbed, inf_eq_left.mpr hle]⟩,
    fun ⟨I, hI, hEq⟩ ↦ ⟨hEq ▸ (isMIdeal_iff_isMIdeal_map_essentialUnitizationEmbed I).mp hI,
      hEq ▸ TwoSidedIdeal.map_mono _ le_top⟩⟩
/-- `Corollary \ref{uni}` (`paper.tex:257–262`): `M`-ideals of `R` are `comap`s from `R¹`. -/
theorem setOf_isMIdeal_eq_range_comap_essentialUnitization (R : Type*) [NonUnitalRing R] :
    {I : TwoSidedIdeal R | IsMIdeal I} =
      Set.range (fun J : {J : TwoSidedIdeal (essentialUnitization R) // IsMIdeal J} ↦
        J.1.comap (essentialUnitizationEmbed R)) := by
  ext I; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
  exact ⟨fun hI ↦ ⟨I.map (essentialUnitizationEmbed R),
      (isMIdeal_iff_isMIdeal_map_essentialUnitizationEmbed I).mp hI,
      comap_map_essentialUnitizationEmbed I⟩,
    fun ⟨_, hJ, hEq⟩ ↦ hEq ▸ isMIdeal_comap_essentialUnitizationEmbed_of_isMIdeal hJ⟩

/-- The non-unital ring `2ℤ` of even integers realized as a `NonUnitalSubring` of `ℤ`. -/
abbrev evenIntRing : Type := (Ideal.span {(2 : ℤ)}).toTwoSided.toNonUnitalSubring
/-- Witness: `2ℤ × 2ℤ` has no identity yet embeds as an essential `M`-ideal in `R¹`. -/
theorem essentialUnitization_evenInt_prod_witness :
    (¬ ∃ u : evenIntRing × evenIntRing, ∀ x : evenIntRing × evenIntRing, u * x = x ∧ x * u = x) ∧
      Function.Injective (essentialUnitizationEmbed (evenIntRing × evenIntRing)) ∧
      IsEssential ((⊤ : TwoSidedIdeal (evenIntRing × evenIntRing)).map
        (essentialUnitizationEmbed (evenIntRing × evenIntRing))) ∧
      IsMIdeal ((⊤ : TwoSidedIdeal (evenIntRing × evenIntRing)).map
        (essentialUnitizationEmbed (evenIntRing × evenIntRing))) := by
  let twoEven : evenIntRing :=
    ⟨2, mem_toNonUnitalSubring.mpr (Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl))⟩
  have hnouni : ¬ ∃ u : evenIntRing × evenIntRing,
      ∀ x : evenIntRing × evenIntRing, u * x = x ∧ x * u = x := fun ⟨u, hu⟩ ↦ by
    have hmul : u.1.1 * 2 = 2 := congrArg (fun p ↦ p.1.1) (hu (twoEven, 0)).1
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
      (Ideal.mem_toTwoSided.mp (mem_toNonUnitalSubring.mp u.1.2)); omega
  have hnt : Nontrivial (evenIntRing × evenIntRing) := ⟨⟨(twoEven, 0), 0, fun h0 ↦ absurd
    (by simpa [twoEven] using congrArg (fun p : evenIntRing × evenIntRing ↦ p.1.1) h0)
    (by decide : (2 : ℤ) ≠ 0)⟩⟩
  exact ⟨hnouni, essentialUnitizationEmbed_injective (evenIntRing × evenIntRing),
    @essentialUnitization_isEssential (evenIntRing × evenIntRing) _ hnt,
    essentialUnitization_isMIdeal _⟩

end UnitizationCalculus

/-! ### 4. Socle characterization via extended cardinality of minimal ideals -/

section Socle

/-- The two-sided socle `Soc(R)` of `R`, defined as `sSup {I : TwoSidedIdeal R | IsAtom I}`. -/
def ringSocle (R : Type*) [NonUnitalNonAssocRing R] : TwoSidedIdeal R :=
  sSup {I : TwoSidedIdeal R | IsAtom I}
/-- Definitional expansion of `ringSocle`. -/
theorem ringSocle_def (R : Type*) [NonUnitalNonAssocRing R] :
    ringSocle R = sSup {I : TwoSidedIdeal R | IsAtom I} := by rfl
/-- Every minimal two-sided ideal lies in every essential ideal (`ringSocle R ≤ ⨅ J, J`). -/
theorem ringSocle_le_iInf_isEssential {R : Type*} [NonUnitalNonAssocRing R] :
    ringSocle R ≤ ⨅ J : {J : TwoSidedIdeal R // IsEssential J}, J.1 := by
  rw [ringSocle_def]; refine sSup_le fun I hI ↦ le_iInf fun ⟨J, hJ⟩ ↦ ?_
  rcases hI.le_iff.mp (inf_le_left (b := J)) with hbot | hEq
  · exact absurd (inf_comm J I ▸ hbot) (hJ.inf_ne_bot hI.ne_bot)
  · exact inf_eq_left.mp hEq
/-- If `R` has at most one minimal two-sided ideal (`encard ≤ 1`), `ringSocle R` is an `M`-ideal. -/
theorem isMIdeal_ringSocle_of_encard_le_one {R : Type*} [NonUnitalNonAssocRing R]
    (h : {I : TwoSidedIdeal R | IsAtom I}.encard ≤ 1) : IsMIdeal (ringSocle R) := by
  rw [ringSocle_def]; rcases Set.encard_le_one_iff_eq.mp h with hemp | ⟨I₀, hsing⟩
  · rw [hemp, sSup_empty]; exact isMIdeal_bot
  · have hI₀ : IsAtom I₀ := hsing.symm.subset (Set.mem_singleton I₀)
    rw [hsing, sSup_singleton]; exact isMIdeal_of_isAtom hI₀
/-- If `2 ≤ {I | IsAtom I}.encard`, `ringSocle R` is an `M`-ideal iff it is essential. -/
theorem isMIdeal_ringSocle_iff_isEssential_of_two_le_encard {R : Type*} [NonUnitalNonAssocRing R]
    (h : 2 ≤ {I : TwoSidedIdeal R | IsAtom I}.encard) :
    IsMIdeal (ringSocle R) ↔ IsEssential (ringSocle R) := by
  refine ⟨fun hm ↦ ?_, IsEssential.isMIdeal⟩
  rcases isMIdeal_iff_isEssential_or_isRelativelyIrreducible.mp hm with hess | hirr
  · exact hess
  · obtain ⟨I₁, I₂, hI₁, hI₂, hne⟩ :=
      Set.one_lt_encard_iff.mp ((by decide : (1 : ℕ∞) < 2).trans_le h)
    have hdisj : I₁ ⊓ I₂ = ⊥ := (hI₁.le_iff.mp (inf_le_left (b := I₂))).resolve_right fun hEq ↦
      hne ((hI₂.le_iff.mp (inf_eq_left.mp hEq)).resolve_left hI₁.ne_bot)
    rw [ringSocle_def] at hirr
    exact False.elim (hirr.inf_ne_bot (le_sSup hI₁) (le_sSup hI₂) hI₁.ne_bot hI₂.ne_bot hdisj)

end Socle

end Papers.arxiv_2504_14829
