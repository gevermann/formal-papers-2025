module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, Varadharaj Ravi
   Srinivasan, "A note on internality of certain differential systems", arXiv:2509.02439,
   https://arxiv.org/abs/2509.02439, DOI: https://doi.org/10.4153/S0008439526101787. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02439.AlmostInternalConstants
public import PaperLib.FieldTheory.DifferentialGalois.AutonomousConstant
public import PaperLib.FieldTheory.DifferentialGalois.SkewExponentialDescent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.FieldTheory.DifferentialGalois.AutonomousDerivation
import PaperLib.FieldTheory.DifferentialGalois.RationalDifferential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# Internality of Autonomous Skew-Exponential Systems (`arXiv:2509.02439`)

This module formalizes Theorem 4 (`\label{thm-aut}`, lines 177–210) and the specialization note
recovering Jin–Moosa Theorem B (`PKVRS_IC.tex:212`) from Partha Kumbhakar and Varadharaj Ravi
Srinivasan, *A note on internality of certain differential systems* (`arXiv:2509.02439`), together
with an intended-domain non-vacuity check and a compiling counterexample showing that the
omission of `m ≠ 0` (and `v ≠ 0`) in Condition `(ii)` of the paper's statement admits false
positives:

1. **`autonomous_skewExp_almostInternal_iff`**: over a characteristic-zero algebraically closed
   constant field `(C, 0)` with universal differential extension `(U, D_U)` and rational
   functions `f, g : RatFunc C` (`f ≠ 0`), the system `x' = f(x), y' = g(x) y`
   (`skewExpSystem f g`) is almost internal to the constants if and only if:
   - `(i)` either `f⁻¹ = RatFunc.deriv u` for some `u : RatFunc C`, or
     `f⁻¹ = RatFunc.C c / u * RatFunc.deriv u` for some `c : C` (`c ≠ 0`) and `u : RatFunc C`
     (`u ≠ 0`); and
   - `(ii)` `(RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v` for some nonzero integer
     `m : ℤ` (`m ≠ 0`), `b : C`, and nonzero `v : RatFunc C` (`v ≠ 0`).
   Notice that the source's hypothesis `g ≠ 0` is mathematically redundant and omitted (as `g = 0`
   already satisfies `(ii)` with `m = 1, b = 0, v = 1` and makes `y` constant).
2. **`jin_moosa_thmB_specialization`**: the specialization `g = RatFunc.X` (`x' = f(x), y' = x y`).
3. **`unrepaired_condition_ii_counterexample_m_zero`**: over `C = AlgebraicClosure ℚ` with
   `f = RatFunc.X` and `g = RatFunc.X`, both `(i)` (`c = 1, u = RatFunc.X`) and the unrepaired
   `(ii)` (allowing `m = 0`, satisfied by `m = 0, b = 0, v = 1 ≠ 0`) hold, yet
   `skewExpSystem RatFunc.X RatFunc.X` is not almost internal to the constants.
4. **`autonomous_skewExp_nonvacuity_witness`**: joint intended-domain satisfaction of all
   hypotheses and both sides of the equivalence on `C = AlgebraicClosure ℚ, f = RatFunc.X, g = 1`.

## Main declarations

* `Papers.arxiv_2509_02439.autonomous_skewExp_almostInternal_iff`
* `Papers.arxiv_2509_02439.jin_moosa_thmB_specialization`
* `Papers.arxiv_2509_02439.unrepaired_condition_ii_counterexample_m_zero`
* `Papers.arxiv_2509_02439.autonomous_skewExp_nonvacuity_witness`

## Source correspondence

Corresponds to `PKVRS_IC.tex`, lines 177–212.

## Formalization Notes

* `PKVRS_IC.tex:188` (`\label{thm-aut}`, Condition `(ii)`): states `m ∈ ℤ` and `v ∈ C(x)` without
  requiring `m ≠ 0` (and `v ≠ 0`); repaired in `autonomous_skewExp_almostInternal_iff` by adding
  `m ≠ 0` and `v ≠ 0`, with counterexample `unrepaired_condition_ii_counterexample_m_zero`.
* `PKVRS_IC.tex:209`: the converse proof mentions `t = y^m / v` satisfying `t' = b t` for some
  `d ∈ C`, where the derivative coefficient is `-b` rather than `b` (`d` is a typo for `b`).
-/

public section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2509_02439

noncomputable section

universe u

section Helpers

private lemma deriv_evalTranscendental_C {k C U : Type*} [CommRing k] [Field C] [Field U]
    [Algebra k C] [Algebra k U] [Algebra C U]
    {D_U : Derivation k U U} (hCU : ∀ a : C, D_U (algebraMap C U a) = 0)
    {f : RatFunc C} {x : U} (hx : Transcendental C x)
    (hDx : D_U x = Derivation.evalTranscendentalHom hx f) (r : RatFunc C) :
    D_U (Derivation.evalTranscendentalHom hx r) =
      Derivation.evalTranscendentalHom hx (RatFunc.deriv r * f) := by
  have h1 := Derivation.apply_evalTranscendentalHom (D_M := (0 : Derivation k C C))
    (fun a ↦ by simp [hCU a]) hx f hDx r
  rw [h1]
  congr 1
  calc Derivation.autonRatFuncDeriv (0 : Derivation k C C) f r
      = Derivation.autonRatFuncDeriv (0 : Derivation k C C) f
          (RatFunc.mapFieldHom (RingHom.id C) r) := by rw [RatFunc.mapFieldHom_id]
    _ = f * RatFunc.mapFieldHom (RingHom.id C) (RatFunc.deriv r) :=
        Derivation.autonRatFuncDeriv_of_const_coeffs (RingHom.id C) (0 : Derivation k C C)
          (fun _ ↦ rfl) f r
    _ = RatFunc.deriv r * f := by rw [RatFunc.mapFieldHom_id, mul_comm]

private lemma transcendental_of_deriv_ne_zero {k C U : Type*} [CommRing k] [Field C] [CharZero C]
    [Field U] [Algebra k C] [Algebra k U] [Algebra C U]
    {D_U : Derivation k U U} (hCU : ∀ a : C, D_U (algebraMap C U a) = 0)
    {s : U} (hDs : D_U s ≠ 0) : Transcendental C s := by
  rintro ⟨p, hp0, hp⟩
  let P : C[X] := minpoly C s
  have hs_int : IsIntegral C s := IsAlgebraic.isIntegral ⟨p, hp0, hp⟩
  have hP_eval : Polynomial.aeval s P = 0 := minpoly.aeval C s
  have hP'_ne : Polynomial.aeval s P.derivative ≠ 0 :=
    (minpoly.irreducible hs_int).separable.aeval_derivative_ne_zero hP_eval
  have h1 := congrArg D_U hP_eval
  rw [map_zero] at h1
  have h2 := Derivation.apply_aeval_eq_polyMapCoeffs (0 : Derivation k C C) D_U
    (fun a ↦ by simp [hCU a]) s P
  have h0 : (0 : Derivation k C C).polyMapCoeffs P = 0 := by
    ext n
    simp
  rw [h2, h0, map_zero, zero_add] at h1
  exact hDs ((mul_eq_zero.mp h1).resolve_left hP'_ne)

private lemma isAlgebraic_of_evalTranscendentalHom_eq {C U : Type*} [Field C] [Field U]
    [Algebra C U] {x : U} (hx : Transcendental C x) (u : RatFunc C)
    (hs_tr : Transcendental C (Derivation.evalTranscendentalHom hx u)) :
    IsAlgebraic C⟮Derivation.evalTranscendentalHom hx u⟯ x := by
  let s : U := Derivation.evalTranscendentalHom hx u
  let L : IntermediateField C U := C⟮s⟯
  let sL : L := IntermediateField.AdjoinSimple.gen C s
  let Q : L[X] := u.num.map (algebraMap C L) - Polynomial.C sL * u.denom.map (algebraMap C L)
  have hQ0 : Q ≠ 0 := by
    intro h0
    obtain ⟨d, hd⟩ := Polynomial.support_nonempty.mpr u.denom_ne_zero
    have hcoeff_den : u.denom.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hd
    have hcoeff0 := congrArg (fun p : L[X] ↦ p.coeff d) h0
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_zero] at hcoeff0
    have hcoeff_U := congrArg L.val hcoeff0
    simp only [map_sub, map_mul] at hcoeff_U
    have hs_eq : s = algebraMap C U (u.num.coeff d / u.denom.coeff d) := by
      rw [map_div₀]
      apply eq_div_of_mul_eq ((map_ne_zero (algebraMap C U)).mpr hcoeff_den)
      change s * algebraMap C U (u.denom.coeff d) = algebraMap C U (u.num.coeff d)
      exact (sub_eq_zero.mp hcoeff_U).symm
    exact hs_tr (by change IsAlgebraic C s; rw [hs_eq]; exact isAlgebraic_algebraMap _)
  refine ⟨Q, hQ0, ?_⟩
  have hcomp : (algebraMap L U).comp (algebraMap C L) = algebraMap C U := RingHom.ext fun _ ↦ rfl
  have hQ_eval : (Polynomial.aeval x Q : U) =
      Polynomial.aeval x u.num - s * Polynomial.aeval x u.denom := by
    simp only [Q, map_sub, map_mul, Polynomial.aeval_C]
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map,
      hcomp]
    rfl
  rw [hQ_eval]
  have hs_div : s = Polynomial.aeval x u.num / Polynomial.aeval x u.denom :=
    Derivation.evalTranscendentalHom_eq_div hx u
  have hden0 : Polynomial.aeval x u.denom ≠ 0 := fun h0 ↦ hx ⟨u.denom, u.denom_ne_zero, h0⟩
  rw [hs_div, div_mul_cancel₀ _ hden0, sub_self]

private lemma isAlgebraic_of_pow_eq_isAlgebraic {L U : Type*} [Field L] [Field U] [Algebra L U]
    {k : ℕ} (hk : 0 < k) {z y : U} (hz : IsAlgebraic L z) (hy : y ^ k = z) :
    IsAlgebraic L y := by
  have _ : Algebra.IsAlgebraic L L⟮z⟯ := IntermediateField.isAlgebraic_adjoin fun _ hw ↦ by
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact hz.isIntegral
  have hy_Lz : IsAlgebraic L⟮z⟯ y := by
    refine ⟨Polynomial.X ^ k - Polynomial.C ⟨z, IntermediateField.mem_adjoin_simple_self L z⟩,
      ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : L⟮z⟯[X] ↦ p.coeff k) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, hk.ne'] at hc
    · simp [hy]
  exact hy_Lz.restrictScalars L

private lemma isAlgebraic_of_zpow_isAlgebraic {L U : Type*} [Field L] [Field U] [Algebra L U]
    {m : ℤ} (hm : m ≠ 0) {y : U} (hym : IsAlgebraic L (y ^ m)) :
    IsAlgebraic L y := by
  let k : ℕ := m.natAbs
  have hk : 0 < k := Int.natAbs_pos.mpr hm
  by_cases hm_nonneg : 0 ≤ m
  · have hm_eq : m = (k : ℤ) := (Int.natAbs_of_nonneg hm_nonneg).symm
    have hym' : IsAlgebraic L (y ^ k) := by simpa [hm_eq] using hym
    exact isAlgebraic_of_pow_eq_isAlgebraic hk hym' rfl
  · have hm_neg : m ≤ 0 := by omega
    have hm_eq : -m = (k : ℤ) := (Int.ofNat_natAbs_of_nonpos hm_neg).symm
    have hym_inv : IsAlgebraic L (y ^ k) := by
      have hinv : (y ^ m)⁻¹ = y ^ k := by rw [← zpow_neg, hm_eq, zpow_natCast]
      exact hinv ▸ hym.inv
    exact isAlgebraic_of_pow_eq_isAlgebraic hk hym_inv rfl

private lemma isAlgebraic_of_le_intermediateField {C U : Type*} [Field C] [Field U] [Algebra C U]
    {L₁ L₂ : IntermediateField C U} (hle : L₁ ≤ L₂) {z : U} (hz : IsAlgebraic L₁ z) :
    IsAlgebraic L₂ z := by
  obtain ⟨p, hp0, hp⟩ := hz
  let φ : L₁ →+* L₂ := (IntermediateField.inclusion hle).toRingHom
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).mpr hp0,
    ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hp

private lemma evalTranscendentalHom_mem_adjoin {C U : Type*} [Field C] [Field U] [Algebra C U]
    {L : IntermediateField C U} {x : U} (hx : Transcendental C x) (hxL : x ∈ L) (r : RatFunc C) :
    Derivation.evalTranscendentalHom hx r ∈ L := by
  have haeval_mem : ∀ p : C[X], Polynomial.aeval x p ∈ L := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact L.mul_mem (L.algebraMap_mem a) (pow_mem hxL n)
  rw [Derivation.evalTranscendentalHom_eq_div]
  exact L.div_mem (haeval_mem r.num) (haeval_mem r.denom)

end Helpers

section ForwardAndConverse

private lemma autonomous_skewExp_forward
    {k : Type*} {C U : Type u} [CommRing k] [Field C] [CharZero C] [IsAlgClosed C] [Field U]
    [Algebra k C] [Algebra k U] [Algebra C U] [IsScalarTower k C U]
    {D_U : Derivation k U U} (hU : (0 : Derivation k C C).IsUniversalDiffExtension D_U)
    (f g : RatFunc C) (hf0 : f ≠ 0)
    (h_almost : IsAlmostInternalToConstants (K := C) D_U (skewExpSystem f g)) :
    ((∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
      (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧ f⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) ∧
      ∃ (m : ℤ) (b : C) (v : RatFunc C), m ≠ 0 ∧ v ≠ 0 ∧
        (RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v := by
  classical
  obtain ⟨M, hM_diff, hM_fg, hprop⟩ :=
    prop_ddaac_almostInternal_twoVar hU.extends (skewExpSystem f g) h_almost
  let _ : IsScalarTower k M U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_M : Derivation k M M := hM_diff.restrictDerivation
  have hMU : ∀ a : M, D_U (algebraMap M U a) = algebraMap M U (D_M a) := fun _ ↦ rfl
  have hCM : ∀ a : C, D_M (algebraMap C M a) = 0 := fun a ↦
    (algebraMap M U).injective <| by
      rw [← hMU, ← IsScalarTower.algebraMap_apply C M U, hU.extends, zero_apply, map_zero,
        map_zero]
  obtain ⟨xy, hxy_M⟩ := exists_genericSolution_over hU hM_diff hM_fg (skewExpSystem f g)
  let x : U := xy 0
  let y : U := xy 1
  have hxy_eq : ![x, y] = xy := by
    ext i
    fin_cases i <;> rfl
  have hxy_M' : IsGenericSolution (K := M) D_U
      (mapODESystem (algebraMap C M) (skewExpSystem f g)) ![x, y] :=
    hxy_eq ▸ hxy_M
  let f_M : RatFunc M := RatFunc.mapFieldHom (algebraMap C M) f
  let g_M : RatFunc M := RatFunc.mapFieldHom (algebraMap C M) g
  have hmap_sys : mapODESystem (algebraMap C M) (skewExpSystem f g) =
      skewExpSystem f_M g_M :=
    mapODESystem_skewExpSystem (algebraMap C M) f g
  rw [hmap_sys, isGenericSolution_skewExpSystem_iff] at hxy_M'
  obtain ⟨hx_tr, hy_tr, hDx, hDy⟩ := hxy_M'
  have hDx_C : D_U x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom :=
    hDx.trans ((Derivation.evalTranscendentalHom_eq_div hx_tr f_M).symm.trans
      (Derivation.evalTranscendentalHom_mapFieldHom hx_tr f))
  have hDy_C : D_U y = (Polynomial.aeval x g.num / Polynomial.aeval x g.denom) * y := by
    rw [hDy, ← Derivation.evalTranscendentalHom_eq_div hx_tr g_M,
      Derivation.evalTranscendentalHom_mapFieldHom]
  let E : IntermediateField M U := M⟮x⟯
  have hE_diff : E.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_adjoin hMU {x} fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [hDx]
      exact (IntermediateField.mem_adjoin_simple_iff M _).mpr ⟨f_M.num, f_M.denom, rfl⟩
  have hE_le : E ≤ IntermediateField.adjoin M (Set.range xy) :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact IntermediateField.subset_adjoin M _ ⟨0, rfl⟩
  have hE_trdeg : Algebra.trdeg M E = 1 := by
    rw [← (RatFunc.algEquivOfTranscendental x hx_tr).trdeg_eq]
    exact (TauCeti.IsFunctionField.ratFunc M).trdeg_eq_one
  obtain ⟨⟨u₁, u₂, hu₁_mem, hu₂_mem, _, hnot_sub⟩, hN⟩ := hprop xy hxy_M
  obtain ⟨⟨w₁, hw₁_tr⟩, -⟩ := hN E hE_le hE_diff hE_trdeg
  let _ : IsScalarTower k E U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_E : Derivation k E E := hE_diff.restrictDerivation
  have hEU : ∀ a : E, D_U (algebraMap E U a) = algebraMap E U (D_E a) := fun _ ↦ rfl
  have hw₁_not_bot : ((w₁ : E) : U) ∉ (⊥ : IntermediateField M U) := by
    intro hbot
    obtain ⟨m, hm⟩ := IntermediateField.mem_bot.mp hbot
    have hmE : algebraMap M E m = (w₁ : E) := (algebraMap E U).injective <| by
      rw [← IsScalarTower.algebraMap_apply M E U, hm]
      rfl
    exact hw₁_tr (hmE ▸ isAlgebraic_algebraMap m)
  have hw₁_const : D_U ((w₁ : E) : U) = 0 := by
    change D_U (algebraMap E U (w₁ : E)) = 0
    rw [hEU, Derivation.mem_constantSubfield_iff.mp w₁.2, map_zero]
  have hf_ros := Derivation.exists_inv_eq_deriv_or_logDeriv_of_mem_constantSubfield
    hCM hMU hf0 hx_tr hDx_C (w₁ : E).2 hw₁_not_bot hw₁_const
  let F : IntermediateField E U := E⟮y⟯
  have hx_E : x ∈ E := IntermediateField.mem_adjoin_simple_self M x
  have hF_diff : F.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_adjoin hEU {y} fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [hDy]
      have haeval_E : ∀ p : M[X], Polynomial.aeval x p ∈ E := fun p ↦
        (IntermediateField.mem_adjoin_simple_iff M _).mpr ⟨p, 1, by simp⟩
      exact F.mul_mem
        (F.algebraMap_mem ⟨Polynomial.aeval x g_M.num / Polynomial.aeval x g_M.denom,
          E.div_mem (haeval_E g_M.num) (haeval_E g_M.denom)⟩)
        (IntermediateField.mem_adjoin_simple_self E y)
  let _ : IsScalarTower k F U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_F : Derivation k F F := hF_diff.restrictDerivation
  have hEF : ∀ a : E, D_F (algebraMap E F a) = algebraMap E F (D_E a) := fun a ↦
    Subtype.ext (hEU a)
  have hadj_sub : ∀ z ∈ IntermediateField.adjoin M (Set.range xy), z ∈ F := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      fin_cases i
      · exact F.algebraMap_mem ⟨x, hx_E⟩
      · exact IntermediateField.mem_adjoin_simple_self E y
    | algebraMap m =>
      exact F.algebraMap_mem (⟨algebraMap M U m, E.algebraMap_mem m⟩ : E)
    | add _ _ _ _ hu hv => exact F.add_mem hu hv
    | inv _ _ hu => exact F.inv_mem hu
    | mul _ _ _ _ hu hv => exact F.mul_mem hu hv
  have hex_w : ∃ w₀ : D_U.constantSubfield,
      (w₀ : U) ∈ IntermediateField.adjoin M (Set.range xy) ∧ (w₀ : U) ∉ E := by
    rcases hnot_sub with h1 | h2
    · exact ⟨u₁, hu₁_mem, h1⟩
    · exact ⟨u₂, hu₂_mem, h2⟩
  obtain ⟨w₀, hw₀_mem, hw₀_not_E⟩ := hex_w
  let wF : F := ⟨(w₀ : U), hadj_sub _ hw₀_mem⟩
  have hwF_notMem : wF ∉ Set.range (algebraMap E F) := by
    rintro ⟨a, ha⟩
    apply hw₀_not_E
    have hval := congrArg Subtype.val ha
    change (a : U) = (w₀ : U) at hval
    rw [← hval]
    exact a.2
  have hwF_const : D_F wF = 0 := Subtype.ext <| by
    change D_U (w₀ : U) = 0
    exact Derivation.mem_constantSubfield_iff.mp w₀.2
  let yF : F := IntermediateField.AdjoinSimple.gen E y
  have hyF_tr : Transcendental E yF := fun ⟨p, hp0, hp⟩ ↦ hy_tr ⟨p, hp0, by
    have h1 := congrArg F.val hp
    rw [map_zero, ← Polynomial.aeval_algHom_apply F.val] at h1
    exact h1⟩
  have hyF_gen : E⟮yF⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hyF_mem : ∀ w, (hw : w ∈ F) → (⟨w, hw⟩ : F) ∈ E⟮yF⟯ := by
      intro w hw
      induction hw using IntermediateField.adjoin_induction with
      | mem u hu =>
        rcases Set.mem_singleton_iff.mp hu with rfl
        exact IntermediateField.mem_adjoin_simple_self E yF
      | algebraMap a => exact E⟮yF⟯.algebraMap_mem a
      | add _ _ _ _ ihu ihv => exact E⟮yF⟯.add_mem ihu ihv
      | inv _ _ ihu => exact E⟮yF⟯.inv_mem ihu
      | mul _ _ _ _ ihu ihv => exact E⟮yF⟯.mul_mem ihu ihv
    exact hyF_mem z hz
  have haeval_E : ∀ p : M[X], Polynomial.aeval x p ∈ E := fun p ↦
    (IntermediateField.mem_adjoin_simple_iff M _).mpr ⟨p, 1, by simp⟩
  let gx_E : E := ⟨Polynomial.aeval x g_M.num / Polynomial.aeval x g_M.denom,
    E.div_mem (haeval_E g_M.num) (haeval_E g_M.denom)⟩
  have hgx_val : (gx_E : U) = Polynomial.aeval x g.num / Polynomial.aeval x g.denom :=
    (Derivation.evalTranscendentalHom_eq_div hx_tr g_M).symm.trans
      (Derivation.evalTranscendentalHom_mapFieldHom hx_tr g)
  have hDyF : D_F yF = algebraMap E F gx_E * yF := Subtype.ext <| by
    change D_U y = (gx_E : U) * y
    rw [hgx_val]
    exact hDy_C
  obtain ⟨n, z, hn_pos, hz0, hDz⟩ :=
    Derivation.exists_deriv_eq_nsmul_mul_of_mem_constantSubfield_expRatFunc
      hEF hyF_tr hyF_gen hDyF hwF_notMem hwF_const
  have hDz_U : D_U (z : U) =
      (n : U) * (Polynomial.aeval x g.num / Polynomial.aeval x g.denom) * (z : U) := by
    have h1 := congrArg (algebraMap E U) hDz
    change D_U (z : U) = (n : U) * (gx_E : U) * (z : U) at h1
    rwa [hgx_val] at h1
  obtain ⟨m', b, v, hm', hv0, hlog⟩ :=
    Derivation.exists_ratFunc_logDeriv_of_deriv_eq_nsmul_mul hCM hMU hf0 hf_ros hx_tr hDx_C
      hn_pos z.2 (Subtype.coe_ne_coe.mpr hz0) hDz_U
  exact ⟨hf_ros, (m' : ℤ), b, v, Int.natCast_ne_zero.mpr hm'.ne', hv0, hlog⟩

private lemma autonomous_skewExp_converse
    {k : Type*} {C U : Type u} [CommRing k] [Field C] [CharZero C] [Field U]
    [Algebra k C] [Algebra k U] [Algebra C U] [IsScalarTower k C U]
    {D_U : Derivation k U U} (hU : (0 : Derivation k C C).IsUniversalDiffExtension D_U)
    (f g : RatFunc C) (hf0 : f ≠ 0)
    (hf_ros : (∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
      (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧ f⁻¹ = RatFunc.C c / u * RatFunc.deriv u))
    (m : ℤ) (b : C) (v : RatFunc C) (hm : m ≠ 0) (hv0 : v ≠ 0)
    (hv_eq : (RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v) :
    IsAlmostInternalToConstants (K := C) D_U (skewExpSystem f g) := by
  classical
  have hCU : ∀ a : C, D_U (algebraMap C U a) = 0 := fun a ↦ by
    rw [hU.extends, zero_apply, map_zero]
  have hv_deriv_f : RatFunc.deriv v * f = (RatFunc.C b + m • g) * v := by
    have h1 : v⁻¹ * RatFunc.deriv v * f = RatFunc.C b + m • g := by
      rw [← hv_eq, div_mul_cancel₀ _ hf0]
    calc RatFunc.deriv v * f = v * (v⁻¹ * RatFunc.deriv v * f) := by
          rw [← mul_assoc, mul_inv_cancel_left₀ hv0]
      _ = v * (RatFunc.C b + m • g) := by rw [h1]
      _ = (RatFunc.C b + m • g) * v := mul_comm _ _
  let B₀ : IntermediateField C U := ⊥
  have hB₀_diff : B₀.IsDifferentialIntermediateField D_U := by
    intro z hz
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [hCU]
    exact B₀.zero_mem
  have hB₀_fg : Derivation.IsDiffFinitelyGenerated C hB₀_diff.restrictDerivation := by
    refine Derivation.IsDiffFinitelyGenerated.of_adjoin_eq_top
      hB₀_diff.restrictDerivation (S := ∅) ?_
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
    change algebraMap C B₀ c ∈ IntermediateField.adjoin C ((∅ : Finset B₀) : Set B₀)
    exact IntermediateField.algebraMap_mem _ c
  obtain ⟨xy₁, hxy₁_M⟩ := exists_genericSolution_over hU hB₀_diff hB₀_fg (skewExpSystem f g)
  have hxy₁_C : IsGenericSolution (K := C) D_U (skewExpSystem f g) xy₁ :=
    hxy₁_M.of_intermediateField B₀
  let x₁ : U := xy₁ 0
  let y₁ : U := xy₁ 1
  have hxy₁_eq : ![x₁, y₁] = xy₁ := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨hx₁_tr, hy₁_tr, hDx₁, hDy₁⟩ :=
    (isGenericSolution_skewExpSystem_iff D_U f g x₁ y₁).mp (hxy₁_eq ▸ hxy₁_C)
  have hDx₁_ev : D_U x₁ = Derivation.evalTranscendentalHom hx₁_tr f :=
    hDx₁.trans (Derivation.evalTranscendentalHom_eq_div hx₁_tr f).symm
  have hDy₁_ev : D_U y₁ = Derivation.evalTranscendentalHom hx₁_tr g * y₁ := by
    rw [hDy₁, ← Derivation.evalTranscendentalHom_eq_div hx₁_tr g]
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ hy₁_tr (h0 ▸ isAlgebraic_zero)
  have ht_prop : ∀ {x y : U} (hx : Transcendental C x) (hy0 : y ≠ 0),
      D_U x = Derivation.evalTranscendentalHom hx f →
      D_U y = Derivation.evalTranscendentalHom hx g * y →
      let t := y ^ m / Derivation.evalTranscendentalHom hx v
      t ≠ 0 ∧ D_U t = -(algebraMap C U b) * t := by
    intro x y hx hy0 hDx_ev hDy_ev t
    let vx : U := Derivation.evalTranscendentalHom hx v
    have hvx0 : vx ≠ 0 := (map_ne_zero (Derivation.evalTranscendentalHom hx)).mpr hv0
    have hym0 : y ^ m ≠ 0 := zpow_ne_zero m hy0
    have ht0 : t ≠ 0 := div_ne_zero hym0 hvx0
    have hDym : D_U (y ^ m) =
        (m : U) * Derivation.evalTranscendentalHom hx g * y ^ m := by
      have hlog := Derivation.logDeriv_zpow D_U hy0 m
      rw [hDy_ev, mul_div_cancel_right₀ _ hy0] at hlog
      exact (div_eq_iff hym0).mp hlog
    have hDvx : D_U vx =
        (algebraMap C U b + (m : U) * Derivation.evalTranscendentalHom hx g) * vx := by
      dsimp [vx]
      rw [deriv_evalTranscendental_C hCU hx hDx_ev v, hv_deriv_f, map_mul, map_add,
        ← RatFunc.algebraMap_eq_C, (Derivation.evalTranscendentalHom hx).commutes,
        zsmul_eq_mul, map_mul, map_intCast]
    have hDt : D_U t = -(algebraMap C U b) * t := by
      dsimp [t]
      change D_U (y ^ m / vx) = -(algebraMap C U b) * (y ^ m / vx)
      rw [D_U.leibniz_div, hDym, hDvx, smul_eq_mul, smul_eq_mul]
      field_simp [hvx0]
      ring
    exact ⟨ht0, hDt⟩
  obtain ⟨ht₁_ne, hDt₁⟩ := ht_prop hx₁_tr hy₁_ne hDx₁_ev hDy₁_ev
  let t₁ : U := y₁ ^ m / Derivation.evalTranscendentalHom hx₁_tr v
  let ySol : Fin 1 → Fin 2 → U := ![ ![x₁, y₁] ]
  rw [isAlmostInternalToConstants_iff]
  refine ⟨1, ySol, fun i ↦ ?_, fun xy hxy ↦ ?_⟩
  · rw [Fin.eq_zero i]
    change IsGenericSolution (K := C) D_U (skewExpSystem f g) ![x₁, y₁]
    exact hxy₁_eq ▸ hxy₁_C
  · let x : U := xy 0
    let y : U := xy 1
    have hxy_eq : ![x, y] = xy := by
      ext i
      fin_cases i <;> rfl
    obtain ⟨hx_tr, hy_tr, hDx, hDy⟩ :=
      (isGenericSolution_skewExpSystem_iff D_U f g x y).mp (hxy_eq ▸ hxy)
    have hDx_ev : D_U x = Derivation.evalTranscendentalHom hx_tr f :=
      hDx.trans (Derivation.evalTranscendentalHom_eq_div hx_tr f).symm
    have hDy_ev : D_U y = Derivation.evalTranscendentalHom hx_tr g * y := by
      rw [hDy, ← Derivation.evalTranscendentalHom_eq_div hx_tr g]
    have hy0 : y ≠ 0 := fun h0 ↦ hy_tr (h0 ▸ isAlgebraic_zero)
    let t : U := y ^ m / Derivation.evalTranscendentalHom hx_tr v
    obtain ⟨ht_ne, hDt⟩ := ht_prop hx_tr hy0 hDx_ev hDy_ev
    let c₂_val : U := t / t₁
    have hDc₂ : D_U c₂_val = 0 := by
      dsimp [c₂_val]
      rw [D_U.leibniz_div, hDt, hDt₁, smul_eq_mul, smul_eq_mul]
      ring
    have hex_s : ∃ (c₁_val s : U), D_U c₁_val = 0 ∧ Transcendental C s ∧
        IsAlgebraic C⟮s⟯ x ∧
        (∀ L : IntermediateField C U, x₁ ∈ L → c₁_val ∈ L → s ∈ L) := by
      rcases hf_ros with ⟨u, hu⟩ | ⟨c, u, hc0, hu0, hcu⟩
      · let s₁ : U := Derivation.evalTranscendentalHom hx₁_tr u
        let s : U := Derivation.evalTranscendentalHom hx_tr u
        have hdu_f : RatFunc.deriv u * f = 1 := by rw [← hu, inv_mul_cancel₀ hf0]
        have hDs₁ : D_U s₁ = 1 := by
          dsimp [s₁]
          rw [deriv_evalTranscendental_C hCU hx₁_tr hDx₁_ev u, hdu_f, map_one]
        have hDs : D_U s = 1 := by
          dsimp [s]
          rw [deriv_evalTranscendental_C hCU hx_tr hDx_ev u, hdu_f, map_one]
        have hs_tr : Transcendental C s :=
          transcendental_of_deriv_ne_zero hCU (by rw [hDs]; exact one_ne_zero)
        have hx_alg : IsAlgebraic C⟮s⟯ x := isAlgebraic_of_evalTranscendentalHom_eq hx_tr u hs_tr
        refine ⟨s - s₁, s, by rw [map_sub, hDs, hDs₁, sub_self], hs_tr, hx_alg,
          fun L hx₁L hc₁L ↦ ?_⟩
        have hs₁L : s₁ ∈ L := evalTranscendentalHom_mem_adjoin hx₁_tr hx₁L u
        have hsum : s₁ + (s - s₁) = s := by ring
        exact hsum ▸ L.add_mem hs₁L hc₁L
      · let s₁ : U := Derivation.evalTranscendentalHom hx₁_tr u
        let s : U := Derivation.evalTranscendentalHom hx_tr u
        have hs₁_ne : s₁ ≠ 0 := (map_ne_zero (Derivation.evalTranscendentalHom hx₁_tr)).mpr hu0
        have hs_ne : s ≠ 0 := (map_ne_zero (Derivation.evalTranscendentalHom hx_tr)).mpr hu0
        have hdu_f : RatFunc.deriv u * f = RatFunc.C c⁻¹ * u := by
          have h1 : f * f⁻¹ = 1 := mul_inv_cancel₀ hf0
          rw [hcu] at h1
          have hC_ne : (RatFunc.C c : RatFunc C) ≠ 0 := by
            rw [← map_zero RatFunc.C]
            exact RatFunc.C_injective.ne hc0
          calc RatFunc.deriv u * f =
                (f * (RatFunc.C c / u * RatFunc.deriv u)) * (RatFunc.C c⁻¹ * u) := by
                rw [map_inv₀]
                field_simp [hC_ne, hu0]
            _ = 1 * (RatFunc.C c⁻¹ * u) := by rw [h1]
            _ = RatFunc.C c⁻¹ * u := one_mul _
        have hDs₁ : D_U s₁ = algebraMap C U c⁻¹ * s₁ := by
          dsimp [s₁]
          rw [deriv_evalTranscendental_C hCU hx₁_tr hDx₁_ev u, hdu_f, map_mul,
            ← RatFunc.algebraMap_eq_C, (Derivation.evalTranscendentalHom hx₁_tr).commutes]
        have hDs : D_U s = algebraMap C U c⁻¹ * s := by
          dsimp [s]
          rw [deriv_evalTranscendental_C hCU hx_tr hDx_ev u, hdu_f, map_mul,
            ← RatFunc.algebraMap_eq_C, (Derivation.evalTranscendentalHom hx_tr).commutes]
        have hs_tr : Transcendental C s := transcendental_of_deriv_ne_zero hCU <| by
          rw [hDs]
          exact mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero hc0)) hs_ne
        have hx_alg : IsAlgebraic C⟮s⟯ x := isAlgebraic_of_evalTranscendentalHom_eq hx_tr u hs_tr
        have hDc : D_U (s / s₁) = 0 := by
          rw [D_U.leibniz_div, hDs, hDs₁, smul_eq_mul, smul_eq_mul]
          ring
        refine ⟨s / s₁, s, hDc, hs_tr, hx_alg, fun L hx₁L hc₁L ↦ ?_⟩
        have hs₁L : s₁ ∈ L := evalTranscendentalHom_mem_adjoin hx₁_tr hx₁L u
        have hmul : (s / s₁) * s₁ = s := div_mul_cancel₀ s hs₁_ne
        exact hmul ▸ L.mul_mem hc₁L hs₁L
    obtain ⟨c₁_val, s, hDc₁, _, hx_alg_s, hs_mem⟩ := hex_s
    let consts : Fin 2 → D_U.constantSubfield :=
      ![⟨c₁_val, Derivation.mem_constantSubfield_iff.mpr hDc₁⟩,
        ⟨c₂_val, Derivation.mem_constantSubfield_iff.mpr hDc₂⟩]
    refine ⟨2, consts, fun j ↦ ?_⟩
    let L : IntermediateField C U := IntermediateField.adjoin C
      (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (consts p : U)))
    have hx₁_L : x₁ ∈ L := IntermediateField.subset_adjoin C _ (Or.inl ⟨(0, 0), rfl⟩)
    have hy₁_L : y₁ ∈ L := IntermediateField.subset_adjoin C _ (Or.inl ⟨(0, 1), rfl⟩)
    have hc₁_L : c₁_val ∈ L := IntermediateField.subset_adjoin C _ (Or.inr ⟨0, rfl⟩)
    have hc₂_L : c₂_val ∈ L := IntermediateField.subset_adjoin C _ (Or.inr ⟨1, rfl⟩)
    have hs_L : s ∈ L := hs_mem L hx₁_L hc₁_L
    have hCs_le : C⟮s⟯ ≤ L := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact hs_L
    have hx_alg_L : IsAlgebraic L x := isAlgebraic_of_le_intermediateField hCs_le hx_alg_s
    have ht₁_L : t₁ ∈ L := by
      have hvx₁_L : Derivation.evalTranscendentalHom hx₁_tr v ∈ L :=
        evalTranscendentalHom_mem_adjoin hx₁_tr hx₁_L v
      exact L.div_mem (zpow_mem hy₁_L m) hvx₁_L
    have ht_L : t ∈ L := by
      have hmul : c₂_val * t₁ = t := div_mul_cancel₀ t ht₁_ne
      exact hmul ▸ L.mul_mem hc₂_L ht₁_L
    have _ : Algebra.IsAlgebraic L L⟮x⟯ := IntermediateField.isAlgebraic_adjoin fun _ hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact hx_alg_L.isIntegral
    let vx : U := Derivation.evalTranscendentalHom hx_tr v
    have hvx_Lx : vx ∈ L⟮x⟯ :=
      evalTranscendentalHom_mem_adjoin hx_tr (L := (L⟮x⟯).restrictScalars C)
        (IntermediateField.mem_adjoin_simple_self L x) v
    have hvx_alg_L : IsAlgebraic L vx :=
      (isAlgebraic_algebraMap (⟨vx, hvx_Lx⟩ : L⟮x⟯)).restrictScalars L
    have hym_alg_L : IsAlgebraic L (y ^ m) := by
      have hym_eq : y ^ m = t * vx := by
        dsimp [t, vx]
        have hvx0 : Derivation.evalTranscendentalHom hx_tr v ≠ 0 :=
          (map_ne_zero (Derivation.evalTranscendentalHom hx_tr)).mpr hv0
        exact (div_mul_cancel₀ (y ^ m) hvx0).symm
      rw [hym_eq]
      exact (isAlgebraic_algebraMap (⟨t, ht_L⟩ : L)).mul hvx_alg_L
    have hy_alg_L : IsAlgebraic L y := isAlgebraic_of_zpow_isAlgebraic hm hym_alg_L
    fin_cases j
    · exact hx_alg_L
    · exact hy_alg_L

end ForwardAndConverse

section MainTheorems

/-- **Theorem 4 (`\label{thm-aut}`, Kumbhakar–Srinivasan)**: over a characteristic-zero
algebraically closed differential field `(C, 0)` with universal differential extension `(U, D_U)`
and rational functions `f, g : RatFunc C` (`f ≠ 0`), the autonomous skew-exponential system
`x' = f(x), y' = g(x) y` (`skewExpSystem f g`) is almost internal to the constants if and only if:
1. either `f⁻¹ = RatFunc.deriv u` for some `u : RatFunc C`, or
   `f⁻¹ = RatFunc.C c / u * RatFunc.deriv u` for some `c : C` (`c ≠ 0`) and `u : RatFunc C`
   (`u ≠ 0`); and
2. `(RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v` for some nonzero integer `m : ℤ` (`m ≠ 0`),
   `b : C`, and nonzero `v : RatFunc C` (`v ≠ 0`).

Here `g ≠ 0` is omitted because it is mathematically redundant, while `m ≠ 0` and `v ≠ 0` repair
the source statement's omission in `(ii)`. -/
theorem autonomous_skewExp_almostInternal_iff
    {k : Type*} {C U : Type u} [CommRing k] [Field C] [CharZero C] [IsAlgClosed C] [Field U]
    [Algebra k C] [Algebra k U] [Algebra C U] [IsScalarTower k C U]
    {D_U : Derivation k U U} (hU : (0 : Derivation k C C).IsUniversalDiffExtension D_U)
    (f g : RatFunc C) (hf0 : f ≠ 0) :
    IsAlmostInternalToConstants (K := C) D_U (skewExpSystem f g) ↔
      ((∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
        (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
          f⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) ∧
      ∃ (m : ℤ) (b : C) (v : RatFunc C), m ≠ 0 ∧ v ≠ 0 ∧
        (RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v := by
  refine ⟨autonomous_skewExp_forward hU f g hf0, ?_⟩
  rintro ⟨hf_ros, m, b, v, hm, hv0, hv_eq⟩
  exact autonomous_skewExp_converse hU f g hf0 hf_ros m b v hm hv0 hv_eq

/-- **Jin–Moosa Theorem B specialization** (`PKVRS_IC.tex:212`): setting `g = RatFunc.X` in
`autonomous_skewExp_almostInternal_iff` characterizes almost internality of the autonomous
Jin–Moosa system `x' = f(x), y' = x y` (`skewExpSystem f RatFunc.X`). -/
theorem jin_moosa_thmB_specialization
    {k : Type*} {C U : Type u} [CommRing k] [Field C] [CharZero C] [IsAlgClosed C] [Field U]
    [Algebra k C] [Algebra k U] [Algebra C U] [IsScalarTower k C U]
    {D_U : Derivation k U U} (hU : (0 : Derivation k C C).IsUniversalDiffExtension D_U)
    (f : RatFunc C) (hf0 : f ≠ 0) :
    IsAlmostInternalToConstants (K := C) D_U (skewExpSystem f RatFunc.X) ↔
      ((∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
        (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
          f⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) ∧
      ∃ (m : ℤ) (b : C) (v : RatFunc C), m ≠ 0 ∧ v ≠ 0 ∧
        (RatFunc.C b + m • RatFunc.X) / f = v⁻¹ * RatFunc.deriv v :=
  autonomous_skewExp_almostInternal_iff hU f RatFunc.X hf0

/-- **Erratum counterexample for `PKVRS_IC.tex:188` (`\label{thm-aut}`, Condition `(ii)`)**:
over `C = AlgebraicClosure ℚ` with universal differential extension `(U, D_U)` and nonzero rational
functions `f = RatFunc.X` and `g = RatFunc.X`, Condition `(i)` holds (`c = 1, u = RatFunc.X`) and
the unrepaired Condition `(ii)` without `m ≠ 0` holds (`m = 0, b = 0, v = 1 ≠ 0`), yet
`x' = x, y' = x y` (`skewExpSystem RatFunc.X RatFunc.X`) is not almost internal to the constants. -/
theorem unrepaired_condition_ii_counterexample_m_zero :
    let C := AlgebraicClosure ℚ
    let f : RatFunc C := RatFunc.X
    let g : RatFunc C := RatFunc.X
    ∃ (U : Type) (_ : Field U) (_ : Algebra ℚ U) (_ : Algebra C U)
      (_ : IsScalarTower ℚ C U) (D_U : Derivation ℚ U U),
      (0 : Derivation ℚ C C).IsUniversalDiffExtension D_U ∧
      f ≠ 0 ∧ g ≠ 0 ∧
      ((∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
        (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
          f⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) ∧
      (∃ (m : ℤ) (b : C) (v : RatFunc C), v ≠ 0 ∧
        (RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v) ∧
      ¬ IsAlmostInternalToConstants (K := C) D_U (skewExpSystem f g) := by
  let C := AlgebraicClosure ℚ
  let f : RatFunc C := RatFunc.X
  let g : RatFunc C := RatFunc.X
  obtain ⟨U, fU, cU, aKU, aCU, towU, D_U, hU⟩ :=
    Derivation.exists_isUniversalDiffExtension C (0 : Derivation ℚ C C)
  let _ := fU
  let _ := aKU
  let _ := aCU
  let _ := towU
  refine ⟨U, fU, aKU, aCU, towU, D_U, hU, RatFunc.X_ne_zero, RatFunc.X_ne_zero, ?_, ?_, ?_⟩
  · right
    refine ⟨1, RatFunc.X, one_ne_zero, RatFunc.X_ne_zero, ?_⟩
    simp
  · refine ⟨0, 0, 1, one_ne_zero, ?_⟩
    simp
  · intro h_almost
    obtain ⟨-, m, b, v, hm, hv0, hv_eq⟩ :=
      (autonomous_skewExp_almostInternal_iff hU f g RatFunc.X_ne_zero).mp h_almost
    let P : C[X] := v.num
    let Q : C[X] := v.denom
    have hP0 : P ≠ 0 := RatFunc.num_ne_zero hv0
    have hQ0 : Q ≠ 0 := v.denom_ne_zero
    have hcross : (Polynomial.C b + Polynomial.C (m : C) * Polynomial.X) * (P * Q) =
        Polynomial.X * (P.derivative * Q - P * Q.derivative) := by
      apply RatFunc.algebraMap_injective C
      have hv_frac : v⁻¹ * RatFunc.deriv v =
          algebraMap C[X] (RatFunc C) (P.derivative * Q - P * Q.derivative) /
            algebraMap C[X] (RatFunc C) (P * Q) := by
        rw [RatFunc.deriv_def]
        conv_lhs => arg 1; arg 1; rw [← v.num_div_denom]
        rw [inv_div, div_mul_div_comm, map_pow, map_mul]
        change (algebraMap C[X] (RatFunc C) Q *
              algebraMap C[X] (RatFunc C) (P.derivative * Q - P * Q.derivative)) /
            (algebraMap C[X] (RatFunc C) P * (algebraMap C[X] (RatFunc C) Q) ^ 2) =
          algebraMap C[X] (RatFunc C) (P.derivative * Q - P * Q.derivative) /
            (algebraMap C[X] (RatFunc C) P * algebraMap C[X] (RatFunc C) Q)
        field_simp [RatFunc.algebraMap_ne_zero hP0, RatFunc.algebraMap_ne_zero hQ0]
      have hrf : algebraMap C[X] (RatFunc C)
            (Polynomial.C b + Polynomial.C (m : C) * Polynomial.X) / RatFunc.X =
          algebraMap C[X] (RatFunc C) (P.derivative * Q - P * Q.derivative) /
            algebraMap C[X] (RatFunc C) (P * Q) := by
        rw [← hv_frac, ← hv_eq]
        simp [f, g, RatFunc.algebraMap_C, RatFunc.algebraMap_X, zsmul_eq_mul]
      rw [← RatFunc.algebraMap_X,
        div_eq_div_iff (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero)
          (RatFunc.algebraMap_ne_zero (mul_ne_zero hP0 hQ0)),
        ← map_mul, ← map_mul] at hrf
      exact hrf.trans (congrArg (algebraMap C[X] (RatFunc C)) (mul_comm _ _))
    let L_lin : C[X] := Polynomial.C b + Polynomial.C (m : C) * Polynomial.X
    have hm_C : (m : C) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hL_deg : L_lin.natDegree = 1 := by
      refine le_antisymm ?_ ?_
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_C_mul_le _ _ |>.trans (by simp)
      · exact Polynomial.le_natDegree_of_ne_zero (n := 1) (by simp [L_lin, hm_C])
    have hL0 : L_lin ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hL_deg
      norm_num at hL_deg
    have hLHS_ne : L_lin * (P * Q) ≠ 0 := mul_ne_zero hL0 (mul_ne_zero hP0 hQ0)
    have hsub_ne : P.derivative * Q - P * Q.derivative ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hcross
      exact hLHS_ne hcross
    have hpos_PQ : 0 < P.natDegree + Q.natDegree := by
      by_contra h0
      have h0' : P.natDegree = 0 ∧ Q.natDegree = 0 := ⟨by omega, by omega⟩
      obtain ⟨a₁, ha₁⟩ := Polynomial.natDegree_eq_zero.mp h0'.1
      obtain ⟨a₂, ha₂⟩ := Polynomial.natDegree_eq_zero.mp h0'.2
      exact hsub_ne (by simp [← ha₁, ← ha₂])
    have hdeg_LHS : (L_lin * (P * Q)).natDegree = 1 + P.natDegree + Q.natDegree := by
      rw [Polynomial.natDegree_mul hL0 (mul_ne_zero hP0 hQ0), hL_deg,
        Polynomial.natDegree_mul hP0 hQ0, add_assoc]
    have hdeg_PdQ : (P.derivative * Q).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      by_cases hPd0 : P.derivative = 0
      · simp [hPd0]
      · rw [Polynomial.natDegree_mul hPd0 hQ0]
        have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦
          hPd0 (Polynomial.derivative_of_natDegree_zero h0)
        omega
    have hdeg_PQd : (P * Q.derivative).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      by_cases hQd0 : Q.derivative = 0
      · simp [hQd0]
      · rw [Polynomial.natDegree_mul hP0 hQd0]
        have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦
          hQd0 (Polynomial.derivative_of_natDegree_zero h0)
        omega
    have hdeg_RHS : (Polynomial.X * (P.derivative * Q - P * Q.derivative)).natDegree ≤
        P.natDegree + Q.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hsub_ne, Polynomial.natDegree_X]
      have hle := (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_PdQ hdeg_PQd)
      omega
    have hdeg_eq := congrArg Polynomial.natDegree hcross
    change (L_lin * (P * Q)).natDegree = _ at hdeg_eq
    omega

/-- **Intended-domain non-vacuity witness**: over `C = AlgebraicClosure ℚ` with universal
differential extension `(U, D_U)`, the non-constant rational functions `f = RatFunc.X` and `g = 1`
satisfy all hypotheses of `autonomous_skewExp_almostInternal_iff`, both Conditions `(i)` (via
`c = 1, u = RatFunc.X`) and `(ii)` (via `m = 1, b = 0, v = RatFunc.X`), and almost internality of
`x' = x, y' = y` to the constants. -/
theorem autonomous_skewExp_nonvacuity_witness :
    let C := AlgebraicClosure ℚ
    let f : RatFunc C := RatFunc.X
    let g : RatFunc C := 1
    ∃ (U : Type) (_ : Field U) (_ : Algebra ℚ U) (_ : Algebra C U)
      (_ : IsScalarTower ℚ C U) (D_U : Derivation ℚ U U),
      (0 : Derivation ℚ C C).IsUniversalDiffExtension D_U ∧
      f ≠ 0 ∧ g ≠ 0 ∧
      ((∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
        (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
          f⁻¹ = RatFunc.C c / u * RatFunc.deriv u)) ∧
      (∃ (m : ℤ) (b : C) (v : RatFunc C), m ≠ 0 ∧ v ≠ 0 ∧
        (RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v) ∧
      IsAlmostInternalToConstants (K := C) D_U (skewExpSystem f g) := by
  let C := AlgebraicClosure ℚ
  let f : RatFunc C := RatFunc.X
  let g : RatFunc C := 1
  obtain ⟨U, fU, cU, aKU, aCU, towU, D_U, hU⟩ :=
    Derivation.exists_isUniversalDiffExtension C (0 : Derivation ℚ C C)
  let _ := fU
  let _ := aKU
  let _ := aCU
  let _ := towU
  have h1 : (∃ u : RatFunc C, f⁻¹ = RatFunc.deriv u) ∨
      (∃ (c : C) (u : RatFunc C), c ≠ 0 ∧ u ≠ 0 ∧
        f⁻¹ = RatFunc.C c / u * RatFunc.deriv u) := by
    right
    refine ⟨1, RatFunc.X, one_ne_zero, RatFunc.X_ne_zero, ?_⟩
    simp [f]
  have h2 : ∃ (m : ℤ) (b : C) (v : RatFunc C), m ≠ 0 ∧ v ≠ 0 ∧
      (RatFunc.C b + m • g) / f = v⁻¹ * RatFunc.deriv v := by
    refine ⟨1, 0, RatFunc.X, one_ne_zero, RatFunc.X_ne_zero, ?_⟩
    simp [f, g]
  exact ⟨U, fU, aKU, aCU, towU, D_U, hU, RatFunc.X_ne_zero, one_ne_zero, h1, h2,
    (autonomous_skewExp_almostInternal_iff hU f g RatFunc.X_ne_zero).mpr ⟨h1, h2⟩⟩

end MainTheorems

end

end Papers.arxiv_2509_02439
