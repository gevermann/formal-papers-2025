module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2505_09163.FormPointBijection
public import Papers.arxiv_2505_09163.FormClassGroups

import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Explicit `p`-adic Realization of Infinite-Level CM Galois Groups

This module formalizes Section 5 of Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits
of CM points on certain Shimura varieties* (`arXiv:2505.09163`), constructing the explicit
bijection between `Gal(K_{O, p^∞}(t^{1/p^∞}) / ℚ(t))` and `R × {γ ∈ SL₂(ℤ_p) | γ ≡ I₂ mod p}`
for odd primes `p` and negative discriminants `D ≠ -3, -4`, where `R ⊆ ℍ(D, p)±` is a complete
set of representatives for `CM(D, Y(p)±)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.orderRayPadicRadField`,
  `sl2PadicPrincipal`: the field `K_{O, p^∞}(t^{1/p^∞})` and the principal `p`-adic congruence
  subset `{γ ∈ SL₂(ℤ_p) | γ ≡ I₂ mod p}`.
* `Papers.arxiv_2505_09163.normal_orderRayPadicRadField`,
  `Papers.arxiv_2505_09163.isGalois_orderRayPadicRadField`,
  `Papers.arxiv_2505_09163.galOrderRayPadicRadEquivProjLimCM`: Galois property of
  `K_{O, p^∞}(t^{1/p^∞}) / ℚ(t)` and its identification with the `p`-power inverse limit of CM
  Shimura loci.
* `Papers.arxiv_2505_09163.exists_sl2Z_lift_mod_padic_pow`,
  `Papers.arxiv_2505_09163.exists_padic_limit_of_sl2Z_steps`: strong approximation lifts from
  `SL₂(ℤ_p)` to `SL₂(ℤ)` modulo `p^n` and `p`-adic convergence of coherent integral steps.
* `Papers.arxiv_2505_09163.padicCMMap`, `Papers.arxiv_2505_09163.padicCMEquiv`,
  `Papers.arxiv_2505_09163.galOrderRayPadicRadEquiv`,
  `Papers.arxiv_2505_09163.exists_cmShimuraYPM_repSet`: the explicit bijection `φ` of
  Theorem 5.3, the Galois-group realization, and unconditional existence of representative sets `R`.
* `Papers.arxiv_2505_09163.nontrivial_galOrderRayPadicRadField_negSeven_three`: intended-domain
  non-vacuity witness for `p = 3`, `D = -7`.

## Source correspondence

* `CM-points_0514_.tex`, Section 5, lines 662–811
  (`arXiv:2505.09163`): `\label{defKp}`, Lemma `\label{plemma}`, Lemma `\label{isotropy}`,
  and Theorem 5.3.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex IntermediateField Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups

/-! ### `p`-adic Radical Tower and Principal Congruence Kernel in `SL(2, ℤ_[p])` -/

section Definitions

/-- The infinite `p`-power radical tower
`K_{O, p^∞}(t^{1/p^∞}) = ⋃_{n ≥ 1} K_{O, p^n}(t^{1/p^n})` over `ℚ(t)`. -/
def orderRayPadicRadField (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p] (t : ℂ) :
    IntermediateField ↥(ratTransField t) ℂ :=
  ⨆ n : ℕ+, radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ))

theorem orderRayPadicRadField_def (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p] (t : ℂ) :
    orderRayPadicRadField D hD p t =
      ⨆ n : ℕ+, radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ)) :=
  (rfl)

theorem radFieldOverRat_le_orderRayPadicRadField (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p]
    (t : ℂ) (n : ℕ+) :
    radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ)) ≤
      orderRayPadicRadField D hD p t :=
  le_iSup
    (fun m : ℕ+ ↦ radFieldOverRat (orderRayClassField D hD (p ^ (m : ℕ))) t (p ^ (m : ℕ))) n

/-- The principal congruence kernel `{γ ∈ SL(2, ℤ_[p]) | γ ≡ I₂ mod p M₂(ℤ_[p])}`. -/
def sl2PadicPrincipal (p : ℕ) [Fact p.Prime] : Set (SL(2, ℤ_[p])) :=
  {γ | ∀ i j : Fin 2, (p : ℤ_[p]) ∣
    (γ : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j}

theorem sl2PadicPrincipal_def (p : ℕ) [Fact p.Prime] :
    sl2PadicPrincipal p =
      {γ : SL(2, ℤ_[p]) | ∀ i j : Fin 2, (p : ℤ_[p]) ∣
        (γ : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j} :=
  (rfl)

@[simp]
theorem mem_sl2PadicPrincipal_iff {p : ℕ} [Fact p.Prime] {γ : SL(2, ℤ_[p])} :
    γ ∈ sl2PadicPrincipal p ↔
      ∀ i j : Fin 2, (p : ℤ_[p]) ∣
        (γ : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j :=
  Iff.rfl

theorem one_mem_sl2PadicPrincipal (p : ℕ) [Fact p.Prime] :
    (1 : SL(2, ℤ_[p])) ∈ sl2PadicPrincipal p := fun i j ↦ by
  simp

theorem mem_sl2PadicPrincipal_iff_map_toZModPow_one {p : ℕ} [Fact p.Prime]
    (γ : SL(2, ℤ_[p])) :
    γ ∈ sl2PadicPrincipal p ↔
      Matrix.SpecialLinearGroup.map (PadicInt.toZModPow 1) γ = 1 := by
  rw [mem_sl2PadicPrincipal_iff, Matrix.SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  have h1 : PadicInt.toZModPow 1 ((1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j) =
      ((1 : SL(2, ZMod (p ^ 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) i j := by
    fin_cases i <;> fin_cases j <;> simp
  change _ ↔ PadicInt.toZModPow 1 ((γ : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j) =
    ((1 : SL(2, ZMod (p ^ 1))) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 1))) i j
  rw [← h1, PadicInt.toZModPow_eq_iff_dvd_sub, pow_one, ← dvd_neg, neg_sub]

end Definitions

/-! ### Projective Limit Chain and Galois Realization -/

section ProjectiveLimitChain

private theorem orderRayPadicRadSeq_mono (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p]
    (t : ℂ) :
    Monotone
      (fun n : ℕ+ ↦ radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ))) :=
  fun _ _ h ↦
    radFieldOverRat_mono (orderRayClassField_mono_level D hD (Nat.pow_dvd_pow p h)) t
      (NeZero.ne _) (NeZero.ne _) (Nat.pow_dvd_pow p h)

private theorem normal_orderRayPadicRadSeq (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p]
    {t : ℂ} (ht : Transcendental ℚ t) (n : ℕ+) :
    Normal ↥(ratTransField t)
      ↥(radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ))) :=
  let _ : Normal ℚ ↥(orderRayClassField D hD (p ^ (n : ℕ))) :=
    (isGalois_orderRayClassField_over_rat D hD (p ^ (n : ℕ))).to_normal
  normal_radFieldOverRat (transcendental_ne_zero ht) (NeZero.ne _)
    (zetaN_mem_orderRayClassField D hD (p ^ (n : ℕ)))

theorem normal_orderRayPadicRadField (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p]
    {t : ℂ} (ht : Transcendental ℚ t) :
    Normal ↥(ratTransField t) ↥(orderRayPadicRadField D hD p t) := by
  rw [orderRayPadicRadField_def]
  exact IntermediateField.normal_iSup _ (h := normal_orderRayPadicRadSeq D hD p ht)

theorem isGalois_orderRayPadicRadField (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p]
    {t : ℂ} (ht : Transcendental ℚ t) :
    IsGalois ↥(ratTransField t) ↥(orderRayPadicRadField D hD p t) := by
  have _ : Normal ↥(ratTransField t) ↥(orderRayPadicRadField D hD p t) :=
    normal_orderRayPadicRadField D hD p ht
  have _ : CharZero ↥(ratTransField t) := RingHom.charZero (ratTransField t).val.toRingHom
  have _ : Algebra.IsSeparable ↥(ratTransField t) ↥(orderRayPadicRadField D hD p t) :=
    ⟨fun x ↦ (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable⟩
  exact ⟨⟩

private theorem galRestrictHom_orderRayPadicRadSeq_eq (D : ℤ) (hD : IsNegDiscr D) (p : ℕ)
    [NeZero p] {t : ℂ} (ht : Transcendental ℚ t) ⦃n m : ℕ+⦄ (h : n ≤ m)
    (σ : ↥(radFieldOverRat (orderRayClassField D hD (p ^ (m : ℕ))) t (p ^ (m : ℕ)))
      ≃ₐ[↥(ratTransField t)]
      ↥(radFieldOverRat (orderRayClassField D hD (p ^ (m : ℕ))) t (p ^ (m : ℕ)))) :
    (let _ := normal_orderRayPadicRadSeq D hD p ht;
      galRestrictHom
        (fun k : ℕ+ ↦ radFieldOverRat (orderRayClassField D hD (p ^ (k : ℕ))) t (p ^ (k : ℕ)))
        (orderRayPadicRadSeq_mono D hD p t) h σ) =
      galOrderRayRadLevelRestrict D hD ht (Nat.pow_dvd_pow p h) σ := by
  let _ := normal_orderRayPadicRadSeq D hD p ht
  ext x
  exact (coe_galRestrictHom_apply
      (fun k : ℕ+ ↦ radFieldOverRat (orderRayClassField D hD (p ^ (k : ℕ))) t (p ^ (k : ℕ)))
      (orderRayPadicRadSeq_mono D hD p t) h σ x).trans
    (coe_galOrderRayRadLevelRestrict_apply D hD ht (Nat.pow_dvd_pow p h) σ x).symm

private theorem signedFormYEquivCMY_levelMap {D : ℤ} (hD : IsNegDiscr D) {N M : ℕ} (hNM : N ∣ M)
    (x : SignedFormClassQuot D M (Gamma M)) :
    signedFormYEquivCMY hD (signedFormClassLevelMap hNM (gamma_anti_of_dvd hNM) x) =
      coverCMQuot hNM (gamma_anti_of_dvd hNM) (signedFormYEquivCMY hD x) := by
  obtain ⟨Q, rfl⟩ := signedFormClassMk_surjective (Gamma M) x
  rw [signedFormClassLevelMap_mk, signedFormYEquivCMY_mk, signedFormYEquivCMY_mk]
  apply Subtype.ext
  rw [coe_coverCMQuot, halfPlaneQuotMap_mk]
  exact congrArg (halfPlaneMk (Gamma N)) (signedFormPoint_val_eq hD.lt_zero rfl)

/-- Canonical identification of `Gal(K_{O, p^∞}(t^{1/p^∞}) / ℚ(t))` with the projective limit of
CM Shimura loci `CM(D, Y(p^n)±)` over `n : ℕ+`. -/
def galOrderRayPadicRadEquivProjLimCM (D : ℤ) (hD : IsNegDiscr D) (p : ℕ) [NeZero p]
    {t : ℂ} (ht : Transcendental ℚ t) :
    Gal(↥(orderRayPadicRadField D hD p t)/↥(ratTransField t)) ≃
      ProjLim (fun n : ℕ+ ↦ ↥(cmShimuraYPM D (p ^ (n : ℕ))))
        (fun _ _ h ↦ coverCMQuot (Nat.pow_dvd_pow p h)
          (gamma_anti_of_dvd (Nat.pow_dvd_pow p h))) :=
  let L := fun n : ℕ+ ↦ radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ))
  let hmono := orderRayPadicRadSeq_mono D hD p t
  let _ := normal_orderRayPadicRadSeq D hD p ht
  let eGal := (galISupEquivProjLim L hmono).toEquiv
  let eStage : ∀ n : ℕ+,
      Gal(↥(L n)/↥(ratTransField t)) ≃ ↥(cmShimuraYPM D (p ^ (n : ℕ))) := fun n ↦
    (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (n : ℕ))).symm.trans
      (signedFormYEquivCMY hD)
  have hcomm : ∀ ⦃n m : ℕ+⦄ (h : n ≤ m) (σ : Gal(↥(L m)/↥(ratTransField t))),
      eStage n (galRestrictHom L hmono h σ) =
        coverCMQuot (Nat.pow_dvd_pow p h)
          (gamma_anti_of_dvd (Nat.pow_dvd_pow p h))
          (eStage m σ) := by
    intro n m h σ
    obtain ⟨x, rfl⟩ := (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (m : ℕ))).surjective σ
    have hres : galRestrictHom L hmono h
        (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (m : ℕ)) x) =
        galOrderRayRadLevelRestrict D hD ht (Nat.pow_dvd_pow p h)
          (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (m : ℕ)) x) :=
      galRestrictHom_orderRayPadicRadSeq_eq D hD p ht h _
    have hlev := galOrderRayRadLevelRestrict_signedFormClassYEquivGalRadOverRat D hD ht
      (Nat.pow_dvd_pow p h) x
    have hL : eStage n (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (n : ℕ))
        (signedFormClassLevelMap (Nat.pow_dvd_pow p h)
          (gamma_anti_of_dvd (Nat.pow_dvd_pow p h)) x)) =
        signedFormYEquivCMY hD (signedFormClassLevelMap (Nat.pow_dvd_pow p h)
          (gamma_anti_of_dvd (Nat.pow_dvd_pow p h)) x) :=
      congrArg (signedFormYEquivCMY hD)
        ((signedFormClassYEquivGalRadOverRat D hD ht (p ^ (n : ℕ))).symm_apply_apply _)
    have hR : eStage m (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (m : ℕ)) x) =
        signedFormYEquivCMY hD x :=
      congrArg (signedFormYEquivCMY hD)
        ((signedFormClassYEquivGalRadOverRat D hD ht (p ^ (m : ℕ))).symm_apply_apply x)
    exact (congrArg (eStage n) (hres.trans hlev)).trans <| hL.trans <|
      (signedFormYEquivCMY_levelMap hD (Nat.pow_dvd_pow p h) x).trans <|
      congrArg (coverCMQuot (Nat.pow_dvd_pow p h) (gamma_anti_of_dvd (Nat.pow_dvd_pow p h)))
        hR.symm
  eGal.trans (ProjLim.equivOfLevelEquiv eStage hcomm)

theorem coe_galOrderRayPadicRadEquivProjLimCM_coord (D : ℤ) (hD : IsNegDiscr D) (p : ℕ)
    [NeZero p] {t : ℂ} (ht : Transcendental ℚ t)
    (σ : Gal(↥(orderRayPadicRadField D hD p t)/↥(ratTransField t))) (n : ℕ+)
    (z : radFieldOverRat (orderRayClassField D hD (p ^ (n : ℕ))) t (p ^ (n : ℕ))) :
    (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (n : ℕ))
      ((signedFormYEquivCMY hD).symm
        ((galOrderRayPadicRadEquivProjLimCM D hD p ht σ).coord n)) z : ℂ) =
      (σ ⟨z.1, radFieldOverRat_le_orderRayPadicRadField D hD p t n z.2⟩ : ℂ) := by
  let L := fun k : ℕ+ ↦ radFieldOverRat (orderRayClassField D hD (p ^ (k : ℕ))) t (p ^ (k : ℕ))
  let hmono := orderRayPadicRadSeq_mono D hD p t
  let _ := normal_orderRayPadicRadSeq D hD p ht
  have hcoord : (galOrderRayPadicRadEquivProjLimCM D hD p ht σ).coord n =
      (signedFormYEquivCMY hD) ((signedFormClassYEquivGalRadOverRat D hD ht (p ^ (n : ℕ))).symm
        (galISupToStageHom L n σ)) :=
    (ProjLim.equivOfLevelEquiv_coord _ _ (galISupEquivProjLim L hmono σ) n).trans
      (congrArg (signedFormYEquivCMY hD)
        (congrArg (signedFormClassYEquivGalRadOverRat D hD ht (p ^ (n : ℕ))).symm
          (galISupEquivProjLim_coord L hmono σ n)))
  rw [hcoord, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact coe_galISupToStageHom_apply L n σ z

end ProjectiveLimitChain

/-! ### `p`-adic Lifts, Congruence Stability, and Convergence -/

section PadicLifts

/-- Strong approximation lift of `γ ∈ SL(2, ℤ_[p])` modulo `p^n` to `SL(2, ℤ)`. -/
theorem exists_sl2Z_lift_mod_padic_pow (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ_[p])) (n : ℕ+) :
    ∃ γn : SL(2, ℤ), ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((γn i j : ℤ_[p]) - γ i j) := by
  obtain ⟨γn, hγn⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := p ^ (n : ℕ))
    (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow (n : ℕ)) γ)
  refine ⟨γn, fun i j ↦ ?_⟩
  have hij := congrArg (fun M : SL(2, ZMod (p ^ (n : ℕ))) ↦ M i j) hγn
  change ((γn i j : ℤ) : ZMod (p ^ (n : ℕ))) = PadicInt.toZModPow (n : ℕ) (γ i j) at hij
  have hcast : ((γn i j : ℤ) : ZMod (p ^ (n : ℕ))) =
      PadicInt.toZModPow (n : ℕ) ((γn i j : ℤ) : ℤ_[p]) := by
    rw [map_intCast]
  rw [hcast] at hij
  exact (PadicInt.toZModPow_eq_iff_dvd_sub (n : ℕ)).mp hij.symm

private noncomputable def padicLift (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ_[p])) (n : ℕ+) :
    SL(2, ℤ) :=
  (exists_sl2Z_lift_mod_padic_pow p γ n).choose

private theorem padicLift_mod_pow (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ_[p])) (n : ℕ+) :
    ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((padicLift p γ n i j : ℤ_[p]) - γ i j) :=
  (exists_sl2Z_lift_mod_padic_pow p γ n).choose_spec

theorem sl2CongrMod_of_padic_pow_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} {α β : SL(2, ℤ)}
    (h : ∀ i j : Fin 2, ((p : ℤ_[p]) ^ m) ∣ ((α i j : ℤ_[p]) - (β i j : ℤ_[p]))) :
    SL2CongrMod (p ^ m) α β := by
  rw [sl2CongrMod_iff]
  intro i j
  have hz : PadicInt.toZModPow m (β i j : ℤ_[p]) = PadicInt.toZModPow m (α i j : ℤ_[p]) :=
    (PadicInt.toZModPow_eq_iff_dvd_sub m).mpr (h i j)
  rw [map_intCast, map_intCast] at hz
  have hd : (((α i j - β i j : ℤ) : ZMod (p ^ m))) = 0 := by
    rw [Int.cast_sub, hz, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  simpa only [Nat.cast_pow] using hd

theorem sl2Z_lift_mem_gamma_of_mem_sl2PadicPrincipal {p : ℕ} [Fact p.Prime] {γ : SL(2, ℤ_[p])}
    (hγ : γ ∈ sl2PadicPrincipal p) {n : ℕ+} {γn : SL(2, ℤ)}
    (hlift : ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((γn i j : ℤ_[p]) - γ i j)) :
    γn ∈ CongruenceSubgroup.Gamma p := by
  rw [mem_gamma_iff_sl2CongrMod]
  have h1 : SL2CongrMod (p ^ 1) γn 1 := sl2CongrMod_of_padic_pow_dvd (p := p) (m := 1) fun i j ↦ by
    have hd1 : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (n : ℕ) := dvd_pow_self _ n.2.ne'
    have hsub : (p : ℤ_[p]) ∣ (γn i j : ℤ_[p]) - γ i j := dvd_trans hd1 (hlift i j)
    have hsum := dvd_add hsub (hγ i j)
    have h1ij : ((1 : SL(2, ℤ)) i j : ℤ_[p]) = (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [pow_one, h1ij]
    simpa [sub_add_sub_cancel] using hsum
  simpa only [pow_one] using h1

theorem inv_smul_mem_cmHalfPlane_pow {D : ℤ} {p : ℕ} {τ : UpperLowerHalfPlane}
    (hτmem : τ ∈ cmHalfPlane D p) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma p)
    (k : ℕ) :
    γ⁻¹ • τ ∈ cmHalfPlane D (p ^ k) := by
  obtain ⟨hτ, hdisc, hcop⟩ := (mem_cmHalfPlane_iff).mp hτmem
  refine (mem_cmHalfPlane_iff).mpr ⟨hτ.smul γ⁻¹, (cmDiscr_smul γ⁻¹ hτ).trans hdisc, ?_⟩
  rw [cmPosForm_smul γ⁻¹ hτ, ← formRightAct_def]
  have hγ1 : γ ∈ CongruenceSubgroup.Gamma1 p := gamma_le_gamma1 p hγ
  rw [CongruenceSubgroup.Gamma1_mem] at hγ1
  obtain ⟨h00, -, h10⟩ := hγ1
  have ha_mod : (((formRightAct (cmPosForm τ hτ) γ).a : ℤ) : ZMod p) =
      ((cmPosForm τ hτ).a : ZMod p) := by
    rw [formRightAct_a]
    push_cast
    rw [h00, h10]
    ring
  have hdvd : (p : ℤ) ∣ (formRightAct (cmPosForm τ hτ) γ).a - (cmPosForm τ hτ).a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ha_mod, sub_self]
  obtain ⟨m, hm⟩ := hdvd
  have heq : (formRightAct (cmPosForm τ hτ) γ).a = (cmPosForm τ hτ).a + (p : ℤ) * m := by
    linarith
  have hcopZ : IsCoprime (cmPosForm τ hτ).a (p : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcopZ' : IsCoprime (formRightAct (cmPosForm τ hτ) γ).a (p : ℤ) := by
    rw [heq]
    exact hcopZ.add_mul_left_left m
  have hcopPow : IsCoprime (formRightAct (cmPosForm τ hτ) γ).a ((p ^ k : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow] using hcopZ'.pow_right
  exact Int.isCoprime_iff_gcd_eq_one.mp hcopPow

theorem halfPlaneMk_inv_smul_eq_of_sl2CongrMod {m : ℕ} {α β : SL(2, ℤ)}
    (h : SL2CongrMod m α β) (τ : UpperLowerHalfPlane) :
    halfPlaneMk (CongruenceSubgroup.Gamma m) (α⁻¹ • τ) =
      halfPlaneMk (CongruenceSubgroup.Gamma m) (β⁻¹ • τ) := by
  refine (halfPlaneMk_eq_iff (CongruenceSubgroup.Gamma m)).mpr ⟨α⁻¹ * β, ?_, ?_⟩
  · rw [mem_gamma_iff_sl2CongrMod, sl2CongrMod_iff_map_zmod, map_mul, map_inv,
      sl2CongrMod_iff_map_zmod.mp h, inv_mul_cancel, map_one]
  · rw [mul_smul, smul_inv_smul]

theorem exists_padic_limit_of_sl2Z_steps (p : ℕ) [Fact p.Prime] (δ : ℕ+ → SL(2, ℤ))
    (hstep : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (δ (n + 1)) (δ n)) :
    ∃ g : SL(2, ℤ_[p]),
      (∀ n : ℕ+, ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((δ n i j : ℤ_[p]) - g i j)) ∧
      Filter.Tendsto (fun n : ℕ ↦ sl2ZToPadic p (δ ⟨n + 1, Nat.succ_pos n⟩))
        Filter.atTop (nhds g) := by
  let f (i j : Fin 2) (k : ℕ) : ℤ := if hk : 0 < k then δ ⟨k, hk⟩ i j else δ 1 i j
  have hi (i j : Fin 2) : ∀ k : ℕ, (p : ℤ) ^ k ∣ f i j (k + 1) - f i j k := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hm1 : 0 < m + 2 := Nat.succ_pos (m + 1)
      have hstep_m := (sl2CongrMod_iff.mp (hstep ⟨m + 1, hm⟩)) i j
      have heq : (⟨m + 1, hm⟩ + 1 : ℕ+) = ⟨m + 2, hm1⟩ := rfl
      simpa only [f, hm, hm1, ↓reduceDIte, PNat.mk_coe, heq, Nat.cast_pow] using hstep_m
  let gMat : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    Matrix.of fun i j ↦ PadicInt.ofIntSeq (f i j)
      (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (f i j) p (hi i j))
  have hmod_nat (m : ℕ) (i j : Fin 2) :
      PadicInt.toZModPow m (gMat i j) = (f i j m : ZMod (p ^ m)) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (f i j) p (hi i j) m
  have hdet : gMat.det = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [Matrix.det_fin_two gMat, map_sub, map_mul, map_mul, map_one,
      hmod_nat m 0 0, hmod_nat m 1 1, hmod_nat m 0 1, hmod_nat m 1 0]
    let n_m : ℕ+ := if hm : 0 < m then ⟨m, hm⟩ else 1
    have hf_eq (i j : Fin 2) : f i j m = δ n_m i j := by
      by_cases hm : 0 < m <;> simp [f, n_m, hm]
    rw [hf_eq 0 0, hf_eq 1 1, hf_eq 0 1, hf_eq 1 0]
    exact Matrix.SpecialLinearGroup.intCast_fin_two_mul_sub_mul_eq_one (R := ZMod (p ^ m)) (δ n_m)
  let g : SL(2, ℤ_[p]) := ⟨gMat, hdet⟩
  have hmod : ∀ n : ℕ+, ∀ i j : Fin 2,
      ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((δ n i j : ℤ_[p]) - g i j) := by
    intro n i j
    rw [← PadicInt.toZModPow_eq_iff_dvd_sub]
    change PadicInt.toZModPow (n : ℕ) (gMat i j) =
      PadicInt.toZModPow (n : ℕ) ((δ n i j : ℤ) : ℤ_[p])
    rw [hmod_nat (n : ℕ) i j, map_intCast]
    have hfn : f i j (n : ℕ) = δ n i j := by
      dsimp only [f]
      split_ifs with h
      · have hne : (⟨(n : ℕ), h⟩ : ℕ+) = n := PNat.eq rfl
        rw [hne]
      · exact absurd n.pos h
    rw [hfn]
  exact ⟨g, hmod, tendsto_sl2ZToPadic_of_mod_pow hmod⟩

theorem sl2Padic_limit_mem_principal {p : ℕ} [Fact p.Prime] {δ : ℕ+ → SL(2, ℤ)} {g : SL(2, ℤ_[p])}
    (hone : SL2CongrMod p (δ 1) 1)
    (hmod : ∀ n : ℕ+, ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((δ n i j : ℤ_[p]) - g i j)) :
    g ∈ sl2PadicPrincipal p := by
  intro i j
  have h1 : (p : ℤ_[p]) ∣ (δ 1 i j : ℤ_[p]) - g i j := by
    simpa only [PNat.val_ofNat, pow_one] using hmod 1 i j
  have h2 : (p : ℤ_[p]) ∣ (δ 1 i j : ℤ_[p]) - ((1 : SL(2, ℤ)) i j : ℤ_[p]) := by
    obtain ⟨c, hc⟩ := (sl2CongrMod_iff.mp hone) i j
    refine ⟨(c : ℤ_[p]), ?_⟩
    have hcZ := congrArg (Int.cast : ℤ → ℤ_[p]) hc
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using hcZ
  have hsub := dvd_sub h2 h1
  have h1ij : ((1 : SL(2, ℤ)) i j : ℤ_[p]) = (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j := by
    fin_cases i <;> fin_cases j <;> simp
  rw [h1ij] at hsub
  simpa [sub_sub_sub_cancel_left] using hsub

end PadicLifts

/-! ### Theorem 5.3: Explicit Bijection `φ` and `p`-adic Galois Realization -/

section Theorem53

/-- The explicit bijection `φ : R × {γ ∈ SL₂(ℤ_p) | γ ≡ I₂ mod p} → lim_{← n} CM(D, Y(p^n)±)`
of Theorem 5.3, mapping `(τ, γ)` at level `n` to `[γ_n⁻¹ • τ]_{Γ(p^n)}` for any integral lift
`γ_n ≡ γ (mod p^n)`. -/
def padicCMMap (p : ℕ) [Fact p.Prime] (D : ℤ) (R : Set UpperLowerHalfPlane)
    (hR_sub : R ⊆ cmHalfPlane D p) :
    ↥R × ↥(sl2PadicPrincipal p) →
      ProjLim (fun n : ℕ+ ↦ ↥(cmShimuraYPM D (p ^ (n : ℕ))))
        (fun _ _ h ↦ coverCMQuot (Nat.pow_dvd_pow p h)
          (gamma_anti_of_dvd (Nat.pow_dvd_pow p h))) :=
  fun ⟨τ, γ⟩ ↦
    { coord := fun n ↦
        let γn := padicLift p γ.1 n
        have hγn : γn ∈ CongruenceSubgroup.Gamma p :=
          sl2Z_lift_mem_gamma_of_mem_sl2PadicPrincipal γ.2 (padicLift_mod_pow p γ.1 n)
        have hmem : γn⁻¹ • τ.1 ∈ cmHalfPlane D (p ^ (n : ℕ)) :=
          inv_smul_mem_cmHalfPlane_pow (hR_sub τ.2) hγn (n : ℕ)
        ⟨halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (n : ℕ))) (γn⁻¹ • τ.1),
          (mem_cmQuotSet_iff).mpr ⟨_, hmem, rfl⟩⟩
      compat := fun n m h ↦ by
        apply Subtype.ext
        rw [coe_coverCMQuot, halfPlaneQuotMap_mk]
        let γm := padicLift p γ.1 m
        let γn := padicLift p γ.1 n
        have hcongr : SL2CongrMod (p ^ (n : ℕ)) γm γn :=
          sl2CongrMod_of_padic_pow_dvd (p := p) (m := n) fun i j ↦ by
            have hdvd : (p : ℤ_[p]) ^ (n : ℕ) ∣ (p : ℤ_[p]) ^ (m : ℕ) :=
              pow_dvd_pow _ h
            simpa only [sub_sub_sub_cancel_right] using
              dvd_sub (dvd_trans hdvd (padicLift_mod_pow p γ.1 m i j))
                (padicLift_mod_pow p γ.1 n i j)
        exact halfPlaneMk_inv_smul_eq_of_sl2CongrMod hcongr τ.1 }

/-- Independence of choice of lifts: for any `γn ≡ γ (mod p^n)`, the `n`-th coordinate of
`padicCMMap` equals `[γn⁻¹ • τ]_{Γ(p^n)}`. -/
theorem padicCMMap_coord_eq_of_lift (p : ℕ) [Fact p.Prime] (D : ℤ) (R : Set UpperLowerHalfPlane)
    (hR_sub : R ⊆ cmHalfPlane D p) (τ : ↥R) (γ : ↥(sl2PadicPrincipal p)) (n : ℕ+)
    {γn : SL(2, ℤ)}
    (hlift : ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((γn i j : ℤ_[p]) - γ.1 i j)) :
    ((padicCMMap p D R hR_sub (τ, γ)).coord n : ShimuraCurveYPM (p ^ (n : ℕ))) =
      halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (n : ℕ))) (γn⁻¹ • τ.1) := by
  change halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (n : ℕ))) ((padicLift p γ.1 n)⁻¹ • τ.1) = _
  have hcongr : SL2CongrMod (p ^ (n : ℕ)) (padicLift p γ.1 n) γn :=
    sl2CongrMod_of_padic_pow_dvd (p := p) (m := n) fun i j ↦ by
      simpa only [sub_sub_sub_cancel_right] using
        dvd_sub (padicLift_mod_pow p γ.1 n i j) (hlift i j)
  exact halfPlaneMk_inv_smul_eq_of_sl2CongrMod hcongr τ.1

private theorem sl2CongrMod_or_neg_of_inv_smul_eq {D : ℤ} {p m : ℕ} {τ : UpperLowerHalfPlane}
    (hτmem : τ ∈ cmHalfPlane D p) (hD3 : D ≠ -3) (hD4 : D ≠ -4) {α β : SL(2, ℤ)}
    (heq : halfPlaneMk (CongruenceSubgroup.Gamma m) (α⁻¹ • τ) =
      halfPlaneMk (CongruenceSubgroup.Gamma m) (β⁻¹ • τ)) :
    SL2CongrMod m α β ∨ SL2NegCongrMod m α β := by
  obtain ⟨hτ, hdisc, -⟩ := (mem_cmHalfPlane_iff).mp hτmem
  obtain ⟨η, hη, hsmul⟩ := (halfPlaneMk_eq_iff (CongruenceSubgroup.Gamma m)).mp heq
  have hfix : (α * η * β⁻¹) • τ = τ := by
    rw [mul_assoc, mul_smul, mul_smul, hsmul, smul_inv_smul]
  have hstab : α * η * β⁻¹ ∈ ({1, -1} : Set SL(2, ℤ)) := by
    rw [← cm_stabilizer_eq_pair hτ (hdisc ▸ hD3) (hdisc ▸ hD4)]
    exact hfix
  have hη_inv : η⁻¹ ∈ CongruenceSubgroup.Gamma m := (CongruenceSubgroup.Gamma m).inv_mem hη
  have hη_map : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) η⁻¹ = 1 := by
    simpa only [map_one] using
      sl2CongrMod_iff_map_zmod.mp ((mem_gamma_iff_sl2CongrMod m η⁻¹).mp hη_inv)
  rcases hstab with h1 | hm1
  · left
    have hα : α = β * η⁻¹ := by
      calc α = (α * η * β⁻¹) * β * η⁻¹ := by group
        _ = 1 * β * η⁻¹ := by rw [h1]
        _ = β * η⁻¹ := by rw [one_mul]
    rw [sl2CongrMod_iff_map_zmod, hα, map_mul, hη_map, mul_one]
  · right
    have hm1' : α * η * β⁻¹ = -1 := hm1
    have hα : α = -(β * η⁻¹) := by
      calc α = (α * η * β⁻¹) * β * η⁻¹ := by group
        _ = (-1) * β * η⁻¹ := by rw [hm1']
        _ = -(β * η⁻¹) := by simp
    have hβ : SL2CongrMod m (β * η⁻¹) β :=
      sl2CongrMod_iff_map_zmod.mpr (by rw [map_mul, hη_map, mul_one])
    rw [sl2NegCongrMod_iff]
    intro i j
    rw [hα, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    have hd := dvd_neg.mpr ((sl2CongrMod_iff.mp hβ) i j)
    convert hd using 1
    ring

private theorem halfPlaneMk_eq_of_level_eq {m n : ℕ} (h : m = n) {τ₁ τ₂ : UpperLowerHalfPlane}
    (heq : halfPlaneMk (CongruenceSubgroup.Gamma m) τ₁ =
      halfPlaneMk (CongruenceSubgroup.Gamma m) τ₂) :
    halfPlaneMk (CongruenceSubgroup.Gamma n) τ₁ = halfPlaneMk (CongruenceSubgroup.Gamma n) τ₂ := by
  subst h
  exact heq

private theorem exists_rep_of_level_eq {p m : ℕ} {D : ℤ} {R : Set UpperLowerHalfPlane}
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x)
    (hm : m = p) (x : ↥(cmShimuraYPM D m)) :
    ∃ τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma m) τ = x.1 := by
  subst hm
  obtain ⟨τ, ⟨hτR, hτ_mk⟩, -⟩ := hR_rep x.1 x.2
  exact ⟨τ, hτR, hτ_mk⟩

/-- Injectivity of `φ` (Theorem 5.3), proved via Lemma 5.2 (`cm_stabilizer_eq_pair`) and
Lemma 5.1 (`padic_limit_eq_of_congr_or_neg_congr`). -/
theorem padicCMMap_injective (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (D : ℤ) (hD3 : D ≠ -3)
    (hD4 : D ≠ -4) (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x) :
    Function.Injective (padicCMMap p D R hR_sub) := by
  rintro ⟨τ, γ⟩ ⟨τ', γ'⟩ hphi
  have h1 : ((padicCMMap p D R hR_sub (τ, γ)).coord 1 : ShimuraCurveYPM (p ^ (1 : ℕ+).val)) =
      ((padicCMMap p D R hR_sub (τ', γ')).coord 1 : ShimuraCurveYPM (p ^ (1 : ℕ+).val)) :=
    congrArg (fun z ↦ (z.coord 1 : ShimuraCurveYPM (p ^ (1 : ℕ+).val))) hphi
  have hγ1 : padicLift p γ.1 1 ∈ CongruenceSubgroup.Gamma p :=
    sl2Z_lift_mem_gamma_of_mem_sl2PadicPrincipal γ.2 (padicLift_mod_pow p γ.1 1)
  have hγ1' : padicLift p γ'.1 1 ∈ CongruenceSubgroup.Gamma p :=
    sl2Z_lift_mem_gamma_of_mem_sl2PadicPrincipal γ'.2 (padicLift_mod_pow p γ'.1 1)
  have hτ_eq_mk : halfPlaneMk (CongruenceSubgroup.Gamma p) τ.1 =
      halfPlaneMk (CongruenceSubgroup.Gamma p) ((padicLift p γ.1 1)⁻¹ • τ.1) :=
    (halfPlaneMk_eq_iff (CongruenceSubgroup.Gamma p)).mpr
      ⟨padicLift p γ.1 1, hγ1, smul_inv_smul _ _⟩
  have hτ'_eq_mk : halfPlaneMk (CongruenceSubgroup.Gamma p) τ'.1 =
      halfPlaneMk (CongruenceSubgroup.Gamma p) ((padicLift p γ'.1 1)⁻¹ • τ'.1) :=
    (halfPlaneMk_eq_iff (CongruenceSubgroup.Gamma p)).mpr
      ⟨padicLift p γ'.1 1, hγ1', smul_inv_smul _ _⟩
  have hτ_mk : halfPlaneMk (CongruenceSubgroup.Gamma p) τ.1 =
      halfPlaneMk (CongruenceSubgroup.Gamma p) τ'.1 := by
    have h1coe := h1
    rw [padicCMMap_coord_eq_of_lift p D R hR_sub τ γ 1 (padicLift_mod_pow p γ.1 1),
      padicCMMap_coord_eq_of_lift p D R hR_sub τ' γ' 1 (padicLift_mod_pow p γ'.1 1)] at h1coe
    have h1' : halfPlaneMk (CongruenceSubgroup.Gamma p) ((padicLift p γ.1 1)⁻¹ • τ.1) =
        halfPlaneMk (CongruenceSubgroup.Gamma p) ((padicLift p γ'.1 1)⁻¹ • τ'.1) :=
      halfPlaneMk_eq_of_level_eq (pow_one p) h1coe
    exact hτ_eq_mk.trans (h1'.trans hτ'_eq_mk.symm)
  have hx_mem : halfPlaneMk (CongruenceSubgroup.Gamma p) τ.1 ∈ cmShimuraYPM D p :=
    (mem_cmQuotSet_iff).mpr ⟨τ.1, hR_sub τ.2, rfl⟩
  have hτ_val : τ.1 = τ'.1 :=
    (hR_rep _ hx_mem).unique ⟨τ.2, rfl⟩ ⟨τ'.2, hτ_mk.symm⟩
  have hτ_sub : τ = τ' := Subtype.ext hτ_val
  subst hτ_sub
  let δ := fun n : ℕ+ ↦ padicLift p γ.1 n
  let δ' := fun n : ℕ+ ↦ padicLift p γ'.1 n
  have hlim : Filter.Tendsto (fun n : ℕ ↦ sl2ZToPadic p (δ ⟨n + 1, Nat.succ_pos n⟩))
      Filter.atTop (nhds γ.1) :=
    tendsto_sl2ZToPadic_of_mod_pow (padicLift_mod_pow p γ.1)
  have hlim' : Filter.Tendsto (fun n : ℕ ↦ sl2ZToPadic p (δ' ⟨n + 1, Nat.succ_pos n⟩))
      Filter.atTop (nhds γ'.1) :=
    tendsto_sl2ZToPadic_of_mod_pow (padicLift_mod_pow p γ'.1)
  have hstep : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (δ (n + 1)) (δ n) := fun n ↦
    sl2CongrMod_of_padic_pow_dvd (p := p) (m := n) fun i j ↦ by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub
        (dvd_trans (pow_dvd_pow _ (Nat.le_succ n.1)) (padicLift_mod_pow p γ.1 (n + 1) i j))
        (padicLift_mod_pow p γ.1 n i j)
  have hstep' : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (δ' (n + 1)) (δ' n) := fun n ↦
    sl2CongrMod_of_padic_pow_dvd (p := p) (m := n) fun i j ↦ by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub
        (dvd_trans (pow_dvd_pow _ (Nat.le_succ n.1)) (padicLift_mod_pow p γ'.1 (n + 1) i j))
        (padicLift_mod_pow p γ'.1 n i j)
  have hone : SL2CongrMod p (δ 1) 1 := (mem_gamma_iff_sl2CongrMod p (δ 1)).mp hγ1
  have hone' : SL2CongrMod p (δ' 1) 1 := (mem_gamma_iff_sl2CongrMod p (δ' 1)).mp hγ1'
  have hor : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (δ n) (δ' n) ∨
      SL2NegCongrMod (p ^ (n : ℕ)) (δ n) (δ' n) := fun n ↦ by
    have hn := congrArg (fun z ↦ (z.coord n : ShimuraCurveYPM (p ^ (n : ℕ)))) hphi
    rw [padicCMMap_coord_eq_of_lift p D R hR_sub τ γ n (padicLift_mod_pow p γ.1 n),
      padicCMMap_coord_eq_of_lift p D R hR_sub τ γ' n (padicLift_mod_pow p γ'.1 n)] at hn
    exact sl2CongrMod_or_neg_of_inv_smul_eq (hR_sub τ.2) hD3 hD4 hn
  have hγ_eq : γ.1 = γ'.1 :=
    (padic_limit_eq_of_congr_or_neg_congr hp hlim hlim' hstep hstep' hone hone' hor).2
  exact Prod.ext rfl (Subtype.ext hγ_eq)

private theorem exists_next_lift_coord {p : ℕ} {D : ℤ} {τ : UpperLowerHalfPlane}
    (x : ProjLim (fun n : ℕ+ ↦ ↥(cmShimuraYPM D (p ^ (n : ℕ))))
      (fun _ _ h ↦ coverCMQuot (Nat.pow_dvd_pow p h)
        (gamma_anti_of_dvd (Nat.pow_dvd_pow p h))))
    (k : ℕ) (prev : SL(2, ℤ))
    (hprev : halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (k + 1))) (prev⁻¹ • τ) =
      (x.coord ⟨k + 1, Nat.succ_pos k⟩).1) :
    ∃ next : SL(2, ℤ), SL2CongrMod (p ^ (k + 1)) next prev ∧
      halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (k + 2))) (next⁻¹ • τ) =
        (x.coord ⟨k + 2, Nat.succ_pos (k + 1)⟩).1 := by
  obtain ⟨σ, -, hσ⟩ := (mem_cmQuotSet_iff).mp (x.coord ⟨k + 2, Nat.succ_pos (k + 1)⟩).2
  have hle : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) ≤ ⟨k + 2, Nat.succ_pos (k + 1)⟩ := Nat.le_succ _
  have hcompat := congrArg Subtype.val (x.compat hle)
  rw [coe_coverCMQuot, ← hσ, halfPlaneQuotMap_mk, ← hprev] at hcompat
  obtain ⟨β, hβ, hsmul⟩ :=
    (halfPlaneMk_eq_iff (CongruenceSubgroup.Gamma (p ^ (k + 1)))).mp hcompat
  refine ⟨prev * β⁻¹, ?_, ?_⟩
  · have hβ_inv : β⁻¹ ∈ CongruenceSubgroup.Gamma (p ^ (k + 1)) :=
      (CongruenceSubgroup.Gamma (p ^ (k + 1))).inv_mem hβ
    have hβ_map : Matrix.SpecialLinearGroup.map
        (Int.castRingHom (ZMod (p ^ (k + 1)))) β⁻¹ = 1 := by
      simpa only [map_one] using
        sl2CongrMod_iff_map_zmod.mp ((mem_gamma_iff_sl2CongrMod _ β⁻¹).mp hβ_inv)
    rw [sl2CongrMod_iff_map_zmod, map_mul, hβ_map, mul_one]
  · rw [_root_.mul_inv_rev, inv_inv, mul_smul, hsmul]
    exact hσ

/-- Surjectivity of `φ` (Theorem 5.3): any coherent sequence in `lim_{← n} CM(D, Y(p^n)±)`
arises from a representative `τ ∈ R` and the `p`-adic limit `γ ∈ SL₂(ℤ_p)` of coherent integral
lifts. -/
theorem padicCMMap_surjective (p : ℕ) [Fact p.Prime] (D : ℤ) (R : Set UpperLowerHalfPlane)
    (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x) :
    Function.Surjective (padicCMMap p D R hR_sub) := by
  intro x
  obtain ⟨τ, hτR, hτ_mk⟩ := exists_rep_of_level_eq hR_rep (pow_one p) (x.coord 1)
  let seq : (k : ℕ) → {δ : SL(2, ℤ) //
      halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (k + 1))) (δ⁻¹ • τ) =
        (x.coord ⟨k + 1, Nat.succ_pos k⟩).1} :=
    Nat.rec
      ⟨1, by rw [inv_one, one_smul]; exact hτ_mk⟩
      fun k prev ↦
        let hnext := exists_next_lift_coord x k prev.1 prev.2
        ⟨hnext.choose, hnext.choose_spec.2⟩
  have hseq_step : ∀ k : ℕ, SL2CongrMod (p ^ (k + 1)) (seq (k + 1)).1 (seq k).1 := fun k ↦
    (exists_next_lift_coord x k (seq k).1 (seq k).2).choose_spec.1
  let δ : ℕ+ → SL(2, ℤ) := fun n ↦ (seq (n.1 - 1)).1
  have hδ1 : δ 1 = 1 := rfl
  have hδ_coord : ∀ n : ℕ+,
      halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (n : ℕ))) ((δ n)⁻¹ • τ) = (x.coord n).1 := by
    rintro ⟨_ | k, hk⟩
    · exact absurd hk (Nat.not_lt_zero 0)
    · exact (seq k).2
  have hstep : ∀ n : ℕ+, SL2CongrMod (p ^ (n : ℕ)) (δ (n + 1)) (δ n) := by
    rintro ⟨_ | k, hk⟩
    · exact absurd hk (Nat.not_lt_zero 0)
    · exact hseq_step k
  obtain ⟨γ, hmod, -⟩ := exists_padic_limit_of_sl2Z_steps p δ hstep
  have hγ_mem : γ ∈ sl2PadicPrincipal p :=
    sl2Padic_limit_mem_principal (by rw [hδ1]; exact sl2CongrMod_refl p 1) hmod
  refine ⟨(⟨τ, hτR⟩, ⟨γ, hγ_mem⟩), ?_⟩
  ext n
  rw [padicCMMap_coord_eq_of_lift p D R hR_sub ⟨τ, hτR⟩ ⟨γ, hγ_mem⟩ n (hmod n), hδ_coord n]

theorem padicCMMap_bijective (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (D : ℤ) (hD3 : D ≠ -3)
    (hD4 : D ≠ -4) (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x) :
    Function.Bijective (padicCMMap p D R hR_sub) :=
  ⟨padicCMMap_injective p hp D hD3 hD4 R hR_sub hR_rep,
   padicCMMap_surjective p D R hR_sub hR_rep⟩

/-- Explicit equivalence `R × {γ ∈ SL₂(ℤ_p) | γ ≡ I₂ mod p} ≃ lim_{← n} CM(D, Y(p^n)±)`. -/
def padicCMEquiv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (D : ℤ) (hD3 : D ≠ -3) (hD4 : D ≠ -4)
    (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x) :
    ↥R × ↥(sl2PadicPrincipal p) ≃
      ProjLim (fun n : ℕ+ ↦ ↥(cmShimuraYPM D (p ^ (n : ℕ))))
        (fun _ _ h ↦ coverCMQuot (Nat.pow_dvd_pow p h)
          (gamma_anti_of_dvd (Nat.pow_dvd_pow p h))) :=
  Equiv.ofBijective (padicCMMap p D R hR_sub)
    (padicCMMap_bijective p hp D hD3 hD4 R hR_sub hR_rep)

@[simp]
theorem padicCMEquiv_apply (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (D : ℤ) (hD3 : D ≠ -3)
    (hD4 : D ≠ -4) (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x)
    (z : ↥R × ↥(sl2PadicPrincipal p)) :
    padicCMEquiv p hp D hD3 hD4 R hR_sub hR_rep z = padicCMMap p D R hR_sub z :=
  (rfl)

/-- Theorem 5.3: for an odd prime `p`, negative discriminant `D ≠ -3, -4`, transcendental `t`, and
representative set `R ⊆ ℍ(D, p)±` of `CM(D, Y(p)±)`, there is a canonical bijection
`Gal(K_{O, p^∞}(t^{1/p^∞}) / ℚ(t)) ≃ R × {γ ∈ SL₂(ℤ_p) | γ ≡ I₂ mod p}`. -/
def galOrderRayPadicRadEquiv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (D : ℤ) (hD : IsNegDiscr D)
    (hD3 : D ≠ -3) (hD4 : D ≠ -4) {t : ℂ} (ht : Transcendental ℚ t)
    (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x) :
    Gal(↥(orderRayPadicRadField D hD p t)/↥(ratTransField t)) ≃
      ↥R × ↥(sl2PadicPrincipal p) :=
  (galOrderRayPadicRadEquivProjLimCM D hD p ht).trans
    (padicCMEquiv p hp D hD3 hD4 R hR_sub hR_rep).symm

theorem galOrderRayPadicRadEquivProjLimCM_symm_coord (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (D : ℤ) (hD : IsNegDiscr D) (hD3 : D ≠ -3) (hD4 : D ≠ -4) {t : ℂ}
    (ht : Transcendental ℚ t) (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane D p)
    (hR_rep : ∀ x ∈ cmShimuraYPM D p, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma p) τ = x)
    (z : ↥R × ↥(sl2PadicPrincipal p)) (n : ℕ+) {γn : SL(2, ℤ)}
    (hlift : ∀ i j : Fin 2, ((p : ℤ_[p]) ^ (n : ℕ)) ∣ ((γn i j : ℤ_[p]) - z.2.1 i j)) :
    ((galOrderRayPadicRadEquivProjLimCM D hD p ht
        ((galOrderRayPadicRadEquiv p hp D hD hD3 hD4 ht R hR_sub hR_rep).symm z)).coord n :
          ShimuraCurveYPM (p ^ (n : ℕ))) =
      halfPlaneMk (CongruenceSubgroup.Gamma (p ^ (n : ℕ))) (γn⁻¹ • z.1.1) := by
  dsimp only [galOrderRayPadicRadEquiv]
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply, Equiv.symm_symm, padicCMEquiv_apply]
  exact padicCMMap_coord_eq_of_lift p D R hR_sub z.1 z.2 n hlift

/-- Unconditional existence of a complete set of representatives `R ⊆ ℍ(D, N)±` for
`CM(D, Y(N)±)`. -/
theorem exists_cmShimuraYPM_repSet (D : ℤ) (N : ℕ) :
    ∃ R : Set UpperLowerHalfPlane,
      R ⊆ cmHalfPlane D N ∧
      ∀ x ∈ cmShimuraYPM D N, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma N) τ = x := by
  let rep (x : ↥(cmShimuraYPM D N)) : UpperLowerHalfPlane :=
    ((mem_cmQuotSet_iff).mp x.2).choose
  have hrep_mem (x : ↥(cmShimuraYPM D N)) : rep x ∈ cmHalfPlane D N :=
    ((mem_cmQuotSet_iff).mp x.2).choose_spec.1
  have hrep_mk (x : ↥(cmShimuraYPM D N)) :
      halfPlaneMk (CongruenceSubgroup.Gamma N) (rep x) = x.1 :=
    ((mem_cmQuotSet_iff).mp x.2).choose_spec.2
  refine ⟨Set.range rep, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hrep_mem x
  · refine ⟨rep ⟨x, hx⟩, ⟨⟨⟨x, hx⟩, rfl⟩, hrep_mk ⟨x, hx⟩⟩, ?_⟩
    rintro τ' ⟨⟨y, rfl⟩, hy⟩
    have hyx : y = ⟨x, hx⟩ := Subtype.ext ((hrep_mk y).symm.trans hy)
    rw [hyx]

end Theorem53

/-! ### Intended-Domain Non-Vacuity Witness (`p = 3`, `D = -7`) -/

section NonVacuity

/-- Intended-domain non-vacuity check for Theorem 5.3 at `p = 3`, `D = -7`: verifies all standing
hypotheses, constructs a nonempty representative set `R ⊆ ℍ(-7, 3)±` and a non-identity element
`!![1, 3; 0, 1] ∈ sl2PadicPrincipal 3`, and proves nontriviality of
`Gal(K_{O, 3^∞}(t^{1/3^∞}) / ℚ(t))`. -/
theorem nontrivial_galOrderRayPadicRadField_negSeven_three {t : ℂ} (ht : Transcendental ℚ t) :
    ∃ (h3 : Fact (Nat.Prime 3)) (h7 : IsNegDiscr (-7))
      (R : Set UpperLowerHalfPlane) (hR_sub : R ⊆ cmHalfPlane (-7) 3)
      (hR_rep : ∀ x ∈ cmShimuraYPM (-7) 3, ∃! τ ∈ R, halfPlaneMk (CongruenceSubgroup.Gamma 3) τ = x)
      (τ₀ : ↥R) (γ₁ : ↥(sl2PadicPrincipal 3)),
      γ₁.1 ≠ 1 ∧
      (galOrderRayPadicRadEquiv 3 (by decide) (-7) h7 (by decide) (by decide) ht R hR_sub
        hR_rep).symm (τ₀, ⟨1, one_mem_sl2PadicPrincipal 3⟩) ≠
      (galOrderRayPadicRadEquiv 3 (by decide) (-7) h7 (by decide) (by decide) ht R hR_sub
        hR_rep).symm (τ₀, γ₁) ∧
      Nontrivial (Gal(↥(orderRayPadicRadField (-7) h7 3 t)/↥(ratTransField t))) := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h7 : IsNegDiscr (-7) := (isNegDiscr_iff).mpr ⟨by omega, Or.inr (by decide)⟩
  obtain ⟨R, hR_sub, hR_rep⟩ := exists_cmShimuraYPM_repSet (-7) 3
  let Q₀ : BinaryQuadraticForm ℤ := ⟨2, 1, 1⟩
  have hprim : Q₀.IsPrimitive := by
    rw [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def]
    decide
  have hdisc : Q₀.discrim = -7 := by
    rw [BinaryQuadraticForm.discrim_def, discrim]
    decide
  have hQ₀ : Q₀ ∈ definiteForms (-7) 3 :=
    mem_definiteForms_iff.mpr ⟨hprim, hdisc, by decide, by decide⟩
  let Q₀' : ↥(signedDefiniteForms (-7) 3) :=
    ⟨Q₀, mem_signedDefiniteForms_iff.mpr (Or.inl hQ₀)⟩
  let x₀ := halfPlaneMk (CongruenceSubgroup.Gamma 3) (signedFormPoint h7.lt_zero Q₀')
  have hx₀ : x₀ ∈ cmShimuraYPM (-7) 3 :=
    (mem_cmQuotSet_iff).mpr ⟨_, signedFormPoint_mem_cmHalfPlane h7.lt_zero Q₀', rfl⟩
  obtain ⟨τ₀, ⟨hτ₀R, _⟩, -⟩ := hR_rep x₀ hx₀
  let γ₁ : SL(2, ℤ_[3]) := ⟨!![1, 3; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hγ₁ : γ₁ ∈ sl2PadicPrincipal 3 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ₁]
  have hγ₁_ne : γ₁ ≠ 1 := by
    intro h
    have h01 := congrArg (fun A : SL(2, ℤ_[3]) ↦ A 0 1) h
    simp only [γ₁, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h01
    norm_num at h01
  let e := galOrderRayPadicRadEquiv 3 (by decide) (-7) h7 (by decide) (by decide) ht R hR_sub hR_rep
  have hpair_ne : ((⟨τ₀, hτ₀R⟩ : ↥R), (⟨1, one_mem_sl2PadicPrincipal 3⟩ : ↥(sl2PadicPrincipal 3))) ≠
      (⟨τ₀, hτ₀R⟩, ⟨γ₁, hγ₁⟩) := by
    intro heq
    exact hγ₁_ne (congrArg (fun p : ↥R × ↥(sl2PadicPrincipal 3) ↦ p.2.1) heq).symm
  have hσ_ne : e.symm (⟨τ₀, hτ₀R⟩, ⟨1, one_mem_sl2PadicPrincipal 3⟩) ≠
      e.symm (⟨τ₀, hτ₀R⟩, ⟨γ₁, hγ₁⟩) :=
    fun heq ↦ hpair_ne (e.symm.injective heq)
  exact ⟨h3, h7, R, hR_sub, hR_rep, ⟨τ₀, hτ₀R⟩, ⟨γ₁, hγ₁⟩, hγ₁_ne, hσ_ne, ⟨⟨_, _, hσ_ne⟩⟩⟩

theorem exists_nontrivial_galOrderRayPadicRadField_negSeven_three :
    ∃ (t : ℂ) (_ : Transcendental ℚ t) (h7 : IsNegDiscr (-7)),
      Nontrivial (Gal(↥(orderRayPadicRadField (-7) h7 3 t)/↥(ratTransField t))) := by
  obtain ⟨t, ht⟩ := exists_transcendental_complex
  obtain ⟨_, h7, _, _, _, _, _, _, _, hnt⟩ :=
    nontrivial_galOrderRayPadicRadField_negSeven_three ht
  exact ⟨t, ht, h7, hnt⟩

end NonVacuity

end Papers.arxiv_2505_09163
