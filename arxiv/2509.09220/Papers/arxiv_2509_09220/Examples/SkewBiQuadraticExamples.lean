module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Herrera, Sebastián Higuera, Andrés
   Rubiano, "On the annihilator condition for skew PBW extensions", arXiv:2509.09220v2,
   https://arxiv.org/abs/2509.09220v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09220.Examples.SkewBiQuadratic

import Mathlib.Tactic.FinCases

/-!
# Section 4, Example 3: Counterexamples and Concrete Witness for Skew Bi-Quadratic Algebras

Sharp Case-1 counterexamples for the unguarded identification at `main.tex:497` and a concrete
noncommutative 2-generator witness over `ℚ[X]` for Bavula's skew bi-quadratic algebras
(`Papers.arxiv_2509_09220.Examples.SkewBiQuadratic`, `arXiv:2509.09220v2`).

## Main declarations

* `Papers.arxiv_2509_09220.not_exists_spbw_of_noninjective_sigma` and
  `Papers.arxiv_2509_09220.not_exists_spbw_of_nonunit_q`: Case-1 counterexamples showing that
  even with commuting `σᵢ`, central `qᵢⱼ`, and a PBW basis, omitting injectivity of `σᵢ` (over
  `ℤ × ℤ`) or invertibility of `qᵢⱼ` (over `ℤ`) falsifies the unguarded SPBW claim at
  `main.tex:497`.
* `Papers.arxiv_2509_09220.sbqaWitness_satisfies_main_theorems`: concrete noncommutative
  2-generator SBQA witness over `ℚ[X]` with `σ₀(X) = 2*X`, `σ₁(X) = 3*X`, `δ = 0`, `q₁₀ = 5`,
  satisfying every hypothesis and both right and left Property `(a.c.)`.
-/

public section

namespace Papers.arxiv_2509_09220

open Ring SkewPBWExtension

/-! ### 1. Case-1 Counterexamples for Unguarded `main.tex:497` -/

section Counterexamples

/-- Non-injective ring endomorphism `σ₀(u, v) = (u, u)` on `ℤ × ℤ`. -/
def pairCollapseEndo : ℤ × ℤ →+* ℤ × ℤ where
  toFun p := (p.1, p.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `pairCollapseEndo`. -/
@[simp]
theorem pairCollapseEndo_apply (p : ℤ × ℤ) : pairCollapseEndo p = (p.1, p.1) := by
  rw [pairCollapseEndo]
  rfl

/-- Constant 1-tuple of non-injective endomorphisms `σ₀(u, v) = (u, u)` on `ℤ × ℤ`. -/
abbrev pairCollapseSigma : Fin 1 → (ℤ × ℤ →+* ℤ × ℤ) := fun _ ↦ pairCollapseEndo

/-- Zero skew derivations for the `pairCollapse` counterexample. -/
abbrev pairCollapseDelta :
    ∀ i : Fin 1, TauCeti.SigmaDerivation (pairCollapseSigma i).toIntAlgHom := fun _ ↦ 0

/-- Target Ore extension `(ℤ × ℤ)[x₀; pairCollapseEndo]` for the `pairCollapse`
counterexample. -/
abbrev pairCollapseOre : Type :=
  TauCeti.OreExtension pairCollapseEndo.toIntAlgHom 0

private noncomputable def pairCollapseToOre :
    SBQAlgebra pairCollapseSigma pairCollapseDelta 0 0 0 →+* pairCollapseOre :=
  sbqaLift pairCollapseSigma pairCollapseDelta 0 0 0 TauCeti.OreExtension.CRingHom
    (fun _ ↦ TauCeti.OreExtension.X)
    (fun _ r ↦ by simp [TauCeti.OreExtension.X_mul_C])
    (fun i j hij ↦ absurd hij (by omega))

private noncomputable def pairCollapseOfOre :
    pairCollapseOre →+* SBQAlgebra pairCollapseSigma pairCollapseDelta 0 0 0 :=
  TauCeti.OreExtension.lift (sbqaRingHom pairCollapseSigma pairCollapseDelta 0 0 0)
    (sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 0)
    (fun r ↦ by
      have h := sbqaVar_mul_sbqaRingHom (σ := pairCollapseSigma) (δ := pairCollapseDelta)
        (q := 0) (a := 0) (b := 0) 0 r
      simpa [TauCeti.SigmaDerivation.coe_zero] using h)

/-- Explicit ring isomorphism between the 1-generator SBQA over `ℤ × ℤ` with
`σ₀(u, v) = (u, u)` and the Ore extension `(ℤ × ℤ)[x₀; σ₀]`. -/
noncomputable def pairCollapseSBQAEquivOre :
    SBQAlgebra pairCollapseSigma pairCollapseDelta 0 0 0 ≃+* pairCollapseOre :=
  RingEquiv.ofRingHom pairCollapseToOre pairCollapseOfOre
    (TauCeti.OreExtension.ringHom_ext
      (fun r ↦ by simp [pairCollapseToOre, pairCollapseOfOre])
      (by simp [pairCollapseToOre, pairCollapseOfOre]))
    (sbqaRingHom_ext
      (fun r ↦ by simp [pairCollapseToOre, pairCollapseOfOre])
      (fun i ↦ by fin_cases i; simp [pairCollapseToOre, pairCollapseOfOre]))

/-- The `pairCollapse` SBQA data satisfies the commuting and centrality conditions of
`main.tex:488`. -/
theorem pairCollapse_sbqa_commuting_and_center :
    (∀ i j r, pairCollapseSigma i (pairCollapseSigma j r) =
      pairCollapseSigma j (pairCollapseSigma i r)) ∧
      (∀ i j : Fin 1, j < i → (0 : ℤ × ℤ) ∈ Subring.center (ℤ × ℤ)) :=
  ⟨fun _ _ _ ↦ rfl, fun i j hij ↦ absurd hij (by omega)⟩

/-- The `pairCollapse` SBQA has a PBW basis. -/
theorem pairCollapse_sbqa_hasPBWBasis :
    HasPBWBasis pairCollapseSigma pairCollapseDelta 0 0 0 := by
  rw [hasPBWBasis_iff]
  intro f
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  let c : (Fin 1 → ℕ) →₀ ℤ × ℤ := (pairCollapseSBQAEquivOre f).toFinsupp.mapDomain e.symm
  refine ⟨c, ?_, ?_⟩
  · have hprod : ∀ α : Fin 1 → ℕ,
        (List.ofFn fun i : Fin 1 ↦
          sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 i ^ α i).prod =
          sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 0 ^ α 0 := by
      intro α
      simp
    simp_rw [hprod]
    apply pairCollapseSBQAEquivOre.injective
    rw [map_finsuppSum]
    simp_rw [map_mul, map_pow]
    have hring : ∀ r : ℤ × ℤ,
        pairCollapseSBQAEquivOre (sbqaRingHom pairCollapseSigma pairCollapseDelta 0 0 0 r) =
          TauCeti.OreExtension.C r := fun r ↦ by
      simp [pairCollapseSBQAEquivOre, pairCollapseToOre]
    have hvar : pairCollapseSBQAEquivOre
        (sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 0) = TauCeti.OreExtension.X := by
      simp [pairCollapseSBQAEquivOre, pairCollapseToOre]
    simp_rw [hring, hvar, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])]
    have h0 : ∀ m : ℕ, e.symm m 0 = m := fun _ ↦ rfl
    simp_rw [h0]
    simpa [Finsupp.sum, TauCeti.OreExtension.coeff_def] using
      (TauCeti.OreExtension.sum_monomial_eq (pairCollapseSBQAEquivOre f)).symm
  · intro c' hc'
    have hprod : ∀ α : Fin 1 → ℕ,
        (List.ofFn fun i : Fin 1 ↦
          sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 i ^ α i).prod =
          sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 0 ^ α 0 := fun α ↦ by simp
    simp_rw [hprod] at hc'
    have hmap := congr_arg pairCollapseSBQAEquivOre hc'
    rw [map_finsuppSum] at hmap
    simp_rw [map_mul, map_pow] at hmap
    have hring : ∀ r : ℤ × ℤ,
        pairCollapseSBQAEquivOre (sbqaRingHom pairCollapseSigma pairCollapseDelta 0 0 0 r) =
          TauCeti.OreExtension.C r := fun r ↦ by
      simp [pairCollapseSBQAEquivOre, pairCollapseToOre]
    have hvar : pairCollapseSBQAEquivOre
        (sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 0) = TauCeti.OreExtension.X := by
      simp [pairCollapseSBQAEquivOre, pairCollapseToOre]
    simp_rw [hring, hvar, TauCeti.OreExtension.C_mul_X_pow_eq_monomial] at hmap
    have hdom : c'.mapDomain e = (pairCollapseSBQAEquivOre f).toFinsupp := by
      refine Finsupp.ext fun m ↦ ?_
      have hm := congr_arg (fun g : pairCollapseOre ↦ g.coeff m) hmap
      rw [Finsupp.sum, TauCeti.OreExtension.finsetSum_coeff] at hm
      rw [Finsupp.mapDomain_equiv_apply]
      have hsum : (∑ α ∈ c'.support,
          (TauCeti.OreExtension.monomial (σ := pairCollapseEndo.toIntAlgHom) (δ := 0)
            (α 0) (c' α)).coeff m) = c' (e.symm m) := by
        simp_rw [TauCeti.OreExtension.coeff_monomial]
        by_cases hmem : e.symm m ∈ c'.support
        · rw [Finset.sum_eq_single (e.symm m)]
          · simp [e]
          · intro α _ hne
            have h0 : α 0 ≠ m := fun hval ↦ hne (by ext i; fin_cases i; exact hval)
            simp [h0]
          · intro hnot
            exact absurd hmem hnot
        · rw [Finsupp.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun α hα ↦ ?_
          have h0 : α 0 ≠ m := fun hval ↦ hmem (by
            have heq : e.symm m = α := by ext i; fin_cases i; exact hval.symm
            simpa [heq] using hα)
          simp [h0]
      rw [← TauCeti.OreExtension.coeff_def, hm, hsum]
    calc
      c' = (c'.mapDomain e).mapDomain e.symm := by
        refine Finsupp.ext fun α ↦ ?_
        rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
          e.symm_apply_apply]
      _ = c := by rw [hdom]

/-- **Case-1 counterexample for non-injective `σ` (`main.tex:497`)**: even when `σ` commutes,
`Q` is central, and `SBQAlgebra` has a PBW basis, omitting injectivity of `σᵢ` prevents
`(sbqaRingHom, sbqaVar)` from forming a `SkewPBWExtension`. -/
theorem not_exists_spbw_of_noninjective_sigma :
    ¬ ∃ E : SkewPBWExtension (ℤ × ℤ) (SBQAlgebra pairCollapseSigma pairCollapseDelta 0 0 0) 1,
      E.toRingHom = sbqaRingHom pairCollapseSigma pairCollapseDelta 0 0 0 ∧
        E.var = sbqaVar pairCollapseSigma pairCollapseDelta 0 0 0 := by
  rintro ⟨E, ht, hv⟩
  have hσ : pairCollapseSigma 0 = E.sigma 0 :=
    (E.sigma_delta_unique 0 (pairCollapseSigma 0) (fun r ↦ pairCollapseDelta 0 r) fun r ↦ by
      rw [ht, hv]
      have h := sbqaVar_mul_sbqaRingHom (σ := pairCollapseSigma) (δ := pairCollapseDelta)
        (q := 0) (a := 0) (b := 0) (0 : Fin 1) r
      simpa using h).1
  have hinj : Function.Injective (pairCollapseSigma 0) := by
    rw [hσ]
    exact E.sigma_injective 0
  have h01 : ((0, 1) : ℤ × ℤ) = (0, 0) := hinj (by simp)
  exact absurd (congr_arg Prod.snd h01) one_ne_zero

/-- Ring endomorphism `p(X) ↦ p(2 * X)` of `Polynomial ℤ`. -/
noncomputable def doubleScalePolyEndo : Polynomial ℤ →+* Polynomial ℤ :=
  (Polynomial.aeval (2 * Polynomial.X : Polynomial ℤ)).toRingHom

/-- `doubleScalePolyEndo` sends `Polynomial.X` to `2 * Polynomial.X`. -/
@[simp]
theorem doubleScalePolyEndo_X :
    doubleScalePolyEndo Polynomial.X = 2 * Polynomial.X := by
  simp [doubleScalePolyEndo]

/-- Constant 2-tuple of identity endomorphisms on `ℤ` for the non-unit `q₁₀ = 2`
counterexample. -/
abbrev twoStepDoubleSigma : Fin 2 → (ℤ →+* ℤ) := fun _ ↦ RingHom.id ℤ

/-- Zero skew derivations for the `twoStepDouble` counterexample. -/
abbrev twoStepDoubleDelta :
    ∀ i : Fin 2, TauCeti.SigmaDerivation (twoStepDoubleSigma i).toIntAlgHom := fun _ ↦ 0

/-- Lower-triangular commutation scalars with `q 1 0 = 2` for the `twoStepDouble`
counterexample. -/
def twoStepDoubleQ : Fin 2 → Fin 2 → ℤ :=
  fun i j ↦ if i = 1 ∧ j = 0 then 2 else 0

/-- Target iterated Ore extension `(ℤ[x₀])[x₁; x₀ ↦ 2 x₀]` for the `twoStepDouble`
counterexample. -/
abbrev twoStepDoubleOre : Type :=
  TauCeti.OreExtension doubleScalePolyEndo.toIntAlgHom 0

private noncomputable def twoStepDoubleToOre :
    SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 →+*
      twoStepDoubleOre :=
  sbqaLift twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0
    (TauCeti.OreExtension.CRingHom.comp (Int.castRingHom (Polynomial ℤ)))
    ![TauCeti.OreExtension.C Polynomial.X, TauCeti.OreExtension.X]
    (fun i r ↦ by
      fin_cases i
      · simp [(Int.cast_commute r _).eq]
      · simp [(Int.cast_commute r _).eq])
    (fun i j hij ↦ by
      revert hij j i
      refine Fin.forall_fin_two.mpr ⟨fun j hij ↦ absurd hij (by omega), ?_⟩
      refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun hij ↦ absurd hij (by omega)⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        RingHom.comp_apply, TauCeti.OreExtension.CRingHom_eq_C]
      rw [TauCeti.OreExtension.X_mul_C]
      simp only [twoStepDoubleQ, and_self, ↓reduceIte, map_ofNat,
        TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, RingHom.toIntAlgHom_apply,
        doubleScalePolyEndo_X, ← TauCeti.OreExtension.CRingHom_eq_C, map_mul, zero_mul, add_zero,
        Finset.sum_const_zero]
      rw [mul_assoc, sub_self])

private theorem twoStepDouble_var1_mul_poly (p : Polynomial ℤ) :
    sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
        Polynomial.aeval (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0) p =
      Polynomial.aeval (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0)
          (doubleScalePolyEndo p) *
        sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, mul_add, add_mul, ihp, ihq]
  | monomial n c =>
    have hpow : ∀ k : ℕ,
        sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
            sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ k =
          (2 : ℤ) ^ k • (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ k *
            sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h10 : sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
              sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 =
            2 * (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 *
              sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1) := by
          have h := sbqaVar_mul_sbqaVar_of_lt (σ := twoStepDoubleSigma) (δ := twoStepDoubleDelta)
            (q := twoStepDoubleQ) (a := 0) (b := 0) (by decide : (0 : Fin 2) < 1)
          simp only [twoStepDoubleQ, and_self, ↓reduceIte, map_ofNat, Pi.zero_apply, map_zero,
            zero_mul, Finset.sum_const_zero, add_zero] at h
          exact sub_eq_zero.mp h
        calc
          sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
              sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ (k + 1)
              = (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
                  sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0) *
                  sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ k := by
                rw [pow_succ', mul_assoc]
          _ = 2 * (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 *
                (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
                  sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ k)) := by
                rw [h10, mul_assoc, mul_assoc]
          _ = (2 : ℤ) ^ (k + 1) •
                (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ (k + 1) *
                  sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1) := by
                rw [ih]
                simp only [pow_succ', zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
                  mul_assoc]
                have hcomm :
                    sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 *
                        (2 : SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta
                          twoStepDoubleQ 0 0) ^ k =
                      (2 : SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta
                          twoStepDoubleQ 0 0) ^ k *
                        sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 := by
                  simpa using ((Nat.cast_commute 2
                    (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0)).pow_left
                    k).symm.eq
                rw [← mul_assoc
                  (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0),
                  hcomm, mul_assoc]
    have hmono : doubleScalePolyEndo (Polynomial.monomial n c) =
        Polynomial.C c * (2 * Polynomial.X) ^ n := by
      simp [doubleScalePolyEndo, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmono, map_mul, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.aeval_monomial, map_ofNat]
    calc
      sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
          (algebraMap ℤ _ c *
            sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ n)
          = algebraMap ℤ _ c *
              (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 *
                sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ n) := by
            rw [← mul_assoc, ← mul_assoc, (Algebra.commutes c _).symm]
      _ = algebraMap ℤ _ c * ((2 : ℤ) ^ n •
            (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ n *
              sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1)) := by
            rw [hpow n]
      _ = algebraMap ℤ _ c *
            (2 * sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0) ^ n *
            sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 := by
            have hcomm : Commute
                (2 : SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0)
                (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0) := by
              simpa using Nat.cast_commute 2
                (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0)
            rw [Commute.mul_pow hcomm]
            simp [zsmul_eq_mul, mul_assoc]

private noncomputable def twoStepDoubleOfOre :
    twoStepDoubleOre →+*
      SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 :=
  TauCeti.OreExtension.lift
    (Polynomial.aeval
      (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0)).toRingHom
    (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1)
    (fun p ↦ by simpa using twoStepDouble_var1_mul_poly p)

/-- Explicit ring isomorphism between the 2-generator SBQA over `ℤ` with `x₁ x₀ = 2 x₀ x₁` and
the Ore extension `(ℤ[x₀])[x₁; x₀ ↦ 2 x₀]`. -/
noncomputable def twoStepDoubleSBQAEquivOre :
    SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 ≃+* twoStepDoubleOre :=
  RingEquiv.ofRingHom twoStepDoubleToOre twoStepDoubleOfOre
    (TauCeti.OreExtension.ringHom_ext
      (fun p ↦ by
        induction p using Polynomial.induction_on' with
        | add p q ihp ihq => simp only [map_add, ihp, ihq]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← TauCeti.OreExtension.CRingHom_eq_C,
            map_mul, map_pow, map_mul, map_pow]
          simp [twoStepDoubleToOre, twoStepDoubleOfOre, eq_intCast, map_intCast])
      (by simp [twoStepDoubleToOre, twoStepDoubleOfOre]))
    (sbqaRingHom_ext
      (fun r ↦ by
        have h1 : (twoStepDoubleOfOre.comp twoStepDoubleToOre)
            (sbqaRingHom twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 r) =
            (r : SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0) := by
          simp [twoStepDoubleToOre, twoStepDoubleOfOre, eq_intCast]
        have h2 : sbqaRingHom twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 r =
            (r : SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0) := by
          rw [← Int.cast_id (n := r)]
          exact map_intCast _ r
        exact h1.trans h2.symm)
      (fun i ↦ by
        fin_cases i <;> simp [twoStepDoubleToOre, twoStepDoubleOfOre]))

/-- The `twoStepDouble` SBQA satisfies commuting bijective `σ`, central nonzero `q 1 0 = 2`, and
a PBW basis. -/
theorem twoStepDouble_sbqa_hypotheses :
    (∀ i j r, twoStepDoubleSigma i (twoStepDoubleSigma j r) =
      twoStepDoubleSigma j (twoStepDoubleSigma i r)) ∧
      (∀ i, Function.Bijective (twoStepDoubleSigma i)) ∧
      (∀ i j : Fin 2, j < i → twoStepDoubleQ i j ∈ Subring.center ℤ ∧ twoStepDoubleQ i j ≠ 0) ∧
      HasPBWBasis twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 := by
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ Function.bijective_id, ?_, ?_⟩
  · intro i j hij
    revert hij j i
    refine Fin.forall_fin_two.mpr ⟨fun j hij ↦ absurd hij (by omega), ?_⟩
    refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun hij ↦ absurd hij (by omega)⟩
    exact ⟨Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _, by decide⟩
  · rw [hasPBWBasis_iff]
    intro f
    let S : Finset (Fin 2 → ℕ) :=
      (twoStepDoubleSBQAEquivOre f).toFinsupp.support.biUnion fun k ↦
        ((twoStepDoubleSBQAEquivOre f).coeff k).support.image fun j ↦ ![j, k]
    let c : (Fin 2 → ℕ) →₀ ℤ :=
      Finsupp.onFinset S (fun α ↦ ((twoStepDoubleSBQAEquivOre f).coeff (α 1)).coeff (α 0))
        fun α hα ↦ by
          dsimp only [S]
          refine Finset.mem_biUnion.mpr ⟨α 1, ?_, Finset.mem_image.mpr ⟨α 0, ?_, ?_⟩⟩
          · rw [Finsupp.mem_support_iff, ← TauCeti.OreExtension.coeff_def]
            intro hk
            rw [hk, Polynomial.coeff_zero] at hα
            exact hα rfl
          · exact Polynomial.mem_support_iff.mpr hα
          · ext t; fin_cases t <;> rfl
    have hprod : ∀ α : Fin 2 → ℕ,
        (List.ofFn fun i : Fin 2 ↦
          sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 i ^ α i).prod =
          sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ α 0 *
            sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 ^ α 1 := by
      intro α
      simp [List.ofFn_succ]
    have hmap_term : ∀ (α : Fin 2 → ℕ) (r : ℤ),
        twoStepDoubleSBQAEquivOre
            (sbqaRingHom twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 r *
              (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0 ^ α 0 *
                sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1 ^ α 1)) =
          TauCeti.OreExtension.monomial (α 1) (Polynomial.monomial (α 0) r) := by
      intro α r
      have hring : twoStepDoubleSBQAEquivOre
          (sbqaRingHom twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 r) =
          TauCeti.OreExtension.C (Polynomial.C r) := by
        simp only [twoStepDoubleSBQAEquivOre, RingEquiv.ofRingHom_apply,
          twoStepDoubleToOre, sbqaLift_sbqaRingHom, RingHom.comp_apply,
          TauCeti.OreExtension.CRingHom_eq_C]
        congr 1
      have hx0 : twoStepDoubleSBQAEquivOre
          (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 0) =
          TauCeti.OreExtension.C Polynomial.X := by
        simp [twoStepDoubleSBQAEquivOre, twoStepDoubleToOre]
      have hx1 : twoStepDoubleSBQAEquivOre
          (sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 1) =
          TauCeti.OreExtension.X := by
        simp [twoStepDoubleSBQAEquivOre, twoStepDoubleToOre]
      rw [map_mul, map_mul, map_pow, map_pow, hring, hx0, hx1]
      simp only [← TauCeti.OreExtension.CRingHom_eq_C]
      rw [← map_pow, ← mul_assoc, ← map_mul, TauCeti.OreExtension.CRingHom_eq_C,
        Polynomial.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
    refine ⟨c, ?_, ?_⟩
    · simp_rw [hprod]
      apply twoStepDoubleSBQAEquivOre.injective
      rw [map_finsuppSum]
      simp_rw [hmap_term]
      have hsum : c.sum (fun α r ↦
          TauCeti.OreExtension.monomial (σ := doubleScalePolyEndo.toIntAlgHom) (δ := 0)
            (α 1) (Polynomial.monomial (α 0) r)) = twoStepDoubleSBQAEquivOre f := by
        ext k j
        rw [Finsupp.sum, TauCeti.OreExtension.finsetSum_coeff]
        simp_rw [TauCeti.OreExtension.coeff_monomial]
        have hfin : (∑ α ∈ c.support,
            (if α 1 = k then Polynomial.monomial (α 0) (c α) else 0)).coeff j =
            ∑ α ∈ c.support, if α = ![j, k] then c α else 0 := by
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          by_cases h1 : α 1 = k
          · by_cases h0 : α 0 = j
            · simp [h1, h0, funext_iff, Fin.forall_fin_two]
            · simp [h1, h0, Polynomial.coeff_monomial, funext_iff, Fin.forall_fin_two]
          · simp [h1, funext_iff, Fin.forall_fin_two]
        rw [hfin, Finset.sum_ite_eq']
        by_cases hmem : ![j, k] ∈ c.support
        · simp [hmem, c]
        · have hc0 := Finsupp.notMem_support_iff.mp hmem
          simpa [hmem, c] using hc0.symm
      exact hsum.symm
    · intro c' hc'
      simp_rw [hprod] at hc'
      have hmap := congr_arg twoStepDoubleSBQAEquivOre hc'
      rw [map_finsuppSum] at hmap
      simp_rw [hmap_term] at hmap
      ext α
      have hjk := congr_arg (fun g : twoStepDoubleOre ↦ (g.coeff (α 1)).coeff (α 0)) hmap
      rw [Finsupp.sum, TauCeti.OreExtension.finsetSum_coeff] at hjk
      simp_rw [TauCeti.OreExtension.coeff_monomial] at hjk
      rw [Polynomial.finsetSum_coeff] at hjk
      have hsimp : ∑ β ∈ c'.support,
          (if β 1 = α 1 then Polynomial.monomial (β 0) (c' β) else 0).coeff (α 0) = c' α := by
        have heq : ∑ β ∈ c'.support,
            (if β 1 = α 1 then Polynomial.monomial (β 0) (c' β) else 0).coeff (α 0) =
            ∑ β ∈ c'.support, if β = α then c' β else 0 := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          by_cases h1 : β 1 = α 1
          · by_cases h0 : β 0 = α 0
            · simp [h1, h0, funext_iff, Fin.forall_fin_two]
            · simp [h1, h0, Polynomial.coeff_monomial, funext_iff, Fin.forall_fin_two]
          · simp [h1, funext_iff, Fin.forall_fin_two]
        rw [heq, Finset.sum_ite_eq']
        by_cases hmem : α ∈ c'.support
        · simp [hmem]
        · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
      rw [hsimp] at hjk
      simpa [c] using hjk.symm

/-- **Case-1 counterexample for non-unit `q_{ij}` (`main.tex:497`)**: even when `σ` is commuting
and bijective, `q 1 0 = 2 ∈ Z(ℤ) \ {0}`, and `SBQAlgebra` has a PBW basis, omitting
invertibility of `q 1 0` prevents `(sbqaRingHom, sbqaVar)` from forming a `SkewPBWExtension`. -/
theorem not_exists_spbw_of_nonunit_q :
    ¬ ∃ E : SkewPBWExtension ℤ
        (SBQAlgebra twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0) 2,
      E.toRingHom = sbqaRingHom twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 ∧
        E.var = sbqaVar twoStepDoubleSigma twoStepDoubleDelta twoStepDoubleQ 0 0 := by
  rintro ⟨E, ht, hv⟩
  have hrel : E.var 1 * E.var 0 =
      E.toRingHom 2 * E.monomial (Pi.single 0 1 + Pi.single 1 1) := by
    rw [E.monomial_pair_of_lt (by decide : (0 : Fin 2) < 1), ht, hv]
    have h := sbqaVar_mul_sbqaVar_of_lt (σ := twoStepDoubleSigma) (δ := twoStepDoubleDelta)
      (q := twoStepDoubleQ) (a := 0) (b := 0) (by decide : (0 : Fin 2) < 1)
    simp only [twoStepDoubleQ, and_self, ↓reduceIte, Pi.zero_apply, map_zero,
      zero_mul, Finset.sum_const_zero, add_zero] at h
    exact sub_eq_zero.mp h
  have hcc : E.commCoeff 0 1 = 2 := by
    rw [E.commCoeff_def 0 1, hrel, E.coeff_toRingHom_mul_monomial, Finsupp.single_eq_same]
  obtain ⟨d', hd'⟩ := E.exists_left_inv_commCoeff 0 1 (by decide : (0 : Fin 2) < 1)
  rw [hcc] at hd'
  omega

end Counterexamples

/-! ### 2. Concrete 2-Generator Noncommutative Witness over `ℚ[X]` -/

section ConcreteWitness

/-- Scaling `ℚ`-algebra endomorphism `p(X) ↦ p(c * X)` on `Polynomial ℚ`. -/
noncomputable def polyScaleAlgHom (c : ℚ) : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ :=
  Polynomial.aeval (c • Polynomial.X : Polynomial ℚ)

private theorem polyScaleAlgHom_comp (c d : ℚ) :
    (polyScaleAlgHom c).comp (polyScaleAlgHom d) = polyScaleAlgHom (d * c) := by
  apply Polynomial.algHom_ext
  simp [polyScaleAlgHom, mul_smul]

private theorem polyScaleAlgHom_one : polyScaleAlgHom 1 = AlgHom.id ℚ (Polynomial ℚ) := by
  apply Polynomial.algHom_ext
  simp [polyScaleAlgHom]

/-- `ℚ[X]` endomorphisms `σ₀(X) = 2*X` and `σ₁(X) = 3*X` for the concrete 2-generator SBQA
witness. -/
noncomputable def sbqaWitnessSigma : Fin 2 → (Polynomial ℚ →+* Polynomial ℚ) :=
  ![(polyScaleAlgHom 2).toRingHom, (polyScaleAlgHom 3).toRingHom]

/-- Evaluation of `sbqaWitnessSigma 0` at `Polynomial.X`. -/
@[simp]
theorem sbqaWitnessSigma_zero_X :
    sbqaWitnessSigma 0 Polynomial.X = 2 * Polynomial.X := by
  simp [sbqaWitnessSigma, polyScaleAlgHom, Algebra.smul_def, map_ofNat]

/-- Evaluation of `sbqaWitnessSigma 1` at `Polynomial.X`. -/
@[simp]
theorem sbqaWitnessSigma_one_X :
    sbqaWitnessSigma 1 Polynomial.X = 3 * Polynomial.X := by
  simp [sbqaWitnessSigma, polyScaleAlgHom, Algebra.smul_def, map_ofNat]

/-- Zero derivations for the concrete 2-generator SBQA witness. -/
noncomputable def sbqaWitnessDelta :
    ∀ i : Fin 2, TauCeti.SigmaDerivation (sbqaWitnessSigma i).toIntAlgHom := fun _ ↦ 0

@[simp]
private theorem sbqaWitnessDelta_apply (i : Fin 2) (p : Polynomial ℚ) :
    sbqaWitnessDelta i p = 0 := by
  rw [sbqaWitnessDelta]
  rfl

/-- Lower-triangular commutation scalars with `q 1 0 = 5` for the concrete 2-generator SBQA
witness. -/
noncomputable def sbqaWitnessQ : Fin 2 → Fin 2 → Polynomial ℚ :=
  fun i j ↦ if i = 1 ∧ j = 0 then 5 else 0

/-- First iterated Ore extension `(ℚ[X])[x₀; σ₀]` for the concrete 2-generator witness. -/
noncomputable abbrev sbqaWitnessOre1 : Type :=
  TauCeti.OreExtension (polyScaleAlgHom 2) 0

private theorem sbqaWitnessSigma_comm (p : Polynomial ℚ) :
    sbqaWitnessSigma 0 (sbqaWitnessSigma 1 p) = sbqaWitnessSigma 1 (sbqaWitnessSigma 0 p) := by
  have h1 := AlgHom.congr_fun (polyScaleAlgHom_comp 2 3) p
  have h2 := AlgHom.congr_fun (polyScaleAlgHom_comp 3 2) p
  have hm : (3 * 2 : ℚ) = 2 * 3 := by ring
  rw [hm] at h1
  simpa [sbqaWitnessSigma] using h1.trans h2.symm

/-- Twist `ℚ`-algebra endomorphism on `sbqaWitnessOre1` sending `p ↦ σ₁(p)` and `x₀ ↦ 5 x₀`. -/
noncomputable def sbqaWitnessOre1Twist : sbqaWitnessOre1 →ₐ[ℚ] sbqaWitnessOre1 :=
  TauCeti.OreExtension.liftAlgHom
    (TauCeti.OreExtension.CAlgHom.comp (polyScaleAlgHom 3))
    (5 * TauCeti.OreExtension.X)
    (fun p ↦ by
      simp only [AlgHom.comp_apply, TauCeti.OreExtension.CAlgHom_eq_C]
      rw [mul_assoc, TauCeti.OreExtension.X_mul_C]
      simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
      have hcomm : polyScaleAlgHom 2 (polyScaleAlgHom 3 p) =
          polyScaleAlgHom 3 (polyScaleAlgHom 2 p) := by
        simpa [sbqaWitnessSigma] using sbqaWitnessSigma_comm p
      have h5 : (5 : sbqaWitnessOre1) *
          TauCeti.OreExtension.C ((polyScaleAlgHom 3) ((polyScaleAlgHom 2) p)) =
          TauCeti.OreExtension.C ((polyScaleAlgHom 3) ((polyScaleAlgHom 2) p)) * 5 := by
        simpa using (Nat.cast_commute 5
          (TauCeti.OreExtension.C ((polyScaleAlgHom 3) ((polyScaleAlgHom 2) p)))).eq
      rw [hcomm, ← mul_assoc, h5, mul_assoc])

@[simp]
private theorem sbqaWitnessOre1Twist_C (p : Polynomial ℚ) :
    sbqaWitnessOre1Twist (TauCeti.OreExtension.C p) =
      TauCeti.OreExtension.C (polyScaleAlgHom 3 p) := by
  simp [sbqaWitnessOre1Twist, TauCeti.OreExtension.CAlgHom_eq_C]

@[simp]
private theorem sbqaWitnessOre1Twist_X :
    sbqaWitnessOre1Twist TauCeti.OreExtension.X = 5 * TauCeti.OreExtension.X := by
  simp [sbqaWitnessOre1Twist]

/-- Second iterated Ore extension `(ℚ[X])[x₀; σ₀][x₁; τ]` for the concrete 2-generator
witness. -/
noncomputable abbrev sbqaWitnessOre2 : Type :=
  TauCeti.OreExtension sbqaWitnessOre1Twist 0

private noncomputable def sbqaWitnessToOre2 :
    SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 →+* sbqaWitnessOre2 :=
  sbqaLift sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0
    (TauCeti.OreExtension.CRingHom.comp TauCeti.OreExtension.CRingHom)
    ![TauCeti.OreExtension.C TauCeti.OreExtension.X, TauCeti.OreExtension.X]
    (fun i p ↦ by
      revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero, RingHom.comp_apply, sbqaWitnessDelta_apply,
          map_zero, add_zero]
        rw [← TauCeti.OreExtension.CRingHom_eq_C, ← map_mul, ← map_mul]
        congr 1
        rw [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.CRingHom_eq_C,
          TauCeti.OreExtension.X_mul_C]
        simp [sbqaWitnessSigma]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, RingHom.comp_apply,
          sbqaWitnessDelta_apply, map_zero, add_zero, TauCeti.OreExtension.CRingHom_eq_C]
        rw [TauCeti.OreExtension.X_mul_C, sbqaWitnessOre1Twist_C]
        have h0 : (0 : TauCeti.SigmaDerivation sbqaWitnessOre1Twist)
            (TauCeti.OreExtension.C p) = 0 := rfl
        rw [h0]
        simp [sbqaWitnessSigma, ← TauCeti.OreExtension.CRingHom_eq_C])
    (fun i j hij ↦ by
      revert hij j i
      refine Fin.forall_fin_two.mpr ⟨fun j hij ↦ absurd hij (by omega), ?_⟩
      refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun hij ↦ absurd hij (by omega)⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        RingHom.comp_apply, TauCeti.OreExtension.CRingHom_eq_C]
      rw [TauCeti.OreExtension.X_mul_C, sbqaWitnessOre1Twist_X]
      have h0 : (0 : TauCeti.SigmaDerivation sbqaWitnessOre1Twist)
          TauCeti.OreExtension.X = 0 := rfl
      rw [h0]
      simp only [sbqaWitnessQ, and_self, ↓reduceIte, ← TauCeti.OreExtension.CRingHom_eq_C,
        Pi.zero_apply, map_mul, map_ofNat, map_zero, zero_mul, add_zero, Finset.sum_const_zero]
      rw [mul_assoc, sub_self])

private noncomputable def sbqaWitnessOfOre1 :
    sbqaWitnessOre1 →+* SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 :=
  TauCeti.OreExtension.lift
    (sbqaRingHom sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0)
    (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0)
    (fun p ↦ by
      have h := sbqaVar_mul_sbqaRingHom (σ := sbqaWitnessSigma) (δ := sbqaWitnessDelta)
        (q := sbqaWitnessQ) (a := 0) (b := 0) 0 p
      rw [sbqaWitnessDelta_apply] at h
      simpa [sbqaWitnessSigma] using h)

private noncomputable def sbqaWitnessOfOre2 :
    sbqaWitnessOre2 →+* SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 :=
  TauCeti.OreExtension.lift sbqaWitnessOfOre1
    (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1)
    (fun u ↦ by
      simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
      induction u using TauCeti.OreExtension.induction_on_mul with
      | C p =>
        simp only [sbqaWitnessOfOre1, TauCeti.OreExtension.lift_C, sbqaWitnessOre1Twist_C]
        have h := sbqaVar_mul_sbqaRingHom (σ := sbqaWitnessSigma) (δ := sbqaWitnessDelta)
          (q := sbqaWitnessQ) (a := 0) (b := 0) 1 p
        rw [sbqaWitnessDelta_apply, map_zero, add_zero] at h
        simpa [sbqaWitnessSigma] using h
      | X =>
        simp only [sbqaWitnessOfOre1, TauCeti.OreExtension.lift_X, sbqaWitnessOre1Twist_X,
          map_mul, map_ofNat]
        have h := sbqaVar_mul_sbqaVar_of_lt (σ := sbqaWitnessSigma) (δ := sbqaWitnessDelta)
          (q := sbqaWitnessQ) (a := 0) (b := 0) (by decide : (0 : Fin 2) < 1)
        simp only [sbqaWitnessQ, and_self, ↓reduceIte, map_ofNat, Pi.zero_apply, map_zero,
          zero_mul, Finset.sum_const_zero, add_zero] at h
        simpa [mul_assoc] using sub_eq_zero.mp h
      | add p q ihp ihq => simp only [map_add, mul_add, add_mul, ihp, ihq]
      | mul p q ihp ihq =>
        rw [map_mul, map_mul, ← mul_assoc, ihp, mul_assoc, ihq, ← mul_assoc,
          ← map_mul sbqaWitnessOfOre1])

/-- Explicit ring isomorphism between the concrete 2-generator SBQA over `ℚ[X]` and the iterated
Ore extension `(ℚ[X])[x₀; σ₀][x₁; τ]`. -/
noncomputable def sbqaWitnessEquivOre2 :
    SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 ≃+* sbqaWitnessOre2 :=
  RingEquiv.ofRingHom sbqaWitnessToOre2 sbqaWitnessOfOre2
    (TauCeti.OreExtension.ringHom_ext
      (fun u ↦ by
        have h := RingHom.congr_fun
          (TauCeti.OreExtension.ringHom_ext (R := Polynomial ℚ) (S := sbqaWitnessOre2)
            (σ := polyScaleAlgHom 2) (δ := 0)
            (f := ((sbqaWitnessToOre2.comp sbqaWitnessOfOre2).comp
              TauCeti.OreExtension.CRingHom))
            (g := TauCeti.OreExtension.CRingHom)
            (fun p ↦ by simp [sbqaWitnessToOre2, sbqaWitnessOfOre2, sbqaWitnessOfOre1])
            (by simp [sbqaWitnessToOre2, sbqaWitnessOfOre2, sbqaWitnessOfOre1])) u
        simpa [TauCeti.OreExtension.CRingHom_eq_C] using h)
      (by simp [sbqaWitnessToOre2, sbqaWitnessOfOre2]))
    (sbqaRingHom_ext
      (fun p ↦ by simp [sbqaWitnessToOre2, sbqaWitnessOfOre2, sbqaWitnessOfOre1])
      (fun i ↦ by fin_cases i <;> simp [sbqaWitnessToOre2, sbqaWitnessOfOre2, sbqaWitnessOfOre1]))

/-- The concrete 2-generator SBQA over `ℚ[X]` has a PBW basis. -/
theorem sbqaWitness_hasPBWBasis :
    HasPBWBasis sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 := by
  rw [hasPBWBasis_iff]
  intro f
  let S : Finset (Fin 2 → ℕ) :=
    (sbqaWitnessEquivOre2 f).toFinsupp.support.biUnion fun k ↦
      ((sbqaWitnessEquivOre2 f).coeff k).toFinsupp.support.image fun j ↦ ![j, k]
  let c : (Fin 2 → ℕ) →₀ Polynomial ℚ :=
    Finsupp.onFinset S (fun α ↦ ((sbqaWitnessEquivOre2 f).coeff (α 1)).coeff (α 0))
      fun α hα ↦ by
        dsimp only [S]
        refine Finset.mem_biUnion.mpr ⟨α 1, ?_, Finset.mem_image.mpr ⟨α 0, ?_, ?_⟩⟩
        · rw [Finsupp.mem_support_iff, ← TauCeti.OreExtension.coeff_def]
          intro hk
          rw [hk, TauCeti.OreExtension.coeff_zero] at hα
          exact hα rfl
        · rw [Finsupp.mem_support_iff, ← TauCeti.OreExtension.coeff_def]
          exact hα
        · ext t; fin_cases t <;> rfl
  have hprod : ∀ α : Fin 2 → ℕ,
      (List.ofFn fun i : Fin 2 ↦
        sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 i ^ α i).prod =
        sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 ^ α 0 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 ^ α 1 := by
    intro α
    simp [List.ofFn_succ]
  have hmap_term : ∀ (α : Fin 2 → ℕ) (r : Polynomial ℚ),
      sbqaWitnessEquivOre2
          (sbqaRingHom sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 r *
            (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 ^ α 0 *
              sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 ^ α 1)) =
        TauCeti.OreExtension.monomial (α 1) (TauCeti.OreExtension.monomial (α 0) r) := by
    intro α r
    have hring : sbqaWitnessEquivOre2
        (sbqaRingHom sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 r) =
        TauCeti.OreExtension.C (TauCeti.OreExtension.C r) := by
      simp [sbqaWitnessEquivOre2, sbqaWitnessToOre2]
    have hx0 : sbqaWitnessEquivOre2
        (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0) =
        TauCeti.OreExtension.C TauCeti.OreExtension.X := by
      simp [sbqaWitnessEquivOre2, sbqaWitnessToOre2]
    have hx1 : sbqaWitnessEquivOre2
        (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1) =
        TauCeti.OreExtension.X := by
      simp [sbqaWitnessEquivOre2, sbqaWitnessToOre2]
    rw [map_mul, map_mul, map_pow, map_pow, hring, hx0, hx1]
    simp only [← TauCeti.OreExtension.CRingHom_eq_C]
    rw [← map_pow, ← mul_assoc, ← map_mul]
    simp only [TauCeti.OreExtension.CRingHom_eq_C,
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
  refine ⟨c, ?_, ?_⟩
  · simp_rw [hprod]
    apply sbqaWitnessEquivOre2.injective
    rw [map_finsuppSum]
    simp_rw [hmap_term]
    have hsum : c.sum (fun α r ↦
        TauCeti.OreExtension.monomial (σ := sbqaWitnessOre1Twist) (δ := 0) (α 1)
          (TauCeti.OreExtension.monomial (σ := polyScaleAlgHom 2) (δ := 0)
            (α 0) r)) = sbqaWitnessEquivOre2 f := by
      ext k j
      rw [Finsupp.sum, TauCeti.OreExtension.finsetSum_coeff]
      simp_rw [TauCeti.OreExtension.coeff_monomial]
      have hfin : (∑ α ∈ c.support,
          (if α 1 = k then
            TauCeti.OreExtension.monomial (σ := polyScaleAlgHom 2) (δ := 0) (α 0) (c α)
          else 0)).coeff j =
          ∑ α ∈ c.support, if α = ![j, k] then c α else 0 := by
        rw [TauCeti.OreExtension.finsetSum_coeff]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases h1 : α 1 = k
        · by_cases h0 : α 0 = j
          · simp [h1, h0, TauCeti.OreExtension.coeff_monomial, funext_iff, Fin.forall_fin_two]
          · simp [h1, h0, TauCeti.OreExtension.coeff_monomial, funext_iff, Fin.forall_fin_two]
        · simp [h1, funext_iff, Fin.forall_fin_two]
      rw [hfin, Finset.sum_ite_eq']
      by_cases hmem : ![j, k] ∈ c.support
      · simp [hmem, c]
      · have hc0 : ((sbqaWitnessEquivOre2 f).coeff k).coeff j = 0 := by
          simpa [c] using Finsupp.notMem_support_iff.mp hmem
        simp [hmem, hc0]
    exact hsum.symm
  · intro c' hc'
    simp_rw [hprod] at hc'
    have hmap := congr_arg sbqaWitnessEquivOre2 hc'
    rw [map_finsuppSum] at hmap
    simp_rw [hmap_term] at hmap
    refine Finsupp.ext fun α ↦ ?_
    have hjk := congr_arg (fun g : sbqaWitnessOre2 ↦ (g.coeff (α 1)).coeff (α 0)) hmap
    rw [Finsupp.sum, TauCeti.OreExtension.finsetSum_coeff] at hjk
    simp_rw [TauCeti.OreExtension.coeff_monomial] at hjk
    rw [TauCeti.OreExtension.finsetSum_coeff] at hjk
    have hsimp : ∑ β ∈ c'.support,
        (if β 1 = α 1 then
          TauCeti.OreExtension.monomial (σ := polyScaleAlgHom 2) (δ := 0) (β 0) (c' β)
        else 0).coeff (α 0) = c' α := by
      have heq : ∑ β ∈ c'.support,
          (if β 1 = α 1 then
            TauCeti.OreExtension.monomial (σ := polyScaleAlgHom 2) (δ := 0) (β 0) (c' β)
          else 0).coeff (α 0) = ∑ β ∈ c'.support, if β = α then c' β else 0 := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        by_cases h1 : β 1 = α 1
        · by_cases h0 : β 0 = α 0
          · simp [h1, h0, TauCeti.OreExtension.coeff_monomial, funext_iff, Fin.forall_fin_two]
          · simp [h1, h0, TauCeti.OreExtension.coeff_monomial, funext_iff, Fin.forall_fin_two]
        · simp [h1, funext_iff, Fin.forall_fin_two]
      rw [heq, Finset.sum_ite_eq']
      by_cases hmem : α ∈ c'.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    rw [hsimp] at hjk
    simpa [c] using hjk.symm

/-- Every `sbqaWitnessSigma i` is bijective. -/
theorem sbqaWitness_bijective : ∀ i : Fin 2, Function.Bijective (sbqaWitnessSigma i) := by
  have hbij : ∀ c : ℚ, c ≠ 0 → Function.Bijective (polyScaleAlgHom c) := fun c hc ↦ by
    refine Function.bijective_iff_has_inverse.mpr ⟨polyScaleAlgHom c⁻¹, ?_, ?_⟩
    · intro p
      have hcomp := AlgHom.congr_fun (polyScaleAlgHom_comp c⁻¹ c) p
      rw [mul_inv_cancel₀ hc, polyScaleAlgHom_one] at hcomp
      exact hcomp
    · intro p
      have hcomp := AlgHom.congr_fun (polyScaleAlgHom_comp c c⁻¹) p
      rw [inv_mul_cancel₀ hc, polyScaleAlgHom_one] at hcomp
      exact hcomp
  intro i
  fin_cases i
  · exact hbij 2 (by norm_num)
  · exact hbij 3 (by norm_num)

/-- In `sbqaWitnessQ`, `sbqaWitnessQ i j` is a unit whenever `j < i`. -/
theorem sbqaWitness_isUnit_q : ∀ i j : Fin 2, j < i → IsUnit (sbqaWitnessQ i j) := by
  intro i j hij
  revert hij j i
  refine Fin.forall_fin_two.mpr ⟨fun j hij ↦ absurd hij (by omega), ?_⟩
  refine Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun hij ↦ absurd hij (by omega)⟩
  refine IsUnit.of_mul_eq_one (Polynomial.C (1 / 5 : ℚ)) ?_
  change sbqaWitnessQ 1 0 * Polynomial.C (1 / 5 : ℚ) = 1
  simp only [sbqaWitnessQ, and_self, ↓reduceIte]
  rw [← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 5, ← Polynomial.C_mul]
  norm_num

/-- Canonical `SkewPBWExtension` structure on the concrete 2-generator SBQA witness over
`ℚ[X]`. -/
noncomputable def sbqaWitnessSPBW :
    SkewPBWExtension (Polynomial ℚ)
      (SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0) 2 :=
  sbqaSPBW sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 sbqaWitness_hasPBWBasis
    (fun i ↦ (sbqaWitness_bijective i).injective) sbqaWitness_isUnit_q

/-- Joint non-vacuity witness for SBQA Theorems 3.3–3.5 on the 2-generator noncommutative SBQA
over `ℚ[X]` with `σ₀(X) = 2*X`, `σ₁(X) = 3*X`, `δ = 0`, `q₁₀ = 5`, `A = 0`, `B = 0`. -/
theorem sbqaWitness_satisfies_main_theorems :
    (∀ i j r, sbqaWitnessSigma i (sbqaWitnessSigma j r) =
      sbqaWitnessSigma j (sbqaWitnessSigma i r)) ∧
      (∀ i j : Fin 2, j < i → sbqaWitnessQ i j ∈ Subring.center (Polynomial ℚ)) ∧
      HasPBWBasis sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 ∧
      (∀ i : Fin 2, Function.Bijective (sbqaWitnessSigma i)) ∧
      (∀ i j : Fin 2, j < i → IsUnit (sbqaWitnessQ i j)) ∧
      sbqaWitnessSPBW.IsBijective ∧ sbqaWitnessSPBW.IsSigmaRigid ∧
      sbqaWitnessSPBW.IsSigmaDeltaCompatible ∧ sbqaWitnessSPBW.IsSA1 ∧
      sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 ≠
        sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 ∧
      HasRightAnnihilatorCondition
        (SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0) ∧
      HasLeftAnnihilatorCondition
        (SBQAlgebra sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0) := by
  have hcomm : ∀ i j r, sbqaWitnessSigma i (sbqaWitnessSigma j r) =
      sbqaWitnessSigma j (sbqaWitnessSigma i r) := by
    intro i j r
    fin_cases i <;> fin_cases j
    · rfl
    · exact sbqaWitnessSigma_comm r
    · exact (sbqaWitnessSigma_comm r).symm
    · rfl
  have hcent : ∀ i j : Fin 2, j < i → sbqaWitnessQ i j ∈ Subring.center (Polynomial ℚ) :=
    fun _ _ _ ↦ Subring.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  have hbij : sbqaWitnessSPBW.IsBijective :=
    (sbqaSPBW_isBijective_iff sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0
      sbqaWitness_hasPBWBasis (fun i ↦ (sbqaWitness_bijective i).injective)
      sbqaWitness_isUnit_q).mpr sbqaWitness_bijective
  have hrig : sbqaWitnessSPBW.IsSigmaRigid := by
    rw [SkewPBWExtension.isSigmaRigid_iff]
    intro p α hp
    rcases mul_eq_zero.mp hp with rfl | h0
    · rfl
    · exact sbqaWitnessSPBW.sigmaPow_injective α (h0.trans (map_zero _).symm)
  have hsdc : sbqaWitnessSPBW.IsSigmaDeltaCompatible := hrig.toIsSigmaDeltaCompatible
  have hsa1 : sbqaWitnessSPBW.IsSA1 := hrig.isSA1
  have hvar : ∀ i : Fin 2, sbqaWitnessSPBW.var i =
      sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 i := fun i ↦ by
    rw [sbqaWitnessSPBW, sbqaSPBW_var]
  have hnoncomm :
      sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 ≠
        sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 := by
    intro heq
    have hcoeff := congr_arg (fun z ↦
      sbqaWitnessSPBW.coeff z (Pi.single 0 1 + Pi.single 1 1)) heq
    have h10 : sbqaWitnessSPBW.coeff
        (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0)
        (Pi.single 0 1 + Pi.single 1 1) = 5 := by
      rw [← hvar 1, ← hvar 0, ← SkewPBWExtension.commCoeff_def, sbqaWitnessSPBW]
      exact (sbqaSPBW_commCoeff_of_lt sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0
        sbqaWitness_hasPBWBasis (fun i ↦ (sbqaWitness_bijective i).injective)
        sbqaWitness_isUnit_q (by decide : (0 : Fin 2) < 1)).trans (by simp [sbqaWitnessQ])
    have h01 : sbqaWitnessSPBW.coeff
        (sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 0 *
          sbqaVar sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0 1)
        (Pi.single 0 1 + Pi.single 1 1) = 1 := by
      rw [← hvar 0, ← hvar 1, add_comm (Pi.single 0 1) (Pi.single 1 1),
        ← SkewPBWExtension.commCoeff_def]
      exact sbqaWitnessSPBW.commCoeff_of_lt 1 0 (by decide : (0 : Fin 2) < 1)
    rw [h10, h01] at hcoeff
    have h51 := congr_arg (fun p : Polynomial ℚ ↦ p.coeff 0) hcoeff
    norm_num at h51
  exact ⟨hcomm, hcent, sbqaWitness_hasPBWBasis, sbqaWitness_bijective, sbqaWitness_isUnit_q,
    hbij, hrig, hsdc, hsa1, hnoncomm,
    sbqa_bijectiveSPBWppTheorem_right sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0
      sbqaWitness_hasPBWBasis sbqaWitness_bijective sbqaWitness_isUnit_q hrig,
    sbqa_bijectiveSPBWppTheorem_left sbqaWitnessSigma sbqaWitnessDelta sbqaWitnessQ 0 0
      sbqaWitness_hasPBWBasis sbqaWitness_bijective sbqaWitness_isUnit_q hrig⟩

end ConcreteWitness

end Papers.arxiv_2509_09220
