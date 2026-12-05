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

public import Papers.arxiv_2509_02439.Defs
public import PaperLib.FieldTheory.DifferentialGalois.AutonomousDerivation
public import PaperLib.FieldTheory.DifferentialGalois.ConstantRelations

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental

/-!
# Constants in Two-Variable Almost-Internal Differential Systems (`arXiv:2509.02439`)

This module formalizes Proposition 1 (lines 100–117) of Partha Kumbhakar and
Varadharaj Ravi Srinivasan, *A note on internality of certain differential systems*
(`arXiv:2509.02439`):

1. **General constant extraction** (`exists_constant_transcendental_of_alg_over_constants`,
   `exists_two_algIndep_constants_of_alg_over_constants`): whenever `M ⊆ L` is a field extension
   inside a differential field extension `(L, D_L) ⊆ (U, D_U)`, `z ∈ L` is transcendental over `M`
   and algebraic over `M(c₁, ..., cₗ)` for some `D_U`-constants `c₁, ..., cₗ`,
   `D_L.constantSubfield` contains an element transcendental over `M`. Applying this iteratively to
   any `M`-algebraically independent pair `(x, y)` algebraic over `M(c₁, ..., cₗ)` yields two
   `M`-algebraically independent `D_U`-constants `u₁, u₂ ∈ M(x, y)`, at least one of which lies
   outside `M(x)`.
2. **Intermediate subfields of transcendence degree `1`**
   (`exists_constant_transcendental_and_trdeg_eq_one_of_intermediate`): any differential
   intermediate field `N` between `M` and `M(x, y)` with `Algebra.trdeg M N = 1` contains a
   `D_U`-constant `v` transcendental over `M` and satisfies
   `Algebra.trdeg D_M.constantSubfield D_N.constantSubfield = 1`.
3. **Proposition 1 (`prop_ddaac_almostInternal_twoVar`)**: for any two-variable rational ODE system
   `sys` almost internal to the constants over `K`, there exists a finitely generated differential
   intermediate field `M` of `U / K` such that over `M`, every generic solution `(x, y)` generates
   two `M`-algebraically independent constants `u₁, u₂ ∈ M(x, y)` (with at least one outside
   `M(x)`), and every intermediate differential field `N` between `M` and `M(x, y)` of
   transcendence degree `1` over `M` satisfies
   `Algebra.trdeg D_M.constantSubfield D_N.constantSubfield = 1` and contains a `D_U`-constant
   transcendental over `M`.

## Main declarations

* `Papers.arxiv_2509_02439.exists_constant_transcendental_of_alg_over_constants`
* `Papers.arxiv_2509_02439.exists_two_algIndep_constants_of_alg_over_constants`
* `Papers.arxiv_2509_02439.exists_constant_transcendental_and_trdeg_eq_one_of_intermediate`
* `Papers.arxiv_2509_02439.prop_ddaac_almostInternal_twoVar`

## Source correspondence

Corresponds to `PKVRS_IC.tex`, Proposition 1 (lines 100–117).
-/

public section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2509_02439

noncomputable section

section Helpers

private lemma exists_mvPolynomial_eq_of_mem_adjoin {M U σ : Type*} [Field M] [Field U] [Algebra M U]
    (c : σ → U) {x : U} (hx : x ∈ Algebra.adjoin M (Set.range c)) :
    ∃ q : MvPolynomial σ M, MvPolynomial.aeval c q = x := by
  refine Algebra.adjoin_induction
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact ⟨MvPolynomial.X i, by simp⟩)
    (fun a ↦ ⟨MvPolynomial.C a, by simp⟩)
    (fun y z _ _ ⟨qy, hqy⟩ ⟨qz, hqz⟩ ↦ ⟨qy + qz, by simp [hqy, hqz]⟩)
    (fun y z _ _ ⟨qy, hqy⟩ ⟨qz, hqz⟩ ↦ ⟨qy * qz, by simp [hqy, hqz]⟩)
    hx

private lemma algebraicIndependent_constants_over_base {k M N : Type*} [CommRing k] [Field M]
    [Field N] [Algebra k M] [Algebra k N] [Algebra M N]
    {D_M : Derivation k M M} {D_N : Derivation k N N}
    (hMN : ∀ a : M, D_N (algebraMap M N a) = algebraMap M N (D_M a))
    {σ : Type*} {s : σ → D_N.constantSubfield}
    (hs : let _ := Derivation.constantSubfieldAlgebra hMN
      AlgebraicIndependent D_M.constantSubfield s) :
    AlgebraicIndependent M (fun i ↦ (s i : N)) := by
  let _ : Algebra D_M.constantSubfield D_N.constantSubfield :=
    Derivation.constantSubfieldAlgebra hMN
  rw [algebraicIndependent_iff_injective_aeval] at hs ⊢
  intro P Q hPQ
  rw [← sub_eq_zero]
  by_contra hne
  have hsub : MvPolynomial.aeval (fun i ↦ (s i : N)) (P - Q) = 0 := by
    rw [map_sub, hPQ, sub_self]
  obtain ⟨R, hR0, hR_eval⟩ := Derivation.exists_mvPolynomial_constantSubfield_aeval_eq_zero hMN
    (fun i ↦ Derivation.mem_constantSubfield_iff.mp (s i).2) hne hsub
  have hmap_eval : ∀ T : MvPolynomial σ D_M.constantSubfield,
      ((MvPolynomial.aeval s T : D_N.constantSubfield) : N) =
        MvPolynomial.aeval (fun i ↦ (s i : N))
          (MvPolynomial.map (algebraMap D_M.constantSubfield M) T) := by
    intro T
    induction T using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
      rfl
    | add p q hp hq =>
      simp only [map_add, Subfield.coe_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Subfield.coe_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hp]
  have hR_N : MvPolynomial.aeval s R = 0 :=
    Subtype.ext (by rw [Subfield.coe_zero, hmap_eval, hR_eval])
  exact hR0 (hs (by rw [hR_N, map_zero]))

private lemma isAlgebraic_algebraAdjoin_intermediateFieldAdjoin {M U : Type*} [Field M] [Field U]
    [Algebra M U] {n : ℕ} (y : Fin n → U) :
    Algebra.IsAlgebraic
      (Algebra.adjoin M (Set.range fun i : Fin n ↦
        (⟨y i, IntermediateField.subset_adjoin M _ ⟨i, rfl⟩⟩ :
          IntermediateField.adjoin M (Set.range y))))
      ↥(IntermediateField.adjoin M (Set.range y)) := by
  let L := IntermediateField.adjoin M (Set.range y)
  let yL : Fin n → L := fun i ↦ ⟨y i, IntermediateField.subset_adjoin M _ ⟨i, rfl⟩⟩
  let R₀ := Algebra.adjoin M (Set.range yL)
  constructor
  intro z
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp z.2
  by_cases hb0 : b = 0
  · rw [hb0, div_zero] at hab
    have hz0 : z = 0 := Subtype.ext hab
    rw [hz0]
    exact isAlgebraic_zero
  · have hmem : ∀ u ∈ Algebra.adjoin M (Set.range y),
        ∃ r : R₀, ((r : L) : U) = u := by
      intro u hu
      refine Algebra.adjoin_induction
        (fun x hx ↦ by
          obtain ⟨i, rfl⟩ := hx
          exact ⟨⟨yL i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, rfl⟩)
        (fun c ↦ ⟨algebraMap M R₀ c, by
          change ((algebraMap M L c : L) : U) = algebraMap M U c
          simp⟩)
        (fun x w _ _ ⟨rx, hrx⟩ ⟨rw', hrw⟩ ↦ ⟨rx + rw', by simp [hrx, hrw]⟩)
        (fun x w _ _ ⟨rx, hrx⟩ ⟨rw', hrw⟩ ↦ ⟨rx * rw', by simp [hrx, hrw]⟩)
        hu
    obtain ⟨ra, hra⟩ := hmem a ha
    obtain ⟨rb, hrb⟩ := hmem b hb
    have hrb0 : rb ≠ 0 := fun h0 ↦ hb0 (by rw [← hrb, h0]; rfl)
    refine ⟨Polynomial.C rb * Polynomial.X - Polynomial.C ra, ?_, ?_⟩
    · intro h0
      have hcoeff := congrArg (fun p ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
      exact hrb0 hcoeff
    · apply Subtype.ext
      have hmul : (z : U) * b = a := by rw [hab, div_mul_cancel₀ _ hb0]
      have hae : ((Polynomial.aeval z (Polynomial.C rb * Polynomial.X - Polynomial.C ra) : L) : U) =
          ((rb : L) : U) * (z : U) - ((ra : L) : U) := by
        rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
        change ((algebraMap R₀ L rb : L) : U) * (z : U) - ((algebraMap R₀ L ra : L) : U) = _
        rfl
      rw [hae, hra, hrb, IntermediateField.coe_zero]
      linear_combination hmul

end Helpers

section MainTheorems

universe u

/-- If `M ⊆ L` is a field extension inside a differential field extension `(L, D_L) ⊆ (U, D_U)`,
`z : L` is transcendental over `M`, and `z` is algebraic over `M(c)` for a finite family `c` of
`D_U`-constants, then `D_L.constantSubfield` contains an element transcendental over `M`. -/
theorem exists_constant_transcendental_of_alg_over_constants
    {k : Type*} {M L U : Type u} [CommRing k] [Field M] [Field L] [Field U]
    [Algebra k L] [Algebra k U] [Algebra M L] [Algebra L U] [Algebra M U]
    [IsScalarTower M L U]
    {D_L : Derivation k L L} {D_U : Derivation k U U}
    (hLU : ∀ a : L, D_U (algebraMap L U a) = algebraMap L U (D_L a))
    {l : ℕ} (c : Fin l → D_U.constantSubfield) {z : L} (hz_tr : Transcendental M z)
    (hz_alg : IsAlgebraic ↥(IntermediateField.adjoin M (Set.range fun p ↦ (c p : U)))
      (algebraMap L U z)) :
    ∃ u : D_L.constantSubfield, Transcendental M (u : L) := by
  classical
  let MC : IntermediateField M U := IntermediateField.adjoin M (Set.range fun p ↦ (c p : U))
  let gen : Fin l → MC := fun p ↦ ⟨(c p : U), IntermediateField.subset_adjoin M _ ⟨p, rfl⟩⟩
  have _ : Algebra.IsAlgebraic (Algebra.adjoin M (Set.range gen)) MC :=
    isAlgebraic_algebraAdjoin_intermediateFieldAdjoin (fun p ↦ (c p : U))
  obtain ⟨t, ht_sub, htb⟩ := exists_isTranscendenceBasis_subset (R := M) (A := MC) (Set.range gen)
  let c_t : t → U := fun b ↦ ((b : MC) : U)
  have hc_t_const : ∀ b : t, D_U (c_t b) = 0 := fun b ↦ by
    obtain ⟨p, hp⟩ := ht_sub b.2
    have hval : c_t b = (c p : U) := congrArg Subtype.val hp.symm
    rw [hval]
    exact Derivation.mem_constantSubfield_iff.mp (c p).2
  have hc_t_ind : AlgebraicIndependent M c_t :=
    htb.1.map (f := MC.val) MC.val.injective.injOn
  let B : IntermediateField M U := IntermediateField.adjoin M (Set.range c_t)
  have hz_B : IsAlgebraic B (algebraMap L U z) := by
    let B_MC : IntermediateField M MC :=
      IntermediateField.adjoin M (Set.range fun b : t ↦ (b : MC))
    let R₀ := Algebra.adjoin M (Set.range fun b : t ↦ (b : MC))
    have hR_alg : Algebra.IsAlgebraic R₀ MC :=
      (htb.1.isTranscendenceBasis_iff_isAlgebraic.mp htb)
    have hR₀_le : R₀ ≤ B_MC.toSubalgebra :=
      Algebra.adjoin_le_iff.mpr fun _ ⟨b, hb⟩ ↦ hb ▸ IntermediateField.subset_adjoin M _ ⟨b, rfl⟩
    let e_B : B_MC ≃ₐ[M] B :=
      (B_MC.equivMap MC.val).trans <| IntermediateField.equivOfEq <| by
        rw [IntermediateField.adjoin_map]
        congr 1
        ext w
        simp [c_t]
    have hB_le_MC : B ≤ MC := IntermediateField.adjoin_le_iff.mpr fun w ⟨b, hb⟩ ↦ hb ▸ (b : MC).2
    let _ : Algebra B MC := RingHom.toAlgebra (IntermediateField.inclusion hB_le_MC).toRingHom
    let _ : IsScalarTower B MC U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let φ : R₀ →+* B := e_B.toRingHom.comp (Subalgebra.inclusion hR₀_le)
    have hφ_inj : Function.Injective φ :=
      e_B.injective.comp (Subalgebra.inclusion_injective hR₀_le)
    have hφ_comp : (algebraMap B MC).comp φ = algebraMap R₀ MC :=
      RingHom.ext fun _ ↦ Subtype.ext rfl
    have hBMC : Algebra.IsAlgebraic B MC := by
      constructor
      intro w
      obtain ⟨p, hp0, hp⟩ := hR_alg.isAlgebraic w
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ_inj).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ_comp]
      exact hp
    exact IsAlgebraic.restrictScalars B hz_alg
  obtain ⟨p, hp0, hp⟩ := hz_B
  have hmem_coeff : ∀ i ∈ p.support, ∃ a b : U,
      a ∈ Algebra.adjoin M (Set.range c_t) ∧ b ∈ Algebra.adjoin M (Set.range c_t) ∧
        b ≠ 0 ∧ (p.coeff i : U) = a / b := by
    intro i hi
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp (p.coeff i).2
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hab
      exact (Polynomial.mem_support_iff.mp hi) (Subtype.ext hab)
    exact ⟨a, b, ha, hb, hb0, hab⟩
  choose a b ha_mem hb_mem hb0 hab using hmem_coeff
  let D : U := ∏ i ∈ p.support.attach, b i.1 i.2
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0 i.1 i.2
  have ha_num : ∀ i : p.support, ∃ num : U,
      num ∈ Algebra.adjoin M (Set.range c_t) ∧ D * (p.coeff i.1 : U) = num := fun i ↦ by
    let D' : U := ∏ j ∈ p.support.attach.erase i, b j.1 j.2
    have hD'_mem : D' ∈ Algebra.adjoin M (Set.range c_t) :=
      (Algebra.adjoin M (Set.range c_t)).prod_mem fun j _ ↦ hb_mem j.1 j.2
    have hD_eq : D = b i.1 i.2 * D' := (Finset.mul_prod_erase _ _ (Finset.mem_attach _ i)).symm
    refine ⟨a i.1 i.2 * D', (Algebra.adjoin M (Set.range c_t)).mul_mem (ha_mem i.1 i.2) hD'_mem, ?_⟩
    rw [hD_eq, hab i.1 i.2]
    field_simp [hb0 i.1 i.2]
  choose num hnum_mem hnum_eq using ha_num
  have hq : ∀ i : p.support, ∃ q : MvPolynomial t M, MvPolynomial.aeval c_t q = num i :=
    fun i ↦ exists_mvPolynomial_eq_of_mem_adjoin c_t (hnum_mem i)
  choose q hq_eq using hq
  let Q : MvPolynomial t L :=
    ∑ i ∈ p.support.attach, MvPolynomial.C (z ^ i.1) * MvPolynomial.map (algebraMap M L) (q i)
  have hQ0 : Q ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hp0
    have hpc0 : (p.coeff i₀ : U) ≠ 0 := fun h0 ↦
      (Polynomial.mem_support_iff.mp hi₀) (Subtype.ext h0)
    have hnum0 : num ⟨i₀, hi₀⟩ ≠ 0 := by
      rw [← hnum_eq ⟨i₀, hi₀⟩]
      exact mul_ne_zero hD0 hpc0
    have hq0 : q ⟨i₀, hi₀⟩ ≠ 0 := fun h0 ↦ hnum0 (by rw [← hq_eq ⟨i₀, hi₀⟩, h0, map_zero])
    obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hq0
    have hqm0 : (q ⟨i₀, hi₀⟩).coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
    intro hQ_zero
    have hcoeff0 := congrArg (fun f : MvPolynomial t L ↦ f.coeff m₀) hQ_zero
    rw [show (0 : MvPolynomial t L).coeff m₀ = 0 from rfl] at hcoeff0
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map] at hcoeff0
    let poly_m₀ : M[X] := ∑ i ∈ p.support.attach,
      Polynomial.C ((q i).coeff m₀) * Polynomial.X ^ i.1
    have hpoly_ne : poly_m₀ ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun f : M[X] ↦ f.coeff i₀) h0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
        Finset.sum_eq_single ⟨i₀, hi₀⟩] at hc0
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc0
        exact hqm0 hc0
      · intro j _ hji
        have hne : j.1 ≠ i₀ := fun heq ↦ hji (Subtype.ext heq)
        simp [hne.symm]
      · intro hn; exact (hn (Finset.mem_attach _ ⟨i₀, hi₀⟩)).elim
    have hev0 : Polynomial.aeval z poly_m₀ = 0 := by
      simp only [poly_m₀, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hcoeff0
      rw [mul_comm]
    exact hz_tr ⟨poly_m₀, hpoly_ne, hev0⟩
  have hQ_eval : MvPolynomial.aeval c_t Q = 0 := by
    have hsum_eval : MvPolynomial.aeval c_t Q =
        D * (Polynomial.aeval (algebraMap L U z) p : U) := by
      simp only [Q, map_sum, map_mul, MvPolynomial.aeval_C]
      have hterm : ∀ i : p.support,
          algebraMap L U (z ^ i.1) *
            MvPolynomial.aeval c_t (MvPolynomial.map (algebraMap M L) (q i)) =
          D * ((p.coeff i.1 : U) * (algebraMap L U z) ^ i.1) := fun i ↦ by
        have h1 : MvPolynomial.aeval c_t (MvPolynomial.map (algebraMap M L) (q i)) =
            MvPolynomial.aeval c_t (q i) := by
          induction q i using MvPolynomial.induction_on with
          | C a =>
            simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
            exact (IsScalarTower.algebraMap_apply M L U a).symm
          | add r₁ r₂ hr₁ hr₂ =>
            simp only [map_add, hr₁, hr₂]
          | mul_X r j hr =>
            simp only [map_mul, hr, MvPolynomial.map_X, MvPolynomial.aeval_X]
        rw [h1, hq_eq i, map_pow, mul_comm (algebraMap L U z ^ i.1), ← mul_assoc, hnum_eq i]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
      congr 1
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
        ← Finset.sum_attach p.support]
      rfl
    have hp' : (Polynomial.aeval (algebraMap L U z) p : U) = 0 := hp
    rw [hsum_eval, hp', mul_zero]
  exact Derivation.exists_transcendental_constantSubfield_of_aeval_constants_eq_zero hLU
    hc_t_const hc_t_ind hQ0 hQ_eval

/-- If `xy : Fin 2 → U` is `M`-algebraically independent and both `xy 0`, `xy 1` are algebraic
over `M(c)` for a finite family `c` of `D_U`-constants, then `M(xy 0, xy 1)` contains two
`M`-algebraically independent `D_U`-constants `u₁, u₂`, at least one of which lies outside
`M⟮xy 0⟯`. -/
theorem exists_two_algIndep_constants_of_alg_over_constants
    {k : Type*} {M U : Type u} [CommRing k] [Field M] [Field U]
    [Algebra k M] [Algebra k U] [Algebra M U] [IsScalarTower k M U]
    {D_U : Derivation k U U}
    {l : ℕ} (c : Fin l → D_U.constantSubfield) {xy : Fin 2 → U}
    (hL_diff : (IntermediateField.adjoin M (Set.range xy)).IsDifferentialIntermediateField D_U)
    (hxy : AlgebraicIndependent M xy)
    (hxy_alg : ∀ j : Fin 2,
      IsAlgebraic ↥(IntermediateField.adjoin M (Set.range fun p ↦ (c p : U))) (xy j)) :
    ∃ u₁ u₂ : D_U.constantSubfield,
      (u₁ : U) ∈ IntermediateField.adjoin M (Set.range xy) ∧
      (u₂ : U) ∈ IntermediateField.adjoin M (Set.range xy) ∧
      AlgebraicIndependent M ![(u₁ : U), (u₂ : U)] ∧
      ((u₁ : U) ∉ M⟮xy 0⟯ ∨ (u₂ : U) ∉ M⟮xy 0⟯) := by
  classical
  let L : IntermediateField M U := IntermediateField.adjoin M (Set.range xy)
  let D_L : Derivation k L L := hL_diff.restrictDerivation
  have hLU : ∀ a : L, D_U (algebraMap L U a) = algebraMap L U (D_L a) := fun _ ↦ rfl
  have hxy_eq : ![xy 0, xy 1] = xy := by
    ext j
    fin_cases j <;> rfl
  have hxy_split : Transcendental M (xy 0) ∧ Transcendental M⟮xy 0⟯ (xy 1) :=
    (algebraicIndependent_finTwo_iff (xy 0) (xy 1)).mp (hxy_eq ▸ hxy)
  let x₀ : L := ⟨xy 0, IntermediateField.subset_adjoin M _ ⟨0, rfl⟩⟩
  have hx₀_tr : Transcendental M x₀ := fun ⟨p, hp0, hp⟩ ↦ hxy_split.1 ⟨p, hp0, by
    have h1 := congrArg L.val hp
    rw [map_zero, ← Polynomial.aeval_algHom_apply L.val] at h1
    exact h1⟩
  obtain ⟨u₁L, hu₁L_tr⟩ :=
    exists_constant_transcendental_of_alg_over_constants hLU c hx₀_tr (hxy_alg 0)
  let u₁ : D_U.constantSubfield := ⟨(u₁L : L), Derivation.mem_constantSubfield_iff.mpr <| by
    change D_U (algebraMap L U (u₁L : L)) = 0
    rw [hLU (u₁L : L), Derivation.mem_constantSubfield_iff.mp u₁L.2, map_zero]⟩
  have hu₁_mem : (u₁ : U) ∈ L := u₁L.1.2
  have hu₁_tr : Transcendental M (u₁ : U) := fun ⟨p, hp0, hp⟩ ↦ hu₁L_tr ⟨p, hp0, by
    apply Subtype.ext
    change L.val (Polynomial.aeval (u₁L : L) p) = 0
    rw [← Polynomial.aeval_algHom_apply L.val]
    exact hp⟩
  let M₁ : IntermediateField M U := M⟮(u₁ : U)⟯
  let _ : IsScalarTower k M₁ U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hM₁_le_L : M₁ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr hu₁_mem
  let L₁ : IntermediateField M₁ U :=
    { L.toSubfield with algebraMap_mem' := fun a ↦ hM₁_le_L a.2 }
  have hL₁_diff : L₁.IsDifferentialIntermediateField D_U := hL_diff
  let D_L₁ : Derivation k L₁ L₁ := hL₁_diff.restrictDerivation
  have hL₁U : ∀ a : L₁, D_U (algebraMap L₁ U a) = algebraMap L₁ U (D_L₁ a) := fun _ ↦ rfl
  have hex_tr_M₁ : ∃ j : Fin 2, Transcendental M₁ (xy j) := by
    by_contra! hall
    have hL₁_alg : Algebra.IsAlgebraic M₁ L₁ := by
      constructor
      intro z
      have hmem_alg : ∀ w ∈ L, IsAlgebraic M₁ w := by
        intro w hw
        induction hw using IntermediateField.adjoin_induction with
        | mem _ hwx =>
          obtain ⟨j, rfl⟩ := hwx
          exact not_not.mp (hall j)
        | algebraMap a =>
          exact isAlgebraic_algebraMap (⟨algebraMap M U a, M₁.algebraMap_mem a⟩ : M₁)
        | add _ _ _ _ ha hb => exact ha.add hb
        | inv _ _ ha => exact IsAlgebraic.inv_iff.mpr ha
        | mul _ _ _ _ ha hb => exact ha.mul hb
      obtain ⟨p, hp0, hp⟩ := hmem_alg z.1 z.2
      refine ⟨p, hp0, ?_⟩
      apply Subtype.ext
      change L₁.val (Polynomial.aeval z p) = 0
      rw [← Polynomial.aeval_algHom_apply L₁.val]
      exact hp
    have htr_M₁L₁ : Algebra.trdeg M₁ L₁ = 0 := trdeg_eq_zero
    have htr_MM₁ : Algebra.trdeg M M₁ = 1 := hu₁_tr.trdeg_adjoin_eq_one
    have htr_ML : Algebra.trdeg M L = 2 := by
      simpa using (algebraicIndependent_iff_trdeg_adjoin_eq xy).mp hxy
    let eLL₁ : L ≃ₐ[M] L₁ :=
      AlgEquiv.ofRingEquiv (f := RingEquiv.refl L) (fun _ ↦ rfl)
    have htr_ML₁ : Algebra.trdeg M L₁ = 2 := (eLL₁.trdeg_eq).symm.trans htr_ML
    have hadd := trdeg_add_eq (R := M) (S := M₁) (A := L₁)
    rw [htr_MM₁, htr_M₁L₁, htr_ML₁, add_zero] at hadd
    norm_num at hadd
  obtain ⟨j₀, hj₀_tr⟩ := hex_tr_M₁
  let z₁ : L₁ := ⟨xy j₀, IntermediateField.subset_adjoin M _ ⟨j₀, rfl⟩⟩
  have hz₁_tr : Transcendental M₁ z₁ := fun ⟨p, hp0, hp⟩ ↦ hj₀_tr ⟨p, hp0, by
    have h1 := congrArg L₁.val hp
    rw [map_zero, ← Polynomial.aeval_algHom_apply L₁.val] at h1
    exact h1⟩
  let Mc : IntermediateField M U := IntermediateField.adjoin M (Set.range fun p ↦ (c p : U))
  let M₁c : IntermediateField M₁ U := IntermediateField.adjoin M₁ (Set.range fun p ↦ (c p : U))
  have hMc_le : Mc ≤ M₁c.restrictScalars M := IntermediateField.adjoin_le_iff.mpr fun w hw ↦
    IntermediateField.subset_adjoin M₁ _ hw
  let _ : Algebra Mc M₁c := RingHom.toAlgebra (IntermediateField.inclusion hMc_le).toRingHom
  let _ : IsScalarTower Mc M₁c U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hz₁_alg : IsAlgebraic M₁c (algebraMap L₁ U z₁) :=
    (hxy_alg j₀).tower_top M₁c
  obtain ⟨u₂L, hu₂L_tr⟩ :=
    exists_constant_transcendental_of_alg_over_constants hL₁U c hz₁_tr hz₁_alg
  let u₂ : D_U.constantSubfield := ⟨(u₂L : L₁), Derivation.mem_constantSubfield_iff.mpr <| by
    change D_U (algebraMap L₁ U (u₂L : L₁)) = 0
    rw [hL₁U (u₂L : L₁), Derivation.mem_constantSubfield_iff.mp u₂L.2, map_zero]⟩
  have hu₂_mem : (u₂ : U) ∈ L := u₂L.1.2
  have hu₂_tr : Transcendental M₁ (u₂ : U) := fun ⟨p, hp0, hp⟩ ↦ hu₂L_tr ⟨p, hp0, by
    apply Subtype.ext
    change L₁.val (Polynomial.aeval (u₂L : L₁) p) = 0
    rw [← Polynomial.aeval_algHom_apply L₁.val]
    exact hp⟩
  have hu₁₂ : AlgebraicIndependent M ![(u₁ : U), (u₂ : U)] :=
    (algebraicIndependent_finTwo_iff (u₁ : U) (u₂ : U)).mpr ⟨hu₁_tr, hu₂_tr⟩
  refine ⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁₂, ?_⟩
  by_contra! hboth
  let u_sub : Fin 2 → M⟮xy 0⟯ :=
    ![⟨(u₁ : U), hboth.1⟩, ⟨(u₂ : U), hboth.2⟩]
  have hcomp : (fun i ↦ ((u_sub i : M⟮xy 0⟯) : U)) = ![(u₁ : U), (u₂ : U)] := by
    ext i
    fin_cases i <;> rfl
  have hu_sub_ind : AlgebraicIndependent M u_sub :=
    (hcomp ▸ hu₁₂).of_comp M⟮xy 0⟯.val
  have hcard := hu_sub_ind.lift_cardinalMk_le_trdeg
  have htr_Mx : Algebra.trdeg M M⟮xy 0⟯ = 1 := hxy_split.1.trdeg_adjoin_eq_one
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_id', htr_Mx] at hcard
  norm_num at hcard

/-- If `(M, D_M) ⊆ (N, D_N) ⊆ (U, D_U)` with `u₁, u₂ ∈ D_U.constantSubfield` algebraically
independent over `M` and `Algebra.trdeg N ↥(IntermediateField.adjoin M S) = 1` (for a field
containing `N` and `u₁, u₂` of transcendence degree `2` over `M`), or equivalently if
`u₁, u₂` belong to an intermediate field `L` with `N ≤ L`, `Algebra.trdeg M L = 2`, and
`Algebra.trdeg M N = 1`, then `D_N.constantSubfield` contains a constant transcendental over `M`
and `Algebra.trdeg D_M.constantSubfield D_N.constantSubfield = 1`. -/
theorem exists_constant_transcendental_and_trdeg_eq_one_of_intermediate
    {k : Type*} {M U : Type u} [CommRing k] [Field M] [Field U]
    [Algebra k M] [Algebra k U] [Algebra M U] [IsScalarTower k M U]
    {D_M : Derivation k M M} {D_U : Derivation k U U}
    (hMU : ∀ a : M, D_U (algebraMap M U a) = algebraMap M U (D_M a))
    {L : IntermediateField M U} (hL_tr : Algebra.trdeg M L = 2)
    {u₁ u₂ : D_U.constantSubfield}
    (hu₁₂ : AlgebraicIndependent M ![(u₁ : U), (u₂ : U)])
    (hu₁_L : (u₁ : U) ∈ L) (hu₂_L : (u₂ : U) ∈ L)
    (N : IntermediateField M U) (hN_le : N ≤ L)
    (hN_diff : N.IsDifferentialIntermediateField D_U)
    (hN_tr : Algebra.trdeg M N = 1) :
    let D_N : Derivation k N N := hN_diff.restrictDerivation
    let _ := Derivation.constantSubfieldAlgebra
      (fun a : M ↦ Subtype.ext (hMU a) : ∀ a : M, D_N (algebraMap M N a) = algebraMap M N (D_M a))
    (∃ v : D_N.constantSubfield, Transcendental M (v : N)) ∧
      Algebra.trdeg D_M.constantSubfield D_N.constantSubfield = 1 := by
  classical
  let D_N : Derivation k N N := hN_diff.restrictDerivation
  have hMN : ∀ a : M, D_N (algebraMap M N a) = algebraMap M N (D_M a) := fun a ↦
    Subtype.ext (hMU a)
  have hNU : ∀ a : N, D_U (algebraMap N U a) = algebraMap N U (D_N a) := fun _ ↦ rfl
  let _ : Algebra D_M.constantSubfield D_N.constantSubfield :=
    Derivation.constantSubfieldAlgebra hMN
  let _ : Algebra N L := RingHom.toAlgebra (IntermediateField.inclusion hN_le)
  let _ : IsScalarTower M N L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower N L U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hlt2 : Algebra.trdeg N L < 2 := by
    have hadd := trdeg_add_eq (R := M) (S := N) (A := L)
    rw [hN_tr, hL_tr] at hadd
    by_contra! hle2
    have h3 : (3 : Cardinal) ≤ 2 := by
      calc (3 : Cardinal) = 1 + 2 := by norm_num
      _ ≤ 1 + Algebra.trdeg N L := add_le_add_right hle2 1
      _ = 2 := hadd
    norm_num at h3
  let uL : Fin 2 → L := ![⟨(u₁ : U), hu₁_L⟩, ⟨(u₂ : U), hu₂_L⟩]
  have hnot_ind : ¬ AlgebraicIndependent N uL := by
    intro hind
    have hcard := hind.lift_cardinalMk_le_trdeg
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at hcard
    exact (hlt2.trans_le hcard).false
  rw [algebraicIndependent_iff_injective_aeval] at hnot_ind
  simp only [Function.Injective, not_forall] at hnot_ind
  obtain ⟨P, Q, hPQ_eval, hPQ_ne⟩ := hnot_ind
  let R : MvPolynomial (Fin 2) N := P - Q
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hPQ_ne
  have hR_evalL : MvPolynomial.aeval uL R = 0 := by
    dsimp [R]
    rw [map_sub, hPQ_eval, sub_self]
  have hR_evalU : MvPolynomial.aeval ![(u₁ : U), (u₂ : U)] R = 0 := by
    have hval := congrArg L.val hR_evalL
    rw [map_zero] at hval
    have h1 : L.val (MvPolynomial.aeval uL R) = MvPolynomial.aeval ![(u₁ : U), (u₂ : U)] R := by
      induction R using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.aeval_C]
        rfl
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, hp]
        congr 1
        fin_cases i <;> rfl
    exact h1.symm.trans hval
  have hc_const : ∀ i : Fin 2, D_U (![(u₁ : U), (u₂ : U)] i) = 0 := fun i ↦ by
    fin_cases i
    · exact Derivation.mem_constantSubfield_iff.mp u₁.2
    · exact Derivation.mem_constantSubfield_iff.mp u₂.2
  obtain ⟨v, hv_tr⟩ := Derivation.exists_transcendental_constantSubfield_of_aeval_constants_eq_zero
    hNU hc_const hu₁₂ hR0 hR_evalU
  refine ⟨⟨v, hv_tr⟩, ?_⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis D_M.constantSubfield D_N.constantSubfield
  have hs_M : AlgebraicIndependent M (fun i : s ↦ ((i : D_N.constantSubfield) : N)) :=
    algebraicIndependent_constants_over_base hMN hs.1
  have hle1 : Algebra.trdeg D_M.constantSubfield D_N.constantSubfield ≤ 1 := by
    have h1 := hs_M.lift_cardinalMk_le_trdeg
    have h2 := hs.lift_cardinalMk_eq_trdeg
    rw [hN_tr] at h1
    exact Cardinal.lift_le.mp (h2.symm.trans_le h1)
  have hne0 : Algebra.trdeg D_M.constantSubfield D_N.constantSubfield ≠ 0 := by
    intro h0
    have _ : Algebra.IsAlgebraic D_M.constantSubfield D_N.constantSubfield :=
      trdeg_eq_zero_iff.mp h0
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := D_M.constantSubfield) v
    have hpM : Polynomial.aeval (v : N) (p.map (algebraMap D_M.constantSubfield M)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
      have h1 := congrArg (algebraMap D_N.constantSubfield N) hp
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
      exact h1
    exact hv_tr ⟨p.map (algebraMap D_M.constantSubfield M), Polynomial.map_ne_zero hp0, hpM⟩
  rcases Cardinal.le_one_iff.mp hle1 with h0 | h1
  · exact absurd h0 hne0
  · exact h1

/-- **Proposition 1 (Kumbhakar–Srinivasan)**: for any two-variable rational
ODE system `sys` over `(K, D_K)` that is almost internal to the constants in `(U, D_U)`, there
exists a finitely generated differential intermediate field `M` of `U / K` such that for every
generic solution `xy = (x, y)` over `M`:
1. `M(x, y)` contains two `M`-algebraically independent `D_U`-constants `u₁, u₂`, at least one of
   which lies outside `M⟮x⟯`;
2. Every intermediate differential field `N` between `M` and `M(x, y)` with `Algebra.trdeg M N = 1`
   contains a `D_U`-constant transcendental over `M` and satisfies
   `Algebra.trdeg D_M.constantSubfield D_N.constantSubfield = 1`. -/
theorem prop_ddaac_almostInternal_twoVar
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (h_ext : ∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a))
    (sys : Fin 2 → FractionRing (MvPolynomial (Fin 2) K))
    (hsys : IsAlmostInternalToConstants (K := K) D_U sys) :
    ∃ (M : IntermediateField K U) (hM_diff : M.IsDifferentialIntermediateField D_U),
      Derivation.IsDiffFinitelyGenerated K hM_diff.restrictDerivation ∧
      ∀ xy : Fin 2 → U,
        IsGenericSolution (K := M) D_U (mapODESystem (algebraMap K M) sys) xy →
        (∃ u₁ u₂ : D_U.constantSubfield,
          (u₁ : U) ∈ IntermediateField.adjoin M (Set.range xy) ∧
          (u₂ : U) ∈ IntermediateField.adjoin M (Set.range xy) ∧
          AlgebraicIndependent M ![(u₁ : U), (u₂ : U)] ∧
          ((u₁ : U) ∉ M⟮xy 0⟯ ∨ (u₂ : U) ∉ M⟮xy 0⟯)) ∧
        (∀ (N : IntermediateField M U),
          N ≤ IntermediateField.adjoin M (Set.range xy) →
          (hN_diff : N.IsDifferentialIntermediateField D_U) →
          Algebra.trdeg M N = 1 →
          let _ : IsScalarTower k M U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
          let D_M : Derivation k M M := hM_diff.restrictDerivation
          let D_N : Derivation k N N := hN_diff.restrictDerivation
          let _ := Derivation.constantSubfieldAlgebra
            (fun _ : M ↦ Subtype.ext rfl :
              ∀ a : M, D_N (algebraMap M N a) = algebraMap M N (D_M a))
          (∃ v : D_N.constantSubfield, Transcendental M (v : N)) ∧
            Algebra.trdeg D_M.constantSubfield D_N.constantSubfield = 1) := by
  classical
  rw [isAlmostInternalToConstants_iff] at hsys
  obtain ⟨m, ySol, hy_gen, hmem⟩ := hsys
  let M : IntermediateField K U := IntermediateField.adjoin K (Set.range (Function.uncurry ySol))
  have hM_diff : M.IsDifferentialIntermediateField D_U :=
    isDifferentialIntermediateField_adjoin_genericSolutions h_ext hy_gen
  have hM_fg : Derivation.IsDiffFinitelyGenerated K hM_diff.restrictDerivation :=
    isDiffFinitelyGenerated_adjoin_genericSolutions h_ext hy_gen
  refine ⟨M, hM_diff, hM_fg, fun xy hxy_M ↦ ?_⟩
  let _ : IsScalarTower k M U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_M : Derivation k M M := hM_diff.restrictDerivation
  have hMU : ∀ a : M, D_U (algebraMap M U a) = algebraMap M U (D_M a) := fun _ ↦ rfl
  have hxy_K : IsGenericSolution (K := K) D_U sys xy := hxy_M.of_intermediateField M
  obtain ⟨l, c, hxy_alg_K⟩ := hmem xy hxy_K
  have hxy_alg_M : ∀ j : Fin 2,
      IsAlgebraic ↥(IntermediateField.adjoin M (Set.range fun p ↦ (c p : U))) (xy j) :=
    fun j ↦ (isAlgebraic_adjoin_intermediateField_iff (K := K)
      (Set.range (Function.uncurry ySol)) (Set.range fun p ↦ (c p : U)) (xy j)).mp
      (hxy_alg_K j)
  let xySol : Fin 1 → Fin 2 → U := fun _ ↦ xy
  have hrange : Set.range (Function.uncurry xySol) = Set.range xy := by
    ext z
    simp [xySol]
  have hL_diff : (IntermediateField.adjoin M (Set.range xy)).IsDifferentialIntermediateField D_U :=
    hrange ▸ isDifferentialIntermediateField_adjoin_genericSolutions hMU (fun _ : Fin 1 ↦ hxy_M)
  obtain ⟨hxy_ind, -⟩ := (isGenericSolution_iff (K := M) D_U _ xy).mp hxy_M
  obtain ⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁₂, hnot_sub⟩ :=
    exists_two_algIndep_constants_of_alg_over_constants c hL_diff hxy_ind hxy_alg_M
  refine ⟨⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁₂, hnot_sub⟩, fun N hN_le hN_diff hN_tr ↦ ?_⟩
  have hL_tr : Algebra.trdeg M ↥(IntermediateField.adjoin M (Set.range xy)) = 2 := by
    simpa using (algebraicIndependent_iff_trdeg_adjoin_eq xy).mp hxy_ind
  exact exists_constant_transcendental_and_trdeg_eq_one_of_intermediate hMU hL_tr hu₁₂
    hu₁_mem hu₂_mem N hN_le hN_diff hN_tr

end MainTheorems

end

end Papers.arxiv_2509_02439
