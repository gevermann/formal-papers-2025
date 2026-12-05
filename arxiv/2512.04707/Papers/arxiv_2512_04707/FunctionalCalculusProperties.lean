module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Papers.arxiv_2512_04707.FunctionalCalculus

/-!
# Algebraic, Order, and Involution Properties of the Functional Calculi

This module formalizes Theorem 11.2(1)–(4) (Subsection 11.3) of Qinghai Huo, Guangbin Ren, and
Irene Sabadini, *Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition*
(`arXiv:2512.04707v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».regCompPow`: iterated regular composition `T^{\circledcirc k}` defined
  recursively by `0 ↦ id H` and `k + 1 ↦ T ⊚ T^{\circledcirc k}`, proved equal on
  `reSubmodule H` to `T^[k]` (`regCompPow_apply_mem_reSubmodule`) and uniquely characterized as
  the para-linear extension of `T^k|_{Re H}` (`eq_regCompPow_of_mem_reSubmodule`).
- `Papers.«arxiv-2512.04707».rightFuncCalc_powVar`,
  `Papers.«arxiv-2512.04707».leftFuncCalc_powVar`: **Theorem 11.2(1)** power preservation
  `Φ(q^k) = T^{\circledcirc k}` and `Ψ(q^k) = T^{\circledcirc k}` for compact para-linear
  self-adjoint operators `T` satisfying the spectral decomposition hypotheses, together with real
  polynomial evaluation formulas (`rightFuncCalc_poly`, `leftFuncCalc_poly`).
- `Papers.«arxiv-2512.04707».reProj_rightFuncCalc_octSMulRight_sub`,
  `Papers.«arxiv-2512.04707».isRightParaLinear_rightFuncCalc`,
  `Papers.«arxiv-2512.04707».reProj_octSMulLeft_sub_leftFuncCalc`,
  `Papers.«arxiv-2512.04707».isLeftParaLinear_leftFuncCalc`: **Theorem 11.2(2)** additivity and
  right/left para-linearity `Re(Φ(f) ◃ p - Φ(f ◃ p)) = 0` and `Re(p ▹ Ψ(f) - Ψ(p ▹ f)) = 0`.
- `Papers.«arxiv-2512.04707».reProj_rightFuncCalc_octMul`,
  `Papers.«arxiv-2512.04707».reProj_leftFuncCalc_octMul`: **Theorem 11.2(3)** real-part
  multiplicativity `Re(Φ(f * g)) = Re(Φ(f) ⊚ Φ(g))` for `f ∈ Re ℛ`, `g ∈ ℛ` (and left
  counterpart for `Ψ`).
- `Papers.«arxiv-2512.04707».rightFuncCalc_octInv`,
  `Papers.«arxiv-2512.04707».leftFuncCalc_octInv`: **Theorem 11.2(4)** involution duality
  `Φ(f^*) = Ψ(f)^*` and `Ψ(f^*) = Φ(f)^*`.

## Source correspondence (`arXiv:2512.04707v1`)

- Subsection 11.3 (`251103Oselfadjoint.tex:1983-2088`,
  `\label{thm:functional_calculus_properties}`):
  - Theorem 11.2(1) (`:1992-1997,2021-2030`): `regCompPow`, `regCompPow_apply_mem_reSubmodule`,
    `eq_regCompPow_of_mem_reSubmodule`, `rightFuncCalc_powVar`, `leftFuncCalc_powVar`,
    `rightFuncCalc_poly`, `leftFuncCalc_poly`.
  - Theorem 11.2(2) (`:1998-2001,2031-2043`): `rightFuncCalc_add`,
    `reProj_rightFuncCalc_octSMulRight_sub`, `isRightParaLinear_rightFuncCalc`,
    `leftFuncCalc_add`, `reProj_octSMulLeft_sub_leftFuncCalc`, `isLeftParaLinear_leftFuncCalc`.
  - Theorem 11.2(3) (`:2003-2007,2045-2063`): `reProj_rightFuncCalc_octMul`,
    `reProj_leftFuncCalc_octMul`.
  - Theorem 11.2(4) (`:2008,2069-2072`): `rightFuncCalc_octInv`, `leftFuncCalc_octInv`.
  - Theorem 11.2(5) (`:2010-2016,2074-2087`): in `FunctionalCalculus.lean`.

## Formalization notes

None for Theorem 11.2(1)–(4).
-/

public section

namespace Papers.arxiv_2512_04707

open Filter TauCeti
open scoped InnerProductSpace Polynomial Topology

/-! ### Iterated Regular Composition `T^{\circledcirc k}` -/

section RegularPowers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- Iterated regular composition `T^{\circledcirc k}` (`251103Oselfadjoint.tex:1997`), defined
recursively by `0 ↦ id H` and `k + 1 ↦ T ⊚ regCompPow T k`. -/
noncomputable def regCompPow (T : ContinuousRightParaLinearMap H H) :
    ℕ → ContinuousRightParaLinearMap H H
  | 0 => ContinuousRightParaLinearMap.id H
  | k + 1 => T.regComp (regCompPow T k)

@[simp]
theorem regCompPow_zero (T : ContinuousRightParaLinearMap H H) :
    regCompPow T 0 = ContinuousRightParaLinearMap.id H := by rfl

@[simp]
theorem regCompPow_succ (T : ContinuousRightParaLinearMap H H) (k : ℕ) :
    regCompPow T (k + 1) = T.regComp (regCompPow T k) := by rfl

theorem regCompPow_one (T : ContinuousRightParaLinearMap H H) :
    regCompPow T 1 = T := by
  rw [regCompPow_succ, regCompPow_zero, ContinuousRightParaLinearMap.regComp_id_right]

/-- On `reSubmodule H`, `regCompPow T k` agrees with the ordinary iterate `T^[k]`. -/
theorem regCompPow_apply_mem_reSubmodule (T : ContinuousRightParaLinearMap H H) (k : ℕ)
    {u : H} (hu : u ∈ reSubmodule H) :
    regCompPow T k u = (T : H → H)^[k] u := by
  induction k generalizing u with
  | zero => simp [regCompPow_zero]
  | succ k ih =>
    rw [regCompPow_succ, ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      ih hu, Function.iterate_succ_apply']

/-- Uniqueness characterization of `T^{\circledcirc k}` (`251103Oselfadjoint.tex:1997`):
`regCompPow T k` is the unique bounded right para-linear operator satisfying
`S u = T^[k] u` for all `u ∈ reSubmodule H`. -/
theorem eq_regCompPow_of_mem_reSubmodule {T S : ContinuousRightParaLinearMap H H} {k : ℕ}
    (hS : ∀ u ∈ reSubmodule H, S u = (T : H → H)^[k] u) :
    S = regCompPow T k :=
  ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ by
    rw [hS u hu, regCompPow_apply_mem_reSubmodule T k hu]

end RegularPowers

/-! ### Theorem 11.2(1)–(4): Properties of `Φ` and `Ψ` -/

section Theorem112

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

/-! #### Theorem 11.2(1): Power Preservation -/

section PowerPreservation

/-- **Theorem 11.2(1)** (`251103Oselfadjoint.tex:1992-1997,2021-2030`) for `Φ`:
given a spectral decomposition `T = ∑' i, λ_i P_{vPos i}` over a weak associative orthonormal
eigenbasis `Sum.elim vPos vKer`, `Φ(q^k) = T^{\circledcirc k}` for every `k : ℕ`. -/
theorem rightFuncCalc_powVar {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hsa : IsParaSelfAdjoint T)
    (hvPos_eig : ∀ i, T (vPos i) = lam i • vPos i)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (hlam_bd : Bornology.IsBounded (spectralSet lam)) (k : ℕ) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
        (BoundedOctFun.powVar hlam_bd k) = regCompPow T k := by
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hvPos_pair : ∀ i : κPos, IsStrongEigenpair T (vPos i) (lam i • 1) := fun i ↦
    (isStrongEigenpair_iff).mpr
      ⟨hvPos_slice i, hvPos_wao.isOctOrthonormal.ne_zero i,
        by rw [hvPos_eig i, octSMulRight_smul_one]⟩
  have hT_slice : ∀ (i : κPos) {u : H}, u ∈ reSubmodule H →
      T (sliceProj (vPos i) (hvPos_slice i) u) = lam i • sliceProj (vPos i) (hvPos_slice i) u := by
    intro i u hu
    have hc := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (hsa.regComp_sliceProj_eq_smul (hvPos_pair i))
    simpa [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      octRe_smul_one] using hc
  induction k with
  | zero =>
    have hone : BoundedOctFun.powVar hlam_bd 0 = BoundedOctFun.one :=
      lp.ext (funext fun q ↦ by
        rw [BoundedOctFun.powVar_zero, BoundedOctFun.coe_octUnit, BoundedOctFun.coe_one])
    rw [hone, rightFuncCalc_one, regCompPow_zero]
  | succ k ih =>
    cases k with
    | zero =>
      rw [regCompPow_one]
      refine ContinuousRightParaLinearMap.ext fun x ↦ ?_
      have h1 := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
        hvKer_wao (BoundedOctFun.mem_reSubmodule_powVar hlam_bd 1) x
      have h1' : HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x)
          (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.powVar hlam_bd 1) x) := by
        have hz : octRe ((BoundedOctFun.powVar hlam_bd 1) ⟨0, zero_mem_spectralSet lam⟩) •
            kerProj vKer hvKer_slice hvKer_wao x = 0 := by
          rw [BoundedOctFun.coe_powVar, pow_one, octRe_smul_one, zero_smul]
        rw [hz, sub_zero] at h1
        refine h1.congr_fun fun i ↦ ?_
        rw [BoundedOctFun.coe_powVar, pow_one, octRe_smul_one]
      exact h1'.unique (hT_sum x)
    | succ m =>
      refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
      rw [regCompPow_succ, ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
        ← ih]
      have hk := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
        hvKer_wao (BoundedOctFun.mem_reSubmodule_powVar hlam_bd (m + 1)) u
      have hk1 := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
        hvKer_wao (BoundedOctFun.mem_reSubmodule_powVar hlam_bd (m + 2)) u
      have hm0 : ((0 : ℝ) ^ (m + 1)) = 0 := zero_pow (Nat.succ_ne_zero m)
      have hm1 : ((0 : ℝ) ^ (m + 2)) = 0 := zero_pow (Nat.succ_ne_zero (m + 1))
      have hk' : HasSum (fun i : κPos ↦ lam i ^ (m + 1) • sliceProj (vPos i) (hvPos_slice i) u)
          (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.powVar hlam_bd (m + 1)) u) := by
        have hz : octRe ((BoundedOctFun.powVar hlam_bd (m + 1)) ⟨0, zero_mem_spectralSet lam⟩) •
            kerProj vKer hvKer_slice hvKer_wao u = 0 := by
          rw [BoundedOctFun.coe_powVar, octRe_smul_one, hm0, zero_smul]
        rw [hz, sub_zero] at hk
        refine hk.congr_fun fun i ↦ ?_
        rw [BoundedOctFun.coe_powVar, octRe_smul_one]
      have hk1' : HasSum (fun i : κPos ↦ lam i ^ (m + 2) • sliceProj (vPos i) (hvPos_slice i) u)
          (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.powVar hlam_bd (m + 2)) u) := by
        have hz : octRe ((BoundedOctFun.powVar hlam_bd (m + 2)) ⟨0, zero_mem_spectralSet lam⟩) •
            kerProj vKer hvKer_slice hvKer_wao u = 0 := by
          rw [BoundedOctFun.coe_powVar, octRe_smul_one, hm1, zero_smul]
        rw [hz, sub_zero] at hk1
        refine hk1.congr_fun fun i ↦ ?_
        rw [BoundedOctFun.coe_powVar, octRe_smul_one]
      have hTk := T.toContinuousLinearMap.hasSum hk'
      have hcong : (fun i : κPos ↦
          T.toContinuousLinearMap (lam i ^ (m + 1) • sliceProj (vPos i) (hvPos_slice i) u)) =
          fun i : κPos ↦ lam i ^ (m + 2) • sliceProj (vPos i) (hvPos_slice i) u := by
        funext i
        rw [map_smul, ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply, hT_slice i hu,
          smul_smul]
        congr 1
      rw [hcong] at hTk
      exact hk1'.unique hTk

/-- **Theorem 11.2(1)** (`251103Oselfadjoint.tex:1992-1997,2017`) for `Ψ`:
`Ψ(q^k) = T^{\circledcirc k}` for every `k : ℕ`. -/
theorem leftFuncCalc_powVar {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hsa : IsParaSelfAdjoint T)
    (hvPos_eig : ∀ i, T (vPos i) = lam i • vPos i)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (hlam_bd : Bornology.IsBounded (spectralSet lam)) (k : ℕ) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
        (BoundedOctFun.powVar hlam_bd k) = regCompPow T k := by
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
    hvKer_wao (BoundedOctFun.mem_reSubmodule_powVar hlam_bd k)]
  exact rightFuncCalc_powVar hvPos_slice lam hvKer_slice hbasis hvKer_wao hsa hvPos_eig hT_sum
    hlam_bd k

/-- Real polynomial evaluation in `BoundedOctFun S` as a finite linear combination of `powVar`. -/
lemma BoundedOctFun.ofRealPoly_eq_sum {S : Set ℝ} (hS : Bornology.IsBounded S) (P : ℝ[X]) :
    ∃ (C : ℝ) (hC : ∀ q : S, |P.eval q.1| ≤ C),
      BoundedOctFun.ofRealFun (fun q : S ↦ P.eval q.1) C hC =
        ∑ k ∈ P.support, P.coeff k • BoundedOctFun.powVar hS k := by
  refine P.induction_on' ?_ ?_
  · intro p q ⟨C₁, hC₁, hp⟩ ⟨C₂, hC₂, hq⟩
    refine ⟨C₁ + C₂, fun x ↦ ?_, ?_⟩
    · rw [Polynomial.eval_add]
      exact (abs_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))
    · refine lp.ext (funext fun x ↦ ?_)
      have hadd := congr_arg (fun f : BoundedOctFun S ↦ f x)
        (show BoundedOctFun.ofRealFun (fun q_1 : S ↦ (p + q).eval q_1.1) (C₁ + C₂)
            (fun y ↦ by rw [Polynomial.eval_add]
                        exact (abs_add_le _ _).trans (add_le_add (hC₁ y) (hC₂ y))) =
            BoundedOctFun.ofRealFun (fun q_1 : S ↦ p.eval q_1.1) C₁ hC₁ +
              BoundedOctFun.ofRealFun (fun q_1 : S ↦ q.eval q_1.1) C₂ hC₂ from
          lp.ext (funext fun y ↦ by
            simp only [BoundedOctFun.coe_ofRealFun, Polynomial.eval_add, lp.coeFn_add,
              Pi.add_apply, add_smul]))
      rw [hp, hq, lp.coeFn_add, Pi.add_apply] at hadd
      rw [hadd]
      simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
        BoundedOctFun.coe_powVar, smul_smul, ← Finset.sum_smul]
      have hep : (∑ i ∈ p.support, p.coeff i * x.1 ^ i) = p.eval x.1 :=
        (Polynomial.eval_eq_sum (p := p) (x := x.1)).symm
      have heq : (∑ i ∈ q.support, q.coeff i * x.1 ^ i) = q.eval x.1 :=
        (Polynomial.eval_eq_sum (p := q) (x := x.1)).symm
      have hepq : (∑ i ∈ (p + q).support, (p + q).coeff i * x.1 ^ i) = (p + q).eval x.1 :=
        (Polynomial.eval_eq_sum (p := p + q) (x := x.1)).symm
      rw [hep, heq, hepq, Polynomial.eval_add, add_smul]
  · intro n a
    refine ⟨|a| * ‖BoundedOctFun.powVar hS n‖ + 1, fun x ↦ ?_, ?_⟩
    · have hpow_le : |x.1 ^ n| ≤ ‖BoundedOctFun.powVar hS n‖ := by
        have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := by rw [← octBasis_zero]; exact norm_octBasis 0
        have hnorm := BoundedOctFun.norm_apply_le (BoundedOctFun.powVar hS n) x
        rwa [BoundedOctFun.coe_powVar, norm_smul, Real.norm_eq_abs, h1, mul_one] at hnorm
      calc |(Polynomial.monomial n a).eval x.1|
          = |a * x.1 ^ n| := by rw [Polynomial.eval_monomial]
        _ = |a| * |x.1 ^ n| := abs_mul a _
        _ ≤ |a| * ‖BoundedOctFun.powVar hS n‖ := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg a)
        _ ≤ |a| * ‖BoundedOctFun.powVar hS n‖ + 1 := le_add_of_nonneg_right zero_le_one
    · refine lp.ext (funext fun x ↦ ?_)
      simp only [BoundedOctFun.coe_ofRealFun, Polynomial.eval_monomial, lp.coeFn_sum,
        Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, BoundedOctFun.coe_powVar, smul_smul]
      by_cases ha : a = 0
      · subst ha; simp [Polynomial.monomial_zero_right]
      · simp [Polynomial.support_monomial n ha]

/-- Real polynomial formula `Φ(x ↦ P.eval x • 1) = ∑ k ∈ P.support, P.coeff k • T^{\circledcirc k}`
used in Theorem 11.3 (`251103Oselfadjoint.tex:2101`). -/
theorem rightFuncCalc_poly {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hsa : IsParaSelfAdjoint T)
    (hvPos_eig : ∀ i, T (vPos i) = lam i • vPos i)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (hlam_bd : Bornology.IsBounded (spectralSet lam))
    (P : ℝ[X]) (C : ℝ) (hC : ∀ q : spectralSet lam, |P.eval q.1| ≤ C) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
        (BoundedOctFun.ofRealFun (fun q : spectralSet lam ↦ P.eval q.1) C hC) =
      ∑ k ∈ P.support, P.coeff k • regCompPow T k := by
  obtain ⟨C', hC', hpoly⟩ := BoundedOctFun.ofRealPoly_eq_sum hlam_bd P
  have heq : BoundedOctFun.ofRealFun (fun q : spectralSet lam ↦ P.eval q.1) C hC =
      BoundedOctFun.ofRealFun (fun q : spectralSet lam ↦ P.eval q.1) C' hC' :=
    lp.ext (funext fun _ ↦ rfl)
  rw [heq, hpoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, rightFuncCalc_powVar hvPos_slice lam hvKer_slice hbasis hvKer_wao hsa hvPos_eig
    hT_sum hlam_bd k]

theorem leftFuncCalc_poly {κPos κKer : Type*}
    {T : ContinuousRightParaLinearMap H H}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (hsa : IsParaSelfAdjoint T)
    (hvPos_eig : ∀ i, T (vPos i) = lam i • vPos i)
    (hT_sum : ∀ x : H, HasSum (fun i : κPos ↦ lam i • sliceProj (vPos i) (hvPos_slice i) x) (T x))
    (hlam_bd : Bornology.IsBounded (spectralSet lam))
    (P : ℝ[X]) (C : ℝ) (hC : ∀ q : spectralSet lam, |P.eval q.1| ≤ C) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
        (BoundedOctFun.ofRealFun (fun q : spectralSet lam ↦ P.eval q.1) C hC) =
      ∑ k ∈ P.support, P.coeff k • regCompPow T k := by
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
    hvKer_wao (BoundedOctFun.mem_reSubmodule_ofRealFun _ _ _)]
  exact rightFuncCalc_poly hvPos_slice lam hvKer_slice hbasis hvKer_wao hsa hvPos_eig hT_sum
    hlam_bd P C hC

end PowerPreservation

/-! #### Theorem 11.2(2): Right and Left Para-Linearity of `Φ` and `Ψ` -/

section ParaLinearity

theorem rightFuncCalc_add {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f g : BoundedOctFun (spectralSet lam)) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f + g) =
      rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f +
        rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g :=
  map_add _ f g

theorem leftFuncCalc_add {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f g : BoundedOctFun (spectralSet lam)) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f + g) =
      leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f +
        leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g :=
  map_add _ f g

/-- **Theorem 11.2(2)** (`251103Oselfadjoint.tex:1998-2001,2031-2043`) for `Φ`:
`Re(Φ(f) ◃ p - Φ(f ◃ p)) = 0` for all `f ∈ ℛ` and `p ∈ 𝕆`. -/
theorem reProj_rightFuncCalc_octSMulRight_sub {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (p : DivisionOctonionReal) :
    reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f ◃ p -
      rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f ◃ p)) = 0 := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu,
    ContinuousRightParaLinearMap.sub_apply,
    ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ _ hu,
    ContinuousRightParaLinearMap.zero_apply]
  have hf := hasSum_rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u
  have hfp := hasSum_rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f ◃ p) u
  have hfp_p := (octSMulRightCLM p).hasSum hf
  have hdiff := hfp_p.sub hfp
  have hre := (reProjCLM (H := H)).hasSum hdiff
  have h0_i : ∀ i : κPos,
      reProjCLM ((octSMulRightCLM p)
        ((sliceProj (vPos i) (hvPos_slice i) ◃ f ⟨lam i, mem_spectralSet_apply lam i⟩) u) -
        (sliceProj (vPos i) (hvPos_slice i) ◃
          (f ◃ p) ⟨lam i, mem_spectralSet_apply lam i⟩) u) = 0 := fun i ↦ by
    rw [reProjCLM_apply, octSMulRightCLM_apply, BoundedOctFun.coe_octSMulRight,
      ← ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ p hu,
      ← ContinuousRightParaLinearMap.sub_apply,
      ← ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu]
    have hass := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (reProj_rightAssoc (sliceProj (vPos i) (hvPos_slice i))
        (f ⟨lam i, mem_spectralSet_apply lam i⟩) p)
    simpa [rightAssoc_def] using hass
  have h0_0 :
      reProj ((kerProj vKer hvKer_slice hvKer_wao ◃ f ⟨0, zero_mem_spectralSet lam⟩) u ◃ p -
        (kerProj vKer hvKer_slice hvKer_wao ◃
          (f ◃ p) ⟨0, zero_mem_spectralSet lam⟩) u) = 0 := by
    rw [BoundedOctFun.coe_octSMulRight,
      ← ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ p hu,
      ← ContinuousRightParaLinearMap.sub_apply,
      ← ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu]
    have hass := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (reProj_rightAssoc (kerProj vKer hvKer_slice hvKer_wao)
        (f ⟨0, zero_mem_spectralSet lam⟩) p)
    simpa [rightAssoc_def] using hass
  have hterm : (fun i : κPos ↦ reProjCLM (octSMulRightCLM p
      ((sliceProj (vPos i) (hvPos_slice i) ◃ f ⟨lam i, mem_spectralSet_apply lam i⟩) u) -
        (sliceProj (vPos i) (hvPos_slice i) ◃
          (f ◃ p) ⟨lam i, mem_spectralSet_apply lam i⟩) u)) = 0 := funext fun i ↦ h0_i i
  rw [hterm] at hre
  have hlim := hre.unique hasSum_zero
  rw [reProjCLM_apply, octSMulRightCLM_apply, octSMulRight_sub_left, map_sub] at hlim
  have hlim' :
      (reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u ◃ p) -
        reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f ◃ p) u)) -
      reProj ((kerProj vKer hvKer_slice hvKer_wao ◃ f ⟨0, zero_mem_spectralSet lam⟩) u ◃ p -
        (kerProj vKer hvKer_slice hvKer_wao ◃
          (f ◃ p) ⟨0, zero_mem_spectralSet lam⟩) u) = 0 := by
    rw [map_sub] at hlim ⊢
    rw [map_sub] at hlim
    have heq :
        (reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u ◃ p) -
          reProj ((kerProj vKer hvKer_slice hvKer_wao ◃
            f ⟨0, zero_mem_spectralSet lam⟩) u ◃ p)) -
        (reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f ◃ p) u) -
          reProj ((kerProj vKer hvKer_slice hvKer_wao ◃
            (f ◃ p) ⟨0, zero_mem_spectralSet lam⟩) u)) = 0 := hlim
    have hrearr :
        (reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u ◃ p) -
          reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f ◃ p) u)) -
        (reProj ((kerProj vKer hvKer_slice hvKer_wao ◃
          f ⟨0, zero_mem_spectralSet lam⟩) u ◃ p) -
          reProj ((kerProj vKer hvKer_slice hvKer_wao ◃
            (f ◃ p) ⟨0, zero_mem_spectralSet lam⟩) u)) =
        (reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u ◃ p) -
          reProj ((kerProj vKer hvKer_slice hvKer_wao ◃
            f ⟨0, zero_mem_spectralSet lam⟩) u ◃ p)) -
        (reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (f ◃ p) u) -
          reProj ((kerProj vKer hvKer_slice hvKer_wao ◃
            (f ◃ p) ⟨0, zero_mem_spectralSet lam⟩) u)) := by abel
    rw [hrearr]
    exact heq
  rw [h0_0, sub_zero, ← map_sub] at hlim'
  exact hlim'

/-- **Theorem 11.2(2)** bundled as `IsRightParaLinear (rightFuncCalc ...)`. -/
theorem isRightParaLinear_rightFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective) :
    IsRightParaLinear
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao) := by
  rw [isRightParaLinear_iff]
  intro p f
  rw [secondRightAssoc_def]
  exact reProj_rightFuncCalc_octSMulRight_sub hvPos_slice lam hvKer_slice hbasis hvKer_wao f p

/-- **Theorem 11.2(2)** (`251103Oselfadjoint.tex:1998-2001,2017`) for `Ψ`:
`Re(Ψ(p ▹ f) - p ▹ Ψ(f)) = 0` (`secondLeftAssoc p f Ψ = 0` under `reProj`) for all `p, f`. -/
theorem reProj_octSMulLeft_sub_leftFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (p : DivisionOctonionReal) (f : BoundedOctFun (spectralSet lam)) :
    reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (p ▹ f) -
      p ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f) = 0 := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu,
    ContinuousRightParaLinearMap.sub_apply,
    ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule p _ hu,
    ContinuousRightParaLinearMap.zero_apply]
  have hf := hasSum_leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u
  have hpf := hasSum_leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (p ▹ f) u
  have hpf_p := (octSMulLeftCLM p).hasSum hf
  have hdiff := hpf.sub hpf_p
  have hre := (reProjCLM (H := H)).hasSum hdiff
  have h0_i : ∀ i : κPos,
      reProjCLM (((p ▹ f) ⟨lam i, mem_spectralSet_apply lam i⟩ ▹
          sliceProj (vPos i) (hvPos_slice i)) u -
        octSMulLeftCLM p ((f ⟨lam i, mem_spectralSet_apply lam i⟩ ▹
          sliceProj (vPos i) (hvPos_slice i)) u)) = 0 := fun i ↦ by
    rw [reProjCLM_apply, octSMulLeftCLM_apply, BoundedOctFun.coe_octSMulLeft,
      ← ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule p _ hu,
      ← ContinuousRightParaLinearMap.sub_apply,
      ← ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu]
    have hass := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (reProj_leftAssoc p (f ⟨lam i, mem_spectralSet_apply lam i⟩)
        (sliceProj (vPos i) (hvPos_slice i)))
    rw [leftAssoc_def, map_sub, ContinuousRightParaLinearMap.zero_apply] at hass
    rw [map_sub]
    exact hass
  have h0_0 :
      reProj (((p ▹ f) ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u -
        p ▹ ((f ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u)) = 0 := by
    rw [BoundedOctFun.coe_octSMulLeft,
      ← ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule p _ hu,
      ← ContinuousRightParaLinearMap.sub_apply,
      ← ContinuousRightParaLinearMap.reProj_apply_of_mem_reSubmodule _ hu]
    have hass := congr_arg (fun S : ContinuousRightParaLinearMap H H ↦ S u)
      (reProj_leftAssoc p (f ⟨0, zero_mem_spectralSet lam⟩)
        (kerProj vKer hvKer_slice hvKer_wao))
    rw [leftAssoc_def, map_sub, ContinuousRightParaLinearMap.zero_apply] at hass
    rw [map_sub]
    exact hass
  have hterm : (fun i : κPos ↦ reProjCLM
      (((p ▹ f) ⟨lam i, mem_spectralSet_apply lam i⟩ ▹ sliceProj (vPos i) (hvPos_slice i)) u -
        octSMulLeftCLM p
          ((f ⟨lam i, mem_spectralSet_apply lam i⟩ ▹ sliceProj (vPos i) (hvPos_slice i)) u))) =
      0 := funext fun i ↦ h0_i i
  rw [hterm] at hre
  have hlim := hre.unique hasSum_zero
  rw [reProjCLM_apply, octSMulLeftCLM_apply, octSMulLeft_sub_right, map_sub] at hlim
  have hlim' :
      (reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (p ▹ f) u) -
        reProj (p ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u)) -
      reProj (((p ▹ f) ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u -
        p ▹ ((f ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) u)) = 0 := by
    rw [map_sub] at hlim ⊢
    rw [map_sub] at hlim
    have heq :
        (reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (p ▹ f) u) -
          reProj (((p ▹ f) ⟨0, zero_mem_spectralSet lam⟩ ▹
            kerProj vKer hvKer_slice hvKer_wao) u)) -
        (reProj (p ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u) -
          reProj (p ▹ ((f ⟨0, zero_mem_spectralSet lam⟩ ▹
            kerProj vKer hvKer_slice hvKer_wao) u))) = 0 := hlim
    have hrearr :
        (reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (p ▹ f) u) -
          reProj (p ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u)) -
        (reProj (((p ▹ f) ⟨0, zero_mem_spectralSet lam⟩ ▹
          kerProj vKer hvKer_slice hvKer_wao) u) -
          reProj (p ▹ ((f ⟨0, zero_mem_spectralSet lam⟩ ▹
            kerProj vKer hvKer_slice hvKer_wao) u))) =
        (reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (p ▹ f) u) -
          reProj (((p ▹ f) ⟨0, zero_mem_spectralSet lam⟩ ▹
            kerProj vKer hvKer_slice hvKer_wao) u)) -
        (reProj (p ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f u) -
          reProj (p ▹ ((f ⟨0, zero_mem_spectralSet lam⟩ ▹
            kerProj vKer hvKer_slice hvKer_wao) u))) := by abel
    rw [hrearr]
    exact heq
  rw [h0_0, sub_zero, ← map_sub] at hlim'
  exact hlim'

/-- **Theorem 11.2(2)** bundled as `IsLeftParaLinear` for `Ψ` (`leftFuncCalc`). -/
theorem isLeftParaLinear_leftFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective) :
    IsLeftParaLinear
      (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao) := by
  rw [isLeftParaLinear_iff]
  intro p f
  rw [secondLeftAssoc_def]
  exact reProj_octSMulLeft_sub_leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao p f

end ParaLinearity

/-! #### Theorem 11.2(3): Real-Part Multiplicativity -/

section RealMultiplicativity

private theorem sliceProj_regComp_funcCalc_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (i : κPos) {g : BoundedOctFun (spectralSet lam)}
    (hg : g ∈ reSubmodule (BoundedOctFun (spectralSet lam))) {u : H} (hu : u ∈ reSubmodule H) :
    sliceProj (vPos i) (hvPos_slice i)
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u) =
      octRe (g ⟨lam i, mem_spectralSet_apply lam i⟩) •
        sliceProj (vPos i) (hvPos_slice i) u := by
  classical
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hs :=
    hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hg u
  have hPi := (sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap.hasSum hs
  have hPi_ker : (sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap
      (octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao u) = 0 := by
    rw [map_smul, ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply,
      ← ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      sliceProj_regComp_kerProj hvPos_slice hvKer_slice hbasis hvKer_wao i,
      ContinuousRightParaLinearMap.zero_apply, smul_zero]
  have hterm : (fun j : κPos ↦
      (sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap
        (octRe (g ⟨lam j, mem_spectralSet_apply lam j⟩) •
          sliceProj (vPos j) (hvPos_slice j) u)) =
      fun j : κPos ↦ if j = i then
        octRe (g ⟨lam i, mem_spectralSet_apply lam i⟩) • sliceProj (vPos i) (hvPos_slice i) u
      else 0 := by
    funext j
    rw [map_smul, ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply,
      ← ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      sliceProj_regComp_weakAssocOrthonormal hvPos_wao hvPos_slice j i]
    split_ifs with hji
    · subst hji; rfl
    · simp
  rw [hterm, map_sub, hPi_ker, sub_zero] at hPi
  exact hPi.unique (hasSum_ite_eq i _)

private theorem kerProj_regComp_funcCalc_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {g : BoundedOctFun (spectralSet lam)}
    (hg : g ∈ reSubmodule (BoundedOctFun (spectralSet lam))) {u : H} (hu : u ∈ reSubmodule H) :
    kerProj vKer hvKer_slice hvKer_wao
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u) =
      octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao u := by
  have hs :=
    hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hg u
  have hP0 := (kerProj vKer hvKer_slice hvKer_wao).toContinuousLinearMap.hasSum hs
  have hP0_ker : (kerProj vKer hvKer_slice hvKer_wao).toContinuousLinearMap
      (octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao u) =
      octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao u := by
    rw [map_smul, ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply,
      ← ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      kerProj_regComp_self]
  have hterm : (fun j : κPos ↦
      (kerProj vKer hvKer_slice hvKer_wao).toContinuousLinearMap
        (octRe (g ⟨lam j, mem_spectralSet_apply lam j⟩) •
          sliceProj (vPos j) (hvPos_slice j) u)) = fun _ ↦ 0 := by
    funext j
    rw [map_smul, ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply,
      ← ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
      kerProj_regComp_sliceProj hvPos_slice hvKer_slice hbasis hvKer_wao j,
      ContinuousRightParaLinearMap.zero_apply, smul_zero]
  rw [hterm, map_sub, hP0_ker] at hP0
  exact sub_eq_zero.mp (hP0.unique hasSum_zero)

/-- Real-valued multiplicativity `Φ(f * g) = Φ(f) ⊚ Φ(g)` for `f, g ∈ Re ℛ`
(`251103Oselfadjoint.tex:2045-2058`). -/
theorem rightFuncCalc_octMul_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f g : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    (hg : g ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul f g) =
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g) := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu]
  have hf_sum := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
    hvKer_wao hf (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u)
  have hfg_mem : OctAlgebra.octMul f g ∈ reSubmodule (BoundedOctFun (spectralSet lam)) := by
    rw [BoundedOctFun.mem_reSubmodule_iff]
    intro q
    rw [BoundedOctFun.coe_octMul,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hg q,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    exact Submodule.smul_mem _ _ one_mem_reSubmodule_oct
  have hfg_sum := hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
    hvKer_wao hfg_mem u
  have hcong : (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
      sliceProj (vPos i) (hvPos_slice i)
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u)) =
      fun i : κPos ↦ octRe ((OctAlgebra.octMul f g) ⟨lam i, mem_spectralSet_apply lam i⟩) •
        sliceProj (vPos i) (hvPos_slice i) u := by
    funext i
    rw [sliceProj_regComp_funcCalc_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao i hg hu,
      smul_smul, BoundedOctFun.coe_octMul,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf
        ⟨lam i, mem_spectralSet_apply lam i⟩,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hg
        ⟨lam i, mem_spectralSet_apply lam i⟩,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, octRe_smul_one, octRe_smul_one,
      octRe_smul_one]
  have h0_eq : octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g u) =
      octRe ((OctAlgebra.octMul f g) ⟨0, zero_mem_spectralSet lam⟩) •
        kerProj vKer hvKer_slice hvKer_wao u := by
    rw [kerProj_regComp_funcCalc_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hg hu,
      smul_smul, BoundedOctFun.coe_octMul,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf ⟨0, zero_mem_spectralSet lam⟩,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hg ⟨0, zero_mem_spectralSet lam⟩,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, octRe_smul_one, octRe_smul_one,
      octRe_smul_one]
  rw [hcong] at hf_sum
  have heq := hf_sum.unique hfg_sum
  rw [h0_eq] at heq
  exact (sub_left_inj.mp heq).symm

/-- Real-valued multiplicativity `Ψ(f * g) = Ψ(f) ⊚ Ψ(g)` for `f, g ∈ Re ℛ`. -/
theorem leftFuncCalc_octMul_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f g : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    (hg : g ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul f g) =
      (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g) := by
  have hfg_mem : OctAlgebra.octMul f g ∈ reSubmodule (BoundedOctFun (spectralSet lam)) := by
    rw [BoundedOctFun.mem_reSubmodule_iff]
    intro q
    rw [BoundedOctFun.coe_octMul,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hg q,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    exact Submodule.smul_mem _ _ one_mem_reSubmodule_oct
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
      hvKer_wao hfg_mem,
    ← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
      hvKer_wao hf,
    ← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
      hvKer_wao hg]
  exact rightFuncCalc_octMul_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf hg

/-- **Theorem 11.2(3)** (`251103Oselfadjoint.tex:2003-2007,2045-2063`) for `Φ`:
for `f ∈ Re ℛ` and `g ∈ ℛ`, `reProj (Φ (f * g)) = reProj (Φ f ⊚ Φ g)`. -/
theorem reProj_rightFuncCalc_octMul {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    (g : BoundedOctFun (spectralSet lam)) :
    reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul f g)) =
      reProj ((rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g)) := by
  have hmul_coord : OctAlgebra.octMul f g =
      ∑ k : Fin 8, OctAlgebra.octMul f (BoundedOctFun.coord g k) ◃ octBasis k := by
    refine lp.ext (funext fun q ↦ ?_)
    rw [lp.coeFn_sum, Finset.sum_apply, BoundedOctFun.coe_octMul]
    conv_lhs => arg 2; rw [BoundedOctFun.eq_sum_coord g]
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [BoundedOctFun.coe_octSMulRight, BoundedOctFun.coe_octSMulRight, BoundedOctFun.coe_octMul,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q, smul_mul_assoc, one_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul]
  have hmul_fgk : ∀ k : Fin 8,
      rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
        (OctAlgebra.octMul f (BoundedOctFun.coord g k)) =
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord g k)) := fun k ↦
    rightFuncCalc_octMul_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf
      (BoundedOctFun.mem_reSubmodule_coord g k)
  have hcomp_coord :
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g) =
      ∑ k : Fin 8,
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
          (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.coord g k) ◃ octBasis k) := by
    rw [← ContinuousRightParaLinearMap.regCompLinearMap_apply]
    conv_lhs =>
      arg 2
      rw [rightFuncCalc_eq_sum_coord hvPos_slice lam hvKer_slice hbasis hvKer_wao g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousRightParaLinearMap.regCompLinearMap_apply]
  have hL : reProj (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (OctAlgebra.octMul f g)) =
      ∑ k : Fin 8, reProj
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (OctAlgebra.octMul f (BoundedOctFun.coord g k) ◃ octBasis k)) := by
    rw [hmul_coord, map_sum, map_sum]
  have hR : reProj ((rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g)) =
      ∑ k : Fin 8, reProj
        (((rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
          (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.coord g k))) ◃ octBasis k) := by
    rw [hcomp_coord, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set Phi_f := rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f
    set Phi_gk := rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.coord g k)
    have h1 : Phi_gk ◃ octBasis k = Phi_gk.regComp (leftMulCLM H (octBasis k)) :=
      (ContinuousRightParaLinearMap.regComp_leftMulCLM_right Phi_gk (octBasis k)).symm
    have h2 : (Phi_f.regComp Phi_gk) ◃ octBasis k =
        (Phi_f.regComp Phi_gk).regComp (leftMulCLM H (octBasis k)) :=
      (ContinuousRightParaLinearMap.regComp_leftMulCLM_right
        (Phi_f.regComp Phi_gk) (octBasis k)).symm
    have hass : reProj ((Phi_f.regComp Phi_gk).regComp (leftMulCLM H (octBasis k)) -
        Phi_f.regComp (Phi_gk.regComp (leftMulCLM H (octBasis k)))) = 0 := by
      rw [← ContinuousRightParaLinearMap.tripleRegAssoc_def]
      exact ContinuousRightParaLinearMap.reProj_tripleRegAssoc_eq_zero Phi_f Phi_gk
        (leftMulCLM H (octBasis k))
    rw [map_sub, sub_eq_zero] at hass
    rw [h1, ← hass, ← h2]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpara := reProj_rightFuncCalc_octSMulRight_sub hvPos_slice lam hvKer_slice hbasis hvKer_wao
    (OctAlgebra.octMul f (BoundedOctFun.coord g k)) (octBasis k)
  rw [map_sub, sub_eq_zero] at hpara
  rw [← hpara, hmul_fgk k]

end RealMultiplicativity

/-! #### Theorem 11.2(4): Involution Duality `Φ(f^*) = Ψ(f)^*` and `Ψ(f^*) = Φ(f)^*` -/

section InvolutionDuality

private theorem adjoint_rightFuncCalc_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {h : BoundedOctFun (spectralSet lam)}
    (hh : h ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h).adjoint =
      rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h := by
  rw [← isParaSelfAdjoint_def, isParaSelfAdjoint_iff_real_inner_eq]
  intro x y
  have hx :=
    hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hh x
  have hy :=
    hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hh y
  have hix := (innerSL ℝ y).hasSum hx
  have hiy := (innerSL ℝ x).hasSum hy
  have heq_sum :
      ⟪rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h x -
          octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x, y⟫_ℝ =
        ⟪x, rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h y -
          octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao y⟫_ℝ := by
    have hix' : HasSum (fun i : κPos ↦
        ⟪octRe (h ⟨lam i, mem_spectralSet_apply lam i⟩) • sliceProj (vPos i) (hvPos_slice i) x,
          y⟫_ℝ)
        ⟪rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h x -
          octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x, y⟫_ℝ := by
      have h1 : ∀ i : κPos,
          ⟪octRe (h ⟨lam i, mem_spectralSet_apply lam i⟩) • sliceProj (vPos i) (hvPos_slice i) x,
            y⟫_ℝ =
          ((innerSL ℝ) y)
            (octRe (h ⟨lam i, mem_spectralSet_apply lam i⟩) •
              sliceProj (vPos i) (hvPos_slice i) x) := fun i ↦ real_inner_comm _ _
      have h2 :
          ((innerSL ℝ) y)
            (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h x -
              octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) =
          ⟪rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h x -
            octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x,
            y⟫_ℝ := real_inner_comm _ _
      rw [← h2]
      exact hix.congr_fun h1
    have hiy' : HasSum (fun i : κPos ↦
        ⟪octRe (h ⟨lam i, mem_spectralSet_apply lam i⟩) • sliceProj (vPos i) (hvPos_slice i) x,
          y⟫_ℝ)
        ⟪x, rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao h y -
          octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao y⟫_ℝ := by
      refine hiy.congr_fun fun i ↦ ?_
      have hlhs :
          ((innerSL ℝ) x)
            (octRe (h ⟨lam i, mem_spectralSet_apply lam i⟩) •
              sliceProj (vPos i) (hvPos_slice i) y) =
          ⟪x, octRe (h ⟨lam i, mem_spectralSet_apply lam i⟩) •
            sliceProj (vPos i) (hvPos_slice i) y⟫_ℝ := rfl
      have hpsa := isParaSelfAdjoint_iff_real_inner_eq.mp
        (isParaSelfAdjoint_sliceProj (vPos i) (hvPos_slice i)) x y
      rw [hlhs, real_inner_smul_left, real_inner_smul_right, hpsa]
    exact hix'.unique hiy'
  have hker_sa : IsParaSelfAdjoint (kerProj vKer hvKer_slice hvKer_wao) :=
    (isParaSelfAdjoint_def _).mpr (kerProj_adjoint vKer hvKer_slice hvKer_wao)
  have hker_eq :
      ⟪octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x, y⟫_ℝ =
        ⟪x, octRe (h ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right,
      isParaSelfAdjoint_iff_real_inner_eq.mp hker_sa x y]
  rw [inner_sub_left, inner_sub_right, hker_eq] at heq_sum
  exact sub_left_inj.mp heq_sum

/-- **Theorem 11.2(4)** (`251103Oselfadjoint.tex:2008,2069-2072`) for `Φ`:
`Φ(f^*) = Ψ(f)^*` for every `f ∈ ℛ`. -/
theorem rightFuncCalc_octInv {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctInvolutiveAlgebra.octInv f) =
      (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).adjoint := by
  rw [rightFuncCalc_eq_sum_coord hvPos_slice lam hvKer_slice hbasis hvKer_wao,
    leftFuncCalc_eq_sum_coord hvPos_slice lam hvKer_slice hbasis hvKer_wao f, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousRightParaLinearMap.adjoint_octSMulLeft,
    ← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
      hvKer_wao (BoundedOctFun.mem_reSubmodule_coord f k),
    adjoint_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.mem_reSubmodule_coord f k)]
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · have hc0 : BoundedOctFun.coord (OctInvolutiveAlgebra.octInv f) 0 =
        BoundedOctFun.coord f 0 := by
      refine lp.ext (funext fun q ↦ ?_)
      simp only [BoundedOctFun.coe_coord, BoundedOctFun.coe_octInv, octBasis_zero, star_one,
        mul_one, octRe_star]
    rw [hc0, octBasis_zero, star_one]
  · have hcj : BoundedOctFun.coord (OctInvolutiveAlgebra.octInv f) j.succ =
        -BoundedOctFun.coord f j.succ := by
      refine lp.ext (funext fun q ↦ ?_)
      have hre : octRe (star (f q) * octBasis j.succ) = -octRe (f q * octBasis j.succ) := by
        calc octRe (star (f q) * octBasis j.succ)
            = octRe (star (star (f q) * octBasis j.succ)) := (octRe_star _).symm
          _ = octRe (star (octBasis j.succ) * star (star (f q))) := by rw [star_mul]
          _ = octRe ((-octBasis j.succ) * f q) := by rw [star_star, star_octBasis_succ]
          _ = -octRe (octBasis j.succ * f q) := by rw [neg_mul, map_neg]
          _ = -octRe (f q * octBasis j.succ) := by rw [octRe_mul_comm]
      rw [lp.coeFn_neg, Pi.neg_apply, BoundedOctFun.coe_coord, BoundedOctFun.coe_coord,
        BoundedOctFun.coe_octInv, star_octBasis_succ, mul_neg, map_neg, mul_neg, map_neg, hre,
        neg_neg, neg_smul, neg_neg]
    rw [hcj, map_neg, octSMulRight_neg_left, ← octSMulRight_neg_right, ← star_octBasis_succ]

/-- **Theorem 11.2(4)** (`251103Oselfadjoint.tex:2008,2017`) for `Ψ`:
`Ψ(f^*) = Φ(f)^*` for every `f ∈ ℛ`. -/
theorem leftFuncCalc_octInv {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctInvolutiveAlgebra.octInv f) =
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).adjoint := by
  have h := rightFuncCalc_octInv hvPos_slice lam hvKer_slice hbasis hvKer_wao
    (OctInvolutiveAlgebra.octInv f)
  rw [OctInvolutiveAlgebra.octInv_octInv] at h
  have hadj := congr_arg ContinuousRightParaLinearMap.adjoint h
  rw [ContinuousRightParaLinearMap.adjoint_adjoint] at hadj
  exact hadj.symm

end InvolutionDuality

section LeftRealMultiplicativity

private theorem reProj_adjoint_eq_adjoint_reProj
    (S : ContinuousRightParaLinearMap H H) :
    reProj (S.adjoint) = (reProj S).adjoint := by
  rw [reProj_eq_formula S.adjoint, reProj_eq_formula S]
  rw [map_sub, map_smul, map_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousRightParaLinearMap.adjoint_octSMulRight,
    ContinuousRightParaLinearMap.adjoint_octSMulLeft, star_octBasis_succ,
    octSMulLeft_neg_left, octSMulRight_neg_right, octBimodule_flex]
  rw [← neg_neg (octBasis i.succ ▹ (S.adjoint ◃ octBasis i.succ))]
  congr 1
  exact (octSMulLeft_neg_right _ _).symm

private theorem octInv_of_mem_reSubmodule
    {S : Set ℝ} {f : BoundedOctFun S} (hf : f ∈ reSubmodule (BoundedOctFun S)) :
    OctInvolutiveAlgebra.octInv f = f := by
  refine lp.ext (funext fun q ↦ ?_)
  rw [BoundedOctFun.coe_octInv,
    BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q,
    CayleyDickson.star_smul, star_one]

/-- **Theorem 11.2(3)** (`251103Oselfadjoint.tex:2003-2007,2017`) symmetric form for `Ψ`:
for `g ∈ ℛ` and `f ∈ Re ℛ`, `reProj (Ψ (g * f)) = reProj (Ψ g ⊚ Ψ f)`. -/
theorem reProj_leftFuncCalc_octMul_right {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (g : BoundedOctFun (spectralSet lam)) {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul g f)) =
      reProj ((leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g).regComp
        (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f)) := by
  have hinv_f : OctInvolutiveAlgebra.octInv f = f := octInv_of_mem_reSubmodule hf
  have hinv_gf :
      OctInvolutiveAlgebra.octInv (OctAlgebra.octMul g f) =
        OctAlgebra.octMul f (OctInvolutiveAlgebra.octInv g) := by
    rw [OctInvolutiveAlgebra.octInv_octMul, hinv_f]
  have hPhi := reProj_rightFuncCalc_octMul hvPos_slice lam hvKer_slice hbasis hvKer_wao hf
    (OctInvolutiveAlgebra.octInv g)
  have hL : leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul g f) =
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
        (OctAlgebra.octMul f (OctInvolutiveAlgebra.octInv g))).adjoint := by
    rw [← hinv_gf, rightFuncCalc_octInv, ContinuousRightParaLinearMap.adjoint_adjoint]
  have hR : (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g).regComp
        (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f) =
      ((rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f).regComp
        (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (OctInvolutiveAlgebra.octInv g))).adjoint := by
    rw [ContinuousRightParaLinearMap.adjoint_regComp, rightFuncCalc_octInv,
      ContinuousRightParaLinearMap.adjoint_adjoint,
      ← leftFuncCalc_octInv hvPos_slice lam hvKer_slice hbasis hvKer_wao f, hinv_f]
  rw [hL, hR, reProj_adjoint_eq_adjoint_reProj, reProj_adjoint_eq_adjoint_reProj, hPhi]

/-- **Theorem 11.2(3)** (`251103Oselfadjoint.tex:2003-2007,2017`) for `Ψ`:
for `f ∈ Re ℛ` and `g ∈ ℛ`, `reProj (Ψ (f * g)) = reProj (Ψ g ⊚ Ψ f)`.
Because `f` is real-valued (`f * g = g * f`), `reProj_leftFuncCalc_octMul_right` gives
`reProj (Ψ (f * g)) = reProj (Ψ g ⊚ Ψ f)` directly by taking adjoints of
`reProj_rightFuncCalc_octMul` (since `(A ⊚ B)^* = B^* ⊚ A^*` reverses operator composition order).
Without `reProj`, `Ψ f ⊚ Ψ g` and `Ψ g ⊚ Ψ f` are genuinely distinct in general (see the
Remark 11.4 non-commuting witnesses in `FunctionalCalculusCounterexamples.lean`), whereas `reProj`
kills the non-real cross-associator discrepancy (see `reProj_leftFuncCalc_octMul_left` in
`FunctionalCalculusUniqueness.lean`). -/
theorem reProj_leftFuncCalc_octMul {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam)))
    (g : BoundedOctFun (spectralSet lam)) :
    reProj (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (OctAlgebra.octMul f g)) =
      reProj ((leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao g).regComp
        (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f)) := by
  have hcomm_fg : OctAlgebra.octMul f g = OctAlgebra.octMul g f := by
    refine lp.ext (funext fun q ↦ ?_)
    rw [BoundedOctFun.coe_octMul, BoundedOctFun.coe_octMul,
      BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [hcomm_fg]
  exact reProj_leftFuncCalc_octMul_right hvPos_slice lam hvKer_slice hbasis hvKer_wao g hf

end LeftRealMultiplicativity

end Theorem112

end Papers.arxiv_2512_04707
