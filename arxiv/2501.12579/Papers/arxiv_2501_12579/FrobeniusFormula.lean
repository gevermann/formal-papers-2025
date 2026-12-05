module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Partitions
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Section 3 (Part 1): Frobenius Character Formula and Second Quantization

This module formalizes the first half of Section 3 (`sec:spin_chain`) of
Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`):

* First-quantization Frobenius character formula in polynomial coefficient form (`Q(z)`, `z(λ)`)
  and in Slater determinant inner-product form (`Eq. Frob1`: `χ_λ(g) = ⟨λ + τ | P_ν | τ⟩`).
* Infinite-chain Jordan–Wigner fermionic anticommutation relations (CAR) and pairwise
  commutativity of the current operators `J_ℓ`.
* Second-quantization character formula (`Eq. Frob2`: `χ_λ(g) = ⟨x_{λ+τ} | ∏ J_{ν_j} | x_τ⟩`).
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators ComplexConjugate
open Finset Matrix MvPolynomial

/-! ### Part 1: First-quantization Frobenius character formula (`Eq. Frob1`) -/

/-- The staircase vector `τ = (m - 1, m - 2, …, 1, 0)` as a function `Fin m → ℕ`. -/
def tauVec (m : ℕ) : Fin m → ℕ :=
  fun j => m - 1 - j.val

theorem tauVec_apply (m : ℕ) (j : Fin m) : tauVec m j = m - 1 - j.val := by rfl

/-- The Frobenius-shifted exponent vector `λ + τ` (beta-numbers of `λ`) as `Fin m → ℕ`. -/
def betaVec {n : ℕ} (m : ℕ) (lam : n.Partition) : Fin m → ℕ :=
  fun j => (YoungDiagram.ofPartition lam).betaNumber m j.val

theorem betaVec_apply {n : ℕ} (m : ℕ) (lam : n.Partition) (j : Fin m) :
    betaVec m lam j = (YoungDiagram.ofPartition lam).betaNumber m j.val := by rfl

theorem strictAnti_betaVec {n : ℕ} (m : ℕ) (lam : n.Partition) :
    StrictAnti (betaVec m lam) :=
  YoungDiagram.strictAnti_betaNumber (YoungDiagram.ofPartition lam) m

/-- The polynomial `Q(z) = P_ν(z) ∏_{1 ≤ i < j ≤ m} (z_i - z_j)` of Eq. `Q(z)`. -/
noncomputable def frobeniusQPoly {n : ℕ} (m : ℕ) (g : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin m) ℂ :=
  MvPolynomial.psumPart (Fin m) ℂ g.partition *
    ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j)

/-- The monomial exponent `z(λ) = ∏_j z_j^{λ_j + m - j}` of Eq. `z(lambda)`. -/
noncomputable def betaMonomial {n : ℕ} (m : ℕ) (lam : n.Partition) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (betaVec m lam)

/-- The `L²((S¹)^m)` inner product on multivariate polynomials in `m` variables, where monomials
`z^α` form an orthonormal basis (agreeing with `(2π)^{-m} ∫ f(e^{iθ})* g(e^{iθ}) dθ`). -/
noncomputable def torusInner {m : ℕ} (f g : MvPolynomial (Fin m) ℂ) : ℂ :=
  f.support.sum fun d => star (f.coeff d) * g.coeff d

/-- Unnormalized Slater determinant `D_κ(z) = det(z_i^{κ_j})` for `κ : Fin m → ℕ`. -/
noncomputable def slaterDet {m : ℕ} (κ : Fin m → ℕ) : MvPolynomial (Fin m) ℂ :=
  TauCeti.alternant (Fin m) ℂ κ

theorem slaterDet_eq_alternant {m : ℕ} (κ : Fin m → ℕ) :
    slaterDet κ = TauCeti.alternant (Fin m) ℂ κ := by rfl

/-- Normalized Slater determinant `|κ⟩ = D_κ(z) / √(m!)` in `ℱ_m`. -/
noncomputable def slaterState {m : ℕ} (κ : Fin m → ℕ) : MvPolynomial (Fin m) ℂ :=
  (((Real.sqrt (m.factorial) : ℝ) : ℂ)⁻¹) • slaterDet κ

/-- One-variable circle Fourier orthogonality: `(1 / 2π) ∫_0^{2π} conj(e^{i k θ}) e^{i ℓ θ} dθ
= δ_{k, ℓ}`, justifying the monomial orthonormal basis of `ℱ_1 = L²(S¹)`. -/
theorem circle_fourier_orthonormal (k ℓ : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
          Complex.exp (Complex.I * (ℓ : ℂ) * (θ : ℂ)) =
      if k = ℓ then 1 else 0 := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hconj (θ : ℝ) :
      star (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
        Complex.exp (Complex.I * (ℓ : ℂ) * (θ : ℂ)) =
        Complex.exp (((ℓ - k : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hconj]
  by_cases hkl : k = ℓ
  · subst hkl
    rw [ite_eq_left rfl]
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one]
    exact inv_mul_cancel₀ hpi
  · rw [ite_eq_right hkl]
    set c : ℂ := ((ℓ - k : ℤ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast sub_ne_zero.mpr (Ne.symm hkl)
    have hint :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * (θ : ℂ)) =
          (Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ))) / c :=
      _root_.integral_exp_mul_complex hc
    rw [hint]
    have hexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg :
          c * ((2 * Real.pi : ℝ) : ℂ) = ((ℓ - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]

/-- **Vandermonde determinant formula (`Eq. Vandermonde`)**:
`D_τ(z) = ∏_{1 ≤ i < j ≤ m} (z_i - z_j)` for `τ = (m - 1, …, 1, 0)`. -/
theorem slaterDet_tauVec_eq_vandermonde (m : ℕ) :
    slaterDet (tauVec m) = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  induction m with
  | zero =>
    simp [slaterDet, TauCeti.alternant_def]
  | succ k ih =>
    have hbot : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i =>
      Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hbotc : (⊥ : YoungDiagram).colLen 0 = 0 :=
      Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
    have hshapes : YoungDiagram.interlacingShapes k ⊥ = {⊥} := by
      ext ν
      simp only [YoungDiagram.mem_interlacingShapes, mem_singleton]
      refine ⟨fun h => le_bot_iff.mp h.1.le, ?_⟩
      rintro rfl
      exact ⟨YoungDiagram.interlacedBy_iff.mpr fun i => by simp [hbot], by simp [hbotc]⟩
    have hrec := TauCeti.alternant_eq_prod_mul_sum_interlacingShapes (R := ℂ) k ⊥ (by simp [hbotc])
    have htau1 : (fun j : Fin (k + 1) => (⊥ : YoungDiagram).betaNumber (k + 1) j) =
        tauVec (k + 1) := by
      funext j
      simp [YoungDiagram.betaNumber_def, hbot, tauVec]
    have htau0 : (fun j : Fin k => (⊥ : YoungDiagram).betaNumber k j) = tauVec k := by
      funext j
      simp [YoungDiagram.betaNumber_def, hbot, tauVec]
    rw [htau1] at hrec
    simp only [hshapes, sum_singleton, Nat.sub_self, pow_zero, one_mul, htau0] at hrec
    rw [slaterDet, hrec,
      show TauCeti.alternant (Fin k) ℂ (tauVec k) = slaterDet (tauVec k) from rfl,
      ih, map_prod]
    simp_rw [map_prod, map_sub, rename_X]
    rw [Fin.prod_univ_castSucc]
    have hlast :
        (∏ j ∈ Finset.Ioi (Fin.last k),
          (X (Fin.last k) - X j : MvPolynomial (Fin (k + 1)) ℂ)) = 1 := by
      have : Finset.Ioi (Fin.last k) = ∅ := by
        ext j
        simp only [mem_Ioi, notMem_empty, iff_false, not_lt]
        exact Fin.le_last j
      rw [this, prod_empty]
    rw [hlast, mul_one, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIoi :
        Finset.Ioi (i.castSucc : Fin (k + 1)) =
          insert (Fin.last k) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective k⟩) := by
      ext j
      simp only [mem_Ioi, mem_insert, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hj
        induction j using Fin.lastCases with
        | last => exact Or.inl rfl
        | cast j' => exact Or.inr ⟨j', Fin.castSucc_lt_castSucc_iff.mp hj, rfl⟩
      · rintro (rfl | ⟨j', hj', rfl⟩)
        · exact Fin.castSucc_lt_last i
        · exact Fin.castSucc_lt_castSucc_iff.mpr hj'
    rw [hIoi, Finset.prod_insert]
    · rw [Finset.prod_map, mul_comm]
      rfl
    · simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro j' _ h
      exact (Fin.castSucc_lt_last j').ne h

theorem torusInner_zero_right {m : ℕ} (f : MvPolynomial (Fin m) ℂ) :
    torusInner f 0 = 0 := by
  simp [torusInner]

theorem torusInner_add_right {m : ℕ} (f g₁ g₂ : MvPolynomial (Fin m) ℂ) :
    torusInner f (g₁ + g₂) = torusInner f g₁ + torusInner f g₂ := by
  simp [torusInner, mul_add, Finset.sum_add_distrib]

theorem torusInner_smul_right {m : ℕ} (c : ℂ) (f g : MvPolynomial (Fin m) ℂ) :
    torusInner f (c • g) = c * torusInner f g := by
  simp only [torusInner, coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

theorem torusInner_smul_left {m : ℕ} (c : ℂ) (f g : MvPolynomial (Fin m) ℂ) :
    torusInner (c • f) g = star c * torusInner f g := by
  classical
  have h1 : ∀ d : Fin m →₀ ℕ, star ((c • f).coeff d) * g.coeff d =
      star c * (star (f.coeff d) * g.coeff d) := fun d => by
    simp only [coeff_smul, smul_eq_mul, star_mul']
    ring
  have hsub : (c • f).support ⊆ f.support := support_smul
  rw [torusInner, Finset.sum_subset hsub]
  · simp_rw [h1, ← Finset.mul_sum]
    rfl
  · intro d _ hd
    have h0 : (c • f).coeff d = 0 := notMem_support_iff.mp hd
    rw [h0, star_zero, zero_mul]

theorem torusInner_sum_right {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : MvPolynomial (Fin m) ℂ) (g : ι → MvPolynomial (Fin m) ℂ) :
    torusInner f (∑ i ∈ s, g i) = ∑ i ∈ s, torusInner f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, torusInner_add_right, ih]

/-- Two strictly decreasing sequences `Fin m → ℕ` that are permutations of each other are equal. -/
theorem strictAnti_eq_of_comp_perm {m : ℕ} {κ κ' : Fin m → ℕ}
    (hκ : StrictAnti κ) (hκ' : StrictAnti κ') {σ : Equiv.Perm (Fin m)} (h : κ' ∘ σ = κ) :
    κ' = κ ∧ σ = 1 := by
  have hσ_mono : StrictMono σ := by
    intro i j hij
    by_contra hle
    have hji : σ j ≤ σ i := not_lt.mp hle
    rcases hji.lt_or_eq with hlt | heq
    · have h1 : κ' (σ i) < κ' (σ j) := hκ' hlt
      have h2 : κ j < κ i := hκ hij
      have h3 := congrFun h i
      have h4 := congrFun h j
      simp only [Function.comp_apply] at h3 h4
      omega
    · exact hij.ne (σ.injective heq.symm)
  have hσ_id : σ = 1 := by
    ext i
    have hval : ∀ k : ℕ, (hk : k < m) → (σ ⟨k, hk⟩).val = k := by
      intro k
      induction k with
      | zero =>
        intro hk
        by_contra hne
        let j : Fin m := σ.symm ⟨0, hk⟩
        have hjne : j ≠ ⟨0, hk⟩ := by
          intro heq
          have := congrArg σ heq
          simp only [j, Equiv.apply_symm_apply] at this
          exact hne (congrArg Fin.val this.symm)
        have h0lt : (⟨0, hk⟩ : Fin m) < j := by
          rw [Fin.lt_def]
          exact Nat.pos_of_ne_zero fun h0 => hjne (Fin.ext h0)
        have hlt := hσ_mono h0lt
        simp only [j, Equiv.apply_symm_apply, Fin.lt_def] at hlt
        omega
      | succ k ih =>
        intro hk
        have hk' : k < m := by omega
        have hlt : k < (σ ⟨k + 1, hk⟩).val := by
          have := hσ_mono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Fin.mk_lt_mk.mpr (by omega))
          rw [Fin.lt_def, ih hk'] at this
          exact this
        by_contra hne
        let j : Fin m := σ.symm ⟨k + 1, hk⟩
        have hjlt : j < ⟨k + 1, hk⟩ := by
          by_contra hge
          have hle : (⟨k + 1, hk⟩ : Fin m) ≤ j := not_lt.mp hge
          rcases hle.lt_or_eq with hlt' | heq'
          · have := hσ_mono hlt'
            simp only [j, Equiv.apply_symm_apply, Fin.lt_def] at this
            omega
          · have := congrArg σ heq'
            simp only [j, Equiv.apply_symm_apply] at this
            exact hne (congrArg Fin.val this)
        have hle_k : j.val ≤ k := Nat.lt_succ_iff.mp hjlt
        have hσj : (σ j).val ≤ k := by
          have hle' : j ≤ ⟨k, hk'⟩ := Fin.le_def.mpr hle_k
          rcases hle'.lt_or_eq with hlt' | heq'
          · have := hσ_mono hlt'
            rw [Fin.lt_def, ih hk'] at this
            omega
          · rw [heq', ih hk']
        simp only [j, Equiv.apply_symm_apply] at hσj
        omega
    exact hval i.val i.isLt
  subst hσ_id
  exact ⟨by simpa using h, rfl⟩

theorem frobeniusQPoly_eq_psumPart_mul_slaterDet {n : ℕ} (m : ℕ) (g : Equiv.Perm (Fin n)) :
    frobeniusQPoly m g = MvPolynomial.psumPart (Fin m) ℂ g.partition * slaterDet (tauVec m) := by
  rw [frobeniusQPoly, slaterDet_tauVec_eq_vandermonde]

/-- **Orthonormality of unnormalized Slater determinants**:
`⟨D_κ | D_{κ'}⟩ = m! · δ_{κ, κ'}` for strictly decreasing `κ, κ' : Fin m → ℕ`. -/
theorem torusInner_slaterDet {m : ℕ} {κ κ' : Fin m → ℕ}
    (hκ : StrictAnti κ) (hκ' : StrictAnti κ') :
    torusInner (slaterDet κ) (slaterDet κ') = if κ = κ' then (m.factorial : ℂ) else 0 := by
  classical
  have hsupp : (slaterDet κ).support =
      (Finset.univ : Finset (Equiv.Perm (Fin m))).image
        fun τ : Equiv.Perm (Fin m) => Finsupp.equivFunOnFinite.symm (κ ∘ τ) := by
    ext d
    simp only [mem_support_iff, mem_image, mem_univ, true_and]
    constructor
    · intro hd
      rw [slaterDet, TauCeti.coeff_alternant] at hd
      obtain ⟨τ, hτ, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      refine ⟨τ⁻¹, ?_⟩
      have hcomp : (d : Fin m → ℕ) ∘ τ = κ := (Finset.mem_filter.mp hτ).2
      ext i
      have := congrFun hcomp (τ⁻¹ i)
      simpa using this.symm
    · rintro ⟨τ, rfl⟩
      rw [slaterDet, TauCeti.coeff_alternant_of_injective hκ.injective τ]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have hinj : Function.Injective fun τ : Equiv.Perm (Fin m) =>
      Finsupp.equivFunOnFinite.symm (κ ∘ τ) := by
    intro τ₁ τ₂ h
    have h1 : κ ∘ τ₁ = κ ∘ τ₂ := Finsupp.equivFunOnFinite.symm.injective h
    exact Equiv.ext fun i => hκ.injective (congrFun h1 i)
  rw [torusInner, hsupp, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  by_cases heq : κ = κ'
  · subst heq
    rw [ite_eq_left rfl]
    have hterm (τ : Equiv.Perm (Fin m)) :
        star ((slaterDet κ).coeff (Finsupp.equivFunOnFinite.symm (κ ∘ τ))) *
          (slaterDet κ).coeff (Finsupp.equivFunOnFinite.symm (κ ∘ τ)) = 1 := by
      rw [slaterDet, TauCeti.coeff_alternant_of_injective hκ.injective τ]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simp_rw [hterm]
    simp [Fintype.card_perm]
  · rw [ite_eq_right heq]
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hzero : (slaterDet κ').coeff (Finsupp.equivFunOnFinite.symm (κ ∘ τ)) = 0 := by
      rw [slaterDet, TauCeti.coeff_alternant]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      exfalso
      have hcomp : (κ ∘ τ) ∘ σ = κ' := by
        simpa using (Finset.mem_filter.mp hσ).2
      have hcomp' : κ ∘ (τ * σ) = κ' := by
        funext i
        simpa [Equiv.Perm.coe_mul] using congrFun hcomp i
      exact heq (strictAnti_eq_of_comp_perm hκ' hκ hcomp').1
    rw [hzero, mul_zero]

/-- **Orthonormality of normalized Slater determinant states**:
`⟨κ | κ'⟩ = δ_{κ, κ'}` for strictly decreasing `κ, κ' : Fin m → ℕ`. -/
theorem torusInner_slaterState {m : ℕ} {κ κ' : Fin m → ℕ}
    (hκ : StrictAnti κ) (hκ' : StrictAnti κ') :
    torusInner (slaterState κ) (slaterState κ') = if κ = κ' then 1 else 0 := by
  rw [slaterState, slaterState, torusInner_smul_left, torusInner_smul_right,
    torusInner_slaterDet hκ hκ']
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have hsq : ((Real.sqrt (m.factorial) : ℝ) : ℂ) * ((Real.sqrt (m.factorial) : ℝ) : ℂ) =
      (m.factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  split_ifs with heq
  · simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (by exact_mod_cast hfac)]
  · simp

/-- Expansion of `Q(z)` into Slater determinants:
`Q(z) = ∑_{λ ⊢ n, ℓ(λ) ≤ m} χ_λ(g) D_{λ+τ}(z)`. -/
theorem frobeniusQPoly_eq_sum_slaterDet {n : ℕ} (m : ℕ) (g : Equiv.Perm (Fin n)) :
    frobeniusQPoly m g =
      ∑ lam ∈ Finset.univ.filter fun lam : n.Partition =>
          (YoungDiagram.ofPartition lam).colLen 0 ≤ m,
        (TauCeti.spechtChar lam g : ℂ) • slaterDet (betaVec m lam) := by
  classical
  let ρ : n.Partition := (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk g)
  have hρ_psum : MvPolynomial.psumPart (Fin m) ℂ g.partition = MvPolynomial.psumPart (Fin m) ℂ ρ :=
    (TauCeti.psumPart_eq_psumPart_partition (σ := Fin m) ℂ
      ((TauCeti.partitionEquivConjClasses n).apply_symm_apply (ConjClasses.mk g)).symm).symm
  have hpsum := TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin m) ℂ ρ
  have hchar (lam : n.Partition) :
      TauCeti.spechtCharValue lam ρ = TauCeti.spechtChar lam g :=
    (TauCeti.spechtChar_eq_value lam g).symm
  rw [frobeniusQPoly, ← slaterDet_tauVec_eq_vandermonde, hρ_psum, hpsum, Finset.sum_mul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [hchar lam, zsmul_eq_mul, mul_assoc]
  have hschur : TauCeti.schurPoly (Fin m) ℂ lam =
      TauCeti.diagramSchurPoly m ℂ (YoungDiagram.ofPartition lam) := by
    have h := TauCeti.schurPoly_eq_rename (σ := Fin m) (R := ℂ) lam
    simpa using h
  rw [hschur]
  by_cases hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ m
  · rw [ite_eq_left hcol, slaterDet, slaterDet]
    have hbi :=
      TauCeti.diagramSchurPoly_mul_alternant (R := ℂ) m (YoungDiagram.ofPartition lam) hcol
    rw [show tauVec m = fun j : Fin m => m - 1 - (j : ℕ) from rfl, hbi, smul_eq_C_mul,
      map_intCast]
    rfl
  · rw [ite_eq_right hcol]
    have hzero := TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (R := ℂ) (N := m)
      (Nat.lt_of_not_le hcol)
    simp [hzero]

/-- **Frobenius character formula (polynomial coefficient form, Eqs. `z(lambda)` and `Q(z)`)**:
for every `λ ⊢ n` with at most `m` parts and every `g ∈ Sₙ`, the coefficient of `z(λ)` in
`Q(z) = P_ν(z) ∏_{i < j} (z_i - z_j)` equals `χ_λ(g)`. -/
theorem coeff_frobeniusQPoly {n : ℕ} {m : ℕ} {lam : n.Partition}
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ m) (g : Equiv.Perm (Fin n)) :
    (frobeniusQPoly m g).coeff (betaMonomial m lam) = (TauCeti.spechtChar lam g : ℂ) := by
  classical
  rw [frobeniusQPoly_eq_sum_slaterDet, coeff_sum]
  rw [Finset.sum_eq_single lam]
  · rw [coeff_smul, smul_eq_mul, slaterDet, betaMonomial]
    have h1 := TauCeti.coeff_alternant_of_injective (R := ℂ) (strictAnti_betaVec m lam).injective 1
    simpa using congrArg ((TauCeti.spechtChar lam g : ℂ) * ·) h1
  · intro μ hμ hne
    rw [coeff_smul, smul_eq_mul, slaterDet, TauCeti.coeff_alternant]
    have hzero :
        (∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin m) =>
            (betaMonomial m lam : Fin m → ℕ) ∘ τ = betaVec m μ),
          ((Equiv.Perm.sign τ : ℤ) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      exfalso
      have hcomp : betaVec m lam ∘ τ = betaVec m μ := by
        simpa [betaMonomial] using (Finset.mem_filter.mp hτ).2
      have hμcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ m := (Finset.mem_filter.mp hμ).2
      have heq := (strictAnti_eq_of_comp_perm
        (strictAnti_betaVec m μ) (strictAnti_betaVec m lam) hcomp).1
      have hdiag := YoungDiagram.eq_of_betaNumber_eq hlam hμcol fun i hi =>
        congrFun heq ⟨i, hi⟩
      exact hne (YoungDiagram.ofPartition_injective hdiag).symm
    rw [hzero, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ lam, hlam⟩) hnot

/-- **First-quantization Frobenius character formula (`Eq. Frob1`)**:
`χ_λ(g) = ⟨λ + τ | P_ν | τ⟩ = ⟨D_{λ+τ} | Q⟩ / m!` for all `λ ⊢ n` with `ℓ(λ) ≤ m`. -/
theorem torusInner_slaterState_frobenius {n : ℕ} {m : ℕ} {lam : n.Partition}
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ m) (g : Equiv.Perm (Fin n)) :
    torusInner (slaterState (betaVec m lam))
        (MvPolynomial.psumPart (Fin m) ℂ g.partition * slaterState (tauVec m)) =
      (TauCeti.spechtChar lam g : ℂ) := by
  classical
  have hQ :
      MvPolynomial.psumPart (Fin m) ℂ g.partition * slaterState (tauVec m) =
        (((Real.sqrt (m.factorial) : ℝ) : ℂ)⁻¹) • frobeniusQPoly m g := by
    rw [slaterState, mul_smul_comm, frobeniusQPoly, slaterDet_tauVec_eq_vandermonde]
  rw [hQ, frobeniusQPoly_eq_sum_slaterDet, Finset.smul_sum, torusInner_sum_right]
  rw [Finset.sum_eq_single lam]
  · rw [smul_comm, torusInner_smul_right]
    have hst :
        (((Real.sqrt (m.factorial) : ℝ) : ℂ)⁻¹) • slaterDet (betaVec m lam) =
          slaterState (betaVec m lam) := rfl
    rw [hst, torusInner_slaterState (strictAnti_betaVec m lam) (strictAnti_betaVec m lam),
      ite_eq_left rfl, mul_one]
  · intro μ hμ hne
    rw [smul_comm, torusInner_smul_right]
    have hst :
        (((Real.sqrt (m.factorial) : ℝ) : ℂ)⁻¹) • slaterDet (betaVec m μ) =
          slaterState (betaVec m μ) := rfl
    rw [hst, torusInner_slaterState (strictAnti_betaVec m lam) (strictAnti_betaVec m μ)]
    have hneq : betaVec m lam ≠ betaVec m μ := by
      intro h
      have hμcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ m := (Finset.mem_filter.mp hμ).2
      exact hne (YoungDiagram.ofPartition_injective
        (YoungDiagram.eq_of_betaNumber_eq hlam hμcol fun i hi => congrFun h ⟨i, hi⟩)).symm
    rw [ite_eq_right hneq, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ lam, hlam⟩) hnot

/-! ### Part 2: Jordan–Wigner CAR and Current Operator Commutativity -/

private theorem jwSign_insert_of_lt {S : Finset ℤ} {a b : ℤ} (hab : a < b) (ha : a ∉ S) :
    jwSign (insert a S) b = -jwSign S b := by
  have hfilt : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hxb⟩
    · rintro (rfl | ⟨hx, hxb⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hx, hxb⟩
  have hnotmem : a ∉ S.filter (· < b) := fun h => ha (Finset.mem_filter.mp h).1
  rw [jwSign_eq, hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ, jwSign_eq]
  ring

private theorem jwSign_insert_of_ge {S : Finset ℤ} {a b : ℤ} (hba : b ≤ a) :
    jwSign (insert a S) b = jwSign S b := by
  have hfilt : (insert a S).filter (· < b) = S.filter (· < b) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxb⟩
      · omega
      · exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨Or.inr hx, hxb⟩
  rw [jwSign_eq, hfilt, jwSign_eq]

private theorem jwSign_erase_of_lt {S : Finset ℤ} {a b : ℤ} (hab : a < b) (ha : a ∈ S) :
    jwSign (S.erase a) b = -jwSign S b := by
  have h := jwSign_insert_of_lt hab (Finset.notMem_erase a S)
  rw [Finset.insert_erase ha] at h
  rw [h, neg_neg]

private theorem jwSign_erase_of_ge {S : Finset ℤ} {a b : ℤ} (hba : b ≤ a) :
    jwSign (S.erase a) b = jwSign S b := by
  have hfilt : (S.erase a).filter (· < b) = S.filter (· < b) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hxb⟩
      exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨⟨by omega, hx⟩, hxb⟩
  rw [jwSign_eq, hfilt, jwSign_eq]

/-- **Fermi–Dirac anticommutation (`a_i a_j = -a_j a_i`)** on the infinite Fock space. -/
theorem fermionAnn_anticomm (i j : ℤ) :
    (fermionAnn i).comp (fermionAnn j) + (fermionAnn j).comp (fermionAnn i) = 0 := by
  refine fock_linearMap_ext fun S => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, fermionAnn_ket]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij.ne, hi⟩
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.ne', hj⟩
      rw [ite_eq_left hi, ite_eq_left hj, map_smul, map_smul, fermionAnn_ket, fermionAnn_ket,
        ite_eq_left hi', ite_eq_left hj', smul_smul, smul_smul,
        Finset.erase_right_comm (s := S) (a := i) (b := j),
        jwSign_erase_of_ge hij.le, jwSign_erase_of_lt hij hi, ← add_smul]
      convert zero_smul ℂ (fockKet ((S.erase j).erase i))
      ring
    · simp [hi]
    · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hji.ne', hi⟩
      have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji.ne, hj⟩
      rw [ite_eq_left hi, ite_eq_left hj, map_smul, map_smul, fermionAnn_ket, fermionAnn_ket,
        ite_eq_left hi', ite_eq_left hj', smul_smul, smul_smul,
        Finset.erase_right_comm (s := S) (a := i) (b := j),
        jwSign_erase_of_lt hji hj, jwSign_erase_of_ge hji.le, ← add_smul]
      convert zero_smul ℂ (fockKet ((S.erase j).erase i))
      ring
  · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    simp [hi, hj, hj']
  · have hi' : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp [hi, hj, hi']
  · simp [hi, hj]

/-- **Fermi–Dirac anticommutation (`a_i† a_j† = -a_j† a_i†`)** on the infinite Fock space. -/
theorem fermionCre_anticomm (i j : ℤ) :
    (fermionCre i).comp (fermionCre j) + (fermionCre j).comp (fermionCre i) = 0 := by
  refine fock_linearMap_ext fun S => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, fermionCre_ket]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj]
  · have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
    simp [hi, hj, hi']
  · have hj' : j ∈ insert i S := Finset.mem_insert_of_mem hj
    simp [hi, hj, hj']
  · rcases lt_trichotomy i j with hij | rfl | hji
    · have hi' : i ∉ insert j S := by simp [hij.ne, hi]
      have hj' : j ∉ insert i S := by simp [hij.ne', hj]
      rw [ite_eq_left hi, ite_eq_left hj, map_smul, map_smul, fermionCre_ket, fermionCre_ket,
        ite_eq_left hi', ite_eq_left hj', smul_smul, smul_smul, Finset.insert_comm,
        jwSign_insert_of_ge hij.le, jwSign_insert_of_lt hij hi, ← add_smul]
      convert zero_smul ℂ (fockKet (insert j (insert i S)))
      ring
    · simp [hi]
    · have hi' : i ∉ insert j S := by simp [hji.ne', hi]
      have hj' : j ∉ insert i S := by simp [hji.ne, hj]
      rw [ite_eq_left hi, ite_eq_left hj, map_smul, map_smul, fermionCre_ket, fermionCre_ket,
        ite_eq_left hi', ite_eq_left hj', smul_smul, smul_smul, Finset.insert_comm,
        jwSign_insert_of_lt hji hj, jwSign_insert_of_ge hji.le, ← add_smul]
      convert zero_smul ℂ (fockKet (insert j (insert i S)))
      ring

/-- **Canonical anticommutation relation (`a_i a_j† + a_j† a_i = δ_{i,j} I`)** on the infinite
Fock space (`main.tex:390-391`). -/
theorem fermionAnn_fermionCre_anticomm (i j : ℤ) :
    (fermionAnn i).comp (fermionCre j) + (fermionCre j).comp (fermionAnn i) =
      if i = j then LinearMap.id else 0 := by
  refine fock_linearMap_ext fun S => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, fermionAnn_ket, fermionCre_ket]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, LinearMap.id_apply]
    by_cases hi : i ∈ S
    · have hi' : i ∉ S.erase i := Finset.notMem_erase i S
      simp only [hi, not_true_eq_false, ↓reduceIte, map_zero, zero_add, map_smul, fermionCre_ket,
        hi', not_false_eq_true, smul_smul, Finset.insert_erase hi]
      rw [jwSign_erase_of_ge le_rfl, jwSign_sq, one_smul]
    · have hi' : i ∈ insert i S := Finset.mem_insert_self i S
      simp only [hi, not_false_eq_true, ↓reduceIte, map_smul, fermionAnn_ket, hi', smul_smul,
        Finset.erase_insert hi, map_zero, add_zero]
      rw [jwSign_insert_of_ge le_rfl, jwSign_sq, one_smul]
  · rw [ite_eq_right hij, LinearMap.zero_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
      simp [hi, hj, hj']
    · have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
      have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hset : (insert j S).erase i = insert j (S.erase i) := by
        ext x
        simp only [mem_erase, mem_insert]
        by_cases hx : x = j
        · subst hx; simp [Ne.symm hij]
        · simp [hx]
      simp only [hi, hj, not_false_eq_true, ↓reduceIte, map_smul, fermionAnn_ket, fermionCre_ket,
        hi', hj', smul_smul, hset]
      rw [← add_smul]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [jwSign_insert_of_ge hlt.le, jwSign_erase_of_lt hlt hi]
        convert zero_smul ℂ (fockKet (insert j (S.erase i)))
        ring
      · rw [jwSign_insert_of_lt hgt hj, jwSign_erase_of_ge hgt.le]
        convert zero_smul ℂ (fockKet (insert j (S.erase i)))
        ring
    · simp [hi, hj]
    · have hi' : i ∉ insert j S := by simp [hij, hi]
      simp [hi, hj, hi']

/-- Explicit action of a rightward fermionic hopping term `a_{k'}† a_k` (`k < k'`) on a Fock
basis ket `|S⟩`: the sign counts occupied sites strictly between `k` and `k'`. -/
theorem fermionCre_fermionAnn_ket_of_lt {k k' : ℤ} (hkk' : k < k') (S : Finset ℤ) :
    fermionCre k' (fermionAnn k (fockKet S)) =
      if k ∈ S ∧ k' ∉ S then
        (-1 : ℂ) ^ (S.filter fun j => k < j ∧ j < k').card • fockKet (insert k' (S.erase k))
      else 0 := by
  simp only [fermionAnn_ket]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, map_smul, fermionCre_ket]
    have hmem : k' ∉ S.erase k ↔ k' ∉ S := by
      simp [Finset.mem_erase, hkk'.ne']
    by_cases hk' : k' ∉ S
    · rw [ite_eq_left (hmem.mpr hk'), ite_eq_left ⟨hk, hk'⟩, smul_smul]
      congr 1
      have hcard :
          ((S.erase k).filter (· < k')).card =
            (S.filter (· < k)).card + (S.filter fun j => k < j ∧ j < k').card := by
        have hdisj : Disjoint (S.filter (· < k)) (S.filter fun j => k < j ∧ j < k') := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (Finset.mem_filter.mp hx1).2
          have := (Finset.mem_filter.mp hx2).2
          omega
        have hunion :
            (S.erase k).filter (· < k') =
              S.filter (· < k) ∪ S.filter fun j => k < j ∧ j < k' := by
          ext x
          simp only [mem_filter, mem_erase, mem_union]
          constructor
          · rintro ⟨⟨hne, hx⟩, hxk'⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hx, hlt⟩
            · exact Or.inr ⟨hx, hgt, hxk'⟩
          · rintro (⟨hx, hlt⟩ | ⟨hx, hgt, hxk'⟩)
            · exact ⟨⟨hlt.ne, hx⟩, hlt.trans hkk'⟩
            · exact ⟨⟨hgt.ne', hx⟩, hxk'⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      rw [jwSign_eq, jwSign_eq, hcard, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · rw [ite_eq_right (mt hmem.mp hk'), ite_eq_right (fun h => hk' h.2), smul_zero]
  · rw [ite_eq_right hk, map_zero, ite_eq_right (fun h => hk h.1)]

/-- **Pairwise commutativity of infinite-chain current operators (`[J_{ℓ₁}, J_{ℓ₂}] = 0`)**
(`main.tex:169, 416`). -/
theorem currentOp_comm (ℓ₁ ℓ₂ : ℕ) :
    (currentOp ℓ₁).comp (currentOp ℓ₂) = (currentOp ℓ₂).comp (currentOp ℓ₁) := by
  have hJ0 : ∀ T : Finset ℤ, currentOp 0 (fockKet T) = (T.card : ℂ) • fockKet T := fun T => by
    simp only [currentOp_ket, Nat.cast_zero, add_zero]
    have hterm : ∀ k ∈ T, fermionCre k (fermionAnn k (fockKet T)) = fockKet T := fun k hk => by
      simp only [fermionAnn_ket, ite_eq_left hk, map_smul, fermionCre_ket,
        ite_eq_left (Finset.notMem_erase k T), smul_smul, Finset.insert_erase hk]
      rw [jwSign_erase_of_ge le_rfl, jwSign_sq, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  refine fock_linearMap_ext fun S => ?_
  rcases Nat.eq_zero_or_pos ℓ₁ with rfl | hℓ₁
  · rcases Nat.eq_zero_or_pos ℓ₂ with rfl | hℓ₂
    · rfl
    · simp only [LinearMap.comp_apply, hJ0, map_smul, currentOp_ket, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ₂ : ℤ))]
      split_ifs with hcond
      · rw [map_smul, hJ0, smul_comm]
        congr 2
        have hk' : k + (ℓ₂ : ℤ) ∉ S.erase k := fun h => hcond.2 (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hcond.1,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k, hcond.1⟩)]
      · simp
  · rcases Nat.eq_zero_or_pos ℓ₂ with rfl | hℓ₂
    · simp only [LinearMap.comp_apply, hJ0, map_smul, currentOp_ket, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ₁ : ℤ))]
      split_ifs with hcond
      · rw [map_smul, hJ0, smul_comm]
        congr 2
        have hk' : k + (ℓ₁ : ℤ) ∉ S.erase k := fun h => hcond.2 (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hcond.1,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨k, hcond.1⟩)]
      · simp
    · have hcomm_pair (a b c d : ℤ) :
          (fermionCre a).comp ((fermionAnn b).comp ((fermionCre c).comp (fermionAnn d))) -
          (fermionCre c).comp ((fermionAnn d).comp ((fermionCre a).comp (fermionAnn b))) =
            (if b = c then (fermionCre a).comp (fermionAnn d) else 0) -
            (if d = a then (fermionCre c).comp (fermionAnn b) else 0) := by
        have h1 : (fermionAnn b).comp (fermionCre c) =
            (if b = c then LinearMap.id else 0) - (fermionCre c).comp (fermionAnn b) :=
          eq_sub_of_add_eq (fermionAnn_fermionCre_anticomm b c)
        have h2 : (fermionAnn d).comp (fermionCre a) =
            (if d = a then LinearMap.id else 0) - (fermionCre a).comp (fermionAnn d) :=
          eq_sub_of_add_eq (fermionAnn_fermionCre_anticomm d a)
        have h3 : (fermionCre a).comp (fermionCre c) = -((fermionCre c).comp (fermionCre a)) :=
          eq_neg_of_add_eq_zero_left (fermionCre_anticomm a c)
        have h4 : (fermionAnn b).comp (fermionAnn d) = -((fermionAnn d).comp (fermionAnn b)) :=
          eq_neg_of_add_eq_zero_left (fermionAnn_anticomm b d)
        refine fock_linearMap_ext fun T => ?_
        simp only [LinearMap.sub_apply, LinearMap.comp_apply]
        have h1' := LinearMap.congr_fun h1 (fermionAnn d (fockKet T))
        have h2' := LinearMap.congr_fun h2 (fermionAnn b (fockKet T))
        have h3' := LinearMap.congr_fun h3 (fermionAnn b (fermionAnn d (fockKet T)))
        have h4' := LinearMap.congr_fun h4 (fockKet T)
        simp only [LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.neg_apply] at h1' h2' h3' h4'
        rw [h1', h2', map_sub, map_sub, h3', h4', map_neg, map_neg]
        split_ifs <;> (simp only [LinearMap.id_apply, LinearMap.zero_apply, map_zero,
          zero_sub, sub_zero, neg_neg, sub_neg_eq_add]; abel)
      let A : Finset ℤ := S ∪ S.image (· + (ℓ₂ : ℤ)) ∪ S.image (· + (ℓ₁ : ℤ))
      have hexp (ℓ : ℕ) (T : Finset ℤ) (hTA : T ⊆ A) :
          currentOp ℓ (fockKet T) =
            ∑ i ∈ A, fermionCre (i + (ℓ : ℤ)) (fermionAnn i (fockKet T)) := by
        rw [currentOp_ket]
        refine Finset.sum_subset hTA fun i _ hi => ?_
        simp [fermionAnn_ket, hi]
      have hLHS :
          currentOp ℓ₁ (currentOp ℓ₂ (fockKet S)) =
            ∑ i ∈ A, ∑ j ∈ A,
              fermionCre (i + (ℓ₁ : ℤ)) (fermionAnn i
                (fermionCre (j + (ℓ₂ : ℤ)) (fermionAnn j (fockKet S)))) := by
        rw [hexp ℓ₂ S (Finset.subset_union_left.trans Finset.subset_union_left), map_sum,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [fermionCre_fermionAnn_ket_of_lt (by omega : j < j + (ℓ₂ : ℤ))]
        split_ifs with hj
        · rw [map_smul, hexp ℓ₁]
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, map_smul]
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj.1))
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx'))
        · simp
      have hRHS :
          currentOp ℓ₂ (currentOp ℓ₁ (fockKet S)) =
            ∑ i ∈ A, ∑ j ∈ A,
              fermionCre (j + (ℓ₂ : ℤ)) (fermionAnn j
                (fermionCre (i + (ℓ₁ : ℤ)) (fermionAnn i (fockKet S)))) := by
        rw [hexp ℓ₁ S (Finset.subset_union_left.trans Finset.subset_union_left), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fermionCre_fermionAnn_ket_of_lt (by omega : i < i + (ℓ₁ : ℤ))]
        split_ifs with hi
        · rw [map_smul, hexp ℓ₂]
          · rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, map_smul]
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi.1)
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_of_mem_erase hx'))
        · simp
      simp only [LinearMap.comp_apply]
      rw [← sub_eq_zero, hLHS, hRHS, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      have hsub (i j : ℤ) :
          fermionCre (i + (ℓ₁ : ℤ))
              (fermionAnn i (fermionCre (j + (ℓ₂ : ℤ)) (fermionAnn j (fockKet S)))) -
          fermionCre (j + (ℓ₂ : ℤ))
              (fermionAnn j (fermionCre (i + (ℓ₁ : ℤ)) (fermionAnn i (fockKet S)))) =
            (if i = j + (ℓ₂ : ℤ) then
              fermionCre (i + (ℓ₁ : ℤ)) (fermionAnn j (fockKet S)) else 0) -
            (if j = i + (ℓ₁ : ℤ) then
              fermionCre (j + (ℓ₂ : ℤ)) (fermionAnn i (fockKet S)) else 0) := by
        have := LinearMap.congr_fun (hcomm_pair (i + (ℓ₁ : ℤ)) i (j + (ℓ₂ : ℤ)) j) (fockKet S)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
        rw [this]
        split_ifs <;> simp
      simp_rw [hsub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have hsum1' :
          ∑ i ∈ A, ∑ j ∈ A,
            (if i = j + (ℓ₂ : ℤ) then
              fermionCre (i + (ℓ₁ : ℤ)) (fermionAnn j (fockKet S)) else 0) =
          ∑ j ∈ S, fermionCre (j + (ℓ₁ : ℤ) + (ℓ₂ : ℤ)) (fermionAnn j (fockKet S)) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq']
        rw [← Finset.sum_subset (s₁ := S) (Finset.subset_union_left.trans Finset.subset_union_left)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjA : j + (ℓ₂ : ℤ) ∈ A :=
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
          rw [ite_eq_left hjA, add_right_comm]
        · intro j _ hjS
          split_ifs
          · simp [fermionAnn_ket, hjS]
          · rfl
      have hsum2' :
          ∑ i ∈ A, ∑ j ∈ A,
            (if j = i + (ℓ₁ : ℤ) then
              fermionCre (j + (ℓ₂ : ℤ)) (fermionAnn i (fockKet S)) else 0) =
          ∑ i ∈ S, fermionCre (i + (ℓ₁ : ℤ) + (ℓ₂ : ℤ)) (fermionAnn i (fockKet S)) := by
        simp only [Finset.sum_ite_eq']
        rw [← Finset.sum_subset (s₁ := S) (Finset.subset_union_left.trans Finset.subset_union_left)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hiA : i + (ℓ₁ : ℤ) ∈ A :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
          rw [ite_eq_left hiA]
        · intro i _ hiS
          split_ifs
          · simp [fermionAnn_ket, hiS]
          · rfl
      rw [hsum1', hsum2']

/-! ### Part 3: Second-quantization Frobenius character formula (`Eq. Frob2`) -/

/-- The strictly decreasing enumeration of a nonnegative `m`-element set `S : Finset ℤ`. -/
def descEnum (m : ℕ) (S : Finset ℤ) : Fin m → ℕ :=
  fun j => ((S.sort (· ≥ ·)).getD j.val 0).toNat

theorem descEnum_mem_and_eq {m : ℕ} {S : Finset ℤ} (hcard : S.card = m)
    (hnn : ∀ k ∈ S, 0 ≤ k) (j : Fin m) :
    (descEnum m S j : ℤ) ∈ S ∧ (descEnum m S j : ℤ) = (S.sort (· ≥ ·)).getD j.val 0 := by
  have hlen : (S.sort (· ≥ ·)).length = m := by simp [hcard]
  have hj : j.val < (S.sort (· ≥ ·)).length := hlen ▸ j.isLt
  have hmem : (S.sort (· ≥ ·))[j.val]'hj ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj)
  have hgetD : (S.sort (· ≥ ·)).getD j.val 0 = (S.sort (· ≥ ·))[j.val]'hj :=
    List.getD_eq_getElem _ _ hj
  have h0 : 0 ≤ (S.sort (· ≥ ·)).getD j.val 0 := hgetD ▸ hnn _ hmem
  have heq : (descEnum m S j : ℤ) = (S.sort (· ≥ ·)).getD j.val 0 := Int.toNat_of_nonneg h0
  exact ⟨heq ▸ hgetD ▸ hmem, heq⟩

theorem descEnum_strictAnti {m : ℕ} {S : Finset ℤ} (hcard : S.card = m)
    (hnn : ∀ k ∈ S, 0 ≤ k) : StrictAnti (descEnum m S) := by
  intro i j hij
  have hlen : (S.sort (· ≥ ·)).length = m := by simp [hcard]
  have hi : i.val < (S.sort (· ≥ ·)).length := hlen ▸ i.isLt
  have hj : j.val < (S.sort (· ≥ ·)).length := hlen ▸ j.isLt
  have hpair := Finset.pairwise_sort S (· ≥ ·)
  have hnd := Finset.sort_nodup S (· ≥ ·)
  have hge : (S.sort (· ≥ ·))[i.val]'hi ≥ (S.sort (· ≥ ·))[j.val]'hj :=
    List.pairwise_iff_getElem.mp hpair i.val j.val hi hj hij
  have hne : (S.sort (· ≥ ·))[i.val]'hi ≠ (S.sort (· ≥ ·))[j.val]'hj :=
    (List.pairwise_iff_getElem.mp hnd) i.val j.val hi hj hij
  have hlt : (S.sort (· ≥ ·))[j.val]'hj < (S.sort (· ≥ ·))[i.val]'hi := lt_of_le_of_ne hge hne.symm
  have hi_eq := (descEnum_mem_and_eq hcard hnn i).2
  have hj_eq := (descEnum_mem_and_eq hcard hnn j).2
  rw [List.getD_eq_getElem _ _ hi] at hi_eq
  rw [List.getD_eq_getElem _ _ hj] at hj_eq
  omega

theorem image_descEnum {m : ℕ} {S : Finset ℤ} (hcard : S.card = m)
    (hnn : ∀ k ∈ S, 0 ≤ k) :
    (Finset.univ : Finset (Fin m)).image (fun j => (descEnum m S j : ℤ)) = S := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (descEnum_mem_and_eq hcard hnn j).1
  · rw [Finset.card_image_of_injective]
    · simp [hcard]
    · intro i j hij
      exact (descEnum_strictAnti hcard hnn).injective (Int.ofNat.inj hij)

theorem descEnum_eq_of_strictAnti {m : ℕ} {κ : Fin m → ℕ} (hκ : StrictAnti κ) :
    descEnum m ((Finset.univ : Finset (Fin m)).image fun j => (κ j : ℤ)) = κ := by
  let S := (Finset.univ : Finset (Fin m)).image fun j => (κ j : ℤ)
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h; exact hκ.injective (Int.ofNat.inj h)
  have hnn : ∀ k ∈ S, 0 ≤ k := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
    exact Int.natCast_nonneg _
  have hbij : ∀ j : Fin m, ∃ i : Fin m, κ i = descEnum m S j := fun j => by
    have hmem : (descEnum m S j : ℤ) ∈ S := (descEnum_mem_and_eq hcard hnn j).1
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, Int.ofNat.inj hi⟩
  choose σ hσ using hbij
  have hσ_inj : Function.Injective σ := fun i j h => by
    have h1 : descEnum m S i = descEnum m S j := by rw [← hσ i, ← hσ j, h]
    exact (descEnum_strictAnti hcard hnn).injective h1
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have he : κ ∘ e = descEnum m S := funext hσ
  exact (strictAnti_eq_of_comp_perm (descEnum_strictAnti hcard hnn) hκ he).1.symm

theorem descEnum_tauSupport (m : ℕ) : descEnum m (tauSupport m) = tauVec m := by
  have hanti : StrictAnti (tauVec m) := fun i j hij => by
    simp only [tauVec]
    omega
  rw [tauSupport_eq_image]
  exact descEnum_eq_of_strictAnti hanti

theorem descEnum_betaSupport {n : ℕ} (m : ℕ) (lam : n.Partition) :
    descEnum m (betaSupport m lam) = betaVec m lam := by
  rw [betaSupport_eq_image]
  exact descEnum_eq_of_strictAnti (strictAnti_betaVec m lam)

/-- Linear map from infinite Fock space `ℋ` to `m`-variable polynomials sending each
nonnegative `m`-particle Fock basis ket `|x_κ⟩` to its Slater determinant `D_κ(z)`. -/
noncomputable def fockToSlater (m : ℕ) : FockSpace →ₗ[ℂ] MvPolynomial (Fin m) ℂ :=
  Finsupp.lsum ℂ fun S =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (if S.card = m ∧ ∀ k ∈ S, 0 ≤ k then slaterDet (descEnum m S) else 0)

@[simp]
theorem fockToSlater_ket (m : ℕ) (S : Finset ℤ) :
    fockToSlater m (fockKet S) =
      if S.card = m ∧ ∀ k ∈ S, 0 ≤ k then slaterDet (descEnum m S) else 0 := by
  have h : fockKet S = Finsupp.single S (1 : ℂ) := by
    ext T
    rw [fockKet_apply, Finsupp.single_apply]
  rw [h]
  simp [fockToSlater]

/-- Intertwining of the current operator `J_ℓ` with multiplication by the power-sum polynomial
`p_ℓ(z) = ∑_k z_k^ℓ` on nonnegative `m`-particle Fock states. -/
theorem fockToSlater_currentOp {m ℓ : ℕ} (hℓ : 0 < ℓ) {S : Finset ℤ}
    (hcard : S.card = m) (hnn : ∀ k ∈ S, 0 ≤ k) :
    fockToSlater m (currentOp ℓ (fockKet S)) =
      MvPolynomial.psum (Fin m) ℂ ℓ * fockToSlater m (fockKet S) := by
  classical
  cases m with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS0
    simp [MvPolynomial.psum]
  | succ m' =>
    let m := m' + 1
    let κ : Fin m → ℕ := descEnum m S
    have hκ : StrictAnti κ := descEnum_strictAnti hcard hnn
    have himg : (Finset.univ : Finset (Fin m)).image (fun j => (κ j : ℤ)) = S :=
      image_descEnum hcard hnn
    rw [fockToSlater_ket, ite_eq_left ⟨hcard, hnn⟩, currentOp_ket, map_sum,
      show descEnum m S = κ from rfl]
    conv_lhs => arg 1; rw [← himg]
    rw [Finset.sum_image (g := fun j : Fin m => (κ j : ℤ))
      (fun i _ j _ h => hκ.injective (Nat.cast_injective h))]
    rw [slaterDet, TauCeti.psum_mul_alternant_eq_sum_filter hℓ κ]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem_iff : (κ j : ℤ) + (ℓ : ℤ) ∉ S ↔ ∀ i : Fin m, κ i ≠ κ j + ℓ := by
      rw [← himg, Finset.mem_image]
      simp only [mem_univ, true_and, not_exists]
      refine forall_congr' fun i => ?_
      constructor <;> intro h <;> omega
    have hjS : (κ j : ℤ) ∈ S := (descEnum_mem_and_eq hcard hnn j).1
    rw [fermionCre_fermionAnn_ket_of_lt (by omega : (κ j : ℤ) < (κ j : ℤ) + (ℓ : ℤ))]
    by_cases hfree : ∀ i : Fin m, κ i ≠ κ j + ℓ
    · have hk' : (κ j : ℤ) + (ℓ : ℤ) ∉ S := hmem_iff.mpr hfree
      rw [ite_eq_left ⟨hjS, hk'⟩, ite_eq_left hfree, map_smul, fockToSlater_ket]
      let S' : Finset ℤ := insert ((κ j : ℤ) + (ℓ : ℤ)) (S.erase (κ j : ℤ))
      have hS'_card : S'.card = m := by
        have hk'_er : (κ j : ℤ) + (ℓ : ℤ) ∉ S.erase (κ j : ℤ) :=
          fun h => hk' (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hk'_er, Finset.card_erase_of_mem hjS, hcard]
        omega
      have hS'_nn : ∀ k ∈ S', 0 ≤ k := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · omega
        · exact hnn k (Finset.mem_of_mem_erase hk')
      rw [ite_eq_left ⟨hS'_card, hS'_nn⟩]
      let filt : Finset (Fin m) := Finset.univ.filter fun i : Fin m => κ i < κ j + ℓ
      have hfilt_ne : filt.Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      let a : Fin m := filt.min' hfilt_ne
      have ha_lt : κ a < κ j + ℓ := (Finset.mem_filter.mp (Finset.min'_mem filt hfilt_ne)).2
      have ha_le : a ≤ j :=
        Finset.min'_le filt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have ha_gt : ∀ i : Fin m, i < a → κ j + ℓ < κ i := by
        intro i hi
        have hnot : ¬(κ i < κ j + ℓ) := fun h =>
          not_le_of_gt hi (Finset.min'_le filt i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hne : κ i ≠ κ j + ℓ := hfree i
        omega
      let σ : Equiv.Perm (Fin m) := Fin.cycleIcc a j
      let η : Fin m → ℕ := fun k => Function.update κ j (κ j + ℓ) (σ⁻¹ k)
      have hσ_inv_apply (k : Fin m) :
          (σ⁻¹ k : Fin m) =
            if k = a then j
            else if a < k ∧ k ≤ j then ⟨k.val - 1, by omega⟩
            else k := by
        refine (σ.symm_apply_eq).mpr ?_
        split_ifs with h1 h2
        · subst h1
          exact (Fin.cycleIcc_of_last ha_le).symm
        · have hprev_ge : a ≤ ⟨k.val - 1, by omega⟩ := Fin.le_def.mpr (by
            dsimp only
            have : a.val < k.val := h2.1
            omega)
          have hprev_lt : ⟨k.val - 1, by omega⟩ < j := Fin.lt_def.mpr (by
            dsimp only
            have : a.val < k.val := h2.1
            have : k.val ≤ j.val := h2.2
            omega)
          rw [Fin.cycleIcc_of_ge_of_lt hprev_ge hprev_lt]
          ext
          rw [Fin.val_add, Fin.val_one']
          dsimp only
          have hm1 : 1 < m := by
            have : a.val < k.val := h2.1
            have : k.val < m := k.isLt
            omega
          rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt (by have : a.val < k.val := h2.1; omega)]
          have : a.val < k.val := h2.1
          omega
        · by_cases hlt : k < a
          · exact (Fin.cycleIcc_of_lt hlt).symm
          · have hgt : j < k := by
              have hge : a ≤ k := not_lt.mp hlt
              have hlt' : a < k := lt_of_le_of_ne hge (Ne.symm h1)
              by_contra hle
              exact h2 ⟨hlt', not_lt.mp hle⟩
            exact (Fin.cycleIcc_of_gt hgt).symm
      have hη_val (k : Fin m) :
          η k =
            if k = a then κ j + ℓ
            else if a < k ∧ k ≤ j then κ ⟨k.val - 1, by omega⟩
            else κ k := by
        dsimp only [η]
        rw [hσ_inv_apply]
        split_ifs with h1 h2
        · simp
        · have hne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ j := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            have : a.val < k.val := h2.1
            have : k.val ≤ j.val := h2.2
            omega
          rw [Function.update_of_ne hne]
        · have hne : k ≠ j := by
            intro rfl
            rcases ha_le.lt_or_eq with hlt | heq
            · exact h2 ⟨hlt, le_rfl⟩
            · exact h1 heq.symm
          rw [Function.update_of_ne hne]
      have hη_anti : StrictAnti η := by
        intro u v huv
        rw [hη_val u, hη_val v]
        by_cases hu_a : u = a
        · subst hu_a
          have hv_ne : v ≠ a := huv.ne'
          rw [ite_eq_left rfl, ite_eq_right hv_ne]
          split_ifs with hv_mid
          · have hle : a ≤ ⟨v.val - 1, by omega⟩ := Fin.le_def.mpr (by
              dsimp only
              have : a.val < v.val := hv_mid.1; omega)
            exact lt_of_le_of_lt (hκ.antitone hle) ha_lt
          · exact lt_trans (hκ huv) ha_lt
        · by_cases hv_a : v = a
          · subst hv_a
            have hu_lt : u < a := huv
            have hu_notmid : ¬(a < u ∧ u ≤ j) := fun h => not_lt_of_gt hu_lt h.1
            rw [ite_eq_right hu_a, ite_eq_right hu_notmid, ite_eq_left rfl]
            exact ha_gt u hu_lt
          · rw [ite_eq_right hu_a, ite_eq_right hv_a]
            split_ifs with hv_mid hu_mid hu_mid
            · exact hκ (Fin.mk_lt_mk.mpr (by
                have : a.val < u.val := hu_mid.1
                have : u.val < v.val := huv
                omega))
            · have hu_lt_a : u < a := by
                by_contra hge
                have hlt : a < u := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hu_a)
                exact hu_mid ⟨hlt, le_trans huv.le hv_mid.2⟩
              exact hκ (Fin.lt_def.mpr (by
                dsimp only
                have : u.val < a.val := hu_lt_a
                have : a.val < v.val := hv_mid.1
                omega))
            · have hv_gt : j < v := by
                have hge : a < v := hu_mid.1.trans huv
                by_contra hle
                exact hv_mid ⟨hge, not_lt.mp hle⟩
              exact hκ (Fin.lt_def.mpr (by
                dsimp only
                have : a.val < u.val := hu_mid.1
                have : u.val ≤ j.val := hu_mid.2
                have : j.val < v.val := hv_gt
                omega))
            · exact hκ huv
      have hη_img : (Finset.univ : Finset (Fin m)).image (fun i => (η i : ℤ)) = S' := by
        ext x
        simp only [mem_image, mem_univ, true_and, S', mem_insert, mem_erase]
        constructor
        · rintro ⟨i, rfl⟩
          simp only [η]
          by_cases hsi : σ⁻¹ i = j
          · rw [hsi, Function.update_self]
            exact Or.inl (by push_cast; rfl)
          · rw [Function.update_of_ne hsi]
            exact Or.inr ⟨fun h => hsi (hκ.injective (Int.ofNat.inj h)),
              (descEnum_mem_and_eq hcard hnn (σ⁻¹ i)).1⟩
        · rintro (rfl | ⟨hne, hxS⟩)
          · refine ⟨σ j, ?_⟩
            simp [η]
          · rw [← himg] at hxS
            rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
            have hij : i ≠ j := fun h => hne (by subst h; rfl)
            refine ⟨σ i, ?_⟩
            simp [η, Function.update_of_ne hij]
      have hdesc : descEnum m S' = η := by
        rw [← hη_img]
        exact descEnum_eq_of_strictAnti hη_anti
      have hcard_between :
          (S.filter fun x => (κ j : ℤ) < x ∧ x < (κ j : ℤ) + (ℓ : ℤ)).card = j.val - a.val := by
        have hfilt :
            S.filter (fun x => (κ j : ℤ) < x ∧ x < (κ j : ℤ) + (ℓ : ℤ)) =
              (Finset.Ico a j).image (fun i => (κ i : ℤ)) := by
          ext x
          simp only [mem_filter, mem_image, mem_Ico]
          constructor
          · rintro ⟨hxS, h1, h2⟩
            rw [← himg] at hxS
            rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
            refine ⟨i, ⟨?_, ?_⟩, rfl⟩
            · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            · by_contra hge
              have hle : j ≤ i := not_lt.mp hge
              have := hκ.antitone hle
              omega
          · rintro ⟨i, ⟨hai, hij⟩, rfl⟩
            refine ⟨(descEnum_mem_and_eq hcard hnn i).1, ?_, ?_⟩
            · have := hκ hij
              omega
            · have := lt_of_le_of_lt (hκ.antitone hai) ha_lt
              omega
        rw [hfilt, Finset.card_image_of_injective _
            (fun _ _ h => hκ.injective (Nat.cast_injective h)),
          Fin.card_Ico]
      have hupd_eq : Function.update κ j (κ j + ℓ) = η ∘ σ := by
        funext i
        simp [η]
      rw [slaterDet, hdesc, hcard_between, hupd_eq, TauCeti.alternant_comp_perm,
        show σ = Fin.cycleIcc a j from rfl, Fin.sign_cycleIcc_of_le ha_le,
        Units.smul_def, zsmul_eq_mul, smul_eq_C_mul]
      congr 1
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
        Int.cast_neg, Int.cast_one, map_pow, map_neg, map_one]
    · have hk' : ¬((κ j : ℤ) ∈ S ∧ (κ j : ℤ) + (ℓ : ℤ) ∉ S) := fun h => hfree (hmem_iff.mp h.2)
      rw [ite_eq_right hk', ite_eq_right hfree, map_zero]

/-- `currentOp ℓ` preserves the subspace supported on nonnegative `m`-element sets. -/
private theorem currentOp_preserves_supp {m ℓ : ℕ} (hℓ : 0 < ℓ) {ψ : FockSpace}
    (hψ : ∀ S ∈ ψ.support, S.card = m ∧ ∀ k ∈ S, 0 ≤ k) :
    ∀ S ∈ (currentOp ℓ ψ).support, S.card = m ∧ ∀ k ∈ S, 0 ≤ k := by
  intro T hT
  rw [fock_eq_sum_ket ψ, map_sum] at hT
  obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
  rw [map_smul, currentOp_ket, Finset.smul_sum] at hST
  obtain ⟨k, _, hTk⟩ := exists_mem_support_sum_fock hST
  rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
  split_ifs at hTk with hcond
  · rw [smul_smul] at hTk
    have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
    subst hTeq
    obtain ⟨hcard, hnn⟩ := hψ S hS
    have hk' : k + (ℓ : ℤ) ∉ S.erase k := fun h => hcond.2 (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hcond.1, hcard]
      exact Nat.sub_add_cancel (hcard ▸ Finset.card_pos.mpr ⟨k, hcond.1⟩)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · have := hnn k hcond.1; omega
      · exact hnn x (Finset.mem_of_mem_erase hx')
  · simp at hTk

/-- Intertwining of a product `∏ J_{ν_j}` with `∏ p_{ν_j}` on nonnegative `m`-particle states. -/
theorem fockToSlater_currentOpProd {m : ℕ} {ν : List ℕ} (hν : ∀ ℓ ∈ ν, 0 < ℓ)
    {S : Finset ℤ} (hcard : S.card = m) (hnn : ∀ k ∈ S, 0 ≤ k) :
    fockToSlater m (currentOpProd ν (fockKet S)) =
      (ν.map (MvPolynomial.psum (Fin m) ℂ)).prod * fockToSlater m (fockKet S) := by
  have hgen :
      ∀ (l : List ℕ), (∀ ℓ ∈ l, 0 < ℓ) →
        ∀ (ψ : FockSpace), (∀ T ∈ ψ.support, T.card = m ∧ ∀ k ∈ T, 0 ≤ k) →
          fockToSlater m (currentOpProd l ψ) =
            (l.map (MvPolynomial.psum (Fin m) ℂ)).prod * fockToSlater m ψ ∧
          ∀ T ∈ (currentOpProd l ψ).support, T.card = m ∧ ∀ k ∈ T, 0 ≤ k := by
    intro l
    induction l with
    | nil =>
      intro _ ψ hψ
      exact ⟨by simp, by simpa using hψ⟩
    | cons ℓ tl ih =>
      intro hl ψ hψ
      have hℓ : 0 < ℓ := hl ℓ List.mem_cons_self
      have htl : ∀ r ∈ tl, 0 < r := fun r hr => hl r (List.mem_cons_of_mem ℓ hr)
      obtain ⟨ih_eq, ih_supp⟩ := ih htl ψ hψ
      have hstep :
          ∀ (φ : FockSpace), (∀ T ∈ φ.support, T.card = m ∧ ∀ k ∈ T, 0 ≤ k) →
            fockToSlater m (currentOp ℓ φ) =
              MvPolynomial.psum (Fin m) ℂ ℓ * fockToSlater m φ := by
        intro φ hφ
        conv_lhs => rw [fock_eq_sum_ket φ]
        conv_rhs => rw [fock_eq_sum_ket φ]
        rw [map_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [map_smul, map_smul, map_smul, mul_smul_comm]
        congr 1
        exact fockToSlater_currentOp hℓ (hφ T hT).1 (hφ T hT).2
      refine ⟨?_, ?_⟩
      · rw [currentOpProd_cons, LinearMap.comp_apply, hstep _ ih_supp, ih_eq,
          List.map_cons, List.prod_cons, mul_assoc]
      · rw [currentOpProd_cons, LinearMap.comp_apply]
        exact currentOp_preserves_supp hℓ ih_supp
  refine (hgen ν hν (fockKet S) ?_).1
  intro T hT
  have hEq : T = S := mem_support_fockKet_eq hT
  subst hEq
  exact ⟨hcard, hnn⟩

/-- **Second-quantization Frobenius character formula (`Eq. Frob2`)**:
for any `λ ⊢ n` with `ℓ(λ) ≤ m` and `g ∈ Sₙ`,
`χ_λ(g) = ⟨x_{λ+τ} | ∏_{j=1}^{c(g)} J_{ν_j} | x_τ⟩`. -/
theorem fockInner_currentOpProd_eq_spechtChar {n m : ℕ} {lam : n.Partition}
    (hlam : (YoungDiagram.ofPartition lam).colLen 0 ≤ m) (g : Equiv.Perm (Fin n)) :
    fockInner (fockKet (betaSupport m lam))
        (currentOpProd (cycleLengths g) (fockKet (tauSupport m))) =
      (TauCeti.spechtChar lam g : ℂ) := by
  classical
  let ψ := currentOpProd (cycleLengths g) (fockKet (tauSupport m))
  have htau_card : (tauSupport m).card = m := tauSupport_card m
  have htau_nn : ∀ k ∈ tauSupport m, 0 ≤ k := fun k hk => (mem_tauSupport_iff m k).mp hk |>.1
  have hdesc_tau : descEnum m (tauSupport m) = tauVec m := by
    have hanti : StrictAnti (tauVec m) := fun i j hij => by
      simp only [tauVec]
      omega
    rw [tauSupport_eq_image]
    exact descEnum_eq_of_strictAnti hanti
  have hdesc_beta : descEnum m (betaSupport m lam) = betaVec m lam := by
    rw [betaSupport_eq_image]
    exact descEnum_eq_of_strictAnti (strictAnti_betaVec m lam)
  have hpsum_eq :
      ((cycleLengths g).map (MvPolynomial.psum (Fin m) ℂ)).prod =
        MvPolynomial.psumPart (Fin m) ℂ g.partition := by
    rw [MvPolynomial.psumPart, map_cycleLengths_prod]
  have hfock_Q : fockToSlater m ψ = frobeniusQPoly m g := by
    rw [fockToSlater_currentOpProd (fun ℓ hℓ => cycleLengths_pos g hℓ) htau_card htau_nn,
      fockToSlater_ket, ite_eq_left ⟨htau_card, htau_nn⟩, hdesc_tau, hpsum_eq,
      frobeniusQPoly, slaterDet_tauVec_eq_vandermonde]
  have hsupp_ψ : ∀ S ∈ ψ.support, S.card = m ∧ ∀ k ∈ S, 0 ≤ k := by
    have haux : ∀ (l : List ℕ), (∀ ℓ ∈ l, 0 < ℓ) →
        ∀ S ∈ (currentOpProd l (fockKet (tauSupport m))).support,
          S.card = m ∧ ∀ k ∈ S, 0 ≤ k := by
      intro l
      induction l with
      | nil =>
        intro _ S hS
        rw [currentOpProd_nil, LinearMap.id_apply] at hS
        have hEq : S = tauSupport m := mem_support_fockKet_eq hS
        subst hEq; exact ⟨htau_card, htau_nn⟩
      | cons ℓ tl ih =>
        intro hl S hS
        rw [currentOpProd_cons, LinearMap.comp_apply] at hS
        exact currentOp_preserves_supp (hl ℓ List.mem_cons_self)
          (ih fun r hr => hl r (List.mem_cons_of_mem ℓ hr)) S hS
    exact haux (cycleLengths g) (fun ℓ hℓ => cycleLengths_pos g hℓ)
  have hcoeff_psi : (fockToSlater m ψ).coeff (betaMonomial m lam) = ψ (betaSupport m lam) := by
    conv_lhs => rw [fock_eq_sum_ket ψ]
    rw [map_sum, coeff_sum]
    have hterm_ne : ∀ S ∈ ψ.support, S ≠ betaSupport m lam →
        (fockToSlater m (ψ S • fockKet S)).coeff (betaMonomial m lam) = 0 := by
      intro S hS hne
      rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp_ψ S hS), coeff_smul, smul_eq_mul,
        slaterDet, TauCeti.coeff_alternant]
      have hzero :
          (∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin m) =>
              (betaMonomial m lam : Fin m → ℕ) ∘ τ = descEnum m S),
            ((Equiv.Perm.sign τ : ℤ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun τ hτ => ?_
        exfalso
        have hcomp : betaVec m lam ∘ τ = descEnum m S := by
          simpa [betaMonomial] using (Finset.mem_filter.mp hτ).2
        have heq := (strictAnti_eq_of_comp_perm
          (descEnum_strictAnti (hsupp_ψ S hS).1 (hsupp_ψ S hS).2)
          (strictAnti_betaVec m lam) hcomp).1
        have hS_eq : S = betaSupport m lam := by
          rw [← image_descEnum (hsupp_ψ S hS).1 (hsupp_ψ S hS).2, ← heq, betaSupport_eq_image]
          rfl
        exact hne hS_eq
      rw [hzero, mul_zero]
    by_cases hmem : betaSupport m lam ∈ ψ.support
    · rw [Finset.sum_eq_single (betaSupport m lam) hterm_ne (fun h => absurd hmem h)]
      rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp_ψ _ hmem), hdesc_beta,
        coeff_smul, smul_eq_mul, slaterDet, betaMonomial]
      have h1 := TauCeti.coeff_alternant_of_injective (R := ℂ)
        (strictAnti_betaVec m lam).injective 1
      simpa using congrArg (ψ (betaSupport m lam) * ·) h1
    · rw [Finsupp.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun S hS => hterm_ne S hS fun h => hmem (h ▸ hS)
  rw [fockInner_ket_left, ← hcoeff_psi, hfock_Q, coeff_frobeniusQPoly hlam g]

end Papers.arxiv_2501_12579
