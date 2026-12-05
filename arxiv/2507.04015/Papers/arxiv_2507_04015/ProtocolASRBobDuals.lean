module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.ProtocolASRAlice

/-!
# Symmetry-Basis Dual Operators and Sampling Bounds for Protocol 4 Cheating Bob

Defines the single-copy symmetry-basis dual test and guess operators (`asrSymDiag`, `asrTestDual`,
`asrGuessDual`), product symmetry-basis diagonalization, abort-averaged effect identities, and
hypergeometric sampling bounds used to prove Lemma C.2 (`main.tex:818-829`).

## Main definitions

* `asrSymDiag`: diagonal matrix in the two-qubit symmetry basis `asrBasis`.
* `asrTestDual`: single-copy dual test operator `Y(t)` dominating `|Ψ_c⟩⟨Ψ_c|`.
* `asrGuessDual`: single-copy dual guess operator `W(η)` dominating `± (Z ⊗ X)`.

## Main results

* `asrPsi_le_testDual`: `|Ψ_c⟩⟨Ψ_c| ≤ Y(t)` for all `t > 0` and `c : Bool × Bool`.
* `asrZX_le_guessDual`, `asrZX_le_one`: `± (Z ⊗ X) ≤ W(η)` for `η > 0`, and `± (Z ⊗ X) ≤ 1`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Single-copy dual test and guess operators in the symmetry basis -/

/-- Diagonal matrix `∑ k, d k • |u_k⟩⟨u_k|` in the symmetry basis. -/
@[expose] noncomputable def asrSymDiag (d : Fin 4 → ℝ) : Matrix QubitPair QubitPair ℂ :=
  ∑ k : Fin 4, ((d k : ℝ) : ℂ) • pureState (asrBasis k)

theorem asrSymDiag_eq (d : Fin 4 → ℝ) :
    asrSymDiag d = ∑ k : Fin 4, ((d k : ℝ) : ℂ) • pureState (asrBasis k) := rfl

theorem asrSymDiag_posSemidef {d : Fin 4 → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (asrSymDiag d).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  have hsmul : ((d k : ℝ) : ℂ) • pureState (asrBasis k) =
      (d k) • pureState (asrBasis k) := by
    ext i j; simp [Complex.real_smul]
  rw [hsmul]
  exact (posSemidef_pureState (asrBasis k)).smul (hd k)

/-- Single-copy dual test operator `Y(t) = diag((1+t)/2, (1+t⁻¹)/2, (1+t⁻¹)/2, 0)` in the
symmetry basis (`t > 0`). Satisfies `|Ψ_c⟩⟨Ψ_c| ≤ Y(t)` for all four states `c`. -/
@[expose] noncomputable def asrTestDual (t : ℝ) : Matrix QubitPair QubitPair ℂ :=
  asrSymDiag fun k =>
    match k with
    | 0 => (1 + t) / 2
    | 1 => (1 + t⁻¹) / 2
    | 2 => (1 + t⁻¹) / 2
    | 3 => 0

theorem asrTestDual_eq (t : ℝ) :
    asrTestDual t = asrSymDiag fun k =>
      match k with
      | 0 => (1 + t) / 2
      | 1 => (1 + t⁻¹) / 2
      | 2 => (1 + t⁻¹) / 2
      | 3 => 0 := rfl

theorem asrTestDual_posSemidef {t : ℝ} (ht : 0 < t) : (asrTestDual t).PosSemidef := by
  refine asrSymDiag_posSemidef fun k => ?_
  fin_cases k
  · positivity
  · positivity
  · positivity
  · exact le_refl 0

/-- For every `t > 0` and every `c : Bool × Bool`, `|Ψ_c⟩⟨Ψ_c| ≤ Y(t)`. -/
theorem asrPsi_le_testDual {t : ℝ} (ht : 0 < t) (c : Bool × Bool) :
    (asrTestDual t - pureState (asrPsi c)).PosSemidef := by
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt ht)
  have hs_inv_sq : ((s : ℝ) : ℂ)⁻¹ * ((s : ℝ) : ℂ)⁻¹ = ((t : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, hs_sq]
  have hssinv : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hs_pos)
  have hst_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hst2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hrank : ∀ (i j : Fin 4) (sgn : ℝ),
      ((2⁻¹ : ℝ) • pureState (((s : ℝ) : ℂ) • asrBasis 0 +
          ((sgn : ℂ) * ((s : ℝ) : ℂ)⁻¹) • asrBasis i) +
        (((1 + t⁻¹) / 2 : ℝ) • pureState (asrBasis j))).PosSemidef := fun i j sgn =>
    ((posSemidef_pureState _).smul (by norm_num)).add
      ((posSemidef_pureState _).smul (by positivity))
  have hmatch : ∀ (i j : Fin 4) (sgn : ℝ),
      (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) → (sgn = 1 ∨ sgn = -1) →
      asrPsi c = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (asrBasis 0 - (sgn : ℂ) • asrBasis i) →
      asrTestDual t - pureState (asrPsi c) =
        (2⁻¹ : ℝ) • pureState (((s : ℝ) : ℂ) • asrBasis 0 +
          ((sgn : ℂ) * ((s : ℝ) : ℂ)⁻¹) • asrBasis i) +
        (((1 + t⁻¹) / 2 : ℝ) • pureState (asrBasis j)) := by
    intro i j sgn hij hsgn hpsi
    have hsgn2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    ext r₁ r₂
    simp only [asrTestDual, asrSymDiag, Fin.sum_univ_four, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, pureState_apply, Complex.real_smul, smul_eq_mul, hpsi,
      WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, star_add, star_sub, star_mul, star_inv₀, hst_r, hst2]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero]
      linear_combination
        (2⁻¹ * (asrBasis 0).ofLp r₁ * star ((asrBasis 0).ofLp r₂)) * hs_sq.symm +
        (2⁻¹ * (asrBasis 0).ofLp r₁ * star ((asrBasis 1).ofLp r₂) * (sgn : ℂ) +
         2⁻¹ * (asrBasis 1).ofLp r₁ * star ((asrBasis 0).ofLp r₂) * (sgn : ℂ)) * hssinv.symm +
        (2⁻¹ * (asrBasis 1).ofLp r₁ * star ((asrBasis 1).ofLp r₂) * ((t : ℝ) : ℂ)⁻¹) * hsgn2.symm +
        (2⁻¹ * (asrBasis 1).ofLp r₁ * star ((asrBasis 1).ofLp r₂) * ((sgn : ℂ) * (sgn : ℂ))) *
          hs_inv_sq.symm +
        (-((asrBasis 0).ofLp r₁ - (sgn : ℂ) * (asrBasis 1).ofLp r₁) *
          (star ((asrBasis 0).ofLp r₂) - (sgn : ℂ) * star ((asrBasis 1).ofLp r₂))) * hmul2 +
        (-2⁻¹ * (asrBasis 1).ofLp r₁ * star ((asrBasis 1).ofLp r₂)) * hsgn2
    · simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul, add_zero]
      linear_combination
        (2⁻¹ * (asrBasis 0).ofLp r₁ * star ((asrBasis 0).ofLp r₂)) * hs_sq.symm +
        (2⁻¹ * (asrBasis 0).ofLp r₁ * star ((asrBasis 2).ofLp r₂) * (sgn : ℂ) +
         2⁻¹ * (asrBasis 2).ofLp r₁ * star ((asrBasis 0).ofLp r₂) * (sgn : ℂ)) * hssinv.symm +
        (2⁻¹ * (asrBasis 2).ofLp r₁ * star ((asrBasis 2).ofLp r₂) * ((t : ℝ) : ℂ)⁻¹) * hsgn2.symm +
        (2⁻¹ * (asrBasis 2).ofLp r₁ * star ((asrBasis 2).ofLp r₂) * ((sgn : ℂ) * (sgn : ℂ))) *
          hs_inv_sq.symm +
        (-((asrBasis 0).ofLp r₁ - (sgn : ℂ) * (asrBasis 2).ofLp r₁) *
          (star ((asrBasis 0).ofLp r₂) - (sgn : ℂ) * star ((asrBasis 2).ofLp r₂))) * hmul2 +
        (-2⁻¹ * (asrBasis 2).ofLp r₁ * star ((asrBasis 2).ofLp r₂)) * hsgn2
  rcases c with ⟨c₀, c₁⟩
  cases c₀ <;> cases c₁
  · rw [hmatch 1 2 (-1) (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) (by
      rw [asrPsi_eq_basis]; simp [sub_eq_add_neg])]
    exact hrank 1 2 (-1)
  · rw [hmatch 2 1 (-1) (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) (by
      rw [asrPsi_eq_basis]; simp [sub_eq_add_neg])]
    exact hrank 2 1 (-1)
  · rw [hmatch 2 1 1 (Or.inr ⟨rfl, rfl⟩) (Or.inl rfl) (by
      rw [asrPsi_eq_basis]; simp)]
    exact hrank 2 1 1
  · rw [hmatch 1 2 1 (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) (by
      rw [asrPsi_eq_basis]; simp)]
    exact hrank 1 2 1

/-- Single-copy dual guess operator `W(η) = diag(η, 1, 1, η⁻¹)` in the symmetry basis (`η > 0`).
Satisfies `± (Z ⊗ X) ≤ W(η)`. -/
@[expose] noncomputable def asrGuessDual (η : ℝ) : Matrix QubitPair QubitPair ℂ :=
  asrSymDiag fun k =>
    match k with
    | 0 => η
    | 1 => 1
    | 2 => 1
    | 3 => η⁻¹

theorem asrGuessDual_posSemidef {η : ℝ} (hη : 0 < η) : (asrGuessDual η).PosSemidef := by
  refine asrSymDiag_posSemidef fun k => ?_
  fin_cases k <;> positivity

/-- For every `η > 0` and sign `sgn`, `(if sgn then -1 else 1) • (Z ⊗ X) ≤ W(η)`. -/
theorem asrZX_le_guessDual {η : ℝ} (hη : 0 < η) (sgn : Bool) :
    (asrGuessDual η - (if sgn then (-1 : ℂ) else 1) • asrZXOp).PosSemidef := by
  let r : ℝ := Real.sqrt η
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hη
  have hr_sq : ((r : ℝ) : ℂ) * ((r : ℝ) : ℂ) = (η : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hη)
  have hr_inv_sq : ((r : ℝ) : ℂ)⁻¹ * ((r : ℝ) : ℂ)⁻¹ = ((η : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, hr_sq]
  have hrr : ((r : ℝ) : ℂ) * ((r : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast ne_of_gt hr_pos)
  have hst_r : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
    rw [Complex.star_def, Complex.conj_ofReal]
  let sc : ℝ := if sgn then 1 else -1
  have hsc2 : (sc : ℂ) * (sc : ℂ) = 1 := by cases sgn <;> simp [sc]
  have hsc_neg : -(sc : ℂ) = (if sgn then (-1 : ℂ) else 1) := by cases sgn <;> simp [sc]
  let v03 : EuclideanSpace ℂ QubitPair :=
    ((r : ℝ) : ℂ) • asrBasis 0 + ((sc : ℂ) * ((r : ℝ) : ℂ)⁻¹) • asrBasis 3
  let v12 : EuclideanSpace ℂ QubitPair := asrBasis 1 + (sc : ℂ) • asrBasis 2
  have heq : asrGuessDual η - (if sgn then (-1 : ℂ) else 1) • asrZXOp =
      pureState v03 + pureState v12 := by
    ext q₁ q₂
    simp only [asrGuessDual, asrSymDiag, Fin.sum_univ_four, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, asrZXOp_eq_basis, pureState_apply, v03, v12,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, star_add, star_mul,
      star_inv₀, hst_r, Complex.ofReal_one, Complex.ofReal_inv, ← hsc_neg]
    linear_combination
      ((asrBasis 0).ofLp q₁ * star ((asrBasis 0).ofLp q₂)) * hr_sq.symm +
      ((asrBasis 3).ofLp q₁ * star ((asrBasis 3).ofLp q₂) * ((η : ℝ) : ℂ)⁻¹) * hsc2.symm +
      ((asrBasis 3).ofLp q₁ * star ((asrBasis 3).ofLp q₂) * ((sc : ℂ) * (sc : ℂ))) *
        hr_inv_sq.symm +
      ((asrBasis 0).ofLp q₁ * star ((asrBasis 3).ofLp q₂) * (sc : ℂ) +
       (asrBasis 3).ofLp q₁ * star ((asrBasis 0).ofLp q₂) * (sc : ℂ)) * hrr.symm +
      ((asrBasis 2).ofLp q₁ * star ((asrBasis 2).ofLp q₂)) * hsc2.symm
  rw [heq]
  exact (posSemidef_pureState v03).add (posSemidef_pureState v12)

/-- Also `± (Z ⊗ X) ≤ 1` (`W(1) = 1`). -/
theorem asrZX_le_one (sgn : Bool) :
    ((1 : Matrix QubitPair QubitPair ℂ) - (if sgn then (-1 : ℂ) else 1) • asrZXOp).PosSemidef := by
  have h1 : asrGuessDual 1 = 1 := by
    rw [← asrBasis_complete]
    simp only [asrGuessDual, asrSymDiag, Fin.sum_univ_four, inv_one, Complex.ofReal_one, one_smul]
  rw [← h1]
  exact asrZX_le_guessDual one_pos sgn

/-! ### Product symmetry basis and diagonal-dominance machinery -/

/-- Product symmetry basis ket `|u_α⟩ = ⊗_i |u_{α i}⟩` on `QReg N`. -/
noncomputable def prodBasisKet {N : ℕ} (α : Fin N → Fin 4) : EuclideanSpace ℂ (QReg N) :=
  prodKet fun i => asrBasis (α i)

theorem prodBasisKet_complete (N : ℕ) :
    ∑ α : Fin N → Fin 4, pureState (prodBasisKet α) = 1 := by
  have h : ∑ α : Fin N → Fin 4, pureState (prodBasisKet α) =
      tensorMat (fun _ : Fin N => ∑ k : Fin 4, pureState (asrBasis k)) := by
    ext q₁ q₂
    simp only [Matrix.sum_apply, tensorMat_apply, prodBasisKet, pureState_apply, prodKet_apply,
      star_prod, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun i (k : Fin 4) =>
      (asrBasis k).ofLp (q₁ i) * star ((asrBasis k).ofLp (q₂ i)))).symm
  rw [h, asrBasis_complete, tensorMat_one]

/-- A tensor product of `asrSymDiag (d i)` is diagonal in the product symmetry basis. -/
theorem tensorMat_asrSymDiag {N : ℕ} (d : Fin N → Fin 4 → ℝ) :
    tensorMat (fun i => asrSymDiag (d i)) =
      ∑ α : Fin N → Fin 4, ((∏ i : Fin N, d i (α i) : ℝ) : ℂ) • pureState (prodBasisKet α) := by
  ext q₁ q₂
  simp only [tensorMat_apply, asrSymDiag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pureState_apply, prodBasisKet, prodKet_apply, star_prod, Complex.ofReal_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- Exact identity for `asrSiteEffect` summed over Alice's `some` outcomes vs `none`:
averaging over Alice's abort coin yields `(1/2) I ± (1/2) (P_{S, x_S} ⊗ (Z ⊗ X)_j ⊗ I)`. -/
theorem asrSiteEffect_assert_eq (p : Bool) :
    (asrSiteEffect p (some false) + asrSiteEffect p (some true) =
      (2⁻¹ : ℂ) • (1 : Matrix QubitPair QubitPair ℂ) +
        (if p then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ)) • asrZXOp) ∧
    (asrSiteEffect p none =
      (2⁻¹ : ℂ) • (1 : Matrix QubitPair QubitPair ℂ) +
        (if p then (2⁻¹ : ℂ) else (-2⁻¹ : ℂ)) • asrZXOp) := by
  have hsum := asrZXProj_sum
  simp only [Fintype.sum_bool] at hsum
  cases p
  · constructor
    · ext r c
      have h := congrFun (congrFun hsum r) c
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, asrSiteEffect_some,
        asrZXOp_eq, Bool.xor_false, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] at h ⊢
      linear_combination (2⁻¹ : ℂ) * h
    · ext r c
      have h := congrFun (congrFun hsum r) c
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, asrSiteEffect_none,
        asrZXOp_eq, Bool.not_false, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] at h ⊢
      linear_combination (2⁻¹ : ℂ) * h
  · constructor
    · ext r c
      have h := congrFun (congrFun hsum r) c
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, asrSiteEffect_some,
        asrZXOp_eq, Bool.xor_true, Bool.not_false, Bool.not_true, smul_eq_mul, ite_true] at h ⊢
      linear_combination (2⁻¹ : ℂ) * h
    · ext r c
      have h := congrFun (congrFun hsum r) c
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, asrSiteEffect_none,
        asrZXOp_eq, Bool.not_true, smul_eq_mul, ite_true] at h ⊢
      linear_combination (2⁻¹ : ℂ) * h

/-- Averaging `asrBranchEffect` over `cAbort ∈ {false, true}` gives
`(1/2) I ± (1/2) (P_S ⊗ (Z⊗X)_j)`. -/
theorem asrBranchEffect_abort_avg {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (g : Bool) :
    (∑ cAbort : Bool,
      if g then asrBranchEffect sr xp cAbort none
      else asrBranchEffect sr xp cAbort (some false) + asrBranchEffect sr xp cAbort (some true)) =
    (1 : Matrix (QReg N) (QReg N) ℂ) +
      (if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp := by
  have hsite := asrSiteEffect_assert_eq xp.2
  have hlin : ∀ (E : Matrix QubitPair QubitPair ℂ) (a b : ℂ),
      E = a • (1 : Matrix QubitPair QubitPair ℂ) + b • asrZXOp →
      asrPassAndSite sr.1 sr.2 xp.1 E =
        a • asrTestPassProj sr.1 xp.1 + b • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp := by
    intro E a b hE
    ext q₁ q₂
    simp only [asrPassAndSite_eq, asrTestPassProj_eq, tensorMat_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    let j := untestedIndex sr.1 sr.2
    have hsplit : ∀ (M : Matrix QubitPair QubitPair ℂ),
        (∏ i : Fin N,
          (if h : i ∈ sr.1.1 then
              pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
            else if i = j then M else 1) (q₁ i) (q₂ i)) =
        M (q₁ j) (q₂ j) *
          ∏ i ∈ Finset.univ.erase j,
            (if h : i ∈ sr.1.1 then
                pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
              else 1) (q₁ i) (q₂ i) := by
      intro M
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [untestedIndex_notMem sr.1 sr.2, ↓reduceDIte, ite_true, j]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ untestedIndex sr.1 sr.2 := Finset.ne_of_mem_erase hi
      by_cases h1 : i ∈ sr.1.1
      · simp [h1]
      · simp [h1, hne]
    have htest : (∏ i : Fin N,
          (if h : i ∈ sr.1.1 then
              pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
            else 1) (q₁ i) (q₂ i)) =
        (1 : Matrix QubitPair QubitPair ℂ) (q₁ j) (q₂ j) *
          ∏ i ∈ Finset.univ.erase j,
            (if h : i ∈ sr.1.1 then
                pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
              else 1) (q₁ i) (q₂ i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp [untestedIndex_notMem sr.1 sr.2, j]
    rw [hsplit E, hsplit asrZXOp, htest, hE]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hadd_site : asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some false)) +
      asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some true)) =
      asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some false) +
        asrSiteEffect xp.2 (some true)) := by
    let base : Fin N → Matrix QubitPair QubitPair ℂ := fun i =>
      if h : i ∈ sr.1.1 then
        pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
      else 1
    have hupd : ∀ E, asrPassAndSite sr.1 sr.2 xp.1 E =
        tensorMat (Function.update base (untestedIndex sr.1 sr.2) E) := by
      intro E; dsimp only [asrPassAndSite_eq, base]; congr 1; funext i
      by_cases h1 : i ∈ sr.1.1
      · have hne : i ≠ untestedIndex sr.1 sr.2 :=
          fun heq => untestedIndex_notMem sr.1 sr.2 (heq ▸ h1)
        rw [Function.update_of_ne hne]; simp [h1]
      · by_cases h2 : i = untestedIndex sr.1 sr.2
        · subst h2; rw [Function.update_self]; simp [h1]
        · rw [Function.update_of_ne h2]; simp [h1, h2]
    rw [hupd, hupd, hupd, ← tensorMat_update_add]
  rw [Fintype.sum_bool]
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, asrBranchEffect_eq,
      Bool.true_eq_false, reduceCtorEq, Option.some.injEq, and_false, and_true,
      or_false, ↓reduceIte, add_zero]
    have hsum2 : (asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some false)) +
          asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some true))) +
        ((asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some false)) +
            ((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1)) +
          asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some true))) =
        (2 : ℂ) • (asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 (some false) +
            asrSiteEffect xp.2 (some true))) +
          ((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1) := by
      rw [← hadd_site]; ext r c; simp; ring
    rw [hsum2, hlin _ _ _ hsite.1]
    cases xp.2 <;> (ext r c; simp; ring)
  · simp only [↓reduceIte, Bool.true_xor, asrBranchEffect_eq, Bool.false_eq_true,
    Bool.true_eq_false,
      reduceCtorEq, false_and, true_and, false_or, ↓reduceIte, add_zero]
    have hsum2 : (asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 none) +
          ((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1)) +
        asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 none) =
        (2 : ℂ) • asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 none) +
          ((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1) := by
      ext r c; simp; ring
    rw [hsum2, hlin _ _ _ hsite.2]
    cases xp.2 <;> (ext r c; simp; ring)

/-! ### Combinatorial sampling lemmas for the diagonal-dominance proof -/

/-- For any `f : Fin N → ℝ` with `0 ≤ f i` and `k = Nat.sqrt N`, the average over all subsets
`S ⊆ Fin N` of size `k` of `∏ i ∈ S, f i` is bounded by `((N : ℝ) ^ k / (N.descFactorial k)) *
((∑ i, f i) / N) ^ k`. -/
theorem avg_subset_prod_le {N k : ℕ} (hk : k ≤ N) (hN : 0 < N)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ S : { S : Finset (Fin N) // S.card = k }, ∏ i ∈ S.1, f i) /
      (Fintype.card { S : Finset (Fin N) // S.card = k } : ℝ) ≤
    ((N : ℝ) ^ k / (Nat.descFactorial N k : ℝ)) * ((∑ i : Fin N, f i) / (N : ℝ)) ^ k := by
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk
  have hcard : Fintype.card { S : Finset (Fin N) // S.card = k } = Nat.choose N k := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun S : Finset (Fin N) => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin N)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_fin]
  have hchoose_mul :
      (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) = (Nat.descFactorial N k : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose N k
    have h' : Nat.choose N k * Nat.factorial k = Nat.descFactorial N k := by
      rw [mul_comm]; exact h.symm
    exact_mod_cast h'
  -- Key inequality: `k! * ∑_{|S|=k} ∏_{i ∈ S} f i ≤ (∑_i f i)^k`!
  -- Because every `k`-subset `S` corresponds to `k!` distinct injective tuples `Fin k → Fin N`
  -- with product `∏_{i ∈ S} f i`, and remaining non-injective tuples have nonnegative products.
  have hkey : (Nat.factorial k : ℝ) *
      (∑ S : { S : Finset (Fin N) // S.card = k }, ∏ i ∈ S.1, f i) ≤
      (∑ i : Fin N, f i) ^ k := by
    have hpow : (∑ i : Fin N, f i) ^ k = ∑ g : Fin k → Fin N, ∏ r : Fin k, f (g r) := by
      rw [Fintype.sum_pow]
    rw [hpow]
    have hsub : ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin N => Function.Injective g),
          ∏ r : Fin k, f (g r) ≤
        ∑ g : Fin k → Fin N, ∏ r : Fin k, f (g r) :=
      Finset.sum_le_univ_sum_of_nonneg fun g => Finset.prod_nonneg fun r _ => hf (g r)
    suffices heq :
        ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin N => Function.Injective g),
          ∏ r : Fin k, f (g r) =
        (Nat.factorial k : ℝ) *
          ∑ S : { S : Finset (Fin N) // S.card = k }, ∏ i ∈ S.1, f i by
      linarith
    -- Group injective tuples `g : Fin k → Fin N` by their image `S = Finset.univ.image g`!
    have hfiber : ∀ S : { S : Finset (Fin N) // S.card = k },
        ∑ g ∈ (Finset.univ.filter (fun g : Fin k → Fin N => Function.Injective g)).filter
            (fun g => Finset.univ.image g = S.1),
          ∏ r : Fin k, f (g r) =
        (Nat.factorial k : ℝ) * ∏ i ∈ S.1, f i := by
      intro S
      have hterm : ∀ g ∈ (Finset.univ.filter (fun g : Fin k → Fin N => Function.Injective g)).filter
            (fun g => Finset.univ.image g = S.1),
          (∏ r : Fin k, f (g r)) = ∏ i ∈ S.1, f i := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [← hg.2, Finset.prod_image (fun a _ b _ h => hg.1 h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      -- Count injective `g : Fin k → Fin N` with image `S.1`: bijects with `Equiv.Perm (Fin k)`!
      let ePerm : Equiv.Perm (Fin k) ≃
          { g : Fin k → Fin N // Function.Injective g ∧ Finset.univ.image g = S.1 } :=
        { toFun := fun σ =>
            ⟨fun r => (S.1.orderIsoOfFin S.2 (σ r)).1,
             ⟨(Subtype.val_injective.comp (S.1.orderIsoOfFin S.2).injective).comp σ.injective, by
                ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨r, rfl⟩; exact (S.1.orderIsoOfFin S.2 (σ r)).2
                · intro hx
                  let idx := (S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩
                  refine ⟨σ.symm idx, ?_⟩
                  simp only [Equiv.apply_symm_apply]
                  exact congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨x, hx⟩)⟩⟩
          invFun := fun ⟨g, hinj, himg⟩ =>
            Equiv.ofBijective
              (fun r => (S.1.orderIsoOfFin S.2).symm
                ⟨g r, himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ r)⟩)
              ((Finite.injective_iff_bijective).mp fun a b hab => by
                have h1 := congrArg (fun z => (S.1.orderIsoOfFin S.2 z).1) hab
                simp only [OrderIso.apply_symm_apply] at h1
                exact hinj h1)
          left_inv := fun σ => by
            ext r; simp only [Equiv.ofBijective_apply]
            have h1 : (⟨(S.1.orderIsoOfFin S.2 (σ r)).1, _⟩ : { x // x ∈ S.1 }) =
                S.1.orderIsoOfFin S.2 (σ r) := rfl
            rw [h1, OrderIso.symm_apply_apply]
          right_inv := fun ⟨g, hinj, himg⟩ => by
            apply Subtype.ext; funext r; simp only [Equiv.ofBijective_apply]
            exact congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply _) }
      have hcard_f : ((Finset.univ.filter (fun g : Fin k → Fin N => Function.Injective g)).filter
            (fun g => Finset.univ.image g = S.1)).card = Nat.factorial k := by
        have hperm : Fintype.card (Equiv.Perm (Fin k)) = Nat.factorial k := by
          rw [Fintype.card_perm, Fintype.card_fin]
        rw [← hperm, Fintype.card_congr ePerm, Fintype.card_subtype]
        congr 1; ext g; simp [and_comm]
      exact_mod_cast hcard_f
    rw [Finset.mul_sum]
    simp_rw [← hfiber]
    rw [← Finset.sum_biUnion]
    · congr 1; ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hinj
        have hcard_img : (Finset.univ.image g).card = k := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        exact ⟨⟨Finset.univ.image g, hcard_img⟩, hinj, rfl⟩
      · rintro ⟨_, hinj, _⟩; exact hinj
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun g h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (Subtype.ext (h1.2.symm.trans h2.2))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hchoose_pos : (0 : ℝ) < (Nat.choose N k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  rw [hcard, div_pow]
  have h1 : (∑ S : { S : Finset (Fin N) // S.card = k }, ∏ i ∈ S.1, f i) / (Nat.choose N k : ℝ) =
      ((Nat.factorial k : ℝ) * ∑ S : { S : Finset (Fin N) // S.card = k }, ∏ i ∈ S.1, f i) /
        (Nat.descFactorial N k : ℝ) := by
    rw [← hchoose_mul]; field_simp
  rw [h1]
  have h2 : ((N : ℝ) ^ k / (Nat.descFactorial N k : ℝ)) * ((∑ i : Fin N, f i) ^ k / (N : ℝ) ^ k) =
      (∑ i : Fin N, f i) ^ k / (Nat.descFactorial N k : ℝ) := by
    field_simp
  rw [h2]
  exact div_le_div_of_nonneg_right hkey (le_of_lt hdesc_pos)

/-- For `N ≥ 4` and `k = Nat.sqrt N`, `(N : ℝ)^k / (N.descFactorial k) ≤ 4`. -/
theorem pow_div_descFactorial_sqrt_le (N : ℕ) (hN : 4 ≤ N) :
    ((N : ℝ) ^ (Nat.sqrt N)) / (Nat.descFactorial N (Nat.sqrt N) : ℝ) ≤ 4 := by
  set k := Nat.sqrt N
  have hk_sq : k * k ≤ N := Nat.sqrt_le N
  have hk_le : k ≤ N := le_trans (Nat.le_mul_self k) hk_sq
  have hk_lt : k < N := Nat.sqrt_lt_self (by omega)
  have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk_le
  -- Show `(N.descFactorial k) / N^k ≥ 1/4`, via `∏_{j < k} (1 - j/N) ≥ 1 - ∑_{j < k} j/N`!
  -- Notice `∑_{j < k} j = k(k-1)/2 ≤ k^2/2 ≤ N/2`, so `1 - ∑ j/N ≥ 1/2 ≥ 1/4`!
  have hbernoulli : ∀ (m : ℕ) (a : Fin m → ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ 1) →
      1 - ∑ j : Fin m, a j ≤ ∏ j : Fin m, (1 - a j) := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro a ha
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
      have hih := ih (fun j => a j.castSucc) (fun j => ha j.castSucc)
      have ha_last := ha (Fin.last m)
      have hprod_nn : 0 ≤ ∏ j : Fin m, (1 - a j.castSucc) :=
        Finset.prod_nonneg fun j _ => by linarith [(ha j.castSucc).2]
      have hsum_nn : 0 ≤ ∑ j : Fin m, a j.castSucc :=
        Finset.sum_nonneg fun j _ => (ha j.castSucc).1
      nlinarith
  have hdesc_eq : (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k =
      ∏ j : Fin k, (1 - (j.val : ℝ) / (N : ℝ)) := by
    have hNne : (N : ℝ) ≠ 0 := by positivity
    have hprod : (Nat.descFactorial N k : ℝ) = ∏ j : Fin k, ((N : ℝ) - (j.val : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : j.val ≤ N := le_trans (le_of_lt j.isLt) hk_le
      exact Nat.cast_sub hj
    have hpowN : (N : ℝ) ^ k = ∏ _j : Fin k, (N : ℝ) := by simp
    rw [hprod, hpowN, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => by field_simp
  have hsum_j : ∑ j : Fin k, (j.val : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [← Finset.sum_div]
    have hsum_nat : 2 * ∑ j : Fin k, j.val = k * (k - 1) := by
      have h := Finset.sum_range_id_mul_two k
      have h2 : ∑ j : Fin k, j.val = ∑ i ∈ Finset.range k, i := Fin.sum_univ_eq_sum_range id k
      rw [h2]; linarith
    have hle_nat : 2 * ∑ j : Fin k, j.val ≤ N := by
      rw [hsum_nat]
      exact le_trans (Nat.mul_le_mul_left k (Nat.sub_le k 1)) hk_sq
    have hle_r : 2 * ∑ j : Fin k, (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_nat
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_iff₀ hNpos]; linarith
  have hge_half : (1 / 2 : ℝ) ≤ (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k := by
    rw [hdesc_eq]
    have hb := hbernoulli k (fun j => (j.val : ℝ) / (N : ℝ)) fun j => by
      constructor
      · positivity
      · have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_of_lt j.isLt) hk_le
        exact (div_le_one (by positivity)).mpr hj
    linarith
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hdesc_pos]
  have h1 : (N : ℝ) ^ k ≤ 2 * (Nat.descFactorial N k : ℝ) := by
    have := (le_div_iff₀ hNpow_pos).mp hge_half
    linarith
  linarith

/-- Average over `(S, r)` of `g (untestedIndex S r)` equals the uniform average `(∑ i, g i) / N`. -/
theorem avg_untestedIndex {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ) :
    (∑ sr : TestSubset N × UntestedIdx N, g (untestedIndex sr.1 sr.2)) /
      (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) =
    (∑ i : Fin N, g i) / (N : ℝ) := by
  have hk_lt : Nat.sqrt N < N := sqrt_lt_of_two_le hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
    exact_mod_cast card_testSubset_prod_pos N hN
  -- Each `i : Fin N` appears as `untestedIndex S r` for the same number `C` of pairs `(S, r)`!
  -- Specifically, `C = Nat.choose (N - 1) (Nat.sqrt N)` because `i ∉ S` iff `S ⊆ {i}ᶜ`.
  have hcount : ∀ i : Fin N,
      ((Finset.univ : Finset (TestSubset N × UntestedIdx N)).filter
        (fun sr => untestedIndex sr.1 sr.2 = i)).card =
      Nat.choose (N - 1) (Nat.sqrt N) := by
    intro i
    let e : { sr : TestSubset N × UntestedIdx N // untestedIndex sr.1 sr.2 = i } ≃
        { S : Finset (Fin N) // S ∈ Finset.powersetCard (Nat.sqrt N) (Finset.univ.erase i) } :=
      { toFun := fun ⟨⟨S, r⟩, hr⟩ =>
          ⟨S.1, Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_erase.mpr
            ⟨fun hxi => untestedIndex_notMem S r (hr.trans hxi.symm ▸ hx), Finset.mem_univ x⟩, S.2⟩⟩
        invFun := fun ⟨S, hS⟩ =>
          have hmem : S ⊆ Finset.univ.erase i ∧ S.card = Nat.sqrt N :=
            Finset.mem_powersetCard.mp hS
          have hni : i ∉ S := fun hi => (Finset.mem_erase.mp (hmem.1 hi)).1 rfl
          let S' : TestSubset N := ⟨S, hmem.2⟩
          let r : UntestedIdx N := (S'.1ᶜ.orderIsoOfFin (card_compl_testSubset S')).symm
            ⟨i, Finset.mem_compl.mpr hni⟩
          ⟨(S', r), congrArg Subtype.val
            ((S'.1ᶜ.orderIsoOfFin (card_compl_testSubset S')).apply_symm_apply _)⟩
        left_inv := fun ⟨⟨S, r⟩, hr⟩ => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply (untestedIndex S).injective
            dsimp only [untestedIndex_eq]
            have h1 := congrArg Subtype.val
              ((S.1ᶜ.orderIsoOfFin (card_compl_testSubset S)).apply_symm_apply
                ⟨i, Finset.mem_compl.mpr (fun hi => untestedIndex_notMem S r (hr ▸ hi))⟩)
            exact h1.trans hr.symm
        right_inv := fun ⟨S, hS⟩ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hsum_eq : ∀ h : Fin N → ℝ,
      ∑ sr : TestSubset N × UntestedIdx N, h (untestedIndex sr.1 sr.2) =
      (Nat.choose (N - 1) (Nat.sqrt N) : ℝ) * ∑ i : Fin N, h i := by
    intro h
    rw [Finset.mul_sum]
    have hpart : ∑ sr : TestSubset N × UntestedIdx N, h (untestedIndex sr.1 sr.2) =
        ∑ i : Fin N, ∑ sr ∈ Finset.univ.filter (fun sr : TestSubset N × UntestedIdx N =>
          untestedIndex sr.1 sr.2 = i), h (untestedIndex sr.1 sr.2) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext sr; simp
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun sr h1 h2 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
    rw [hpart]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcon : ∑ sr ∈ Finset.univ.filter (fun sr : TestSubset N × UntestedIdx N =>
          untestedIndex sr.1 sr.2 = i), h (untestedIndex sr.1 sr.2) =
        ∑ _sr ∈ Finset.univ.filter (fun sr : TestSubset N × UntestedIdx N =>
          untestedIndex sr.1 sr.2 = i), h i :=
      Finset.sum_congr rfl fun sr hsr => by simp [(Finset.mem_filter.mp hsr).2]
    rw [hcon, Finset.sum_const, hcount i, nsmul_eq_mul]
  have hcard_eq : (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) =
      (Nat.choose (N - 1) (Nat.sqrt N) : ℝ) * (N : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    exact h1
  rw [hsum_eq g, hcard_eq]
  have hcne : (Nat.choose (N - 1) (Nat.sqrt N) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Nat.choose_pos (by omega))
  field_simp


end Papers.arxiv_2507_04015
