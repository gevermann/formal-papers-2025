module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.BernoulliExpansion

/-!
# Generalized Bernoulli Matrix Factorization (Proposition 3)

This module formalizes equation `(3.23)`, the generalized Bernoulli matrix
$\widetilde{B}^{(r)}$, the sine/cosine root matrices $S$ and $C$, Proposition 3 (`\label{p3}`)
factoring $\mathrm{Ct}^{(r)} = S \cdot (\widetilde{B}^{(r)})^T$ (odd $r$) and
$C \cdot (\widetilde{B}^{(r)})^T$ (even $r$), and invertibility of $\widetilde{B}^{(r)}$.

## Main declarations

* `Papers.«arxiv-2503.01349».bernoulliMatrix`, `Papers.«arxiv-2503.01349».sinRootMatrix`,
  `Papers.«arxiv-2503.01349».cosRootMatrix`: matrices $\widetilde{B}^{(r)}$, $S$, and $C$.
* `Papers.«arxiv-2503.01349».cotangentNum_eq_sum_sinRoot`,
  `Papers.«arxiv-2503.01349».cotangentNum_eq_sum_cosRoot`: equation `(3.23)`.
* `Papers.«arxiv-2503.01349».cotangentMatrix_eq_sinRootMatrix_mul_transpose`,
  `Papers.«arxiv-2503.01349».cotangentMatrix_eq_cosRootMatrix_mul_transpose`: Proposition 3 (`p3`).
* `Papers.«arxiv-2503.01349».invBernoulliMatrix`,
  `Papers.«arxiv-2503.01349».isUnit_bernoulliMatrix`,
  `Papers.«arxiv-2503.01349».invBernoulliMatrix_col_eq_of_mulVec`: inverse generalized Bernoulli
  matrix $\widehat{B}^{(r)}$ and column recovery from matrix-vector products.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`):
  - Eq. `(3.23)`: `cotangentNum_eq_sum_sinRoot`, `cotangentNum_eq_sum_cosRoot`.
  - Proposition 3 (`\label{p3}`): `bernoulliMatrix`, `sinRootMatrix`, `cosRootMatrix`,
    `cotangentMatrix_eq_sinRootMatrix_mul_transpose`,
    `cotangentMatrix_eq_cosRootMatrix_mul_transpose`.
  - Invertibility of $\widetilde{B}^{(r)}$: `invBernoulliMatrix`, `isUnit_bernoulliMatrix`.
-/

@[expose] public section

open Complex Filter Finset IntermediateField Matrix
open scoped Topology ArithmeticFunction.Moebius Cyclotomic Real

namespace Papers.arxiv_2503_01349

/-! ### Generalized Bernoulli Matrix $\widetilde{B}^{(r)}$ and Proposition 3 -/

/-- The generalized Bernoulli matrix
$\widetilde{B}^{(r)} = (\widetilde{B}_{j k^*}^{(r)})_{j, k \in \mathcal{R}}$. -/
noncomputable def bernoulliMatrix (n r : ℕ) : Matrix (halfResidues n) (halfResidues n) ℚ :=
  Matrix.of fun j k ↦ bernoulliTildeCoeff n r (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `bernoulliMatrix`. -/
theorem bernoulliMatrix_def (n r : ℕ) :
    bernoulliMatrix n r =
      Matrix.of fun j k ↦
        bernoulliTildeCoeff n r (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

/-- The sine root-of-unity matrix $S = (s_{j k^*})_{j, k \in \mathcal{R}}$. -/
noncomputable def sinRootMatrix (n : ℕ) : Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ sinRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `sinRootMatrix`. -/
theorem sinRootMatrix_def (n : ℕ) :
    sinRootMatrix n =
      Matrix.of fun j k ↦ sinRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

/-- The cosine root-of-unity matrix $C = (c_{j k^*})_{j, k \in \mathcal{R}}$. -/
noncomputable def cosRootMatrix (n : ℕ) : Matrix (halfResidues n) (halfResidues n) ℂ :=
  Matrix.of fun j k ↦ cosRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ)))

/-- Definitional unfolding of `cosRootMatrix`. -/
theorem cosRootMatrix_def (n : ℕ) :
    cosRootMatrix n =
      Matrix.of fun j k ↦ cosRoot n (modRep n ((j.1 : ℤ) * (invMod n k.1 : ℤ))) := rfl

/-- Signed unit reduction onto `halfResidues n`: sends `v : (ZMod n)ˣ` to the unique
`m : halfResidues n` with `halfResiduesUnit n m = ± v`. -/
noncomputable def halfAbs {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : (ZMod n)ˣ) :
    halfResidues n :=
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let a := (v : ZMod n).val
  if hle : a ≤ n / 2 then
    ⟨a, mem_halfResidues_iff.mpr
      ⟨Nat.pos_of_ne_zero fun h0 ↦ Units.ne_zero v ((ZMod.val_eq_zero _).mp h0), hle,
        ZMod.val_coe_unit_coprime v⟩⟩
  else
    ⟨n - a, by
      have halt : a < n := ZMod.val_lt _
      have hacop : Nat.Coprime a n := ZMod.val_coe_unit_coprime v
      have h2a : 2 * a ≠ n := fun h2 ↦ by
        have hgcd : a.gcd n = a := Nat.gcd_eq_left ⟨2, by omega⟩
        rw [hacop.gcd_eq_one] at hgcd; omega
      have hcop_sub : Nat.Coprime (n - a) n := by
        rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub halt.le, ZMod.natCast_self, zero_sub]
        exact ((ZMod.isUnit_iff_coprime a n).mpr hacop).neg
      exact mem_halfResidues_iff.mpr ⟨by omega, by omega, hcop_sub⟩⟩

/-- `halfResiduesUnit n (halfAbs hn v)` agrees with `±v`. -/
theorem halfAbs_unit_pm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : (ZMod n)ˣ) :
    halfResiduesUnit n (halfAbs hn v) = v ∨ halfResiduesUnit n (halfAbs hn v) = -v := by
  dsimp only [halfAbs]
  split_ifs with hle
  · left; ext; simp [val_halfResiduesUnit]
  · right; ext
    have halt := ZMod.val_lt (v : ZMod n)
    simp [val_halfResiduesUnit, Nat.cast_sub halt.le]

/-- Uniqueness of `halfAbs` up to sign. -/
theorem halfAbs_eq_of_pm {n : ℕ} [NeZero n] (hn : 3 ≤ n) (m : halfResidues n)
    {v : (ZMod n)ˣ} (hpm : halfResiduesUnit n m = v ∨ halfResiduesUnit n m = -v) :
    halfAbs hn v = m := by
  rcases halfAbs_unit_pm hn v with h1 | h1 <;> rcases hpm with h2 | h2
  · exact Subtype.ext (by
      have := congrArg (fun x : (ZMod n)ˣ ↦ (x : ZMod n).val) (h1.trans h2.symm)
      simpa [val_halfResiduesUnit, ZMod.val_natCast_of_lt
        (pos_and_lt_of_mem_halfResidues hn _).2] using this)
  · exfalso
    have hv_eq : halfResiduesUnit n (halfAbs hn v) = -halfResiduesUnit n m := by
      rw [h1, h2, neg_neg]
    have hval := congrArg Units.val hv_eq
    simp only [val_halfResiduesUnit, Units.val_neg] at hval
    have hdvd : n ∣ (halfAbs hn v).1 + m.1 :=
      (ZMod.natCast_eq_zero_iff _ n).mp (by
        have : (((halfAbs hn v).1 : ZMod n) + (m.1 : ZMod n)) = 0 := by rw [hval, neg_add_cancel]
        simpa using this)
    have := two_mul_lt_of_mem_halfResidues hn (halfAbs hn v).2
    have := two_mul_lt_of_mem_halfResidues hn m.2
    have := (pos_and_lt_of_mem_halfResidues hn m.2).1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · exfalso
    have hv_eq : halfResiduesUnit n (halfAbs hn v) = -halfResiduesUnit n m := by
      rw [h1, h2]
    have hval := congrArg Units.val hv_eq
    simp only [val_halfResiduesUnit, Units.val_neg] at hval
    have hdvd : n ∣ (halfAbs hn v).1 + m.1 :=
      (ZMod.natCast_eq_zero_iff _ n).mp (by
        have : (((halfAbs hn v).1 : ZMod n) + (m.1 : ZMod n)) = 0 := by rw [hval, neg_add_cancel]
        simpa using this)
    have := two_mul_lt_of_mem_halfResidues hn (halfAbs hn v).2
    have := two_mul_lt_of_mem_halfResidues hn m.2
    have := (pos_and_lt_of_mem_halfResidues hn m.2).1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · exact Subtype.ext (by
      have := congrArg (fun x : (ZMod n)ˣ ↦ (x : ZMod n).val) (h1.trans h2.symm)
      simpa [val_halfResiduesUnit, ZMod.val_natCast_of_lt
        (pos_and_lt_of_mem_halfResidues hn _).2] using this)

/-- Multiplication permutation equivalence on `halfResidues n`. -/
noncomputable def halfMulEquiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : (ZMod n)ˣ) :
    halfResidues n ≃ halfResidues n where
  toFun l := halfAbs hn (u * halfResiduesUnit n l)
  invFun m := halfAbs hn (u⁻¹ * halfResiduesUnit n m)
  left_inv l := halfAbs_eq_of_pm hn l (by
    rcases halfAbs_unit_pm hn (u * halfResiduesUnit n l) with h | h
    · left; rw [h, inv_mul_cancel_left]
    · right; rw [h, mul_neg, inv_mul_cancel_left, neg_neg])
  right_inv m := halfAbs_eq_of_pm hn m (by
    rcases halfAbs_unit_pm hn (u⁻¹ * halfResiduesUnit n m) with h | h
    · left; rw [h, mul_inv_cancel_left]
    · right; rw [h, mul_neg, mul_inv_cancel_left, neg_neg])

/-- Reciprocal multiplication involution on `halfResidues n`. -/
noncomputable def halfMulInvEquiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : (ZMod n)ˣ) :
    halfResidues n ≃ halfResidues n where
  toFun m := halfAbs hn (u * (halfResiduesUnit n m)⁻¹)
  invFun l := halfAbs hn (u * (halfResiduesUnit n l)⁻¹)
  left_inv m := halfAbs_eq_of_pm hn m (by
    rcases halfAbs_unit_pm hn (u * (halfResiduesUnit n m)⁻¹) with h | h
    · left; rw [h, mul_inv, inv_inv, mul_inv_cancel_left]
    · right; rw [h, inv_neg, mul_neg, neg_neg, mul_inv, inv_inv, mul_inv_cancel_left])
  right_inv l := halfAbs_eq_of_pm hn l (by
    rcases halfAbs_unit_pm hn (u * (halfResiduesUnit n l)⁻¹) with h | h
    · left; rw [h, mul_inv, inv_inv, mul_inv_cancel_left]
    · right; rw [h, inv_neg, mul_neg, neg_neg, mul_inv, inv_inv, mul_inv_cancel_left])

/-- Canonical representative of a unit in `ZMod n` when `2 ≤ n`. -/
theorem modRep_unit_eq_val {n : ℕ} (hn2 : 2 ≤ n) (a : ℤ) (v : (ZMod n)ˣ)
    (hcast : (a : ZMod n) = (v : ZMod n)) :
    modRep n a = (v : ZMod n).val := by
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  rw [modRep_def, ite_eq_right (by rw [hcast]; exact Units.ne_zero v), hcast]

/-- Canonical representative of a negated half-residue unit. -/
theorem modRep_neg_unit_eq_sub_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : ℤ)
    (m : halfResidues n) (hcast : (a : ZMod n) = ((-halfResiduesUnit n m : (ZMod n)ˣ) : ZMod n)) :
    modRep n a = n - m.1 := by
  have hm_lt := (pos_and_lt_of_mem_halfResidues hn m.2).2
  have hm0 : (m.1 : ZMod n) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (pos_and_lt_of_mem_halfResidues hn m.2).1
      ((ZMod.natCast_eq_zero_iff _ n).mp h0)
    omega
  rw [modRep_unit_eq_val (by omega) a (-halfResiduesUnit n m) hcast, Units.val_neg,
    val_halfResiduesUnit, ZMod.neg_val, ite_eq_right hm0, ZMod.val_natCast_of_lt hm_lt]

/-- Canonical representative of a half-residue unit equals its underlying integer. -/
theorem modRep_unit_eq_self {n : ℕ} (hn : 3 ≤ n) (a : ℤ) (m : halfResidues n)
    (hcast : (a : ZMod n) = ((halfResiduesUnit n m : (ZMod n)ˣ) : ZMod n)) :
    modRep n a = m.1 := by
  rw [modRep_unit_eq_val (by omega) a (halfResiduesUnit n m) hcast, val_halfResiduesUnit,
    ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hn m.2).2]

/-- For square-free $n \ge 3$, odd $r$, and $\gcd(k, n) = 1$,
$\mathrm{ct}_k^{(r)} = \sum_{j \in \mathcal{R}} \widetilde{B}_{j k^*}^{(r)} s_j$. -/
theorem cotangentNum_eq_sum_sinRoot {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) (hodd : Odd r)
    {k : ℤ} (hk : IsCoprime k n) :
    cotangentNum n r k =
      ∑ j ∈ halfResidues n,
        (bernoulliTildeCoeff n r (modRep n ((j : ℤ) * (invMod n k : ℤ))) : ℂ) *
          sinRoot n (j : ℤ) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hr : 1 ≤ r := hodd.pos
  have h1_mem : (⟨cotangentNum n r 1, cotangentNum_mem_cycField hn hr
      (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ : cycField n) =
      ∑ j : halfResidues n, algebraMap ℚ (cycField n) (bernoulliTildeCoeff n r j.1) *
        ⟨sinRoot n (j.1 : ℤ), sinRoot_mem_cycField n (j.1 : ℤ)⟩ := by
    apply Subtype.ext
    change cotangentNum n r 1 =
      ((∑ j : halfResidues n, algebraMap ℚ (cycField n) (bernoulliTildeCoeff n r j.1) *
        ⟨sinRoot n (j.1 : ℤ), sinRoot_mem_cycField n (j.1 : ℤ)⟩ : cycField n) : ℂ)
    have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hq]
    rw [Finset.sum_coe_sort (halfResidues n)
      (fun j ↦ (bernoulliTildeCoeff n r j : ℂ) * sinRoot n (j : ℤ))]
    exact cotangentNum_one_eq_sum_sinRoot hn hsq hodd
  have hgal := congrArg (fun x : cycField n ↦ (galAut n hk x : ℂ)) h1_mem
  have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
  rw [galAut_cotangentNum hn hr hk (not_dvd_of_isCoprime hn isCoprime_one_left), mul_one] at hgal
  simp only [map_sum, IntermediateField.coe_sum, map_mul, IntermediateField.coe_mul,
    AlgEquiv.commutes, hq, galAut_sinRoot] at hgal
  rw [hgal, ← Finset.sum_coe_sort (halfResidues n)
    (fun j ↦ (bernoulliTildeCoeff n r (modRep n ((j : ℤ) * (invMod n k : ℤ))) : ℂ) *
      sinRoot n (j : ℤ))]
  let uk : (ZMod n)ˣ := unitOfIsCoprime n hk
  rw [← (halfMulEquiv hn uk⁻¹).sum_comp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  set m := halfMulEquiv hn uk⁻¹ l
  have hcast_l : (((l.1 : ℤ) * (invMod n k : ℤ) : ℤ) : ZMod n) =
      ((uk⁻¹ * halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n) := by
    simp [uk, natCast_invMod_zmod, val_halfResiduesUnit, ← ZMod.inv_coe_unit, mul_comm]
  rcases halfAbs_unit_pm hn (uk⁻¹ * halfResiduesUnit n l) with hplus | hminus
  · have hmod_s : k * (m.1 : ℤ) ≡ (l.1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hv := congrArg Units.val (show uk * halfResiduesUnit n m = halfResiduesUnit n l by
        change uk * halfResiduesUnit n (halfAbs hn (uk⁻¹ * halfResiduesUnit n l)) = _
        rw [hplus, mul_inv_cancel_left])
      simpa [uk, val_halfResiduesUnit] using hv
    rw [modRep_unit_eq_self hn _ m (hcast_l.trans (congrArg Units.val hplus.symm)),
      sinRoot_congr hn0 hmod_s]
  · have hmlt : m.1 < n := (pos_and_lt_of_mem_halfResidues hn m.2).2
    have hrepm : modRep n ((l.1 : ℤ) * (invMod n k : ℤ)) = n - m.1 :=
      modRep_neg_unit_eq_sub_val hn _ m (hcast_l.trans (congrArg Units.val
        (show uk⁻¹ * halfResiduesUnit n l = -halfResiduesUnit n m from by
          change _ = -halfResiduesUnit n (halfAbs hn (uk⁻¹ * halfResiduesUnit n l))
          rw [hminus, neg_neg])))
    have hmod_s : k * (m.1 : ℤ) ≡ -(l.1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hv := congrArg Units.val (show uk * halfResiduesUnit n m = -halfResiduesUnit n l by
        change uk * halfResiduesUnit n (halfAbs hn (uk⁻¹ * halfResiduesUnit n l)) = _
        rw [hminus, mul_neg, mul_inv_cancel_left])
      simpa [uk, val_halfResiduesUnit] using hv
    rw [hrepm, bernoulliTildeCoeff_sub hn (by omega), hodd.neg_one_pow,
      sinRoot_congr hn0 hmod_s, sinRoot_neg]
    push_cast; ring

/-- For square-free $n \ge 3$, even $r \ge 2$, and $\gcd(k, n) = 1$,
$\mathrm{ct}_k^{(r)} = \sum_{j \in \mathcal{R}} \widetilde{B}_{j k^*}^{(r)} c_j$. -/
theorem cotangentNum_eq_sum_cosRoot {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) (hr : 1 ≤ r)
    (heven : Even r) {k : ℤ} (hk : IsCoprime k n) :
    cotangentNum n r k =
      ∑ j ∈ halfResidues n,
        (bernoulliTildeCoeff n r (modRep n ((j : ℤ) * (invMod n k : ℤ))) : ℂ) *
          cosRoot n (j : ℤ) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have h1_mem : (⟨cotangentNum n r 1, cotangentNum_mem_cycField hn hr
      (not_dvd_of_isCoprime hn isCoprime_one_left)⟩ : cycField n) =
      ∑ j : halfResidues n, algebraMap ℚ (cycField n) (bernoulliTildeCoeff n r j.1) *
        ⟨cosRoot n (j.1 : ℤ), cosRoot_mem_cycField n (j.1 : ℤ)⟩ := by
    apply Subtype.ext
    change cotangentNum n r 1 =
      ((∑ j : halfResidues n, algebraMap ℚ (cycField n) (bernoulliTildeCoeff n r j.1) *
        ⟨cosRoot n (j.1 : ℤ), cosRoot_mem_cycField n (j.1 : ℤ)⟩ : cycField n) : ℂ)
    have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hq]
    rw [Finset.sum_coe_sort (halfResidues n)
      (fun j ↦ (bernoulliTildeCoeff n r j : ℂ) * cosRoot n (j : ℤ))]
    exact cotangentNum_one_eq_sum_cosRoot hn hsq hr heven
  have hgal := congrArg (fun x : cycField n ↦ (galAut n hk x : ℂ)) h1_mem
  have hq (q : ℚ) : ((algebraMap ℚ (cycField n) q : cycField n) : ℂ) = (q : ℂ) := rfl
  rw [galAut_cotangentNum hn hr hk (not_dvd_of_isCoprime hn isCoprime_one_left), mul_one] at hgal
  simp only [map_sum, IntermediateField.coe_sum, map_mul, IntermediateField.coe_mul,
    AlgEquiv.commutes, hq, galAut_cosRoot] at hgal
  rw [hgal, ← Finset.sum_coe_sort (halfResidues n)
    (fun j ↦ (bernoulliTildeCoeff n r (modRep n ((j : ℤ) * (invMod n k : ℤ))) : ℂ) *
      cosRoot n (j : ℤ))]
  let uk : (ZMod n)ˣ := unitOfIsCoprime n hk
  rw [← (halfMulEquiv hn uk⁻¹).sum_comp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  set m := halfMulEquiv hn uk⁻¹ l
  have hcast_l : (((l.1 : ℤ) * (invMod n k : ℤ) : ℤ) : ZMod n) =
      ((uk⁻¹ * halfResiduesUnit n l : (ZMod n)ˣ) : ZMod n) := by
    simp [uk, natCast_invMod_zmod, val_halfResiduesUnit, ← ZMod.inv_coe_unit, mul_comm]
  rcases halfAbs_unit_pm hn (uk⁻¹ * halfResiduesUnit n l) with hplus | hminus
  · have hmod_c : k * (m.1 : ℤ) ≡ (l.1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hv := congrArg Units.val (show uk * halfResiduesUnit n m = halfResiduesUnit n l by
        change uk * halfResiduesUnit n (halfAbs hn (uk⁻¹ * halfResiduesUnit n l)) = _
        rw [hplus, mul_inv_cancel_left])
      simpa [uk, val_halfResiduesUnit] using hv
    rw [modRep_unit_eq_self hn _ m (hcast_l.trans (congrArg Units.val hplus.symm)),
      cosRoot_congr hn0 hmod_c]
  · have hmlt : m.1 < n := (pos_and_lt_of_mem_halfResidues hn m.2).2
    have hrepm : modRep n ((l.1 : ℤ) * (invMod n k : ℤ)) = n - m.1 :=
      modRep_neg_unit_eq_sub_val hn _ m (hcast_l.trans (congrArg Units.val
        (show uk⁻¹ * halfResiduesUnit n l = -halfResiduesUnit n m from by
          change _ = -halfResiduesUnit n (halfAbs hn (uk⁻¹ * halfResiduesUnit n l))
          rw [hminus, neg_neg])))
    have hmod_c : k * (m.1 : ℤ) ≡ -(l.1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hv := congrArg Units.val (show uk * halfResiduesUnit n m = -halfResiduesUnit n l by
        change uk * halfResiduesUnit n (halfAbs hn (uk⁻¹ * halfResiduesUnit n l)) = _
        rw [hminus, mul_neg, mul_inv_cancel_left])
      simpa [uk, val_halfResiduesUnit] using hv
    rw [hrepm, bernoulliTildeCoeff_sub hn (by omega), heven.neg_one_pow,
      cosRoot_congr hn0 hmod_c, cosRoot_neg]
    push_cast; ring

/-- For square-free $n \ge 3$ and odd $r$,
$\mathrm{Ct}^{(r)} = S \cdot (\widetilde{B}^{(r)})^T$. -/
theorem cotangentMatrix_eq_sinRootMatrix_mul_transpose {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hodd : Odd r) :
    cotangentMatrix n r =
      sinRootMatrix n * ((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hn0 : 0 < n := by omega
  have hr : 1 ≤ r := hodd.pos
  ext j k
  rw [cotangentMatrix_apply hn hr j k, Matrix.mul_apply]
  have hcop_k : IsCoprime (k.1 : ℤ) n := (mem_halfResidues_iff.mp k.2).2.2.isCoprime
  have hcop_jk : IsCoprime ((j.1 : ℤ) * (invMod n k.1 : ℤ)) n :=
    (mem_halfResidues_iff.mp j.2).2.2.isCoprime.mul_left
      (isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_k))
  rw [cotangentNum_eq_sum_sinRoot hn hsq hodd hcop_jk, ← Finset.sum_coe_sort (halfResidues n)]
  let uj : (ZMod n)ˣ := halfResiduesUnit n j
  let uk : (ZMod n)ˣ := halfResiduesUnit n k
  conv_rhs => rw [← (halfMulInvEquiv hn uj).sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set l := halfMulInvEquiv hn uj m
  simp only [sinRootMatrix_def, bernoulliMatrix_def, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.of_apply, eq_ratCast]
  have hcast_s : (((j.1 : ℤ) * (invMod n l.1 : ℤ) : ℤ) : ZMod n) =
      ((uj * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    simp [uj, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
  have hcast_b1 : (((k.1 : ℤ) * (invMod n l.1 : ℤ) : ℤ) : ZMod n) =
      ((uk * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    simp [uk, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
  have hcast_b2 : (((m.1 : ℤ) * (invMod n ((j.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ) : ℤ) : ZMod n) =
      ((halfResiduesUnit n m * (uj * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    simp only [Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod]
    rw [← val_halfResiduesUnit n m, ← val_halfResiduesUnit n j, ← val_halfResiduesUnit n k,
      ZMod.inv_coe_unit uk, ← Units.val_mul, ZMod.inv_coe_unit (uj * uk⁻¹), ← Units.val_mul]
  rcases halfAbs_unit_pm hn (uj * (halfResiduesUnit n m)⁻¹) with hplus | hminus
  · have hl_eq : halfResiduesUnit n l = uj * (halfResiduesUnit n m)⁻¹ := hplus
    have hu_eq : uj * (halfResiduesUnit n l)⁻¹ = halfResiduesUnit n m := by
      rw [hl_eq, mul_inv, inv_inv, mul_inv_cancel_left]
    have hb_unit : uk * (halfResiduesUnit n l)⁻¹ = halfResiduesUnit n m * (uj * uk⁻¹)⁻¹ := by
      rw [hl_eq, mul_inv, inv_inv, mul_inv, inv_inv]
      ac_rfl
    rw [modRep_unit_eq_self hn _ m (hcast_s.trans (congrArg Units.val hu_eq)),
      modRep_unit_eq_val (by omega) _ _ (hcast_b1.trans (congrArg Units.val hb_unit)),
      modRep_unit_eq_val (by omega) _ _ hcast_b2, mul_comm]
  · have hl_eq : halfResiduesUnit n l = -(uj * (halfResiduesUnit n m)⁻¹) := hminus
    have hu_eq : uj * (halfResiduesUnit n l)⁻¹ = -halfResiduesUnit n m := by
      rw [hl_eq, inv_neg, mul_neg, mul_inv, inv_inv, mul_inv_cancel_left]
    have hb_unit : uk * (halfResiduesUnit n l)⁻¹ = -(halfResiduesUnit n m * (uj * uk⁻¹)⁻¹) := by
      rw [hl_eq, inv_neg, mul_neg, mul_inv, inv_inv, mul_inv, inv_inv]
      congr 1; ac_rfl
    let b := modRep n ((m.1 : ℤ) * (invMod n ((j.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ))
    have hb_val : b = ((halfResiduesUnit n m * (uj * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val :=
      modRep_unit_eq_val (by omega) _ _ hcast_b2
    have hblt : b < n := by rw [hb_val]; exact ZMod.val_lt _
    have hrep_neg : modRep n ((k.1 : ℤ) * (invMod n l.1 : ℤ)) = n - b := by
      rw [modRep_unit_eq_val (by omega) _ _ (hcast_b1.trans (congrArg Units.val hb_unit)), hb_val,
        Units.val_neg, ZMod.neg_val, ite_eq_right (Units.ne_zero _)]
    have hm_lt : m.1 < n := (pos_and_lt_of_mem_halfResidues hn m.2).2
    have hsin_sub : sinRoot n ((n - m.1 : ℕ) : ℤ) = -sinRoot n (m.1 : ℤ) := by
      rw [← sinRoot_neg]
      exact sinRoot_congr hn0
        (Int.modEq_iff_dvd.mpr ⟨-1, by rw [Nat.cast_sub hm_lt.le]; ring⟩)
    rw [modRep_neg_unit_eq_sub_val hn _ m (hcast_s.trans (congrArg Units.val hu_eq)),
      hsin_sub, hrep_neg, bernoulliTildeCoeff_sub hn (by omega), hodd.neg_one_pow]
    push_cast; ring

/-- For square-free $n \ge 3$ and even $r \ge 2$,
$\mathrm{Ct}^{(r)} = C \cdot (\widetilde{B}^{(r)})^T$. -/
theorem cotangentMatrix_eq_cosRootMatrix_mul_transpose {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) (heven : Even r) :
    cotangentMatrix n r =
      cosRootMatrix n * ((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hn0 : 0 < n := by omega
  ext j k
  rw [cotangentMatrix_apply hn hr j k, Matrix.mul_apply]
  have hcop_k : IsCoprime (k.1 : ℤ) n := (mem_halfResidues_iff.mp k.2).2.2.isCoprime
  have hcop_jk : IsCoprime ((j.1 : ℤ) * (invMod n k.1 : ℤ)) n :=
    (mem_halfResidues_iff.mp j.2).2.2.isCoprime.mul_left
      (isCoprime_of_mul_modEq_one (mul_invMod_modEq hcop_k))
  rw [cotangentNum_eq_sum_cosRoot hn hsq hr heven hcop_jk, ← Finset.sum_coe_sort (halfResidues n)]
  let uj : (ZMod n)ˣ := halfResiduesUnit n j
  let uk : (ZMod n)ˣ := halfResiduesUnit n k
  conv_rhs => rw [← (halfMulInvEquiv hn uj).sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set l := halfMulInvEquiv hn uj m
  simp only [cosRootMatrix_def, bernoulliMatrix_def, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.of_apply, eq_ratCast]
  have hcast_c : (((j.1 : ℤ) * (invMod n l.1 : ℤ) : ℤ) : ZMod n) =
      ((uj * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    simp [uj, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
  have hcast_b1 : (((k.1 : ℤ) * (invMod n l.1 : ℤ) : ℤ) : ZMod n) =
      ((uk * (halfResiduesUnit n l)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    simp [uk, val_halfResiduesUnit, natCast_invMod_zmod, ← ZMod.inv_coe_unit]
  have hcast_b2 : (((m.1 : ℤ) * (invMod n ((j.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ) : ℤ) : ZMod n) =
      ((halfResiduesUnit n m * (uj * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    simp only [Int.cast_mul, Int.cast_natCast, natCast_invMod_zmod]
    rw [← val_halfResiduesUnit n m, ← val_halfResiduesUnit n j, ← val_halfResiduesUnit n k,
      ZMod.inv_coe_unit uk, ← Units.val_mul, ZMod.inv_coe_unit (uj * uk⁻¹), ← Units.val_mul]
  rcases halfAbs_unit_pm hn (uj * (halfResiduesUnit n m)⁻¹) with hplus | hminus
  · have hl_eq : halfResiduesUnit n l = uj * (halfResiduesUnit n m)⁻¹ := hplus
    have hu_eq : uj * (halfResiduesUnit n l)⁻¹ = halfResiduesUnit n m := by
      rw [hl_eq, mul_inv, inv_inv, mul_inv_cancel_left]
    have hb_unit : uk * (halfResiduesUnit n l)⁻¹ = halfResiduesUnit n m * (uj * uk⁻¹)⁻¹ := by
      rw [hl_eq, mul_inv, inv_inv, mul_inv, inv_inv]
      ac_rfl
    rw [modRep_unit_eq_self hn _ m (hcast_c.trans (congrArg Units.val hu_eq)),
      modRep_unit_eq_val (by omega) _ _ (hcast_b1.trans (congrArg Units.val hb_unit)),
      modRep_unit_eq_val (by omega) _ _ hcast_b2, mul_comm]
  · have hl_eq : halfResiduesUnit n l = -(uj * (halfResiduesUnit n m)⁻¹) := hminus
    have hu_eq : uj * (halfResiduesUnit n l)⁻¹ = -halfResiduesUnit n m := by
      rw [hl_eq, inv_neg, mul_neg, mul_inv, inv_inv, mul_inv_cancel_left]
    have hb_unit : uk * (halfResiduesUnit n l)⁻¹ = -(halfResiduesUnit n m * (uj * uk⁻¹)⁻¹) := by
      rw [hl_eq, inv_neg, mul_neg, mul_inv, inv_inv, mul_inv, inv_inv]
      congr 1; ac_rfl
    let b := modRep n ((m.1 : ℤ) * (invMod n ((j.1 : ℤ) * (invMod n k.1 : ℤ)) : ℤ))
    have hb_val : b = ((halfResiduesUnit n m * (uj * uk⁻¹)⁻¹ : (ZMod n)ˣ) : ZMod n).val :=
      modRep_unit_eq_val (by omega) _ _ hcast_b2
    have hblt : b < n := by rw [hb_val]; exact ZMod.val_lt _
    have hrep_neg : modRep n ((k.1 : ℤ) * (invMod n l.1 : ℤ)) = n - b := by
      rw [modRep_unit_eq_val (by omega) _ _ (hcast_b1.trans (congrArg Units.val hb_unit)), hb_val,
        Units.val_neg, ZMod.neg_val, ite_eq_right (Units.ne_zero _)]
    have hm_lt : m.1 < n := (pos_and_lt_of_mem_halfResidues hn m.2).2
    have hcos_sub : cosRoot n ((n - m.1 : ℕ) : ℤ) = cosRoot n (m.1 : ℤ) := by
      conv_rhs => rw [← cosRoot_neg]
      exact cosRoot_congr hn0
        (Int.modEq_iff_dvd.mpr ⟨-1, by rw [Nat.cast_sub hm_lt.le]; ring⟩)
    rw [modRep_neg_unit_eq_sub_val hn _ m (hcast_c.trans (congrArg Units.val hu_eq)),
      hcos_sub, hrep_neg, bernoulliTildeCoeff_sub hn (by omega), heven.neg_one_pow]
    push_cast; ring

/-! ### Explicit Inverses $S^{-1}, C^{-1}$, Theorem 1, and Prime Specialization (`3.30`) -/

/-- The inverse generalized Bernoulli matrix $\widehat{B}^{(r)} = (\widetilde{B}^{(r)})^{-1}$. -/
noncomputable def invBernoulliMatrix (n r : ℕ) : Matrix (halfResidues n) (halfResidues n) ℚ :=
  (bernoulliMatrix n r)⁻¹

/-- Definitional unfolding of `invBernoulliMatrix`. -/
theorem invBernoulliMatrix_def (n r : ℕ) :
    invBernoulliMatrix n r = (bernoulliMatrix n r)⁻¹ := rfl

/-- Invertibility of `bernoulliMatrix n r` for square-free $n \ge 3$ and $r \ge 1$. -/
theorem isUnit_bernoulliMatrix {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) (hr : 1 ≤ r) :
    IsUnit (bernoulliMatrix n r) := by
  have hct_unit := isUnit_cotangentMatrix hn hr
  rw [Matrix.isUnit_iff_isUnit_det] at hct_unit ⊢
  have hdetC : (((bernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose).det ≠ 0 := by
    by_cases hodd : Odd r
    · have hfac := cotangentMatrix_eq_sinRootMatrix_mul_transpose hn hsq hodd
      rw [hfac, Matrix.det_mul] at hct_unit
      exact right_ne_zero_of_mul hct_unit.ne_zero
    · have hfac := cotangentMatrix_eq_cosRootMatrix_mul_transpose hn hsq hr
        (Nat.not_odd_iff_even.mp hodd)
      rw [hfac, Matrix.det_mul] at hct_unit
      exact right_ne_zero_of_mul hct_unit.ne_zero
  rw [Matrix.det_transpose] at hdetC
  change (RingHom.mapMatrix (algebraMap ℚ ℂ) (bernoulliMatrix n r)).det ≠ 0 at hdetC
  rw [← RingHom.map_det] at hdetC
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ hdetC (by rw [h0, map_zero])


/-- Column recovery for `invBernoulliMatrix` from a rational matrix-vector witness
`(bernoulliMatrix n r) *ᵥ v = Pi.single k 1`. -/
theorem invBernoulliMatrix_col_eq_of_mulVec {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) (k : halfResidues n) (v : halfResidues n → ℚ)
    (hv : (bernoulliMatrix n r) *ᵥ v = Pi.single k 1) (j : halfResidues n) :
    invBernoulliMatrix n r j k = v j := by
  have hdet : IsUnit (bernoulliMatrix n r).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bernoulliMatrix hn hsq hr)
  have hB : (bernoulliMatrix n r)⁻¹ * bernoulliMatrix n r = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hv' := congrArg ((bernoulliMatrix n r)⁻¹ *ᵥ ·) hv
  rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] at hv'
  simpa [Matrix.mulVec_single, mul_one, invBernoulliMatrix_def] using (congrFun hv' j).symm

end Papers.arxiv_2503_01349
