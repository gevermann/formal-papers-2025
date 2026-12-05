module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups
public import Papers.arxiv_2507_23171.DihedralCharacters
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsFamilies

/-!
# Twisted Dihedral Small Subgroups of $U(2)$

Formalizes the twisted dihedral family of small finite subgroups of $U(2)$ from Section 4.2.2
(Theorem 4.1) of José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of small finite
subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms:

* Generators `dihedralTwistedGenX`, `dihedralTwistedGenY`, `dihedralTwistedGenZ` and subgroup
  `smallDihedralTwistedU2 k r l ≤ U(2)` (`k ≥ 3`, `Odd l`).
* Explicit isomorphism `D_{2^k(2r+1)} × C_l ≃* smallDihedralTwistedU2 k r l` and order formula
  `2^k * (2r + 1) * l`.
* Smallness proof `isSmallU2_smallDihedralTwistedU2` for `gcd(l, 2r + 1) = 1`.
* Exact Goursat reconstruction `(C_{4m}, C_{2m}; BD_{2(2r+1)}, C_{2(2r+1)})` with
  `m = 2^{k-2} l` via `natCard_u2FromGoursat`.

## Main declarations
* `dihedralTwistedGenX`, `dihedralTwistedGenY`, `dihedralTwistedGenZ`, `smallDihedralTwistedU2`,
  `smallDihedralTwistedHom`, `smallDihedralTwistedU2_card_and_equiv`,
  `isSmallU2_smallDihedralTwistedU2`, `smallDihedralTwistedU2_eq_u2FromGoursat`.

## Source correspondence
* `sssec:sfsU2`, `thm:sfs`: twisted dihedral subgroup family $(C_{4m}, C_{2m}; BD_{2q}, C_{2q})$
  in $U(2)$.
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Quaternion
open Multiplicative (ofAdd toAdd)
open TauCeti (SU2)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

/-! ### 1. Generators, Homomorphism, Order, and Isomorphism -/

/-- Unitary generator `x = ζ_{2^k} • j` for `smallDihedralTwistedU2 k r l`. -/
noncomputable def dihedralTwistedGenX (k : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  u2CoverHom (circleGen (2 ^ k), Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ)

/-- Unitary generator `y = diag(ζ_{2r+1}, ζ_{2r+1}⁻¹)` for `smallDihedralTwistedU2 k r l`. -/
noncomputable def dihedralTwistedGenY (r : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  u2CoverHom (1, Quaternion.unitaryEquivSpecialUnitaryGroup
    (Quaternion.binaryDihedralUnitaryRotation (2 * r + 1) ^ 2))

/-- Central cyclic generator `z = ζ_l • I` for `smallDihedralTwistedU2 k r l`. -/
noncomputable def dihedralTwistedGenZ (l : ℕ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  u2CoverHom (circleGen l, 1)

/-- Twisted small dihedral subgroup `(C_{4m}, C_{2m}; BD_{2(2r+1)}, C_{2(2r+1)}) ≤ U(2)`
(`m = 2^{k-2} l`, `k ≥ 3`, `r ≥ 1`, `Odd l`, `gcd(l, 2r+1) = 1`). -/
noncomputable def smallDihedralTwistedU2 (k r l : ℕ) : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  Subgroup.closure {dihedralTwistedGenX k, dihedralTwistedGenY r, dihedralTwistedGenZ l}

theorem dihedralTwistedGenX_def (k : ℕ) :
    dihedralTwistedGenX k =
      u2CoverHom (circleGen (2 ^ k), Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) :=
  by rfl

theorem dihedralTwistedGenY_def (r : ℕ) :
    dihedralTwistedGenY r =
      u2CoverHom (1, Quaternion.unitaryEquivSpecialUnitaryGroup
        (Quaternion.binaryDihedralUnitaryRotation (2 * r + 1) ^ 2)) := by rfl

theorem dihedralTwistedGenZ_def (l : ℕ) :
    dihedralTwistedGenZ l = u2CoverHom (circleGen l, 1) := by rfl

theorem smallDihedralTwistedU2_def (k r l : ℕ) :
    smallDihedralTwistedU2 k r l =
      Subgroup.closure {dihedralTwistedGenX k, dihedralTwistedGenY r, dihedralTwistedGenZ l} :=
  by rfl

private lemma dihedralTwistedGenX_eq (k r : ℕ) (hk : 2 ≤ k) :
    dihedralTwistedGenX k = dihedralRhoUnitary k r hk 1 1 (dihedralX k r) := by
  apply Subtype.ext
  rw [dihedralTwistedGenX, coe_u2CoverHom, dihedralRho_x_matrix, dihedralRhoMatrixX_def,
    Quaternion.unitaryEquivSpecialUnitaryGroup_unitJ, TauCeti.SU2.coe_weylElement_inv,
    coe_circleGen_eq_zeta]
  simp

private lemma dihedralTwistedGenY_eq (k r : ℕ) (hk : 2 ≤ k) :
    dihedralTwistedGenY r = dihedralRhoUnitary k r hk 1 1 (dihedralY k r) := by
  apply Subtype.ext
  rw [dihedralTwistedGenY, coe_u2CoverHom, Circle.coe_one, one_smul, dihedralRho_y_matrix,
    dihedralRhoMatrixY_def, map_pow, SubmonoidClass.coe_pow,
    Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation,
    TauCeti.SU2.binaryDihedralRotation_def, TauCeti.SU2.coe_torusHom]
  have hcos : Complex.exp (Real.pi * Complex.I / (2 * (r : ℂ) + 1)) ^ 2 = zeta (2 * r + 1) := by
    rw [sq, ← Complex.exp_add, zeta_def]; push_cast; congr 1; ring
  have hcosi : Complex.exp (-(Real.pi * Complex.I / (2 * (r : ℂ) + 1))) ^ 2 =
      (zeta (2 * r + 1))⁻¹ := by rw [Complex.exp_neg, inv_pow, hcos]
  have h1 : (ZMod.toCircle (1 : ZMod (2 * (2 * r + 1))) : ℂ) =
      Complex.exp (Real.pi * Complex.I / (2 * (r : ℂ) + 1)) := by
    have hval := ZMod.toCircle_natCast (N := 2 * (2 * r + 1)) 1
    simp only [Nat.cast_one] at hval; rw [hval]; congr 1; push_cast
    have hne : (2 * (r : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * r + 1 ≠ 0)
    field_simp [hne]
  rw [show (TauCeti.SU2.torusMatrix (ZMod.toCircle (1 : ZMod (2 * (2 * r + 1)))) : Mat2) =
      Matrix.diagonal ![Complex.exp (Real.pi * Complex.I / (2 * (r : ℂ) + 1)),
        Complex.exp (-(Real.pi * Complex.I / (2 * (r : ℂ) + 1)))] by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
        TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one, h1,
        Complex.exp_neg]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_pow, hcos, hcosi]

/-- Canonical homomorphism `D_{2^k(2r+1)} × C_l →* smallDihedralTwistedU2 k r l`. -/
noncomputable def smallDihedralTwistedHom (k r l : ℕ) (hk : 3 ≤ k) [NeZero l] :
    DihedralPresented k r × Multiplicative (ZMod l) →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun p := dihedralRhoUnitary k r (by omega) 1 1 p.1 * u2CoverHom (circleGen l ^ p.2.toAdd.val, 1)
  map_one' := by simp
  map_mul' p q := by
    have hpow : circleGen l ^ (p.2.toAdd + q.2.toAdd).val =
        circleGen l ^ p.2.toAdd.val * circleGen l ^ q.2.toAdd.val := by
      have hmod (a : ℕ) : circleGen l ^ a = circleGen l ^ (a % l) := by
        conv_lhs => rw [← Nat.mod_add_div a l, pow_add, pow_mul, circleGen_pow_self,
          one_pow, mul_one]
      rw [← pow_add, hmod (p.2.toAdd.val + q.2.toAdd.val), ZMod.val_add, ← hmod]
    have hcomm (a : U2) (z : Circle) : a * u2CoverHom (z, 1) = u2CoverHom (z, 1) * a :=
      Subtype.ext (by simp [coe_u2CoverHom])
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, hpow,
      show (circleGen l ^ p.2.toAdd.val * circleGen l ^ q.2.toAdd.val, (1 : SU2)) =
        (circleGen l ^ p.2.toAdd.val, 1) * (circleGen l ^ q.2.toAdd.val, 1) by simp]
    calc (dihedralRhoUnitary k r (by omega) 1 1 p.1 * dihedralRhoUnitary k r (by omega) 1 1 q.1) *
          (u2CoverHom (circleGen l ^ p.2.toAdd.val, 1) *
            u2CoverHom (circleGen l ^ q.2.toAdd.val, 1))
        = dihedralRhoUnitary k r (by omega) 1 1 p.1 *
            (dihedralRhoUnitary k r (by omega) 1 1 q.1 *
              u2CoverHom (circleGen l ^ p.2.toAdd.val, 1)) *
            u2CoverHom (circleGen l ^ q.2.toAdd.val, 1) := by group
      _ = dihedralRhoUnitary k r (by omega) 1 1 p.1 *
            (u2CoverHom (circleGen l ^ p.2.toAdd.val, 1) *
              dihedralRhoUnitary k r (by omega) 1 1 q.1) *
            u2CoverHom (circleGen l ^ q.2.toAdd.val, 1) := by
          rw [hcomm (dihedralRhoUnitary k r (by omega) 1 1 q.1)]
      _ = _ := by group

theorem smallDihedralTwistedHom_apply (k r l : ℕ) (hk : 3 ≤ k) [NeZero l]
    (p : DihedralPresented k r × Multiplicative (ZMod l)) :
    smallDihedralTwistedHom k r l hk p =
      dihedralRhoUnitary k r (by omega) 1 1 p.1 * u2CoverHom (circleGen l ^ p.2.toAdd.val, 1) := by
  rfl

theorem range_smallDihedralTwistedHom (k r l : ℕ) (hk : 3 ≤ k) (hl : 1 < l) [NeZero l] :
    (smallDihedralTwistedHom k r l hk).range = smallDihedralTwistedU2 k r l := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨g, c⟩, rfl⟩
    have hgen : dihedralRhoUnitary k r (by omega) 1 1 g ∈ smallDihedralTwistedU2 k r l := by
      have hle : Subgroup.closure {dihedralX k r, dihedralY k r} ≤
          (smallDihedralTwistedU2 k r l).comap (dihedralRhoUnitary k r (by omega) 1 1) := by
        rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        refine ⟨?_, ?_⟩
        · rw [SetLike.mem_coe, Subgroup.mem_comap, ← dihedralTwistedGenX_eq k r (by omega)]
          exact Subgroup.subset_closure (by simp)
        · rw [SetLike.mem_coe, Subgroup.mem_comap, ← dihedralTwistedGenY_eq k r (by omega)]
          exact Subgroup.subset_closure (by simp)
      have htop : Subgroup.closure {dihedralX k r, dihedralY k r} = (⊤ : Subgroup _) := by
        rw [eq_top_iff]; intro x _; obtain ⟨⟨p, q⟩, rfl⟩ :=
          (dihedralNormalFormEquiv k r (by omega)).surjective x
        rw [dihedralNormalFormEquiv_apply]
        exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
          (pow_mem (Subgroup.subset_closure (by simp)) _)
      exact hle (htop ▸ Subgroup.mem_top g)
    have hzw : u2CoverHom (circleGen l ^ c.toAdd.val, 1) ∈ smallDihedralTwistedU2 k r l := by
      have hpow : u2CoverHom (circleGen l ^ c.toAdd.val, 1) =
          dihedralTwistedGenZ l ^ c.toAdd.val := by
        rw [dihedralTwistedGenZ, ← map_pow]; simp
      rw [hpow]; exact pow_mem (Subgroup.subset_closure (by simp)) _
    exact mul_mem hgen hzw
  · rw [smallDihedralTwistedU2, Subgroup.closure_le]
    rintro u (rfl | rfl | rfl)
    · exact ⟨(dihedralX k r, 1), by
        simpa [smallDihedralTwistedHom] using (dihedralTwistedGenX_eq k r (by omega)).symm⟩
    · exact ⟨(dihedralY k r, 1), by
        simpa [smallDihedralTwistedHom] using (dihedralTwistedGenY_eq k r (by omega)).symm⟩
    · have hv1 : (1 : ZMod l).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast_of_lt hl]
      refine ⟨(1, ofAdd 1), ?_⟩
      simp [smallDihedralTwistedHom, dihedralTwistedGenZ, hv1]

theorem range_smallDihedralTwistedHom_one (k r : ℕ) (hk : 3 ≤ k) :
    (smallDihedralTwistedHom k r 1 hk).range = smallDihedralTwistedU2 k r 1 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨g, c⟩, rfl⟩
    have hc0 : c = 1 := Subsingleton.elim c 1
    subst hc0
    change dihedralRhoUnitary k r (by omega) 1 1 g *
      u2CoverHom (circleGen 1 ^ (1 : Multiplicative (ZMod 1)).toAdd.val, 1) ∈ _
    simp only [toAdd_one, ZMod.val_zero, pow_zero]
    rw [show u2CoverHom ((1 : Circle), (1 : SU2)) = 1 from map_one u2CoverHom, mul_one]
    have hle : Subgroup.closure {dihedralX k r, dihedralY k r} ≤
        (smallDihedralTwistedU2 k r 1).comap (dihedralRhoUnitary k r (by omega) 1 1) := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, Subgroup.mem_comap, ← dihedralTwistedGenX_eq k r (by omega)]
        exact Subgroup.subset_closure (by simp)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, ← dihedralTwistedGenY_eq k r (by omega)]
        exact Subgroup.subset_closure (by simp)
    have htop : Subgroup.closure {dihedralX k r, dihedralY k r} = (⊤ : Subgroup _) := by
      rw [eq_top_iff]; intro x _; obtain ⟨⟨p, q⟩, rfl⟩ :=
        (dihedralNormalFormEquiv k r (by omega)).surjective x
      rw [dihedralNormalFormEquiv_apply]
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    exact hle (htop ▸ Subgroup.mem_top g)
  · rw [smallDihedralTwistedU2, Subgroup.closure_le]
    rintro u (rfl | rfl | rfl)
    · exact ⟨(dihedralX k r, 1), by
        simpa [smallDihedralTwistedHom] using (dihedralTwistedGenX_eq k r (by omega)).symm⟩
    · exact ⟨(dihedralY k r, 1), by
        simpa [smallDihedralTwistedHom] using (dihedralTwistedGenY_eq k r (by omega)).symm⟩
    · exact ⟨(1, 1), by
        have hz : circleGen 1 = 1 := by simpa using circleGen_pow_self 1
        simp [smallDihedralTwistedHom, dihedralTwistedGenZ, hz]⟩

private lemma det_dihedralRhoUnitary_pow (k r : ℕ) (hk : 3 ≤ k) (g : DihedralPresented k r) :
    ((dihedralRhoUnitary k r (by omega) 1 1 g : Mat2).det) ^ (2 ^ (k - 1)) = 1 := by
  obtain ⟨⟨p, q⟩, rfl⟩ := (dihedralNormalFormEquiv k r (by omega)).surjective g
  rw [dihedralNormalFormEquiv_apply, map_mul, Submonoid.coe_mul, Matrix.det_mul, map_pow, map_pow,
    coe_u2_pow, coe_u2_pow, dihedralRho_x_matrix, dihedralRho_y_matrix,
    Matrix.det_pow, Matrix.det_pow]
  have hdx : (dihedralRhoMatrixX k 1 1).det = zeta (2 ^ k) ^ 2 := by
    simp [dihedralRhoMatrixX_def, Matrix.det_fin_two]; ring
  have hdy : (dihedralRhoMatrixY r 1).det = 1 := by
    simp only [dihedralRhoMatrixY_def, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_one]
    exact mul_inv_cancel₀ (zeta_ne_zero _)
  rw [hdx, hdy, one_pow, mul_one, ← pow_mul, ← pow_mul,
    show 2 * (p.val * 2 ^ (k - 1)) = 2 ^ k * p.val by
      linarith [congrArg (p.val * ·) (two_pow_split (k := k) (by omega))],
    pow_mul, zeta_pow_self, one_pow]

theorem smallDihedralTwistedU2_card_and_equiv (k r l : ℕ) (hk : 3 ≤ k) (hodd : Odd l) :
    Nat.card (smallDihedralTwistedU2 k r l) = 2 ^ k * (2 * r + 1) * l ∧
    Nonempty (DihedralPresented k r × Multiplicative (ZMod l) ≃* smallDihedralTwistedU2 k r l) := by
  have hl_pos : 0 < l := hodd.pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  have hrange : (smallDihedralTwistedHom k r l hk).range = smallDihedralTwistedU2 k r l := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl_pos) with rfl | hl1
    · exact range_smallDihedralTwistedHom_one k r hk
    · exact range_smallDihedralTwistedHom k r l hk hl1
  have hinj : Function.Injective (smallDihedralTwistedHom k r l hk) :=
    (injective_iff_map_eq_one _).mpr fun (g, c) h1 ↦ by
      have hdet := congrArg (fun u : U2 ↦ (u : Mat2).det) h1
      dsimp [smallDihedralTwistedHom] at hdet
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      let w : Circle := circleGen l ^ c.toAdd.val
      have hw_det : ((u2CoverHom (w, 1) : U2) : Mat2).det = (w : ℂ) ^ 2 := by
        rw [coe_u2CoverHom, Matrix.det_smul, OneMemClass.coe_one, Matrix.det_one, mul_one,
          Fintype.card_fin]
      rw [hw_det] at hdet
      set d : ℂ := (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2).det
      have hd_pow : d ^ (2 ^ (k - 1)) = 1 := det_dihedralRhoUnitary_pow k r hk g
      have hw_l : (w : ℂ) ^ l = 1 := by
        have hw1 : w ^ l = 1 := by
          dsimp [w]; rw [← pow_mul, mul_comm c.toAdd.val l, pow_mul, circleGen_pow_self, one_pow]
        simpa using congrArg (fun x : Circle ↦ (x : ℂ)) hw1
      have hd_l : d ^ l = 1 := by
        have hd_inv : d = ((w : ℂ) ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hdet
        rw [hd_inv, inv_pow, ← pow_mul, mul_comm 2 l, pow_mul, hw_l, one_pow, inv_one]
      have hcop : Nat.Coprime (2 ^ (k - 1)) l := ((odd_coprime_two hodd).symm).pow_left _
      have hd1 : d = 1 := by
        have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hdet
        have hbez := Nat.gcd_eq_gcd_ab (2 ^ (k - 1)) l
        rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        have hz : d ^ (1 : ℤ) = (d ^ (2 ^ (k - 1))) ^ Nat.gcdA (2 ^ (k - 1)) l *
            (d ^ l) ^ Nat.gcdB (2 ^ (k - 1)) l := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hd0, ← hbez]
        rw [zpow_one, hd_pow, hd_l, one_zpow, one_zpow, mul_one] at hz; exact hz
      rw [hd1, one_mul] at hdet
      have hw1 : w = 1 := by
        have hw2 : w ^ 2 = 1 := Subtype.ext (by simpa using hdet)
        have hwl : w ^ l = 1 := by
          dsimp [w]; rw [← pow_mul, mul_comm c.toAdd.val l, pow_mul, circleGen_pow_self, one_pow]
        have hgcd : Nat.gcd l 2 = 1 := (odd_coprime_two hodd).gcd_eq_one
        simpa [hgcd] using circle_pow_eq_one_of_pow_mul_gcd hwl hw2
      have hc0 : c = 1 := by
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hw1
        rw [orderOf_circleGen hl_pos] at hdvd
        have hval : c.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd c.toAdd.val_lt
        exact toAdd.injective (ZMod.val_injective l (by simpa using hval))
      dsimp [smallDihedralTwistedHom] at h1
      rw [hc0, toAdd_one, ZMod.val_zero, pow_zero, show u2CoverHom ((1 : Circle), (1 : SU2)) = 1
        from map_one u2CoverHom, mul_one] at h1
      have hg1 : g = 1 := (dihedralRho_small hk).1 (LinearMap.ext fun v ↦ by
        have hv := congrArg (fun u : U2 ↦ (u : Mat2).mulVec v) h1
        simpa [dihedralRho_apply] using hv)
      exact Prod.ext hg1 hc0
  let e : DihedralPresented k r × Multiplicative (ZMod l) ≃* smallDihedralTwistedU2 k r l :=
    (MulEquiv.ofBijective (smallDihedralTwistedHom k r l hk).rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
        (smallDihedralTwistedHom k r l hk).rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  refine ⟨?_, ⟨e⟩⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, card_dihedralPresented k r (by omega),
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-! ### 2. Smallness and Goursat Reconstruction -/

theorem isSmallU2_smallDihedralTwistedU2 (k r l : ℕ) (hk : 3 ≤ k) (hodd : Odd l)
    (hcop : Nat.Coprime l (2 * r + 1)) : IsSmallU2 (smallDihedralTwistedU2 k r l) := by
  have hl_pos : 0 < l := hodd.pos
  have : NeZero l := ⟨hl_pos.ne'⟩
  have hrange : (smallDihedralTwistedHom k r l hk).range = smallDihedralTwistedU2 k r l := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl_pos) with rfl | hl1
    · exact range_smallDihedralTwistedHom_one k r hk
    · exact range_smallDihedralTwistedHom k r l hk hl1
  rw [isSmallU2_iff]; intro u hu hne hdet
  rw [← hrange] at hu; rcases hu with ⟨⟨g, c⟩, rfl⟩
  let w : Circle := circleGen l ^ c.toAdd.val
  have hwl_circ : w ^ l = 1 := by
    dsimp [w]; rw [← pow_mul, mul_comm c.toAdd.val l, pow_mul, circleGen_pow_self, one_pow]
  have hwl : (w : ℂ) ^ l = 1 := by simpa using congrArg (fun x : Circle ↦ (x : ℂ)) hwl_circ
  obtain ⟨⟨p, q⟩, hpq⟩ := (dihedralNormalFormEquiv k r (by omega)).surjective g
  have hpow2 := two_pow_split (k := k) (by omega)
  have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    simpa [Nat.sub_sub] using two_pow_split (k := k - 1) (by omega)
  have hmat_mul : (smallDihedralTwistedHom k r l hk (g, c) : Mat2) =
      (w : ℂ) • (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) := by
    dsimp [smallDihedralTwistedHom]
    calc ((dihedralRhoUnitary k r (by omega) 1 1 g * u2CoverHom (w, 1) : U2) : Mat2)
        = (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) * ((w : ℂ) • (1 : Mat2)) := by
            rw [Submonoid.coe_mul, coe_u2CoverHom]; rfl
      _ = (w : ℂ) • (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hmat_mul] at hdet
  have hsqX : dihedralRhoMatrixX k 1 1 ^ 2 = (-(zeta (2 ^ k) ^ 2)) • (1 : Mat2) := by
    ext a c'; fin_cases a <;> fin_cases c' <;>
      simp [dihedralRhoMatrixX_def, sq, Matrix.mul_apply, Fin.sum_univ_two]
  rcases Nat.even_or_odd' p.val with ⟨s, hp_eq | hp_eq⟩
  · let d : ℂ := (-1 : ℂ) ^ s * zeta (2 ^ k) ^ (2 * s)
    let b : ℂ := zeta (2 * r + 1) ^ q.val
    have hM : (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) =
        d • Matrix.diagonal ![b, b⁻¹] := by
      rw [← hpq, dihedralNormalFormEquiv_apply]; dsimp only
      rw [hp_eq, map_mul, Submonoid.coe_mul]
      have hx : (dihedralRhoUnitary k r (by omega) 1 1 (dihedralX k r ^ (2 * s)) : Mat2) =
          d • 1 := by
        rw [map_pow, coe_u2_pow, dihedralRho_x_matrix, pow_mul, hsqX, smul_pow, one_pow,
          neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hy : (dihedralRhoUnitary k r (by omega) 1 1 (dihedralY k r ^ q.val) : Mat2) =
          Matrix.diagonal ![b, b⁻¹] := by
        rw [map_pow, coe_u2_pow, dihedralRho_y_matrix, dihedralRhoMatrixY_def, Matrix.diagonal_pow]
        congr 1; ext a; fin_cases a <;> simp [b, inv_pow]
      rw [hx, hy, Matrix.smul_mul, Matrix.one_mul]
    rw [hM, smul_smul] at hdet
    have hdiag : ((w : ℂ) * d) • Matrix.diagonal ![b, b⁻¹] - 1 =
        Matrix.diagonal ![(w : ℂ) * d * b - 1, (w : ℂ) * d * b⁻¹ - 1] := by
      ext a c'; fin_cases a <;> fin_cases c' <;> simp
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_eq_zero, sub_eq_zero] at hdet
    have hd_pow : d ^ (2 ^ (k - 1)) = 1 := by
      have hd_eq : d = zeta (2 ^ k) ^ (2 * s * (2 ^ (k - 2) + 1)) := by
        rw [mul_add, pow_add, mul_one, show 2 * s * 2 ^ (k - 2) = 2 ^ (k - 1) * s by
          linarith [congrArg (s * ·) h2k2], pow_mul, zeta_pow_half (by omega)]
      rw [hd_eq, ← pow_mul, show 2 * s * (2 ^ (k - 2) + 1) * 2 ^ (k - 1) =
          2 ^ k * (s * (2 ^ (k - 2) + 1)) by
            linarith [congrArg (s * (2 ^ (k - 2) + 1) * ·) hpow2],
        pow_mul, zeta_pow_self, one_pow]
    have hb_pow : b ^ (2 * r + 1) = 1 := by
      dsimp [b]; rw [← pow_mul, mul_comm q.val, pow_mul, zeta_pow_self, one_pow]
    have hwd : ((w : ℂ) * d) ^ (2 * r + 1) = 1 := by
      rcases hdet with h | h
      · have : ((w : ℂ) * d) ^ (2 * r + 1) * b ^ (2 * r + 1) = 1 := by
          rw [← mul_pow, h, one_pow]
        simpa [hb_pow] using this
      · have hb0 : b ≠ 0 := pow_ne_zero _ (zeta_ne_zero _)
        have h' : (w : ℂ) * d = b := by
          simpa [mul_assoc, inv_mul_cancel₀ hb0] using congrArg (· * b) h
        rw [h', hb_pow]
    have hw_pow : (w : ℂ) ^ (2 ^ (k - 1) * (2 * r + 1)) = 1 := by
      calc (w : ℂ) ^ (2 ^ (k - 1) * (2 * r + 1))
          = ((w : ℂ) * d) ^ (2 ^ (k - 1) * (2 * r + 1)) := by
              rw [mul_pow, pow_mul d (2 ^ (k - 1)), hd_pow, one_pow, mul_one]
        _ = (((w : ℂ) * d) ^ (2 * r + 1)) ^ (2 ^ (k - 1)) := by
              rw [mul_comm (2 ^ (k - 1)) (2 * r + 1), pow_mul]
        _ = 1 := by rw [hwd, one_pow]
    have hcop_tot : Nat.Coprime l (2 ^ (k - 1) * (2 * r + 1)) :=
      ((odd_coprime_two hodd).pow_right _).mul_right hcop
    have hw1 : (w : ℂ) = 1 := by
      have hw_pow_c : w ^ (2 ^ (k - 1) * (2 * r + 1)) = 1 := Subtype.ext (by simpa using hw_pow)
      have hwc : w = 1 := by
        simpa [hcop_tot.gcd_eq_one] using circle_pow_eq_one_of_pow_mul_gcd hwl_circ hw_pow_c
      simp [hwc]
    have hg1 : g = 1 := by
      by_contra hgne
      rcases hdet with h | h
      · have hv : dihedralRho k r (by omega) 1 1 g ![1, 0] = ![1, 0] := by
          rw [dihedralRho_apply, hM]
          rw [hw1, one_mul] at h
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
        exact (dihedralRho_small hk).2 g hgne ![1, 0] (fun hm ↦ one_ne_zero (congrFun hm 0)) hv
      · have hv : dihedralRho k r (by omega) 1 1 g ![0, 1] = ![0, 1] := by
          rw [dihedralRho_apply, hM]
          rw [hw1, one_mul] at h
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
        exact (dihedralRho_small hk).2 g hgne ![0, 1] (fun hm ↦ one_ne_zero (congrFun hm 1)) hv
    exact hne (Subtype.ext (by rw [hmat_mul, hw1, one_smul, hg1, map_one]))
  · let c0 : ℂ := zeta (2 ^ k) ^ (2 * s + 1) * (-1 : ℂ) ^ s
    let b : ℂ := zeta (2 * r + 1) ^ q.val
    have hM : (dihedralRhoUnitary k r (by omega) 1 1 g : Mat2) =
        Matrix.of ![![0, c0 * b⁻¹], ![-(c0 * b), 0]] := by
      rw [← hpq, dihedralNormalFormEquiv_apply]; dsimp only
      rw [hp_eq, map_mul, Submonoid.coe_mul]
      have hx : (dihedralRhoUnitary k r (by omega) 1 1 (dihedralX k r ^ (2 * s + 1)) : Mat2) =
          c0 • Matrix.of ![![0, 1], ![-1, 0]] := by
        rw [pow_succ', map_mul, Submonoid.coe_mul, map_pow, coe_u2_pow, dihedralRho_x_matrix,
          pow_mul, hsqX, smul_pow, one_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul,
          Matrix.mul_smul, Matrix.mul_one]
        ext a c'; fin_cases a <;> fin_cases c' <;>
          simp [c0, dihedralRhoMatrixX_def, pow_succ] <;> ring
      have hy : (dihedralRhoUnitary k r (by omega) 1 1 (dihedralY k r ^ q.val) : Mat2) =
          Matrix.diagonal ![b, b⁻¹] := by
        rw [map_pow, coe_u2_pow, dihedralRho_y_matrix, dihedralRhoMatrixY_def, Matrix.diagonal_pow]
        congr 1; ext a; fin_cases a <;> simp [b, inv_pow]
      rw [hx, hy]
      ext a c'; fin_cases a <;> fin_cases c' <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hM] at hdet
    have hdet2 : ((w : ℂ) * c0) ^ 2 = -1 := by
      have hb0 : b ≠ 0 := pow_ne_zero _ (zeta_ne_zero _)
      have h0 : ((w : ℂ) • Matrix.of ![![0, c0 * b⁻¹], ![-(c0 * b), 0]] - 1).det =
          ((w : ℂ) * c0) ^ 2 * (b * b⁻¹) + 1 := by
        simp [Matrix.det_fin_two]; ring
      rw [h0, mul_inv_cancel₀ hb0, mul_one] at hdet
      exact eq_neg_of_add_eq_zero_left hdet
    have hc2_pow : (c0 ^ 2) ^ (2 ^ (k - 2)) = -1 := by
      have hc2 : c0 ^ 2 = zeta (2 ^ k) ^ (2 * (2 * s + 1)) := by
        dsimp [c0]; rw [mul_pow, ← pow_mul, mul_comm (2 * s + 1) 2,
          show ((-1 : ℂ) ^ s) ^ 2 = 1 by rw [← pow_mul, mul_comm s 2, pow_mul, neg_one_sq, one_pow],
          mul_one]
      rw [hc2, ← pow_mul, show 2 * (2 * s + 1) * 2 ^ (k - 2) = 2 ^ (k - 1) * (2 * s + 1) by
        linarith [congrArg ((2 * s + 1) * ·) h2k2], pow_mul, zeta_pow_half (by omega), pow_add,
        pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have hpow_l : (((w : ℂ) * c0) ^ 2) ^ (2 ^ (k - 2)) = 1 := by
      rw [hdet2, ← two_pow_split (k := k - 2) (by omega), pow_mul, neg_one_sq, one_pow]
    rw [mul_pow, mul_pow, hc2_pow, mul_neg_one, neg_eq_iff_eq_neg] at hpow_l
    have hw_pow2 : ((w : ℂ) ^ 2) ^ (2 ^ (k - 2)) * ((w : ℂ) ^ 2) ^ (2 ^ (k - 2)) = 1 := by
      rw [hpow_l]; norm_num
    have hw_2k : (w : ℂ) ^ (2 ^ k) = 1 := by
      have hpow_eq : (2 : ℕ) * 2 ^ (k - 2) + 2 * 2 ^ (k - 2) = 2 ^ k := by
        linarith [h2k2, hpow2]
      calc (w : ℂ) ^ (2 ^ k) = (w : ℂ) ^ (2 * 2 ^ (k - 2) + 2 * 2 ^ (k - 2)) := by rw [hpow_eq]
        _ = ((w : ℂ) ^ 2) ^ (2 ^ (k - 2)) * ((w : ℂ) ^ 2) ^ (2 ^ (k - 2)) := by
              rw [pow_add, pow_mul]
        _ = 1 := hw_pow2
    have hcop_2k : Nat.Coprime l (2 ^ k) := (odd_coprime_two hodd).pow_right k
    have hw1 : (w : ℂ) = 1 := by
      have hw_2k_c : w ^ (2 ^ k) = 1 := Subtype.ext (by simpa using hw_2k)
      have hwc : w = 1 := by
        simpa [hcop_2k.gcd_eq_one] using circle_pow_eq_one_of_pow_mul_gcd hwl_circ hw_2k_c
      simp [hwc]
    rw [hw1, one_pow] at hpow_l
    norm_num at hpow_l

theorem smallDihedralTwistedU2_eq_u2FromGoursat (k r l : ℕ) (hk : 3 ≤ k) (hodd : Odd l) :
    let m := 2 ^ (k - 2) * l
    let q := 2 * r + 1
    let L := circleCyclic (4 * m)
    let L_K : Subgroup L := (circleCyclic (2 * m)).subgroupOf L
    let R := TauCeti.SU2.binaryDihedralSubgroup q
    let R_K : Subgroup R := (su2CyclicSubgroup (2 * q)).subgroupOf R
    ∃ (_ : L_K.Normal) (_ : R_K.Normal) (ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K)),
      smallDihedralTwistedU2 k r l = u2FromGoursat ϕ := by
  intro m q L L_K R R_K
  have hl_pos : 0 < l := hodd.pos
  have hm_pos : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) hl_pos
  have h2k2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    simpa [Nat.sub_sub] using two_pow_split (k := k - 1) (by omega)
  have h4m : 4 * m = 2 ^ k * l := by
    have h2 : 4 * 2 ^ (k - 2) = 2 ^ k := by
      calc 4 * 2 ^ (k - 2) = 2 * (2 * 2 ^ (k - 2)) := by ring
        _ = 2 * 2 ^ (k - 1) := by rw [h2k2]
        _ = 2 ^ k := two_pow_split (k := k) (by omega)
    calc 4 * m = (4 * 2 ^ (k - 2)) * l := by dsimp [m]; ring
      _ = 2 ^ k * l := by rw [h2]
  have h2m : 2 * m = 2 ^ (k - 1) * l := by
    calc 2 * m = (2 * 2 ^ (k - 2)) * l := by dsimp [m]; ring
      _ = 2 ^ (k - 1) * l := by rw [h2k2]
  have hLK_le : circleCyclic (2 * m) ≤ L := circleCyclic_dvd_le (by omega) ⟨2, by ring⟩
  have hgen_rot : su2CyclicGen (2 * q) = TauCeti.SU2.binaryDihedralRotation q := by
    rw [su2CyclicGen_def, TauCeti.SU2.binaryDihedralRotation_def]
    have hval := ZMod.toCircle_natCast (N := 2 * q) 1
    simp only [Nat.cast_one] at hval
    have hce : (ZMod.toCircle (1 : ZMod (2 * q)) : ℂ) =
        Complex.exp (((2 * Real.pi / ((2 * q : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hval]; congr 1; push_cast; ring
    apply Subtype.ext; ext i j
    rw [TauCeti.SU2.coe_torusExp, TauCeti.SU2.coe_torusHom]
    fin_cases i <;> fin_cases j <;>
      simp [TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
        TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one, hce,
        Complex.exp_neg]
  have hRK_le : su2CyclicSubgroup (2 * q) ≤ R := by
    rw [su2CyclicSubgroup_def, Subgroup.zpowers_le, hgen_rot]
    exact TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q
  let goursatCharL : L →* Multiplicative (ZMod 2) :=
    { toFun := fun z ↦ by
        classical
        exact if z.1 ∈ circleCyclic (2 * m) then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
      map_one' := by classical simp [one_mem]
      map_mul' := fun a b ↦ by
        classical
        have hstep (x y : L) (hx : x.1 ∈ circleCyclic (2 * m)) (hy : y.1 ∉ circleCyclic (2 * m)) :
            x.1 * y.1 ∉ circleCyclic (2 * m) := fun hxy ↦
          hy (((circleCyclic (2 * m)).mul_mem_cancel_left hx).mp hxy)
        by_cases ha : a.1 ∈ circleCyclic (2 * m) <;> by_cases hb : b.1 ∈ circleCyclic (2 * m)
        · have hm := mul_mem ha hb
          simp only [Subgroup.coe_mul, hm, ha, hb, ↓reduceIte, ← ofAdd_add, add_zero]
        · have hm := hstep a b ha hb
          simp only [Subgroup.coe_mul, hm, ha, hb, ↓reduceIte, ← ofAdd_add, zero_add]
        · have hne : a.1 * b.1 ∉ circleCyclic (2 * m) := fun h ↦
            ha (by simpa using mul_mem h (inv_mem hb))
          simp only [Subgroup.coe_mul, hne, ha, hb, ↓reduceIte, ← ofAdd_add, add_zero]
        · have hz : a.1 * b.1 ∈ circleCyclic (2 * m) := by
            obtain ⟨t₁, ht₁⟩ : ∃ t : ℤ, circleGen (4 * m) ^ t = a.1 := by
              simpa [L, circleCyclic_def, Subgroup.mem_zpowers_iff] using a.2
            obtain ⟨t₂, ht₂⟩ : ∃ t : ℤ, circleGen (4 * m) ^ t = b.1 := by
              simpa [L, circleCyclic_def, Subgroup.mem_zpowers_iff] using b.2
            have hstep2 (c : ℤ) : circleGen (4 * m) ^ (c + c) ∈ circleCyclic (2 * m) := by
              rw [← two_mul, zpow_mul, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast,
                show 4 * m = 2 * (2 * m) by ring,
                circleGen_pow_mul (m := 2 * m) (by decide : 0 < 2), circleCyclic_def]
              exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) c
            have heven : Even (t₁ + t₂) := by
              rcases Int.even_or_odd t₁ with h1 | h1 <;> rcases Int.even_or_odd t₂ with h2 | h2
              · exfalso; apply ha; rcases h1 with ⟨c, hc1⟩
                rw [← ht₁, hc1]; exact hstep2 c
              · exfalso; apply ha; rcases h1 with ⟨c, hc1⟩
                rw [← ht₁, hc1]; exact hstep2 c
              · exfalso; apply hb; rcases h2 with ⟨c, hc2⟩
                rw [← ht₂, hc2]; exact hstep2 c
              · exact h1.add_odd h2
            rcases heven with ⟨c, hc⟩
            rw [← ht₁, ← ht₂, ← zpow_add, hc]
            exact hstep2 c
          simp only [Subgroup.coe_mul, hz, ha, hb, ↓reduceIte, ← ofAdd_add]
          exact congrArg Multiplicative.ofAdd (by decide) }
  have hkerL : goursatCharL.ker = L_K := by
    classical
    ext x
    change (if x.1 ∈ circleCyclic (2 * m) then Multiplicative.ofAdd (0 : ZMod 2)
      else Multiplicative.ofAdd (1 : ZMod 2)) = 1 ↔ x.1 ∈ circleCyclic (2 * m)
    split_ifs with hx
    · exact iff_of_true rfl hx
    · refine iff_of_false (fun h ↦ ?_) hx
      exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
  have hsurjL : Function.Surjective goursatCharL := fun y ↦ by
    classical
    rcases Multiplicative.ofAdd.surjective y with ⟨z, rfl⟩; fin_cases z
    · exact ⟨1, map_one goursatCharL⟩
    · refine ⟨⟨circleGen (4 * m), by
          dsimp [L]; rw [circleCyclic_def]; exact Subgroup.mem_zpowers _⟩,
        ?_⟩
      have hnm : circleGen (4 * m) ∉ circleCyclic (2 * m) := fun hm ↦ by
        have h2m_pow := mem_circleCyclic_pow_eq_one hm
        have hneg1 : circleGen (4 * m) ^ (2 * m) = -1 := by
          rw [show 4 * m = 2 * (2 * m) by ring]
          exact circleGen_two_mul_pow_half (m := 2 * m) (by omega)
        rw [hneg1] at h2m_pow
        exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) h2m_pow) (by norm_num)
      change (if circleGen (4 * m) ∈ circleCyclic (2 * m) then _ else _) = Multiplicative.ofAdd 1
      simp only [hnm, ↓reduceIte]
  let eL : (L ⧸ L_K) ≃* Multiplicative (ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hkerL.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective goursatCharL hsurjL)
  let _ : L_K.Normal := hkerL ▸ inferInstance
  let eR_quat := Subgroup.equivMapOfInjective (Quaternion.binaryDihedralUnitarySubgroup q)
    Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
    Quaternion.unitaryEquivSpecialUnitaryGroup.injective
  let eR_SU2 : R ≃* Quaternion.binaryDihedralUnitarySubgroup q :=
    (MulEquiv.subgroupCongr
      (Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q).symm).trans
      eR_quat.symm
  let goursatCharR : R →* Multiplicative (ZMod 2) :=
    (Quaternion.binaryDihedralIndexTwoHom q).comp eR_SU2.toMonoidHom
  have hsurjR : Function.Surjective goursatCharR :=
    (Quaternion.binaryDihedralIndexTwoHom_surjective q).comp eR_SU2.surjective
  have hkerR : goursatCharR.ker = R_K := by
    have hsub_le : R_K ≤ goursatCharR.ker := fun r hr ↦ by
      rw [Subgroup.mem_subgroupOf, su2CyclicSubgroup_def, Subgroup.mem_zpowers_iff] at hr
      rcases hr with ⟨t, ht⟩
      have hmem_gen : (⟨TauCeti.SU2.binaryDihedralRotation q,
          TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q⟩ : R) ∈
          goursatCharR.ker := by
        rw [MonoidHom.mem_ker]
        have heR : eR_SU2 ⟨TauCeti.SU2.binaryDihedralRotation q,
            TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q⟩ =
            ⟨Quaternion.binaryDihedralUnitaryRotation q,
              Quaternion.binaryDihedralUnitaryRotation_mem q⟩ := by
          apply eR_quat.injective; apply Subtype.ext
          change (eR_quat (eR_quat.symm _)).1 = _
          rw [eR_quat.apply_symm_apply]
          exact (Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation q).symm
        dsimp [goursatCharR]
        rw [heR, Quaternion.binaryDihedralIndexTwoHom_rotation]; rfl
      have hpow_mem : (⟨TauCeti.SU2.binaryDihedralRotation q,
          TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q⟩ : R) ^ t ∈
          goursatCharR.ker := Subgroup.zpow_mem goursatCharR.ker hmem_gen t
      rwa [show (⟨TauCeti.SU2.binaryDihedralRotation q,
          TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q⟩ : R) ^ t = r from
        Subtype.ext (by simpa [← hgen_rot] using ht)] at hpow_mem
    have _ : Finite R := by
      dsimp [R]
      rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q]
      exact Finite.of_equiv _ eR_quat.toEquiv
    refine (Subgroup.eq_of_le_of_card_ge hsub_le ?_).symm
    have hcard_R : Nat.card R = 4 * q := TauCeti.SU2.natCard_binaryDihedralSubgroup q
    have hcard_RK : Nat.card R_K = 2 * q := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRK_le).toEquiv, natCard_su2CyclicSubgroup]
    have hcard_ker : Nat.card goursatCharR.ker * 2 = 4 * q := by
      have hq := QuotientGroup.quotientKerEquivOfSurjective goursatCharR hsurjR
      have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup goursatCharR.ker
      rw [Nat.card_congr hq.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
        mul_comm, hcard_R] at hc
      exact hc.symm
    omega
  let _ : R_K.Normal := hkerR ▸ inferInstance
  let eR : (R ⧸ R_K) ≃* Multiplicative (ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hkerR.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective goursatCharR hsurjR)
  let ϕ : (L ⧸ L_K) ≃* (R ⧸ R_K) := eL.trans eR.symm
  refine ⟨inferInstance, inferInstance, ϕ, ?_⟩
  have hle : smallDihedralTwistedU2 k r l ≤ u2FromGoursat ϕ := by
    rw [smallDihedralTwistedU2, Subgroup.closure_le]
    rintro u (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      have hzL : circleGen (2 ^ k) ∈ L := by
        dsimp [L]; rw [h4m]
        exact circleCyclic_dvd_le (d := 2 ^ k) (by positivity) ⟨l, rfl⟩
          (by rw [circleCyclic_def]; exact Subgroup.mem_zpowers _)
      have hnotL : circleGen (2 ^ k) ∉ circleCyclic (2 * m) := fun hm ↦ by
        have hpow := mem_circleCyclic_pow_eq_one hm
        have hneg : circleGen (2 ^ k) ^ (2 ^ (k - 1)) = -1 := by
          simpa [← two_pow_split (k := k) (by omega)] using
            circleGen_two_mul_pow_half (m := 2 ^ (k - 1)) (Nat.two_pow_pos _)
        rw [h2m, pow_mul, hneg, hodd.neg_one_pow] at hpow
        exact absurd (congrArg (fun x : Circle ↦ (x : ℂ)) hpow) (by norm_num)
      have hjR : Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ ∈ R := by
        rw [Quaternion.unitaryEquivSpecialUnitaryGroup_unitJ]
        exact inv_mem (TauCeti.SU2.weylElement_mem_binaryDihedralSubgroup q)
      have heJ : eR_SU2 ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ, hjR⟩ =
          ⟨Quaternion.unitJ, Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup q⟩ := by
        apply eR_quat.injective; apply Subtype.ext
        change (eR_quat (eR_quat.symm _)).1 = _
        rw [eR_quat.apply_symm_apply]; rfl
      have hgR : goursatCharR ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ, hjR⟩ =
          Multiplicative.ofAdd 1 := by
        dsimp [goursatCharR]
        rw [heJ, Quaternion.binaryDihedralIndexTwoHom_unitJ]
      have hgL : goursatCharL ⟨circleGen (2 ^ k), hzL⟩ = Multiplicative.ofAdd 1 := by
        classical simp [goursatCharL, hnotL]
      refine ⟨⟨circleGen (2 ^ k), hzL⟩, ⟨_, hjR⟩, ?_, rfl⟩
      apply eR.injective
      change eR (eR.symm (eL (QuotientGroup.mk ⟨circleGen (2 ^ k), hzL⟩))) = _
      rw [eR.apply_symm_apply]
      change goursatCharL ⟨circleGen (2 ^ k), hzL⟩ = goursatCharR ⟨_, hjR⟩
      rw [hgL, hgR]
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      have hr_mem : Quaternion.unitaryEquivSpecialUnitaryGroup
          (Quaternion.binaryDihedralUnitaryRotation q ^ 2) ∈ R := by
        rw [map_pow, Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation]
        exact pow_mem (TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q) 2
      have hr_RK : Quaternion.unitaryEquivSpecialUnitaryGroup
          (Quaternion.binaryDihedralUnitaryRotation q ^ 2) ∈ su2CyclicSubgroup (2 * q) := by
        rw [su2CyclicSubgroup_def, map_pow,
          Quaternion.unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation, ← hgen_rot]
        exact pow_mem (Subgroup.mem_zpowers _) 2
      refine ⟨1, ⟨_, hr_mem⟩, ?_, rfl⟩
      have hqR : (QuotientGroup.mk ⟨_, hr_mem⟩ : R ⧸ R_K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hr_RK
      change ϕ (QuotientGroup.mk (1 : L)) = QuotientGroup.mk ⟨_, hr_mem⟩
      rw [QuotientGroup.mk_one, map_one, hqR]
    · rw [SetLike.mem_coe, mem_u2FromGoursat_iff]
      have hzL : circleGen l ∈ L := by
        dsimp [L]; rw [h4m]
        exact circleCyclic_dvd_le (d := l) (by positivity) ⟨2 ^ k, by ring⟩
          (by rw [circleCyclic_def]; exact Subgroup.mem_zpowers _)
      have hzLK : circleGen l ∈ circleCyclic (2 * m) := by
        rw [h2m]
        have hd : circleCyclic l ≤ circleCyclic (2 ^ (k - 1) * l) :=
          circleCyclic_dvd_le (d := l) (by positivity) ⟨2 ^ (k - 1), by ring⟩
        exact hd (by rw [circleCyclic_def]; exact Subgroup.mem_zpowers _)
      refine ⟨⟨circleGen l, hzL⟩, 1, ?_, rfl⟩
      have hq1 : (QuotientGroup.mk ⟨circleGen l, hzL⟩ : L ⧸ L_K) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hzLK
      change ϕ (QuotientGroup.mk ⟨circleGen l, hzL⟩) = QuotientGroup.mk (1 : R)
      rw [hq1, map_one, QuotientGroup.mk_one]
  have _ : Finite L := instFiniteCircleCyclic (4 * m)
  have _ : Finite R := by
    dsimp [R]
    rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q]
    exact Finite.of_equiv _ eR_quat.toEquiv
  have hnegL : (-1 : Circle) ∈ L :=
    hLK_le (by
      rw [circleCyclic_def]
      exact ⟨(m : ℤ), by simpa using circleGen_two_mul_pow_half hm_pos⟩)
  have hnegLK : (-1 : Circle) ∈ circleCyclic (2 * m) := by
    rw [circleCyclic_def]; exact ⟨(m : ℤ), by simpa using circleGen_two_mul_pow_half hm_pos⟩
  have hnegR : Matrix.su2NegOne ∈ R := su2NegOne_mem_binaryDihedral q
  have hnegRK : Matrix.su2NegOne ∈ su2CyclicSubgroup (2 * q) := by
    have hsu : Matrix.su2NegOne = su2CyclicGen (2 * q) ^ q := by
      rw [su2CyclicGen_def]
      apply Subtype.ext; ext i j
      have hpow : SU2.torusExp (2 * Real.pi / ((2 * q : ℕ) : ℝ)) ^ q = SU2.torusExp Real.pi := by
        have htor (n : ℕ) : SU2.torusExp (2 * Real.pi / ((2 * q : ℕ) : ℝ)) ^ n =
            SU2.torusExp ((n : ℝ) * (2 * Real.pi / ((2 * q : ℕ) : ℝ))) := by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, ih, ← SU2.torusExp_add]; congr 1; push_cast; ring
        rw [htor]; congr 1
        have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hqR]
      rw [hpow, SU2.coe_torusExp]
      fin_cases i <;> fin_cases j <;> simp [Matrix.coe_su2NegOne, Complex.exp_pi_mul_I]
    rw [hsu, su2CyclicSubgroup_def]; exact Subgroup.npow_mem_zpowers _ q
  have hpair : ϕ (QuotientGroup.mk ⟨-1, hnegL⟩) = QuotientGroup.mk ⟨Matrix.su2NegOne, hnegR⟩ := by
    have hqL : (QuotientGroup.mk ⟨-1, hnegL⟩ : L ⧸ L_K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hnegLK
    have hqR : (QuotientGroup.mk ⟨Matrix.su2NegOne, hnegR⟩ : R ⧸ R_K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hnegRK
    rw [hqL, hqR, map_one]
  have hcard_goursat : 2 * Nat.card (u2FromGoursat ϕ) = Nat.card L * Nat.card R_K :=
    natCard_u2FromGoursat ϕ hnegL hnegR hpair
  have hcard_L : Nat.card L = 4 * m := natCard_circleCyclic (by omega)
  have hcard_RK : Nat.card R_K = 2 * q := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRK_le).toEquiv, natCard_su2CyclicSubgroup]
  have hcard_eq : Nat.card (u2FromGoursat ϕ) = 2 ^ k * (2 * r + 1) * l := by
    rw [hcard_L, hcard_RK] at hcard_goursat
    have hmul : 2 * Nat.card (u2FromGoursat ϕ) = 2 * (4 * m * q) := by linarith [hcard_goursat]
    have h1 := Nat.mul_left_cancel (by omega : 0 < 2) hmul
    rw [h1]; dsimp [q]; rw [show 4 * m * (2 * r + 1) = (4 * m) * (2 * r + 1) by ring, h4m]; ring
  have _ : Finite (u2FromGoursat ϕ) := finite_u2FromGoursat ϕ
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [(smallDihedralTwistedU2_card_and_equiv k r l hk hodd).1, hcard_eq]

end Papers.arxiv_2507_23171
