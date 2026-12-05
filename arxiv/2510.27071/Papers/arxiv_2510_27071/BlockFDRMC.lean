module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2510_27071.OptimalFDRMC

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Block Upper-Triangular and Skew-Polynomial Ferrers Diagram Codes

This module proves the specialized block and skew-polynomial FDRMC constructions needed in
Sections 3.2 and 3.3 of Xu and Li (`arXiv:2510.27071v1`):

1. `exists_isFDRMC_upperTriBlock`: block upper-triangular rank-sum construction
   $\left[\begin{smallmatrix} A & B \\ 0 & \psi(A) \end{smallmatrix}\right]$ of dimension
   $k_A + k_B$ and distance $\ge \min(2 \delta_A, \delta_B)$ for $\mathcal{F}_7$ (`dim = 7t/2`),
   $\mathcal{F}_8$ (`dim = 3t`), and the `n = 5, t ≠ 2, q < 4` subcode (`dim = 3t`, line 667).
2. `exists_isFDRMC_2244446_six`: explicit 6-dimensional `[[2, 2, 4, 4, 4, 4, 6], 6, 4]_q` FDRMC
   over every finite field $F$ (Table 3, $\nu^2_7$).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. General Block Upper-Triangular Rank Bound and Construction -/

private lemma injective_of_map_eq_zero_local {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (h : ∀ v : V, f v = 0 → v = 0) :
    Function.Injective f :=
  LinearMap.ker_eq_bot.mp (by rw [Submodule.eq_bot_iff]; exact h)

private lemma rank_add_le_upperTri {F : Type*} [Field F] {r₁ r₂ c₁ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) F) (B : Matrix (Fin r₁) (Fin c₂) F)
    (C : Matrix (Fin r₂) (Fin c₂) F) :
    let M : Matrix (Fin (r₁ + r₂)) (Fin (c₁ + c₂)) F := Matrix.of fun i j ↦
      if hi : i.val < r₁ then
        if hj : j.val < c₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - c₁, by have := j.isLt; omega⟩
      else
        if hj : j.val < c₁ then 0
        else C ⟨i.val - r₁, by have := i.isLt; omega⟩ ⟨j.val - c₁, by have := j.isLt; omega⟩
    A.rank + C.rank ≤ M.rank := by
  intro M
  have hM_left (i : Fin r₁) (j : Fin c₁) :
      M (Fin.castAdd r₂ i) ⟨j.val, by omega⟩ = A i j := by
    dsimp [M]; simp [i.isLt, j.isLt]
  have hM_botLeft (i : Fin r₂) (j : Fin c₁) :
      M (Fin.natAdd r₁ i) ⟨j.val, by omega⟩ = 0 := by
    dsimp [M]; have hnot : ¬ r₁ + i.val < r₁ := by omega
    simp [hnot, j.isLt]
  have hM_botRight (i : Fin r₂) (j : Fin c₂) :
      M (Fin.natAdd r₁ i) ⟨c₁ + j.val, by omega⟩ = C i j := by
    dsimp [M]
    have hnot1 : ¬ r₁ + i.val < r₁ := by omega
    have hnot2 : ¬ c₁ + j.val < c₁ := by omega
    simp [hnot1, hnot2]
  let π : LinearMap.ker M.vecMulLinear →ₗ[F] LinearMap.ker A.vecMulLinear :=
    { toFun := fun u ↦ ⟨fun i ↦ u.1 (Fin.castAdd r₂ i), by
        rw [LinearMap.mem_ker]; ext j
        have hsum := congr_fun (LinearMap.mem_ker.mp u.2) ⟨j.val, by omega⟩
        change ∑ i : Fin (r₁ + r₂), u.1 i * M i ⟨j.val, by omega⟩ = 0 at hsum
        rw [Fin.sum_univ_add] at hsum
        have hbot : ∑ i : Fin r₂,
            u.1 (Fin.natAdd r₁ i) * M (Fin.natAdd r₁ i) ⟨j.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have := hM_botLeft i j; rw [this, mul_zero]
        rw [hbot, add_zero] at hsum
        change ∑ i : Fin r₁, u.1 (Fin.castAdd r₂ i) * A i j = 0
        exact (Finset.sum_congr rfl fun i _ ↦ by
          have := hM_left i j; rw [this]).trans hsum⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ι : LinearMap.ker C.vecMulLinear →ₗ[F] LinearMap.ker π :=
    { toFun := fun v ↦ ⟨⟨fun i ↦ if hi : i.val < r₁ then 0
        else v.1 ⟨i.val - r₁, by have := i.isLt; omega⟩, by
          rw [LinearMap.mem_ker]; ext j
          change ∑ i : Fin (r₁ + r₂), _ * M i j = 0; rw [Fin.sum_univ_add]
          have htop : ∑ i : Fin r₁,
              (if hi : (Fin.castAdd r₂ i).val < r₁ then (0 : F)
                else v.1 ⟨(Fin.castAdd r₂ i).val - r₁, by have := i.isLt; omega⟩) *
              M (Fin.castAdd r₂ i) j = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt]
          rw [htop, zero_add]
          by_cases hj : j.val < c₁
          · refine Finset.sum_eq_zero fun i _ ↦ ?_
            have h0 := hM_botLeft i ⟨j.val, hj⟩
            have hj_eq : (⟨j.val, by omega⟩ : Fin (c₁ + c₂)) = j := Fin.ext rfl
            rw [hj_eq] at h0; rw [h0, mul_zero]
          · have hv := congr_fun (LinearMap.mem_ker.mp v.2) ⟨j.val - c₁, by have := j.isLt; omega⟩
            change ∑ i : Fin r₂, v.1 i * C i ⟨j.val - c₁, _⟩ = 0 at hv
            refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hv
            have hnot : ¬ (Fin.natAdd r₁ i).val < r₁ := by dsimp; omega
            have hC := hM_botRight i ⟨j.val - c₁, by have := j.isLt; omega⟩
            have hj_eq : (⟨c₁ + (j.val - c₁), by omega⟩ : Fin (c₁ + c₂)) = j :=
              Fin.ext (by dsimp; omega)
            rw [hj_eq] at hC
            have hvi : (if hi : (Fin.natAdd r₁ i).val < r₁ then (0 : F)
                else v.1 ⟨(Fin.natAdd r₁ i).val - r₁, by have := i.isLt; omega⟩) = v.1 i := by
              simp
            rw [hvi, hC]⟩, by
        rw [LinearMap.mem_ker]; ext i
        change (if _ : (Fin.castAdd r₂ i).val < r₁ then (0 : F) else _) = 0
        simp [i.isLt]⟩
      map_add' := fun _ _ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i; dsimp; split_ifs <;> simp }
  have hι_surj : Function.Surjective ι := by
    rintro ⟨⟨u, huM⟩, huπ⟩
    have hu_top : ∀ i : Fin r₁, u (Fin.castAdd r₂ i) = 0 := fun i ↦
      congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp huπ)) i
    refine ⟨⟨fun i ↦ u (Fin.natAdd r₁ i), by
      rw [LinearMap.mem_ker]; ext j
      have hsum := congr_fun (LinearMap.mem_ker.mp huM) ⟨c₁ + j.val, by omega⟩
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.zero_apply] at hsum
      rw [Fin.sum_univ_add] at hsum
      have htop : ∑ i : Fin r₁,
          u (Fin.castAdd r₂ i) * M (Fin.castAdd r₂ i) ⟨c₁ + j.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hu_top i, zero_mul]
      rw [htop, zero_add] at hsum
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.zero_apply]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        have hC := hM_botRight i j; rw [hC]).trans hsum⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; ext i
    by_cases hi : i.val < r₁
    · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]
      exact (hu_top ⟨i.val, hi⟩).symm.trans (congrArg u (Fin.ext rfl))
    · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]
      exact congrArg u (Fin.ext (by dsimp; omega))
  have hker_le : Module.finrank F (LinearMap.ker M.vecMulLinear) ≤
      Module.finrank F (LinearMap.ker A.vecMulLinear) +
        Module.finrank F (LinearMap.ker C.vecMulLinear) := by
    have hπ := LinearMap.finrank_range_add_finrank_ker π
    have hι := LinearMap.finrank_le_finrank_of_surjective hι_surj
    have h1 := Submodule.finrank_le (LinearMap.range π)
    omega
  have hrn_M := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  have hrn_A := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  have hrn_C := LinearMap.finrank_range_add_finrank_ker C.vecMulLinear
  have hr_M : M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hr_A : A.rank = Module.finrank F (LinearMap.range A.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Aᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hr_C : C.rank = Module.finrank F (LinearMap.range C.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Cᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  rw [Module.finrank_pi, Fintype.card_fin] at hrn_M hrn_A hrn_C
  omega

/-- General block upper-triangular FDRMC construction for a Ferrers diagram `D`
whose top-left `r₁ × c₁` block contains an `[r₁ × c₁, k_A, δ_A]_q` linear rank-metric code `C_A`,
whose top-right `r₁ × c₂` block is full inside `D` and contains an `[r₁ × c₂, k_B, δ_B]_q` code
`C_B`, and whose bottom-right `r₂ × c₂` block contains an `[r₂ × c₂, k_C, δ_C]_q` image `ψ '' C_A`
for an `F`-linear map `ψ` mapping nonzero `A ∈ C_A` to rank at least `δ_C`
(used for Section 3.2.1 line 667, $\mathcal{F}_7$, and $\mathcal{F}_8$). -/
theorem exists_isFDRMC_upperTriBlock {F : Type*} [Field F] {r₁ r₂ c₁ c₂ kA kB δA δB δC : ℕ}
    (D : RectFerrersDiagram (r₁ + r₂) (c₁ + c₂))
    {C_A : Submodule F (Matrix (Fin r₁) (Fin c₁) F)} (hCA : IsLinearRankMetricCode F kA δA C_A)
    {C_B : Submodule F (Matrix (Fin r₁) (Fin c₂) F)} (hCB : IsLinearRankMetricCode F kB δB C_B)
    (ψ : Matrix (Fin r₁) (Fin c₁) F →ₗ[F] Matrix (Fin r₂) (Fin c₂) F)
    (hψ_rank : ∀ A ∈ C_A, A ≠ 0 → δC ≤ (ψ A).rank)
    (hD_tl : ∀ (i : Fin r₁) (j : Fin c₁), D.colHeight ⟨j.val, by omega⟩ ≤ i.val →
      ∀ A ∈ C_A, A i j = 0)
    (hD_tr : ∀ (_i : Fin r₁) (j : Fin c₂), r₁ ≤ D.colHeight ⟨c₁ + j.val, by omega⟩)
    (hD_br : ∀ (i : Fin r₂) (j : Fin c₂), D.colHeight ⟨c₁ + j.val, by omega⟩ ≤ r₁ + i.val →
      ∀ A ∈ C_A, ψ A i j = 0) :
    ∃ C : Submodule F (Matrix (Fin (r₁ + r₂)) (Fin (c₁ + c₂)) F),
      IsFDRMC F D (kA + kB) (min (δA + δC) δB) C := by
  let blockEntry (A : C_A) (B : C_B) (i : Fin (r₁ + r₂)) (j : Fin (c₁ + c₂)) : F :=
    if hi : i.val < r₁ then
      if hj : j.val < c₁ then A.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B.1 ⟨i.val, hi⟩ ⟨j.val - c₁, by have := j.isLt; omega⟩
    else
      if hj : j.val < c₁ then 0
      else ψ A.1 ⟨i.val - r₁, by have := i.isLt; omega⟩ ⟨j.val - c₁, by have := j.isLt; omega⟩
  let Φ : (C_A × C_B) →ₗ[F] Matrix (Fin (r₁ + r₂)) (Fin (c₁ + c₂)) F :=
    { toFun := fun p i j ↦ blockEntry p.1 p.2 i j
      map_add' := fun p q ↦ by
        ext i j; change blockEntry (p.1 + q.1) (p.2 + q.2) i j =
          blockEntry p.1 p.2 i j + blockEntry q.1 q.2 i j
        dsimp only [blockEntry]; split_ifs with hi hj hj
        · rfl
        · rfl
        · exact (add_zero 0).symm
        · change (ψ (p.1.1 + q.1.1)) _ _ = (ψ p.1.1) _ _ + (ψ q.1.1) _ _; rw [map_add]; rfl
      map_smul' := fun s p ↦ by
        ext i j; change blockEntry (s • p.1) (s • p.2) i j = s * blockEntry p.1 p.2 i j
        dsimp only [blockEntry]; split_ifs with hi hj hj
        · rfl
        · rfl
        · exact (mul_zero s).symm
        · change (ψ (s • p.1.1)) _ _ = s * (ψ p.1.1) _ _; rw [map_smul]; rfl }
  have hΦ_apply (A : C_A) (B : C_B) (i : Fin (r₁ + r₂)) (j : Fin (c₁ + c₂)) :
      Φ (A, B) i j = blockEntry A B i j := rfl
  have hΦ_inj : Function.Injective Φ := by
    refine injective_of_map_eq_zero_local Φ fun ⟨A, B⟩ h0 ↦ ?_
    have hA0 : A = 0 := Subtype.ext (Matrix.ext fun i j ↦ by
      have hv := congr_fun (congr_fun h0 ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
      rw [hΦ_apply] at hv
      simpa [blockEntry, i.isLt, j.isLt] using hv)
    have hB0 : B = 0 := Subtype.ext (Matrix.ext fun i j ↦ by
      have hv := congr_fun (congr_fun h0 ⟨i.val, by omega⟩) ⟨c₁ + j.val, by omega⟩
      rw [hΦ_apply] at hv
      have hnot : ¬ c₁ + j.val < c₁ := by omega
      simpa [blockEntry, i.isLt, hnot] using hv)
    exact Prod.ext hA0 hB0
  refine ⟨LinearMap.range Φ, ?_⟩; rw [isFDRMC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨⟨A, B⟩, rfl⟩ i j hij
    change blockEntry A B i j = 0; dsimp only [blockEntry]
    split_ifs with hi hj hj
    · exact hD_tl ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by convert hij) A.1 A.2
    · have := hD_tr ⟨i.val, hi⟩ ⟨j.val - c₁, by have := j.isLt; omega⟩
      have hjeq : (⟨c₁ + (j.val - c₁), by omega⟩ : Fin (c₁ + c₂)) = j :=
        Fin.ext (by dsimp; omega)
      rw [hjeq] at this; omega
    · rfl
    · refine hD_br ⟨i.val - r₁, by have := i.isLt; omega⟩
        ⟨j.val - c₁, by have := j.isLt; omega⟩ ?_ A.1 A.2
      have hjeq : (⟨c₁ + (j.val - c₁), by omega⟩ : Fin (c₁ + c₂)) = j :=
        Fin.ext (by dsimp; omega)
      rw [hjeq]; dsimp; omega
  · rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_prod, hCA.1, hCB.1]
  · rintro _ ⟨⟨A, B⟩, rfl⟩ hne
    have hp_ne : (A, B) ≠ 0 := fun h0 ↦ hne (by simp [h0])
    by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := fun hB ↦ hp_ne (Prod.ext hA0 hB)
      have hB_rk := hCB.2 B.1 B.2 (Subtype.coe_ne_coe.mpr hB0)
      refine le_trans (min_le_right _ _) (le_trans hB_rk ?_)
      have hsub : B.1 = (Φ (A, B)).submatrix (fun i : Fin r₁ ↦ ⟨i.val, by omega⟩)
          (fun j : Fin c₂ ↦ ⟨c₁ + j.val, by omega⟩) := by
        ext i j; change B.1 i j = blockEntry A B ⟨i.val, by omega⟩ ⟨c₁ + j.val, by omega⟩
        have hnot : ¬ c₁ + j.val < c₁ := by omega
        simp [blockEntry, i.isLt, hnot]
      rw [hsub]; exact Matrix.rank_submatrix_le _ _ _
    · have hA_rk := hCA.2 A.1 A.2 (Subtype.coe_ne_coe.mpr hA0)
      have hψ_rk := hψ_rank A.1 A.2 (Subtype.coe_ne_coe.mpr hA0)
      refine le_trans (min_le_left _ _) (le_trans (Nat.add_le_add hA_rk hψ_rk) ?_)
      exact rank_add_le_upperTri A.1 B.1 (ψ A.1)

/-! ### 2. Explicit 6-Dimensional `[[2, 2, 4, 4, 4, 4, 6], 6, 4]_q` Code -/

private theorem exists_fieldExt4 (F : Type*) [Field F] [Finite F] :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra F L) (_ : FiniteDimensional F L),
      Module.finrank F L = 4 ∧ ∃ σ : L ≃ₐ[F] L,
        (∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L)) := by
  classical
  let _ := Fintype.ofFinite F; obtain ⟨p, hp⟩ := CharP.exists F; have _ : CharP F p := hp
  obtain ⟨_, hp_prime, _⟩ := FiniteField.card F p; have _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hd_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let N := Module.finrank (ZMod p) F * 4
  have hN_ne : N ≠ 0 := Nat.mul_ne_zero hd_pos.ne' (by omega)
  let L := GaloisField p N; let _ : Fintype L := Fintype.ofFinite L
  have hL_deg : Module.finrank (ZMod p) L = N := GaloisField.finrank p hN_ne
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) L := by
    rw [hL_deg]; exact dvd_mul_right _ 4
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let _ : Algebra F L := φ.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) F L := IsScalarTower.of_algebraMap_eq fun x ↦
    congr_fun (congrArg DFunLike.coe (Subsingleton.elim (algebraMap (ZMod p) L)
      ((algebraMap F L).comp (algebraMap (ZMod p) F)))) x
  have hdeg : Module.finrank F L = 4 :=
    Nat.eq_of_mul_eq_mul_left hd_pos ((Module.finrank_mul_finrank (ZMod p) F L).trans hL_deg)
  have _ : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hdeg,
    FiniteField.frobeniusAlgEquivOfAlgebraic F L, fun x ↦ ?_⟩
  rw [congr_fun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F L) x]
  exact TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x

/-- Rectangular $6 \times 7$ Ferrers diagram $[2, 2, 4, 4, 4, 4, 6]$ (Table 3, $\nu^2_7$). -/
@[expose] def diag2244446 : RectFerrersDiagram 6 7 where
  colHeight := ![2, 2, 4, 4, 4, 4, 6]
  colHeight_le j := by fin_cases j <;> decide
  colHeight_mono i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- Explicit 6-dimensional `[[2, 2, 4, 4, 4, 4, 6], 6, 4]_q` FDRMC over every finite field $F$
(Table 3, $\nu^2_7$, Section 3.3): combine the $4 \times 4$ rank-$\ge 3$ skew-polynomial MRD
code $a_0 x + a_1 \sigma(x)$ on rows $0..3$, columns $2..5$ (where $a_0 \in \mathbb{F}_{q^4}$ and
$a_1$ lies in a 2-dimensional $F$-subspace $W_2 \le \mathbb{F}_{q^4}$) with the 2 coordinates of
$a_1$ placed in entries $(4, 6)$ and $(5, 6)$ of the last column. When $a_1 = 0, a_0 \ne 0$, the
$4 \times 4$ block has full rank $4$; when $a_1 \ne 0$, the $4 \times 4$ block has rank $\ge 3$
and row $4$ or $5$ of column $6$ is nonzero, raising total rank to at least $4$. -/
theorem exists_isFDRMC_2244446_six (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 7) F), IsFDRMC F diag2244446 6 4 C := by
  classical
  obtain ⟨L, _, _, _, _, hdeg, σ, hfix⟩ := exists_fieldExt4 F
  let b : Module.Basis (Fin 4) F L :=
    (Module.finBasis F L).reindex (Fintype.equivOfCardEq (by simp [hdeg]))
  let W₂ : Submodule F L := prefixSpan b 2
  have hW₂_dim : Module.finrank F W₂ = 2 := finrank_prefixSpan b (by omega)
  let b₂ : Module.Basis (Fin 2) F W₂ :=
    (Module.finBasis F W₂).reindex (Fintype.equivOfCardEq (by simp [hW₂_dim]))
  let buildMat (p : L × W₂) (i : Fin 6) (j : Fin 7) : F :=
    if hi : i.val < 4 then
      if hj : 2 ≤ j.val ∧ j.val < 6 then
        let a : Fin 2 → L := ![p.1, p.2.1]
        b.equivFun (RankMetric.skewPolyEval F σ a (b ⟨j.val - 2, by omega⟩)) ⟨i.val, hi⟩
      else 0
    else
      if j.val = 6 then b₂.equivFun p.2 ⟨i.val - 4, by omega⟩ else 0
  let Φ : (L × W₂) →ₗ[F] Matrix (Fin 6) (Fin 7) F :=
    { toFun := fun p i j ↦ buildMat p i j
      map_add' := fun p q ↦ by
        ext i j; change buildMat (p + q) i j = buildMat p i j + buildMat q i j
        dsimp only [buildMat]; split_ifs with hi hj
        · have heq : RankMetric.skewPolyEval F σ ![p.1 + q.1, p.2.1 + q.2.1]
              (b ⟨j.val - 2, by omega⟩) =
              RankMetric.skewPolyEval F σ ![p.1, p.2.1] (b ⟨j.val - 2, by omega⟩) +
              RankMetric.skewPolyEval F σ ![q.1, q.2.1] (b ⟨j.val - 2, by omega⟩) := by
            simp [RankMetric.skewPolyEval_apply, Fin.sum_univ_two, add_mul]; ring
          change b.equivFun (RankMetric.skewPolyEval F σ ![p.1 + q.1, p.2.1 + q.2.1] _) _ =
            b.equivFun _ _ + b.equivFun _ _
          rw [heq, map_add, Pi.add_apply]
        · exact (add_zero 0).symm
        · change b₂.equivFun (p.2 + q.2) _ = b₂.equivFun p.2 _ + b₂.equivFun q.2 _
          rw [map_add, Pi.add_apply]
        · exact (add_zero 0).symm
      map_smul' := fun c p ↦ by
        ext i j; change buildMat (c • p) i j = c * buildMat p i j
        dsimp only [buildMat]; split_ifs with hi hj
        · have heq : RankMetric.skewPolyEval F σ ![c • p.1, c • p.2.1]
              (b ⟨j.val - 2, by omega⟩) =
              c • RankMetric.skewPolyEval F σ ![p.1, p.2.1] (b ⟨j.val - 2, by omega⟩) := by
            simp only [RankMetric.skewPolyEval_apply, Fin.sum_univ_two, Algebra.smul_def,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring
          change b.equivFun (RankMetric.skewPolyEval F σ ![c • p.1, c • p.2.1] _) _ =
            c * b.equivFun _ _
          rw [heq, map_smul, Pi.smul_apply, smul_eq_mul]
        · exact (mul_zero c).symm
        · change b₂.equivFun (c • p.2) _ = c * b₂.equivFun p.2 _
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
        · exact (mul_zero c).symm }
  have hrank : ∀ p : L × W₂, p ≠ 0 → 4 ≤ (Φ p).rank := by
    intro ⟨a₀, a₁⟩ hp
    let mid : Matrix (Fin 4) (Fin 4) F :=
      (Φ (a₀, a₁)).submatrix (fun i : Fin 4 ↦ ⟨i.val, by omega⟩)
        (fun j : Fin 4 ↦ ⟨2 + j.val, by omega⟩)
    have hmid_eq : mid = basisColsToMatrix b 4 4
        (fun j : Fin 4 ↦ RankMetric.skewPolyEval F σ ![a₀, a₁.1] (b j)) := by
      ext i j; change buildMat (a₀, a₁) ⟨i.val, by omega⟩ ⟨2 + j.val, by omega⟩ = _
      have hj2 : 2 ≤ 2 + j.val ∧ 2 + j.val < 6 := ⟨by omega, by omega⟩
      simp [buildMat, i.isLt, hj2, basisColsToMatrix_apply]
    by_cases ha₁ : a₁ = 0
    · have ha₀ : a₀ ≠ 0 := fun h0 ↦ hp (Prod.ext h0 ha₁)
      let c1 : Fin 1 → L := ![a₀]
      have hc1 : c1 ≠ 0 := fun h0 ↦ ha₀ (congr_fun h0 0)
      have hskew : (fun j : Fin 4 ↦ RankMetric.skewPolyEval F σ ![a₀, a₁.1] (b j)) =
          (fun j : Fin 4 ↦ RankMetric.skewPolyEval F σ c1 (b j)) := by
        ext j; simp [c1, ha₁, RankMetric.skewPolyEval_apply, Fin.sum_univ_two]
      have hmid_rk := le_rank_basisColsToMatrix_skewPolyEval b le_rfl σ
        (fun x hx ↦ (hfix x).mp hx) b b.linearIndependent le_rfl (by omega : 1 ≤ 4) c1 hc1
      rw [← hskew, ← hmid_eq] at hmid_rk
      exact le_trans hmid_rk (Matrix.rank_submatrix_le _ _ _)
    · have ha_ne : (![a₀, a₁.1] : Fin 2 → L) ≠ 0 := fun h0 ↦
        ha₁ (Subtype.ext (congr_fun h0 1))
      have hmid_rk := le_rank_basisColsToMatrix_skewPolyEval b le_rfl σ
        (fun x hx ↦ (hfix x).mp hx) b b.linearIndependent (by omega : 1 ≤ 2)
        (by omega : 2 ≤ 4) ![a₀, a₁.1] ha_ne
      rw [← hmid_eq] at hmid_rk
      have hb₂_ne : b₂.equivFun a₁ ≠ 0 := fun h0 ↦
        ha₁ (b₂.equivFun.injective (h0.trans (map_zero _).symm))
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin 2, b₂.equivFun a₁ r₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hb₂_ne (funext hall)
      let rIdx : Fin (4 + 1) → Fin 6 := fun i ↦
        if hi : i.val < 4 then ⟨i.val, by omega⟩ else ⟨4 + r₀.val, by omega⟩
      let cIdx : Fin (4 + 1) → Fin 7 := fun j ↦
        if hj : j.val < 4 then ⟨2 + j.val, by omega⟩ else ⟨6, by omega⟩
      let B : Matrix (Fin 4) (Fin 1) F := fun _ _ ↦ 0
      let C : Matrix (Fin 1) (Fin 1) F := fun _ _ ↦ b₂.equivFun a₁ r₀
      have hS_eq : (Φ (a₀, a₁)).submatrix rIdx cIdx = Matrix.of fun i j : Fin (4 + 1) ↦
          if hi : i.val < 4 then
            if hj : j.val < 4 then mid ⟨i.val, hi⟩ ⟨j.val, hj⟩
            else B ⟨i.val, hi⟩ ⟨j.val - 4, by have := j.isLt; omega⟩
          else
            if hj : j.val < 4 then 0
            else C ⟨i.val - 4, by have := i.isLt; omega⟩
              ⟨j.val - 4, by have := j.isLt; omega⟩ := by
        ext i j; dsimp only [Matrix.submatrix_apply, Matrix.of_apply, rIdx, cIdx]
        split_ifs with hi hj hj
        · rfl
        · change buildMat (a₀, a₁) ⟨i.val, by omega⟩ ⟨6, by omega⟩ = 0
          simp [buildMat, hi]
        · change buildMat (a₀, a₁) ⟨4 + r₀.val, by omega⟩ ⟨2 + j.val, by omega⟩ = 0
          have hnot4 : ¬ 4 + r₀.val < 4 := by omega
          have hnot6 : 2 + j.val ≠ 6 := by omega
          simp [buildMat, hnot4, hnot6]
        · change buildMat (a₀, a₁) ⟨4 + r₀.val, by omega⟩ ⟨6, by omega⟩ = b₂.equivFun a₁ r₀
          have hnot4 : ¬ 4 + r₀.val < 4 := by omega
          simp [buildMat, hnot4]
      have hC_rk : C.rank = 1 := by
        rw [Matrix.rank_eq_finrank_span_cols]
        have hli : LinearIndependent F C.col := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
          have h0 := congr_fun hg 0
          simp only [Finset.sum_apply, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
            Matrix.col_apply, Pi.zero_apply] at h0
          change g 0 * b₂.equivFun a₁ r₀ = 0 at h0
          rw [Fin.eq_zero i]
          exact (mul_eq_zero.mp h0).resolve_right hr₀
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hadd := rank_add_le_upperTri mid B C
      rw [← hS_eq] at hadd
      have hle := hadd.trans (Matrix.rank_submatrix_le _ rIdx cIdx)
      omega
  have hinj : Function.Injective Φ := injective_of_map_eq_zero_local Φ fun p hp ↦ by
    by_contra hne; have hr := hrank p hne; rw [hp, Matrix.rank_zero] at hr; omega
  refine ⟨LinearMap.range Φ, ?_⟩; rw [isFDRMC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ i j hij
    change buildMat p i j = 0; dsimp only [buildMat]
    split_ifs with hi hj hj2
    · exfalso; have hc2 : diag2244446.colHeight j = 4 := by
        have hjv : j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
        rcases hjv with h | h | h | h <;>
          [have : j = 2 := Fin.ext h; have : j = 3 := Fin.ext h;
           have : j = 4 := Fin.ext h; have : j = 5 := Fin.ext h] <;>
          [rw [this]; rw [this]; rw [this]; rw [this]] <;> decide
      omega
    · rfl
    · have : j = 6 := Fin.ext hj2
      subst this; have : diag2244446.colHeight 6 = 6 := by decide
      omega
    · rfl
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hdeg, hW₂_dim]
  · rintro _ ⟨p, rfl⟩ hne; exact hrank p fun h0 ↦ hne (by simp [h0])

end Papers.arxiv_2510_27071
