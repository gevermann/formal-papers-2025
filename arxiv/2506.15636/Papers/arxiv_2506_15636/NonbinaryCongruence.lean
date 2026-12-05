module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2506_15636.BinaryBlockExpansion
public import Papers.arxiv_2506_15636.ProtographTannerCycles

/-! # Non-binary Parity-Check Matrices, Discrete Logs, and Linear Congruence Conditions
Section III.B (`769–969`), IV.B (`1413–1423`), V.C (`1597–1601`), App. D (`2873–2959`). -/
public section
namespace Papers.arxiv_2506_15636
open Matrix
/-! ### 1. Support Matching and 1D Edge-Vector Representation -/
section EdgeVector
variable {ρ κ F : Type*} {P : ℕ}
section
variable [Zero F]
/-- Support-matching relation (`main.tex:774–776`): `H` shares nonzero positions with `H_bin`. -/
def HasBinarySupport (Hb : Matrix ρ κ (ZMod 2)) (H : Matrix ρ κ F) : Prop :=
  ∀ i j, H i j ≠ 0 ↔ Hb i j ≠ 0
theorem hasBinarySupport_def (Hb : Matrix ρ κ (ZMod 2)) (H : Matrix ρ κ F) :
    HasBinarySupport Hb H = ∀ i j, H i j ≠ 0 ↔ Hb i j ≠ 0 := by rfl
@[grind =] theorem hasBinarySupport_iff (Hb : Matrix ρ κ (ZMod 2)) (H : Matrix ρ κ F) :
    HasBinarySupport Hb H ↔ ∀ i j, H i j ≠ 0 ↔ Hb i j ≠ 0 := by rfl
theorem HasBinarySupport.eq_zero_iff {Hb : Matrix ρ κ (ZMod 2)} {H : Matrix ρ κ F}
    (h : HasBinarySupport Hb H) (i : ρ) (j : κ) : H i j = 0 ↔ Hb i j = 0 :=
  not_iff_not.mp ((hasBinarySupport_iff Hb H).mp h i j)
theorem rowSupport_eq_of_hasBinarySupport [Fintype κ] [DecidableEq F] {Hb : Matrix ρ κ (ZMod 2)}
    {H : Matrix ρ κ F} (h : HasBinarySupport Hb H) (i : ρ) :
    rowSupport H i = rowSupport Hb i := by ext j; simp [(hasBinarySupport_iff Hb H).mp h i j]
theorem colSupport_eq_of_hasBinarySupport [Fintype ρ] [DecidableEq F] {Hb : Matrix ρ κ (ZMod 2)}
    {H : Matrix ρ κ F} (h : HasBinarySupport Hb H) (j : κ) :
    colSupport H j = colSupport Hb j := by ext i; simp [(hasBinarySupport_iff Hb H).mp h i j]
theorem tannerGraph_eq_of_hasBinarySupport {Hb : Matrix ρ κ (ZMod 2)} {H : Matrix ρ κ F}
    (h : HasBinarySupport Hb H) : tannerGraph H = tannerGraph Hb := by
  ext (i | j) (i' | j') <;> simp [(hasBinarySupport_iff Hb H).mp h]
end
section
variable (Pa : Fin 2 → κ → Equiv.Perm (ZMod P))
/-- Reconstructs a $2 \times L$ parity-check matrix from its 1D edge vector (`main.tex:789–799`). -/
def matrixOfEdgeVec [Zero F] (γ : Fin 2 × (κ × ZMod P) → F) :
    Matrix (Fin 2 × ZMod P) (κ × ZMod P) F :=
  Matrix.of fun p q ↦ if Pa p.1 q.1 q.2 = p.2 then γ (p.1, q) else 0
theorem matrixOfEdgeVec_def [Zero F] (γ : Fin 2 × (κ × ZMod P) → F) : matrixOfEdgeVec Pa γ =
    Matrix.of fun p q ↦ if Pa p.1 q.1 q.2 = p.2 then γ (p.1, q) else 0 := by rfl
@[simp, grind =] theorem matrixOfEdgeVec_apply [Zero F] (γ : Fin 2 × (κ × ZMod P) → F)
    (p : Fin 2 × ZMod P) (q : κ × ZMod P) :
    matrixOfEdgeVec Pa γ p q = if Pa p.1 q.1 q.2 = p.2 then γ (p.1, q) else 0 := by rfl
/-- Extracts the 1D edge vector from `H` along active positions of `P_arr` (`main.tex:790`). -/
def edgeVecOfMatrix (H : Matrix (Fin 2 × ZMod P) (κ × ZMod P) F) : Fin 2 × (κ × ZMod P) → F :=
  fun p ↦ H (p.1, Pa p.1 p.2.1 p.2.2) p.2
theorem edgeVecOfMatrix_def (H : Matrix (Fin 2 × ZMod P) (κ × ZMod P) F) :
    edgeVecOfMatrix Pa H = fun p ↦ H (p.1, Pa p.1 p.2.1 p.2.2) p.2 := by rfl
@[simp, grind =] theorem edgeVecOfMatrix_apply (H : Matrix (Fin 2 × ZMod P) (κ × ZMod P) F)
    (p : Fin 2 × (κ × ZMod P)) : edgeVecOfMatrix Pa H p = H (p.1, Pa p.1 p.2.1 p.2.2) p.2 := by rfl
@[simp] theorem edgeVecOfMatrix_matrixOfEdgeVec [Zero F] (γ : Fin 2 × (κ × ZMod P) → F) :
    edgeVecOfMatrix Pa (matrixOfEdgeVec Pa γ) = γ := by ext ⟨b, q⟩; simp
theorem matrixOfEdgeVec_edgeVecOfMatrix [Zero F] (H : Matrix (Fin 2 × ZMod P) (κ × ZMod P) F)
    (h0 : ∀ p q, expandPermArray Pa p q = 0 → H p q = 0) :
    matrixOfEdgeVec Pa (edgeVecOfMatrix Pa H) = H := by
  ext ⟨b, r⟩ q; rw [matrixOfEdgeVec_apply, edgeVecOfMatrix_apply]; split_ifs with h
  exacts [congrArg (H · q) (Prod.ext rfl h),
    (h0 (b, r) q ((expandPermArray_eq_zero_iff Pa b r q.1 q.2).mpr h)).symm]
theorem matrixOfEdgeVec_edgeVecOfMatrix_of_hasBinarySupport [Zero F]
    (H : Matrix (Fin 2 × ZMod P) (κ × ZMod P) F) (hsupp : HasBinarySupport (expandPermArray Pa) H) :
    matrixOfEdgeVec Pa (edgeVecOfMatrix Pa H) = H :=
  matrixOfEdgeVec_edgeVecOfMatrix Pa H fun p q h0 ↦ (hsupp.eq_zero_iff p q).mpr h0
@[simp, grind =] theorem hasBinarySupport_matrixOfEdgeVec_iff [Zero F]
    (γ : Fin 2 × (κ × ZMod P) → F) :
    HasBinarySupport (expandPermArray Pa) (matrixOfEdgeVec Pa γ) ↔ ∀ p, γ p ≠ 0 := by
  rw [hasBinarySupport_iff]; refine ⟨fun h ⟨b, q⟩ ↦ ?_, fun h ⟨b, r⟩ q ↦ ?_⟩
  · simpa [matrixOfEdgeVec_apply, expandPermArray_ne_zero_iff] using h (b, Pa b q.1 q.2) q
  · rw [matrixOfEdgeVec_apply, expandPermArray_ne_zero_iff]; split_ifs with hp <;> simp [hp, h]
/-- Non-binary parity-check matrix reconstructed from a units edge vector `γ : ... → Fˣ`. -/
def matrixOfUnitsEdgeVec [MonoidWithZero F] (γ : Fin 2 × (κ × ZMod P) → Fˣ) :
    Matrix (Fin 2 × ZMod P) (κ × ZMod P) F := matrixOfEdgeVec Pa fun p ↦ (γ p : F)
theorem matrixOfUnitsEdgeVec_def [MonoidWithZero F] (γ : Fin 2 × (κ × ZMod P) → Fˣ) :
    matrixOfUnitsEdgeVec Pa γ = matrixOfEdgeVec Pa fun p ↦ (γ p : F) := by rfl
@[simp, grind =] theorem matrixOfUnitsEdgeVec_apply [MonoidWithZero F]
    (γ : Fin 2 × (κ × ZMod P) → Fˣ) (p : Fin 2 × ZMod P) (q : κ × ZMod P) :
    matrixOfUnitsEdgeVec Pa γ p q = if Pa p.1 q.1 q.2 = p.2 then (γ (p.1, q) : F) else 0 := by rfl
@[simp] theorem hasBinarySupport_matrixOfUnitsEdgeVec [MonoidWithZero F] [Nontrivial F]
    (γ : Fin 2 × (κ × ZMod P) → Fˣ) :
    HasBinarySupport (expandPermArray Pa) (matrixOfUnitsEdgeVec Pa γ) :=
  (hasBinarySupport_matrixOfEdgeVec_iff Pa _).mpr fun p ↦ Units.ne_zero (γ p)
end
/-- Flattened 1D edge-vector index map (`main.tex:791–796`). -/
def flatEdgeIndex (P L i j : ℕ) : ℕ := if i < P then j else j + P * L
theorem flatEdgeIndex_def (P L i j : ℕ) :
    flatEdgeIndex P L i j = if i < P then j else j + P * L := by rfl
@[simp, grind =] theorem flatEdgeIndex_apply (P L i j : ℕ) :
    flatEdgeIndex P L i j = if i < P then j else j + P * L := by rfl
/-- Concrete index check (`main.tex:801–805`): $P=8,L=6$, $(1,12)\mapsto 12$, $(9,12)\mapsto 60$. -/
theorem example_flatEdgeIndex_eight_six : flatEdgeIndex 8 6 1 12 = 12 ∧
    flatEdgeIndex 8 6 9 12 = 60 ∧ (0 : Fin 2).val * (8 * 6) + 12 = 12 ∧
    (1 : Fin 2).val * (8 * 6) + 12 = 60 := by decide
end EdgeVector
/-! ### 2. Primitive Elements, Discrete Logarithm, and Example 5 -/
section DiscreteLog
/-- A unit `α : Fˣ` of `F` is a primitive element (`main.tex:807`) if it z-generates `Fˣ`. -/
def IsPrimitiveElement {F : Type*} [Field F] (α : Fˣ) : Prop := ∀ u : Fˣ, u ∈ Subgroup.zpowers α
theorem isPrimitiveElement_def {F : Type*} [Field F] (α : Fˣ) :
    IsPrimitiveElement α = ∀ u : Fˣ, u ∈ Subgroup.zpowers α := by rfl
@[grind =] theorem isPrimitiveElement_iff {F : Type*} [Field F] (α : Fˣ) :
    IsPrimitiveElement α ↔ ∀ u : Fˣ, u ∈ Subgroup.zpowers α := by rfl
theorem isPrimitiveElement_iff_powers {F : Type*} [Field F] [Finite F] (α : Fˣ) :
    IsPrimitiveElement α ↔ ∀ u : Fˣ, u ∈ Submonoid.powers α := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ Submonoid.powers_le.mpr (Subgroup.mem_zpowers α) (h u)⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ((isPrimitiveElement_iff α).mp h u)
  exact ⟨(k % orderOf α).toNat, by dsimp only; rw [← zpow_natCast, Int.toNat_of_nonneg
    (Int.emod_nonneg k (Int.natCast_pos.mpr (isOfFinOrder_of_finite α).orderOf_pos).ne'),
    zpow_mod_orderOf]⟩
variable {ι F : Type*} [Field F] [Fintype F] {α : Fˣ}
theorem isPrimitiveElement_iff_orderOf_eq (α : Fˣ) :
    IsPrimitiveElement α ↔ orderOf α = Fintype.card F - 1 := by classical
  have ht : IsPrimitiveElement α ↔ Subgroup.zpowers α = ⊤ :=
    ⟨fun h ↦ eq_top_iff.mpr fun u _ ↦ h u, fun h u ↦ h ▸ Subgroup.mem_top u⟩
  rw [ht, ← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, Nat.card_eq_fintype_card,
    Fintype.card_units]
/-- If `α : Fˣ` is primitive in `F`, then `k ↦ α ^ k.val : ZMod (|F| - 1) → Fˣ` is bijective. -/
theorem bijective_pow_zmod_of_isPrimitiveElement (hα : IsPrimitiveElement α) :
    Function.Bijective (fun k : ZMod (Fintype.card F - 1) ↦ α ^ k.val) := by
  have : NeZero (Fintype.card F - 1) := ⟨by have := Fintype.one_lt_card (α := F); omega⟩
  have hord : orderOf α = Fintype.card F - 1 := (isPrimitiveElement_iff_orderOf_eq α).mp hα
  refine ⟨fun k₁ k₂ hk ↦ ZMod.val_injective _ ?_, fun u ↦ ?_⟩
  · have hm := pow_eq_pow_iff_modEq.mp hk
    rwa [hord, Nat.ModEq, Nat.mod_eq_of_lt k₁.val_lt, Nat.mod_eq_of_lt k₂.val_lt] at hm
  · obtain ⟨n, rfl⟩ := (isPrimitiveElement_iff_powers α).mp hα u
    exact ⟨n, by dsimp only; rw [ZMod.val_natCast, ← hord, pow_mod_orderOf]⟩
/-- Discrete log $\log_\alpha : F^\times \to \mathrm{ZMod}(|F| - 1)$ (`\eqref{235116_14Jun25}`). -/
noncomputable def discreteLog (hα : IsPrimitiveElement α) (u : Fˣ) : ZMod (Fintype.card F - 1) :=
  (Equiv.ofBijective _ (bijective_pow_zmod_of_isPrimitiveElement hα)).symm u
section
variable (hα : IsPrimitiveElement α)
theorem discreteLog_def (u : Fˣ) : discreteLog hα u =
    (Equiv.ofBijective _ (bijective_pow_zmod_of_isPrimitiveElement hα)).symm u := by rfl
@[simp] theorem pow_val_discreteLog (u : Fˣ) : α ^ (discreteLog hα u).val = u :=
  (Equiv.ofBijective _ (bijective_pow_zmod_of_isPrimitiveElement hα)).apply_symm_apply u
theorem discreteLog_injective : Function.Injective (discreteLog hα) :=
  (Equiv.ofBijective _ (bijective_pow_zmod_of_isPrimitiveElement hα)).symm.injective
theorem discreteLog_natPow (n : ℕ) : discreteLog hα (α ^ n) = (n : ZMod (Fintype.card F - 1)) := by
  have : NeZero (Fintype.card F - 1) := ⟨by have := Fintype.one_lt_card (α := F); omega⟩
  rw [discreteLog_def, Equiv.symm_apply_eq]; change α ^ n = α ^ (n : ZMod (Fintype.card F - 1)).val
  rw [ZMod.val_natCast, ← (isPrimitiveElement_iff_orderOf_eq α).mp hα, pow_mod_orderOf]
@[simp] theorem discreteLog_one : discreteLog hα 1 = 0 := by simpa using discreteLog_natPow hα 0
theorem discreteLog_self : discreteLog hα α = 1 := by simpa using discreteLog_natPow hα 1
@[simp] theorem discreteLog_mul (u v : Fˣ) :
    discreteLog hα (u * v) = discreteLog hα u + discreteLog hα v := by
  have : NeZero (Fintype.card F - 1) := ⟨by have := Fintype.one_lt_card (α := F); omega⟩
  conv_lhs => rw [← pow_val_discreteLog hα u, ← pow_val_discreteLog hα v, ← pow_add]
  rw [discreteLog_natPow, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
@[simp] theorem discreteLog_inv (u : Fˣ) : discreteLog hα u⁻¹ = -discreteLog hα u :=
  eq_neg_of_add_eq_zero_left (by rw [← discreteLog_mul, inv_mul_cancel, discreteLog_one])
@[simp] theorem discreteLog_div (u v : Fˣ) :
    discreteLog hα (u / v) = discreteLog hα u - discreteLog hα v := by
  rw [div_eq_mul_inv, discreteLog_mul, discreteLog_inv, sub_eq_add_neg]
theorem discreteLog_zpow (e : ℤ) : discreteLog hα (α ^ e) = (e : ZMod (Fintype.card F - 1)) := by
  cases e <;> simp [discreteLog_natPow, zpow_negSucc]
theorem discreteLog_prod (s : Finset ι) (w : ι → Fˣ) :
    discreteLog hα (∏ i ∈ s, w i) = ∑ i ∈ s, discreteLog hα (w i) := by
  induction s using Finset.cons_induction <;> simp_all [Finset.prod_cons, Finset.sum_cons]
@[simp] theorem discreteLog_eq_zero_iff (u : Fˣ) : discreteLog hα u = 0 ↔ u = 1 := by
  rw [← discreteLog_one hα, (discreteLog_injective hα).eq_iff]
/-- Coordinatewise logarithmic vector $\log \underline{\gamma}$ (`\eqref{235116_14Jun25}`). -/
noncomputable def logEdgeVec (γ : ι → Fˣ) : ι → ZMod (Fintype.card F - 1) :=
  fun i ↦ discreteLog hα (γ i)
theorem logEdgeVec_def (γ : ι → Fˣ) : logEdgeVec hα γ = fun i ↦ discreteLog hα (γ i) := by rfl
@[simp, grind =] theorem logEdgeVec_apply (γ : ι → Fˣ) (i : ι) :
    logEdgeVec hα γ i = discreteLog hα (γ i) := by rfl
end
end DiscreteLog
/-- Canonical primitive unit $\alpha \in \mathbb{F}_4^\times$ (`gf4.gen`). -/
noncomputable def gf4GenUnit : (AdjoinRoot gf4PrimitivePoly)ˣ := Units.mk0 gf4.gen gf4_gen_ne_zero
theorem gf4GenUnit_def : gf4GenUnit = Units.mk0 gf4.gen gf4_gen_ne_zero := by rfl
@[simp, grind =] theorem val_gf4GenUnit : (gf4GenUnit : AdjoinRoot gf4PrimitivePoly) = gf4.gen := by
  simp [gf4GenUnit]
theorem isPrimitiveElement_gf4GenUnit : IsPrimitiveElement gf4GenUnit := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [isPrimitiveElement_iff_orderOf_eq, card_adjoinRoot_gf4PrimitivePoly]
  exact orderOf_eq_prime (Units.ext (by simpa using gf4_gen_pow_three))
    (fun h ↦ gf4_gen_ne_one (congrArg Units.val h))
theorem gf8_gen_ne_zero : gf8.gen ≠ 0 := fun h ↦ by
  have h1 := gf8_companionRep_pow.2.1; rw [pow_one, h, map_zero] at h1
  exact absurd (congr_fun (congr_fun h1 ⟨0, by decide⟩) ⟨2, by decide⟩) (by decide)
/-- Canonical primitive unit $\alpha \in \mathbb{F}_8^\times$ (`gf8.gen`). -/
noncomputable def gf8GenUnit : (AdjoinRoot gf8PrimitivePoly)ˣ := Units.mk0 gf8.gen gf8_gen_ne_zero
theorem gf8GenUnit_def : gf8GenUnit = Units.mk0 gf8.gen gf8_gen_ne_zero := by rfl
@[simp, grind =] theorem val_gf8GenUnit : (gf8GenUnit : AdjoinRoot gf8PrimitivePoly) = gf8.gen := by
  simp [gf8GenUnit]
theorem isPrimitiveElement_gf8GenUnit : IsPrimitiveElement gf8GenUnit := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; have h1 := gf8_companionRep_pow.2.1; rw [pow_one] at h1
  rw [isPrimitiveElement_iff_orderOf_eq, card_adjoinRoot_gf8PrimitivePoly]
  refine orderOf_eq_prime (Units.ext (companionRep_injective gf8 (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, val_gf8GenUnit, h1]
    ext i j; fin_cases i <;> fin_cases j <;> decide))) fun h ↦ ?_
  rw [show gf8.gen = 1 from congrArg Units.val h, map_one] at h1
  exact absurd (congr_fun (congr_fun h1 ⟨0, by decide⟩) ⟨0, by decide⟩) (by decide)
private def gf256CompanionMatrix : Matrix (Fin gf256.dim) (Fin gf256.dim) (ZMod 2) :=
  Matrix.of fun i j ↦ if j.val < 7 then (if i.val = j.val + 1 then 1 else 0)
    else (![1, 0, 1, 1, 1, 0, 0, 0] : Fin gf256.dim → ZMod 2) i
private lemma companionRep_gf256_gen : companionRep gf256 gf256.gen = gf256CompanionMatrix := by
  have hdim : gf256.dim = 8 := gf256_dim; ext i j
  rw [congrFun (companionRep_gen_col gf256 j) i, gf256CompanionMatrix, Matrix.of_apply]
  have hjlt : j.val < 8 := hdim ▸ j.isLt; by_cases hj : j.val < 7
  · rw [ite_eq_left hj, coordVecV_gen_pow gf256 (by omega)]; fin_cases j <;> fin_cases i <;> rfl
  · rw [ite_eq_right hj, show j.val = 7 by omega, show 7 + 1 = 8 by rfl,
      gf256_coordVecV_gen_pow_eight]
theorem gf256_gen_ne_zero : gf256.gen ≠ 0 := fun h ↦ by
  have hc := companionRep_gf256_gen; rw [h, map_zero] at hc
  exact absurd (congr_fun (congr_fun hc ⟨1, by decide⟩) ⟨0, by decide⟩) (by decide)
private lemma gf256CompanionMatrix_pows :
    gf256CompanionMatrix ^ 85 ≠ 1 ∧ gf256CompanionMatrix ^ 51 ≠ 1 ∧
      gf256CompanionMatrix ^ 15 ≠ 1 ∧ gf256CompanionMatrix ^ 255 = 1 := by
  have hc : let A := gf256CompanionMatrix; let A2 := A * A; let A4 := A2 * A2; let A8 := A4 * A4
      let A16 := A8 * A8; let A32 := A16 * A16; let A64 := A32 * A32; let B85 := A * A4 * A16 * A64
      B85 ≠ 1 ∧ A * A2 * A16 * A32 ≠ 1 ∧ A * A2 * A4 * A8 ≠ 1 ∧ B85 * B85 * B85 = 1 := by decide
  obtain ⟨h85, h51, h15, h255⟩ := hc; set A := gf256CompanionMatrix
  have hsq (n : ℕ) : A ^ n * A ^ n = A ^ (n + n) := (pow_add A n n).symm
  simp only [← sq A, hsq] at h85 h51 h15 h255
  have hp (n a b c : ℕ) (h : n = 1 + a + b + c) : A ^ n = A * A ^ a * A ^ b * A ^ c := by
    subst h; simp only [pow_add, pow_one]
  exact ⟨hp 85 4 16 64 rfl ▸ h85, hp 51 2 16 32 rfl ▸ h51, hp 15 2 4 8 rfl ▸ h15, by
    rw [show 255 = 85 + 85 + 85 by rfl, pow_add, pow_add, hp 85 4 16 64 rfl]; exact h255⟩
theorem gf256_gen_pow_255 : gf256.gen ^ 255 = 1 := companionRep_injective gf256 (by
  rw [map_pow, map_one, companionRep_gf256_gen]; exact gf256CompanionMatrix_pows.2.2.2)
/-- Canonical primitive unit $\alpha \in \mathbb{F}_{256}^\times$ (`gf256.gen`). -/
noncomputable def gf256GenUnit : (AdjoinRoot gf256PrimitivePoly)ˣ :=
  Units.mk0 gf256.gen gf256_gen_ne_zero
theorem gf256GenUnit_def : gf256GenUnit = Units.mk0 gf256.gen gf256_gen_ne_zero := by rfl
@[simp, grind =] theorem val_gf256GenUnit :
    (gf256GenUnit : AdjoinRoot gf256PrimitivePoly) = gf256.gen := by simp [gf256GenUnit]
theorem isPrimitiveElement_gf256GenUnit : IsPrimitiveElement gf256GenUnit := by
  rw [isPrimitiveElement_iff_orderOf_eq, card_adjoinRoot_gf256PrimitivePoly,
    show 256 - 1 = 255 by rfl]
  refine orderOf_eq_of_pow_and_pow_div_prime (Units.ext (by simpa using gf256_gen_pow_255))
    fun p hp hdvd h1 ↦ ?_
  have chk {q} (hq : Nat.Prime q) (hd : p ∣ q) (hne : gf256CompanionMatrix ^ (255 / q) ≠ 1) :
      False := by rw [(Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one] at h1; exact hne (by
    rw [← companionRep_gf256_gen, ← map_pow, show gf256.gen ^ (255 / q) = 1 by
      simpa using congrArg Units.val h1, map_one])
  rw [show (255 : ℕ) = 3 * (5 * 17) by rfl] at hdvd; rcases hp.dvd_mul.mp hdvd with h3 | h85
  · exact chk (by decide) h3 gf256CompanionMatrix_pows.1
  · exact (hp.dvd_mul.mp h85).elim (chk (by decide) · gf256CompanionMatrix_pows.2.1)
      (chk (by decide) · gf256CompanionMatrix_pows.2.2.1)
/-- **Example 5 (`\label{035757_2Jun25}`, `main.tex:956–969`)**: $\mathbb{F}_{256}$ cancellation. -/
theorem example5_gf256_orthogonality : gf256.gen ^ 200 * gf256.gen ^ 62 = gf256.gen ^ 7 ∧
    gf256.gen ^ 238 * gf256.gen ^ 24 = gf256.gen ^ 7 ∧
    gf256.gen ^ 200 * gf256.gen ^ 62 + gf256.gen ^ 238 * gf256.gen ^ 24 = 0 := by
  have hp a b (h : a + b = 255 + 7) : gf256.gen ^ a * gf256.gen ^ b = gf256.gen ^ 7 := by
    rw [← pow_add, h, pow_add, gf256_gen_pow_255, one_mul]
  exact ⟨hp 200 62 rfl, hp 238 24 rfl, by rw [hp 200 62 rfl, hp 238 24 rfl,
    ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]⟩
/-! ### 3. Column Restriction, Cycle Subcode $N(\tilde{C}; H)$, and Cycle Determinant/Kernel -/
section CycleSubcode
variable {M N F : Type*}
section
variable (K : Set N) [DecidablePred (· ∈ K)] [Zero F]
/-- Vector restriction $\underline{\xi}_K$ zeroing out coordinates outside `K` (`main.tex:1415`). -/
def colRestrictVec (ξ : N → F) : N → F := fun j ↦ if j ∈ K then ξ j else 0
theorem colRestrictVec_def (ξ : N → F) :
    colRestrictVec K ξ = fun j ↦ if j ∈ K then ξ j else 0 := by rfl
@[simp, grind =] theorem colRestrictVec_apply (ξ : N → F) (j : N) :
    colRestrictVec K ξ j = if j ∈ K then ξ j else 0 := by rfl
@[simp] theorem colRestrictVec_idem (ξ : N → F) :
    colRestrictVec K (colRestrictVec K ξ) = colRestrictVec K ξ := by
  ext j; simp only [colRestrictVec_apply]; split_ifs <;> rfl
/-- Column-restricted matrix $H_K$ zeroing out columns outside `K` (`main.tex:1414`). -/
def colRestrictMatrix (H : Matrix M N F) : Matrix M N F :=
  Matrix.of fun i j ↦ if j ∈ K then H i j else 0
theorem colRestrictMatrix_def (H : Matrix M N F) :
    colRestrictMatrix K H = Matrix.of fun i j ↦ if j ∈ K then H i j else 0 := by rfl
@[simp, grind =] theorem colRestrictMatrix_apply (H : Matrix M N F) (i : M) (j : N) :
    colRestrictMatrix K H i j = if j ∈ K then H i j else 0 := by rfl
end
section
variable (K : Set N) [DecidablePred (· ∈ K)] [Fintype N] [NonUnitalNonAssocSemiring F]
@[simp] theorem mulVec_colRestrictMatrix (H : Matrix M N F) (ξ : N → F) :
    (colRestrictMatrix K H).mulVec ξ = H.mulVec (colRestrictVec K ξ) := by
  ext i; simp only [Matrix.mulVec, dotProduct, colRestrictMatrix_apply, colRestrictVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
theorem mulVec_colRestrictMatrix_colRestrictVec (H : Matrix M N F) (ξ : N → F) :
    (colRestrictMatrix K H).mulVec (colRestrictVec K ξ) = H.mulVec (colRestrictVec K ξ) := by
  rw [mulVec_colRestrictMatrix, colRestrictVec_idem]
end
/-- Cycle subcode $N(K; H) \le F^N$ (`\eqref{042010_2Jun25}`, `main.tex:1417–1422`). -/
def cycleSubcode [Fintype N] [CommSemiring F] (K : Set N) (H : Matrix M N F) :
    Submodule F (N → F) where
  carrier := {η : N → F | (∀ j, j ∉ K → η j = 0) ∧ H.mulVec η = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, Matrix.mulVec_zero H⟩
  add_mem' ha hb := ⟨fun j hj ↦ by simp [ha.1 j hj, hb.1 j hj],
    by rw [Matrix.mulVec_add, ha.2, hb.2, add_zero]⟩
  smul_mem' c _ ha := ⟨fun j hj ↦ by simp [ha.1 j hj], by rw [Matrix.mulVec_smul, ha.2, smul_zero]⟩
@[simp, grind =] theorem mem_cycleSubcode_iff [Fintype N] [CommSemiring F]
    {K : Set N} {H : Matrix M N F} {η : N → F} :
    η ∈ cycleSubcode K H ↔ (∀ j, j ∉ K → η j = 0) ∧ H.mulVec η = 0 := by rfl
/-- Equivalence with column-restricted vectors (`\eqref{042010_2Jun25}`). -/
theorem mem_cycleSubcode_iff_exists_colRestrictVec [Fintype N] [CommSemiring F] (K : Set N)
    [DecidablePred (· ∈ K)] (H : Matrix M N F) (η : N → F) :
    η ∈ cycleSubcode K H ↔ ∃ ξ : N → F, colRestrictVec K ξ = η ∧
      (colRestrictMatrix K H).mulVec (colRestrictVec K ξ) = 0 := by
  rw [mem_cycleSubcode_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ξ, hξ, hker⟩ ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
  · have hη : colRestrictVec K η = η := by ext j; by_cases hj : j ∈ K <;> simp [hj, h.1]
    exact ⟨η, hη, by rw [mulVec_colRestrictMatrix_colRestrictVec, hη, h.2]⟩
  · rw [← hξ, colRestrictVec_apply, ite_eq_right hj]
  · rwa [mulVec_colRestrictMatrix_colRestrictVec, hξ] at hker
theorem cycleSubcode_le_checkedBy [Fintype N] [Field F] (K : Set N) (H : Matrix M N F) :
    cycleSubcode K H ≤ H.checkedBy := fun _ hη ↦ Matrix.mem_checkedBy_iff.mpr hη.2
/-- `H.mulVec η` on `rowEmb` agrees with `(H.submatrix rowEmb colEmb).mulVec (η ∘ colEmb)`. -/
theorem submatrix_mulVec_comp_of_support_subset {ρ₀ κ₀ : Type*} [Fintype N] [Fintype κ₀]
    [Semiring F] (H : Matrix M N F) (rowEmb : ρ₀ ↪ M) (colEmb : κ₀ ↪ N) (η : N → F)
    (hsupp : ∀ q, q ∉ Set.range colEmb → η q = 0) :
    (H.submatrix rowEmb colEmb).mulVec (η ∘ colEmb) = fun u ↦ H.mulVec η (rowEmb u) := by classical
  ext u; simp only [Matrix.mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  exact (Finset.sum_map Finset.univ colEmb fun q ↦ H (rowEmb u) q * η q).symm.trans <|
    Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by simp [hsupp q (by simpa using hq)]
/-- `H.mulVec η = 0` iff `(H.submatrix rowEmb colEmb).mulVec (η ∘ colEmb) = 0` (`main.tex:1443`). -/
theorem mulVec_eq_zero_iff_submatrix_mulVec_eq_zero {ρ₀ κ₀ : Type*} [Fintype N] [Fintype κ₀]
    [Semiring F] (H : Matrix M N F) (rowEmb : ρ₀ ↪ M) (colEmb : κ₀ ↪ N) (η : N → F)
    (hsupp : ∀ q, q ∉ Set.range colEmb → η q = 0)
    (hcol : ∀ (p : M) (v : κ₀), H p (colEmb v) ≠ 0 → p ∈ Set.range rowEmb) :
    H.mulVec η = 0 ↔ (H.submatrix rowEmb colEmb).mulVec (η ∘ colEmb) = 0 := by
  rw [submatrix_mulVec_comp_of_support_subset H rowEmb colEmb η hsupp]
  refine ⟨fun h ↦ by ext u; simp [h], fun h ↦ ?_⟩; ext p; by_cases hp : p ∈ Set.range rowEmb
  · obtain ⟨u, rfl⟩ := hp; exact congrFun h u
  · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun q _ ↦ (Classical.em (q ∈ Set.range colEmb)).elim
      (fun ⟨v, hv⟩ ↦ by subst hv; rw [by_contra fun hne ↦ hp (hcol p v hne), zero_mul])
      (fun hq ↦ by rw [hsupp q hq, mul_zero])
end CycleSubcode
section UTCBCSubmatrixNonbinary
variable {m : ℕ} {F : Type*}
section
variable [Zero F] (k : ZMod m) (γ₀ γ₁ γ₂ γ₃ : ZMod m → F)
/-- Non-binary $2m \times 2m$ UTCBC cycle submatrix (`\eqref{151512_2Jun25}`). -/
def utcbcSubmatrixNonbinary : Matrix (ZMod m ⊕ ZMod m) (ZMod m ⊕ ZMod m) F :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j => if i = j then γ₀ i else 0
    | Sum.inl i, Sum.inr j => if i + j = k then γ₁ i else 0
    | Sum.inr i, Sum.inl j => if i = j then γ₃ (i - 1) else 0
    | Sum.inr i, Sum.inr j => if i + j = k + 1 then γ₂ (i - 1) else 0
theorem utcbcSubmatrixNonbinary_def : utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃ =
    Matrix.of fun u v ↦ match u, v with
      | Sum.inl i, Sum.inl j => if i = j then γ₀ i else 0
      | Sum.inl i, Sum.inr j => if i + j = k then γ₁ i else 0
      | Sum.inr i, Sum.inl j => if i = j then γ₃ (i - 1) else 0
      | Sum.inr i, Sum.inr j => if i + j = k + 1 then γ₂ (i - 1) else 0 := by rfl
@[simp, grind =] theorem utcbcSubmatrixNonbinary_inl_inl (i j : ZMod m) :
    utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃ (Sum.inl i) (Sum.inl j) =
    if i = j then γ₀ i else 0 := by rfl
@[simp, grind =] theorem utcbcSubmatrixNonbinary_inl_inr (i j : ZMod m) :
    utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃ (Sum.inl i) (Sum.inr j) =
    if i + j = k then γ₁ i else 0 := by rfl
@[simp, grind =] theorem utcbcSubmatrixNonbinary_inr_inl (i j : ZMod m) :
    utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃ (Sum.inr i) (Sum.inl j) =
    if i = j then γ₃ (i - 1) else 0 := by rfl
@[simp, grind =] theorem utcbcSubmatrixNonbinary_inr_inr (i j : ZMod m) :
    utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃ (Sum.inr i) (Sum.inr j) =
    if i + j = k + 1 then γ₂ (i - 1) else 0 := by rfl
end
private def utcbcPermEven (k : ZMod m) : Equiv.Perm (ZMod m ⊕ ZMod m) where
  toFun | Sum.inl s => Sum.inl s | Sum.inr j => Sum.inr (k + 1 - j)
  invFun | Sum.inl s => Sum.inl s | Sum.inr j => Sum.inr (k + 1 - j)
  left_inv | Sum.inl _ => rfl | Sum.inr _ => congrArg Sum.inr (by ring)
  right_inv | Sum.inl _ => rfl | Sum.inr _ => congrArg Sum.inr (by ring)
private def utcbcPermOdd (k : ZMod m) : Equiv.Perm (ZMod m ⊕ ZMod m) where
  toFun | Sum.inl s => Sum.inr s | Sum.inr j => Sum.inl (k - j)
  invFun | Sum.inl i => Sum.inr (k - i) | Sum.inr s => Sum.inl s
  left_inv | Sum.inl _ => rfl | Sum.inr _ => congrArg Sum.inr (by ring)
  right_inv | Sum.inl _ => congrArg Sum.inl (by ring) | Sum.inr _ => rfl
private lemma eq_utcbcPerm_of_allowed [NeZero m] (k : ZMod m) (σ : Equiv.Perm (ZMod m ⊕ ZMod m))
    (hL : ∀ s, σ (Sum.inl s) = Sum.inl s ∨ σ (Sum.inl s) = Sum.inr s)
    (hR : ∀ j, σ (Sum.inr j) = Sum.inl (k - j) ∨ σ (Sum.inr j) = Sum.inr (k + 1 - j)) :
    σ = utcbcPermEven k ∨ σ = utcbcPermOdd k := by
  rcases hL 0 with h0 | h0
  · have st s (hs : σ (Sum.inl s) = Sum.inl s) : σ (Sum.inl (s + 1)) = Sum.inl (s + 1) := by
      have hr := (hR (k - s)).elim
        (fun h ↦ nomatch σ.injective ((sub_sub_cancel k s ▸ h).trans hs.symm))
        (fun h ↦ by rwa [show k + 1 - (k - s) = s + 1 by ring] at h)
      exact (hL (s + 1)).resolve_right fun h ↦ nomatch σ.injective (h.trans hr.symm)
    have hn (n : ℕ) : σ (Sum.inl (n : ZMod m)) = Sum.inl (n : ZMod m) := Nat.rec (by simpa)
      (fun _ ih ↦ by simpa [Nat.cast_succ] using st _ ih) n
    exact Or.inl (Equiv.ext (Sum.rec (fun s ↦ by simpa [utcbcPermEven] using hn s.val) fun j ↦
      (hR j).resolve_left fun h ↦ nomatch σ.injective (h.trans (show σ (Sum.inl (k - j)) =
        Sum.inl (k - j) by simpa using hn (k - j).val).symm)))
  · have st s (hs : σ (Sum.inl s) = Sum.inr s) : σ (Sum.inl (s - 1)) = Sum.inr (s - 1) := by
      have hr := (hR (k + 1 - s)).elim (fun h ↦ by rwa [show k - (k + 1 - s) = s - 1 by ring] at h)
        (fun h ↦ nomatch σ.injective ((sub_sub_cancel (k + 1) s ▸ h).trans hs.symm))
      exact (hL (s - 1)).resolve_left fun h ↦ nomatch σ.injective (h.trans hr.symm)
    have hn (n : ℕ) : σ (Sum.inl (-n : ZMod m)) = Sum.inr (-n : ZMod m) := Nat.rec (by simpa)
      (fun _ ih ↦ by simpa [Nat.cast_succ, neg_add_rev, sub_eq_add_neg, add_comm] using st _ ih) n
    exact Or.inr (Equiv.ext (Sum.rec (fun s ↦ by simpa [utcbcPermOdd] using hn (-s).val) fun j ↦
      (hR j).resolve_right fun h ↦ nomatch σ.injective (h.trans (show σ (Sum.inl (k + 1 - j)) =
        Sum.inr (k + 1 - j) by simpa using hn (-(k + 1 - j)).val).symm)))
/-- **UTCBC Cycle Determinant (`\eqref{184118_30May25}`)**: $\det$ formula in char 2. -/
theorem det_utcbcSubmatrixNonbinary [NeZero m] [CommRing F] [CharP F 2]
    (k : ZMod m) (γ₀ γ₁ γ₂ γ₃ : ZMod m → F) : (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃).det =
      (∏ s : ZMod m, γ₀ s * γ₂ s) + (∏ s : ZMod m, γ₁ s * γ₃ s) := by classical
  set M := utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃
  have hus (u : ℤˣ) (x : F) : u • x = x := by rcases Int.units_eq_one_or u with rfl | rfl <;>
    [simp; (change (-1 : ℤ) • x = x; rw [neg_one_zsmul, CharTwo.neg_eq])]
  rw [Matrix.det_apply]; simp_rw [hus]
  have hne : utcbcPermEven k ≠ utcbcPermOdd k := fun h ↦ nomatch DFunLike.congr_fun h (Sum.inl 0)
  have hsub σ (hσ : σ ∉ ({utcbcPermEven k, utcbcPermOdd k} : Finset _)) :
      (∏ x : ZMod m ⊕ ZMod m, M (σ x) x) = 0 := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ; by_contra hprod
    have hall x : M (σ x) x ≠ 0 := fun hx ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ x) hx)
    refine (eq_utcbcPerm_of_allowed k σ (fun s ↦ ?_) (fun j ↦ ?_)).elim hσ.1 hσ.2
    · rcases hcs : σ (Sum.inl s) with i | i
      · exact Or.inl (congrArg Sum.inl (by_contra fun h ↦ hall (Sum.inl s) (by simp [M, hcs, h])))
      · exact Or.inr (congrArg Sum.inr (by_contra fun h ↦ hall (Sum.inl s) (by simp [M, hcs, h])))
    · rcases hcj : σ (Sum.inr j) with i | i
      · exact Or.inl (congrArg Sum.inl (eq_sub_of_add_eq (by_contra fun h ↦
          hall (Sum.inr j) (by simp [M, hcj, h]))))
      · exact Or.inr (congrArg Sum.inr (eq_sub_of_add_eq (by_contra fun h ↦
          hall (Sum.inr j) (by simp [M, hcj, h]))))
  have p0 s : M (utcbcPermEven k (Sum.inl s)) (Sum.inl s) = γ₀ s := by simp [M, utcbcPermEven]
  have p2 j : M (utcbcPermEven k (Sum.inr j)) (Sum.inr j) = γ₂ (Equiv.subLeft k j) := by
    simp [M, utcbcPermEven, show k + 1 - j + j = k + 1 by ring, show k + 1 - j - 1 = k - j by ring]
  have p3 s : M (utcbcPermOdd k (Sum.inl s)) (Sum.inl s) = γ₃ (Equiv.subRight 1 s) := by
    simp [M, utcbcPermOdd]
  have p1 j : M (utcbcPermOdd k (Sum.inr j)) (Sum.inr j) = γ₁ (Equiv.subLeft k j) := by
    simp [M, utcbcPermOdd, show k - j + j = k by ring]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun σ _ ↦ hsub σ), Finset.sum_pair hne]
  congr 1 <;> rw [Fintype.prod_sum_type]
  · simp_rw [p0, p2, Equiv.prod_comp (Equiv.subLeft k) γ₂, ← Finset.prod_mul_distrib]
  · simp_rw [p3, p1, Equiv.prod_comp (Equiv.subRight (1 : ZMod m)) γ₃,
      Equiv.prod_comp (Equiv.subLeft k) γ₁, mul_comm, ← Finset.prod_mul_distrib]
/-- **Kernel Triviality (`main.tex:1466–1468, 2919`)**: $\ker \tilde{C} = \bot \iff \det \ne 0$. -/
theorem ker_utcbcSubmatrixNonbinary_eq_bot_iff [NeZero m] [Field F] [CharP F 2]
    (k : ZMod m) (γ₀ γ₁ γ₂ γ₃ : ZMod m → F) :
    LinearMap.ker (Matrix.mulVecLin (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃)) = ⊥ ↔
      (∏ s : ZMod m, γ₀ s * γ₂ s) + (∏ s : ZMod m, γ₁ s * γ₃ s) ≠ 0 := by classical
  rw [Submodule.eq_bot_iff, ← det_utcbcSubmatrixNonbinary, ne_eq,
    ← Matrix.exists_mulVec_eq_zero_iff (M := utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃)]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, not_exists, not_and]
  exact ⟨fun h v hv hm ↦ hv (h v hm), fun h v hm ↦ by_contra (h v · hm)⟩
private noncomputable def utcbcKernelProfile [Field F] (k : ZMod m)
    (γ₀ γ₁ γ₂ γ₃ : ZMod m → F) : ZMod m ⊕ ZMod m → F
  | Sum.inl s => ∏ t ∈ Finset.range s.val,
      (γ₀ (t : ZMod m) * γ₂ (t : ZMod m)) / (γ₁ (t : ZMod m) * γ₃ (t : ZMod m))
  | Sum.inr j => (γ₀ (k - j) / γ₁ (k - j)) * ∏ t ∈ Finset.range (k - j).val,
      (γ₀ (t : ZMod m) * γ₂ (t : ZMod m)) / (γ₁ (t : ZMod m) * γ₃ (t : ZMod m))
private lemma eq_smul_utcbcKernelProfile_of_mulVec_eq_zero [NeZero m] [Field F] [CharP F 2]
    (k : ZMod m) (γ₀ γ₁ γ₂ γ₃ : ZMod m → F)
    (hγ : ∀ s : ZMod m, γ₀ s ≠ 0 ∧ γ₁ s ≠ 0 ∧ γ₂ s ≠ 0 ∧ γ₃ s ≠ 0)
    {x : ZMod m ⊕ ZMod m → F} (hx : (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃).mulVec x = 0) :
    x = x (Sum.inl 0) • utcbcKernelProfile k γ₀ γ₁ γ₂ γ₃ := by
  set M := utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃
  have hrow s : x (Sum.inr (k - s)) = (γ₀ s / γ₁ s) * x (Sum.inl s) := by
    have h0 : γ₀ s * x (Sum.inl s) + γ₁ s * x (Sum.inr (k - s)) = 0 := by
      simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul,
        ← eq_sub_iff_add_eq'] using congrFun hx (Sum.inl s)
    rw [div_mul_eq_mul_div, eq_div_iff (hγ s).2.1, mul_comm]; exact (CharTwo.add_eq_zero.mp h0).symm
  have hstep s : x (Sum.inl (s + 1)) = ((γ₀ s * γ₂ s) / (γ₁ s * γ₃ s)) * x (Sum.inl s) := by
    have hk j : s + 1 + j = k + 1 ↔ j = k - s := by
      rw [← eq_sub_iff_add_eq', add_sub_add_right_eq_sub]
    have h0 : γ₃ s * x (Sum.inl (s + 1)) + γ₂ s * x (Sum.inr (k - s)) = 0 := by
      simpa [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul, hk]
        using congrFun hx (Sum.inr (s + 1))
    rw [CharTwo.add_eq_zero, mul_comm (γ₃ s), ← eq_div_iff (hγ s).2.2.2] at h0
    rw [h0, hrow s]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hnat (n : ℕ) : x (Sum.inl (n : ZMod m)) = x (Sum.inl 0) * ∏ t ∈ Finset.range n,
      (γ₀ (t : ZMod m) * γ₂ (t : ZMod m)) / (γ₁ (t : ZMod m) * γ₃ (t : ZMod m)) :=
    Nat.rec (by simp) (fun n ih ↦ by
      rw [Nat.cast_succ, hstep (n : ZMod m), ih, Finset.prod_range_succ]; ring) n
  ext (s | j) <;> simp only [Pi.smul_apply, smul_eq_mul, utcbcKernelProfile]
  · simpa using hnat s.val
  · have hj := hrow (k - j); rw [sub_sub_cancel] at hj
    have hs := hnat (k - j).val; rw [ZMod.natCast_zmod_val] at hs; rw [hj, hs]; ring
section
variable [NeZero m] [Field F] [CharP F 2]
/-- Any nonzero vector `w` in the kernel of `utcbcSubmatrixNonbinary` spans it (`main.tex:1441`). -/
theorem ker_utcbcSubmatrixNonbinary_eq_span_of_mem_ne_zero (k : ZMod m) (γ₀ γ₁ γ₂ γ₃ : ZMod m → F)
    (hγ : ∀ s : ZMod m, γ₀ s ≠ 0 ∧ γ₁ s ≠ 0 ∧ γ₂ s ≠ 0 ∧ γ₃ s ≠ 0) {w : ZMod m ⊕ ZMod m → F}
    (hw_mem : w ∈ LinearMap.ker (Matrix.mulVecLin (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃)))
    (hw_ne : w ≠ 0) : LinearMap.ker (Matrix.mulVecLin (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃)) =
      Submodule.span F {w} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
  have H {y} (hy : y ∈ LinearMap.ker (Matrix.mulVecLin (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃))) :=
    eq_smul_utcbcKernelProfile_of_mulVec_eq_zero k γ₀ γ₁ γ₂ γ₃ hγ (LinearMap.mem_ker.mp hy)
  have hc0 : w (Sum.inl 0) ≠ 0 := fun h0 ↦ hw_ne (by rw [H hw_mem, h0, zero_smul])
  rw [Submodule.mem_span_singleton]; refine ⟨x (Sum.inl 0) * (w (Sum.inl 0))⁻¹, ?_⟩
  nth_rw 2 [H hw_mem]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one, ← H hx]
/-- **Kernel Dimension-One Dichotomy (`main.tex:1442–1445`)**: if $\det = 0$, $\dim\ker = 1$. -/
theorem finrank_ker_utcbcSubmatrixNonbinary_of_det_eq_zero (k : ZMod m) (γ₀ γ₁ γ₂ γ₃ : ZMod m → F)
    (hγ : ∀ s : ZMod m, γ₀ s ≠ 0 ∧ γ₁ s ≠ 0 ∧ γ₂ s ≠ 0 ∧ γ₃ s ≠ 0)
    (hdet : (∏ s : ZMod m, γ₀ s * γ₂ s) + (∏ s : ZMod m, γ₁ s * γ₃ s) = 0) : Module.finrank F
      (LinearMap.ker (Matrix.mulVecLin (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃))) = 1 := by
  have hne : LinearMap.ker (Matrix.mulVecLin (utcbcSubmatrixNonbinary k γ₀ γ₁ γ₂ γ₃)) ≠ ⊥ := by
    rwa [ne_eq, ker_utcbcSubmatrixNonbinary_eq_bot_iff, not_not]
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [ker_utcbcSubmatrixNonbinary_eq_span_of_mem_ne_zero k γ₀ γ₁ γ₂ γ₃ hγ hw_mem hw_ne,
    finrank_span_singleton hw_ne]
end
end UTCBCSubmatrixNonbinary
/-! ### 4. Congruence Matrices $A_{01}, B_{01}, A_2, B_2$ and Appendix D Necessity -/
section CongruenceMatrices
variable {m P : ℕ}
section
variable (R : Type*) [Ring R] {ρ : Type*} (Hr : Matrix ρ ((ZMod m ⊕ ZMod m) × ZMod P) (ZMod 2))
/-- Four-quarter signed lift (`\eqref{152405_18May25}`). -/
def signedQuarterMatrix : Matrix ρ (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) R :=
  Matrix.of fun i p ↦ if Hr i p.2 = 0 then 0 else match p.2.1 with
    | Sum.inl _ => if p.1 = 0 then -1 else 1 | Sum.inr _ => if p.1 = 0 then 1 else -1
theorem signedQuarterMatrix_def : signedQuarterMatrix R Hr = Matrix.of fun i p ↦
    if Hr i p.2 = 0 then 0 else match p.2.1 with
      | Sum.inl _ => if p.1 = 0 then -1 else 1 | Sum.inr _ => if p.1 = 0 then 1 else -1 := by rfl
@[simp, grind =] theorem signedQuarterMatrix_apply (i : ρ)
    (p : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) : signedQuarterMatrix R Hr i p =
      if Hr i p.2 = 0 then 0 else match p.2.1 with
        | Sum.inl _ => if p.1 = 0 then -1 else 1 | Sum.inr _ => if p.1 = 0 then 1 else -1 := by rfl
end
section
variable (R : Type*) [Ring R] (f g : ZMod m → Equiv.Perm (ZMod P))
/-- Coefficient matrix $A_{01}$ for $\log \underline{\gamma}$ (`\eqref{015905_13Feb25}`). -/
def congruenceMatrixA01 : Matrix (Fin 2 × ZMod P) (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) R :=
  signedQuarterMatrix R (expandPermArray (protographPermArrayZ 2 f g))
theorem congruenceMatrixA01_def : congruenceMatrixA01 R f g =
    signedQuarterMatrix R (expandPermArray (protographPermArrayZ 2 f g)) := by rfl
@[simp, grind =] theorem congruenceMatrixA01_apply (i : Fin 2 × ZMod P)
    (p : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) : congruenceMatrixA01 R f g i p =
    signedQuarterMatrix R (expandPermArray (protographPermArrayZ 2 f g)) i p := by rfl
/-- Coefficient matrix $B_{01}$ for $\log \underline{\delta}$ (`\eqref{095733_27May25}`). -/
def congruenceMatrixB01 : Matrix (Fin 2 × ZMod P) (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) R :=
  signedQuarterMatrix R (expandPermArray (protographPermArrayX 2 f g))
theorem congruenceMatrixB01_def : congruenceMatrixB01 R f g =
    signedQuarterMatrix R (expandPermArray (protographPermArrayX 2 f g)) := by rfl
@[simp, grind =] theorem congruenceMatrixB01_apply (i : Fin 2 × ZMod P)
    (p : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) : congruenceMatrixB01 R f g i p =
    signedQuarterMatrix R (expandPermArray (protographPermArrayX 2 f g)) i p := by rfl
/-- Block-row $k = 2$ congruence matrix $A_2$ (`\eqref{160947_1Jun25}`). -/
def congruenceMatrixA2 : Matrix (ZMod P) (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) R :=
  signedQuarterMatrix R (Matrix.of (protographRowVecZ f g 2))
theorem congruenceMatrixA2_def :
    congruenceMatrixA2 R f g = signedQuarterMatrix R (Matrix.of (protographRowVecZ f g 2)) := by rfl
@[simp, grind =] theorem congruenceMatrixA2_apply (r : ZMod P)
    (p : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) : congruenceMatrixA2 R f g r p =
    signedQuarterMatrix R (Matrix.of (protographRowVecZ f g 2)) r p := by rfl
/-- Block-row $k = 2$ congruence matrix $B_2$ (`\eqref{160950_1Jun25}`). -/
def congruenceMatrixB2 : Matrix (ZMod P) (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) R :=
  signedQuarterMatrix R (Matrix.of (protographRowVecX f g 2))
theorem congruenceMatrixB2_def :
    congruenceMatrixB2 R f g = signedQuarterMatrix R (Matrix.of (protographRowVecX f g 2)) := by rfl
@[simp, grind =] theorem congruenceMatrixB2_apply (r : ZMod P)
    (p : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) : congruenceMatrixB2 R f g r p =
    signedQuarterMatrix R (Matrix.of (protographRowVecX f g 2)) r p := by rfl
theorem congruenceMatrixA01_eq_B01_dualPermSeq :
    congruenceMatrixA01 R f g = congruenceMatrixB01 R (dualPermSeq g) (dualPermSeq f) := by
  rw [congruenceMatrixA01_def, congruenceMatrixB01_def,
    protographPermArrayZ_eq_protographPermArrayX_dualPermSeq]
theorem congruenceMatrixA2_eq_B2_dualPermSeq :
    congruenceMatrixA2 R f g = congruenceMatrixB2 R (dualPermSeq g) (dualPermSeq f) := by
  rw [congruenceMatrixA2_def, congruenceMatrixB2_def]
  congr 2; ext r q; exact congrFun (protographRowVecZ_eq_protographRowVecX_dualPermSeq f g 2 r) q
end
section
variable {α : Type*} (h : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
  (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → α)
/-- Clockwise cycle edge label $\delta_0^{(s)}$ in block $(0, L)$ (`\eqref{151512_2Jun25}`). -/
def utcbcCycleEdge₀ (s : ZMod m) : α := δ (0, (Sum.inl s, utcbcColL h k r s))
theorem utcbcCycleEdge₀_def :
    utcbcCycleEdge₀ h k r δ = fun s ↦ δ (0, (Sum.inl s, utcbcColL h k r s)) := by rfl
@[simp, grind =] theorem utcbcCycleEdge₀_apply (s : ZMod m) :
    utcbcCycleEdge₀ h k r δ s = δ (0, (Sum.inl s, utcbcColL h k r s)) := by rfl
/-- Clockwise cycle edge label $\delta_1^{(s)}$ in block $(0, R)$ (`\eqref{151512_2Jun25}`). -/
def utcbcCycleEdge₁ (s : ZMod m) : α := δ (0, (Sum.inr (k - s), utcbcColR h k r (k - s)))
theorem utcbcCycleEdge₁_def :
    utcbcCycleEdge₁ h k r δ = fun s ↦ δ (0, (Sum.inr (k - s), utcbcColR h k r (k - s))) := by rfl
@[simp, grind =] theorem utcbcCycleEdge₁_apply (s : ZMod m) :
    utcbcCycleEdge₁ h k r δ s = δ (0, (Sum.inr (k - s), utcbcColR h k r (k - s))) := by rfl
/-- Clockwise cycle edge label $\delta_2^{(s)}$ in block $(1, R)$ (`\eqref{151512_2Jun25}`). -/
def utcbcCycleEdge₂ (s : ZMod m) : α := δ (1, (Sum.inr (k - s), utcbcColR h k r (k - s)))
theorem utcbcCycleEdge₂_def :
    utcbcCycleEdge₂ h k r δ = fun s ↦ δ (1, (Sum.inr (k - s), utcbcColR h k r (k - s))) := by rfl
@[simp, grind =] theorem utcbcCycleEdge₂_apply (s : ZMod m) :
    utcbcCycleEdge₂ h k r δ s = δ (1, (Sum.inr (k - s), utcbcColR h k r (k - s))) := by rfl
/-- Clockwise cycle edge label $\delta_3^{(s)}$ in block $(1, L)$ (`\eqref{151512_2Jun25}`). -/
def utcbcCycleEdge₃ (s : ZMod m) : α := δ (1, (Sum.inl (s + 1), utcbcColL h k r (s + 1)))
theorem utcbcCycleEdge₃_def :
    utcbcCycleEdge₃ h k r δ = fun s ↦ δ (1, (Sum.inl (s + 1), utcbcColL h k r (s + 1))) := by rfl
@[simp, grind =] theorem utcbcCycleEdge₃_apply (s : ZMod m) :
    utcbcCycleEdge₃ h k r δ s = δ (1, (Sum.inl (s + 1), utcbcColL h k r (s + 1))) := by rfl
end
/-- Non-binary Theorem 4 submatrix bridge for $H_\Delta$ (`main.tex:2898–2910`). -/
theorem submatrix_matrixOfEdgeVec_protographPermArrayZ_utcbc {F : Type*} [Zero F]
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ)))
    (hdist : HasDistinctUTCBCRows f g k) (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → F) :
    (matrixOfEdgeVec (protographPermArrayZ 2 f g) δ).submatrix
        (utcbcRowSumEmbedZ f g k r hdist) (utcbcColEmbedX f g k r) =
      utcbcSubmatrixNonbinary k (utcbcCycleEdge₀ f k r δ) (utcbcCycleEdge₁ g k r δ)
        (utcbcCycleEdge₂ g k r δ) (utcbcCycleEdge₃ f k r δ) := by
  ext (i | i) (j | j) <;> simp only [submatrix_apply, utcbcRowSumEmbedZ_inl, utcbcRowSumEmbedZ_inr,
    utcbcColEmbedX_inl, utcbcColEmbedX_inr, matrixOfEdgeVec_apply, protographPermArrayZ_inl,
    protographPermArrayZ_inr, utcbcSubmatrixNonbinary_inl_inl, utcbcSubmatrixNonbinary_inl_inr,
    utcbcSubmatrixNonbinary_inr_inl, utcbcSubmatrixNonbinary_inr_inr, utcbcCycleEdge₀_apply,
    utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply, utcbcCycleEdge₃_apply, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, neg_sub]
  · simp only [show (g (-j))⁻¹ (utcbcColL f k r j) = utcbcRowL f g k r 0 j by
      simp [utcbcRowL_apply, utcbcColL_apply], (hdist.utcbcRowL_injective 0 r).eq_iff]
    by_cases hij : i = j <;> [(subst hij; simp); simp [hij, Ne.symm hij]]
  · have hR : (f (-j))⁻¹ (utcbcColR g k r j) = utcbcRowL f g k r 0 (k - j) := by
      rw [utcbcRowL_eq_utcbcRowR _ _ _ _ _ _ (hcomm 0 _)]; simp [utcbcRowR_apply, utcbcColR_apply]
    simp only [hR, (hdist.utcbcRowL_injective 0 r).eq_iff]; by_cases hij : k - j = i <;>
      [(subst hij; simp); simp [hij, show i + j ≠ k from fun h ↦ hij (by linear_combination -h)]]
  · simp only [show (g (1 - j))⁻¹ (utcbcColL f k r j) = utcbcRowL f g k r 1 j by
      simp [utcbcRowL_apply, utcbcColL_apply], (hdist.utcbcRowL_injective 1 r).eq_iff]
    by_cases hij : i = j <;> [(subst hij; simp); simp [hij, Ne.symm hij]]
  · have hR : (f (1 - j))⁻¹ (utcbcColR g k r j) = utcbcRowL f g k r 1 (1 + k - j) := by
      rw [utcbcRowL_eq_utcbcRowR f g k r 1 (1 + k - j) (hcomm 1 _)]
      simp [utcbcRowR_apply, utcbcColR_apply, show (1 : ZMod m) + k - (1 + k - j) = j by ring]
    simp only [hR, (hdist.utcbcRowL_injective 1 r).eq_iff]; by_cases hij : 1 + k - j = i <;>
      [(subst hij; simp [show 1 + k - j + j = k + 1 by ring, show k - (1 + k - j - 1) = j by ring]);
       simp [hij, show i + j ≠ k + 1 from fun h ↦ hij (by linear_combination -h)]]
/-- Dual non-binary Theorem 4 submatrix bridge for $H_\Gamma$ via `dualPermSeq`. -/
theorem submatrix_matrixOfEdgeVec_protographPermArrayX_utcbc {F : Type*} [Zero F]
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (g (k - ℓ)) (f (ℓ - (j.val : ZMod m))))
    (hdist : HasDistinctUTCBCRowsZ f g k) (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → F) :
    (matrixOfEdgeVec (protographPermArrayX 2 f g) γ).submatrix
        (utcbcRowSumEmbedZ (dualPermSeq g) (dualPermSeq f) k r
          ((hasDistinctUTCBCRowsZ_iff f g k).mp hdist))
        (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r) =
      utcbcSubmatrixNonbinary k (utcbcCycleEdge₀ (dualPermSeq g) k r γ)
        (utcbcCycleEdge₁ (dualPermSeq f) k r γ) (utcbcCycleEdge₂ (dualPermSeq f) k r γ)
        (utcbcCycleEdge₃ (dualPermSeq g) k r γ) := by
  rw [show protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) by
    simp [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq]]
  refine submatrix_matrixOfEdgeVec_protographPermArrayZ_utcbc (dualPermSeq g) (dualPermSeq f) k r
    (fun j ℓ ↦ by simp only [dualPermSeq_at, neg_sub]; exact (commute_inv_triple (hcomm j ℓ)).1) _ γ
section CongruenceEvaluation
variable [NeZero m] [NeZero P]
/-- Row `r` of `signedQuarterMatrix` on `protographRowVecX` (`\eqref{151702_2Jun25}`). -/
theorem signedQuarterMatrix_protographRowVecX_mulVec_apply (R : Type*) [CommRing R]
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (w : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → R) :
    (signedQuarterMatrix R (Matrix.of (protographRowVecX f g k))).mulVec w r =
      ∑ s : ZMod m, (-utcbcCycleEdge₀ f k r w s + utcbcCycleEdge₁ g k r w s +
        utcbcCycleEdge₃ f k r w s - utcbcCycleEdge₂ g k r w s) := by
  have hsum (e : Equiv.Perm (ZMod P)) (c₀ : R) (v : ZMod P → R) : (∑ c, (if (if e c = r then
      (1 : ZMod 2) else 0) = 0 then 0 else c₀) * v c) = c₀ * v (e⁻¹ r) := by
    rw [Finset.sum_eq_single (e⁻¹ r)
      (fun c _ hc ↦ by simp [show e c ≠ r from fun h ↦ hc (by simp [← h])]) (by simp)]; simp
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [signedQuarterMatrix_apply, Matrix.of_apply, protographRowVecX_apply, ↓reduceIte,
    one_ne_zero, hsum, protographRowX_inl, protographRowX_inr, ← utcbcColL_apply f k r,
    ← utcbcColR_apply g k r, one_mul, neg_one_mul]
  rw [← Equiv.sum_comp (Equiv.subLeft k) (fun ℓ ↦ w (0, (Sum.inr ℓ, utcbcColR g k r ℓ))),
    ← Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) (fun ℓ ↦ w (1, (Sum.inl ℓ, utcbcColL f k r ℓ))),
    ← Equiv.sum_comp (Equiv.subLeft k) (fun ℓ ↦ -w (1, (Sum.inr ℓ, utcbcColR g k r ℓ)))]
  simp only [← Finset.sum_add_distrib, Equiv.subLeft_apply, Equiv.coe_addRight,
    utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply, utcbcCycleEdge₃_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Discrete-logarithm product-ratio identity (`\eqref{151702_2Jun25}`). -/
theorem signedQuarterMatrix_protographRowVecX_mulVec_logEdgeVec {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : IsPrimitiveElement α) (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m)
    (r : ZMod P) (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    (signedQuarterMatrix (ZMod (Fintype.card F - 1))
        (Matrix.of (protographRowVecX f g k))).mulVec (logEdgeVec hα δ) r =
      discreteLog hα ((∏ s : ZMod m, utcbcCycleEdge₁ g k r δ s * utcbcCycleEdge₃ f k r δ s) /
        (∏ s : ZMod m, utcbcCycleEdge₀ f k r δ s * utcbcCycleEdge₂ g k r δ s)) := by
  have : NeZero (Fintype.card F - 1) := ⟨by have := Fintype.one_lt_card (α := F); omega⟩
  rw [signedQuarterMatrix_protographRowVecX_mulVec_apply, discreteLog_div, discreteLog_prod,
    discreteLog_prod, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [discreteLog_mul]; ring
section
variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {α : Fˣ} (hα : IsPrimitiveElement α)
/-- Row `r` of `signedQuarterMatrix` on `logEdgeVec hα δ` vanishes iff UTCBC submatrix det = 0. -/
theorem signedQuarterMatrix_protographRowVecX_mulVec_logEdgeVec_eq_zero_iff
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ)))
    (hdist : HasDistinctUTCBCRows f g k) (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    (signedQuarterMatrix (ZMod (Fintype.card F - 1))
        (Matrix.of (protographRowVecX f g k))).mulVec (logEdgeVec hα δ) r = 0 ↔
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).submatrix
        (utcbcRowSumEmbedZ f g k r hdist) (utcbcColEmbedX f g k r)).det = 0 := by
  rw [signedQuarterMatrix_protographRowVecX_mulVec_logEdgeVec hα f g k r δ, discreteLog_eq_zero_iff,
    div_eq_one, matrixOfUnitsEdgeVec_def,
    submatrix_matrixOfEdgeVec_protographPermArrayZ_utcbc f g k r hcomm hdist,
    det_utcbcSubmatrixNonbinary, CharTwo.add_eq_zero, eq_comm, ← Units.val_inj]
  simp [Units.coe_prod, Units.val_mul]
/-- Dual `protographRowVecZ` / `matrixOfUnitsEdgeVec` equivalence on `protographPermArrayX`. -/
theorem signedQuarterMatrix_protographRowVecZ_mulVec_logEdgeVec_eq_zero_iff
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (g (k - ℓ)) (f (ℓ - (j.val : ZMod m))))
    (hdist : HasDistinctUTCBCRowsZ f g k) (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    (signedQuarterMatrix (ZMod (Fintype.card F - 1))
        (Matrix.of (protographRowVecZ f g k))).mulVec (logEdgeVec hα γ) r = 0 ↔
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).submatrix
        (utcbcRowSumEmbedZ (dualPermSeq g) (dualPermSeq f) k r
          ((hasDistinctUTCBCRowsZ_iff f g k).mp hdist))
        (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r)).det = 0 := by
  rw [show Matrix.of (protographRowVecZ f g k) = Matrix.of (protographRowVecX (dualPermSeq g)
      (dualPermSeq f) k) from Matrix.ext fun r' q ↦ congrFun
      (protographRowVecZ_eq_protographRowVecX_dualPermSeq f g k r') q,
    show protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) by
      simp [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq]]
  exact signedQuarterMatrix_protographRowVecX_mulVec_logEdgeVec_eq_zero_iff hα (dualPermSeq g)
    (dualPermSeq f) k r (fun j ℓ ↦ by
      simp only [dualPermSeq_at, neg_sub]; exact (commute_inv_triple (hcomm j ℓ)).1) _ γ
/-- **Appendix D (`\eqref{095733_27May25}`, `main.tex:2875–2957`)**: $B_{01}$ necessity. -/
theorem congruenceMatrixB01_mulVec_eq_zero_of_mul_transpose_eq_zero
    {f g : ZMod m → Equiv.Perm (ZMod P)} (horth : IsOrthogonalProtographPair 2 f g)
    (hdistZ : ∀ j : Fin 2, HasDistinctUTCBCRows f g (j.val : ZMod m))
    (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0) :
    (congruenceMatrixB01 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα δ) = 0 := by
  have : NeZero (Fintype.card F - 1) := ⟨by have := Fintype.one_lt_card (α := F); omega⟩
  ext ⟨j, r⟩; rw [Pi.zero_apply]
  have hcomm (b : Fin 2) (ℓ : ZMod m) : Commute (f (ℓ - (j.val : ZMod m)))
      (g ((b.val : ZMod m) - ℓ)) := (isOrthogonalProtographPair_iff 2 g f).mp horth.symm ℓ j b
  rw [show (congruenceMatrixB01 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα δ) (j, r) =
      (signedQuarterMatrix (ZMod (Fintype.card F - 1))
        (Matrix.of (protographRowVecX f g (j.val : ZMod m)))).mulVec (logEdgeVec hα δ) r by
      simp [Matrix.mulVec, dotProduct, protographPermArrayX_def],
    signedQuarterMatrix_protographRowVecX_mulVec_logEdgeVec_eq_zero_iff hα f g _ r hcomm
      (hdistZ j) δ]
  let ξ := fun q ↦ matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ (j, r) q
  have hmul : (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).mulVec ξ = 0 := by
    ext p; simpa [ξ, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using
      congr_fun (congr_fun hH (j, r)) p
  have hsupp q (hq : q ∉ Set.range (utcbcColEmbedX f g (j.val : ZMod m) r)) : ξ q = 0 := by
    by_contra hne; exact hq ((Set.ext_iff.mp (support_protographRowVecX _ _ _ _) q).mp (by
      simpa [ξ, protographPermArrayX_def, protographRowVecX_apply] using hne))
  rw [← Matrix.exists_mulVec_eq_zero_iff]; refine ⟨ξ ∘ utcbcColEmbedX f g (j.val : ZMod m) r,
    fun hx0 ↦ by simpa [ξ, utcbcColL_apply] using congrFun hx0 (Sum.inl 0),
    by rw [submatrix_mulVec_comp_of_support_subset _ _ _ ξ hsupp, hmul]; rfl⟩
/-- **Appendix D (`\eqref{015905_13Feb25}`, `main.tex:2875–2956`)**: $A_{01}$ necessity. -/
theorem congruenceMatrixA01_mulVec_eq_zero_of_mul_transpose_eq_zero
    {f g : ZMod m → Equiv.Perm (ZMod P)} (horth : IsOrthogonalProtographPair 2 f g)
    (hdistX : ∀ j : Fin 2, HasDistinctUTCBCRowsZ f g (j.val : ZMod m))
    (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0) :
    (congruenceMatrixA01 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα γ) = 0 := by
  rw [congruenceMatrixA01_eq_B01_dualPermSeq]
  exact congruenceMatrixB01_mulVec_eq_zero_of_mul_transpose_eq_zero hα
    ((isOrthogonalProtographPair_dualPermSeq_iff 2 f g).mpr horth)
    (fun j ↦ (hasDistinctUTCBCRowsZ_iff f g (j.val : ZMod m)).mp (hdistX j)) δ γ
    (by simpa [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq]
      using congrArg Matrix.transpose hH)
/-- **Appendix D (`\eqref{015905_13Feb25}`, `\eqref{095733_27May25}`)**: combined necessity. -/
theorem congruenceMatrixA01_and_B01_mulVec_eq_zero_of_mul_transpose_eq_zero
    {f g : ZMod m → Equiv.Perm (ZMod P)} (horth : IsOrthogonalProtographPair 2 f g)
    (hdistX : ∀ j : Fin 2, HasDistinctUTCBCRowsZ f g (j.val : ZMod m))
    (hdistZ : ∀ j : Fin 2, HasDistinctUTCBCRows f g (j.val : ZMod m))
    (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ)
    (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0) :
    (congruenceMatrixA01 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα γ) = 0 ∧
      (congruenceMatrixB01 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα δ) = 0 :=
  ⟨congruenceMatrixA01_mulVec_eq_zero_of_mul_transpose_eq_zero hα horth hdistX γ δ hH,
    congruenceMatrixB01_mulVec_eq_zero_of_mul_transpose_eq_zero hα horth hdistZ γ δ hH⟩
/-- Section V.C condition (`\eqref{160947_1Jun25}`): `(A₂.mulVec _) r ≠ 0` iff det ≠ 0. -/
theorem congruenceMatrixA2_mulVec_logEdgeVec_ne_zero_iff (f g : ZMod m → Equiv.Perm (ZMod P))
    (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (g (2 - ℓ)) (f (ℓ - (j.val : ZMod m))))
    (hdist : HasDistinctUTCBCRowsZ f g 2) (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα γ) r ≠ 0 ↔
      ((matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ).submatrix
        (utcbcRowSumEmbedZ (dualPermSeq g) (dualPermSeq f) 2 r
          ((hasDistinctUTCBCRowsZ_iff f g 2).mp hdist))
        (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) 2 r)).det ≠ 0 := by
  rw [congruenceMatrixA2_def]; exact not_congr
    (signedQuarterMatrix_protographRowVecZ_mulVec_logEdgeVec_eq_zero_iff hα f g 2 r hcomm hdist γ)
/-- Section V.C condition (`\eqref{160950_1Jun25}`): `(B₂.mulVec _) r ≠ 0` iff det ≠ 0. -/
theorem congruenceMatrixB2_mulVec_logEdgeVec_ne_zero_iff (f g : ZMod m → Equiv.Perm (ZMod P))
    (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - 2)) (g ((j.val : ZMod m) - ℓ)))
    (hdist : HasDistinctUTCBCRows f g 2) (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    (congruenceMatrixB2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα δ) r ≠ 0 ↔
      ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).submatrix
        (utcbcRowSumEmbedZ f g 2 r hdist) (utcbcColEmbedX f g 2 r)).det ≠ 0 := by
  rw [congruenceMatrixB2_def]; exact not_congr
    (signedQuarterMatrix_protographRowVecX_mulVec_logEdgeVec_eq_zero_iff hα f g 2 r hcomm hdist δ)
end
end CongruenceEvaluation
end CongruenceMatrices
end Papers.arxiv_2506_15636
end
