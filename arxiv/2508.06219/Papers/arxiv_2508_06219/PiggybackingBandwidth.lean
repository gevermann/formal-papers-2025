/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Xiangliang Kong, G.
   Yeswanth Sai, Myna Vajha, M. Nikhil Krishnan, "On MDS Convertible Codes in the Merge Regime",
   arXiv:2508.06219, https://arxiv.org/abs/2508.06219, DOI:
   https://doi.org/10.1109/tit.2026.3675319. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06219.VectorBandwidth

/-!
# Scalar Bandwidth Achievability, Modified Piggybacking, and Sub-Packetization Optimality

This module formalizes Section V.A–V.B of
Vinayak Ramkumar, Xiangliang Kong, G. Yeswanth Sai, Myna Vajha, and M. Nikhil Krishnan, *On MDS
Convertible Codes in the Merge Regime* (`arXiv:2508.06219`):

1. **Scalar (`α = 1`) bandwidth achievability (`scalarToVectorConvertibleCode`)**: lifting scalar
   MDS convertible codes to `α = 1` vector convertible codes, establishing bandwidth optimality
   both for `kI ≤ rF` (via `defaultConvertibleCode`) and for `rF ≤ min kI rI` (via any
   access-optimal or block-reconstructible convertible code).
2. **Modified piggybacking construction (`piggybackAlpha`, `piggybackBeta`, `piggybackInitCode`,
   `piggybackFinalCode`, `piggybackVectorConvertibleCode`)**: explicit vector MDS convertible code
   achieving `optimalBandwidthCost` for `rI < rF < kI` at sub-packetization
   `α = rF / Nat.gcd rF rI`, together with Examples 3–4 (`isBandwidthOptimal_piggyback_example`).
3. **Sub-packetization optimality (`piggybackAlpha_dvd_of_isBandwidthOptimal`,
   `piggybackAlpha_le_of_isBandwidthOptimal`)**: proof that `(rF / Nat.gcd rF rI) ∣ α` and
   `rF / Nat.gcd rF rI ≤ α` for any bandwidth-optimal vector MDS convertible code with uniform
   per-disk read counts in the regime `rI < rF < kI`, plus a `ZMod 17` benchmark.

## Main declarations

* `Papers.arxiv_2508_06219.scalarToVectorConvertibleCode`,
  `Papers.arxiv_2508_06219.isVectorMDSConvertible_scalarToVectorConvertibleCode`,
  `isBandwidthOptimal_scalarToVectorConvertibleCode_defaultConvertibleCode`,
  `Papers.arxiv_2508_06219.isBandwidthOptimal_scalarToVectorConvertibleCode_of_isAccessOptimal`,
  `Papers.arxiv_2508_06219.isBandwidthOptimal_scalarToVectorConvertibleCode_blockReconstructible`.
* `Papers.arxiv_2508_06219.piggybackAlpha`,
  `Papers.arxiv_2508_06219.piggybackBeta`,
  `Papers.arxiv_2508_06219.piggybackIndexEquiv`,
  `Papers.arxiv_2508_06219.piggybackInitCode`,
  `Papers.arxiv_2508_06219.isVectorMDS_piggybackInitCode`,
  `Papers.arxiv_2508_06219.piggybackFinalCode`,
  `Papers.arxiv_2508_06219.piggybackVectorConvertibleCode`,
  `Papers.arxiv_2508_06219.isBandwidthOptimal_piggybackVectorConvertibleCode`,
  `Papers.arxiv_2508_06219.isBandwidthOptimal_piggyback_example`.
* `Papers.arxiv_2508_06219.piggybackAlpha_dvd_of_isBandwidthOptimal`,
  `Papers.arxiv_2508_06219.piggybackAlpha_le_of_isBandwidthOptimal`,
  `Papers.arxiv_2508_06219.exists_isBandwidthOptimal_zmod_seventeen`.

## Source correspondence

* `journal.tex`:
  * Section V.A (`journal.tex:1153–1401`): `scalarToVectorConvertibleCode`,
    `isBandwidthOptimal_scalarToVectorConvertibleCode_defaultConvertibleCode`,
    `isBandwidthOptimal_scalarToVectorConvertibleCode_of_isAccessOptimal`,
    `piggybackAlpha`, `piggybackBeta`, `piggybackInitCode`, `piggybackFinalCode`,
    `piggybackVectorConvertibleCode`, `isBandwidthOptimal_piggybackVectorConvertibleCode`,
    `isBandwidthOptimal_piggyback_example`.
  * Section V.B (`journal.tex:1406–1411`):
    `card_readSub_unchangedDisks_mul_eq_of_isBandwidthOptimal`,
    `piggybackAlpha_dvd_of_isBandwidthOptimal`,
    `piggybackAlpha_le_of_isBandwidthOptimal`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding
open scoped Matrix

private def unInrNewDisk {α : Type*} [Fintype α] [DecidableEq α] {rF : ℕ}
    (z : {z : α ⊕ Fin rF // z ∉ (Finset.univ.image Sum.inl : Finset (α ⊕ Fin rF))}) : Fin rF :=
  match z.1, z.2 with
  | Sum.inr w, _ => w
  | Sum.inl p, hz => False.elim (hz (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p)))

/-! ### 1. Scalar (`α = 1`) bandwidth achievability -/

section ScalarAchievability

variable {F : Type*} [Field F] {kI rI rF lam : ℕ}

private abbrev hasLinearScalarReconstruct (C : ConvertibleCode F kI rI rF lam) : Prop :=
  ∃ L : ((ℓ : Fin lam) → C.readSet ℓ → F) →ₗ[F] (Fin rF → F), ∀ c : Fin lam → C.initCode,
    L (fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1) =
      C.reconstruct (fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1)

private lemma hasLinearScalarReconstruct_of_isMDSConvertible [DecidableEq F]
    {C : ConvertibleCode F kI rI rF lam} (hC : C.IsMDSConvertible) :
    hasLinearScalarReconstruct C := by
  let res : (Fin lam → C.initCode) →ₗ[F] ((ℓ : Fin lam) → C.readSet ℓ → F) :=
    { toFun := fun c ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let par : (Fin lam → C.initCode) →ₗ[F] (Fin rF → F) :=
    { toFun := fun c w ↦ (hC.convertLinearEquiv c : (Fin lam × Fin kI) ⊕ Fin rF → F) (Sum.inr w)
      map_add' := fun c₁ c₂ ↦ funext fun w ↦
        congrFun (congrArg Subtype.val (map_add hC.convertLinearEquiv c₁ c₂)) (Sum.inr w)
      map_smul' := fun a c ↦ funext fun w ↦
        congrFun (congrArg Subtype.val (map_smul hC.convertLinearEquiv a c)) (Sum.inr w) }
  have hker : LinearMap.ker res ≤ LinearMap.ker par := fun c hc ↦ by
    rw [LinearMap.mem_ker] at hc ⊢
    have hc' : (fun ℓ (i : C.readSet ℓ) ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1) = 0 := hc
    ext w; change (hC.convertLinearEquiv c : (Fin lam × Fin kI) ⊕ Fin rF → F) (Sum.inr w) = 0
    rw [ConvertibleCode.IsMDSConvertible.coe_convertLinearEquiv_apply,
      ConvertibleCode.mergedWord_inr, hc', hC.reconstruct_zero, Pi.zero_apply]
  obtain ⟨L, hL⟩ := (((LinearMap.ker res).liftQ par hker).comp
    res.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨L, fun c ↦ ?_⟩
  have hLc : L (res c) = par c := by
    change (L.comp (LinearMap.range res).subtype) (res.rangeRestrict c) = par c; rw [hL]
    have hq : res.quotKerEquivRange (Submodule.Quotient.mk c) = res.rangeRestrict c := rfl
    change ((LinearMap.ker res).liftQ par hker)
      (res.quotKerEquivRange.symm (res.rangeRestrict c)) = par c
    rw [← hq, LinearEquiv.symm_apply_apply]; rfl
  exact hLc.trans <| funext fun w ↦ by
    change (hC.convertLinearEquiv c : (Fin lam × Fin kI) ⊕ Fin rF → F) (Sum.inr w) = _
    rw [ConvertibleCode.IsMDSConvertible.coe_convertLinearEquiv_apply,
      ConvertibleCode.mergedWord_inr]

/-- Canonical lifting of a scalar `ConvertibleCode F kI rI rF lam` to `α = 1`. -/
def scalarToVectorConvertibleCode (C : ConvertibleCode F kI rI rF lam) :
    VectorConvertibleCode F kI rI rF lam 1 where
  initCode := scalarToVectorCode C.initCode; finalCode := scalarToVectorCode C.finalCode
  unchangedFinal := Finset.univ.image Sum.inl
  unchangedOrigin := fun ⟨z, hz⟩ ↦ match z, hz with
    | Sum.inl p, _ => (p.1, Sum.inl p.2)
    | Sum.inr _, hz => False.elim (by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hz; cases hEq)
  readSub := fun ℓ u ↦ if u ∈ C.readSet ℓ then Finset.univ else ∅
  reconstruct := @dite _ (hasLinearScalarReconstruct C) (Classical.propDecidable _)
    (fun h ↦
      ({ toFun := fun y z _ ↦ y (unInrNewDisk z)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (Fin rF → F) →ₗ[F] _).comp <| h.choose.comp
        ({ toFun := fun r (ℓ : Fin lam) (i : C.readSet ℓ) ↦ r ℓ i.1 ⟨0, by simp [i.2]⟩
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          ((ℓ : Fin lam) → (u : Fin kI ⊕ Fin rI) →
            (↥(if u ∈ C.readSet ℓ then (Finset.univ : Finset (Fin 1)) else ∅) → F)) →ₗ[F] _))
    (fun _ ↦ 0)

@[simp, grind =] theorem scalarToVectorConvertibleCode_initCode
    (C : ConvertibleCode F kI rI rF lam) :
    (scalarToVectorConvertibleCode C).initCode = scalarToVectorCode C.initCode := by rfl

@[simp, grind =] theorem scalarToVectorConvertibleCode_finalCode
    (C : ConvertibleCode F kI rI rF lam) :
    (scalarToVectorConvertibleCode C).finalCode = scalarToVectorCode C.finalCode := by rfl

@[simp, grind =] theorem scalarToVectorConvertibleCode_readBandwidth
    (C : ConvertibleCode F kI rI rF lam) :
    (scalarToVectorConvertibleCode C).readBandwidth = C.readAccessCost := by
  rw [VectorConvertibleCode.readBandwidth_def, ConvertibleCode.readAccessCost_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have h1 : (∑ u : Fin kI ⊕ Fin rI, ((scalarToVectorConvertibleCode C).readSub ℓ u).card) =
      ∑ u : Fin kI ⊕ Fin rI, if u ∈ C.readSet ℓ then 1 else 0 := Finset.sum_congr rfl fun u _ ↦ by
    change (if u ∈ C.readSet ℓ then (Finset.univ : Finset (Fin 1)) else ∅).card = _
    split_ifs <;> simp
  rw [h1, ← Finset.card_filter]; congr 1; ext u; simp

@[simp, grind =] theorem scalarToVectorConvertibleCode_writeBandwidth
    (C : ConvertibleCode F kI rI rF lam) :
    (scalarToVectorConvertibleCode C).writeBandwidth = rF := by
  rw [VectorConvertibleCode.writeBandwidth_def, mul_one]
  have hsum := (scalarToVectorConvertibleCode C).card_unchangedFinal_add_card_newDisks
  have hUF : (scalarToVectorConvertibleCode C).unchangedFinal.card = lam * kI := by
    change (Finset.univ.image (Sum.inl : Fin lam × Fin kI → (Fin lam × Fin kI) ⊕ Fin rF)).card = _
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  omega

@[simp, grind =] theorem scalarToVectorConvertibleCode_bandwidthCost
    (C : ConvertibleCode F kI rI rF lam) :
    (scalarToVectorConvertibleCode C).bandwidthCost = C.accessCost := by
  rw [VectorConvertibleCode.bandwidthCost_def, ConvertibleCode.accessCost_def,
    scalarToVectorConvertibleCode_readBandwidth, scalarToVectorConvertibleCode_writeBandwidth]

/-- Lifting any scalar MDS convertible code `C` yields a sub-packetization-`1` vector MDS code. -/
theorem isVectorMDSConvertible_scalarToVectorConvertibleCode [DecidableEq F]
    {C : ConvertibleCode F kI rI rF lam} (hC : C.IsMDSConvertible) :
    (scalarToVectorConvertibleCode C).IsVectorMDSConvertible := by
  have hL : hasLinearScalarReconstruct C := hasLinearScalarReconstruct_of_isMDSConvertible hC
  refine VectorConvertibleCode.isVectorMDSConvertible_of_systematic hC.two_le_lam
    ((isVectorMDS_scalarToVectorCode_iff kI C.initCode).mpr
      ⟨hC.finrank_initCode, hC.isMDS_initCode⟩)
    ((isVectorMDS_scalarToVectorCode_iff (lam * kI) C.finalCode).mpr
      ⟨hC.finrank_finalCode, hC.isMDS_finalCode⟩) rfl (fun _ _ ↦ rfl) fun c ↦ ?_
  rw [scalarToVectorConvertibleCode_finalCode, mem_scalarToVectorCode]
  let c₀ : Fin lam → C.initCode := fun ℓ ↦ ⟨fun u ↦ (c ℓ : Fin kI ⊕ Fin rI → Fin 1 → F) u 0,
    mem_scalarToVectorCode.mp ((SetLike.ext_iff.mp (scalarToVectorConvertibleCode_initCode C)
      (c ℓ).1).mp (c ℓ).2)⟩
  have heq : (fun z ↦ (scalarToVectorConvertibleCode C).mergedWord c z 0) = C.mergedWord c₀ := by
    ext (p | w)
    · have hp : Sum.inl p ∈ (scalarToVectorConvertibleCode C).unchangedFinal :=
        Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p)
      rw [VectorConvertibleCode.mergedWord_of_mem _ _ hp, ConvertibleCode.mergedWord_inl]; rfl
    · have hw : Sum.inr w ∉ (scalarToVectorConvertibleCode C).unchangedFinal := fun h ↦ by
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
      rw [VectorConvertibleCode.mergedWord_of_notMem _ _ hw, ConvertibleCode.mergedWord_inr]
      simp only [scalarToVectorConvertibleCode, dite_eq_left_of_eq_true (eq_true hL)]
      exact congrFun (hL.choose_spec c₀) w
  rw [heq]; exact hC.mergedWord_mem c₀

/-- **Scalar bandwidth-optimality of default conversion (`kI ≤ rF`)**. -/
theorem isBandwidthOptimal_scalarToVectorConvertibleCode_defaultConvertibleCode [DecidableEq F]
    (hlam : 2 ≤ lam) {C_I : LinearCode F (Fin kI ⊕ Fin rI)}
    {C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)}
    (hdimI : Module.finrank F C_I = kI) (hMDS_I : IsMDS C_I)
    (hdimF : Module.finrank F C_F = lam * kI) (hMDS_F : IsMDS C_F) (hkI : kI ≤ rF) :
    (scalarToVectorConvertibleCode (defaultConvertibleCode C_I C_F)).IsBandwidthOptimal := by
  rw [VectorConvertibleCode.isBandwidthOptimal_def]
  refine ⟨isVectorMDSConvertible_scalarToVectorConvertibleCode
    (isMDSConvertible_defaultConvertibleCode hlam hdimI hMDS_I hdimF hMDS_F), ?_⟩
  rw [scalarToVectorConvertibleCode_bandwidthCost, defaultConvertibleCode_accessCost,
    optimalBandwidthCost_of_le (Or.inr hkI), min_eq_left hkI, mul_one, mul_one]

/-- **Scalar bandwidth-optimality of access-optimal codes (`rF ≤ min kI rI`)**. -/
theorem isBandwidthOptimal_scalarToVectorConvertibleCode_of_isAccessOptimal [DecidableEq F]
    {C : ConvertibleCode F kI rI rF lam} (hAO : C.IsAccessOptimal) :
    (scalarToVectorConvertibleCode C).IsBandwidthOptimal := by
  rw [VectorConvertibleCode.isBandwidthOptimal_def]
  refine ⟨isVectorMDSConvertible_scalarToVectorConvertibleCode hAO.isMDSConvertible, ?_⟩
  rw [scalarToVectorConvertibleCode_bandwidthCost, ConvertibleCode.accessCost_def,
    hAO.readAccessCost_eq, optimalBandwidthCost_of_le (Or.inl hAO.rF_le_rI),
    min_eq_right hAO.rF_le_kI, mul_one, mul_one]

/-- Explicit scalar bandwidth-optimality from any `(kI, lam * kI, r)`-block-reconstructible `P`. -/
theorem isBandwidthOptimal_scalarToVectorConvertibleCode_blockReconstructible
    {r : ℕ} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam) (hr : r ≤ kI)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsBlockReconstructible kI lam r P) :
    (scalarToVectorConvertibleCode
      (blockReconstructibleConvertibleCode hP)).IsBandwidthOptimal := by
  classical
  exact isBandwidthOptimal_scalarToVectorConvertibleCode_of_isAccessOptimal
    (isAccessOptimal_blockReconstructibleConvertibleCode hkI hlam hr hP)

end ScalarAchievability

/-! ### 2. Modified piggybacking construction (`α = rF / gcd(rF, rI)`) and Examples 3–4 -/

/-- Reduced sub-packetization level `α = rF / Nat.gcd rF rI` of the modified piggybacking scheme. -/
def piggybackAlpha (rF rI : ℕ) : ℕ := rF / Nat.gcd rF rI

theorem piggybackAlpha_def (rF rI : ℕ) : piggybackAlpha rF rI = rF / Nat.gcd rF rI := by rfl

/-- Reduced initial parity slice count `β = rI / Nat.gcd rF rI` of modified piggybacking. -/
def piggybackBeta (rF rI : ℕ) : ℕ := rI / Nat.gcd rF rI

theorem piggybackBeta_def (rF rI : ℕ) : piggybackBeta rF rI = rI / Nat.gcd rF rI := by rfl

theorem gcd_mul_piggybackAlpha (rF rI : ℕ) : Nat.gcd rF rI * piggybackAlpha rF rI = rF :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left rF rI)

theorem gcd_mul_piggybackBeta (rF rI : ℕ) : Nat.gcd rF rI * piggybackBeta rF rI = rI :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right rF rI)

theorem coprime_piggybackAlpha_piggybackBeta {rF rI : ℕ} (hrF : 0 < rF) :
    Nat.Coprime (piggybackAlpha rF rI) (piggybackBeta rF rI) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left rI hrF)

theorem one_le_piggybackAlpha {rF rI : ℕ} (hrF : 0 < rF) : 1 ≤ piggybackAlpha rF rI :=
  Nat.div_pos (Nat.le_of_dvd hrF (Nat.gcd_dvd_left rF rI)) (Nat.gcd_pos_of_pos_left rI hrF)

theorem piggybackBeta_lt_piggybackAlpha {rF rI : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF) :
    piggybackBeta rF rI < piggybackAlpha rF rI :=
  (Nat.mul_lt_mul_left (Nat.gcd_pos_of_pos_right rF hrI)).mp
    (by rwa [gcd_mul_piggybackBeta, gcd_mul_piggybackAlpha])

/-- **Piggyback index bijection** mapping `(i : Fin rI, j ≥ β)` onto `(v : Fin β, u ≥ rI)`. -/
def piggybackIndexEquiv {rF rI : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF) :
    (Fin rI × {j : Fin (piggybackAlpha rF rI) // piggybackBeta rF rI ≤ j.1}) ≃
      (Fin (piggybackBeta rF rI) × {u : Fin rF // rI ≤ u.1}) := by
  set g := Nat.gcd rF rI; set α := piggybackAlpha rF rI; set β := piggybackBeta rF rI
  have hg : 0 < g := Nat.gcd_pos_of_pos_right rF hrI
  have hd : 0 < α - β := Nat.sub_pos_of_lt (piggybackBeta_lt_piggybackAlpha hrI hrF)
  have hprod : (α - β) * g = rF - rI := by
    rw [Nat.sub_mul, mul_comm α g, gcd_mul_piggybackAlpha, mul_comm β g, gcd_mul_piggybackBeta]
  refine
    { toFun := fun ⟨i, ⟨j, _⟩⟩ ↦
        (⟨i.1 / g, by
            rw [Nat.div_lt_iff_lt_mul hg, mul_comm β g, gcd_mul_piggybackBeta]; exact i.2⟩,
         ⟨⟨rI + (α - β) * (i.1 % g) + (j.1 - β), by
            have hmod : i.1 % g + 1 ≤ g := Nat.mod_lt i.1 hg
            calc rI + (α - β) * (i.1 % g) + (j.1 - β)
                < rI + ((α - β) * (i.1 % g) + (α - β)) := by have := j.2; omega
              _ = rI + (α - β) * (i.1 % g + 1) := by ring
              _ ≤ rI + (α - β) * g := Nat.add_le_add_left (Nat.mul_le_mul_left _ hmod) rI
              _ = rF := by rw [hprod]; omega⟩,
          (Nat.le_add_right rI _).trans (Nat.le_add_right _ _)⟩)
      invFun := fun ⟨v, ⟨u, hu⟩⟩ ↦
        (⟨(u.1 - rI) / (α - β) + g * v.1, by
            have hq : (u.1 - rI) / (α - β) < g := by
              rw [Nat.div_lt_iff_lt_mul hd, mul_comm, hprod]; omega
            calc (u.1 - rI) / (α - β) + g * v.1 < g + g * v.1 := Nat.add_lt_add_right hq _
              _ = g * (v.1 + 1) := by ring
              _ ≤ g * β := Nat.mul_le_mul_left g v.2
              _ = rI := gcd_mul_piggybackBeta rF rI⟩,
         ⟨⟨β + (u.1 - rI) % (α - β), by have := Nat.mod_lt (u.1 - rI) hd; omega⟩,
          Nat.le_add_right β _⟩)
      left_inv := fun ⟨i, ⟨j, _⟩⟩ ↦ ?_
      right_inv := fun ⟨_, ⟨u, hu⟩⟩ ↦ ?_ }
  · have hj_lt : j.1 - β < α - β := by have := j.2; omega
    have hs : rI + (α - β) * (i.1 % g) + (j.1 - β) - rI = (j.1 - β) + (α - β) * (i.1 % g) := by
      omega
    refine Prod.ext (Fin.ext ?_) (Subtype.ext (Fin.ext ?_))
    · change (rI + (α - β) * (i.1 % g) + (j.1 - β) - rI) / (α - β) + g * (i.1 / g) = i.1
      rw [hs, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hj_lt, zero_add]
      exact Nat.mod_add_div i.1 g
    · change β + (rI + (α - β) * (i.1 % g) + (j.1 - β) - rI) % (α - β) = j.1
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]; omega
  · have hq : (u.1 - rI) / (α - β) < g := by rw [Nat.div_lt_iff_lt_mul hd, mul_comm, hprod]; omega
    refine Prod.ext (Fin.ext ?_) (Subtype.ext (Fin.ext ?_))
    · dsimp only; rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hq, zero_add]
    · dsimp only; have := Nat.div_add_mod (u.1 - rI) (α - β)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]; omega

@[simp, grind =] theorem piggybackIndexEquiv_fst {rF rI : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (i : Fin rI) (j : {j : Fin (piggybackAlpha rF rI) // piggybackBeta rF rI ≤ j.1}) :
    ((piggybackIndexEquiv hrI hrF (i, j)).1 : ℕ) = i.1 / Nat.gcd rF rI := by rfl

@[simp, grind =] theorem piggybackIndexEquiv_snd {rF rI : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (i : Fin rI) (j : {j : Fin (piggybackAlpha rF rI) // piggybackBeta rF rI ≤ j.1}) :
    (((piggybackIndexEquiv hrI hrF (i, j)).2 : {u : Fin rF // rI ≤ u.1}).1 : ℕ) =
      rI + (piggybackAlpha rF rI - piggybackBeta rF rI) * (i.1 % Nat.gcd rF rI) +
        (j.1.1 - piggybackBeta rF rI) := by rfl

section PiggybackConstruction

variable {F : Type*} [Field F]

/-- Systematic `F`-linear encoding map of the piggybacked initial vector code. -/
def piggybackInitEncode {kI rI rF : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (P_I : Matrix (Fin kI) (Fin rF) F) :
    (Fin kI → Fin (piggybackAlpha rF rI) → F) →ₗ[F]
      (Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F) where
  toFun m u j := match u with
    | Sum.inl t => m t j
    | Sum.inr i =>
      if hj : j.1 < piggybackBeta rF rI then ∑ t : Fin kI, m t j * P_I t (Fin.castLE hrF.le i)
      else
        let vu := piggybackIndexEquiv hrI hrF (i, ⟨j, Nat.le_of_not_lt hj⟩)
        (∑ t : Fin kI, m t j * P_I t (Fin.castLE hrF.le i)) + ∑ t : Fin kI,
          m t (Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hrF).le vu.1) * P_I t vu.2.1
  map_add' _ _ := funext fun u ↦ funext fun _ ↦ by
    cases u with
    | inl _ => rfl
    | inr _ =>
      simp only [Pi.add_apply]; split_ifs
      · simp [add_mul, Finset.sum_add_distrib]
      · simp only [add_mul, Finset.sum_add_distrib]; abel_nf
  map_smul' _ _ := funext fun u ↦ funext fun _ ↦ by
    cases u with
    | inl _ => rfl
    | inr _ =>
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs
      · simp [mul_assoc, Finset.mul_sum]
      · simp only [mul_assoc, Finset.mul_sum, mul_add]

@[simp, grind =] theorem piggybackInitEncode_inl {kI rI rF : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (P_I : Matrix (Fin kI) (Fin rF) F) (m : Fin kI → Fin (piggybackAlpha rF rI) → F)
    (t : Fin kI) (j : Fin (piggybackAlpha rF rI)) :
    piggybackInitEncode hrI hrF P_I m (Sum.inl t) j = m t j := by rfl

@[simp, grind =] theorem piggybackInitEncode_inr_of_lt {kI rI rF : ℕ} (hrI : 1 ≤ rI)
    (hrF : rI < rF) (P_I : Matrix (Fin kI) (Fin rF) F)
    (m : Fin kI → Fin (piggybackAlpha rF rI) → F) (i : Fin rI) {j : Fin (piggybackAlpha rF rI)}
    (hj : j.1 < piggybackBeta rF rI) :
    piggybackInitEncode hrI hrF P_I m (Sum.inr i) j =
      ∑ t : Fin kI, m t j * P_I t (Fin.castLE hrF.le i) := dite_eq_left_of_eq_true (eq_true hj)

theorem piggybackInitEncode_inr_of_le {kI rI rF : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (P_I : Matrix (Fin kI) (Fin rF) F) (m : Fin kI → Fin (piggybackAlpha rF rI) → F)
    (i : Fin rI) {j : Fin (piggybackAlpha rF rI)} (hj : piggybackBeta rF rI ≤ j.1) :
    piggybackInitEncode hrI hrF P_I m (Sum.inr i) j =
      (∑ t : Fin kI, m t j * P_I t (Fin.castLE hrF.le i)) + ∑ t : Fin kI,
        m t (Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hrF).le
          (piggybackIndexEquiv hrI hrF (i, ⟨j, hj⟩)).1) *
          P_I t (piggybackIndexEquiv hrI hrF (i, ⟨j, hj⟩)).2.1 :=
  dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hj))

/-- The **piggybacked initial `[kI + rI, kI, rF / gcd(rF, rI)]` vector linear code**. -/
def piggybackInitCode {kI rI rF : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (P_I : Matrix (Fin kI) (Fin rF) F) :
    VectorLinearCode F (Fin kI ⊕ Fin rI) (piggybackAlpha rF rI) :=
  LinearMap.range (piggybackInitEncode hrI hrF P_I)

theorem piggybackInitCode_def {kI rI rF : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (P_I : Matrix (Fin kI) (Fin rF) F) :
    piggybackInitCode hrI hrF P_I = LinearMap.range (piggybackInitEncode hrI hrF P_I) := by rfl

@[simp, grind =] theorem mem_piggybackInitCode_iff {kI rI rF : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    (P_I : Matrix (Fin kI) (Fin rF) F) {x : Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F} :
    x ∈ piggybackInitCode hrI hrF P_I ↔
      piggybackInitEncode hrI hrF P_I (fun t j ↦ x (Sum.inl t) j) = x := by
  rw [piggybackInitCode_def, LinearMap.mem_range]
  exact ⟨fun ⟨_, hm⟩ ↦ by subst hm; rfl, fun h ↦ ⟨fun t j ↦ x (Sum.inl t) j, h⟩⟩

/-- **Two-stage decoding MDS theorem for `piggybackInitCode`**. -/
theorem isVectorMDS_piggybackInitCode {kI rI rF : ℕ} (hkI : 1 ≤ kI) (hrI : 1 ≤ rI)
    (hrF : rI < rF) {P_I : Matrix (Fin kI) (Fin rF) F} (hP_I : P_I.IsSuperregular) :
    IsVectorMDS kI (piggybackInitCode hrI hrF P_I) := by
  classical
  have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
  set α := piggybackAlpha rF rI; set β := piggybackBeta rF rI
  have hcard : kI ≤ Fintype.card (Fin kI ⊕ Fin rI) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hinj_enc : Function.Injective (piggybackInitEncode hrI hrF P_I) := fun _ _ h12 ↦
    funext fun t ↦ funext fun j ↦ congrFun (congrFun h12 (Sum.inl t)) j
  have hdim : Module.finrank F (piggybackInitCode hrI hrF P_I) = kI * α := by
    rw [piggybackInitCode_def, ← (LinearEquiv.ofInjective _ hinj_enc).finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  refine isVectorMDS_of_vanish_eq_zero (one_le_piggybackAlpha (by omega)) hkI hcard hdim
    fun s hs x hx h0 ↦ ?_
  set m : Fin kI → Fin α → F := fun t j ↦ x (Sum.inl t) j
  have hxm : piggybackInitEncode hrI hrF P_I m = x := (mem_piggybackInitCode_iff hrI hrF P_I).mp hx
  let P_punc : Matrix (Fin kI) (Fin rI) F := P_I.submatrix id (Fin.castLE hrF.le)
  let C_punc : LinearCode F (Fin kI ⊕ Fin rI) :=
    (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_punc).generatedBy
  have hMDS_punc : IsMDS C_punc := (isMDS_generatedBy_one_fromCols_iff_isSuperregular _).mpr
    (hP_I.submatrix Function.injective_id (Fin.castLE_injective hrF.le))
  have hdim_punc : Module.finrank F C_punc = kI := by
    rw [← LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy _) (Matrix.linearIndependent_row_one_fromCols P_punc),
      Fintype.card_fin]
  have hinfo : IsInformationSet C_punc (s : Set (Fin kI ⊕ Fin rI)) :=
    (isMDS_iff_forall_isInformationSet hMDS_punc.ne_bot).mp hMDS_punc _
      (by rw [Set.ncard_coe_finset, hs, hdim_punc])
  have hpunc_vanish : ∀ v : Fin kI → F,
      (∀ u ∈ s, (v ᵥ* Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_punc) u = 0) → v = 0 :=
    fun v hv ↦ funext fun t ↦ by
      have heq : (⟨v ᵥ* Matrix.fromCols 1 P_punc, Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩⟩ :
          C_punc) = 0 := hinfo.ext fun u ↦ hv u.1 u.2
      simpa using congrFun (congrArg Subtype.val heq) (Sum.inl t)
  have hstage1 : ∀ (j : Fin α), j.1 < β → ∀ t : Fin kI, m t j = 0 := fun j hj ↦ congrFun <|
    hpunc_vanish (fun t ↦ m t j) fun u hu ↦ by
      have hxu : piggybackInitEncode hrI hrF P_I m u j = 0 := by rw [hxm, h0 u hu]; rfl
      rcases u with t | i
      · simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using hxu
      · rw [piggybackInitEncode_inr_of_lt hrI hrF P_I m i hj] at hxu
        simpa [P_punc, Matrix.vecMul, dotProduct] using hxu
  have hstage2 : ∀ (j : Fin α), β ≤ j.1 → ∀ t : Fin kI, m t j = 0 := fun j hj ↦ congrFun <|
    hpunc_vanish (fun t ↦ m t j) fun u hu ↦ by
      have hxu : piggybackInitEncode hrI hrF P_I m u j = 0 := by rw [hxm, h0 u hu]; rfl
      rcases u with t | i
      · simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using hxu
      · rw [piggybackInitEncode_inr_of_le hrI hrF P_I m i hj] at hxu
        have hpig0 : (∑ t : Fin kI,
            m t (Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hrF).le
              (piggybackIndexEquiv hrI hrF (i, ⟨j, hj⟩)).1) *
              P_I t (piggybackIndexEquiv hrI hrF (i, ⟨j, hj⟩)).2.1) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by
            rw [hstage1 _ (piggybackIndexEquiv hrI hrF (i, ⟨j, hj⟩)).1.2 t, zero_mul]
        rw [hpig0, add_zero] at hxu; simpa [P_punc, Matrix.vecMul, dotProduct] using hxu
  have hm0 : m = 0 := funext fun t ↦ funext fun j ↦
    if hj : j.1 < β then hstage1 j hj t else hstage2 j (Nat.le_of_not_lt hj) t
  rw [← hxm, hm0, map_zero]

/-- The **parallel-copy final `[lam * kI + rF, lam * kI, rF / gcd(rF, rI)]` vector linear code**. -/
def piggybackFinalCode (rI : ℕ) {kI lam rF : ℕ} (P : Matrix (Fin (lam * kI)) (Fin rF) F) :
    VectorLinearCode F ((Fin lam × Fin kI) ⊕ Fin rF) (piggybackAlpha rF rI) :=
  parallelCopies (piggybackAlpha rF rI)
    (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
      (P.submatrix finProdFinEquiv id)).generatedBy

theorem piggybackFinalCode_def (rI : ℕ) {kI lam rF : ℕ} (P : Matrix (Fin (lam * kI)) (Fin rF) F) :
    piggybackFinalCode rI P = parallelCopies (piggybackAlpha rF rI)
      (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (P.submatrix finProdFinEquiv id)).generatedBy := by rfl

/-- When `1 ≤ kI`, `0 < rF`, `1 ≤ lam`, and `P` is superregular, `piggybackFinalCode` is MDS. -/
theorem isVectorMDS_piggybackFinalCode (rI : ℕ) {kI lam rF : ℕ} (hkI : 1 ≤ kI) (hrF : 0 < rF)
    (hlam : 1 ≤ lam) {P : Matrix (Fin (lam * kI)) (Fin rF) F} (hP : P.IsSuperregular) :
    IsVectorMDS (lam * kI) (piggybackFinalCode rI P) := by
  have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, hlam⟩, ⟨0, hkI⟩)⟩
  have hcard : Fintype.card (Fin lam × Fin kI) = lam * kI := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard, piggybackFinalCode_def]
  exact isVectorMDS_parallelCopies_generatedBy_one_fromCols (one_le_piggybackAlpha hrF)
    (hP.submatrix finProdFinEquiv.injective Function.injective_id)

/-- **Modified piggybacking vector convertible code** at sub-packetization `rF / Nat.gcd rF rI`. -/
def piggybackVectorConvertibleCode {kI rI rF lam : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
    {P : Matrix (Fin (lam * kI)) (Fin rF) F} (hP : IsBlockReconstructible kI lam rF P) :
    VectorConvertibleCode F kI rI rF lam (piggybackAlpha rF rI) :=
  let α := piggybackAlpha rF rI; let β := piggybackBeta rF rI
  let P_I : Matrix (Fin kI) (Fin rF) F := rowBlock P ⟨0, hP.lam_pos⟩
  let T : Fin lam → Matrix (Fin rF) (Fin rF) F := fun ℓ ↦ (hP.exists_mul ℓ).choose
  let readSubFn : Fin lam → (Fin kI ⊕ Fin rI) → Finset (Fin α) := fun _ u ↦ match u with
    | Sum.inl _ => Finset.univ.filter fun j : Fin α ↦ β ≤ j.1
    | Sum.inr _ => Finset.univ
  let baseParity : ((ℓ : Fin lam) → (u : Fin kI ⊕ Fin rI) → (readSubFn ℓ u → F)) →ₗ[F]
      (Fin lam → Fin rF → Fin α → F) :=
    { toFun := fun r ℓ u j ↦
        if hj : β ≤ j.1 then
          ∑ t : Fin kI,
            r ℓ (Sum.inl t) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ * P_I t u
        else if hu : u.1 < rI then r ℓ (Sum.inr ⟨u.1, hu⟩) ⟨j, Finset.mem_univ j⟩
        else
          let ij := (piggybackIndexEquiv hrI hrF).symm
            (⟨j.1, Nat.lt_of_not_ge hj⟩, ⟨u, Nat.le_of_not_lt hu⟩)
          r ℓ (Sum.inr ij.1) ⟨ij.2.1, Finset.mem_univ _⟩ - ∑ t : Fin kI,
            r ℓ (Sum.inl t) ⟨ij.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.2.2⟩⟩ *
              P_I t (Fin.castLE hrF.le ij.1)
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply]; split_ifs
        · simp [add_mul, Finset.sum_add_distrib]
        · rfl
        · simp only [add_mul, Finset.sum_add_distrib]; abel_nf
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs
        · simp [mul_assoc, Finset.mul_sum]
        · rfl
        · simp only [mul_assoc, Finset.mul_sum, mul_sub] }
  { initCode := piggybackInitCode hrI hrF P_I
    finalCode := piggybackFinalCode rI P
    unchangedFinal := Finset.univ.image Sum.inl
    unchangedOrigin := fun ⟨z, hz⟩ ↦ match z, hz with
      | Sum.inl p, _ => (p.1, Sum.inl p.2)
      | Sum.inr _, hz => False.elim (by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hz; cases hEq)
    readSub := readSubFn
    reconstruct :=
      { toFun := fun r z j ↦
          ∑ ℓ : Fin lam, ∑ u : Fin rF, baseParity r ℓ u j * T ℓ u (unInrNewDisk z)
        map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
          simp [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
          simp [map_smul, mul_assoc, Finset.mul_sum] } }

section PiggybackSimp

variable {kI rI rF lam : ℕ} (hrI : 1 ≤ rI) (hrF : rI < rF)
  {P : Matrix (Fin (lam * kI)) (Fin rF) F} (hP : IsBlockReconstructible kI lam rF P)

@[simp, grind =] theorem piggybackVectorConvertibleCode_initCode :
    (piggybackVectorConvertibleCode hrI hrF hP).initCode =
      piggybackInitCode hrI hrF (rowBlock P ⟨0, hP.lam_pos⟩) := by rfl

@[simp, grind =] theorem piggybackVectorConvertibleCode_finalCode :
    (piggybackVectorConvertibleCode hrI hrF hP).finalCode = piggybackFinalCode rI P := by rfl

@[simp, grind =] theorem piggybackVectorConvertibleCode_unchangedFinal :
    (piggybackVectorConvertibleCode hrI hrF hP).unchangedFinal = Finset.univ.image Sum.inl := by rfl

@[simp, grind =] theorem piggybackVectorConvertibleCode_readSub_inl (ℓ : Fin lam) (t : Fin kI) :
    (piggybackVectorConvertibleCode hrI hrF hP).readSub ℓ (Sum.inl t) =
      Finset.univ.filter fun j : Fin (piggybackAlpha rF rI) ↦ piggybackBeta rF rI ≤ j.1 := by rfl

@[simp, grind =] theorem piggybackVectorConvertibleCode_readSub_inr (ℓ : Fin lam) (i : Fin rI) :
    (piggybackVectorConvertibleCode hrI hrF hP).readSub ℓ (Sum.inr i) = Finset.univ := by rfl

private lemma card_filter_le_fin {α β : ℕ} (h : β ≤ α) :
    (Finset.univ.filter fun j : Fin α ↦ β ≤ j.1).card = α - β := by
  have heq : (Finset.univ.filter fun j : Fin α ↦ β ≤ j.1) =
      (Finset.univ : Finset (Fin (α - β))).map
        ⟨fun k ↦ (⟨β + k.1, by omega⟩ : Fin α), fun k₁ k₂ hk ↦ by
          ext; have hv := congrArg Fin.val hk; dsimp only at hv; omega⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1 - β, by omega⟩, Fin.ext (by change β + (j.1 - β) = j.1; omega)⟩,
      fun ⟨k, hk⟩ ↦ by rw [← hk]; exact Nat.le_add_right β k.1⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact read bandwidth `lam * (kI * (α - β) + rI * α)` of `piggybackVectorConvertibleCode`. -/
@[simp, grind =] theorem readBandwidth_piggybackVectorConvertibleCode :
    (piggybackVectorConvertibleCode hrI hrF hP).readBandwidth =
      lam * (kI * (piggybackAlpha rF rI - piggybackBeta rF rI) + rI * piggybackAlpha rF rI) := by
  rw [VectorConvertibleCode.readBandwidth_def]
  have hle := (piggybackBeta_lt_piggybackAlpha hrI hrF).le
  calc (∑ ℓ : Fin lam, ∑ u : Fin kI ⊕ Fin rI,
          ((piggybackVectorConvertibleCode hrI hrF hP).readSub ℓ u).card)
      = ∑ _ : Fin lam, (kI * (piggybackAlpha rF rI - piggybackBeta rF rI) +
          rI * piggybackAlpha rF rI) := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Fintype.sum_sum_type]; simp [card_filter_le_fin hle]
    _ = _ := by simp

/-- Exact write bandwidth `rF * α` of `piggybackVectorConvertibleCode`. -/
@[simp, grind =] theorem writeBandwidth_piggybackVectorConvertibleCode :
    (piggybackVectorConvertibleCode hrI hrF hP).writeBandwidth = rF * piggybackAlpha rF rI := by
  rw [VectorConvertibleCode.writeBandwidth_def]; congr 1
  have hsum := (piggybackVectorConvertibleCode hrI hrF hP).card_unchangedFinal_add_card_newDisks
  rw [piggybackVectorConvertibleCode_unchangedFinal,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hsum; omega

/-- Exact total bandwidth cost of `piggybackVectorConvertibleCode`. -/
@[simp, grind =] theorem bandwidthCost_piggybackVectorConvertibleCode :
    (piggybackVectorConvertibleCode hrI hrF hP).bandwidthCost =
      lam * (kI * (piggybackAlpha rF rI - piggybackBeta rF rI) + rI * piggybackAlpha rF rI) +
        rF * piggybackAlpha rF rI := by
  rw [VectorConvertibleCode.bandwidthCost_def, readBandwidth_piggybackVectorConvertibleCode,
    writeBandwidth_piggybackVectorConvertibleCode]

end PiggybackSimp

/-- `piggybackVectorConvertibleCode hrI hrF hP` is a vector MDS convertible code. -/
theorem isVectorMDSConvertible_piggybackVectorConvertibleCode {kI rI rF lam : ℕ} (hkI : 1 ≤ kI)
    (hrI : 1 ≤ rI) (hrF : rI < rF) (hlam : 2 ≤ lam) {P : Matrix (Fin (lam * kI)) (Fin rF) F}
    (hP : IsBlockReconstructible kI lam rF P) :
    (piggybackVectorConvertibleCode hrI hrF hP).IsVectorMDSConvertible := by
  set P_I : Matrix (Fin kI) (Fin rF) F := rowBlock P ⟨0, hP.lam_pos⟩
  refine VectorConvertibleCode.isVectorMDSConvertible_of_systematic hlam
    (isVectorMDS_piggybackInitCode hkI hrI hrF
      (rowBlock_isSuperregular hP.isSuperregular ⟨0, hP.lam_pos⟩))
    (isVectorMDS_piggybackFinalCode rI hkI (by omega) (by omega) hP.isSuperregular)
    rfl (fun _ _ ↦ rfl) fun c ↦ ?_
  rw [piggybackVectorConvertibleCode_finalCode, piggybackFinalCode_def, mem_parallelCopies]; intro j
  let msg : Fin lam × Fin kI → F :=
    fun p ↦ (c p.1 : Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F) (Sum.inl p.2) j
  refine Matrix.mem_generatedBy_iff.mpr ⟨msg, ?_⟩; ext (p | w)
  · have hp : Sum.inl p ∈ (piggybackVectorConvertibleCode hrI hrF hP).unchangedFinal :=
      Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p)
    rw [VectorConvertibleCode.mergedWord_of_mem _ _ hp]
    simp [msg, Matrix.vecMul_one, piggybackVectorConvertibleCode]
  · have hw : Sum.inr w ∉ (piggybackVectorConvertibleCode hrI hrF hP).unchangedFinal := fun h ↦ by
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
    rw [VectorConvertibleCode.mergedWord_of_notMem _ _ hw]
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, msg]
    change (∑ ℓ : Fin lam, ∑ t : Fin kI,
        (c ℓ : Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F) (Sum.inl t) j *
          P (finProdFinEquiv (ℓ, t)) w) =
      ∑ ℓ : Fin lam, ∑ u : Fin rF, _ * (hP.exists_mul ℓ).choose u w
    symm; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    set mℓ : Fin kI → Fin (piggybackAlpha rF rI) → F :=
      fun t q ↦ (c ℓ : Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F) (Sum.inl t) q
    have hcℓ : piggybackInitEncode hrI hrF P_I mℓ = (c ℓ).1 :=
      (mem_piggybackInitCode_iff hrI hrF P_I).mp (c ℓ).2
    set Tℓ : Matrix (Fin rF) (Fin rF) F := (hP.exists_mul ℓ).choose
    have hTℓ : rowBlock P ℓ = P_I * Tℓ := (hP.exists_mul ℓ).choose_spec
    have hbase : ∀ u : Fin rF,
        (if hj : piggybackBeta rF rI ≤ j.1 then ∑ t : Fin kI, mℓ t j * P_I t u
        else if hu : u.1 < rI then
          (c ℓ : Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F) (Sum.inr ⟨u.1, hu⟩) j
        else
          let ij := (piggybackIndexEquiv hrI hrF).symm
            (⟨j.1, Nat.lt_of_not_ge hj⟩, ⟨u, Nat.le_of_not_lt hu⟩)
          (c ℓ : Fin kI ⊕ Fin rI → Fin (piggybackAlpha rF rI) → F) (Sum.inr ij.1) ij.2.1 -
            ∑ t : Fin kI, mℓ t ij.2.1 * P_I t (Fin.castLE hrF.le ij.1)) =
        ∑ t : Fin kI, mℓ t j * P_I t u := fun u ↦ by
      split_ifs with hj hu
      · rfl
      · rw [← hcℓ, piggybackInitEncode_inr_of_lt hrI hrF P_I mℓ ⟨u.1, hu⟩ (Nat.lt_of_not_ge hj)]
        rfl
      · dsimp only; set ij := (piggybackIndexEquiv hrI hrF).symm
          (⟨j.1, Nat.lt_of_not_ge hj⟩, ⟨u, Nat.le_of_not_lt hu⟩)
        rw [← hcℓ, piggybackInitEncode_inr_of_le hrI hrF P_I mℓ ij.1 ij.2.2, add_sub_cancel_left]
        have hev := (piggybackIndexEquiv hrI hrF).apply_symm_apply
          (⟨j.1, Nat.lt_of_not_ge hj⟩, ⟨u, Nat.le_of_not_lt hu⟩)
        have hv1 : Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hrF).le
            (piggybackIndexEquiv hrI hrF ij).1 = j := Fin.ext (congrArg (fun p ↦ (p.1 : ℕ)) hev)
        rw [hv1, congrArg (fun p ↦ p.2.1) hev]
    calc (∑ u : Fin rF, _ * Tℓ u w)
        = ∑ u : Fin rF, (∑ t : Fin kI, mℓ t j * P_I t u) * Tℓ u w :=
          Finset.sum_congr rfl fun u _ ↦ congrArg (· * Tℓ u w) (hbase u)
      _ = ∑ t : Fin kI, mℓ t j * (∑ u : Fin rF, P_I t u * Tℓ u w) := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ t : Fin kI, mℓ t j * P (finProdFinEquiv (ℓ, t)) w := Finset.sum_congr rfl fun t _ ↦ by
          rw [apply_finProdFinEquiv P ℓ t w, hTℓ, Matrix.mul_apply]

/-- **Main Bandwidth-Optimality Theorem (`piggybackVectorConvertibleCode`)**. -/
theorem isBandwidthOptimal_piggybackVectorConvertibleCode {kI rI rF lam : ℕ} (hrI : 1 ≤ rI)
    (hrF : rI < rF) (hkI : rF < kI) (hlam : 2 ≤ lam) {P : Matrix (Fin (lam * kI)) (Fin rF) F}
    (hP : IsBlockReconstructible kI lam rF P) :
    (piggybackVectorConvertibleCode hrI hrF hP).IsBandwidthOptimal := by
  rw [VectorConvertibleCode.isBandwidthOptimal_def]
  refine ⟨isVectorMDSConvertible_piggybackVectorConvertibleCode (by omega) hrI hrF hlam hP, ?_⟩
  rw [bandwidthCost_piggybackVectorConvertibleCode, optimalBandwidthCost_of_lt hrF hkI]
  set g := Nat.gcd rF rI; set α := piggybackAlpha rF rI; set β := piggybackBeta rF rI
  have hrF_eq : (rF : ℚ) = (g : ℚ) * (α : ℚ) :=
    by exact_mod_cast (gcd_mul_piggybackAlpha rF rI).symm
  have hrI_eq : (rI : ℚ) = (g : ℚ) * (β : ℚ) :=
    by exact_mod_cast (gcd_mul_piggybackBeta rF rI).symm
  have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right rF hrI).ne'
  have hα_pos : 1 ≤ α := one_le_piggybackAlpha (by omega : 0 < rF)
  have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast (by omega : α ≠ 0)
  have hsub : ((α - β : ℕ) : ℚ) = (α : ℚ) - (β : ℚ) :=
    Nat.cast_sub (piggybackBeta_lt_piggybackAlpha hrI hrF).le
  push_cast [hsub]; rw [hrF_eq, hrI_eq]; field_simp [hg_ne, hα_ne]; ring

/-- Read bandwidth `44`, write bandwidth `18`, total bandwidth `62`, and `IsBandwidthOptimal` for
the `(lam = 2, kI = 8, rI = 2, rF = 6)` piggybacking construction (`α = 3`, `β = 1`). -/
theorem isBandwidthOptimal_piggyback_example {P : Matrix (Fin (2 * 8)) (Fin 6) F}
    (hP : IsBlockReconstructible 8 2 6 P) :
    piggybackAlpha 6 2 = 3 ∧ piggybackBeta 6 2 = 1 ∧
    (piggybackVectorConvertibleCode (by decide : 1 ≤ 2) (by decide : 2 < 6) hP).readBandwidth = 44 ∧
    (piggybackVectorConvertibleCode (by decide : 1 ≤ 2) (by decide : 2 < 6) hP).writeBandwidth
      = 18 ∧
    (piggybackVectorConvertibleCode (by decide : 1 ≤ 2) (by decide : 2 < 6) hP).bandwidthCost = 62 ∧
    (piggybackVectorConvertibleCode (by decide : 1 ≤ 2) (by decide : 2 < 6)
      hP).IsBandwidthOptimal :=
  ⟨by decide, by decide, by rw [readBandwidth_piggybackVectorConvertibleCode]; decide,
   by rw [writeBandwidth_piggybackVectorConvertibleCode]; decide,
   by rw [bandwidthCost_piggybackVectorConvertibleCode]; decide,
   isBandwidthOptimal_piggybackVectorConvertibleCode (by decide) (by decide) (by decide)
     (by decide) hP⟩

end PiggybackConstruction

/-! ### 3. Sub-packetization optimality (`rF / gcd(rF, rI) ≤ α`) and `ZMod 17` benchmark -/

section SubPacketizationOptimality

variable {F : Type*} [Field F] {kI rI rF lam α : ℕ}

/-- **Per-unchanged-disk download identity** (`dU * rF = α * (rF - rI)`). -/
theorem card_readSub_unchangedDisks_mul_eq_of_isBandwidthOptimal
    {C : VectorConvertibleCode F kI rI rF lam α} (hrF : rI < rF) (hkI : rF < kI)
    (hOpt : C.IsBandwidthOptimal) {dU : ℕ}
    (hUnch : ∀ z ∈ C.unchangedDisks, (C.readSub z.1 z.2).card = dU)
    (hRet : ∀ z ∈ C.retiredDisks, (C.readSub z.1 z.2).card = α) : dU * rF = α * (rF - rI) := by
  have hRB_nat : C.readBandwidth = lam * kI * dU + lam * rI * α := by
    rw [C.readBandwidth_eq_sum_unchangedDisks_add_sum_retiredDisks,
      Finset.sum_congr rfl hUnch, Finset.sum_congr rfl hRet, Finset.sum_const, Finset.sum_const,
      hOpt.card_unchangedDisks_eq, hOpt.card_retiredDisks_eq, smul_eq_mul, smul_eq_mul]
  have hRB_rat := hOpt.readBandwidth_eq_optimalReadBandwidth
  rw [hRB_nat, optimalReadBandwidth_of_lt hrF hkI] at hRB_rat
  have hrF_ne : (rF : ℚ) ≠ 0 := by exact_mod_cast (by omega : 0 < rF).ne'
  have hmul_rat : (((lam * kI * dU + lam * rI * α) * rF : ℕ) : ℚ) =
      ((lam * rI * α * rF + lam * kI * (α * (rF - rI)) : ℕ) : ℚ) := by
    have h1 := congrArg (· * (rF : ℚ)) hRB_rat
    have hsub : ((rF - rI : ℕ) : ℚ) = (rF : ℚ) - (rI : ℚ) := Nat.cast_sub hrF.le
    push_cast [hsub] at h1 ⊢
    calc (((lam : ℚ) * (kI : ℚ) * (dU : ℚ) + (lam : ℚ) * (rI : ℚ) * (α : ℚ)) * (rF : ℚ))
        = (lam : ℚ) * (α : ℚ) * ((rI : ℚ) + (kI : ℚ) * (1 - (rI : ℚ) / (rF : ℚ))) * (rF : ℚ) := h1
      _ = _ := by field_simp [hrF_ne]
  have hmul_nat : (lam * kI * dU + lam * rI * α) * rF =
      lam * rI * α * rF + lam * kI * (α * (rF - rI)) := by exact_mod_cast hmul_rat
  have hcancel1 : lam * kI * (dU * rF) = lam * kI * (α * (rF - rI)) := by
    have : (lam * kI * dU + lam * rI * α) * rF = lam * kI * (dU * rF) + lam * rI * α * rF := by ring
    omega
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos hOpt.isVectorMDSConvertible.lam_pos hOpt.isVectorMDSConvertible.one_le_kI) hcancel1

/-- **Sub-packetization divisibility lower bound** (`(rF / Nat.gcd rF rI) ∣ α`). -/
theorem piggybackAlpha_dvd_of_isBandwidthOptimal
    {C : VectorConvertibleCode F kI rI rF lam α} (hrF : rI < rF) (hkI : rF < kI)
    (hOpt : C.IsBandwidthOptimal)
    (hUnch : ∃ dU : ℕ, ∀ z ∈ C.unchangedDisks, (C.readSub z.1 z.2).card = dU)
    (hRet : ∀ z ∈ C.retiredDisks, (C.readSub z.1 z.2).card = α) : piggybackAlpha rF rI ∣ α := by
  obtain ⟨dU, hdU⟩ := hUnch
  have heq := card_readSub_unchangedDisks_mul_eq_of_isBandwidthOptimal hrF hkI hOpt hdU hRet
  have hsum : rF * dU + α * rI = rF * α := by
    calc rF * dU + α * rI = dU * rF + α * rI := by ring
      _ = α * (rF - rI + rI) := by rw [heq, Nat.mul_add]
      _ = rF * α := by rw [Nat.sub_add_cancel hrF.le, mul_comm]
  have hdU_le : dU ≤ α :=
    Nat.le_of_mul_le_mul_left (by omega : rF * dU ≤ rF * α) (by omega : 0 < rF)
  have hdvd_rF : rF ∣ α * rI := ⟨α - dU, by rw [Nat.mul_sub_left_distrib]; omega⟩
  have hdvd_gcd : Nat.gcd rF rI * piggybackAlpha rF rI ∣
      Nat.gcd rF rI * (α * piggybackBeta rF rI) := by
    rw [gcd_mul_piggybackAlpha, ← Nat.mul_left_comm α, gcd_mul_piggybackBeta]; exact hdvd_rF
  exact (coprime_piggybackAlpha_piggybackBeta (by omega)).dvd_of_dvd_mul_right
    ((Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_left rI (by omega))).mp hdvd_gcd)

/-- **Sub-packetization optimality** (`rF / Nat.gcd rF rI ≤ α`). -/
theorem piggybackAlpha_le_of_isBandwidthOptimal
    {C : VectorConvertibleCode F kI rI rF lam α} (hrF : rI < rF) (hkI : rF < kI)
    (hOpt : C.IsBandwidthOptimal)
    (hUnch : ∃ dU : ℕ, ∀ z ∈ C.unchangedDisks, (C.readSub z.1 z.2).card = dU)
    (hRet : ∀ z ∈ C.retiredDisks, (C.readSub z.1 z.2).card = α) : piggybackAlpha rF rI ≤ α :=
  Nat.le_of_dvd hOpt.isVectorMDSConvertible.one_le_alpha
    (piggybackAlpha_dvd_of_isBandwidthOptimal hrF hkI hOpt hUnch hRet)

/-- `piggybackVectorConvertibleCode` downloads `α - β` sub-symbols from every unchanged disk. -/
theorem exists_card_readSub_unchangedDisks_piggybackVectorConvertibleCode {kI rI rF lam : ℕ}
    (hrI : 1 ≤ rI) (hrF : rI < rF) {P : Matrix (Fin (lam * kI)) (Fin rF) F}
    (hP : IsBlockReconstructible kI lam rF P) :
    ∃ dU : ℕ, ∀ z ∈ (piggybackVectorConvertibleCode hrI hrF hP).unchangedDisks,
      ((piggybackVectorConvertibleCode hrI hrF hP).readSub z.1 z.2).card = dU := by
  refine ⟨piggybackAlpha rF rI - piggybackBeta rF rI, fun z hz ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, rfl⟩ := (VectorConvertibleCode.mem_unchangedDisks _).mp hz
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hw
  change ((piggybackVectorConvertibleCode hrI hrF hP).readSub p.1 (Sum.inl p.2)).card = _
  rw [piggybackVectorConvertibleCode_readSub_inl,
    card_filter_le_fin (piggybackBeta_lt_piggybackAlpha hrI hrF).le]

/-- `piggybackVectorConvertibleCode` downloads all `α` sub-symbols from every retired disk. -/
theorem card_readSub_retiredDisks_piggybackVectorConvertibleCode {kI rI rF lam : ℕ}
    (hrI : 1 ≤ rI) (hrF : rI < rF) {P : Matrix (Fin (lam * kI)) (Fin rF) F}
    (hP : IsBlockReconstructible kI lam rF P) :
    ∀ z ∈ (piggybackVectorConvertibleCode hrI hrF hP).retiredDisks,
      ((piggybackVectorConvertibleCode hrI hrF hP).readSub z.1 z.2).card =
        piggybackAlpha rF rI := by
  intro ⟨ℓ, u⟩ hz; rcases u with t | i
  · exact False.elim <| (VectorConvertibleCode.mem_retiredDisks _).mp hz <|
      (VectorConvertibleCode.mem_unchangedDisks _).mpr
        ⟨⟨Sum.inl (ℓ, t), Finset.mem_image_of_mem Sum.inl (Finset.mem_univ (ℓ, t))⟩, rfl⟩
  · rw [piggybackVectorConvertibleCode_readSub_inr, Finset.card_univ, Fintype.card_fin]

end SubPacketizationOptimality

/-- Non-degenerate `(lam = 2, kI = 5, rI = 2, rF = 4, α = 2)` Cauchy benchmark over `ZMod 17`. -/
theorem exists_isBandwidthOptimal_zmod_seventeen :
    ∃ (F : Type) (_ : Field F) (P : Matrix (Fin (2 * 5)) (Fin 4) F)
      (C : VectorConvertibleCode F 5 2 4 2 (piggybackAlpha 4 2)),
      Nat.card F = 17 ∧ piggybackAlpha 4 2 = 2 ∧ IsBlockReconstructible 5 2 4 P ∧
      C.IsBandwidthOptimal ∧ (∃ dU : ℕ, ∀ z ∈ C.unchangedDisks, (C.readSub z.1 z.2).card = dU) ∧
      (∀ z ∈ C.retiredDisks, (C.readSub z.1 z.2).card = piggybackAlpha 4 2) := by
  let x : Fin (2 * 5) → ZMod 17 := ![3, 4, 5, 6, 7, 14, 13, 12, 11, 10]
  let y : Fin 4 → ZMod 17 := ![1, 16, 2, 15]
  have hx : Function.Injective x := by decide
  have hy : Function.Injective y := by decide
  have hxy : ∀ i j, x i ≠ y j := by decide
  have hc : ∀ (i : Fin 4) (t : Fin 5),
      x ⟨1 * 5 + t.1, rowBlock_index_lt (1 : Fin 2) t⟩ - y i =
      -(x ⟨0 * 5 + t.1, rowBlock_index_lt (0 : Fin 2) t⟩ - y (![1, 0, 3, 2] i)) := by decide
  have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P := Matrix.rectCauchySub x y
  have hP_par : IsParallelBlockReconstructible 5 2 4 P := by
    refine isParallelBlockReconstructible_of_forall_entry (by omega)
      (Matrix.isSuperregular_rectCauchySub hx hy hxy) fun ℓ i ↦ ?_
    fin_cases ℓ
    · exact ⟨i, 1, fun _ ↦ by simp⟩
    · exact ⟨![1, 0, 3, 2] i, -1, fun t ↦ by
        simp only [P, rowBlock_apply, Matrix.rectCauchySub_apply]
        rw [hc i t, inv_neg, neg_one_mul]⟩
  have hP := hP_par.isBlockReconstructible
  exact ⟨ZMod 17, inferInstance, P,
    piggybackVectorConvertibleCode (by decide : 1 ≤ 2) (by decide : 2 < 4) hP, Nat.card_zmod 17,
    by decide, hP, isBandwidthOptimal_piggybackVectorConvertibleCode (by decide) (by decide)
      (by decide) (by decide) hP,
    exists_card_readSub_unchangedDisks_piggybackVectorConvertibleCode _ _ hP,
    card_readSub_retiredDisks_piggybackVectorConvertibleCode _ _ hP⟩

end Papers.arxiv_2508_06219
