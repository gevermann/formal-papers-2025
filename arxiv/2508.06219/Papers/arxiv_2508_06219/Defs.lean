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

public import PaperLib.InformationTheory.Coding.Superregular

/-!
# Merge-Regime MDS Convertible Codes and Access Cost Bounds

This module formalizes Section II.A and the access-optimality foundations in Section II.B of
Vinayak Ramkumar, Xiangliang Kong, G. Yeswanth Sai, Myna Vajha, and M. Nikhil Krishnan,
*On MDS Convertible Codes in the Merge Regime* (`arXiv:2508.06219`), establishing the
foundational carriers and access-cost lower bounds for scalar MDS convertible codes in the merge
regime:

1. **Merge-regime convertible codes (`ConvertibleCode`, `ConvertibleCode.IsMDSConvertible`)**:
   data-only carrier coupling an initial linear code on `Fin kI ⊕ Fin rI`, a final linear code on
   `(Fin lam × Fin kI) ⊕ Fin rF`, per-codeword read sets `readSet`, and a parity reconstruction
   map `reconstruct`, together with `mergedWord`, `readAccessCost`, `writeAccessCost`, `accessCost`,
   and `IsMDSConvertible`, proving automatic `F`-linearity and the linear isomorphism
   `IsMDSConvertible.convertLinearEquiv : (Fin lam → C.initCode) ≃ₗ[F] C.finalCode` from MDS
   information-set uniqueness alone.
2. **Tight Maturana–Rashmi access cost lower bound and default scheme (`optimalAccessCost`,
   `defaultConvertibleCode`)**: proof under standard Lean axioms that every MDS convertible code
   satisfies `kI ≤ (C.readSet ℓ).card` or reads at least `rF` parity symbols from codeword `ℓ`,
   yielding the sharp piecewise lower bound `optimalAccessCost kI rI rF lam ≤ C.accessCost`, matched
   for `¬ rF ≤ min rI kI` by `defaultConvertibleCode`.
3. **Access-optimality, per-symbol access-optimality, `r^F = 1`, and parity omission
   (`IsAccessOptimal`, `IsPerSymbolAccessOptimal`, `singleParityConvertibleCode`,
   `ConvertibleCode.truncateParity`)**: formalization of aggregate and per-symbol access-optimal
   MDS convertible codes, the explicit `r^F = 1` systematic merge construction, and parity-omission
   truncation from `rF` to any `rF' ≤ rF`.

## Main declarations

* `Papers.arxiv_2508_06219.ConvertibleCode`,
  `Papers.arxiv_2508_06219.ConvertibleCode.mergedWord`,
  `Papers.arxiv_2508_06219.ConvertibleCode.readAccessCost`,
  `Papers.arxiv_2508_06219.ConvertibleCode.writeAccessCost`,
  `Papers.arxiv_2508_06219.ConvertibleCode.accessCost`.
* `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible.isInformationSet_initCode`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible.isInformationSet_finalCode`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible.reconstruct_zero`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible.convertLinearEquiv`.
* `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible.le_card_readSet_or_le_card_parity`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsMDSConvertible.optimalAccessCost_le`,
  `Papers.arxiv_2508_06219.optimalAccessCost`,
  `Papers.arxiv_2508_06219.defaultConvertibleCode`,
  `Papers.arxiv_2508_06219.isMDSConvertible_defaultConvertibleCode`,
  `Papers.arxiv_2508_06219.defaultConvertibleCode_accessCost_eq_optimalAccessCost`.
* `Papers.arxiv_2508_06219.ConvertibleCode.IsAccessOptimal`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsPerSymbolAccessOptimal`,
  `Papers.arxiv_2508_06219.singleParityConvertibleCode`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_singleParityConvertibleCode`,
  `Papers.arxiv_2508_06219.ConvertibleCode.truncateParity`,
  `Papers.arxiv_2508_06219.ConvertibleCode.IsPerSymbolAccessOptimal.truncateParity`.

## Source correspondence

* `journal.tex`:
  * Section I (`journal.tex:190–196`) & Section II.A (`\label{sec:ao}`, `journal.tex:338–369`):
    * Definition 1 (MDS Convertible Code, `journal.tex:338–340`): `ConvertibleCode`,
      `ConvertibleCode.IsMDSConvertible`, `ConvertibleCode.IsMDSConvertible.convertLinearEquiv`.
    * Access cost lower bound & default scheme (`journal.tex:190–196, 346–348`):
      `optimalAccessCost`, `ConvertibleCode.IsMDSConvertible.le_card_readSet_or_le_card_parity`,
      `ConvertibleCode.IsMDSConvertible.optimalAccessCost_le`, `defaultConvertibleCode`,
      `isMDSConvertible_defaultConvertibleCode`,
      `defaultConvertibleCode_accessCost_eq_optimalAccessCost`.
    * Definition 2 (Access-Optimal MDS Convertible Code, `journal.tex:363–365`):
      `ConvertibleCode.IsAccessOptimal`, `ConvertibleCode.isAccessOptimal_iff_readAccessCost_le`,
      `ConvertibleCode.IsAccessOptimal.accessCost_eq`.
    * Trivial `r^F = 1` systematic merge (`journal.tex:368`): `singleParityConvertibleCode`,
      `isPerSymbolAccessOptimal_singleParityConvertibleCode`.
  * Section II.B (`\label{sec:pmatrix_persym_ao}`, `journal.tex:372–391`):
    * Definition 3: `ConvertibleCode.IsPerSymbolAccessOptimal`.
    * Parity-omission reduction (`journal.tex:391`): `ConvertibleCode.truncateParity`,
      `ConvertibleCode.IsPerSymbolAccessOptimal.truncateParity`.

## Formalization notes

None. Note that in the informal summary at `journal.tex:348`, the text writes
`r^F > max{k^I, r^I}` when recalling the regime where read access cost is at least `\lambda k^I`,
whereas the displayed Maturana–Rashmi formula at `journal.tex:190–195` states the sharp complement
`¬ (r^F ≤ min{r^I, k^I})`. Both `card_readSet_ge_of_not_le` and `mul_le_readAccessCost_of_not_le`
prove the stronger `¬ (r^F ≤ min kI rI)` lower bound unconditionally under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding
open scoped Matrix

/-! ### 1. Merge-regime convertible codes, data-preserving conversion, and automatic linearity -/

/-- A scalar **merge-regime convertible code** over `F` with initial message dimension `kI`,
initial redundancy `rI`, final redundancy `rF`, and merge factor `lam`: `lam` initial codewords in
`initCode` retain their `lam × kI` message coordinates `Sum.inl` and generate `rF` new parity
coordinates `Sum.inr` by reading `readSet ℓ` from each initial codeword `ℓ` and applying
`reconstruct`. -/
structure ConvertibleCode (F : Type*) [Semiring F] (kI rI rF lam : ℕ) where
  /-- Initial linear code on `kI` message coordinates and `rI` parity coordinates. -/
  initCode : LinearCode F (Fin kI ⊕ Fin rI)
  /-- Final linear code on `lam × kI` retained message coordinates and `rF` new parity
  coordinates. -/
  finalCode : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)
  /-- Disks read from each of the `lam` initial codewords during conversion. -/
  readSet : Fin lam → Finset (Fin kI ⊕ Fin rI)
  /-- Reconstruction procedure computing the `rF` new parity symbols from the read symbols. -/
  reconstruct : ((ℓ : Fin lam) → (readSet ℓ → F)) → (Fin rF → F)

namespace ConvertibleCode

section Semiring

variable {F : Type*} [Semiring F] {kI rI rF lam : ℕ}

/-- The merged word on `(Fin lam × Fin kI) ⊕ Fin rF` produced from `lam` initial codewords
`c : Fin lam → C.initCode` by retaining the `kI` message symbols `Sum.inl` of each `c ℓ` and
computing the `rF` parity symbols `Sum.inr` via `C.reconstruct`. -/
def mergedWord (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode) :
    (Fin lam × Fin kI) ⊕ Fin rF → F :=
  Sum.elim (fun p ↦ (c p.1 : Fin kI ⊕ Fin rI → F) (Sum.inl p.2))
    (C.reconstruct fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1)

/-- Definitional unfolding of `ConvertibleCode.mergedWord`. -/
theorem mergedWord_def (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode) :
    C.mergedWord c = Sum.elim (fun p ↦ (c p.1 : Fin kI ⊕ Fin rI → F) (Sum.inl p.2))
      (C.reconstruct fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1) := by rfl

@[simp, grind =]
theorem mergedWord_inl (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode)
    (p : Fin lam × Fin kI) :
    C.mergedWord c (Sum.inl p) = (c p.1 : Fin kI ⊕ Fin rI → F) (Sum.inl p.2) := by rfl

@[simp, grind =]
theorem mergedWord_inr (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode)
    (j : Fin rF) :
    C.mergedWord c (Sum.inr j) =
      C.reconstruct (fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1) j := by rfl

@[simp]
theorem mergedWord_comp_inl (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode) :
    C.mergedWord c ∘ Sum.inl = fun p ↦ (c p.1 : Fin kI ⊕ Fin rI → F) (Sum.inl p.2) := by rfl

@[simp]
theorem mergedWord_comp_inr (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode) :
    C.mergedWord c ∘ Sum.inr = C.reconstruct fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1 := by rfl

/-- Coordinatewise equality criterion for `ConvertibleCode.mergedWord`. -/
theorem mergedWord_eq_iff (C : ConvertibleCode F kI rI rF lam) (c : Fin lam → C.initCode)
    (y : (Fin lam × Fin kI) ⊕ Fin rF → F) :
    C.mergedWord c = y ↔
      (∀ p : Fin lam × Fin kI, (c p.1 : Fin kI ⊕ Fin rI → F) (Sum.inl p.2) = y (Sum.inl p)) ∧
        ∀ j : Fin rF,
          C.reconstruct (fun ℓ i ↦ (c ℓ : Fin kI ⊕ Fin rI → F) i.1) j = y (Sum.inr j) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · ext (p | j); exacts [h1 p, h2 j]

/-- Total number of disks read across all `lam` initial codewords during conversion. -/
def readAccessCost (C : ConvertibleCode F kI rI rF lam) : ℕ :=
  ∑ ℓ : Fin lam, (C.readSet ℓ).card

/-- Definitional unfolding of `ConvertibleCode.readAccessCost`. -/
theorem readAccessCost_def (C : ConvertibleCode F kI rI rF lam) :
    C.readAccessCost = ∑ ℓ : Fin lam, (C.readSet ℓ).card := by rfl

@[simp, grind =]
theorem readAccessCost_mk (initCode : LinearCode F (Fin kI ⊕ Fin rI))
    (finalCode : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF))
    (readSet : Fin lam → Finset (Fin kI ⊕ Fin rI))
    (reconstruct : ((ℓ : Fin lam) → (readSet ℓ → F)) → (Fin rF → F)) :
    (ConvertibleCode.mk initCode finalCode readSet reconstruct).readAccessCost =
      ∑ ℓ : Fin lam, (readSet ℓ).card := by rfl

/-- Uniform per-codeword read cardinality evaluates `readAccessCost` to `lam * s`. -/
theorem readAccessCost_eq_mul_of_card_eq (C : ConvertibleCode F kI rI rF lam) {s : ℕ}
    (h : ∀ ℓ : Fin lam, (C.readSet ℓ).card = s) :
    C.readAccessCost = lam * s := by
  rw [readAccessCost_def, Finset.sum_congr rfl fun ℓ _ ↦ h ℓ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Number of newly generated parity symbols written during conversion (`rF`). -/
def writeAccessCost (_ : ConvertibleCode F kI rI rF lam) : ℕ := rF

/-- Definitional unfolding of `ConvertibleCode.writeAccessCost`. -/
theorem writeAccessCost_def (C : ConvertibleCode F kI rI rF lam) : C.writeAccessCost = rF := by rfl

@[simp, grind =]
theorem writeAccessCost_eq (C : ConvertibleCode F kI rI rF lam) : C.writeAccessCost = rF := by rfl

/-- Total disk access cost `C.readAccessCost + rF` of the conversion procedure. -/
def accessCost (C : ConvertibleCode F kI rI rF lam) : ℕ := C.readAccessCost + rF

/-- Definitional unfolding of `ConvertibleCode.accessCost`. -/
theorem accessCost_def (C : ConvertibleCode F kI rI rF lam) :
    C.accessCost = C.readAccessCost + rF := by rfl

@[simp, grind =]
theorem accessCost_mk (initCode : LinearCode F (Fin kI ⊕ Fin rI))
    (finalCode : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF))
    (readSet : Fin lam → Finset (Fin kI ⊕ Fin rI))
    (reconstruct : ((ℓ : Fin lam) → (readSet ℓ → F)) → (Fin rF → F)) :
    (ConvertibleCode.mk initCode finalCode readSet reconstruct).accessCost =
      (∑ ℓ : Fin lam, (readSet ℓ).card) + rF := by rfl

/-- The total access cost decomposes into read access cost plus write access cost. -/
theorem accessCost_eq_readAccessCost_add_writeAccessCost (C : ConvertibleCode F kI rI rF lam) :
    C.accessCost = C.readAccessCost + C.writeAccessCost := by rfl

end Semiring

variable {F : Type*} [Field F] [DecidableEq F] {kI rI rF lam : ℕ}

/-- A `ConvertibleCode F kI rI rF lam` is an **MDS convertible code** in the merge regime if
`2 ≤ lam`, `C.initCode` is an `[kI + rI, kI]` MDS code, `C.finalCode` is a `[lam * kI + rF,
lam * kI]` MDS code, and `C.mergedWord c` belongs to `C.finalCode` for every `lam`-tuple of initial
codewords `c : Fin lam → C.initCode`. -/
def IsMDSConvertible (C : ConvertibleCode F kI rI rF lam) : Prop :=
  2 ≤ lam ∧ Module.finrank F C.initCode = kI ∧ IsMDS C.initCode ∧
    Module.finrank F C.finalCode = lam * kI ∧ IsMDS C.finalCode ∧
    ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode

/-- Definitional expansion of `ConvertibleCode.IsMDSConvertible`. -/
theorem isMDSConvertible_def (C : ConvertibleCode F kI rI rF lam) :
    C.IsMDSConvertible ↔
      2 ≤ lam ∧ Module.finrank F C.initCode = kI ∧ IsMDS C.initCode ∧
        Module.finrank F C.finalCode = lam * kI ∧ IsMDS C.finalCode ∧
        ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode := by rfl

@[simp, grind =]
theorem isMDSConvertible_iff (C : ConvertibleCode F kI rI rF lam) :
    C.IsMDSConvertible ↔
      2 ≤ lam ∧ Module.finrank F C.initCode = kI ∧ IsMDS C.initCode ∧
        Module.finrank F C.finalCode = lam * kI ∧ IsMDS C.finalCode ∧
        ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode := by rfl

namespace IsMDSConvertible

variable {C : ConvertibleCode F kI rI rF lam}

/-- Merge-regime lower bound `2 ≤ lam` for an MDS convertible code. -/
theorem two_le_lam (hC : C.IsMDSConvertible) : 2 ≤ lam := hC.1

/-- Positivity bound `1 ≤ lam` for an MDS convertible code. -/
theorem one_le_lam (hC : C.IsMDSConvertible) : 1 ≤ lam := by have := hC.two_le_lam; omega

/-- Strict positivity `0 < lam` for an MDS convertible code. -/
theorem lam_pos (hC : C.IsMDSConvertible) : 0 < lam := by have := hC.two_le_lam; omega

/-- Dimension of the initial code of an MDS convertible code. -/
theorem finrank_initCode (hC : C.IsMDSConvertible) : Module.finrank F C.initCode = kI := hC.2.1

/-- The initial code of an MDS convertible code is MDS. -/
theorem isMDS_initCode (hC : C.IsMDSConvertible) : IsMDS C.initCode := hC.2.2.1

/-- Dimension of the final code of an MDS convertible code. -/
theorem finrank_finalCode (hC : C.IsMDSConvertible) : Module.finrank F C.finalCode = lam * kI :=
  hC.2.2.2.1

/-- The final code of an MDS convertible code is MDS. -/
theorem isMDS_finalCode (hC : C.IsMDSConvertible) : IsMDS C.finalCode := hC.2.2.2.2.1

/-- Every `lam`-tuple of initial codewords merges into a valid codeword of `C.finalCode`. -/
theorem mergedWord_mem (hC : C.IsMDSConvertible) (c : Fin lam → C.initCode) :
    C.mergedWord c ∈ C.finalCode := hC.2.2.2.2.2 c

/-- Because an MDS code is nonzero (`C.initCode ≠ ⊥`), the initial message dimension `kI` is at
least `1`. -/
theorem one_le_kI (hC : C.IsMDSConvertible) : 1 ≤ kI := by
  have _ : Nontrivial C.initCode := Submodule.nontrivial_iff_ne_bot.mpr hC.isMDS_initCode.ne_bot
  have hpos : 0 < Module.finrank F C.initCode := Module.finrank_pos
  rwa [hC.finrank_initCode] at hpos

/-- Strict positivity `0 < kI` for an MDS convertible code. -/
theorem kI_pos (hC : C.IsMDSConvertible) : 0 < kI := hC.one_le_kI

/-- The `kI` message coordinates `Set.range Sum.inl` form an information set for `C.initCode`. -/
theorem isInformationSet_initCode (hC : C.IsMDSConvertible) :
    IsInformationSet C.initCode (Set.range (Sum.inl : Fin kI → Fin kI ⊕ Fin rI)) := by
  refine (isMDS_iff_forall_isInformationSet hC.isMDS_initCode.ne_bot).mp hC.isMDS_initCode _ ?_
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin, hC.finrank_initCode]

/-- The `lam × kI` retained message coordinates `Set.range Sum.inl` form an information set for
`C.finalCode`. -/
theorem isInformationSet_finalCode (hC : C.IsMDSConvertible) :
    IsInformationSet C.finalCode
      (Set.range (Sum.inl : Fin lam × Fin kI → (Fin lam × Fin kI) ⊕ Fin rF)) := by
  refine (isMDS_iff_forall_isInformationSet hC.isMDS_finalCode.ne_bot).mp hC.isMDS_finalCode _ ?_
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    hC.finrank_finalCode]

/-- Automatic zero preservation of `mergedWord`: the unique codeword in `C.finalCode` with zero
message symbols is `0`. -/
theorem mergedWord_zero (hC : C.IsMDSConvertible) : C.mergedWord 0 = 0 := by
  have heq : (⟨C.mergedWord 0, hC.mergedWord_mem 0⟩ : C.finalCode) = 0 :=
    hC.isInformationSet_finalCode.ext fun ⟨_, p, hp⟩ ↦ by subst hp; simp
  exact congrArg Subtype.val heq

/-- Automatic zero preservation of `C.reconstruct`: even without assuming `C.reconstruct` is linear,
MDS uniqueness on `C.finalCode` forces `C.reconstruct 0 = 0`. -/
theorem reconstruct_zero (hC : C.IsMDSConvertible) : C.reconstruct 0 = 0 := by
  ext j; have h0 := congrFun hC.mergedWord_zero (Sum.inr j); rw [mergedWord_inr] at h0; exact h0

/-- Automatic additivity of `mergedWord` forced by information-set uniqueness on `C.finalCode`. -/
theorem mergedWord_add (hC : C.IsMDSConvertible) (c₁ c₂ : Fin lam → C.initCode) :
    C.mergedWord (c₁ + c₂) = C.mergedWord c₁ + C.mergedWord c₂ := by
  have heq : (⟨C.mergedWord (c₁ + c₂), hC.mergedWord_mem (c₁ + c₂)⟩ : C.finalCode) =
      ⟨C.mergedWord c₁, hC.mergedWord_mem c₁⟩ + ⟨C.mergedWord c₂, hC.mergedWord_mem c₂⟩ :=
    hC.isInformationSet_finalCode.ext fun ⟨_, p, hp⟩ ↦ by subst hp; simp
  exact congrArg Subtype.val heq

/-- Automatic `F`-scalar homogeneity of `mergedWord` forced by information-set uniqueness on
`C.finalCode`. -/
theorem mergedWord_smul (hC : C.IsMDSConvertible) (a : F) (c : Fin lam → C.initCode) :
    C.mergedWord (a • c) = a • C.mergedWord c := by
  have heq : (⟨C.mergedWord (a • c), hC.mergedWord_mem (a • c)⟩ : C.finalCode) =
      a • ⟨C.mergedWord c, hC.mergedWord_mem c⟩ :=
    hC.isInformationSet_finalCode.ext fun ⟨_, p, hp⟩ ↦ by subst hp; simp
  exact congrArg Subtype.val heq

/-- The conversion procedure of an MDS convertible code automatically defines an `F`-linear
isomorphism `(Fin lam → C.initCode) ≃ₗ[F] C.finalCode`. -/
def convertLinearEquiv (hC : C.IsMDSConvertible) : (Fin lam → C.initCode) ≃ₗ[F] C.finalCode :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦ ⟨C.mergedWord c, hC.mergedWord_mem c⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (hC.mergedWord_add c₁ c₂)
      map_smul' := fun a c ↦ Subtype.ext (hC.mergedWord_smul a c) }
    (by
      have hinj : Function.Injective
          (fun c : Fin lam → C.initCode ↦ (⟨C.mergedWord c, hC.mergedWord_mem c⟩ : C.finalCode)) :=
        fun c₁ c₂ h ↦ funext fun ℓ ↦ hC.isInformationSet_initCode.ext fun ⟨_, t, ht⟩ ↦ by
          subst ht
          simpa only [mergedWord_inl] using congrFun (congrArg Subtype.val h) (Sum.inl (ℓ, t))
      have hfin : Module.finrank F (Fin lam → C.initCode) = Module.finrank F C.finalCode := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, hC.finrank_initCode, hC.finrank_finalCode]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩)

@[simp, grind =]
theorem coe_convertLinearEquiv_apply (hC : C.IsMDSConvertible) (c : Fin lam → C.initCode) :
    (hC.convertLinearEquiv c : (Fin lam × Fin kI) ⊕ Fin rF → F) = C.mergedWord c := by rfl

@[simp]
theorem convertLinearEquiv_symm_inl (hC : C.IsMDSConvertible)
    (y : C.finalCode) (ℓ : Fin lam) (t : Fin kI) :
    (hC.convertLinearEquiv.symm y ℓ : Fin kI ⊕ Fin rI → F) (Sum.inl t) =
      (y : (Fin lam × Fin kI) ⊕ Fin rF → F) (Sum.inl (ℓ, t)) := by
  have hy := hC.convertLinearEquiv.apply_symm_apply y
  simpa only [coe_convertLinearEquiv_apply, mergedWord_inl] using
    congrFun (congrArg Subtype.val hy) (Sum.inl (ℓ, t))

/-! ### 2. Tight Maturana–Rashmi access cost lower bound and the default conversion scheme -/

/-- **Maturana–Rashmi per-codeword read lower bound**: for every MDS convertible code and every
initial codeword index `ℓ : Fin lam`, the conversion procedure either reads at least `kI` disks from
codeword `ℓ` or reads at least `rF` parity disks from codeword `ℓ`. -/
theorem le_card_readSet_or_le_card_parity (hC : C.IsMDSConvertible) (ℓ : Fin lam) :
    kI ≤ (C.readSet ℓ).card ∨
      rF ≤ (Finset.univ.filter fun j : Fin rI ↦ Sum.inr j ∈ C.readSet ℓ).card := by
  by_contra h
  push Not at h
  obtain ⟨hk, hp⟩ := h
  set B : Finset (Fin kI) := Finset.univ.filter fun t : Fin kI ↦ Sum.inl t ∈ C.readSet ℓ
  set P : Finset (Fin rI) := Finset.univ.filter fun j : Fin rI ↦ Sum.inr j ∈ C.readSet ℓ
  have hsplit : C.readSet ℓ =
      B.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ P.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (t | j) <;> simp [B, P]
  have hdisjBP : Disjoint (B.map ⟨Sum.inl, Sum.inl_injective⟩)
      (P.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro u huB huP
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp huB
    obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp huP
    cases hEq
  have hcardR : (C.readSet ℓ).card = B.card + P.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisjBP, Finset.card_map, Finset.card_map]
  have hsdiffB : (Finset.univ \ B).card + B.card = kI := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  have hU_le : kI - 1 - (C.readSet ℓ).card ≤ (Finset.univ \ B).card := by omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hU_le
  set U' : Finset (Fin kI ⊕ Fin rI) := U.map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisjRU : Disjoint (C.readSet ℓ) U' := by
    rw [Finset.disjoint_right]
    intro u huU htR
    obtain ⟨t, htU, rfl⟩ := Finset.mem_map.mp huU
    exact (Finset.mem_sdiff.mp (hU_sub htU)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htR⟩)
  set W : Finset (Fin kI ⊕ Fin rI) := C.readSet ℓ ∪ U'
  have hW_card : W.card = kI - 1 := by
    rw [Finset.card_union_of_disjoint hdisjRU, Finset.card_map, hU_card]; omega
  let resW : C.initCode →ₗ[F] (W → F) :=
    (LinearMap.funLeft F F (Subtype.val : W → Fin kI ⊕ Fin rI)).domRestrict C.initCode
  have hker_ne : LinearMap.ker resW ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [hC.finrank_initCode, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hW_card] at hle
    omega
  obtain ⟨x₀, hx₀W, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx₀_vanish : ∀ u ∈ W, (x₀ : Fin kI ⊕ Fin rI → F) u = 0 := fun u hu ↦
    congrFun (LinearMap.mem_ker.mp hx₀W) ⟨u, hu⟩
  let c : Fin lam → C.initCode := Pi.single ℓ x₀
  have hc_ne : c ≠ 0 := fun hc0 ↦ hx₀_ne (by simpa [c] using congrFun hc0 ℓ)
  have hread_zero :
      (fun (m : Fin lam) (i : C.readSet m) ↦ (c m : Fin kI ⊕ Fin rI → F) i.1) = 0 := by
    ext m i
    by_cases hm : m = ℓ
    · subst hm; simpa [c] using hx₀_vanish i.1 (Finset.mem_union_left U' i.2)
    · simp [c, Pi.single_eq_of_ne hm]
  have hd_inr : ∀ j : Fin rF, C.mergedWord c (Sum.inr j) = 0 := fun j ↦ by
    rw [mergedWord_inr, hread_zero, hC.reconstruct_zero, Pi.zero_apply]
  have hd_ne : C.mergedWord c ≠ 0 := fun hd0 ↦
    hc_ne (hC.convertLinearEquiv.injective (Subtype.ext (hd0.trans hC.mergedWord_zero.symm)))
  have hsupp_gt : Fintype.card ((Fin lam × Fin kI) ⊕ Fin rF) - Module.finrank F C.finalCode <
      (Function.support (C.mergedWord c)).ncard :=
    (isMDS_iff_forall_ncard_support_gt hC.isMDS_finalCode.ne_bot).mp hC.isMDS_finalCode
      (C.mergedWord c) (hC.mergedWord_mem c) hd_ne
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    hC.finrank_finalCode, Nat.add_sub_cancel_left] at hsupp_gt
  let emb : Fin kI ↪ (Fin lam × Fin kI) ⊕ Fin rF :=
    ⟨fun t ↦ Sum.inl (ℓ, t), fun _ _ h12 ↦ (Prod.mk.inj (Sum.inl.inj h12)).2⟩
  set S : Finset ((Fin lam × Fin kI) ⊕ Fin rF) := (Finset.univ \ (B ∪ U)).map emb
  have hsupp_sub : Function.support (C.mergedWord c) ⊆ (S : Set ((Fin lam × Fin kI) ⊕ Fin rF)) := by
    intro z hz
    rw [Function.mem_support] at hz
    rcases z with ⟨m, t⟩ | j
    · by_cases hm : m = ℓ
      · subst hm
        refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t,
          fun htBU ↦ hz ?_⟩, rfl⟩)
        have htW : Sum.inl t ∈ W := by
          rcases Finset.mem_union.mp htBU with htB | htU
          · exact Finset.mem_union_left U' (Finset.mem_filter.mp htB).2
          · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, htU, rfl⟩)
        simpa [c] using hx₀_vanish (Sum.inl t) htW
      · exact False.elim (hz (by simp [c, Pi.single_eq_of_ne hm]))
    · exact False.elim (hz (hd_inr j))
  have hdisjBU : Disjoint B U :=
    Finset.disjoint_right.mpr fun t htU ↦ (Finset.mem_sdiff.mp (hU_sub htU)).2
  have hS_card : S.card = P.card + 1 := by
    have hsdiffBU : (Finset.univ \ (B ∪ U)).card + (B ∪ U).card = kI := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (B ∪ U))
    rw [Finset.card_union_of_disjoint hdisjBU] at hsdiffBU
    rw [Finset.card_map]; omega
  have hsupp_le : (Function.support (C.mergedWord c)).ncard ≤ P.card + 1 :=
    (Set.ncard_le_ncard hsupp_sub).trans ((Set.ncard_coe_finset S).trans hS_card).le
  omega

/-- In the regime `rF ≤ min kI rI`, every initial codeword `ℓ` has at least `rF` disks read. -/
theorem card_readSet_ge_of_le (hC : C.IsMDSConvertible) (hr : rF ≤ min kI rI) (ℓ : Fin lam) :
    rF ≤ (C.readSet ℓ).card := by
  rcases hC.le_card_readSet_or_le_card_parity ℓ with hk | hp
  · exact (le_trans hr (min_le_left kI rI)).trans hk
  · have hsub : (Finset.univ.filter fun j : Fin rI ↦ Sum.inr j ∈ C.readSet ℓ).map
        ⟨Sum.inr, Sum.inr_injective⟩ ⊆ C.readSet ℓ := fun u hu ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu; exact (Finset.mem_filter.mp hj).2
    exact hp.trans ((Finset.card_map _).symm.le.trans (Finset.card_le_card hsub))

/-- In the regime `rF ≤ min kI rI`, the aggregate read access cost is at least `lam * rF`. -/
theorem mul_le_readAccessCost_of_le (hC : C.IsMDSConvertible) (hr : rF ≤ min kI rI) :
    lam * rF ≤ C.readAccessCost := by
  rw [readAccessCost_def]
  calc lam * rF = ∑ _ : Fin lam, rF := by simp
    _ ≤ ∑ ℓ : Fin lam, (C.readSet ℓ).card :=
        Finset.sum_le_sum fun ℓ _ ↦ hC.card_readSet_ge_of_le hr ℓ

/-- Outside the regime `rF ≤ min kI rI`, every initial codeword `ℓ` has at least `kI` disks read. -/
theorem card_readSet_ge_of_not_le (hC : C.IsMDSConvertible) (hr : ¬ rF ≤ min kI rI) (ℓ : Fin lam) :
    kI ≤ (C.readSet ℓ).card := by
  rcases hC.le_card_readSet_or_le_card_parity ℓ with hk | hp
  · exact hk
  · set P := Finset.univ.filter fun j : Fin rI ↦ Sum.inr j ∈ C.readSet ℓ
    have hP_le_rI : P.card ≤ rI := by simpa using Finset.card_le_card (Finset.subset_univ P)
    have hsub : P.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ C.readSet ℓ := fun u hu ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu; exact (Finset.mem_filter.mp hj).2
    have hP_le_R : P.card ≤ (C.readSet ℓ).card :=
      (Finset.card_map _).symm.le.trans (Finset.card_le_card hsub)
    omega

/-- Outside the regime `rF ≤ min kI rI`, the aggregate read access cost is at least `lam * kI`. -/
theorem mul_le_readAccessCost_of_not_le (hC : C.IsMDSConvertible) (hr : ¬ rF ≤ min kI rI) :
    lam * kI ≤ C.readAccessCost := by
  rw [readAccessCost_def]
  calc lam * kI = ∑ _ : Fin lam, kI := by simp
    _ ≤ ∑ ℓ : Fin lam, (C.readSet ℓ).card :=
        Finset.sum_le_sum fun ℓ _ ↦ hC.card_readSet_ge_of_not_le hr ℓ

end IsMDSConvertible

end ConvertibleCode

/-- The **Maturana–Rashmi optimal access cost** `(lam + 1) * rF` if `rF ≤ min rI kI` and
`lam * kI + rF` otherwise, characterizing the minimum total disk accesses of any MDS convertible
code in the merge regime. -/
def optimalAccessCost (kI rI rF lam : ℕ) : ℕ :=
  if rF ≤ min rI kI then (lam + 1) * rF else lam * kI + rF

/-- Definitional unfolding of `optimalAccessCost`. -/
theorem optimalAccessCost_def (kI rI rF lam : ℕ) :
    optimalAccessCost kI rI rF lam =
      if rF ≤ min rI kI then (lam + 1) * rF else lam * kI + rF := by rfl

/-- Evaluation of `optimalAccessCost` in the nontrivial regime `rF ≤ min rI kI`. -/
theorem optimalAccessCost_of_le {kI rI rF lam : ℕ} (hr : rF ≤ min rI kI) :
    optimalAccessCost kI rI rF lam = (lam + 1) * rF := by simp [optimalAccessCost, hr]

/-- Evaluation of `optimalAccessCost` outside `rF ≤ min rI kI`. -/
theorem optimalAccessCost_of_not_le {kI rI rF lam : ℕ} (hr : ¬ rF ≤ min rI kI) :
    optimalAccessCost kI rI rF lam = lam * kI + rF := by simp [optimalAccessCost, hr]

/-- **Maturana–Rashmi access cost lower bound**: every MDS convertible code in the merge regime has
total access cost at least `optimalAccessCost kI rI rF lam`. -/
theorem ConvertibleCode.IsMDSConvertible.optimalAccessCost_le
    {F : Type*} [Field F] [DecidableEq F] {kI rI rF lam : ℕ}
    {C : ConvertibleCode F kI rI rF lam} (hC : C.IsMDSConvertible) :
    optimalAccessCost kI rI rF lam ≤ C.accessCost := by
  rw [optimalAccessCost_def, ConvertibleCode.accessCost_def]
  split_ifs with hr
  · rw [add_one_mul]
    exact Nat.add_le_add_right (hC.mul_le_readAccessCost_of_le (by omega)) rF
  · exact Nat.add_le_add_right (hC.mul_le_readAccessCost_of_not_le (by omega)) rF

section DefaultScheme

variable {F : Type*} [Field F] {kI rI rF lam : ℕ}

/-- The **default conversion scheme** between `C_I` and `C_F`, reading the `kI` message disks
`Finset.univ.image Sum.inl` of each initial codeword and re-encoding via the systematic information
set `Set.range Sum.inl` of `C_F`. -/
def defaultConvertibleCode (C_I : LinearCode F (Fin kI ⊕ Fin rI))
    (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)) :
    ConvertibleCode F kI rI rF lam where
  initCode := C_I
  finalCode := C_F
  readSet := fun _ ↦ Finset.univ.image Sum.inl
  reconstruct := fun r j ↦
    @dite _ (IsInformationSet C_F (Set.range Sum.inl)) (Classical.propDecidable _)
      (fun hF ↦
        (hF.equiv.symm
          (fun u ↦ match u with
            | ⟨Sum.inl p, _⟩ =>
              r p.1 ⟨Sum.inl p.2, Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p.2)⟩
            | ⟨Sum.inr _, hu⟩ => False.elim (by rcases hu with ⟨_, ⟨⟩⟩)) :
          (Fin lam × Fin kI) ⊕ Fin rF → F) (Sum.inr j))
      (fun _ ↦ 0)

@[simp, grind =]
theorem defaultConvertibleCode_initCode (C_I : LinearCode F (Fin kI ⊕ Fin rI))
    (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)) :
    (defaultConvertibleCode C_I C_F).initCode = C_I := by rfl

@[simp, grind =]
theorem defaultConvertibleCode_finalCode (C_I : LinearCode F (Fin kI ⊕ Fin rI))
    (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)) :
    (defaultConvertibleCode C_I C_F).finalCode = C_F := by rfl

@[simp, grind =]
theorem defaultConvertibleCode_readSet (C_I : LinearCode F (Fin kI ⊕ Fin rI))
    (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)) (ℓ : Fin lam) :
    (defaultConvertibleCode C_I C_F).readSet ℓ = Finset.univ.image Sum.inl := by rfl

@[simp, grind =]
theorem defaultConvertibleCode_readAccessCost (C_I : LinearCode F (Fin kI ⊕ Fin rI))
    (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)) :
    (defaultConvertibleCode C_I C_F).readAccessCost = lam * kI :=
  (defaultConvertibleCode C_I C_F).readAccessCost_eq_mul_of_card_eq fun _ ↦ by
    rw [defaultConvertibleCode_readSet, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem defaultConvertibleCode_accessCost (C_I : LinearCode F (Fin kI ⊕ Fin rI))
    (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)) :
    (defaultConvertibleCode C_I C_F).accessCost = lam * kI + rF := by
  rw [ConvertibleCode.accessCost_def, defaultConvertibleCode_readAccessCost]

/-- Outside `rF ≤ min rI kI`, `defaultConvertibleCode` attains `optimalAccessCost`. -/
theorem defaultConvertibleCode_accessCost_eq_optimalAccessCost
    (C_I : LinearCode F (Fin kI ⊕ Fin rI)) (C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF))
    (hr : ¬ rF ≤ min rI kI) :
    (defaultConvertibleCode C_I C_F).accessCost = optimalAccessCost kI rI rF lam := by
  rw [defaultConvertibleCode_accessCost, optimalAccessCost_of_not_le hr]

/-- For any `[kI + rI, kI]` MDS code `C_I` and `[lam * kI + rF, lam * kI]` MDS code `C_F` with
`2 ≤ lam`, `defaultConvertibleCode C_I C_F` is an MDS convertible code. -/
theorem isMDSConvertible_defaultConvertibleCode [DecidableEq F] (hlam : 2 ≤ lam)
    {C_I : LinearCode F (Fin kI ⊕ Fin rI)} {C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF)}
    (hdimI : Module.finrank F C_I = kI) (hMDS_I : IsMDS C_I)
    (hdimF : Module.finrank F C_F = lam * kI) (hMDS_F : IsMDS C_F) :
    (defaultConvertibleCode C_I C_F).IsMDSConvertible := by
  rw [ConvertibleCode.isMDSConvertible_def]
  refine ⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
  · rw [defaultConvertibleCode_initCode]; exact hdimI
  · rw [defaultConvertibleCode_initCode]; exact hMDS_I
  · rw [defaultConvertibleCode_finalCode]; exact hdimF
  · rw [defaultConvertibleCode_finalCode]; exact hMDS_F
  have hF : IsInformationSet C_F
      (Set.range (Sum.inl : Fin lam × Fin kI → (Fin lam × Fin kI) ⊕ Fin rF)) := by
    refine (isMDS_iff_forall_isInformationSet hMDS_F.ne_bot).mp hMDS_F _ ?_
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      hdimF]
  let msg : Set.range (Sum.inl : Fin lam × Fin kI → (Fin lam × Fin kI) ⊕ Fin rF) → F :=
    fun u ↦ match u with
      | ⟨Sum.inl p, _⟩ => (c p.1 : Fin kI ⊕ Fin rI → F) (Sum.inl p.2)
      | ⟨Sum.inr _, hu⟩ => False.elim (by rcases hu with ⟨_, ⟨⟩⟩)
  let y : C_F := hF.equiv.symm msg
  have heq : (defaultConvertibleCode C_I C_F).mergedWord c = y := by
    ext (p | j)
    · simpa only [ConvertibleCode.mergedWord_inl] using
        (hF.equiv_symm_apply msg ⟨Sum.inl p, ⟨p, rfl⟩⟩).symm
    · rw [ConvertibleCode.mergedWord_inr]
      simp [defaultConvertibleCode, hF, y, msg]
  rw [defaultConvertibleCode_finalCode, heq]
  exact y.2

end DefaultScheme

/-! ### 3. Access-optimality, per-symbol access-optimality, `r^F = 1`, and parity omission -/

namespace ConvertibleCode

variable {F : Type*} [Field F] [DecidableEq F] {kI rI rF lam : ℕ}

/-- An MDS convertible code `C` is **access-optimal** (in the nontrivial regime
`rF ≤ min kI rI`) if its read access cost equals `lam * rF`. -/
def IsAccessOptimal (C : ConvertibleCode F kI rI rF lam) : Prop :=
  C.IsMDSConvertible ∧ rF ≤ min kI rI ∧ C.readAccessCost = lam * rF

/-- Definitional expansion of `ConvertibleCode.IsAccessOptimal`. -/
theorem isAccessOptimal_def (C : ConvertibleCode F kI rI rF lam) :
    C.IsAccessOptimal ↔ C.IsMDSConvertible ∧ rF ≤ min kI rI ∧ C.readAccessCost = lam * rF := by
  rfl

@[simp, grind =]
theorem isAccessOptimal_iff (C : ConvertibleCode F kI rI rF lam) :
    C.IsAccessOptimal ↔ C.IsMDSConvertible ∧ rF ≤ min kI rI ∧ C.readAccessCost = lam * rF := by
  rfl

/-- By the Maturana–Rashmi lower bound, `C.readAccessCost ≤ lam * rF` suffices for access
optimality when `C.IsMDSConvertible` and `rF ≤ min kI rI`. -/
theorem isAccessOptimal_iff_readAccessCost_le (C : ConvertibleCode F kI rI rF lam) :
    C.IsAccessOptimal ↔ C.IsMDSConvertible ∧ rF ≤ min kI rI ∧ C.readAccessCost ≤ lam * rF := by
  rw [isAccessOptimal_def]
  exact ⟨fun ⟨hC, hr, heq⟩ ↦ ⟨hC, hr, heq.le⟩,
    fun ⟨hC, hr, hle⟩ ↦ ⟨hC, hr, le_antisymm hle (hC.mul_le_readAccessCost_of_le hr)⟩⟩

/-- Bounding each per-codeword read set by `rF` yields access-optimality for any MDS convertible
code with `rF ≤ min kI rI`. -/
theorem IsMDSConvertible.isAccessOptimal_of_card_readSet_le {C : ConvertibleCode F kI rI rF lam}
    (hC : C.IsMDSConvertible) (hr : rF ≤ min kI rI)
    (hcard : ∀ ℓ : Fin lam, (C.readSet ℓ).card ≤ rF) :
    C.IsAccessOptimal := by
  rw [isAccessOptimal_iff_readAccessCost_le]
  refine ⟨hC, hr, ?_⟩
  rw [readAccessCost_def]
  calc ∑ ℓ : Fin lam, (C.readSet ℓ).card ≤ ∑ _ : Fin lam, rF := Finset.sum_le_sum fun ℓ _ ↦ hcard ℓ
    _ = lam * rF := by simp

namespace IsAccessOptimal

variable {C : ConvertibleCode F kI rI rF lam}

/-- Every access-optimal convertible code is an MDS convertible code. -/
theorem isMDSConvertible (h : C.IsAccessOptimal) : C.IsMDSConvertible := h.1

/-- Parameter bound `rF ≤ min kI rI` of an access-optimal convertible code. -/
theorem rF_le_min (h : C.IsAccessOptimal) : rF ≤ min kI rI := h.2.1

/-- Parameter bound `rF ≤ kI` of an access-optimal convertible code. -/
theorem rF_le_kI (h : C.IsAccessOptimal) : rF ≤ kI := le_trans h.rF_le_min (min_le_left kI rI)

/-- Parameter bound `rF ≤ rI` of an access-optimal convertible code. -/
theorem rF_le_rI (h : C.IsAccessOptimal) : rF ≤ rI := le_trans h.rF_le_min (min_le_right kI rI)

/-- Read access cost `lam * rF` of an access-optimal convertible code. -/
theorem readAccessCost_eq (h : C.IsAccessOptimal) : C.readAccessCost = lam * rF := h.2.2

/-- Every access-optimal convertible code reads `rF` disks from each initial codeword `ℓ`. -/
theorem card_readSet_eq (h : C.IsAccessOptimal) (ℓ : Fin lam) : (C.readSet ℓ).card = rF := by
  have hsum : ∑ m : Fin lam, rF = ∑ m : Fin lam, (C.readSet m).card := by
    simpa [readAccessCost_def] using h.readAccessCost_eq.symm
  exact ((Finset.sum_eq_sum_iff_of_le fun m _ ↦
    h.isMDSConvertible.card_readSet_ge_of_le h.rF_le_min m).mp hsum ℓ (Finset.mem_univ ℓ)).symm

/-- Every access-optimal code achieves `C.accessCost = optimalAccessCost kI rI rF lam`. -/
theorem accessCost_eq (h : C.IsAccessOptimal) :
    C.accessCost = optimalAccessCost kI rI rF lam := by
  rw [accessCost_def, h.readAccessCost_eq,
    optimalAccessCost_of_le (by have := h.rF_le_min; omega)]
  ring

end IsAccessOptimal

/-- An access-optimal MDS convertible code `C` is **per-symbol access-optimal** if each of the `rF`
new parity symbols `j : Fin rF` can be computed independently as a function `symFn j` of a single
read symbol `idx j ℓ ∈ C.readSet ℓ` from each of the `lam` initial codewords. -/
def IsPerSymbolAccessOptimal (C : ConvertibleCode F kI rI rF lam) : Prop :=
  C.IsAccessOptimal ∧
    ∃ (idx : Fin rF → Fin lam → Fin kI ⊕ Fin rI) (symFn : Fin rF → (Fin lam → F) → F),
      (∀ j ℓ, idx j ℓ ∈ C.readSet ℓ) ∧
      ∀ (c : Fin lam → C.initCode) (j : Fin rF),
        C.reconstruct (fun ℓ u ↦ (c ℓ : Fin kI ⊕ Fin rI → F) u.1) j =
          symFn j (fun ℓ ↦ (c ℓ : Fin kI ⊕ Fin rI → F) (idx j ℓ))

/-- Definitional expansion of `ConvertibleCode.IsPerSymbolAccessOptimal`. -/
theorem isPerSymbolAccessOptimal_def (C : ConvertibleCode F kI rI rF lam) :
    C.IsPerSymbolAccessOptimal ↔
      C.IsAccessOptimal ∧
        ∃ (idx : Fin rF → Fin lam → Fin kI ⊕ Fin rI) (symFn : Fin rF → (Fin lam → F) → F),
          (∀ j ℓ, idx j ℓ ∈ C.readSet ℓ) ∧
          ∀ (c : Fin lam → C.initCode) (j : Fin rF),
            C.reconstruct (fun ℓ u ↦ (c ℓ : Fin kI ⊕ Fin rI → F) u.1) j =
              symFn j (fun ℓ ↦ (c ℓ : Fin kI ⊕ Fin rI → F) (idx j ℓ)) := by rfl

@[simp, grind =]
theorem isPerSymbolAccessOptimal_iff (C : ConvertibleCode F kI rI rF lam) :
    C.IsPerSymbolAccessOptimal ↔
      C.IsAccessOptimal ∧
        ∃ (idx : Fin rF → Fin lam → Fin kI ⊕ Fin rI) (symFn : Fin rF → (Fin lam → F) → F),
          (∀ j ℓ, idx j ℓ ∈ C.readSet ℓ) ∧
          ∀ (c : Fin lam → C.initCode) (j : Fin rF),
            C.reconstruct (fun ℓ u ↦ (c ℓ : Fin kI ⊕ Fin rI → F) u.1) j =
              symFn j (fun ℓ ↦ (c ℓ : Fin kI ⊕ Fin rI → F) (idx j ℓ)) := by rfl

namespace IsPerSymbolAccessOptimal

variable {C : ConvertibleCode F kI rI rF lam}

/-- Every per-symbol access-optimal convertible code is access-optimal. -/
theorem isAccessOptimal (h : C.IsPerSymbolAccessOptimal) : C.IsAccessOptimal := h.1

/-- Every per-symbol access-optimal convertible code is an MDS convertible code. -/
theorem isMDSConvertible (h : C.IsPerSymbolAccessOptimal) : C.IsMDSConvertible :=
  h.1.isMDSConvertible

end IsPerSymbolAccessOptimal

end ConvertibleCode

section SingleParityAndTruncate

variable {F : Type*} [Field F]

private theorem isSuperregular_fin_one_iff {R m : Type*} [CommRing R]
    (A : Matrix m (Fin 1) R) :
    A.IsSuperregular ↔ ∀ i j, IsUnit (A i j) := by
  refine ⟨fun h i j ↦ h.isUnit_entry i j,
    fun h ↦ (Matrix.isSuperregular_def A).mpr fun s f g _ hg ↦ ?_⟩
  have hs : s ≤ 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · simp
  · rw [Matrix.det_fin_one]; exact h (f 0) (g 0)

/-- Parity-equation evaluation for a codeword in a systematic linear code `[1 | P].generatedBy`. -/
theorem eq_vecMul_of_mem_generatedBy_one_fromCols {ρ τ : Type*}
    [Fintype ρ] [DecidableEq ρ] {P : Matrix ρ τ F} {x : ρ ⊕ τ → F}
    (hx : x ∈ (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy) :
    (x ∘ Sum.inl) ᵥ* P = x ∘ Sum.inr := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  have hinl : (a ᵥ* Matrix.fromCols (1 : Matrix ρ ρ F) P) ∘ Sum.inl = a := by ext i; simp
  rw [hinl]; ext j; simp

/-- Dimension of the systematic linear code generated by `[1 | P]`. -/
theorem finrank_generatedBy_one_fromCols {ρ τ : Type*}
    [Fintype ρ] [DecidableEq ρ] (P : Matrix ρ τ F) :
    Module.finrank F (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy = Fintype.card ρ :=
  (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy _) (Matrix.linearIndependent_row_one_fromCols P)).symm

/-- Explicit **`r^F = 1` systematic merge convertible code**: given any systematic initial parity
matrix `P_I : Matrix (Fin kI) (Fin rI) F` with `1 ≤ rI`, merges `lam` initial codewords into the
systematic `[lam * kI + 1, lam * kI]` code with repeated single-column parity `p ↦ P_I p.2 ⟨0, hrI⟩`
by summing the first parity symbol `Sum.inr ⟨0, hrI⟩` of the `lam` initial codewords. -/
def singleParityConvertibleCode {kI rI : ℕ} (hrI : 1 ≤ rI) (lam : ℕ)
    (P_I : Matrix (Fin kI) (Fin rI) F) : ConvertibleCode F kI rI 1 lam where
  initCode := (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy
  finalCode :=
    (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
      (Matrix.of fun (p : Fin lam × Fin kI) (_ : Fin 1) ↦ P_I p.2 ⟨0, hrI⟩)).generatedBy
  readSet := fun _ ↦ {Sum.inr ⟨0, hrI⟩}
  reconstruct := fun r _ ↦ ∑ ℓ : Fin lam, r ℓ ⟨Sum.inr ⟨0, hrI⟩, Finset.mem_singleton_self _⟩

@[simp, grind =]
theorem singleParityConvertibleCode_initCode {kI rI : ℕ} (hrI : 1 ≤ rI) (lam : ℕ)
    (P_I : Matrix (Fin kI) (Fin rI) F) :
    (singleParityConvertibleCode hrI lam P_I).initCode =
      (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy := by rfl

@[simp, grind =]
theorem singleParityConvertibleCode_finalCode {kI rI : ℕ} (hrI : 1 ≤ rI) (lam : ℕ)
    (P_I : Matrix (Fin kI) (Fin rI) F) :
    (singleParityConvertibleCode hrI lam P_I).finalCode =
      (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (Matrix.of fun (p : Fin lam × Fin kI) (_ : Fin 1) ↦ P_I p.2 ⟨0, hrI⟩)).generatedBy := by
  rfl

@[simp, grind =]
theorem singleParityConvertibleCode_readSet {kI rI : ℕ} (hrI : 1 ≤ rI) (lam : ℕ)
    (P_I : Matrix (Fin kI) (Fin rI) F) (ℓ : Fin lam) :
    (singleParityConvertibleCode hrI lam P_I).readSet ℓ = {Sum.inr ⟨0, hrI⟩} := by rfl

@[simp, grind =]
theorem singleParityConvertibleCode_readAccessCost {kI rI : ℕ} (hrI : 1 ≤ rI) (lam : ℕ)
    (P_I : Matrix (Fin kI) (Fin rI) F) :
    (singleParityConvertibleCode hrI lam P_I).readAccessCost = lam := by
  simpa using (singleParityConvertibleCode hrI lam P_I).readAccessCost_eq_mul_of_card_eq
    fun _ ↦ Finset.card_singleton _

@[simp, grind =]
theorem singleParityConvertibleCode_accessCost {kI rI : ℕ} (hrI : 1 ≤ rI) (lam : ℕ)
    (P_I : Matrix (Fin kI) (Fin rI) F) :
    (singleParityConvertibleCode hrI lam P_I).accessCost = lam + 1 := by
  rw [ConvertibleCode.accessCost_def, singleParityConvertibleCode_readAccessCost]

/-- For `1 ≤ kI`, `1 ≤ rI`, `2 ≤ lam`, and any superregular `P_I : Matrix (Fin kI) (Fin rI) F`,
`singleParityConvertibleCode hrI lam P_I` is a per-symbol access-optimal MDS convertible code with
`r^F = 1`. -/
theorem isPerSymbolAccessOptimal_singleParityConvertibleCode [DecidableEq F]
    {kI rI lam : ℕ} (hkI : 1 ≤ kI) (hrI : 1 ≤ rI) (hlam : 2 ≤ lam)
    {P_I : Matrix (Fin kI) (Fin rI) F} (hP_I : P_I.IsSuperregular) :
    (singleParityConvertibleCode hrI lam P_I).IsPerSymbolAccessOptimal := by
  have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
  have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, by omega⟩, ⟨0, hkI⟩)⟩
  let P_F : Matrix (Fin lam × Fin kI) (Fin 1) F := Matrix.of fun p _ ↦ P_I p.2 ⟨0, hrI⟩
  have hP_F : P_F.IsSuperregular :=
    (isSuperregular_fin_one_iff P_F).mpr fun p _ ↦ hP_I.isUnit_entry p.2 ⟨0, hrI⟩
  have hMDS : (singleParityConvertibleCode hrI lam P_I).IsMDSConvertible := by
    rw [ConvertibleCode.isMDSConvertible_def]
    refine ⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
    · rw [singleParityConvertibleCode_initCode, finrank_generatedBy_one_fromCols, Fintype.card_fin]
    · rw [singleParityConvertibleCode_initCode]
      exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_I).mpr hP_I
    · rw [singleParityConvertibleCode_finalCode, finrank_generatedBy_one_fromCols,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    · rw [singleParityConvertibleCode_finalCode]
      exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_F).mpr hP_F
    · rw [singleParityConvertibleCode_finalCode]
      let x : Fin lam → (Fin kI ⊕ Fin rI → F) := fun ℓ ↦ (c ℓ).1
      have hx : ∀ ℓ, x ℓ ∈ (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy :=
        fun ℓ ↦ (SetLike.ext_iff.mp (singleParityConvertibleCode_initCode hrI lam P_I)
          (c ℓ).1).mp (c ℓ).2
      refine Matrix.mem_generatedBy_iff.mpr ⟨fun p ↦ x p.1 (Sum.inl p.2), ?_⟩
      ext (p | j)
      · simp [x]
      · rw [ConvertibleCode.mergedWord_inr]
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, singleParityConvertibleCode, x]
        exact Finset.sum_congr rfl fun ℓ _ ↦
          congrFun (eq_vecMul_of_mem_generatedBy_one_fromCols (hx ℓ)) ⟨0, hrI⟩
  have hAO : (singleParityConvertibleCode hrI lam P_I).IsAccessOptimal :=
    ⟨hMDS, le_min hkI hrI, by simp⟩
  exact ⟨hAO, fun _ _ ↦ Sum.inr ⟨0, hrI⟩, fun _ v ↦ ∑ ℓ : Fin lam, v ℓ,
    fun _ _ ↦ Finset.mem_singleton_self _, fun _ _ ↦ rfl⟩

private def hasPerSymbolDecomp {R : Type*} [Semiring R] {kI rI rF lam : ℕ}
    (C : ConvertibleCode R kI rI rF lam) : Prop :=
  ∃ (idx : Fin rF → Fin lam → Fin kI ⊕ Fin rI) (symFn : Fin rF → (Fin lam → R) → R),
    (∀ j ℓ, idx j ℓ ∈ C.readSet ℓ) ∧
    ∀ (c : Fin lam → C.initCode) (j : Fin rF),
      C.reconstruct (fun ℓ u ↦ (c ℓ : Fin kI ⊕ Fin rI → R) u.1) j =
        symFn j (fun ℓ ↦ (c ℓ : Fin kI ⊕ Fin rI → R) (idx j ℓ))

/-- **Parity-omission reduction (`truncateParity`)**: omits the last `rF - rF'` parity coordinates
of `C.finalCode` (retaining `Sum.map id (Fin.castLE hrF')`) and restricts the per-symbol read sets
and reconstruction functions to the first `rF'` parity symbols. -/
def ConvertibleCode.truncateParity {kI rI rF rF' lam : ℕ}
    (C : ConvertibleCode F kI rI rF lam) (hrF' : rF' ≤ rF) :
    ConvertibleCode F kI rI rF' lam where
  initCode := C.initCode
  finalCode := C.finalCode.map (LinearMap.funLeft F F (Sum.map id (Fin.castLE hrF')))
  readSet := fun ℓ ↦
    @dite _ (hasPerSymbolDecomp C) (Classical.propDecidable _)
      (fun h ↦ Finset.univ.image fun j : Fin rF' ↦ Classical.choose h (Fin.castLE hrF' j) ℓ)
      (fun _ ↦ ∅)
  reconstruct := fun r j ↦
    @dite _ (hasPerSymbolDecomp C) (Classical.propDecidable _)
      (fun h ↦
        Classical.choose (Classical.choose_spec h) (Fin.castLE hrF' j) fun ℓ ↦
          r ℓ ⟨Classical.choose h (Fin.castLE hrF' j) ℓ, by
            simp only [dite_eq_left_of_eq_true (eq_true h)]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      (fun _ ↦ 0)

@[simp, grind =]
theorem ConvertibleCode.truncateParity_initCode {kI rI rF rF' lam : ℕ}
    (C : ConvertibleCode F kI rI rF lam) (hrF' : rF' ≤ rF) :
    (C.truncateParity hrF').initCode = C.initCode := by rfl

@[simp, grind =]
theorem ConvertibleCode.truncateParity_finalCode {kI rI rF rF' lam : ℕ}
    (C : ConvertibleCode F kI rI rF lam) (hrF' : rF' ≤ rF) :
    (C.truncateParity hrF').finalCode =
      C.finalCode.map (LinearMap.funLeft F F (Sum.map id (Fin.castLE hrF'))) := by rfl

/-- Membership in `(C.truncateParity hrF').finalCode` holds iff the word is the restriction along
`Sum.map id (Fin.castLE hrF')` of a codeword in `C.finalCode`. -/
theorem ConvertibleCode.mem_truncateParity_finalCode {kI rI rF rF' lam : ℕ}
    (C : ConvertibleCode F kI rI rF lam) (hrF' : rF' ≤ rF)
    {y : (Fin lam × Fin kI) ⊕ Fin rF' → F} :
    y ∈ (C.truncateParity hrF').finalCode ↔
      ∃ x ∈ C.finalCode, x ∘ Sum.map id (Fin.castLE hrF') = y := by
  rw [ConvertibleCode.truncateParity_finalCode, Submodule.mem_map]; rfl

/-- **Parity-omission preservation of per-symbol access-optimality**: omitting `rF - rF'` parity
symbols from any per-symbol access-optimal MDS convertible code yields a per-symbol access-optimal
MDS convertible code for `rF' ≤ rF`. -/
theorem ConvertibleCode.IsPerSymbolAccessOptimal.truncateParity [DecidableEq F]
    {kI rI rF rF' lam : ℕ}
    {C : ConvertibleCode F kI rI rF lam} (hC : C.IsPerSymbolAccessOptimal) (hrF' : rF' ≤ rF) :
    (C.truncateParity hrF').IsPerSymbolAccessOptimal := by
  have hdecomp : hasPerSymbolDecomp C := hC.2
  let idx := Classical.choose hdecomp
  let symFn := Classical.choose (Classical.choose_spec hdecomp)
  obtain ⟨_, hrec⟩ := Classical.choose_spec (Classical.choose_spec hdecomp)
  have hMDS₀ : C.IsMDSConvertible := hC.isMDSConvertible
  let keep : (Fin lam × Fin kI) ⊕ Fin rF' → (Fin lam × Fin kI) ⊕ Fin rF :=
    Sum.map id (Fin.castLE hrF')
  have hkeep_inj : Function.Injective keep :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective hrF'⟩
  let D : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF') :=
    C.finalCode.map (LinearMap.funLeft F F keep)
  let proj : C.finalCode →ₗ[F] D :=
    (LinearMap.funLeft F F keep).domRestrict C.finalCode |>.codRestrict D fun x ↦
      Submodule.mem_map_of_mem x.2
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hxC⟩, rfl⟩
  have hproj_inj : Function.Injective proj := fun x₁ x₂ h12 ↦
    hMDS₀.isInformationSet_finalCode.ext fun ⟨_, p, hp⟩ ↦ by
      subst hp; exact congrFun (congrArg Subtype.val h12) (Sum.inl p)
  let eFD : C.finalCode ≃ₗ[F] D := LinearEquiv.ofBijective proj ⟨hproj_inj, hproj_surj⟩
  have hdimD : Module.finrank F D = lam * kI :=
    eFD.symm.finrank_eq.trans hMDS₀.finrank_finalCode
  have hD_ne_bot : D ≠ ⊥ := fun hbot ↦ by
    have h0 := hdimD
    rw [hbot, finrank_bot] at h0
    exact Nat.mul_ne_zero hMDS₀.lam_pos.ne' hMDS₀.kI_pos.ne' h0.symm
  have hMDS_D : IsMDS D := by
    rw [isMDS_iff_forall_isInformationSet hD_ne_bot]
    intro s hs
    rw [hdimD] at hs
    have hs' : (keep '' s).ncard = Module.finrank F C.finalCode := by
      rw [Set.ncard_image_of_injective s hkeep_inj, hs, hMDS₀.finrank_finalCode]
    have hinfo' : IsInformationSet C.finalCode (keep '' s) :=
      (isMDS_iff_forall_isInformationSet hMDS₀.isMDS_finalCode.ne_bot).mp
        hMDS₀.isMDS_finalCode (keep '' s) hs'
    rw [isInformationSet_def]
    let eImg : s ≃ keep '' s := Equiv.Set.image keep s hkeep_inj
    let pullImg : (↥(keep '' s) → F) ≃ (s → F) := Equiv.piCongrLeft' (fun _ ↦ F) eImg.symm
    have hcomp : ((fun y : D ↦ fun i : s ↦ (y : _ → F) i.1) ∘ eFD) =
        pullImg ∘ (fun x : C.finalCode ↦ fun j : ↥(keep '' s) ↦
          (x : (Fin lam × Fin kI) ⊕ Fin rF → F) j.1) := by
      ext x i; rfl
    exact (Function.Bijective.of_comp_iff _ eFD.bijective).mp
      (hcomp ▸ pullImg.bijective.comp hinfo'.bijective)
  have hMDS_trunc : (C.truncateParity hrF').IsMDSConvertible := by
    rw [ConvertibleCode.isMDSConvertible_def]
    refine ⟨hMDS₀.two_le_lam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
    · rw [ConvertibleCode.truncateParity_initCode]; exact hMDS₀.finrank_initCode
    · rw [ConvertibleCode.truncateParity_initCode]; exact hMDS₀.isMDS_initCode
    · rw [ConvertibleCode.truncateParity_finalCode]; exact hdimD
    · rw [ConvertibleCode.truncateParity_finalCode]; exact hMDS_D
    · rw [ConvertibleCode.mem_truncateParity_finalCode]
      let c' : Fin lam → C.initCode := fun ℓ ↦
        ⟨(c ℓ).1, (SetLike.ext_iff.mp (C.truncateParity_initCode hrF') (c ℓ).1).mp (c ℓ).2⟩
      refine ⟨C.mergedWord c', hMDS₀.mergedWord_mem c', ?_⟩
      ext (p | j)
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr, ConvertibleCode.mergedWord_inr]
        rw [hrec c' (Fin.castLE hrF' j)]
        simp [ConvertibleCode.truncateParity, dite_eq_left_of_eq_true (eq_true hdecomp), c']
  have hread_card : ∀ ℓ : Fin lam, ((C.truncateParity hrF').readSet ℓ).card ≤ rF' := fun ℓ ↦ by
    simp only [ConvertibleCode.truncateParity, dite_eq_left_of_eq_true (eq_true hdecomp)]
    exact Finset.card_image_le.trans (by simp)
  have hAO_trunc : (C.truncateParity hrF').IsAccessOptimal :=
    hMDS_trunc.isAccessOptimal_of_card_readSet_le
      (le_trans hrF' hC.isAccessOptimal.rF_le_min) hread_card
  refine ⟨hAO_trunc, fun j ℓ ↦ idx (Fin.castLE hrF' j) ℓ,
    fun j ↦ symFn (Fin.castLE hrF' j), fun j ℓ ↦ ?_, fun c j ↦ ?_⟩
  · simp only [ConvertibleCode.truncateParity, dite_eq_left_of_eq_true (eq_true hdecomp), idx]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · simp only [ConvertibleCode.truncateParity, dite_eq_left_of_eq_true (eq_true hdecomp)]
    rfl

end SingleParityAndTruncate

end Papers.arxiv_2508_06219
