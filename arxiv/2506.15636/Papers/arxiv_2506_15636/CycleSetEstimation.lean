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

public import Papers.arxiv_2506_15636.APMConstruction
public import Papers.arxiv_2506_15636.JointBeliefPropagation
public import Papers.arxiv_2506_15636.NonbinaryCongruence

/-! # UTCBC Cycle Sets, Concrete $P = 6500$ Submatrix, and Algorithm 4 Estimation
Formalizes Sections VI.E–VI.F (`main.tex:2087–2207`), Table II ($P = 6500$, `1529`), the
$6 \times 6$ $\mathbb{F}_{256}$ trapped $\underline{u}(1)$ submatrix (`2111–2116`), the pairwise
UTCBC cycle intersection bound (`2184`), and Algorithm 4 soundness.
Source discrepancies: None. -/
public section
namespace Papers.arxiv_2506_15636
open Matrix

/-! ### 1. UTCBC Cycle Support Sets, Combined Supports, and Trapping Localization -/
section CycleSupportSets
variable {m P : ℕ}
section
variable [NeZero m] (f g : ZMod m → Equiv.Perm (ZMod P))
section
variable (k : ZMod m) (r : ZMod P)
/-- Variable columns $K(\tilde{C})$ of UTCBC $(k, r)$ on $\hat{H}_Z$ (`main.tex:2148`). -/
def utcbcCycleCols : Finset ((ZMod m ⊕ ZMod m) × ZMod P) :=
  (Finset.univ : Finset (ZMod m ⊕ ZMod m)).image (utcbcColEmbedX f g k r)
theorem utcbcCycleCols_def : utcbcCycleCols f g k r =
    (Finset.univ : Finset (ZMod m ⊕ ZMod m)).image (utcbcColEmbedX f g k r) := by rfl
theorem coe_utcbcCycleCols : (utcbcCycleCols f g k r : Set ((ZMod m ⊕ ZMod m) × ZMod P)) =
    Set.range (utcbcColEmbedX f g k r) := by ext q; simp [utcbcCycleCols_def, Set.mem_range]
theorem card_utcbcCycleCols : (utcbcCycleCols f g k r).card = 2 * m := by
  rw [utcbcCycleCols_def, Finset.card_image_of_injective _ (utcbcColEmbedX f g k r).injective]
  simp [ZMod.card, two_mul]
/-- Dual $X$-side variable columns of UTCBC $(k, r)$ on $\hat{H}_X$ (`main.tex:2146`). -/
def utcbcCycleColsX : Finset ((ZMod m ⊕ ZMod m) × ZMod P) :=
  utcbcCycleCols (dualPermSeq g) (dualPermSeq f) k r
theorem utcbcCycleColsX_def :
    utcbcCycleColsX f g k r = utcbcCycleCols (dualPermSeq g) (dualPermSeq f) k r := by rfl
theorem card_utcbcCycleColsX : (utcbcCycleColsX f g k r).card = 2 * m :=
  card_utcbcCycleCols (dualPermSeq g) (dualPermSeq f) k r
/-- Check rows $I(\tilde{C})$ touching UTCBC $(k, r)$ in $\hat{H}_Z$ (`main.tex:2148`). -/
def utcbcCycleRowsZ : Finset (Fin 2 × ZMod P) :=
  (Finset.univ : Finset (Fin 2 × ZMod m)).image fun p ↦ (p.1, utcbcRowL f g k r p.1 p.2)
theorem utcbcCycleRowsZ_def : utcbcCycleRowsZ f g k r =
    (Finset.univ : Finset (Fin 2 × ZMod m)).image fun p ↦ (p.1, utcbcRowL f g k r p.1 p.2) := by
  rfl
theorem card_utcbcCycleRowsZ_le : (utcbcCycleRowsZ f g k r).card ≤ 2 * m := by
  rw [utcbcCycleRowsZ_def]; exact Finset.card_image_le.trans_eq (by simp [ZMod.card])
end
/-- Combined variable-column support $K(\mathcal{C})$ (`main.tex:2151`). -/
def cycleSetCols (C : Finset (ZMod m × ZMod P)) : Finset ((ZMod m ⊕ ZMod m) × ZMod P) :=
  C.biUnion fun cr ↦ utcbcCycleCols f g cr.1 cr.2
theorem cycleSetCols_def (C : Finset (ZMod m × ZMod P)) :
    cycleSetCols f g C = C.biUnion fun cr ↦ utcbcCycleCols f g cr.1 cr.2 := by rfl
@[simp] theorem cycleSetCols_empty : cycleSetCols f g ∅ = ∅ := by simp [cycleSetCols_def]
@[simp] theorem cycleSetCols_singleton (cr : ZMod m × ZMod P) :
    cycleSetCols f g {cr} = utcbcCycleCols f g cr.1 cr.2 := by simp [cycleSetCols_def]
theorem cycleSetCols_mono {C₁ C₂ : Finset (ZMod m × ZMod P)} (h : C₁ ⊆ C₂) :
    cycleSetCols f g C₁ ⊆ cycleSetCols f g C₂ := Finset.biUnion_subset_biUnion_of_subset_left _ h
theorem card_cycleSetCols_le (C : Finset (ZMod m × ZMod P)) :
    (cycleSetCols f g C).card ≤ C.card * (2 * m) := by
  rw [cycleSetCols_def]; exact Finset.card_biUnion_le.trans (by simp [card_utcbcCycleCols])
/-- Dual $X$-side combined variable-column support over `C`. -/
def cycleSetColsX (C : Finset (ZMod m × ZMod P)) : Finset ((ZMod m ⊕ ZMod m) × ZMod P) :=
  cycleSetCols (dualPermSeq g) (dualPermSeq f) C
theorem cycleSetColsX_def (C : Finset (ZMod m × ZMod P)) :
    cycleSetColsX f g C = cycleSetCols (dualPermSeq g) (dualPermSeq f) C := by rfl
@[simp] theorem cycleSetColsX_empty : cycleSetColsX f g ∅ = ∅ := by simp [cycleSetColsX_def]
@[simp] theorem cycleSetColsX_singleton (cr : ZMod m × ZMod P) :
    cycleSetColsX f g {cr} = utcbcCycleColsX f g cr.1 cr.2 := by
  simp [cycleSetColsX_def, utcbcCycleColsX_def]
theorem card_cycleSetColsX_le (C : Finset (ZMod m × ZMod P)) :
    (cycleSetColsX f g C).card ≤ C.card * (2 * m) :=
  card_cycleSetCols_le (dualPermSeq g) (dualPermSeq f) C
/-- Combined check-row support $I(\mathcal{C})$ (`main.tex:2152`). -/
def cycleSetRowsZ (C : Finset (ZMod m × ZMod P)) : Finset (Fin 2 × ZMod P) :=
  C.biUnion fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2
theorem cycleSetRowsZ_def (C : Finset (ZMod m × ZMod P)) :
    cycleSetRowsZ f g C = C.biUnion fun cr ↦ utcbcCycleRowsZ f g cr.1 cr.2 := by rfl
theorem card_cycleSetRowsZ_le (C : Finset (ZMod m × ZMod P)) :
    (cycleSetRowsZ f g C).card ≤ C.card * (2 * m) := by
  rw [cycleSetRowsZ_def]; exact Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun cr _ ↦ card_utcbcCycleRowsZ_le f g cr.1 cr.2).trans (by simp)
end
section
variable [NeZero m] {f g : ZMod m → Equiv.Perm (ZMod P)}
@[simp, grind =] theorem mem_utcbcCycleCols_iff {k : ZMod m} {r : ZMod P}
    {q : (ZMod m ⊕ ZMod m) × ZMod P} : q ∈ utcbcCycleCols f g k r ↔
      ∃ c : ZMod m ⊕ ZMod m, utcbcColEmbedX f g k r c = q := by simp [utcbcCycleCols_def]
@[simp, grind =] theorem mem_utcbcCycleColsX_iff {k : ZMod m} {r : ZMod P}
    {q : (ZMod m ⊕ ZMod m) × ZMod P} : q ∈ utcbcCycleColsX f g k r ↔ ∃ c : ZMod m ⊕ ZMod m,
      utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r c = q := by simp [utcbcCycleColsX_def]
@[simp, grind =] theorem mem_utcbcCycleRowsZ_iff {k : ZMod m} {r : ZMod P} {p : Fin 2 × ZMod P} :
    p ∈ utcbcCycleRowsZ f g k r ↔ ∃ ℓ : ZMod m, utcbcRowL f g k r p.1 ℓ = p.2 := by
  rw [utcbcCycleRowsZ_def, Finset.mem_image]; exact ⟨fun ⟨⟨_, ℓ⟩, _, hj⟩ ↦ ⟨ℓ, by
    obtain ⟨rfl, rfl⟩ := hj; rfl⟩, fun ⟨ℓ, hℓ⟩ ↦ ⟨(p.1, ℓ), Finset.mem_univ _, Prod.ext rfl hℓ⟩⟩
theorem card_utcbcCycleRowsZ_of_hasDistinctUTCBCRows {k : ZMod m}
    (hdist : HasDistinctUTCBCRows f g k) (r : ZMod P) : (utcbcCycleRowsZ f g k r).card = 2 * m := by
  rw [show utcbcCycleRowsZ f g k r = Finset.univ.image (utcbcRowEmbedZ f g k r hdist) by
      ext; simp [utcbcCycleRowsZ_def],
    Finset.card_image_of_injective _ (utcbcRowEmbedZ f g k r hdist).injective]; simp [ZMod.card]
@[simp, grind =] theorem mem_cycleSetCols_iff {C : Finset (ZMod m × ZMod P)}
    {q : (ZMod m ⊕ ZMod m) × ZMod P} : q ∈ cycleSetCols f g C ↔
      ∃ cr ∈ C, q ∈ utcbcCycleCols f g cr.1 cr.2 := by simp [cycleSetCols_def]
@[simp, grind =] theorem mem_cycleSetColsX_iff {C : Finset (ZMod m × ZMod P)}
    {q : (ZMod m ⊕ ZMod m) × ZMod P} : q ∈ cycleSetColsX f g C ↔ ∃ cr ∈ C,
      q ∈ utcbcCycleColsX f g cr.1 cr.2 := by simp [cycleSetColsX_def, utcbcCycleColsX_def]
@[simp, grind =] theorem mem_cycleSetRowsZ_iff {C : Finset (ZMod m × ZMod P)}
    {p : Fin 2 × ZMod P} : p ∈ cycleSetRowsZ f g C ↔
      ∃ cr ∈ C, p ∈ utcbcCycleRowsZ f g cr.1 cr.2 := by simp [cycleSetRowsZ_def]
end
/-- Index set $\mathcal{C}^{(2L)}$ of all UTCBC cycles `(k, r)` (`main.tex:2146`). -/
def utcbcCycleSet (m P : ℕ) [NeZero m] [NeZero P] : Finset (ZMod m × ZMod P) := Finset.univ
theorem utcbcCycleSet_def (m P : ℕ) [NeZero m] [NeZero P] :
    utcbcCycleSet m P = Finset.univ := by rfl
@[simp, grind =] theorem mem_utcbcCycleSet_iff (m P : ℕ) [NeZero m] [NeZero P]
    (cr : ZMod m × ZMod P) : cr ∈ utcbcCycleSet m P ↔ True := by simp [utcbcCycleSet_def]
theorem card_utcbcCycleSet_three (P : ℕ) [NeZero P] : (utcbcCycleSet 3 P).card = 3 * P ∧
    Fintype.card (ZMod 3 × ZMod P) = 3 * P := by simp [utcbcCycleSet_def, ZMod.card]
section
variable {Fq : Type*} [NeZero m] [NeZero P] [DecidableEq Fq]
  (f g : ZMod m → Equiv.Perm (ZMod P)) (C : Finset (ZMod m × ZMod P))
  (ξ ξ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq)
/-- Trapping predicate $K_{\mathrm{err}} \subseteq K(\mathcal{C})$ (`\eqref{015037_27May25}`). -/
def IsTrappedInCycleSet : Prop := errorVarSet ξ ξ_hat ⊆ cycleSetCols f g C
theorem isTrappedInCycleSet_def :
    IsTrappedInCycleSet f g C ξ ξ_hat = (errorVarSet ξ ξ_hat ⊆ cycleSetCols f g C) := by rfl
@[simp, grind =] theorem isTrappedInCycleSet_iff :
    IsTrappedInCycleSet f g C ξ ξ_hat ↔ errorVarSet ξ ξ_hat ⊆ cycleSetCols f g C := by rfl
/-- Outside agreement `\eqref{210643_16Mar25}` (`main.tex:2166`). -/
theorem isTrappedInCycleSet_iff_eq_outside :
    IsTrappedInCycleSet f g C ξ ξ_hat ↔ ∀ q, q ∉ cycleSetCols f g C → ξ_hat q = ξ q := by
  rw [isTrappedInCycleSet_iff, Finset.subset_iff]; exact ⟨fun h q hq ↦ notMem_errorVarSet_iff.mp
    fun he ↦ hq (h he), fun h q hq ↦ by_contra fun hn ↦ (mem_errorVarSet_iff.mp hq) (h q hn)⟩
end
/-- Unsatisfied check-row localization under cycle-wise UTCBC commutativity. -/
theorem unsatCheckSet_subset_cycleSetRowsZ_of_isTrapped_of_commute {Fq : Type*} [NeZero m]
    [NeZero P] [Semiring Fq] [DecidableEq Fq] {f g : ZMod m → Equiv.Perm (ZMod P)}
    {C : Finset (ZMod m × ZMod P)} {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    {σ : Fin 2 × ZMod P → Fq} {ξ ξ_hat : (ZMod m ⊕ ZMod m) × ZMod P → Fq} (hσ : σ = H_Δ.mulVec ξ)
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ)
    (hcomm : ∀ cr ∈ C, ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (f (ℓ - cr.1)) (g ((j.val : ZMod m) - ℓ)))
    (htrap : IsTrappedInCycleSet f g C ξ ξ_hat) :
    unsatCheckSet H_Δ σ ξ_hat ⊆ cycleSetRowsZ f g C := by
  intro ⟨j, y⟩ hy; obtain ⟨q, hq⟩ := rowSupport_inter_errorVarSet_nonempty hσ hy
  rw [Finset.mem_inter, mem_rowSupport_iff] at hq
  obtain ⟨⟨k, r⟩, hcr, hcol⟩ := mem_cycleSetCols_iff.mp (htrap hq.2)
  have hne0 := ((hasBinarySupport_iff _ _).mp hsupp (j, y) q).mp hq.1
  obtain ⟨ℓ | ℓ, rfl⟩ := mem_utcbcCycleCols_iff.mp hcol <;> refine mem_cycleSetRowsZ_iff.mpr
    ⟨(k, r), hcr, mem_utcbcCycleRowsZ_iff.mpr ?_⟩
  · rw [utcbcColEmbedX_inl, expandPermArray_ne_zero_iff, protographPermArrayZ_inl, utcbcColL_apply]
      at hne0; exact ⟨ℓ, by simpa [utcbcRowL_apply] using hne0⟩
  · rw [utcbcColEmbedX_inr, expandPermArray_ne_zero_iff, protographPermArrayZ_inr, utcbcColR_apply]
      at hne0; refine ⟨(j.val : ZMod m) + k - ℓ, ?_⟩
    rw [utcbcRowL_eq_utcbcRowR f g k r j _ (hcomm (k, r) hcr j _),
      show (j.val : ZMod m) + k - ((j.val : ZMod m) + k - ℓ) = ℓ by ring, utcbcRowR_apply, hne0]
/-- Unsatisfied check-row localization for $m = 3$ ($L = 6$) under `IsOrthogonalProtographPair`. -/
theorem unsatCheckSet_subset_cycleSetRowsZ_of_isTrapped {Fq : Type*} [NeZero P] [Semiring Fq]
    [DecidableEq Fq] {f g : ZMod 3 → Equiv.Perm (ZMod P)} {C : Finset (ZMod 3 × ZMod P)}
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod 3 ⊕ ZMod 3) × ZMod P) Fq} {σ : Fin 2 × ZMod P → Fq}
    {ξ ξ_hat : (ZMod 3 ⊕ ZMod 3) × ZMod P → Fq} (hσ : σ = H_Δ.mulVec ξ)
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ)
    (horth : IsOrthogonalProtographPair 2 f g) (htrap : IsTrappedInCycleSet f g C ξ ξ_hat) :
    unsatCheckSet H_Δ σ ξ_hat ⊆ cycleSetRowsZ f g C :=
  unsatCheckSet_subset_cycleSetRowsZ_of_isTrapped_of_commute hσ hsupp
    (fun _ _ _ _ ↦ (isOrthogonalProtographPair_two_three_iff f g).mp horth _ _) htrap
end CycleSupportSets

/-! ### 2. Concrete $P = 6500$, $\mathbb{F}_{256}$ Trapped $\underline{u}(1)$ Submatrix -/
section Concrete6500
private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by omega
private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
private lemma z3_ne : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by decide
private lemma inv_check_6500 (a a' b b' x : ZMod 6500) (h1 : a * a' = 1) (h2 : a * b' + b = 0) :
    a * (a' * x + b') + b = x := by rw [mul_add, ← mul_assoc, h1, one_mul, add_assoc, h2, add_zero]
private lemma z6500_comp {a₁ b₁ a₂ b₂ a b : ZMod 6500} (r : ZMod 6500) (h1 : a₂ * a₁ = a)
    (h2 : a₂ * b₁ + b₂ = b) : a₂ * (a₁ * r + b₁) + b₂ = a * r + b := by
  rw [mul_add, ← mul_assoc, h1, add_assoc, h2]
/-- Table II $P = 6500$ left APM triple `(X + 2998, 1501X + 3518, 5501X + 2346)`. -/
def tableII6500F (k : ZMod 3) : Equiv.Perm (ZMod 6500) :=
  if k = 0 then affinePerm 1 2998 else if k = 1 then affinePerm ⟨1501, 3001, rfl, rfl⟩ 3518
  else affinePerm ⟨5501, 501, rfl, rfl⟩ 2346
/-- Table II $P = 6500$ right APM triple `(3251X + 4459, 3251X + 3900, X + 988)`. -/
def tableII6500G (k : ZMod 3) : Equiv.Perm (ZMod 6500) :=
  if k = 0 then affinePerm ⟨3251, 3251, rfl, rfl⟩ 4459
  else if k = 1 then affinePerm ⟨3251, 3251, rfl, rfl⟩ 3900 else affinePerm 1 988
theorem tableII6500F_def (k : ZMod 3) : tableII6500F k = if k = 0 then affinePerm 1 2998 else
    if k = 1 then affinePerm ⟨1501, 3001, rfl, rfl⟩ 3518
    else affinePerm ⟨5501, 501, rfl, rfl⟩ 2346 := by rfl
theorem tableII6500G_def (k : ZMod 3) : tableII6500G k =
    if k = 0 then affinePerm ⟨3251, 3251, rfl, rfl⟩ 4459
    else if k = 1 then affinePerm ⟨3251, 3251, rfl, rfl⟩ 3900 else affinePerm 1 988 := by rfl
@[simp, grind =] theorem tableII6500F_apply (k : ZMod 3) (x : ZMod 6500) : tableII6500F k x =
    if k = 0 then x + 2998 else if k = 1 then 1501 * x + 3518 else 5501 * x + 2346 := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> simp only [tableII6500F_def, ↓reduceIte,
    z3_ne.1, z3_ne.2.1, z3_ne.2.2, affinePerm_apply, Units.val_one, one_mul]
@[simp, grind =] theorem tableII6500F_inv_apply (k : ZMod 3) (x : ZMod 6500) :
    (tableII6500F k)⁻¹ x =
      if k = 0 then x + 3502 else if k = 1 then 3001 * x + 4982 else 501 * x + 1154 := by
  symm; rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, tableII6500F_apply]
  rcases zmod3_cases k with rfl | rfl | rfl <;>
    simp only [↓reduceIte, z3_ne.1, z3_ne.2.1, z3_ne.2.2]
  · rw [add_assoc, show (3502 + 2998 : ZMod 6500) = 0 by decide, add_zero]
  all_goals exact inv_check_6500 _ _ _ _ x (by decide) (by decide)
@[simp, grind =] theorem tableII6500G_apply (k : ZMod 3) (x : ZMod 6500) : tableII6500G k x =
    if k = 0 then 3251 * x + 4459 else if k = 1 then 3251 * x + 3900 else x + 988 := by
  rcases zmod3_cases k with rfl | rfl | rfl <;> simp only [tableII6500G_def, ↓reduceIte,
    z3_ne.1, z3_ne.2.1, z3_ne.2.2, affinePerm_apply, Units.val_one, one_mul]
@[simp, grind =] theorem tableII6500G_inv_apply (k : ZMod 3) (x : ZMod 6500) :
    (tableII6500G k)⁻¹ x =
      if k = 0 then 3251 * x + 5291 else if k = 1 then 3251 * x + 2600 else x + 5512 := by
  symm; rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, tableII6500G_apply]
  rcases zmod3_cases k with rfl | rfl | rfl <;>
    simp only [↓reduceIte, z3_ne.1, z3_ne.2.1, z3_ne.2.2]
  exacts [inv_check_6500 _ _ _ _ x (by decide) (by decide),
    inv_check_6500 _ _ _ _ x (by decide) (by decide),
    by rw [add_assoc, show (5512 + 988 : ZMod 6500) = 0 by decide, add_zero]]
/-- Table II $P = 6500$ pair `(tableII6500F, tableII6500G)` satisfies Requirement 1. -/
theorem isOrthogonalProtographPair_tableII6500 :
    IsOrthogonalProtographPair 2 tableII6500F tableII6500G := by
  rw [isOrthogonalProtographPair_two_three_iff]; intro i j
  rcases zmod3_cases i with rfl | rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
    (simp only [tableII6500F_def, tableII6500G_def, ↓reduceIte, z3_ne.1, z3_ne.2.1, z3_ne.2.2,
      commute_affinePerm_iff]; decide)
private lemma lin_ne_6500 (a₁ b₁ a₂ b₂ : ZMod 6500)
    (h : ¬ Nat.gcd (a₁ - a₂).val 6500 ∣ (b₂ - b₁).val) (x : ZMod 6500)
    (hx : a₁ * x + b₁ = a₂ * x + b₂) : False := by
  have hc : (((a₁ - a₂).val * x.val : ℕ) : ZMod 6500) = ((b₂ - b₁).val : ZMod 6500) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; linear_combination hx
  have hm := ((ZMod.natCast_eq_natCast_iff _ _ 6500).mp hc).of_dvd
    (Nat.gcd_dvd_right (a₁ - a₂).val 6500)
  rw [Nat.ModEq] at hm; exact h (Nat.dvd_of_mod_eq_zero (hm.symm.trans
    (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _))))
private lemma eval_utcbcRow_6500 (j : Fin 2) (r : ZMod 6500) (ℓ : ZMod 3) :
    (tableII6500G (-(ℓ - (j.val : ZMod 3))))⁻¹ ((tableII6500F (ℓ - 1))⁻¹ r) =
      if j = 0 then (if ℓ = 0 then 3751 * r + 6445 else if ℓ = 1 then 1 * r + 2514
        else 6251 * r + 1082)
      else (if ℓ = 0 then 3751 * r + 3754 else if ℓ = 1 then 3251 * r + 2293
        else 3001 * r + 3994) := by
  have hF0 : (tableII6500F 0)⁻¹ r = r + 3502 := by simp
  have hF1 : (tableII6500F 1)⁻¹ r = 3001 * r + 4982 := by simp [z3_ne.1]
  have hF2 : (tableII6500F 2)⁻¹ r = 501 * r + 1154 := by simp [z3_ne.2.1, z3_ne.2.2]
  have hG0 (x) : (tableII6500G 0)⁻¹ x = 3251 * x + 5291 := by simp
  have hG1 (x) : (tableII6500G 1)⁻¹ x = 3251 * x + 2600 := by simp [z3_ne.1]
  have hG2 (x) : (tableII6500G 2)⁻¹ x = x + 5512 := by simp [z3_ne.2.1, z3_ne.2.2]
  rcases fin2_cases j with rfl | rfl <;> rcases zmod3_cases ℓ with rfl | rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, neg_zero,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, z3_ne.1, z3_ne.2.1, z3_ne.2.2]
  · rw [show (0 : ZMod 3) - 1 = 2 by decide, hF2, hG0]; exact z6500_comp r (by decide) (by decide)
  · rw [show -(1 : ZMod 3) = 2 by decide, hF0, hG2, add_assoc, one_mul]
    exact congrArg (r + ·) (by decide)
  · rw [show -(2 : ZMod 3) = 1 by decide, show (2 : ZMod 3) - 1 = 1 by decide, hF1, hG1]
    exact z6500_comp r (by decide) (by decide)
  · rw [show -(0 - (1 : ZMod 3)) = 1 by decide, show (0 : ZMod 3) - 1 = 2 by decide, hF2, hG1]
    exact z6500_comp r (by decide) (by decide)
  · rw [hF0, hG0, mul_add, add_assoc]; exact congrArg (3251 * r + ·) (by decide)
  · rw [show -(2 - (1 : ZMod 3)) = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, hF1, hG2,
      add_assoc]; exact congrArg (3001 * r + ·) (by decide)
/-- Table II $P = 6500$ has $6$ distinct active check rows on $\underline{u}(1)$ in $\hat{H}_Z$. -/
theorem hasDistinctUTCBCRows_tableII6500_one :
    HasDistinctUTCBCRows tableII6500F tableII6500G 1 := by
  rw [hasDistinctUTCBCRows_iff]; intro j r ℓ₁ ℓ₂ heq
  dsimp only at heq; rw [eval_utcbcRow_6500, eval_utcbcRow_6500] at heq
  rcases fin2_cases j with rfl | rfl <;> rcases zmod3_cases ℓ₁ with rfl | rfl | rfl <;>
    rcases zmod3_cases ℓ₂ with rfl | rfl | rfl <;> simp only [↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), z3_ne.1, z3_ne.2.1, z3_ne.2.2] at heq
  all_goals first | rfl | exact False.elim (lin_ne_6500 _ _ _ _ (by decide) r heq)
/-- Exact variable-column and check-row coordinate match at `(k = 1, r = 408)` (`main.tex:2098`). -/
theorem tableII6500_utcbc_one_408_coords :
    utcbcColEmbedX tableII6500F tableII6500G 1 408 (Sum.inl 0) = (Sum.inl 0, 4062) ∧
    utcbcColEmbedX tableII6500F tableII6500G 1 408 (Sum.inl 1) = (Sum.inl 1, 3910) ∧
    utcbcColEmbedX tableII6500F tableII6500G 1 408 (Sum.inl 2) = (Sum.inl 2, 890) ∧
    utcbcColEmbedX tableII6500F tableII6500G 1 408 (Sum.inr 0) = (Sum.inr 0, 5920) ∧
    utcbcColEmbedX tableII6500F tableII6500G 1 408 (Sum.inr 1) = (Sum.inr 1, 5699) ∧
    utcbcColEmbedX tableII6500F tableII6500G 1 408 (Sum.inr 2) = (Sum.inr 2, 3008) ∧
    utcbcRowL tableII6500F tableII6500G 1 408 0 0 = 2853 ∧
    utcbcRowL tableII6500F tableII6500G 1 408 0 1 = 2922 ∧
    utcbcRowL tableII6500F tableII6500G 1 408 0 2 = 3490 ∧
    utcbcRowL tableII6500F tableII6500G 1 408 1 0 = 162 ∧
    utcbcRowL tableII6500F tableII6500G 1 408 1 1 = 2701 ∧
    utcbcRowL tableII6500F tableII6500G 1 408 1 2 = 6402 ∧
    (0 * 6500 + 4062 = 4062 ∧ 1 * 6500 + 3910 = 10410 ∧ 2 * 6500 + 890 = 13890 ∧
      3 * 6500 + 5920 = 25420 ∧ 4 * 6500 + 5699 = 31699 ∧ 5 * 6500 + 3008 = 35508) ∧
    (1 * 6500 + 162 = 6662 ∧ 1 * 6500 + 2701 = 9201 ∧ 1 * 6500 + 6402 = 12902) := by
  simp only [utcbcColEmbedX_inl, utcbcColEmbedX_inr, utcbcColL_apply, utcbcColR_apply,
    utcbcRowL_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero,
    (by decide : (0 : ZMod 3) - 1 = 2), (by decide : (1 : ZMod 3) - 1 = 0),
    (by decide : (2 : ZMod 3) - 1 = 1), (by decide : -(0 : ZMod 3) = 0),
    (by decide : -(1 : ZMod 3) = 2), (by decide : -(2 : ZMod 3) = 1), tableII6500F_inv_apply,
    tableII6500G_inv_apply, ↓reduceIte, z3_ne.1, z3_ne.2.1, z3_ne.2.2]; decide
/-- $\mathbb{F}_{256}$ $6 \times 6$ trapped $\underline{u}(1)$ submatrix (`main.tex:2111–2116`). -/
noncomputable def trapped6500Submatrix :
    Matrix (ZMod 3 ⊕ ZMod 3) (ZMod 3 ⊕ ZMod 3) (AdjoinRoot gf256PrimitivePoly) :=
  let α := gf256.gen; utcbcSubmatrixNonbinary 1 (fun i : ZMod 3 ↦ ![α ^ 77, α ^ 119, α ^ 179] i)
    (fun i : ZMod 3 ↦ ![α ^ 79, α ^ 168, α ^ 235] i) (fun i ↦ ![α ^ 174, α ^ 66, α ^ 145] i)
    (fun i : ZMod 3 ↦ ![α ^ 121, α ^ 92, α ^ 65] i)
theorem trapped6500Submatrix_def : trapped6500Submatrix =
    let α := gf256.gen; utcbcSubmatrixNonbinary 1 (fun i : ZMod 3 ↦ ![α ^ 77, α ^ 119, α ^ 179] i)
      (fun i : ZMod 3 ↦ ![α ^ 79, α ^ 168, α ^ 235] i) (fun i ↦ ![α ^ 174, α ^ 66, α ^ 145] i)
      (fun i : ZMod 3 ↦ ![α ^ 121, α ^ 92, α ^ 65] i) := by rfl
/-- Exact nonzero-entry verification of `trapped6500Submatrix` against `main.tex:2111–2116`. -/
theorem trapped6500Submatrix_entries : let α := gf256.gen
    trapped6500Submatrix (Sum.inl 0) (Sum.inl 0) = α ^ 77 ∧
    trapped6500Submatrix (Sum.inl 0) (Sum.inr 1) = α ^ 79 ∧
    trapped6500Submatrix (Sum.inl 1) (Sum.inl 1) = α ^ 119 ∧
    trapped6500Submatrix (Sum.inl 1) (Sum.inr 0) = α ^ 168 ∧
    trapped6500Submatrix (Sum.inl 2) (Sum.inl 2) = α ^ 179 ∧
    trapped6500Submatrix (Sum.inl 2) (Sum.inr 2) = α ^ 235 ∧
    trapped6500Submatrix (Sum.inr 0) (Sum.inl 0) = α ^ 65 ∧
    trapped6500Submatrix (Sum.inr 0) (Sum.inr 2) = α ^ 145 ∧
    trapped6500Submatrix (Sum.inr 1) (Sum.inl 1) = α ^ 121 ∧
    trapped6500Submatrix (Sum.inr 1) (Sum.inr 1) = α ^ 174 ∧
    trapped6500Submatrix (Sum.inr 2) (Sum.inl 2) = α ^ 92 ∧
    trapped6500Submatrix (Sum.inr 2) (Sum.inr 0) = α ^ 66 := by
  dsimp only; rw [trapped6500Submatrix_def]; simp [utcbcSubmatrixNonbinary_inl_inl,
    utcbcSubmatrixNonbinary_inl_inr, utcbcSubmatrixNonbinary_inr_inl,
    utcbcSubmatrixNonbinary_inr_inr, (by decide : (0 : ZMod 3) + 1 = 1),
    (by decide : (1 : ZMod 3) + 0 = 1), (by decide : (2 : ZMod 3) + 2 = 1),
    (by decide : (0 : ZMod 3) - 1 = 2), (by decide : (2 : ZMod 3) - 1 = 1),
    (by decide : (0 : ZMod 3) + 2 = 1 + 1), (by decide : (2 : ZMod 3) + 0 = 1 + 1)]
private lemma gf256_pow_add_255_mul (k r : ℕ) : gf256.gen ^ (255 * k + r) = gf256.gen ^ r := by
  rw [pow_add, pow_mul, gf256_gen_pow_255, one_pow, one_mul]
private lemma trapped6500_charP : CharP (AdjoinRoot gf256PrimitivePoly) 2 :=
  charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 2) _)) 2
/-- Determinant of the $6 \times 6$ trapped $\underline{u}(1)$ submatrix vanishes. -/
theorem trapped6500Submatrix_det : trapped6500Submatrix.det = 0 := by
  have hc := trapped6500_charP; have p3 (g : ZMod 3 → AdjoinRoot gf256PrimitivePoly) :
      ∏ s : ZMod 3, g s = g 0 * g 1 * g 2 := Fin.prod_univ_three g
  rw [trapped6500Submatrix_def, @det_utcbcSubmatrixNonbinary 3 _ _ _ hc, p3, p3]
  simp only [Matrix.cons_val, ← pow_add]
  rw [show 77 + 174 + (119 + 66) + (179 + 145) = 255 * 2 + 250 by rfl,
    show 79 + 121 + (168 + 92) + (235 + 65) = 255 * 2 + 250 by rfl, gf256_pow_add_255_mul]
  exact CharTwo.add_self_eq_zero _
/-- The trapped $6 \times 6$ submatrix has rank $5$, i.e., a $1$-dimensional kernel. -/
theorem finrank_ker_trapped6500Submatrix : Module.finrank (AdjoinRoot gf256PrimitivePoly)
    (LinearMap.ker (Matrix.mulVecLin trapped6500Submatrix)) = 1 := by
  have hc := trapped6500_charP; have hdet0 := trapped6500Submatrix_det
  rw [trapped6500Submatrix_def, @det_utcbcSubmatrixNonbinary 3 _ _ _ hc] at hdet0
  rw [trapped6500Submatrix_def]; refine @finrank_ker_utcbcSubmatrixNonbinary_of_det_eq_zero 3
    _ _ _ hc 1 _ _ _ _ (fun s ↦ by rcases zmod3_cases s with rfl | rfl | rfl <;> exact
      ⟨pow_ne_zero _ gf256_gen_ne_zero, pow_ne_zero _ gf256_gen_ne_zero,
        pow_ne_zero _ gf256_gen_ne_zero, pow_ne_zero _ gf256_gen_ne_zero⟩) hdet0
private lemma z3_sum_single {R : Type*} [AddCommMonoid R] (f : ZMod 3 → R) (a : ZMod 3)
    (h : ∀ j, j ≠ a → f j = 0) : ∑ j : ZMod 3, f j = f a :=
  Finset.sum_eq_single a (fun j _ hj ↦ h j hj) (by simp)
/-- Explicit nonzero kernel vector of `trapped6500Submatrix` over $\mathbb{F}_{256}$. -/
theorem trapped6500Submatrix_ker_nonempty : ∃ w : ZMod 3 ⊕ ZMod 3 → AdjoinRoot gf256PrimitivePoly,
    w ≠ 0 ∧ trapped6500Submatrix.mulVec w = 0 := by
  have hc := trapped6500_charP
  let w : ZMod 3 ⊕ ZMod 3 → AdjoinRoot gf256PrimitivePoly := Sum.elim
    (fun i : ZMod 3 ↦ ![gf256.gen ^ 0, gf256.gen ^ 51, gf256.gen ^ 231] i)
    (fun i : ZMod 3 ↦ ![gf256.gen ^ 2, gf256.gen ^ 253, gf256.gen ^ 175] i)
  refine ⟨w, fun h ↦ one_ne_zero (α := AdjoinRoot gf256PrimitivePoly)
    (by simpa [w] using congrFun h (Sum.inl 0)), ?_⟩
  have hr (a b c d k₁ k₂ r : ℕ) (h1 : a + b = 255 * k₁ + r) (h2 : c + d = 255 * k₂ + r) :
      gf256.gen ^ a * gf256.gen ^ b + gf256.gen ^ c * gf256.gen ^ d = 0 := by
    rw [← pow_add, h1, ← pow_add, h2, gf256_pow_add_255_mul, gf256_pow_add_255_mul]
    exact CharTwo.add_self_eq_zero _
  ext (i | i) <;> rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply,
    z3_sum_single _ i (fun j hj ↦ by simp [trapped6500Submatrix_def, hj.symm])]
  · rw [z3_sum_single _ (1 - i) (fun j hj ↦ by simp [trapped6500Submatrix_def,
        show i + j ≠ 1 from fun h ↦ hj (by linear_combination h)])]
    rcases zmod3_cases i with rfl | rfl | rfl <;> simp only [trapped6500Submatrix_def,
      utcbcSubmatrixNonbinary_inl_inl, utcbcSubmatrixNonbinary_inl_inr, ↓reduceIte,
      add_sub_cancel, w, Sum.elim_inl, Sum.elim_inr]
    exacts [by rw [sub_zero]; exact hr 77 0 79 253 0 1 77 rfl rfl,
      by rw [sub_self]; exact hr 119 51 168 2 0 0 170 rfl rfl,
      by rw [show (1 : ZMod 3) - 2 = 2 by decide]; exact hr 179 231 235 175 1 1 155 rfl rfl]
  · rw [z3_sum_single _ (2 - i) (fun j hj ↦ by simp [trapped6500Submatrix_def, show i + j ≠ 1 + 1
        from fun h ↦ hj (by rw [show (2 : ZMod 3) = 1 + 1 by rfl, ← h]; ring)])]
    rcases zmod3_cases i with rfl | rfl | rfl <;> simp only [trapped6500Submatrix_def,
      utcbcSubmatrixNonbinary_inr_inl, utcbcSubmatrixNonbinary_inr_inr, ↓reduceIte,
      show ∀ x : ZMod 3, x + (2 - x) = 1 + 1 from fun x ↦ by rw [add_sub_cancel]; rfl,
      w, Sum.elim_inl, Sum.elim_inr]
    · rw [show (0 : ZMod 3) - 1 = 2 by decide, sub_zero]; exact hr 65 0 145 175 0 1 65 rfl rfl
    · rw [sub_self, show (2 : ZMod 3) - 1 = 1 by decide]; exact hr 121 51 174 253 0 1 172 rfl rfl
    · rw [show (2 : ZMod 3) - 1 = 1 by decide, sub_self]; exact hr 92 231 66 2 1 0 68 rfl rfl
end Concrete6500

/-! ### 3. Pairwise UTCBC Cycle Intersection Bound (`main.tex:2184`) -/
section PairwiseIntersection
private lemma x_eq_dual {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) :
    protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) := by
  rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq,
    dualPermSeq_dualPermSeq]
private lemma isClosed_twoRow {κ ι : Type*} {d : ℕ} (hd : 1 ≤ d) (cols : Fin (2 * d) → κ)
    (hcols : ∀ t : Fin (2 * d), cols ⟨(t.val + 1) % (2 * d), Nat.mod_lt _ (by omega)⟩ ≠ cols t)
    (H : Fin 2 → κ → Equiv.Perm ι) (xs : Fin (2 * d) → ι)
    (h0 : ∀ s : Fin d, H 0 (cols ⟨2 * s.val, by omega⟩) (xs ⟨2 * s.val, by omega⟩) =
      H 0 (cols ⟨2 * s.val + 1, by omega⟩) (xs ⟨2 * s.val + 1, by omega⟩))
    (h1 : ∀ s : Fin d, H 1 (cols ⟨2 * s.val + 1, by omega⟩) (xs ⟨2 * s.val + 1, by omega⟩) =
      H 1 (cols ⟨(2 * s.val + 2) % (2 * d), Nat.mod_lt _ (by omega)⟩)
        (xs ⟨(2 * s.val + 2) % (2 * d), Nat.mod_lt _ (by omega)⟩)) :
    (twoRowBlockCycle hd cols hcols).IsClosed H := by
  let gs : Fin d → Equiv.Perm ι := fun s ↦ (H 0 (cols ⟨2 * s.val, by omega⟩))⁻¹ * H 0
    (cols ⟨2 * s.val + 1, by omega⟩) * ((H 1 (cols ⟨2 * s.val + 1, by omega⟩))⁻¹ * H 1
    (cols ⟨(2 * s.val + 2) % (2 * d), Nat.mod_lt _ (by omega)⟩))
  let ys (k : ℕ) : ι := xs ⟨(2 * k) % (2 * d), Nat.mod_lt _ (by omega)⟩
  have hp : ∀ (m a : ℕ) (ha : a + m = d), (List.ofFn fun i : Fin m ↦
      gs ⟨a + i.val, by have := i.isLt; omega⟩).prod (ys d) = ys a := by
    intro m; induction m with | zero => intro a ha; subst ha; simp | succ m ih =>
      intro a ha; rw [List.ofFn_succ, List.prod_cons, Equiv.Perm.mul_apply,
        show (List.ofFn fun i : Fin m ↦ gs ⟨a + i.succ.val, by have := i.isLt; omega⟩) =
          List.ofFn fun i : Fin m ↦ gs ⟨(a + 1) + i.val, by have := i.isLt; omega⟩ from
          congrArg List.ofFn (funext fun i ↦ congrArg gs (Fin.ext (by simp [Fin.val_succ]; omega))),
        ih (a + 1) (by omega)]
      simp only [gs, ys, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, show 2 * (a + 1) = 2 * a + 2 by
        omega, Fin.val_zero, add_zero, ← h1 ⟨a, by omega⟩, Equiv.symm_apply_apply,
        ← h0 ⟨a, by omega⟩, Nat.mod_eq_of_lt (by omega : 2 * a < 2 * d)]
  have hf : ((twoRowBlockCycle hd cols hcols).compositePerm H)⁻¹ (ys 0) = ys 0 := by
    rw [inv_compositePerm_twoRowBlockCycle]; simpa [ys, Nat.mod_self] using hp d 0 (zero_add d)
  rw [BlockCycle.isClosed_iff]; exact ⟨ys 0,
    by simpa using (congrArg ((twoRowBlockCycle hd cols hcols).compositePerm H) hf).symm⟩
private lemma egirth4_le8 {κ ι : Type*} [DecidableEq ι] (H : Fin 2 → κ → Equiv.Perm ι)
    (c₀ c₁ : κ) (x₀ x₁ : ι) (hne : c₀ ≠ c₁) (h0 : H 0 c₀ x₀ = H 0 c₁ x₁)
    (h1 : H 1 c₁ x₁ = H 1 c₀ x₀) : (tannerGraph (expandPermArray H)).egirth ≤ 8 :=
  (isClosed_twoRow (d := 1) (by decide) (fun t ↦ if t.val = 0 then c₀ else c₁)
    (fun t ↦ by fin_cases t <;> simp [hne, hne.symm]) H (fun t ↦ if t.val = 0 then x₀ else x₁)
    (fun s ↦ by fin_cases s; exact h0)
    (fun s ↦ by fin_cases s; exact h1)).egirth_le.trans (by decide)
private lemma egirth_le8 {κ ι : Type*} [DecidableEq ι] (H : Fin 2 → κ → Equiv.Perm ι)
    (c₀ c₁ c₂ c₃ : κ) {x₀ x₁ x₂ x₃ : ι} (ha0 : H 0 c₀ x₀ = H 0 c₁ x₁)
    (ha1 : H 1 c₁ x₁ = H 1 c₂ x₂) (ha2 : H 0 c₂ x₂ = H 0 c₃ x₃) (ha3 : H 1 c₃ x₃ = H 1 c₀ x₀)
    (h01 : c₁ ≠ c₀ := by simp) (h12 : c₂ ≠ c₁ := by simp) (h23 : c₃ ≠ c₂ := by simp)
    (h30 : c₀ ≠ c₃ := by simp) : (tannerGraph (expandPermArray H)).egirth ≤ 8 :=
  (isClosed_twoRow (d := 2) (by decide)
    (fun t ↦ match t.val with | 0 => c₀ | 1 => c₁ | 2 => c₂ | _ => c₃)
    (fun t ↦ by fin_cases t <;> simp [h01, h12, h23, h30]) H
    (fun t ↦ match t.val with | 0 => x₀ | 1 => x₁ | 2 => x₂ | _ => x₃)
    (fun s ↦ by fin_cases s; exacts [ha0, ha2])
    (fun s ↦ by fin_cases s; exacts [ha1, ha3])).egirth_le
private def uval {P : ℕ} (f g : ZMod 3 → Equiv.Perm (ZMod P)) (k : ZMod 3) (r : ZMod P) :
    ZMod 3 ⊕ ZMod 3 → ZMod P
  | Sum.inl ℓ => utcbcColL f k r ℓ | Sum.inr b => utcbcColR g k r b
private lemma z3_step {a b : ZMod 3} (h : a ≠ b) : b = a + 1 ∨ a = b + 1 := by revert a b h; decide
private lemma z3_sub (k ℓ b : ZMod 3) : b = k - ℓ ∨ b = k + 1 - ℓ ∨ b = k - 1 - ℓ := by
  revert k ℓ b; decide
private lemma z3_adj {k₁ k₂ ℓ b : ZMod 3} (hk : k₁ ≠ k₂) :
    (b = k₁ - ℓ ∨ b = k₁ + 1 - ℓ) ∨ (b = k₂ - ℓ ∨ b = k₂ + 1 - ℓ) := by revert k₁ k₂ hk ℓ b; decide
private lemma z3_shift (k ℓ : ZMod 3) : k + 1 - (ℓ - 1) = k - 1 - ℓ := by revert k ℓ; decide
section
variable {P : ℕ} {f g : ZMod 3 → Equiv.Perm (ZMod P)}
private lemma mem_uval {k : ZMod 3} {r : ZMod P} {q : (ZMod 3 ⊕ ZMod 3) × ZMod P}
    (hq : q ∈ utcbcCycleCols f g k r) : q.2 = uval f g k r q.1 := by
  obtain ⟨c | c, rfl⟩ := mem_utcbcCycleCols_iff.mp hq <;>
    simp [utcbcColEmbedX_inl, utcbcColEmbedX_inr, uval]
private lemma orth23 (ho : IsOrthogonalProtographPair 2 f g) (i j : ZMod 3) : Commute (f i) (g j) :=
  (isOrthogonalProtographPair_two_three_iff f g).mp ho i j
private lemma uval_r0 (ho : IsOrthogonalProtographPair 2 f g) (k : ZMod 3) (r : ZMod P)
    (ℓ : ZMod 3) : protographPermArrayZ 2 f g 0 (Sum.inl ℓ) (uval f g k r (Sum.inl ℓ)) =
      protographPermArrayZ 2 f g 0 (Sum.inr (k - ℓ)) (uval f g k r (Sum.inr (k - ℓ))) := by
  simpa [protographPermArrayZ_inl, protographPermArrayZ_inr, uval, utcbcColL_apply, utcbcColR_apply]
    using utcbcRowL_eq_utcbcRowR f g k r 0 ℓ (orth23 ho _ _)
private lemma uval_r1 (ho : IsOrthogonalProtographPair 2 f g) (k : ZMod 3) (r : ZMod P)
    (ℓ : ZMod 3) : protographPermArrayZ 2 f g 1 (Sum.inl ℓ) (uval f g k r (Sum.inl ℓ)) =
      protographPermArrayZ 2 f g 1 (Sum.inr (k + 1 - ℓ)) (uval f g k r (Sum.inr (k + 1 - ℓ))) := by
  simpa [protographPermArrayZ_inl, protographPermArrayZ_inr, uval, utcbcColL_apply, utcbcColR_apply,
    add_comm (1 : ZMod 3) k] using utcbcRowL_eq_utcbcRowR f g k r 1 ℓ (orth23 ho _ _)
private lemma utcbc_inl2_le8 (ho : IsOrthogonalProtographPair 2 f g) {k₁ k₂ ℓ : ZMod 3}
    {r₁ r₂ : ZMod P} (hk : k₁ ≠ k₂) (h0 : uval f g k₁ r₁ (Sum.inl ℓ) = uval f g k₂ r₂ (Sum.inl ℓ))
    (h1 : uval f g k₁ r₁ (Sum.inl (ℓ + 1)) = uval f g k₂ r₂ (Sum.inl (ℓ + 1))) :
    (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth ≤ 8 := by
  refine egirth4_le8 _ (Sum.inr (k₁ - ℓ)) (Sum.inr (k₂ - ℓ)) (uval f g k₁ r₁ (Sum.inr (k₁ - ℓ)))
    (uval f g k₂ r₂ (Sum.inr (k₂ - ℓ))) (fun h ↦ hk (sub_left_inj.mp (Sum.inr.inj h)))
    (by rw [← uval_r0 ho, h0, uval_r0 ho]) ?_
  have a1 := uval_r1 ho k₁ r₁ (ℓ + 1); have a2 := uval_r1 ho k₂ r₂ (ℓ + 1)
  rw [show k₁ + 1 - (ℓ + 1) = k₁ - ℓ by ring] at a1
  rw [show k₂ + 1 - (ℓ + 1) = k₂ - ℓ by ring] at a2; rw [← a2, ← h1, a1]
private lemma utcbc_inr2_le8 (ho : IsOrthogonalProtographPair 2 f g) {k₁ k₂ b : ZMod 3}
    {r₁ r₂ : ZMod P} (hk : k₁ ≠ k₂) (h0 : uval f g k₁ r₁ (Sum.inr b) = uval f g k₂ r₂ (Sum.inr b))
    (h1 : uval f g k₁ r₁ (Sum.inr (b + 1)) = uval f g k₂ r₂ (Sum.inr (b + 1))) :
    (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth ≤ 8 := by
  refine egirth4_le8 _ (Sum.inl (k₁ - b)) (Sum.inl (k₂ - b)) (uval f g k₁ r₁ (Sum.inl (k₁ - b)))
    (uval f g k₂ r₂ (Sum.inl (k₂ - b))) (fun h ↦ hk (sub_left_inj.mp (Sum.inl.inj h))) ?_ ?_
  · have a1 := uval_r0 ho k₁ r₁ (k₁ - b); have a2 := uval_r0 ho k₂ r₂ (k₂ - b)
    rw [sub_sub_cancel] at a1 a2; rw [a1, h0, ← a2]
  · have a1 := uval_r1 ho k₁ r₁ (k₁ - b); have a2 := uval_r1 ho k₂ r₂ (k₂ - b)
    rw [show k₁ + 1 - (k₁ - b) = b + 1 by ring] at a1
    rw [show k₂ + 1 - (k₂ - b) = b + 1 by ring] at a2; rw [a2, ← h1, ← a1]
private lemma utcbc_inlr_le8 (ho : IsOrthogonalProtographPair 2 f g) {k₁ k₂ ℓ b : ZMod 3}
    {r₁ r₂ : ZMod P} (hk : k₁ ≠ k₂) (hℓ : uval f g k₁ r₁ (Sum.inl ℓ) = uval f g k₂ r₂ (Sum.inl ℓ))
    (hb : uval f g k₁ r₁ (Sum.inr b) = uval f g k₂ r₂ (Sum.inr b))
    (h1 : b = k₁ - ℓ ∨ b = k₁ + 1 - ℓ) :
    (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth ≤ 8 := by
  have r0 := uval_r0 ho; have r1 := uval_r1 ho
  rcases h1 with rfl | rfl <;> [rcases z3_sub k₂ ℓ (k₁ - ℓ) with h2 | h2 | h2;
    rcases z3_sub k₂ ℓ (k₁ + 1 - ℓ) with h2 | h2 | h2]
  · exact absurd (by linear_combination h2 : k₁ = k₂) hk
  · refine egirth4_le8 _ (Sum.inl ℓ) (Sum.inr (k₁ - ℓ)) (uval f g k₁ r₁ (Sum.inl ℓ))
      (uval f g k₁ r₁ (Sum.inr (k₁ - ℓ))) (by simp) (r0 k₁ r₁ ℓ) ?_
    have a := r1 k₂ r₂ ℓ; rw [← h2] at a; rw [hb, ← a, ← hℓ]
  · refine egirth_le8 _ (Sum.inr (k₁ - ℓ)) (Sum.inl ℓ) (Sum.inr (k₂ + 1 - ℓ)) (Sum.inl (ℓ - 1))
      (r0 k₁ r₁ ℓ).symm (by rw [hℓ]; exact r1 k₂ r₂ ℓ)
      (by rw [show k₂ + 1 - ℓ = k₂ - (ℓ - 1) by ring]; exact (r0 k₂ r₂ (ℓ - 1)).symm)
      (by have a := r1 k₂ r₂ (ℓ - 1); rw [z3_shift, ← h2] at a; rw [a, hb])
  · refine egirth4_le8 _ (Sum.inl ℓ) (Sum.inr (k₁ + 1 - ℓ)) (uval f g k₁ r₁ (Sum.inl ℓ))
      (uval f g k₁ r₁ (Sum.inr (k₁ + 1 - ℓ))) (by simp)
      (by have a := r0 k₂ r₂ ℓ; rw [← h2] at a; rw [hℓ, a, hb]) (r1 k₁ r₁ ℓ).symm
  · exact absurd (by linear_combination h2 : k₁ = k₂) hk
  · refine egirth_le8 _ (Sum.inl ℓ) (Sum.inr (k₂ - ℓ)) (Sum.inl (ℓ + 1)) (Sum.inr (k₁ + 1 - ℓ))
      (r0 k₂ r₂ ℓ) (by rw [show k₂ - ℓ = k₂ + 1 - (ℓ + 1) by ring]; exact (r1 k₂ r₂ (ℓ + 1)).symm)
      (by have a := r0 k₂ r₂ (ℓ + 1); rw [show k₂ - (ℓ + 1) = k₂ - 1 - ℓ by ring, ← h2] at a
          exact a.trans (congrArg _ hb.symm)) (by rw [← hℓ]; exact (r1 k₁ r₁ ℓ).symm)
end
/-- **Pairwise UTCBC Cycle Intersection Bound (`main.tex:2184`)**: for $m = 3$ ($L = 6$), under
Requirement 1 and extended Tanner girth $\ge 10$, distinct cycles share at most $1$ column. -/
theorem card_inter_utcbcCycleCols_le_one {P : ℕ} {f g : ZMod 3 → Equiv.Perm (ZMod P)}
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirth : (10 : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    {k₁ k₂ : ZMod 3} {r₁ r₂ : ZMod P} (hne : (k₁, r₁) ≠ (k₂, r₂)) :
    (utcbcCycleCols f g k₁ r₁ ∩ utcbcCycleCols f g k₂ r₂).card ≤ 1 := by
  by_contra hgt; obtain ⟨q₁, q₂, hq₁, hq₂, hqne⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hgt)
  rw [Finset.mem_inter] at hq₁ hq₂
  have hv₁₁ := mem_uval hq₁.1; have hv₁₂ := mem_uval hq₁.2
  have hv₂₁ := mem_uval hq₂.1; have hv₂₂ := mem_uval hq₂.2
  rcases eq_or_ne k₁ k₂ with rfl | hk
  · rcases q₁ with ⟨ℓ | ℓ, x⟩ <;> simp only [uval, utcbcColL_apply, utcbcColR_apply] at hv₁₁ hv₁₂
    exacts [hne (Prod.ext rfl ((f (ℓ - k₁))⁻¹.injective (hv₁₁.symm.trans hv₁₂))),
      hne (Prod.ext rfl ((g (ℓ - k₁))⁻¹.injective (hv₁₁.symm.trans hv₁₂)))]
  · have hcne : q₁.1 ≠ q₂.1 := fun h ↦ hqne (Prod.ext h (by rw [hv₁₁, h, ← hv₂₁]))
    have he₁ := hv₁₁.symm.trans hv₁₂; have he₂ := hv₂₁.symm.trans hv₂₂
    suffices hc : (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth ≤ 8 from
      not_lt_of_ge (hgirth.trans hc) (by decide)
    rcases q₁ with ⟨c₁ | c₁, x₁⟩ <;> rcases q₂ with ⟨c₂ | c₂, x₂⟩ <;> dsimp only at hcne he₁ he₂
    · rcases z3_step (fun h ↦ hcne (congrArg Sum.inl h)) with rfl | rfl <;>
        first | exact utcbc_inl2_le8 horth hk he₁ he₂ | exact utcbc_inl2_le8 horth hk he₂ he₁
    · exact (z3_adj (ℓ := c₁) (b := c₂) hk).elim (utcbc_inlr_le8 horth hk he₁ he₂)
        (utcbc_inlr_le8 horth hk.symm he₁.symm he₂.symm)
    · exact (z3_adj (ℓ := c₂) (b := c₁) hk).elim (utcbc_inlr_le8 horth hk he₂ he₁)
        (utcbc_inlr_le8 horth hk.symm he₂.symm he₁.symm)
    · rcases z3_step (fun h ↦ hcne (congrArg Sum.inr h)) with rfl | rfl <;>
        first | exact utcbc_inr2_le8 horth hk he₁ he₂ | exact utcbc_inr2_le8 horth hk he₂ he₁
/-- APM Criteria specialization of `card_inter_utcbcCycleCols_le_one`. -/
theorem SatisfiesAPMCriteria.card_inter_utcbcCycleCols_le_one {P : ℕ}
    {f g : ZMod 3 → Equiv.Perm (ZMod P)} (hcrit : SatisfiesAPMCriteria (by decide) f g)
    {k₁ k₂ : ZMod 3} {r₁ r₂ : ZMod P} (hne : (k₁, r₁) ≠ (k₂, r₂)) :
    (utcbcCycleCols f g k₁ r₁ ∩ utcbcCycleCols f g k₂ r₂).card ≤ 1 :=
  Papers.arxiv_2506_15636.card_inter_utcbcCycleCols_le_one hcrit.orthogonal
    (by rw [hcrit.egirth_eq_twelve_and_distinctRows.2.1]; decide) hne
/-- Dual $X$-side pairwise UTCBC cycle intersection bound (`main.tex:2184`). -/
theorem card_inter_utcbcCycleColsX_le_one {P : ℕ} {f g : ZMod 3 → Equiv.Perm (ZMod P)}
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirth : (10 : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    {k₁ k₂ : ZMod 3} {r₁ r₂ : ZMod P} (hne : (k₁, r₁) ≠ (k₂, r₂)) :
    (utcbcCycleColsX f g k₁ r₁ ∩ utcbcCycleColsX f g k₂ r₂).card ≤ 1 := by
  rw [x_eq_dual] at hgirth; exact card_inter_utcbcCycleCols_le_one
    ((isOrthogonalProtographPair_dualPermSeq_iff 2 f g).mpr horth) hgirth hne
/-- APM Criteria specialization of `card_inter_utcbcCycleColsX_le_one`. -/
theorem SatisfiesAPMCriteria.card_inter_utcbcCycleColsX_le_one {P : ℕ}
    {f g : ZMod 3 → Equiv.Perm (ZMod P)} (hcrit : SatisfiesAPMCriteria (by decide) f g)
    {k₁ k₂ : ZMod 3} {r₁ r₂ : ZMod P} (hne : (k₁, r₁) ≠ (k₂, r₂)) :
    (utcbcCycleColsX f g k₁ r₁ ∩ utcbcCycleColsX f g k₂ r₂).card ≤ 1 :=
  Papers.arxiv_2506_15636.card_inter_utcbcCycleColsX_le_one hcrit.orthogonal
    (by rw [hcrit.egirth_eq_twelve_and_distinctRows.1]; decide) hne
end PairwiseIntersection

/-! ### 4. Algorithm 4 `estimateCycleSet` and Soundness -/
section Algorithm4
/-- Computable canonical ordered list of all UTCBC cycle indices `(k, r) : ZMod m × ZMod P`. -/
def utcbcCycleList (m P : ℕ) [NeZero m] [NeZero P] : List (ZMod m × ZMod P) :=
  (List.finRange m).flatMap fun i ↦
    (List.finRange P).map fun j ↦ (ZMod.finEquiv m i, ZMod.finEquiv P j)
theorem utcbcCycleList_def (m P : ℕ) [NeZero m] [NeZero P] : utcbcCycleList m P = (List.finRange m
    ).flatMap fun i ↦ (List.finRange P).map fun j ↦ (ZMod.finEquiv m i, ZMod.finEquiv P j) := by
  rfl
@[simp, grind =] theorem mem_utcbcCycleList_iff (m P : ℕ) [NeZero m] [NeZero P]
    (cr : ZMod m × ZMod P) : cr ∈ utcbcCycleList m P ↔ True := by
  simp only [utcbcCycleList_def, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    iff_true]; exact ⟨(ZMod.finEquiv m).symm cr.1, (ZMod.finEquiv P).symm cr.2, by simp⟩
section
variable {m P : ℕ} [NeZero m] (f g : ZMod m → Equiv.Perm (ZMod P)) (u : ℕ)
  (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P))
/-- Single cycle-scan step of Algorithm 4 (`main.tex:2194–2202`). -/
def estimateCycleSetStep (acc : Option (Finset (ZMod m × ZMod P)) ⊕ Finset (ZMod m × ZMod P))
    (cr : ZMod m × ZMod P) : Option (Finset (ZMod m × ZMod P)) ⊕ Finset (ZMod m × ZMod P) :=
  acc.elim Sum.inl fun c ↦ if 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card then
    if u < (insert cr c).card then Sum.inl none else if K_d ⊆ cycleSetCols f g (insert cr c)
      then Sum.inl (some (insert cr c)) else Sum.inr (insert cr c) else Sum.inr c
theorem estimateCycleSetStep_def : estimateCycleSetStep f g u K_d = fun acc cr ↦ acc.elim Sum.inl
    fun c ↦ if 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card then if u < (insert cr c).card then
      Sum.inl none else if K_d ⊆ cycleSetCols f g (insert cr c) then Sum.inl (some (insert cr c))
        else Sum.inr (insert cr c) else Sum.inr c := by rfl
@[simp, grind =] theorem estimateCycleSetStep_apply (acc : Option (Finset (ZMod m × ZMod P)) ⊕
    Finset (ZMod m × ZMod P)) (cr : ZMod m × ZMod P) : estimateCycleSetStep f g u K_d acc cr =
    acc.elim Sum.inl fun c ↦ if 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card then
      if u < (insert cr c).card then Sum.inl none else if K_d ⊆ cycleSetCols f g (insert cr c)
        then Sum.inl (some (insert cr c)) else Sum.inr (insert cr c) else Sum.inr c := by rfl
end
/-- Computable **Algorithm 4 (`\label{021116_27May25}`, `main.tex:2188–2207`)**: scans UTCBC cycles
`(k, r)` and collects those sharing $\ge 2$ columns with `K_d`. -/
def estimateCycleSet {m P : ℕ} [NeZero m] [NeZero P] (f g : ZMod m → Equiv.Perm (ZMod P))
    (u : ℕ) (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)) : Option (Finset (ZMod m × ZMod P)) :=
  if K_d = ∅ then some ∅ else ((utcbcCycleList m P).foldl
    (estimateCycleSetStep f g u K_d) (Sum.inr ∅)).elim id fun _ ↦ none
theorem estimateCycleSet_def {m P : ℕ} [NeZero m] [NeZero P] (f g : ZMod m → Equiv.Perm (ZMod P))
    (u : ℕ) (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)) : estimateCycleSet f g u K_d =
    if K_d = ∅ then some ∅ else ((utcbcCycleList m P).foldl
      (estimateCycleSetStep f g u K_d) (Sum.inr ∅)).elim id fun _ ↦ none := by rfl
@[simp, grind =] theorem estimateCycleSet_empty {m P : ℕ} [NeZero m] [NeZero P]
    (f g : ZMod m → Equiv.Perm (ZMod P)) (u : ℕ) :
    estimateCycleSet f g u ∅ = some ∅ := by simp [estimateCycleSet_def]
section
variable {m P : ℕ} [NeZero m] (f g : ZMod m → Equiv.Perm (ZMod P)) {u : ℕ}
  {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
private lemma foldl_inl (l : List (ZMod m × ZMod P)) (out : Option (Finset (ZMod m × ZMod P))) :
    l.foldl (estimateCycleSetStep f g u K_d) (Sum.inl out) = Sum.inl out := by
  induction l with | nil => rfl | cons _ _ ih => exact ih
private lemma foldl_spec : ∀ (l : List (ZMod m × ZMod P)) (hatC out : Finset (ZMod m × ZMod P)),
    hatC.card ≤ u → (∀ cr ∈ hatC, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card) →
    l.foldl (estimateCycleSetStep f g u K_d) (Sum.inr hatC) = Sum.inl (some out) →
    out.card ≤ u ∧ K_d ⊆ cycleSetCols f g out ∧
      ∀ cr ∈ out, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card
  | [], _, _, _, _, h => by simp at h
  | cr :: rest, hatC, out, hc, hg, h => by
    rw [List.foldl_cons, estimateCycleSetStep_apply, Sum.elim_inr] at h
    have hg' (h2 : 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card) : ∀ x ∈ insert cr hatC,
        2 ≤ (utcbcCycleCols f g x.1 x.2 ∩ K_d).card := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h' ↦ h' ▸ h2) (hg x)
    split_ifs at h with h2 hu hcov <;> try (rw [foldl_inl] at h; cases h)
    · exact ⟨not_lt.mp hu, hcov, hg' h2⟩
    · exact foldl_spec rest (insert cr hatC) out (not_lt.mp hu) (hg' h2) h
    · exact foldl_spec rest hatC out hc hg h
private lemma foldl_candidates {C : Finset (ZMod m × ZMod P)} (hCu : C.card ≤ u)
    (hcov : K_d ⊆ cycleSetCols f g C)
    (hge : ∀ cr ∈ C, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card)
    (hout : ∀ cr ∉ C, (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card ≤ 1) :
    ∀ (l : List (ZMod m × ZMod P)) (hatC : Finset (ZMod m × ZMod P)), hatC ⊆ C →
      (∀ cr ∈ C, cr ∉ l → cr ∈ hatC) → ¬ (K_d ⊆ cycleSetCols f g hatC) → ∃ out ⊆ C,
        l.foldl (estimateCycleSetStep f g u K_d) (Sum.inr hatC) = Sum.inl (some out) ∧
          K_d ⊆ cycleSetCols f g out
  | [], _, hsub, hseen, hnot =>
    False.elim (hnot ((Finset.Subset.antisymm hsub fun cr hcr ↦ hseen cr hcr (by simp)) ▸ hcov))
  | cr :: rest, hatC, hsub, hseen, hnot => by
    rw [List.foldl_cons, estimateCycleSetStep_apply, Sum.elim_inr]; by_cases hcr : cr ∈ C
    · have hsub' : insert cr hatC ⊆ C := Finset.insert_subset_iff.mpr ⟨hcr, hsub⟩
      rw [ite_eq_left (hge cr hcr),
        ite_eq_right (not_lt.mpr ((Finset.card_le_card hsub').trans hCu))]
      split_ifs with hcov'
      · rw [foldl_inl]; exact ⟨insert cr hatC, hsub', rfl, hcov'⟩
      · exact foldl_candidates hCu hcov hge hout rest (insert cr hatC) hsub'
          (fun x hx h ↦ Finset.mem_insert.mpr <| (eq_or_ne x cr).imp_right
            fun hne ↦ hseen x hx (by simp [hne, h])) hcov'
    · rw [ite_eq_right (not_le.mpr (Nat.lt_succ_of_le (hout cr hcr)))]
      exact foldl_candidates hCu hcov hge hout rest hatC hsub
        (fun x hx hn ↦ hseen x hx (by simp [show x ≠ cr from fun h ↦ hcr (h ▸ hx), hn])) hnot
end
section
variable {m P : ℕ} [NeZero m] [NeZero P] {f g : ZMod m → Equiv.Perm (ZMod P)} {u : ℕ}
  {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
/-- Soundness of Algorithm 4 (`main.tex:2179–2207`). -/
theorem estimateCycleSet_eq_some_spec {hatC : Finset (ZMod m × ZMod P)}
    (hsome : estimateCycleSet f g u K_d = some hatC) :
    hatC.card ≤ u ∧ K_d ⊆ cycleSetCols f g hatC ∧ (cycleSetCols f g hatC).card ≤ u * (2 * m) ∧
      ∀ cr ∈ hatC, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card := by
  by_cases hK : K_d = ∅
  · subst hK; simp only [estimateCycleSet_empty, Option.some.injEq] at hsome; subst hsome
    exact ⟨Nat.zero_le u, Finset.empty_subset _, by simp, fun _ h ↦ by simp at h⟩
  · rw [estimateCycleSet_def, ite_eq_right hK] at hsome
    rcases hr : (utcbcCycleList m P).foldl (estimateCycleSetStep f g u K_d) (Sum.inr ∅) with
      o | _ <;> simp only [hr, Sum.elim_inl, Sum.elim_inr, id_eq] at hsome <;> cases hsome
    obtain ⟨h1, h2, h3⟩ := foldl_spec f g _ ∅ hatC (Nat.zero_le _) (fun _ ↦ by simp) hr
    exact ⟨h1, h2, (card_cycleSetCols_le f g hatC).trans (Nat.mul_le_mul_right _ h1), h3⟩
/-- Subset recovery theorem for Algorithm 4 under unique candidate cycles. -/
theorem estimateCycleSet_eq_some_subset_of_unique_candidates {C : Finset (ZMod m × ZMod P)}
    (hCu : C.card ≤ u) (hcov : K_d ⊆ cycleSetCols f g C)
    (hge : ∀ cr ∈ C, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card)
    (hout : ∀ cr ∉ C, (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card ≤ 1) :
    ∃ hatC ⊆ C, estimateCycleSet f g u K_d = some hatC ∧ K_d ⊆ cycleSetCols f g hatC := by
  by_cases hK : K_d = ∅
  · subst hK; exact ⟨∅, Finset.empty_subset _, estimateCycleSet_empty f g u, Finset.empty_subset _⟩
  · obtain ⟨out, houtC, hfold, hcov'⟩ := foldl_candidates f g hCu hcov hge hout (utcbcCycleList m P)
      ∅ (Finset.empty_subset _) (fun _ _ hn ↦ by simp at hn)
      (fun hsub ↦ hK (Finset.subset_empty.mp (by simpa using hsub)))
    exact ⟨out, houtC, by rw [estimateCycleSet_def, ite_eq_right hK, hfold, Sum.elim_inl]; rfl,
      hcov'⟩
/-- Exact recovery for a minimal unique candidate set `C`. -/
theorem estimateCycleSet_eq_some_of_unique_candidates {C : Finset (ZMod m × ZMod P)}
    (hCu : C.card ≤ u) (hcov : K_d ⊆ cycleSetCols f g C)
    (hge : ∀ cr ∈ C, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card)
    (hout : ∀ cr ∉ C, (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card ≤ 1)
    (hmin : ∀ cr ∈ C, ¬ K_d ⊆ cycleSetCols f g (C.erase cr)) :
    estimateCycleSet f g u K_d = some C := by
  obtain ⟨hatC, hsub, hsome, hcov'⟩ :=
    estimateCycleSet_eq_some_subset_of_unique_candidates hCu hcov hge hout
  rwa [Finset.Subset.antisymm hsub fun cr hcr ↦ by_contra fun hn ↦
    hmin cr hcr (hcov'.trans (cycleSetCols_mono f g (Finset.subset_erase.mpr ⟨hsub, hn⟩)))] at hsome
end
/-- Symmetric $X$-side Algorithm 4 cycle-set estimator (`main.tex:2144`). -/
def estimateCycleSetX {m P : ℕ} [NeZero m] [NeZero P] (f g : ZMod m → Equiv.Perm (ZMod P))
    (u : ℕ) (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)) : Option (Finset (ZMod m × ZMod P)) :=
  estimateCycleSet (dualPermSeq g) (dualPermSeq f) u K_d
theorem estimateCycleSetX_def {m P : ℕ} [NeZero m] [NeZero P] (f g : ZMod m → Equiv.Perm (ZMod P))
    (u : ℕ) (K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)) :
    estimateCycleSetX f g u K_d = estimateCycleSet (dualPermSeq g) (dualPermSeq f) u K_d := by rfl
@[simp, grind =] theorem estimateCycleSetX_empty {m P : ℕ} [NeZero m] [NeZero P]
    (f g : ZMod m → Equiv.Perm (ZMod P)) (u : ℕ) :
    estimateCycleSetX f g u ∅ = some ∅ := by simp [estimateCycleSetX_def]
section
variable {m P : ℕ} [NeZero m] [NeZero P] {f g : ZMod m → Equiv.Perm (ZMod P)} {u : ℕ}
  {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)}
/-- Soundness of $X$-side Algorithm 4 (`estimateCycleSetX`). -/
theorem estimateCycleSetX_eq_some_spec {hatC : Finset (ZMod m × ZMod P)}
    (hsome : estimateCycleSetX f g u K_d = some hatC) :
    hatC.card ≤ u ∧ K_d ⊆ cycleSetColsX f g hatC ∧ (cycleSetColsX f g hatC).card ≤ u * (2 * m) ∧
      ∀ cr ∈ hatC, 2 ≤ (utcbcCycleColsX f g cr.1 cr.2 ∩ K_d).card :=
  estimateCycleSet_eq_some_spec hsome
/-- Exact recovery for $X$-side Algorithm 4 on a minimal unique candidate set `C`. -/
theorem estimateCycleSetX_eq_some_of_unique_candidates {C : Finset (ZMod m × ZMod P)}
    (hCu : C.card ≤ u) (hcov : K_d ⊆ cycleSetColsX f g C)
    (hge : ∀ cr ∈ C, 2 ≤ (utcbcCycleColsX f g cr.1 cr.2 ∩ K_d).card)
    (hout : ∀ cr ∉ C, (utcbcCycleColsX f g cr.1 cr.2 ∩ K_d).card ≤ 1)
    (hmin : ∀ cr ∈ C, ¬ K_d ⊆ cycleSetColsX f g (C.erase cr)) :
    estimateCycleSetX f g u K_d = some C :=
  estimateCycleSet_eq_some_of_unique_candidates hCu hcov hge hout hmin
end
section
variable {P : ℕ} [NeZero P] {f g : ZMod 3 → Equiv.Perm (ZMod P)}
/-- Automatic minimality and exact recovery for at most `2` cycles (`main.tex:2184–2187`). -/
theorem estimateCycleSet_eq_some_of_unique_candidates_card_le_two
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirth : (10 : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    {u : ℕ} {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)} {C : Finset (ZMod 3 × ZMod P)}
    (hC2 : C.card ≤ 2) (hCu : C.card ≤ u) (hcov : K_d ⊆ cycleSetCols f g C)
    (hge : ∀ cr ∈ C, 2 ≤ (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card)
    (hout : ∀ cr ∉ C, (utcbcCycleCols f g cr.1 cr.2 ∩ K_d).card ≤ 1) :
    estimateCycleSet f g u K_d = some C := by
  refine estimateCycleSet_eq_some_of_unique_candidates hCu hcov hge hout fun cr hcr hsub ↦ ?_
  have he : (C.erase cr).card ≤ 1 := by have := Finset.card_erase_of_mem hcr; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, cycleSetCols_empty, Finset.subset_empty] at hsub
    have hle := hge cr hcr; rw [hsub, Finset.inter_empty, Finset.card_empty] at hle; omega
  · obtain ⟨cr', hcr'⟩ := Finset.card_eq_one.mp h1
    have hne : (cr.1, cr.2) ≠ (cr'.1, cr'.2) := fun h ↦ (Finset.mem_erase.mp
      (hcr' ▸ Finset.mem_singleton_self cr')).1.symm (Prod.ext_iff.mpr (Prod.mk.inj h))
    rw [hcr', cycleSetCols_singleton] at hsub; exact absurd ((hge cr hcr).trans
      ((Finset.card_le_card (Finset.inter_subset_inter_left hsub)).trans
        (card_inter_utcbcCycleCols_le_one horth hgirth hne))) (by decide)
/-- Single-cycle exact recovery (`main.tex:2168`). -/
theorem estimateCycleSet_single_eq_some (horth : IsOrthogonalProtographPair 2 f g)
    (hgirth : (10 : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayZ 2 f g))).egirth)
    {u : ℕ} (hu : 1 ≤ u) {k₀ : ZMod 3} {r₀ : ZMod P} {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)}
    (hsub : K_d ⊆ utcbcCycleCols f g k₀ r₀) (h2 : 2 ≤ (utcbcCycleCols f g k₀ r₀ ∩ K_d).card) :
    estimateCycleSet f g u K_d = some {(k₀, r₀)} :=
  estimateCycleSet_eq_some_of_unique_candidates_card_le_two horth hgirth (by simp)
    (by simpa using hu) (by simpa using hsub) (by simpa using h2) fun cr hcr ↦
    (Finset.card_le_card (Finset.inter_subset_inter_left hsub)).trans
      (card_inter_utcbcCycleCols_le_one horth hgirth fun h ↦ hcr
        (Finset.mem_singleton.mpr (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)))
/-- APM Criteria specialization of `estimateCycleSet_single_eq_some`. -/
theorem SatisfiesAPMCriteria.estimateCycleSet_single_eq_some
    (hcrit : SatisfiesAPMCriteria (by decide) f g) {u : ℕ} (hu : 1 ≤ u) {k₀ : ZMod 3} {r₀ : ZMod P}
    {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)} (hsub : K_d ⊆ utcbcCycleCols f g k₀ r₀)
    (h2 : 2 ≤ (utcbcCycleCols f g k₀ r₀ ∩ K_d).card) :
    estimateCycleSet f g u K_d = some {(k₀, r₀)} :=
  Papers.arxiv_2506_15636.estimateCycleSet_single_eq_some hcrit.orthogonal
    (by rw [hcrit.egirth_eq_twelve_and_distinctRows.2.1]; decide) hu hsub h2
/-- Automatic minimality and exact recovery for $X$-side Algorithm 4 on at most `2` cycles. -/
theorem estimateCycleSetX_eq_some_of_unique_candidates_card_le_two
    (horth : IsOrthogonalProtographPair 2 f g)
    (hgirth : (10 : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    {u : ℕ} {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)} {C : Finset (ZMod 3 × ZMod P)}
    (hC2 : C.card ≤ 2) (hCu : C.card ≤ u) (hcov : K_d ⊆ cycleSetColsX f g C)
    (hge : ∀ cr ∈ C, 2 ≤ (utcbcCycleColsX f g cr.1 cr.2 ∩ K_d).card)
    (hout : ∀ cr ∉ C, (utcbcCycleColsX f g cr.1 cr.2 ∩ K_d).card ≤ 1) :
    estimateCycleSetX f g u K_d = some C := by
  rw [x_eq_dual] at hgirth; exact estimateCycleSet_eq_some_of_unique_candidates_card_le_two
    ((isOrthogonalProtographPair_dualPermSeq_iff 2 f g).mpr horth) hgirth hC2 hCu hcov hge hout
/-- Single-cycle exact recovery for $X$-side Algorithm 4 (`estimateCycleSetX`). -/
theorem estimateCycleSetX_single_eq_some (horth : IsOrthogonalProtographPair 2 f g)
    (hgirth : (10 : ℕ∞) ≤ (tannerGraph (expandPermArray (protographPermArrayX 2 f g))).egirth)
    {u : ℕ} (hu : 1 ≤ u) {k₀ : ZMod 3} {r₀ : ZMod P} {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)}
    (hsub : K_d ⊆ utcbcCycleColsX f g k₀ r₀) (h2 : 2 ≤ (utcbcCycleColsX f g k₀ r₀ ∩ K_d).card) :
    estimateCycleSetX f g u K_d = some {(k₀, r₀)} := by
  rw [x_eq_dual] at hgirth; exact estimateCycleSet_single_eq_some
    ((isOrthogonalProtographPair_dualPermSeq_iff 2 f g).mpr horth) hgirth hu hsub h2
/-- APM Criteria specialization of `estimateCycleSetX_single_eq_some`. -/
theorem SatisfiesAPMCriteria.estimateCycleSetX_single_eq_some
    (hcrit : SatisfiesAPMCriteria (by decide) f g) {u : ℕ} (hu : 1 ≤ u) {k₀ : ZMod 3} {r₀ : ZMod P}
    {K_d : Finset ((ZMod 3 ⊕ ZMod 3) × ZMod P)} (hsub : K_d ⊆ utcbcCycleColsX f g k₀ r₀)
    (h2 : 2 ≤ (utcbcCycleColsX f g k₀ r₀ ∩ K_d).card) :
    estimateCycleSetX f g u K_d = some {(k₀, r₀)} :=
  Papers.arxiv_2506_15636.estimateCycleSetX_single_eq_some hcrit.orthogonal
    (by rw [hcrit.egirth_eq_twelve_and_distinctRows.1]; decide) hu hsub h2
end
end Algorithm4
end Papers.arxiv_2506_15636
end
