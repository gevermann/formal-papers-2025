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
public import Papers.arxiv_2506_15636.NonbinaryCongruence

/-! # Cycle Subcodes, Property 3 Full-Rank Congruences, and Distance Bounds
Sec. IV.B (`1409–1472`, `blue_{row,matrix}`, `red_matrix`), Property 3 & App. E (`1495, 1591–1604,
2961–2985`), V.C–D (`1605–1689`), VII.C (`2360–2406`). Errata: `blue` (`1452`) swaps
$N(\tilde{C};H_\Gamma) \le C_\Delta^\perp$; Alg. 2 (`1630`); prob (`1681–1682`); VII.C (`2382`). -/

public section
namespace Papers.arxiv_2506_15636
open Matrix
private abbrev EIdx (m P : ℕ) := Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)
private abbrev UEdge (m P : ℕ) (F : Type*) [Monoid F] := EIdx m P → Fˣ
private abbrev ZCard (F : Type*) [Fintype F] := ZMod (Fintype.card F - 1)
private lemma neZero_card_sub_one (F : Type*) [Field F] [Fintype F] :
    NeZero (Fintype.card F - 1) := ⟨by have := Fintype.one_lt_card (α := F); omega⟩
/-! ### 1. Cycle Subcode–Kernel Equivalence and Theorem 5 -/
section CycleSubcodeKer
variable {M N ρ₀ κ₀ F : Type*} [Fintype N] [Fintype κ₀] [Field F] (H : Matrix M N F)
  (rowEmb : ρ₀ ↪ M) (colEmb : κ₀ ↪ N)
  (hcol : ∀ (p : M) (v : κ₀), H p (colEmb v) ≠ 0 → p ∈ Set.range rowEmb)
/-- Linear equiv between `cycleSubcode (Set.range colEmb) H` and submatrix kernel. -/
noncomputable def cycleSubcodeSubmatrixKerEquiv : cycleSubcode (Set.range colEmb) H ≃ₗ[F]
    LinearMap.ker (mulVecLin (H.submatrix rowEmb colEmb)) := by classical
  refine LinearEquiv.ofBijective ⟨⟨fun η ↦ ⟨η.1 ∘ colEmb, LinearMap.mem_ker.2
    ((mulVec_eq_zero_iff_submatrix_mulVec_eq_zero _ _ _ _ (mem_cycleSubcode_iff.1 η.2).1
      hcol).1 (mem_cycleSubcode_iff.1 η.2).2)⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    ⟨fun η₁ η₂ he ↦ Subtype.ext (funext fun q ↦ if hq : q ∈ Set.range colEmb then hq.elim fun v hv
      ↦ hv ▸ congrFun (congrArg Subtype.val he) v else ((mem_cycleSubcode_iff.1 η₁.2).1 q
      hq).trans ((mem_cycleSubcode_iff.1 η₂.2).1 q hq).symm), fun ⟨w, hw⟩ ↦ ?_⟩
  let ξ : N → F := fun q ↦ if h : q ∈ Set.range colEmb then w h.choose else 0
  have hs : ∀ q, q ∉ Set.range colEmb → ξ q = 0 := fun _ hq ↦ dite_eq_right hq
  have hc : ξ ∘ colEmb = w := funext fun v ↦ (dite_eq_left ⟨v, rfl⟩).trans (congrArg w
    (colEmb.injective (⟨v, rfl⟩ : colEmb v ∈ Set.range colEmb).choose_spec))
  exact ⟨⟨ξ, mem_cycleSubcode_iff.2 ⟨hs, (mulVec_eq_zero_iff_submatrix_mulVec_eq_zero H rowEmb
    colEmb ξ hs hcol).2 (hc.symm ▸ LinearMap.mem_ker.1 hw)⟩⟩, Subtype.ext hc⟩
@[simp, grind =] theorem cycleSubcodeSubmatrixKerEquiv_apply (η : cycleSubcode (Set.range colEmb)
    H) : (cycleSubcodeSubmatrixKerEquiv H rowEmb colEmb hcol η : κ₀ → F) = η.1 ∘ colEmb := by rfl
include hcol in theorem cycleSubcode_eq_bot_iff_ker_submatrix_eq_bot : cycleSubcode (Set.range
    colEmb) H = ⊥ ↔ LinearMap.ker (mulVecLin (H.submatrix rowEmb colEmb)) = ⊥ := by
  let e := cycleSubcodeSubmatrixKerEquiv H rowEmb colEmb hcol; rw [Submodule.eq_bot_iff,
    Submodule.eq_bot_iff]; refine ⟨fun h w hw ↦ ?_, fun h η hη ↦ congrArg Subtype.val
      (e.injective ((Subtype.ext (h _ (e ⟨η, hη⟩).2) : e ⟨η, hη⟩ = 0).trans (map_zero e).symm))⟩
  obtain ⟨η, hη⟩ := e.surjective ⟨w, hw⟩; simpa [(Subtype.ext (h η.1 η.2) : η = 0)] using
    congrArg Subtype.val hη.symm
include hcol in theorem finrank_cycleSubcode_eq_finrank_ker_submatrix : Module.finrank F
    (cycleSubcode (Set.range colEmb) H) = Module.finrank F (LinearMap.ker (mulVecLin (H.submatrix
    rowEmb colEmb))) := (cycleSubcodeSubmatrixKerEquiv H rowEmb colEmb hcol).finrank_eq
end CycleSubcodeKer
section Theorem5
private lemma protographPermArrayX_eq_Z_dual {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) :
    protographPermArrayX 2 f g = protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) := by
  simp [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq]
private lemma dualPerm_commute {m P : ℕ} {f g : ZMod m → Equiv.Perm (ZMod P)} {k' : ZMod m} (hc :
    ∀ (j : Fin 2) (ℓ : ZMod m), Commute (g (k' - ℓ)) (f (ℓ - (j.val : ZMod m)))) (j : Fin 2) (ℓ :
    ZMod m) : Commute (dualPermSeq g (ℓ - k')) (dualPermSeq f ((j.val : ZMod m) - ℓ)) := by
  simp only [dualPermSeq_at, neg_sub]; exact (commute_inv_triple (hc j ℓ)).1
private lemma colRestrictVec_eq_self {N F : Type*} [Zero F] (K : Set N) [DecidablePred (· ∈ K)]
    (v : N → F) (hv : ∀ q, q ∉ K → v q = 0) : colRestrictVec K v = v := by
  ext q; by_cases hq : q ∈ K <;> simp [hq, hv q]
section T5Helpers
variable {m P : ℕ} {F : Type*} [Field F] (f g : ZMod m → Equiv.Perm (ZMod P))
private lemma activeCheck_mem_utcbcRowSumEmbedZ (k : ZMod m) (r : ZMod P) (hc : ∀ (j : Fin 2)
    (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ))) (hd : HasDistinctUTCBCRows f g
    k) (δ : UEdge m P F) (p : Fin 2 × ZMod P) (v : ZMod m ⊕ ZMod m) (hp : matrixOfUnitsEdgeVec
    (protographPermArrayZ 2 f g) δ p (utcbcColEmbedX f g k r v) ≠ 0) : p ∈ Set.range
    (utcbcRowSumEmbedZ f g k r hd) := by
  obtain ⟨⟨j, ℓ⟩, h⟩ := ((Set.ext_iff.1 (activeCheckRows_protographPermArrayZ f g k r hc) p).trans
    Set.mem_ofPred).1 ⟨_, ((Set.ext_iff.1 (support_protographRowVecX f g k r) _).trans
    Set.mem_ofPred).2 ⟨v, rfl⟩, ((hasBinarySupport_iff _ _).1
    (hasBinarySupport_matrixOfUnitsEdgeVec _ δ) p _).1 hp⟩; fin_cases j <;> [exact ⟨Sum.inl ℓ,
    (utcbcRowSumEmbedZ_inl ..).trans h⟩; exact ⟨Sum.inr ℓ, (utcbcRowSumEmbedZ_inr ..).trans h⟩]
private lemma hX_supp_and_ne_zero (γ : UEdge m P F) (k : Fin 2) (r : ZMod P) : (∀ q, q ∉ Set.range
    (utcbcColEmbedX f g (k.val : ZMod m) r) → matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    (k, r) q = 0) ∧ (fun q ↦ matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ (k, r) q) ≠ 0 :=
  ⟨fun q hq ↦ by_contra fun hne ↦ hq (((Set.ext_iff.1 (support_protographRowVecX f g _ r) q).trans
    Set.mem_ofPred).1 (by simpa [protographPermArrayX_def, protographRowVecX_apply] using hne)),
    fun h0 ↦ absurd (congrFun h0 (utcbcColEmbedX f g (k.val : ZMod m) r (Sum.inl 0))) (by simp
      [matrixOfUnitsEdgeVec_apply, utcbcColEmbedX_inl, protographPermArrayX_inl, utcbcColL_apply])⟩
private lemma utcbcZ_submatrix_eq (δ : UEdge m P F) (k' : ZMod m) (r : ZMod P) (hcomm : ∀ (j :
    Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k')) (g ((j.val : ZMod m) - ℓ))) (hdist :
    HasDistinctUTCBCRows f g k') : (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ).submatrix
      (utcbcRowSumEmbedZ f g k' r hdist) (utcbcColEmbedX f g k' r) = utcbcSubmatrixNonbinary k'
      (utcbcCycleEdge₀ f k' r fun p ↦ (δ p : F)) (utcbcCycleEdge₁ g k' r fun p ↦ (δ p : F))
      (utcbcCycleEdge₂ g k' r fun p ↦ (δ p : F)) (utcbcCycleEdge₃ f k' r fun p ↦ (δ p : F)) := by
  simpa [matrixOfUnitsEdgeVec_def] using
    submatrix_matrixOfEdgeVec_protographPermArrayZ_utcbc f g k' r hcomm hdist fun p ↦ (δ p : F)
end T5Helpers
variable {m P : ℕ} [NeZero m] [NeZero P] {F : Type*} [Field F] (f g : ZMod m → Equiv.Perm (ZMod P))
  (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) (k : Fin 2) (r : ZMod P)
/-- **Theorem 5 (`\label{192838_2Jun25}`, Z-check / $H_\Delta$-cycle)**. -/
theorem cycleSubcode_utcbc_eq_span_rowX [CharP F 2] (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute
      (f (ℓ - (k.val : ZMod m))) (g ((j.val : ZMod m) - ℓ))) (hdist : HasDistinctUTCBCRows f g
    (k.val : ZMod m)) (horth : (colRestrictMatrix (Set.range (utcbcColEmbedX f g (k.val : ZMod m)
      r)) (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)).mulVec (colRestrictVec (Set.range
      (utcbcColEmbedX f g (k.val : ZMod m) r)) (fun q ↦ matrixOfUnitsEdgeVec (protographPermArrayX
      2 f g) γ (k, r) q)) = 0) :
    let k' := (k.val : ZMod m)
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    let h_X : (ZMod m ⊕ ZMod m) × ZMod P → F := fun q ↦ H_Γ (k, r) q
    let K := Set.range (utcbcColEmbedX f g k' r)
    (∀ q, q ∉ K → h_X q = 0) ∧ h_X ≠ 0 ∧ cycleSubcode K H_Δ = Submodule.span F {h_X} ∧
      Module.finrank F (cycleSubcode K H_Δ) = 1 ∧
      cycleSubcode K H_Δ ≤ H_Γ.checkedBy.euclideanDual ∧ cycleSubcode K H_Δ ≤ H_Δ.checkedBy := by
  intro k' H_Γ H_Δ h_X K; obtain ⟨hsupp, hne⟩ := hX_supp_and_ne_zero f g γ k r
  let rE := utcbcRowSumEmbedZ f g k' r hdist; let cE := utcbcColEmbedX f g k' r
  have hS := utcbcZ_submatrix_eq f g δ k' r hcomm hdist; have hmem := mem_cycleSubcode_iff.2
    ⟨hsupp, colRestrictVec_eq_self K h_X hsupp ▸ mulVec_colRestrictMatrix_colRestrictVec K H_Δ
      h_X ▸ horth⟩; let e := cycleSubcodeSubmatrixKerEquiv H_Δ rE cE
    (activeCheck_mem_utcbcRowSumEmbedZ f g k' r hcomm hdist δ)
  have hker : LinearMap.ker (mulVecLin (H_Δ.submatrix rE cE)) = Submodule.span F {h_X ∘ cE} :=
    hS ▸ ker_utcbcSubmatrixNonbinary_eq_span_of_mem_ne_zero k' _ _ _ _ (fun _ ↦ by
      simp [utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply,
        utcbcCycleEdge₃_apply]) (by rw [← hS]; exact (e ⟨h_X, hmem⟩).2) fun h0 ↦ hne
      (funext fun q ↦ if hq : q ∈ K then hq.elim fun v hv ↦ hv ▸ congrFun h0 v else hsupp q hq)
  have hspan : cycleSubcode K H_Δ = Submodule.span F {h_X} := le_antisymm (fun η hη ↦
    (Submodule.mem_span_singleton.1 ((SetLike.ext_iff.1 hker _).1 (e ⟨η, hη⟩).2)).elim fun c
      hc ↦ Submodule.mem_span_singleton.2 ⟨c, (congrArg Subtype.val (e.injective ((Subtype.ext
        (by simpa [e] using hc.symm) : e ⟨η, hη⟩ = c • e ⟨h_X, hmem⟩).trans (map_smul e c
        ⟨h_X, hmem⟩).symm))).symm⟩) (Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem))
  exact ⟨hsupp, hne, hspan, by rw [hspan, finrank_span_singleton hne], by
    rw [hspan, Submodule.span_le, Set.singleton_subset_iff, checkedBy_eq_euclideanDual_generatedBy,
      Submodule.euclideanDual_euclideanDual]; exact row_mem_generatedBy H_Γ (k, r),
    cycleSubcode_le_checkedBy K H_Δ⟩
/-- **Theorem 5 (`\label{192838_2Jun25}`, X-check / $H_\Gamma$-cycle)** via `(g*, f*)`. -/
theorem cycleSubcode_utcbc_eq_span_rowZ [CharP F 2] (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute
      (g ((k.val : ZMod m) - ℓ)) (f (ℓ - (j.val : ZMod m)))) (hdist : HasDistinctUTCBCRowsZ f g
    (k.val : ZMod m)) (horth : (colRestrictMatrix (Set.range (utcbcColEmbedX (dualPermSeq g)
      (dualPermSeq f) (k.val : ZMod m) r)) (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g)
      γ)).mulVec (colRestrictVec (Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f)
      (k.val : ZMod m) r)) (fun q ↦ matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ (k, r)
      q)) = 0) :
    let k' := (k.val : ZMod m)
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    let h_Z : (ZMod m ⊕ ZMod m) × ZMod P → F := fun q ↦ H_Δ (k, r) q
    let K_X := Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k' r)
    (∀ q, q ∉ K_X → h_Z q = 0) ∧ h_Z ≠ 0 ∧ cycleSubcode K_X H_Γ = Submodule.span F {h_Z} ∧
      Module.finrank F (cycleSubcode K_X H_Γ) = 1 ∧ cycleSubcode K_X H_Γ ≤
      H_Δ.checkedBy.euclideanDual ∧ cycleSubcode K_X H_Γ ≤ H_Γ.checkedBy := by
  have hX := protographPermArrayX_eq_Z_dual f g
  have hZ := protographPermArrayZ_eq_protographPermArrayX_dualPermSeq 2 f g
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cycleSubcode_utcbc_eq_span_rowX (dualPermSeq g)
    (dualPermSeq f) δ γ k r (dualPerm_commute hcomm) ((hasDistinctUTCBCRowsZ_iff f g _).1 hdist)
    (by simpa only [← hX, ← hZ] using horth); dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  rw [← hZ] at h1 h2 h3 h5; rw [← hX] at h3 h4 h5 h6; exact ⟨h1, h2, h3, h4, h5, h6⟩
/-- Theorem 5 directly from `IsOrthogonalProtographPair 2`, girth $\ge 4m$, `H_Γ * H_Δᵀ = 0`. -/
theorem cycleSubcode_utcbc_eq_span_of_orthogonal [CharP F 2] (hm : 2 ≤ m) (horth :
    IsOrthogonalProtographPair 2 f g) (hgirthX : (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray
    (protographPermArrayX 2 f g))).egirth) (hgirthZ : (4 * m : ℕ∞) ≤ (tannerGraph (expandPermArray
    (protographPermArrayZ 2 f g))).egirth) (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    * (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0) :
    let k' := (k.val : ZMod m)
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    let h_X : (ZMod m ⊕ ZMod m) × ZMod P → F := fun q ↦ H_Γ (k, r) q
    let h_Z : (ZMod m ⊕ ZMod m) × ZMod P → F := fun q ↦ H_Δ (k, r) q
    let K := Set.range (utcbcColEmbedX f g k' r)
    let K_X := Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k' r)
    (cycleSubcode K H_Δ = Submodule.span F {h_X} ∧ Module.finrank F (cycleSubcode K H_Δ) = 1 ∧
      cycleSubcode K H_Δ ≤ H_Γ.checkedBy.euclideanDual ∧ cycleSubcode K H_Δ ≤ H_Δ.checkedBy) ∧
    (cycleSubcode K_X H_Γ = Submodule.span F {h_Z} ∧ Module.finrank F (cycleSubcode K_X H_Γ) = 1 ∧
      cycleSubcode K_X H_Γ ≤ H_Δ.checkedBy.euclideanDual ∧
        cycleSubcode K_X H_Γ ≤ H_Γ.checkedBy) := by
  intro k' H_Γ H_Δ h_X h_Z K K_X; have hcZ (j : Fin 2) (ℓ : ZMod m) : Commute (f (ℓ - k'))
    (g ((j.val : ZMod m) - ℓ)) := (isOrthogonalProtographPair_iff 2 g f).1 horth.symm ℓ k j
  have hcX (j : Fin 2) (ℓ : ZMod m) : Commute (g (k' - ℓ)) (f (ℓ - (j.val : ZMod m))) := by
    convert (isOrthogonalProtographPair_iff 2 f g).1 horth (k' + (j.val : ZMod m) - ℓ) j k
      using 2 <;> [ring; (dsimp [k']; ring)]
  refine ⟨(cycleSubcode_utcbc_eq_span_rowX f g γ δ k r hcZ (hasDistinctUTCBCRows_of_egirth_ge hm f
    g k' (fun ℓ ↦ ⟨(by convert hcZ 0 (ℓ + k') using 2 <;> [ring; (simp; ring)]),
      (by convert hcZ 1 (ℓ + k') using 2 <;> [ring; (simp; ring)])⟩) hgirthZ) ?_).2.2,
    (cycleSubcode_utcbc_eq_span_rowZ f g γ δ k r hcX (hasDistinctUTCBCRowsZ_of_egirth_ge hm f g k'
    (fun ℓ ↦ ⟨(by simpa using (hcX 0 ℓ).symm),
      (by simpa [sub_sub, add_comm 1 ℓ] using (hcX 1 (ℓ + 1)).symm)⟩) hgirthX) ?_).2.2⟩
  · rw [mulVec_colRestrictMatrix_colRestrictVec, colRestrictVec_eq_self K h_X (hX_supp_and_ne_zero f
      g γ k r).1]; ext p; simpa [H_Γ, H_Δ, h_X, Matrix.mul_apply, mulVec, dotProduct, mul_comm]
      using congr_fun (congr_fun hH (k, r)) p
  · rw [mulVec_colRestrictMatrix_colRestrictVec, colRestrictVec_eq_self K_X h_Z (by
      simpa only [← protographPermArrayZ_eq_protographPermArrayX_dualPermSeq 2 f g] using
        (hX_supp_and_ne_zero (dualPermSeq g) (dualPermSeq f) δ k r).1)]; ext p
    simpa [H_Γ, H_Δ, h_Z, Matrix.mul_apply, mulVec, dotProduct] using congr_fun (congr_fun hH p)
      (k, r)
section Companion
variable [CharP F 2] [Algebra (ZMod 2) F] (pb : PowerBasis (ZMod 2) F)
theorem expandVecV_mem_euclideanDual_of_mem_cycleSubcode_utcbc (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (g ((k.val : ZMod m) - ℓ)) (f (ℓ - (j.val : ZMod m)))) (hdist :
    HasDistinctUTCBCRowsZ f g (k.val : ZMod m)) (horth : (colRestrictMatrix (Set.range
      (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) (k.val : ZMod m) r)) (matrixOfUnitsEdgeVec
      (protographPermArrayX 2 f g) γ)).mulVec (colRestrictVec (Set.range (utcbcColEmbedX
      (dualPermSeq g) (dualPermSeq f) (k.val : ZMod m) r)) (fun q ↦ matrixOfUnitsEdgeVec
      (protographPermArrayZ 2 f g) δ (k, r) q)) = 0) {η : (ZMod m ⊕ ZMod m) × ZMod P → F} (hη :
    η ∈ cycleSubcode (Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) (k.val : ZMod m) r))
      (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)) : expandVecV pb _ η ∈
    (expandCompanionZ pb (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g)
      δ)).checkedBy.euclideanDual := (mem_euclideanDual_checkedBy_expandCompanionZ_iff pb _ η).2
  ((cycleSubcode_utcbc_eq_span_rowZ f g γ δ k r hcomm hdist horth).2.2.2.2.1 hη)
theorem expandVecW_mem_euclideanDual_of_mem_cycleSubcode_utcbc (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (f (ℓ - (k.val : ZMod m))) (g ((j.val : ZMod m) - ℓ))) (hdist :
    HasDistinctUTCBCRows f g (k.val : ZMod m)) (horth : (colRestrictMatrix (Set.range
      (utcbcColEmbedX f g (k.val : ZMod m) r)) (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g)
      δ)).mulVec (colRestrictVec (Set.range (utcbcColEmbedX f g (k.val : ZMod m) r)) (fun q ↦
      matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ (k, r) q)) = 0) {η : (ZMod m ⊕ ZMod m)
      × ZMod P → F} (hη : η ∈ cycleSubcode (Set.range (utcbcColEmbedX f g (k.val : ZMod m) r))
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)) : expandVecW pb _ η ∈
    (expandCompanionX pb (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g)
      γ)).checkedBy.euclideanDual := (mem_euclideanDual_checkedBy_expandCompanionX_iff pb _ η).2
  ((cycleSubcode_utcbc_eq_span_rowX f g γ δ k r hcomm hdist horth).2.2.2.2.1 hη)
end Companion
end Theorem5
/-! ### 2. Concrete Blue and Red $\mathbb{F}_{256}$ Examples and Discussion 1 -/
private lemma gf256_charP : CharP (AdjoinRoot gf256PrimitivePoly) 2 := (RingHom.charP_iff_charP
  (algebraMap (ZMod 2) (AdjoinRoot gf256PrimitivePoly)) 2).1 (ZMod.charP 2)
private lemma gf256_gen_pow_eq {a b : ℕ} (h : a % 255 = b % 255) : gf256.gen ^ a = gf256.gen ^ b :=
  have hp (n) : gf256.gen ^ n = gf256.gen ^ (n % 255) := by conv_lhs => rw [← Nat.div_add_mod n 255,
    pow_add, pow_mul, gf256_gen_pow_255, one_pow, one_mul]
  by rw [hp a, hp b, h]
private lemma gf256_pow_add_zero {a b : ℕ} (h : a % 255 = b % 255) : gf256.gen ^ a +
    gf256.gen ^ b = 0 := by have := gf256_charP; rw [gf256_gen_pow_eq h, CharTwo.add_self_eq_zero]
private lemma zmod3_simp : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 ∧ -(1 : ZMod 3)
    = 2 ∧ -(2 : ZMod 3) = 1 ∧ (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 ∧
    (1 : ZMod 3) - 0 = 1 ∧ (1 : ZMod 3) - 2 = 2 := by decide
private lemma zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
/-- Helper indexing three powers of `gf256.gen` over `ZMod 3`. -/
noncomputable def gf256Vec3 (a b c : ℕ) (i : ZMod 3) : AdjoinRoot gf256PrimitivePoly :=
  if i = 0 then gf256.gen ^ a else if i = 1 then gf256.gen ^ b else gf256.gen ^ c
theorem gf256Vec3_def (a b c : ℕ) (i : ZMod 3) : gf256Vec3 a b c i = if i = 0 then gf256.gen ^ a
    else if i = 1 then gf256.gen ^ b else gf256.gen ^ c := by rfl
@[simp, grind =] theorem gf256Vec3_apply (a b c : ℕ) (i : ZMod 3) : gf256Vec3 a b c i = if i = 0
    then gf256.gen ^ a else if i = 1 then gf256.gen ^ b else gf256.gen ^ c := by rfl
/-- Blue row vector $\underline{h}_{0,7}$ over $\mathbb{F}_{256}$ (`blue_row.tex`). -/
noncomputable def example5BlueRowVec : (ZMod 3 ⊕ ZMod 3) × ZMod 8 → AdjoinRoot gf256PrimitivePoly :=
  fun q ↦ if q = (Sum.inl 0, 0) then gf256.gen ^ 200 else if q = (Sum.inl 1, 4) then gf256.gen ^
    200 else if q = (Sum.inl 2, 1) then gf256.gen ^ 170 else if q = (Sum.inr 0, 0) then gf256.gen ^
    238 else if q = (Sum.inr 1, 2) then gf256.gen ^ 167 else if q = (Sum.inr 2, 0) then gf256.gen ^
    95 else 0
theorem example5BlueRowVec_def : example5BlueRowVec = fun q ↦ if q = (Sum.inl 0, 0) then gf256.gen ^
    200 else if q = (Sum.inl 1, 4) then gf256.gen ^ 200 else if q = (Sum.inl 2, 1) then gf256.gen ^
    170 else if q = (Sum.inr 0, 0) then gf256.gen ^ 238 else if q = (Sum.inr 1, 2) then gf256.gen ^
    167 else if q = (Sum.inr 2, 0) then gf256.gen ^ 95 else 0 := by rfl
@[simp, grind =] theorem example5BlueRowVec_apply (q : (ZMod 3 ⊕ ZMod 3) × ZMod 8) :
    example5BlueRowVec q = if q = (Sum.inl 0, 0) then gf256.gen ^ 200 else if q = (Sum.inl 1, 4)
      then gf256.gen ^ 200 else if q = (Sum.inl 2, 1) then gf256.gen ^ 170 else if q = (Sum.inr 0,
      0) then gf256.gen ^ 238 else if q = (Sum.inr 1, 2) then gf256.gen ^ 167 else if q = (Sum.inr
      2, 0) then gf256.gen ^ 95 else 0 := by rfl
theorem example5BlueRowVec_eq_zero_of_not_mem {q : (ZMod 3 ⊕ ZMod 3) × ZMod 8} (hq : q ∉ Set.range
    (utcbcColEmbedX example3F example3G 0 7)) : example5BlueRowVec q = 0 := by
  have cL (i : Fin 3) := (utcbcColEmbedX_inl example3F example3G 0 7 (i.val : ZMod 3)).trans
    (congrArg (Sum.inl (i.val : ZMod 3), ·) (congrFun example_utcbc_indices.1 i))
  have cR (i : Fin 3) := (utcbcColEmbedX_inr example3F example3G 0 7 (i.val : ZMod 3)).trans
    (congrArg (Sum.inr (i.val : ZMod 3), ·) (congrFun example_utcbc_indices.2.1 i))
  simp only [example5BlueRowVec_apply]; split_ifs with h0 h1 h2 h3 h4 h5 <;> [exact absurd ⟨_,
    (cL 0).trans h0.symm⟩ hq; exact absurd ⟨_, (cL 1).trans h1.symm⟩ hq; exact absurd ⟨_,
    (cL 2).trans h2.symm⟩ hq; exact absurd ⟨_, (cR 0).trans h3.symm⟩ hq; exact absurd ⟨_,
    (cR 1).trans h4.symm⟩ hq; exact absurd ⟨_, (cR 2).trans h5.symm⟩ hq; rfl]
theorem example5BlueRowVec_comp_utcbcColEmbedX_ne_zero : example5BlueRowVec ∘ utcbcColEmbedX
    example3F example3G 0 7 ≠ 0 := by
  intro h0; refine pow_ne_zero 200 gf256_gen_ne_zero ?_; have hL : utcbcColL example3F 0 7 0 = 0 :=
    by simpa using congrFun example_utcbc_indices.1 0
  simpa [-utcbcColL_apply, utcbcColEmbedX_inl, hL] using congrFun h0 (Sum.inl 0)
/-- Blue $6 \times 6$ $H_\Delta$-cycle submatrix (`blue_matrix.tex`, `main.tex:919–934, 1459`). -/
noncomputable def example5BlueSubmatrix : Matrix (ZMod 3 ⊕ ZMod 3) (ZMod 3 ⊕ ZMod 3) (AdjoinRoot
    gf256PrimitivePoly) := utcbcSubmatrixNonbinary 0 (gf256Vec3 0x3E 0x7C 0x12) (gf256Vec3 0x18
    0xE5 0x15) (gf256Vec3 0xF6 0x0E 0x90) (gf256Vec3 0x1D 0xC2 0x6F)
theorem example5BlueSubmatrix_def : example5BlueSubmatrix = utcbcSubmatrixNonbinary 0
    (gf256Vec3 0x3E 0x7C 0x12) (gf256Vec3 0x18 0xE5 0x15) (gf256Vec3 0xF6 0x0E 0x90)
    (gf256Vec3 0x1D 0xC2 0x6F) := by rfl
@[simp, grind =] theorem example5BlueSubmatrix_apply (u v : ZMod 3 ⊕ ZMod 3) :
    example5BlueSubmatrix u v = utcbcSubmatrixNonbinary 0 (gf256Vec3 0x3E 0x7C 0x12) (gf256Vec3 0x18
    0xE5 0x15) (gf256Vec3 0xF6 0x0E 0x90) (gf256Vec3 0x1D 0xC2 0x6F) u v := by rfl
theorem example5BlueSubmatrix_mulVec_eq_zero : example5BlueSubmatrix.mulVec
    (example5BlueRowVec ∘ utcbcColEmbedX example3F example3G 0 7) = 0 := by
  have hL := congrFun example_utcbc_indices.1; have hR := congrFun example_utcbc_indices.2.1
  have hc : example5BlueRowVec ∘ utcbcColEmbedX example3F example3G 0 7 = Sum.elim
      (gf256Vec3 200 200 170) (gf256Vec3 238 167 95) := by
    ext (i | i) <;> rcases zmod3_cases i with rfl | rfl | rfl <;> [have h := hL 0; have h := hL 1;
      have h := hL 2; have h := hR 0; have h := hR 1; have h := hR 2] <;> simp [-utcbcColL_apply,
      -utcbcColR_apply] at h <;> simp [-utcbcColL_apply, -utcbcColR_apply, utcbcColEmbedX_inl,
      utcbcColEmbedX_inr, h, zmod3_simp]
  rw [example5BlueSubmatrix_def, hc]; ext (i | i) <;> simp only [mulVec, dotProduct,
    Fintype.sum_sum_type, utcbcSubmatrixNonbinary_inl_inl, utcbcSubmatrixNonbinary_inl_inr,
    utcbcSubmatrixNonbinary_inr_inl, utcbcSubmatrixNonbinary_inr_inr, Sum.elim_inl, Sum.elim_inr,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] <;>
    [rw [Finset.sum_eq_single (-i) (fun _ _ h ↦ ite_eq_right (h ∘ eq_neg_of_add_eq_zero_right))
      (by simp), ite_eq_left (add_neg_cancel i)]; rw [Finset.sum_eq_single (1 - i) (fun _ _ h ↦
      ite_eq_right fun e ↦ h (by linear_combination e)) (by simp), ite_eq_left (by ring)]] <;>
    rcases zmod3_cases i with rfl | rfl | rfl <;> simp only [gf256Vec3_apply, neg_zero, zmod3_simp,
    ↓reduceIte, ← pow_add] <;> exact gf256_pow_add_zero (by decide)
private lemma det_utcbc_zmod3 {F : Type*} [CommRing F] [CharP F 2] (k : ZMod 3) (v0 v1 v2 v3 :
    ZMod 3 → F) : (utcbcSubmatrixNonbinary k v0 v1 v2 v3).det = v0 0 * v2 0 * (v0 1 * v2 1) *
    (v0 2 * v2 2) + v1 0 * v3 0 * (v1 1 * v3 1) * (v1 2 * v3 2) := by
  rw [det_utcbcSubmatrixNonbinary, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
  simp only [Finset.prod_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.prod_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    Finset.prod_singleton]; ring
theorem example5BlueSubmatrix_det_eq_zero : example5BlueSubmatrix.det = 0 := by
  have := gf256_charP; rw [example5BlueSubmatrix_def, det_utcbc_zmod3]; simp only
    [gf256Vec3_apply, ↓reduceIte, zmod3_simp, ← pow_add]; exact gf256_pow_add_zero (by decide)
theorem ker_example5BlueSubmatrix_eq_span_and_finrank : LinearMap.ker (mulVecLin
    example5BlueSubmatrix) = Submodule.span (AdjoinRoot gf256PrimitivePoly)
      {example5BlueRowVec ∘ utcbcColEmbedX example3F example3G 0 7} ∧ Module.finrank (AdjoinRoot
    gf256PrimitivePoly) (LinearMap.ker (mulVecLin example5BlueSubmatrix)) = 1 := by
  have := gf256_charP; have hk : LinearMap.ker (mulVecLin example5BlueSubmatrix) = Submodule.span _
      {example5BlueRowVec ∘ utcbcColEmbedX example3F example3G 0 7} := by
    rw [example5BlueSubmatrix_def]; exact ker_utcbcSubmatrixNonbinary_eq_span_of_mem_ne_zero 0 _ _
      _ _ (fun _ ↦ by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [gf256Vec3_apply] <;> split_ifs <;>
          exact pow_ne_zero _ gf256_gen_ne_zero) (LinearMap.mem_ker.2
        example5BlueSubmatrix_mulVec_eq_zero) example5BlueRowVec_comp_utcbcColEmbedX_ne_zero
  exact ⟨hk, by rw [hk, finrank_span_singleton example5BlueRowVec_comp_utcbcColEmbedX_ne_zero]⟩
/-- Red $6 \times 6$ $H_\Gamma$-cycle submatrix (`red_matrix.tex`, `main.tex:879–895, 1465`). -/
noncomputable def example5RedSubmatrix : Matrix (ZMod 3 ⊕ ZMod 3) (ZMod 3 ⊕ ZMod 3) (AdjoinRoot
    gf256PrimitivePoly) := utcbcSubmatrixNonbinary 2 (gf256Vec3 0x3F 0x4C 0xE1) (gf256Vec3 0xF1
    0x78 0x89) (gf256Vec3 0xD4 0x85 0x16) (gf256Vec3 0xF3 0xA4 0x8C)
theorem example5RedSubmatrix_def : example5RedSubmatrix = utcbcSubmatrixNonbinary 2 (gf256Vec3 0x3F
    0x4C 0xE1) (gf256Vec3 0xF1 0x78 0x89) (gf256Vec3 0xD4 0x85 0x16) (gf256Vec3 0xF3 0xA4 0x8C) :=
  by rfl
@[simp, grind =] theorem example5RedSubmatrix_apply (u v : ZMod 3 ⊕ ZMod 3) :
    example5RedSubmatrix u v = utcbcSubmatrixNonbinary 2 (gf256Vec3 0x3F 0x4C 0xE1) (gf256Vec3 0xF1
    0x78 0x89) (gf256Vec3 0xD4 0x85 0x16) (gf256Vec3 0xF3 0xA4 0x8C) u v := by rfl
theorem example5RedSubmatrix_det_eq : example5RedSubmatrix.det = gf256.gen ^ 221 + gf256.gen ^ 25 :=
  by have := gf256_charP; rw [example5RedSubmatrix_def, det_utcbc_zmod3]; simp only
       [gf256Vec3_apply, ↓reduceIte, zmod3_simp, ← pow_add]; exact congrArg₂ (· + ·)
       (gf256_gen_pow_eq (by decide)) (gf256_gen_pow_eq (by decide))
theorem example5RedSubmatrix_det_ne_zero_and_ker_eq_bot : example5RedSubmatrix.det ≠ 0 ∧
    LinearMap.ker (mulVecLin example5RedSubmatrix) = ⊥ := by
  have := gf256_charP; have hne : example5RedSubmatrix.det ≠ 0 := fun heq ↦ by
    rw [example5RedSubmatrix_det_eq, CharTwo.add_eq_zero] at heq
    have hl := congrArg (discreteLog isPrimitiveElement_gf256GenUnit)
      (Units.ext (by simpa using heq) : gf256GenUnit ^ 221 = gf256GenUnit ^ 25)
    rw [discreteLog_natPow, discreteLog_natPow, card_adjoinRoot_gf256PrimitivePoly] at hl
    exact absurd hl (by decide)
  refine ⟨hne, ?_⟩; rw [example5RedSubmatrix_def] at hne ⊢
  rwa [ker_utcbcSubmatrixNonbinary_eq_bot_iff, ← det_utcbcSubmatrixNonbinary]
section Discussion1
variable {m P : ℕ} [NeZero m] [NeZero P] {F : Type*} [Field F] [CharP F 2]
  (f g : ZMod m → Equiv.Perm (ZMod P))
private lemma finrank_one_of_utcbcSubmatrix_det_eq_zero (δ : UEdge m P F) (r : ZMod P) (hc : ∀ (j
    : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - 2)) (g ((j.val : ZMod m) - ℓ))) (hd :
    HasDistinctUTCBCRows f g 2) (hdet : ((matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g)
      δ).submatrix (utcbcRowSumEmbedZ f g 2 r hd) (utcbcColEmbedX f g 2 r)).det = 0) :
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    let K := Set.range (utcbcColEmbedX f g 2 r)
    Module.finrank F (cycleSubcode K H_Δ) = 1 ∧ ∃ ζ ∈ cycleSubcode K H_Δ, ζ ≠ 0 := by
  intro H_Δ K; have hS := utcbcZ_submatrix_eq f g δ 2 r hc hd
  have hf := (finrank_cycleSubcode_eq_finrank_ker_submatrix H_Δ _ _
    (activeCheck_mem_utcbcRowSumEmbedZ f g 2 r hc hd δ)).trans (hS ▸
    finrank_ker_utcbcSubmatrixNonbinary_of_det_eq_zero 2 _ _ _ _ (fun _ ↦ by
      simp [utcbcCycleEdge₀_apply, utcbcCycleEdge₁_apply, utcbcCycleEdge₂_apply,
        utcbcCycleEdge₃_apply]) (by rw [← det_utcbcSubmatrixNonbinary, ← hS]; exact hdet))
  exact ⟨hf, Submodule.exists_mem_ne_zero_of_ne_bot fun hb ↦ by rw [hb, finrank_bot] at hf; omega⟩
/-- **Discussion 1 (`main.tex:1467–1468`, $Z$-sector)**: det-0 $\underline{u}(2)$ bounds `d_Z`. -/
theorem utcbcTwo_det_eq_zero_cssDistZ_le [Algebra (ZMod 2) F] (pb : PowerBasis (ZMod 2) F)
    (H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) F) (δ : Fin 2 × ((ZMod m ⊕ ZMod m)
    × ZMod P) → Fˣ) (r : ZMod P) (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - 2)) (g
    ((j.val : ZMod m) - ℓ))) (hdist : HasDistinctUTCBCRows f g 2) (hdet : ((matrixOfUnitsEdgeVec
      (protographPermArrayZ 2 f g) δ).submatrix (utcbcRowSumEmbedZ f g 2 r hdist) (utcbcColEmbedX
      f g 2 r)).det = 0) : let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    let K := Set.range (utcbcColEmbedX f g 2 r); Module.finrank F (cycleSubcode K H_Δ) = 1 ∧ ∃ ζ ∈
      cycleSubcode K H_Δ, ζ ≠ 0 ∧ (ζ ∉ H_Γ.checkedBy.euclideanDual → cssDist (expandCompanionZ pb
      H_Δ).checkedBy (expandCompanionX pb H_Γ).checkedBy ≤ (hammingNorm (expandVecW pb _ ζ) : ℕ∞))
    := let ⟨hf, ζ, hm, hn⟩ := finrank_one_of_utcbcSubmatrix_det_eq_zero f g δ r hcomm hdist hdet
  ⟨hf, ζ, hm, hn, fun hnot ↦ cssDist_checkedBy_expandCompanionZ_le pb (cycleSubcode_le_checkedBy
    _ _ hm) hnot⟩
/-- **Discussion 1 (`main.tex:1467–1468`, $X$-sector)**: det-0 $\underline{u}(2)$ bounds `d_X`. -/
theorem utcbcTwo_det_eq_zero_cssDistX_le [Algebra (ZMod 2) F] (pb : PowerBasis (ZMod 2) F)
    (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) (H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕
    ZMod m) × ZMod P) F) (r : ZMod P) (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (g (2 - ℓ)) (f
    (ℓ - (j.val : ZMod m)))) (hdist : HasDistinctUTCBCRowsZ f g 2) (hdet : ((matrixOfUnitsEdgeVec
      (protographPermArrayX 2 f g) γ).submatrix (utcbcRowSumEmbedZ (dualPermSeq g) (dualPermSeq f) 2
      r ((hasDistinctUTCBCRowsZ_iff f g 2).1 hdist)) (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f)
      2 r)).det = 0) : let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let K_X := Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) 2 r); Module.finrank F
      (cycleSubcode K_X H_Γ) = 1 ∧ ∃ ξ ∈ cycleSubcode K_X H_Γ, ξ ≠ 0 ∧ (ξ ∉
      H_Δ.checkedBy.euclideanDual → cssDist (expandCompanionX pb H_Γ).checkedBy (expandCompanionZ pb
      H_Δ).checkedBy ≤ (hammingNorm (expandVecV pb _ ξ) : ℕ∞)) := by
  have hX := protographPermArrayX_eq_Z_dual f g; obtain ⟨hf, ξ, hm, hn⟩ :=
    finrank_one_of_utcbcSubmatrix_det_eq_zero (dualPermSeq g) (dualPermSeq f) γ r (dualPerm_commute
    hcomm) ((hasDistinctUTCBCRowsZ_iff f g 2).1 hdist) (by simpa only [← hX] using hdet)
  rw [← hX] at hf hm; exact ⟨hf, ξ, hm, hn, fun hnot ↦
    cssDist_checkedBy_expandCompanionX_le pb (cycleSubcode_le_checkedBy _ _ hm) hnot⟩
end Discussion1
/-! ### 3. Property 3 and Appendix E Congruence Equivalence -/
section Property3
variable {m P : ℕ} [NeZero m] [NeZero P] {F : Type*} [Field F] (f g : ZMod m → Equiv.Perm (ZMod P))
/-- Property 3 ($X$-sector, `main.tex:1495`): trivial $\underline{u}(2)$ cycle subcodes. -/
def HasFullRankUTCBCTwoX (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) : Prop := ∀ r : ZMod P,
  cycleSubcode (Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) 2 r))
    (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ) = ⊥
theorem hasFullRankUTCBCTwoX_def (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwoX f g γ = (∀ r : ZMod P, cycleSubcode (Set.range (utcbcColEmbedX
      (dualPermSeq g) (dualPermSeq f) 2 r)) (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
      = ⊥) := by rfl
@[simp, grind =] theorem hasFullRankUTCBCTwoX_iff (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwoX f g γ ↔ ∀ r : ZMod P, cycleSubcode (Set.range (utcbcColEmbedX
      (dualPermSeq g) (dualPermSeq f) 2 r)) (matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ)
      = ⊥ := by rfl
/-- Property 3 ($Z$-sector, `main.tex:1495`): trivial $\underline{u}(2)$ cycle subcodes. -/
def HasFullRankUTCBCTwoZ (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) : Prop := ∀ r : ZMod P,
  cycleSubcode (Set.range (utcbcColEmbedX f g 2 r)) (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f
    g) δ) = ⊥
theorem hasFullRankUTCBCTwoZ_def (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwoZ f g δ = (∀ r : ZMod P, cycleSubcode (Set.range (utcbcColEmbedX f g 2 r))
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) = ⊥) := by rfl
@[simp, grind =] theorem hasFullRankUTCBCTwoZ_iff (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwoZ f g δ ↔ ∀ r : ZMod P, cycleSubcode (Set.range (utcbcColEmbedX f g 2 r))
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ) = ⊥ := by rfl
/-- Combined Property 3 (`main.tex:1495`) for $H_\Gamma$ and $H_\Delta$. -/
def HasFullRankUTCBCTwo (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) : Prop :=
  HasFullRankUTCBCTwoX f g γ ∧ HasFullRankUTCBCTwoZ f g δ
theorem hasFullRankUTCBCTwo_def (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwo f g γ δ = (HasFullRankUTCBCTwoX f g γ ∧ HasFullRankUTCBCTwoZ f g δ) := by
  rfl
@[simp, grind =] theorem hasFullRankUTCBCTwo_iff (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwo f g γ δ ↔ HasFullRankUTCBCTwoX f g γ ∧ HasFullRankUTCBCTwoZ f g δ := by rfl
variable [Fintype F] [CharP F 2] {α : Fˣ} (hα : IsPrimitiveElement α)
/-- **Appendix E ($Z$, `\eqref{160950_1Jun25}`)**: `HasFullRankUTCBCTwoZ` iff `B₂ *ᵥ log δ ≠ 0`. -/
theorem hasFullRankUTCBCTwoZ_iff_congruenceMatrixB2_ne_zero (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (f (ℓ - 2)) (g ((j.val : ZMod m) - ℓ))) (hdist : HasDistinctUTCBCRows f g 2)
    (δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) : HasFullRankUTCBCTwoZ f g δ ↔ ∀ r : ZMod P,
      (congruenceMatrixB2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα δ) r ≠ 0 := by
  rw [hasFullRankUTCBCTwoZ_iff]; refine forall_congr' fun r ↦ ?_
  rw [cycleSubcode_eq_bot_iff_ker_submatrix_eq_bot _ _ _
      (activeCheck_mem_utcbcRowSumEmbedZ f g 2 r hcomm hdist δ),
    congruenceMatrixB2_mulVec_logEdgeVec_ne_zero_iff hα f g r hcomm hdist δ, utcbcZ_submatrix_eq f
    g δ 2 r hcomm hdist, ker_utcbcSubmatrixNonbinary_eq_bot_iff, ← det_utcbcSubmatrixNonbinary]
/-- **Appendix E ($X$, `\eqref{160947_1Jun25}`)**: `HasFullRankUTCBCTwoX` iff `A₂ *ᵥ log γ ≠ 0`. -/
theorem hasFullRankUTCBCTwoX_iff_congruenceMatrixA2_ne_zero (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (g (2 - ℓ)) (f (ℓ - (j.val : ZMod m)))) (hdist : HasDistinctUTCBCRowsZ f g 2)
    (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) : HasFullRankUTCBCTwoX f g γ ↔ ∀ r : ZMod P,
      (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα γ) r ≠ 0 := by
  have hres := hasFullRankUTCBCTwoZ_iff_congruenceMatrixB2_ne_zero (dualPermSeq g) (dualPermSeq f)
    hα (dualPerm_commute hcomm) ((hasDistinctUTCBCRowsZ_iff f g 2).1 hdist) γ
  rw [← congruenceMatrixA2_eq_B2_dualPermSeq] at hres
  simpa only [HasFullRankUTCBCTwoX, HasFullRankUTCBCTwoZ, protographPermArrayX_eq_Z_dual] using hres
/-- **Appendix E (`\eqref{160947_1Jun25}`, `\eqref{160950_1Jun25}`)**: combined Property 3. -/
theorem hasFullRankUTCBCTwo_iff_congruenceMatrix_ne_zero (hcommX : ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (g (2 - ℓ)) (f (ℓ - (j.val : ZMod m)))) (hcommZ : ∀ (j : Fin 2) (ℓ : ZMod m), Commute
      (f (ℓ - 2)) (g ((j.val : ZMod m) - ℓ))) (hdistX : HasDistinctUTCBCRowsZ f g 2)
    (hdistZ : HasDistinctUTCBCRows f g 2) (γ δ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    HasFullRankUTCBCTwo f g γ δ ↔ (∀ r : ZMod P, (congruenceMatrixA2 (ZMod (Fintype.card F - 1))
      f g).mulVec (logEdgeVec hα γ) r ≠ 0) ∧ (∀ r : ZMod P, (congruenceMatrixB2 (ZMod
      (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα δ) r ≠ 0) :=
  and_congr (hasFullRankUTCBCTwoX_iff_congruenceMatrixA2_ne_zero f g hα hcommX hdistX γ)
    (hasFullRankUTCBCTwoZ_iff_congruenceMatrixB2_ne_zero f g hα hcommZ hdistZ δ)
end Property3
/-! ### 4. Bound/Free Split `\eqref{005601_6Jun25}` and Algorithms 2–3 (`main.tex:1605–1678`) -/
section BoundFree
variable {ι β φ R : Type*} [Fintype φ] (e : ι ≃ β ⊕ φ) (G₀₁ : Matrix β φ R)
/-- Assembles full vector from free coordinates `v_f` and `G₀₁` (`\eqref{005601_6Jun25}`). -/
def boundFreeAssemble [NonUnitalNonAssocSemiring R] (v_f : φ → R) : ι → R :=
  Sum.elim (G₀₁.mulVec v_f) v_f ∘ e
theorem boundFreeAssemble_def [NonUnitalNonAssocSemiring R] (v_f : φ → R) : boundFreeAssemble e G₀₁
    v_f = Sum.elim (G₀₁.mulVec v_f) v_f ∘ e := by rfl
@[simp, grind =] theorem boundFreeAssemble_apply [NonUnitalNonAssocSemiring R] (v_f : φ → R)
    (j : ι) : boundFreeAssemble e G₀₁ v_f j = Sum.elim (G₀₁.mulVec v_f) v_f (e j) := by rfl
theorem mulVec_boundFreeAssemble {ρ : Type*} [Fintype ι] [Fintype β] [CommRing R] (A₀₁ : Matrix ρ
    ι R) (v_f : φ → R) : A₀₁.mulVec (boundFreeAssemble e G₀₁ v_f) = (A₀₁.submatrix id (e.symm ∘
    Sum.inl) * G₀₁ + A₀₁.submatrix id (e.symm ∘ Sum.inr)).mulVec v_f := by
  ext r; rw [add_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec, dotProduct,
    ← Equiv.sum_comp e.symm, Fintype.sum_sum_type]; simp [mulVec, dotProduct]
theorem boundFreeSplit_mulVec_eq_zero {ρ : Type*} [Fintype ι] [Fintype β] [CommRing R] (A₀₁ :
      Matrix ρ ι R) (hG : A₀₁.submatrix id (e.symm ∘ Sum.inl) * G₀₁ + A₀₁.submatrix id (e.symm ∘
      Sum.inr) = 0) (v_f : φ → R) : A₀₁.mulVec (boundFreeAssemble e G₀₁ v_f) = 0 := by
  rw [mulVec_boundFreeAssemble, hG, zero_mulVec]
end BoundFree
section ZeroCount
variable {ρ R : Type*} [Fintype ρ] [Zero R] [DecidableEq R] (v : ρ → R)
/-- Number of zero coordinates in `v : ρ → R`. -/
def zeroEntryCount : ℕ := (Finset.univ.filter fun r ↦ v r = 0).card
theorem zeroEntryCount_def : zeroEntryCount v = (Finset.univ.filter fun r ↦ v r = 0).card := by rfl
@[grind =] theorem zeroEntryCount_eq_zero_iff : zeroEntryCount v = 0 ↔ ∀ r, v r ≠ 0 := by
  simp [zeroEntryCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
end ZeroCount
section AlgHGamma
variable {ρ ι β φ R : Type*} [Fintype ρ] [Fintype ι] [Fintype φ] [Ring R] [DecidableEq R]
  (A₂ : Matrix ρ ι R) (e : ι ≃ β ⊕ φ) (G₀₁ : Matrix β φ R) (v_f v_f' : φ → R)
/-- One greedy perturbation step of Algorithm 2 (`\label{alg:HGamma}`, `main.tex:1630–1652`). -/
def algHGammaStep : φ → R := if zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f')) <
    zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f)) then v_f' else v_f
theorem algHGammaStep_def : algHGammaStep A₂ e G₀₁ v_f v_f' = if zeroEntryCount (A₂.mulVec
    (boundFreeAssemble e G₀₁ v_f')) < zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f))
    then v_f' else v_f := by rfl
@[simp, grind =] theorem algHGammaStep_apply (j : φ) : algHGammaStep A₂ e G₀₁ v_f v_f' j = (if
    zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f')) < zeroEntryCount (A₂.mulVec
      (boundFreeAssemble e G₀₁ v_f)) then v_f' else v_f) j := by rfl
theorem algHGammaStep_zeroEntryCount_le : zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁
    (algHGammaStep A₂ e G₀₁ v_f v_f'))) ≤ zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f))
  := by dsimp only [algHGammaStep]; split_ifs with h <;> [exact h.le; exact le_rfl]
theorem algHGammaStep_zeroEntryCount_lt (hlt : zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁
    v_f')) < zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f))) : algHGammaStep A₂ e G₀₁ v_f
    v_f' = v_f' ∧ zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ (algHGammaStep A₂ e G₀₁ v_f
      v_f'))) < zeroEntryCount (A₂.mulVec (boundFreeAssemble e G₀₁ v_f)) := by
  have h : algHGammaStep A₂ e G₀₁ v_f v_f' = v_f' := ite_eq_left hlt; exact ⟨h, by rwa [h]⟩
theorem algHGammaStep_mulVec_eq_zero {ρ₁ ρ₂ R' : Type*} [Fintype ρ₂] [Fintype β] [CommRing R']
    [DecidableEq R'] (A₀₁ : Matrix ρ₁ ι R') (A₂' : Matrix ρ₂ ι R') (G₀₁' : Matrix β φ R')
    (w w' : φ → R') (hG : A₀₁.submatrix id (e.symm ∘ Sum.inl) * G₀₁' + A₀₁.submatrix id
      (e.symm ∘ Sum.inr) = 0) : A₀₁.mulVec (boundFreeAssemble e G₀₁' (algHGammaStep A₂' e G₀₁'
      w w')) = 0 :=
  boundFreeSplit_mulVec_eq_zero e G₀₁' A₀₁ hG _
end AlgHGamma
section AlgHDelta
variable {ρ E F R : Type*} [Fintype ρ] [Fintype E] [Monoid F] [Ring R] [DecidableEq R]
  (A₂ B₂ : Matrix ρ E R) (logMap : Fˣ → R) (cur cand : (E → Fˣ) × (E → Fˣ))
/-- One greedy step of Algorithm 3 (`\label{alg:HDelta}`, `main.tex:1654–1678`). -/
def algHDeltaStep : (E → Fˣ) × (E → Fˣ) := if zeroEntryCount (A₂.mulVec (logMap ∘ cand.1)) = 0 ∧
    zeroEntryCount (B₂.mulVec (logMap ∘ cand.2)) < zeroEntryCount (B₂.mulVec (logMap ∘ cur.2))
  then cand else cur
theorem algHDeltaStep_def : algHDeltaStep A₂ B₂ logMap cur cand = if zeroEntryCount (A₂.mulVec
    (logMap ∘ cand.1)) = 0 ∧ zeroEntryCount (B₂.mulVec (logMap ∘ cand.2)) < zeroEntryCount
    (B₂.mulVec (logMap ∘ cur.2)) then cand else cur := by rfl
@[simp, grind =] theorem algHDeltaStep_apply : algHDeltaStep A₂ B₂ logMap cur cand = if
    zeroEntryCount (A₂.mulVec (logMap ∘ cand.1)) = 0 ∧ zeroEntryCount (B₂.mulVec (logMap ∘ cand.2))
    < zeroEntryCount (B₂.mulVec (logMap ∘ cur.2)) then cand else cur := by rfl
theorem algHDeltaStep_A2_ne_zero (hcur : ∀ r, A₂.mulVec (logMap ∘ cur.1) r ≠ 0) : ∀ r, A₂.mulVec
    (logMap ∘ (algHDeltaStep A₂ B₂ logMap cur cand).1) r ≠ 0 := by
  dsimp only [algHDeltaStep]; split_ifs with h <;> [exact (zeroEntryCount_eq_zero_iff _).1 h.1;
    exact hcur]
theorem algHDeltaStep_zeroEntryCount_le : zeroEntryCount (B₂.mulVec (logMap ∘ (algHDeltaStep A₂ B₂
    logMap cur cand).2)) ≤ zeroEntryCount (B₂.mulVec (logMap ∘ cur.2)) := by
  dsimp only [algHDeltaStep]; split_ifs with h <;> [exact h.2.le; exact le_rfl]
theorem algHDeltaStep_zeroEntryCount_lt (hcand1 : zeroEntryCount (A₂.mulVec (logMap ∘ cand.1)) = 0)
    (hlt : zeroEntryCount (B₂.mulVec (logMap ∘ cand.2)) < zeroEntryCount (B₂.mulVec (logMap ∘
      cur.2))) : algHDeltaStep A₂ B₂ logMap cur cand = cand ∧ zeroEntryCount (B₂.mulVec (logMap ∘
      (algHDeltaStep A₂ B₂ logMap cur cand).2)) < zeroEntryCount (B₂.mulVec (logMap ∘ cur.2)) := by
  simp [hcand1, hlt]
theorem algHDeltaStep_mul_transpose_eq_zero {M₁ M₂ N' F' : Type*} [Fintype N'] [Semiring F']
    (A₂' B₂' : Matrix ρ E R) (lm : F'ˣ → R) (H_Γ : (E → F'ˣ) → Matrix M₁ N' F')
    (H_Δ : (E → F'ˣ) → Matrix M₂ N' F') (c₁ c₂ : (E → F'ˣ) × (E → F'ˣ))
    (hcur : H_Γ c₁.1 * (H_Δ c₁.2)ᵀ = 0) (hcand : H_Γ c₂.1 * (H_Δ c₂.2)ᵀ = 0) :
    H_Γ (algHDeltaStep A₂' B₂' lm c₁ c₂).1 * (H_Δ (algHDeltaStep A₂' B₂' lm c₁ c₂).2)ᵀ = 0 := by
  dsimp only [algHDeltaStep]; split_ifs <;> assumption
end AlgHDelta
/-- Concrete Algorithm 2 instantiation of `algHGammaStep_mulVec_eq_zero` on `congruenceMatrixA01`
and `congruenceMatrixA2`. -/
theorem algHGammaStep_congruenceMatrixA01_mulVec_eq_zero {m P : ℕ} [NeZero m] [NeZero P]
    {R' β φ : Type*} [Fintype β] [Fintype φ] [CommRing R'] [DecidableEq R']
    (f g : ZMod m → Equiv.Perm (ZMod P)) (e : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) ≃ β ⊕ φ)
    (G₀₁ : Matrix β φ R') (w w' : φ → R')
    (hG : (congruenceMatrixA01 R' f g).submatrix id (e.symm ∘ Sum.inl) * G₀₁ +
      (congruenceMatrixA01 R' f g).submatrix id (e.symm ∘ Sum.inr) = 0) :
    (congruenceMatrixA01 R' f g).mulVec (boundFreeAssemble e G₀₁
      (algHGammaStep (congruenceMatrixA2 R' f g) e G₀₁ w w')) = 0 :=
  algHGammaStep_mulVec_eq_zero e (congruenceMatrixA01 R' f g) (congruenceMatrixA2 R' f g) G₀₁ w
    w' hG
section AlgSound
variable {m P : ℕ} [NeZero m] [NeZero P] {F : Type*} [Field F] [Fintype F] {α : Fˣ}
  (hα : IsPrimitiveElement α) (f g : ZMod m → Equiv.Perm (ZMod P))
theorem algHGammaStep_fullRankUTCBCTwoX [CharP F 2] (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute
      (g (2 - ℓ)) (f (ℓ - (j.val : ZMod m)))) (hdist : HasDistinctUTCBCRowsZ f g 2) {β φ : Type*}
    [Fintype φ] (e : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) ≃ β ⊕ φ) (G₀₁ : Matrix β φ (ZMod
      (Fintype.card F - 1))) (v_f : φ → ZMod (Fintype.card F - 1)) (γ : Fin 2 × ((ZMod m ⊕ ZMod m)
      × ZMod P) → Fˣ) (hγ : boundFreeAssemble e G₀₁ v_f = logEdgeVec hα γ) (hz : zeroEntryCount
      ((congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec (boundFreeAssemble e G₀₁ v_f))
      = 0) : HasFullRankUTCBCTwoX f g γ :=
  (hasFullRankUTCBCTwoX_iff_congruenceMatrixA2_ne_zero f g hα hcomm hdist γ).2
    ((zeroEntryCount_eq_zero_iff _).1 (hγ ▸ hz))
theorem algHDeltaStep_fullRankUTCBCTwo [CharP F 2] (hcommX : ∀ (j : Fin 2) (ℓ : ZMod m), Commute
      (g (2 - ℓ)) (f (ℓ - (j.val : ZMod m)))) (hcommZ : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ -
      2)) (g ((j.val : ZMod m) - ℓ))) (hdistX : HasDistinctUTCBCRowsZ f g 2)
    (hdistZ : HasDistinctUTCBCRows f g 2) {cur cand : (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) ×
      (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ)} (hcur : ∀ r, (congruenceMatrixA2 (ZMod
      (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα cur.1) r ≠ 0) (hz : zeroEntryCount
      ((congruenceMatrixB2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα (algHDeltaStep
      (congruenceMatrixA2 _ f g) (congruenceMatrixB2 _ f g) (discreteLog hα) cur cand).2)) = 0) :
    let out := algHDeltaStep (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g)
      (congruenceMatrixB2 (ZMod (Fintype.card F - 1)) f g) (discreteLog hα) cur cand
    HasFullRankUTCBCTwo f g out.1 out.2 := by
  have hlog (γ' : UEdge m P F) : logEdgeVec hα γ' = discreteLog hα ∘ γ' :=
    funext (logEdgeVec_apply hα γ')
  refine (hasFullRankUTCBCTwo_iff_congruenceMatrix_ne_zero f g hα hcommX hcommZ hdistX hdistZ _
    _).2 ⟨fun r ↦ ?_, (zeroEntryCount_eq_zero_iff _).1 hz⟩
  simpa only [hlog] using algHDeltaStep_A2_ne_zero (congruenceMatrixA2 _ f g) (congruenceMatrixB2
    _ f g) (discreteLog hα) cur cand (by simpa only [← hlog] using hcur) r
/-- Concrete Algorithm 3 instantiation of `algHDeltaStep_mul_transpose_eq_zero` on
`matrixOfUnitsEdgeVec`. -/
theorem algHDeltaStep_matrixOfUnitsEdgeVec_mul_transpose_eq_zero
    (cur cand : (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) ×
      (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ))
    (hcur : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) cur.1 *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) cur.2)ᵀ = 0)
    (hcand : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) cand.1 *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) cand.2)ᵀ = 0) :
    let out := algHDeltaStep (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g)
      (congruenceMatrixB2 (ZMod (Fintype.card F - 1)) f g) (discreteLog hα) cur cand
    matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) out.1 *
      (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) out.2)ᵀ = 0 :=
  algHDeltaStep_mul_transpose_eq_zero (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g)
    (congruenceMatrixB2 (ZMod (Fintype.card F - 1)) f g) (discreteLog hα)
    (matrixOfUnitsEdgeVec (F := F) (protographPermArrayX 2 f g))
    (matrixOfUnitsEdgeVec (F := F) (protographPermArrayZ 2 f g)) cur cand hcur hcand
/-- **Alg. 2 caption erratum (`main.tex:1630`)**: `A₂ *ᵥ log γ = 0` contradicts `∀ r, ≠ 0`. -/
theorem erratum_alg2_caption_false (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    ¬ ((congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα γ) = 0 ∧
      ∀ r : ZMod P, (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec
        (logEdgeVec hα γ) r ≠ 0) := fun ⟨h0, hne⟩ ↦ hne 0 (congrFun h0 0)
end AlgSound
/-! ### 5. Random-Label Full-Rank Probability and Erratum (`main.tex:1681–1682`; cf. `1619`) -/
section A2SliceCoord
variable {m P : ℕ} (g : ZMod m → Equiv.Perm (ZMod P))
/-- Slice coordinate `(0, (Sum.inl 0, g 2 r))` appearing exclusively in row `r` of `A₂`. -/
def a2SliceCoord (r : ZMod P) : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) := (0, (Sum.inl 0, g 2 r))
theorem a2SliceCoord_def (r : ZMod P) : a2SliceCoord g r = (0, (Sum.inl 0, g 2 r)) := by rfl
@[simp, grind =] theorem a2SliceCoord_apply (r : ZMod P) :
    a2SliceCoord g r = (0, (Sum.inl 0, g 2 r)) := by rfl
theorem a2SliceCoord_injective : Function.Injective (a2SliceCoord g) := fun _ _ h ↦
  (g 2).injective (Prod.mk.inj (Prod.mk.inj h).2).2
@[grind =] theorem mem_range_a2SliceCoord_iff (p : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P)) :
    p ∈ Set.range (a2SliceCoord g) ↔ p.1 = 0 ∧ p.2.1 = Sum.inl 0 :=
  ⟨fun ⟨r, hr⟩ ↦ by subst hr; exact ⟨rfl, rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(g 2)⁻¹ p.2.2, Prod.ext h1.symm (Prod.ext h2.symm (by simp))⟩⟩
theorem congruenceMatrixA2_a2SliceCoord {R : Type*} [Ring R] (f : ZMod m → Equiv.Perm (ZMod P))
    (r' r : ZMod P) :
    congruenceMatrixA2 R f g r' (a2SliceCoord g r) = if r' = r then -1 else 0 := by
  simp only [congruenceMatrixA2_apply, signedQuarterMatrix_apply, of_apply, protographRowVecZ_apply,
    protographRowZ_inl, a2SliceCoord_apply, zero_sub, neg_neg, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, ↓reduceIte]; by_cases hr : r' = r <;> simp [hr, eq_comm]
end A2SliceCoord
section A2Equiv
variable {m P : ℕ} [NeZero m] [NeZero P]
private lemma congruenceMatrixA2_mulVec_split {R : Type*} [CommRing R] (f g : ZMod m → Equiv.Perm
    (ZMod P)) (w : EIdx m P → R) (r : ZMod P) : (congruenceMatrixA2 R f g).mulVec w r =
    (congruenceMatrixA2 R f g).mulVec (fun p ↦ if p.1 = 0 ∧ p.2.1 = Sum.inl 0 then 0 else w p) r -
      w (a2SliceCoord g r) := by
  suffices h : (congruenceMatrixA2 R f g).mulVec (w - fun p ↦ if p.1 = 0 ∧ p.2.1 = Sum.inl 0
      then 0 else w p) r = -w (a2SliceCoord g r) by
    rw [mulVec_sub, Pi.sub_apply] at h; linear_combination h
  rw [mulVec, dotProduct, Fintype.sum_eq_single (a2SliceCoord g r) (fun p hp ↦ by
    by_cases h : p.1 = 0 ∧ p.2.1 = Sum.inl 0
    · obtain ⟨r', rfl⟩ := (mem_range_a2SliceCoord_iff g p).2 h; rw [congruenceMatrixA2_a2SliceCoord]
      rw [ite_eq_right_iff.2 fun (e : r = r') ↦ absurd (e ▸ rfl) hp, zero_mul]
    · simp [h])]; simp [a2SliceCoord_apply]
private def a2SliceBase {F : Type*} [Monoid F] (g : ZMod m → Equiv.Perm (ZMod P))
    (ψ : {p // p ∉ Set.range (a2SliceCoord g)} → Fˣ) (y : EIdx m P) : Fˣ :=
  if hy : y.1 = 0 ∧ y.2.1 = Sum.inl 0 then 1 else ψ ⟨y, mt (mem_range_a2SliceCoord_iff g y).1 hy⟩
private lemma congruenceMatrixA2_mulVec_a2SliceBase_mask {F : Type*} [Field F] [Fintype F]
    {α : Fˣ} (hα : IsPrimitiveElement α) (f g : ZMod m → Equiv.Perm (ZMod P)) (ψ : {p // p ∉
    Set.range (a2SliceCoord g)} → Fˣ) (γ : UEdge m P F) (heq : ∀ y, ¬(y.1 = 0 ∧ y.2.1 = Sum.inl
    0) → a2SliceBase g ψ y = γ y) (r : ZMod P) : (congruenceMatrixA2 (ZCard F) f g).mulVec
    (logEdgeVec hα (a2SliceBase g ψ)) r = (congruenceMatrixA2 (ZCard F) f g).mulVec (fun y ↦ if
      y.1 = 0 ∧ y.2.1 = Sum.inl 0 then 0 else logEdgeVec hα γ y) r := by
  have := neZero_card_sub_one F; rw [congruenceMatrixA2_mulVec_split f g _, logEdgeVec_apply,
    a2SliceBase, dite_eq_left ⟨rfl, rfl⟩, discreteLog_one, sub_zero]
  congr 2; ext y; split_ifs with hy <;> [rfl; simp [logEdgeVec_apply, heq y hy]]
variable {F : Type*} [Field F] [Fintype F] {α : Fˣ} (hα : IsPrimitiveElement α)
  (f g : ZMod m → Equiv.Perm (ZMod P))
/-- Affine bijection splitting `E → Fˣ` into `A₂ *ᵥ log γ` and off-slice labels. -/
noncomputable def a2SliceEquiv : (Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) ≃ (ZMod P → ZMod
    (Fintype.card F - 1)) × ({p // p ∉ Set.range (a2SliceCoord g)} → Fˣ) where
  toFun γ := ((congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα γ),
    fun p ↦ γ p.1)
  invFun p x := if hx : x.1 = 0 ∧ x.2.1 = Sum.inl 0 then α ^ ((congruenceMatrixA2 (ZMod
    (Fintype.card F - 1)) f g).mulVec (logEdgeVec hα (a2SliceBase g p.2)) ((g 2)⁻¹ x.2.2) -
    p.1 ((g 2)⁻¹ x.2.2)).val else p.2 ⟨x, mt (mem_range_a2SliceCoord_iff g x).1 hx⟩
  left_inv γ := by
    have := neZero_card_sub_one F; ext x; dsimp only; split_ifs with hx <;> [skip; rfl]
    rw [congruenceMatrixA2_mulVec_a2SliceBase_mask hα f g _ γ fun _ hy ↦ by simp [a2SliceBase,
      hy], congruenceMatrixA2_mulVec_split f g (logEdgeVec hα γ), sub_sub_cancel, show a2SliceCoord
      g ((g 2)⁻¹ x.2.2) = x by ext <;> simp [a2SliceCoord_apply, hx], logEdgeVec_apply,
      pow_val_discreteLog]
  right_inv p := by
    have := neZero_card_sub_one F; ext r <;> [skip; simp [mt (mem_range_a2SliceCoord_iff g r.1).2
      r.2]]; dsimp only; rw [congruenceMatrixA2_mulVec_split f g, ←
      congruenceMatrixA2_mulVec_a2SliceBase_mask hα f g p.2 _ (fun _ hy ↦ by simp [a2SliceBase,
        hy]), logEdgeVec_apply, dite_eq_left (by simp [a2SliceCoord_apply])]
    simp [discreteLog_natPow]
@[simp, grind =] theorem a2SliceEquiv_fst (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ) :
    (a2SliceEquiv hα f g γ).1 = (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f g).mulVec
      (logEdgeVec hα γ) := by rfl
@[simp, grind =] theorem a2SliceEquiv_snd (γ : Fin 2 × ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ)
    (p : {p // p ∉ Set.range (a2SliceCoord g)}) : (a2SliceEquiv hα f g γ).2 p = γ p.1 := by rfl
end A2Equiv
section ProbCard
variable {m P : ℕ} [NeZero m] [NeZero P] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {α : Fˣ} (hα : IsPrimitiveElement α) (f g : ZMod m → Equiv.Perm (ZMod P))
private def subProdEquiv {A B C : Type*} (e : A ≃ B × C) (p : B → Prop) : {a : A // p (e a).1} ≃
    {b : B // p b} × C := ⟨fun a ↦ (⟨(e a.1).1, a.2⟩, (e a.1).2), fun ⟨b, c⟩ ↦ ⟨e.symm (b.1, c),
  by simpa using b.2⟩, fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ by ext <;> simp⟩
private lemma nat_mul_div_mul_cast_rat {a b c : ℕ} (hb : b ≠ 0) : ((a * b : ℕ) : ℚ) / ((c * b : ℕ)
    : ℚ) = (a : ℚ) / (c : ℚ) := by push_cast; exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hb)
private lemma card_sub_two_div_card_sub_one_rat {q : ℕ} (hq : 1 < q) : ((q - 1 - 1 : ℕ) : ℚ) /
    ((q - 1 : ℕ) : ℚ) = 1 - 1 / ((q : ℚ) - 1) := by
  have h1 : (1 : ℚ) < q := Nat.one_lt_cast.2 hq; have : ((q : ℚ) - 1) ≠ 0 := sub_ne_zero.2 h1.ne'
  push_cast [Nat.cast_sub (by omega : 1 ≤ q - 1), Nat.cast_sub (by omega : 1 ≤ q)]; field_simp
private lemma a2Slice_prob_eq {β : Type*} [Fintype β] (p : (ZMod P → ZCard F) → Prop)
    [DecidablePred p] (hp : {v : ZMod P → ZCard F // p v} ≃ β) : ((Finset.univ.filter fun γ :
      UEdge m P F ↦ p ((congruenceMatrixA2 (ZCard F) f g).mulVec (logEdgeVec hα γ))).card : ℚ) /
      (Fintype.card (UEdge m P F) : ℚ) = (Fintype.card β : ℚ) / ((Fintype.card F - 1 : ℕ) ^ P :
      ℚ) := by classical
  let Ψ := {p // p ∉ Set.range (a2SliceCoord g)} → Fˣ; let e := a2SliceEquiv hα f g
  have := neZero_card_sub_one F; rw [show (Finset.univ.filter fun γ : UEdge m P F ↦ p
    ((congruenceMatrixA2 (ZCard F) f g).mulVec (logEdgeVec hα γ))).card = Fintype.card (β × Ψ)
    from (Fintype.card_subtype _).symm.trans (Fintype.card_congr ((subProdEquiv e p).trans
    (Equiv.prodCongr hp (Equiv.refl Ψ)))), Fintype.card_prod, Fintype.card_congr e]
  simp only [Ψ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← Nat.cast_pow
    (Fintype.card F - 1) P]; exact nat_mul_div_mul_cast_rat (by positivity)
theorem prob_congruenceMatrixA2_row_ne_zero (r : ZMod P) : ((Finset.univ.filter fun γ : Fin 2 ×
      ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ ↦ (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f
      g).mulVec (logEdgeVec hα γ) r ≠ 0).card : ℚ) / (Fintype.card (Fin 2 × ((ZMod m ⊕ ZMod m) ×
      ZMod P) → Fˣ) : ℚ) = 1 - 1 / ((Fintype.card F : ℚ) - 1) := by classical
  have := neZero_card_sub_one F; rw [a2Slice_prob_eq hα f g (fun v ↦ v r ≠ 0) (subProdEquiv
    (Equiv.piSplitAt r fun _ : ZMod P ↦ ZCard F) (· ≠ 0))]; simp only [Fintype.card_prod,
    Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq, Fintype.card_fun, ←
    Nat.cast_pow]; rw [show (Fintype.card F - 1 : ℕ) ^ P = (Fintype.card F - 1) * (Fintype.card
    F - 1) ^ (P - 1) by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos P)],
    nat_mul_div_mul_cast_rat (pow_ne_zero _ (by have := Fintype.one_lt_card (α := F); omega)),
    card_sub_two_div_card_sub_one_rat (Fintype.one_lt_card (α := F))]
theorem prob_congruenceMatrixA2_row_eq_zero (r : ZMod P) : ((Finset.univ.filter fun γ : Fin 2 ×
      ((ZMod m ⊕ ZMod m) × ZMod P) → Fˣ ↦ (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f
      g).mulVec (logEdgeVec hα γ) r = 0).card : ℚ) / (Fintype.card (Fin 2 × ((ZMod m ⊕ ZMod m) ×
      ZMod P) → Fˣ) : ℚ) = 1 / ((Fintype.card F : ℚ) - 1) := by classical
  let v := fun γ : UEdge m P F ↦ (congruenceMatrixA2 (ZCard F) f g).mulVec (logEdgeVec hα γ) r
  have : ((Finset.univ.filter fun γ ↦ v γ = 0).card : ℚ) / Fintype.card (UEdge m P F) +
      ((Finset.univ.filter fun γ ↦ v γ ≠ 0).card : ℚ) / Fintype.card (UEdge m P F) = 1 := by
    rw [← add_div, ← Nat.cast_add, (Finset.card_filter_add_card_filter_not _).trans
      Finset.card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_pos.ne')]
  linarith [prob_congruenceMatrixA2_row_ne_zero hα f g r]
theorem prob_congruenceMatrixA2_all_ne_zero : ((Finset.univ.filter fun γ : Fin 2 × ((ZMod m ⊕
      ZMod m) × ZMod P) → Fˣ ↦ ∀ r : ZMod P, (congruenceMatrixA2 (ZMod (Fintype.card F - 1)) f
      g).mulVec (logEdgeVec hα γ) r ≠ 0).card : ℚ) / (Fintype.card (Fin 2 × ((ZMod m ⊕ ZMod m) ×
      ZMod P) → Fˣ) : ℚ) = (1 - 1 / ((Fintype.card F : ℚ) - 1)) ^ P := by
  have := neZero_card_sub_one F; rw [a2Slice_prob_eq hα f g _ (Equiv.subtypePiEquivPi
    (p := fun _ x ↦ x ≠ 0)), Fintype.card_fun, Fintype.card_subtype_compl, ZMod.card, ZMod.card P,
    Fintype.card_subtype_eq, Nat.cast_pow, ← div_pow, card_sub_two_div_card_sub_one_rat
    (Fintype.one_lt_card (α := F))]
end ProbCard
/-- **Random-label probability erratum (`main.tex:1681–1682`; cf. `main.tex:1619`)**:
for `q > 2`, `1 ≤ P`, `(1 - 1/(q - 1))^P < (1 - 1/q)^P`. -/
theorem erratum_fullRankProb_lt {q : ℚ} (hq : 2 < q) {P : ℕ} (hP : 1 ≤ P) : 1 - (1 : ℚ) / (q - 1)
    < 1 - (1 : ℚ) / q ∧ (1 - (1 : ℚ) / (q - 1)) ^ P < (1 - (1 : ℚ) / q) ^ P :=
  have h1 : 1 - (1 : ℚ) / (q - 1) < 1 - (1 : ℚ) / q := sub_lt_sub_left
    (div_lt_div_of_pos_left zero_lt_one (by linarith) (sub_lt_self q zero_lt_one)) 1
  ⟨h1, pow_lt_pow_left₀ h1 (sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith))) (by omega)⟩
/-! ### 6. Section VII.C Distance Upper Bounds and Rank Dichotomy (`main.tex:2360–2406`) -/
section CSSDist
variable {M₁ M₂ N F : Type*} [Fintype N] [Field F] [Algebra (ZMod 2) F] (pb : PowerBasis (ZMod 2) F)
  (H_Γ : Matrix M₁ N F) (H_Δ : Matrix M₂ N F)
theorem cycleSubcode_cssDistX_le (K : Set N) {ξ : N → F} (hξ : ξ ∈ cycleSubcode K H_Γ) (hnot : ξ ∉
    H_Δ.checkedBy.euclideanDual) : cssDist (expandCompanionX pb H_Γ).checkedBy (expandCompanionZ pb
    H_Δ).checkedBy ≤ (hammingNorm (expandVecV pb N ξ) : ℕ∞) :=
  cssDist_checkedBy_expandCompanionX_le pb (cycleSubcode_le_checkedBy K H_Γ hξ) hnot
theorem cycleSubcode_cssDistZ_le (K : Set N) {ζ : N → F} (hζ : ζ ∈ cycleSubcode K H_Δ) (hnot : ζ ∉
    H_Γ.checkedBy.euclideanDual) : cssDist (expandCompanionZ pb H_Δ).checkedBy (expandCompanionX pb
    H_Γ).checkedBy ≤ (hammingNorm (expandVecW pb N ζ) : ℕ∞) :=
  cssDist_checkedBy_expandCompanionZ_le pb (cycleSubcode_le_checkedBy K H_Δ hζ) hnot
theorem cycleSubcode_sInf_cssDistX_le {ι : Type*} (Ks : ι → Set N) : cssDist (expandCompanionX pb
    H_Γ).checkedBy (expandCompanionZ pb H_Δ).checkedBy ≤ sInf ((fun ξ ↦ (hammingNorm (expandVecV pb
    N ξ) : ℕ∞)) '' {ξ | (∃ i, ξ ∈ cycleSubcode (Ks i) H_Γ) ∧ ξ ∉ H_Δ.checkedBy.euclideanDual}) :=
  le_sInf fun _ ⟨_, ⟨⟨i, hξ⟩, hnot⟩, h⟩ ↦ h ▸ cycleSubcode_cssDistX_le pb H_Γ H_Δ (Ks i) hξ hnot
theorem cycleSubcode_sInf_cssDistZ_le {ι : Type*} (Ks : ι → Set N) : cssDist (expandCompanionZ pb
    H_Δ).checkedBy (expandCompanionX pb H_Γ).checkedBy ≤ sInf ((fun ζ ↦ (hammingNorm (expandVecW pb
    N ζ) : ℕ∞)) '' {ζ | (∃ i, ζ ∈ cycleSubcode (Ks i) H_Δ) ∧ ζ ∉ H_Γ.checkedBy.euclideanDual}) :=
  le_sInf fun _ ⟨_, ⟨⟨i, hζ⟩, hnot⟩, h⟩ ↦ h ▸ cycleSubcode_cssDistZ_le pb H_Γ H_Δ (Ks i) hζ hnot
end CSSDist
/-- **Length-12 UTCBC non-contribution (`main.tex:2374–2378`)**. -/
theorem utcbc_length_twelve_cycleSubcode_le_dual {P : ℕ} [NeZero P] {F : Type*} [Field F]
    [CharP F 2] (f g : ZMod 3 → Equiv.Perm (ZMod P)) (γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) →
      Fˣ) (horth : IsOrthogonalProtographPair 2 f g) (hgirthX : 12 ≤ (tannerGraph (expandPermArray
      (protographPermArrayX 2 f g))).egirth) (hgirthZ : 12 ≤ (tannerGraph (expandPermArray
      (protographPermArrayZ 2 f g))).egirth) (hH : matrixOfUnitsEdgeVec (protographPermArrayX 2 f g)
      γ * (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0) (hfull : HasFullRankUTCBCTwo
      f g γ δ) (k : ZMod 3) (r : ZMod P) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    cycleSubcode (Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r)) H_Γ ≤
      H_Δ.checkedBy.euclideanDual ∧ cycleSubcode (Set.range (utcbcColEmbedX f g k r)) H_Δ ≤
      H_Γ.checkedBy.euclideanDual := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · exact (fun h ↦ ⟨h.2.2.2.1, h.1.2.2.1⟩) (cycleSubcode_utcbc_eq_span_of_orthogonal f g γ δ 0 r
      (by decide) horth (le_trans (by norm_num) hgirthX) (le_trans (by norm_num) hgirthZ) hH)
  · exact (fun h ↦ ⟨h.2.2.2.1, h.1.2.2.1⟩) (cycleSubcode_utcbc_eq_span_of_orthogonal f g γ δ 1 r
      (by decide) horth (le_trans (by norm_num) hgirthX) (le_trans (by norm_num) hgirthZ) hH)
  · exact ⟨hfull.1 r ▸ bot_le, hfull.2 r ▸ bot_le⟩
theorem utcbc_length_twelve_cycleSubcode_le_dual_of_apm {P : ℕ} [NeZero P] {F : Type*} [Field F]
    [CharP F 2] {f g : ZMod 3 → Equiv.Perm (ZMod P)} (hcrit : SatisfiesAPMCriteria (by decide) f g)
    (γ δ : Fin 2 × ((ZMod 3 ⊕ ZMod 3) × ZMod P) → Fˣ) (hH : matrixOfUnitsEdgeVec
      (protographPermArrayX 2 f g) γ * (matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ)ᵀ = 0)
    (hfull : HasFullRankUTCBCTwo f g γ δ) (k : ZMod 3) (r : ZMod P) :
    let H_Γ := matrixOfUnitsEdgeVec (protographPermArrayX 2 f g) γ
    let H_Δ := matrixOfUnitsEdgeVec (protographPermArrayZ 2 f g) δ
    cycleSubcode (Set.range (utcbcColEmbedX (dualPermSeq g) (dualPermSeq f) k r)) H_Γ ≤
      H_Δ.checkedBy.euclideanDual ∧ cycleSubcode (Set.range (utcbcColEmbedX f g k r)) H_Δ ≤
      H_Γ.checkedBy.euclideanDual :=
  let h := hcrit.egirth_eq_twelve_and_distinctRows; utcbc_length_twelve_cycleSubcode_le_dual f g γ δ
    hcrit.orthogonal h.1.symm.le h.2.1.symm.le hH hfull k r
/-- **$M$-vs-$(M-1)$ rank dichotomy (`main.tex:2382–2385`)**. -/
theorem squareMatrix_rank_dichotomy {κ F : Type*} [Fintype κ] [Field F] [Fintype F]
    (S : Matrix κ κ F) (hrank : Fintype.card κ - 1 ≤ S.rank) : (S.rank = Fintype.card κ ∨ S.rank =
      Fintype.card κ - 1) ∧ (S.rank = Fintype.card κ → LinearMap.ker S.mulVecLin = ⊥) ∧ (1 ≤
      Fintype.card κ → S.rank = Fintype.card κ - 1 → Module.finrank F (LinearMap.ker S.mulVecLin) =
      1 ∧ Nat.card {x : κ → F // x ∈ LinearMap.ker S.mulVecLin ∧ x ≠ 0} = Fintype.card F - 1 ∧
      ∀ [Fintype {x : κ → F // x ∈ LinearMap.ker S.mulVecLin ∧ x ≠ 0}], Fintype.card {x : κ → F // x
        ∈ LinearMap.ker S.mulVecLin ∧ x ≠ 0} = Fintype.card F - 1) := by classical
  have hle := rank_le_card_width S; have hfin : Module.finrank F (LinearMap.ker S.mulVecLin) =
    Fintype.card κ - S.rank := by rw [← checkedBy_def, finrank_checkedBy]
  refine ⟨by omega, fun hfull ↦ Submodule.finrank_eq_zero.1 (by omega), fun hM hdef ↦ ?_⟩
  have hfin1 : Module.finrank F (LinearMap.ker S.mulVecLin) = 1 := by omega
  let e : LinearMap.ker S.mulVecLin ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by simp [hfin1])
  have hnat := (Nat.card_congr (⟨fun x ↦ Units.mk0 (e ⟨x.1, x.2.1⟩) (mt (congrArg Subtype.val ∘
    e.map_eq_zero_iff.1) x.2.2), fun u ↦ ⟨(e.symm u.1).1, (e.symm u.1).2, fun h0 ↦ u.ne_zero
    (e.symm.map_eq_zero_iff.1 (Subtype.ext h0))⟩, fun x ↦ Subtype.ext (by simp), fun u ↦
    Units.ext (by simp)⟩ : {x : κ → F // x ∈ LinearMap.ker S.mulVecLin ∧ x ≠ 0} ≃ Fˣ)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_units F))
  exact ⟨hfin1, hnat, fun [_] ↦ (Nat.card_eq_fintype_card).symm.trans hnat⟩
/-- **Section VII.C rank-vs-determinant erratum (`main.tex:2382–2385, 2390`)**:
over characteristic `2`, `(6 : F) = 0`, `(5 : F) = 1`, and `S.det = 0 ↔ S.rank < |κ|`. -/
theorem erratum_rank_vs_det_char_two {κ F : Type*} [Fintype κ] [DecidableEq κ] [Field F] [CharP
    F 2] (S : Matrix κ κ F) : ((6 : ℕ) : F) = 0 ∧ ((6 - 1 : ℕ) : F) = 1 ∧ (S.det = 0 ↔ S.rank <
    Fintype.card κ) := by
  refine ⟨(CharP.cast_eq_zero_iff F 2 6).2 (by decide),
    (by rw [show ((6 - 1 : ℕ) : F) = 2 * 2 + 1 by norm_num, CharTwo.two_eq_zero]; ring),
    ⟨fun hdet ↦ ?_, fun hlt ↦ by_contra fun hne ↦ by have := rank_of_det_ne_zero hne; omega⟩⟩
  obtain ⟨v, hv0, hvm⟩ := exists_mulVec_eq_zero_iff.2 hdet; have hf := (Module.finrank_pos_iff
    (R := F)).2 (Submodule.nontrivial_iff_ne_bot.2 fun (hb : LinearMap.ker S.mulVecLin = ⊥) ↦ hv0
    ((Submodule.mem_bot F).1 (hb ▸ LinearMap.mem_ker.2 hvm)))
  rw [← checkedBy_def, finrank_checkedBy] at hf; omega
end Papers.arxiv_2506_15636
end
