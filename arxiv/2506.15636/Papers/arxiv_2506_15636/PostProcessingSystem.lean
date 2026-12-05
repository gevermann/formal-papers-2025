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

public import Papers.arxiv_2506_15636.CycleSetEstimation
public import Papers.arxiv_2506_15636.CycleSubcode

/-!
# Post-Processing Column-Partition Linear System and Active-Check Counting

Formalizes the column-partition linear system `\eqref{201851_26May25}`–`\eqref{222023_26May25}`,
`postProcessRecon`, active check rows `activeCycleRows`, and the active-check counting bound
`|I(C)| ≤ |K(C)| ≤ uL` (`main.tex:2215–2244`).
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

private lemma pi_add_eq_sub_symm {ι F : Type*} [Ring F] [CharP F 2] (a b : ι → F) :
    a + b = b - a := by
  ext q; rw [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

/-! ### 1. Column-Partition System and Active-Check Row Counting (`main.tex:2215–2244`) -/

section PartitionSystem
variable {M N Fq : Type*}

section AddCompl
variable (K : Set N) [DecidablePred (· ∈ K)]

/-- Combines solved coordinates inside `K` with `ξ_hat` outside `K` (`main.tex:2232`). -/
def postProcessRecon (ξ_sol ξ_hat : N → Fq) : N → Fq :=
  fun q ↦ if q ∈ K then ξ_sol q else ξ_hat q

theorem postProcessRecon_def (ξ_sol ξ_hat : N → Fq) :
    postProcessRecon K ξ_sol ξ_hat = fun q ↦ if q ∈ K then ξ_sol q else ξ_hat q := by rfl

@[simp, grind =] theorem postProcessRecon_apply (ξ_sol ξ_hat : N → Fq) (q : N) :
    postProcessRecon K ξ_sol ξ_hat q = if q ∈ K then ξ_sol q else ξ_hat q := by rfl

theorem postProcessRecon_eq_of_notMem (ξ_sol ξ_hat : N → Fq) {q : N} (hq : q ∉ K) :
    postProcessRecon K ξ_sol ξ_hat q = ξ_hat q := by simp [hq]

section ComplInst
variable [DecidablePred (· ∈ Kᶜ)]

/-- Vector decomposition $\underline{\xi}_K + \underline{\xi}_{\bar{K}} = \underline{\xi}$. -/
theorem colRestrictVec_add_compl [AddCommMonoid Fq] (ξ : N → Fq) :
    colRestrictVec K ξ + colRestrictVec Kᶜ ξ = ξ := by
  ext q; by_cases hq : q ∈ K <;> simp [hq]

/-- Matrix decomposition $H_K + H_{\bar{K}} = H$. -/
theorem colRestrictMatrix_add_compl [AddCommMonoid Fq] (H : Matrix M N Fq) :
    colRestrictMatrix K H + colRestrictMatrix Kᶜ H = H := by
  ext i q; by_cases hq : q ∈ K <;> simp [hq]

/-- Split syndrome identity `\eqref{201851_26May25}`:
`H *ᵥ ξ = H_K *ᵥ ξ_K + H_{\bar K} *ᵥ ξ_{\bar K}`. -/
theorem mulVec_colRestrict_add_compl [Fintype N] [Semiring Fq] (H : Matrix M N Fq) (ξ : N → Fq) :
    H.mulVec ξ = (colRestrictMatrix K H).mulVec (colRestrictVec K ξ) +
      (colRestrictMatrix Kᶜ H).mulVec (colRestrictVec Kᶜ ξ) := by
  rw [mulVec_colRestrictMatrix_colRestrictVec, mulVec_colRestrictMatrix_colRestrictVec,
    ← mulVec_add, colRestrictVec_add_compl]

theorem postProcessRecon_eq_colRestrictVec_add [AddCommMonoid Fq] (ξ_sol ξ_hat : N → Fq) :
    postProcessRecon K ξ_sol ξ_hat = colRestrictVec K ξ_sol + colRestrictVec Kᶜ ξ_hat := by
  ext q; by_cases hq : q ∈ K <;> simp [hq]

/-- Under trapping (`∀ q ∉ K, ξ_hat q = ξ q`) and `σ = H_Δ *ᵥ ξ`, `\eqref{222023_26May25}`
always admits the solution `ξ_K := colRestrictVec K ξ` (`main.tex:2227–2243`). -/
theorem exists_trapped_linearSystem_sol [Fintype N] [Semiring Fq] (H_Δ : Matrix M N Fq)
    {σ : M → Fq} {ξ ξ_hat : N → Fq} (hσ : σ = H_Δ.mulVec ξ) (hout : ∀ q, q ∉ K → ξ_hat q = ξ q) :
    ∃ ξ_K : N → Fq, σ = (colRestrictMatrix K H_Δ).mulVec (colRestrictVec K ξ_K) +
      (colRestrictMatrix Kᶜ H_Δ).mulVec (colRestrictVec Kᶜ ξ_hat) := by
  refine ⟨colRestrictVec K ξ, ?_⟩
  have hc : colRestrictVec Kᶜ ξ_hat = colRestrictVec Kᶜ ξ := by
    ext q; by_cases hq : q ∈ K <;> simp [hq, hout q]
  rw [colRestrictVec_idem, hc, ← mulVec_colRestrict_add_compl K H_Δ ξ, hσ]

/-- Soundness of solving `\eqref{222023_26May25}`: any solution `ξ_K` produces `ξ_recon` satisfying
`H_Δ *ᵥ ξ_recon = σ`, and under trapping `ξ_recon - ξ ∈ cycleSubcode K H_Δ`. -/
theorem postProcessRecon_mulVec_and_sub_mem_cycleSubcode [Fintype N] [CommRing Fq]
    (H_Δ : Matrix M N Fq) {σ : M → Fq} {ξ ξ_hat ξ_K : N → Fq} (hσ : σ = H_Δ.mulVec ξ)
    (hout : ∀ q, q ∉ K → ξ_hat q = ξ q)
    (hsol : σ = (colRestrictMatrix K H_Δ).mulVec (colRestrictVec K ξ_K) +
      (colRestrictMatrix Kᶜ H_Δ).mulVec (colRestrictVec Kᶜ ξ_hat)) :
    let ξ_recon := postProcessRecon K ξ_K ξ_hat
    H_Δ.mulVec ξ_recon = σ ∧ ξ_recon - ξ ∈ cycleSubcode K H_Δ ∧
      (∀ [CharP Fq 2], ξ + ξ_recon ∈ cycleSubcode K H_Δ) := by
  intro ξ_recon
  have hmul : H_Δ.mulVec ξ_recon = σ := by
    dsimp only [ξ_recon]
    rw [postProcessRecon_eq_colRestrictVec_add, mulVec_add,
      ← mulVec_colRestrictMatrix_colRestrictVec K, ← mulVec_colRestrictMatrix_colRestrictVec Kᶜ,
      ← hsol]
  have hsub : ξ_recon - ξ ∈ cycleSubcode K H_Δ :=
    mem_cycleSubcode_iff.mpr ⟨fun q hq ↦ by
      dsimp only [ξ_recon]; rw [Pi.sub_apply, postProcessRecon_eq_of_notMem K ξ_K ξ_hat hq,
        hout q hq, sub_self], by rw [Matrix.mulVec_sub, hmul, ← hσ, sub_self]⟩
  exact ⟨hmul, hsub, fun [CharP Fq 2] ↦ by rw [pi_add_eq_sub_symm]; exact hsub⟩
end ComplInst
end AddCompl

section ActiveRows
variable [Fintype M] [Fintype N] [DecidableEq N] [DecidableEq Fq]

section ActiveRowsDef
variable [Zero Fq]
/-- Check rows touching at least one variable node in `K` (`main.tex:2238`). -/
def activeCycleRows (H : Matrix M N Fq) (K : Finset N) : Finset M :=
  Finset.univ.filter fun p ↦ (rowSupport H p ∩ K).Nonempty

theorem activeCycleRows_def (H : Matrix M N Fq) (K : Finset N) :
    activeCycleRows H K = Finset.univ.filter fun p ↦ (rowSupport H p ∩ K).Nonempty := by rfl

@[simp, grind =] theorem mem_activeCycleRows_iff {H : Matrix M N Fq} {K : Finset N} {p : M} :
    p ∈ activeCycleRows H K ↔ (rowSupport H p ∩ K).Nonempty := by
  rw [activeCycleRows_def, Finset.mem_filter, and_iff_right (Finset.mem_univ p)]
end ActiveRowsDef

/-- Outside `activeCycleRows H K`, `(colRestrictMatrix K H).mulVec v` vanishes (`main.tex:2238`). -/
theorem colRestrictMatrix_mulVec_eq_zero_of_notMem_activeCycleRows [Semiring Fq]
    (H : Matrix M N Fq) (K : Finset N) (v : N → Fq) {p : M} (hp : p ∉ activeCycleRows H K) :
    (colRestrictMatrix (K : Set N) H).mulVec v p = 0 := by
  rw [mulVec_colRestrictMatrix, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hq : q ∈ K
  · have hn : H p q = 0 := by
      by_contra hne
      exact hp (mem_activeCycleRows_iff.mpr
        ⟨q, Finset.mem_inter.mpr ⟨mem_rowSupport_iff.mpr hne, hq⟩⟩)
    simp [hn]
  · rw [colRestrictVec_apply, ite_eq_right (by simpa using hq), mul_zero]

/-- Under trapping outside `K` and `σ = H *ᵥ ξ`, `\eqref{222023_26May25}` holds globally iff it
holds on the small active subsystem `p ∈ activeCycleRows H K` (`main.tex:2238–2243`). -/
theorem exists_restricted_sol_iff_activeCycleRows [Ring Fq] (H : Matrix M N Fq) (K : Finset N)
    {σ : M → Fq} {ξ ξ_hat : N → Fq} (hσ : σ = H.mulVec ξ)
    (hout : ∀ q, q ∉ K → ξ_hat q = ξ q) (ξ_K : N → Fq) :
    (σ = (colRestrictMatrix (K : Set N) H).mulVec (colRestrictVec (K : Set N) ξ_K) +
      (colRestrictMatrix (K : Set N)ᶜ H).mulVec (colRestrictVec (K : Set N)ᶜ ξ_hat)) ↔
      ∀ p ∈ activeCycleRows H K, σ p = (colRestrictMatrix (K : Set N) H).mulVec
        (colRestrictVec (K : Set N) ξ_K) p +
        (colRestrictMatrix (K : Set N)ᶜ H).mulVec (colRestrictVec (K : Set N)ᶜ ξ_hat) p := by
  refine ⟨fun h p _ ↦ congrFun h p, fun hsub ↦ funext fun p ↦ ?_⟩
  by_cases hp : p ∈ activeCycleRows H K
  · exact hsub p hp
  · have hc : colRestrictVec (K : Set N)ᶜ ξ_hat = colRestrictVec (K : Set N)ᶜ ξ := by
      ext q; by_cases hq : q ∈ K <;> simp [hq, hout q]
    have hp1 := colRestrictMatrix_mulVec_eq_zero_of_notMem_activeCycleRows H K
      (colRestrictVec (K : Set N) ξ_K) hp
    have hp2 := colRestrictMatrix_mulVec_eq_zero_of_notMem_activeCycleRows H K
      (colRestrictVec (K : Set N) ξ) hp
    have heq := congrFun (mulVec_colRestrict_add_compl (K : Set N) H ξ) p
    rw [← hσ, Pi.add_apply, hp2, zero_add] at heq; rw [Pi.add_apply, hp1, zero_add, hc, heq]
end ActiveRows

section CheckRowCounting
variable {m P : ℕ} [NeZero m] (f g : ZMod m → Equiv.Perm (ZMod P))

/-- Dual $X$-side active check rows of UTCBC `(k, r)` in $\hat{H}_Γ$. -/
def utcbcCycleRowsX (k : ZMod m) (r : ZMod P) : Finset (Fin 2 × ZMod P) :=
  utcbcCycleRowsZ (dualPermSeq g) (dualPermSeq f) k r
theorem utcbcCycleRowsX_def (k : ZMod m) (r : ZMod P) :
    utcbcCycleRowsX f g k r = utcbcCycleRowsZ (dualPermSeq g) (dualPermSeq f) k r := by rfl
@[simp, grind =] theorem mem_utcbcCycleRowsX_iff {f g : ZMod m → Equiv.Perm (ZMod P)}
    {k : ZMod m} {r : ZMod P} {p : Fin 2 × ZMod P} : p ∈ utcbcCycleRowsX f g k r ↔
      ∃ ℓ : ZMod m, utcbcRowL (dualPermSeq g) (dualPermSeq f) k r p.1 ℓ = p.2 :=
  mem_utcbcCycleRowsZ_iff

/-- Dual $X$-side combined check-row support over `C`. -/
def cycleSetRowsX (C : Finset (ZMod m × ZMod P)) : Finset (Fin 2 × ZMod P) :=
  cycleSetRowsZ (dualPermSeq g) (dualPermSeq f) C
theorem cycleSetRowsX_def (C : Finset (ZMod m × ZMod P)) :
    cycleSetRowsX f g C = cycleSetRowsZ (dualPermSeq g) (dualPermSeq f) C := by rfl
@[simp, grind =] theorem mem_cycleSetRowsX_iff {f g : ZMod m → Equiv.Perm (ZMod P)}
    {C : Finset (ZMod m × ZMod P)} {p : Fin 2 × ZMod P} :
    p ∈ cycleSetRowsX f g C ↔ ∃ cr ∈ C, p ∈ utcbcCycleRowsX f g cr.1 cr.2 := by
  simp [cycleSetRowsX_def, utcbcCycleRowsX_def]

section WithNeZeroP
variable [NeZero P]

private lemma row_double_endpoints {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ) (k : ZMod m)
    (r : ZMod P)
    (hcomm : ∀ (j : Fin 2) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ)))
    {p : Fin 2 × ZMod P} (hp : p ∈ utcbcCycleRowsZ f g k r) :
    2 ≤ (rowSupport H_Δ p ∩ utcbcCycleCols f g k r).card := by
  obtain ⟨ℓ, hℓ⟩ := mem_utcbcCycleRowsZ_iff.mp hp
  let qL := utcbcColEmbedX f g k r (Sum.inl ℓ)
  let qR := utcbcColEmbedX f g k r (Sum.inr ((p.1.val : ZMod m) + k - ℓ))
  have hne : qL ≠ qR := by simp [qL, qR]
  have hL : qL ∈ rowSupport H_Δ p ∩ utcbcCycleCols f g k r := by
    refine Finset.mem_inter.mpr ⟨mem_rowSupport_iff.mpr ?_,
      mem_utcbcCycleCols_iff.mpr ⟨Sum.inl ℓ, rfl⟩⟩
    dsimp only [qL]
    rw [(hasBinarySupport_iff _ H_Δ).mp hsupp p _, utcbcColEmbedX_inl,
      expandPermArray_ne_zero_iff, protographPermArrayZ_inl, utcbcColL_apply]
    simpa [utcbcRowL_apply] using hℓ
  have hR : qR ∈ rowSupport H_Δ p ∩ utcbcCycleCols f g k r := by
    refine Finset.mem_inter.mpr ⟨mem_rowSupport_iff.mpr ?_,
      mem_utcbcCycleCols_iff.mpr ⟨Sum.inr _, rfl⟩⟩
    dsimp only [qR]
    rw [(hasBinarySupport_iff _ H_Δ).mp hsupp p _, utcbcColEmbedX_inr,
      expandPermArray_ne_zero_iff, protographPermArrayZ_inr, utcbcColR_apply]
    rw [utcbcRowL_eq_utcbcRowR f g k r p.1 ℓ (hcomm p.1 ℓ)] at hℓ
    simpa [utcbcRowR_apply, show (p.1.val : ZMod m) - ((p.1.val : ZMod m) + k - ℓ) = ℓ - k by
      ring] using hℓ
  simpa [Finset.card_pair hne] using
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hL, Finset.singleton_subset_iff.mpr hR⟩)

/-- Active check rows on `cycleSetCols f g C` equal `cycleSetRowsZ f g C`. -/
theorem activeCycleRows_cycleSetCols_eq_cycleSetRowsZ {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ)
    (C : Finset (ZMod m × ZMod P)) (hcomm : ∀ cr ∈ C, ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (f (ℓ - cr.1)) (g ((j.val : ZMod m) - ℓ))) :
    activeCycleRows H_Δ (cycleSetCols f g C) = cycleSetRowsZ f g C := by
  ext ⟨j, y⟩; simp only [mem_activeCycleRows_iff, Finset.Nonempty, Finset.mem_inter,
    mem_rowSupport_iff, mem_cycleSetCols_iff, mem_cycleSetRowsZ_iff]
  constructor
  · rintro ⟨q, hq, ⟨k, r⟩, hcr, hcol⟩
    have hne := ((hasBinarySupport_iff _ H_Δ).mp hsupp (j, y) q).mp hq
    obtain ⟨ℓ | ℓ, rfl⟩ := mem_utcbcCycleCols_iff.mp hcol
    · rw [utcbcColEmbedX_inl, expandPermArray_ne_zero_iff, protographPermArrayZ_inl,
        utcbcColL_apply] at hne
      exact ⟨(k, r), hcr, mem_utcbcCycleRowsZ_iff.mpr ⟨ℓ, by simpa [utcbcRowL_apply] using hne⟩⟩
    · rw [utcbcColEmbedX_inr, expandPermArray_ne_zero_iff, protographPermArrayZ_inr,
        utcbcColR_apply] at hne
      refine ⟨(k, r), hcr, mem_utcbcCycleRowsZ_iff.mpr ⟨(j.val : ZMod m) + k - ℓ, ?_⟩⟩
      rw [utcbcRowL_eq_utcbcRowR f g k r j _ (hcomm (k, r) hcr j _),
        show (j.val : ZMod m) + k - ((j.val : ZMod m) + k - ℓ) = ℓ by ring, utcbcRowR_apply, hne]
  · rintro ⟨⟨k, r⟩, hcr, hy⟩
    have hc := row_double_endpoints f g hsupp k r (hcomm (k, r) hcr) hy
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hc)
    rw [Finset.mem_inter, mem_rowSupport_iff] at hq; exact ⟨q, hq.1, (k, r), hcr, hq.2⟩

/-- **Active-Check Counting Bound (`main.tex:2238–2240`)**:
`|I(C)| = |activeCycleRows H_Δ (K(C))| ≤ |K(C)| ≤ |C| * (2 * m)`. -/
theorem card_activeCycleRows_le_card_cycleSetCols {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ)
    (C : Finset (ZMod m × ZMod P)) (hcomm : ∀ cr ∈ C, ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (f (ℓ - cr.1)) (g ((j.val : ZMod m) - ℓ))) :
    (activeCycleRows H_Δ (cycleSetCols f g C)).card ≤ (cycleSetCols f g C).card ∧
      (cycleSetRowsZ f g C).card ≤ (cycleSetCols f g C).card ∧
      (cycleSetCols f g C).card ≤ C.card * (2 * m) := by
  have heq := activeCycleRows_cycleSetCols_eq_cycleSetRowsZ f g hsupp C hcomm
  have hge2 : ∀ p ∈ activeCycleRows H_Δ (cycleSetCols f g C),
      2 ≤ (rowSupport H_Δ p ∩ cycleSetCols f g C).card := by
    intro p hp; rw [heq, mem_cycleSetRowsZ_iff] at hp; obtain ⟨cr, hcr, hpr⟩ := hp
    exact (row_double_endpoints f g hsupp cr.1 cr.2 (hcomm cr hcr) hpr).trans
      (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl fun _ hq ↦
        mem_cycleSetCols_iff.mpr ⟨cr, hcr, hq⟩))
  have hrowsum : 2 * (activeCycleRows H_Δ (cycleSetCols f g C)).card ≤
      ∑ p ∈ activeCycleRows H_Δ (cycleSetCols f g C),
        (rowSupport H_Δ p ∩ cycleSetCols f g C).card :=
    by simpa [mul_comm] using Finset.sum_le_sum fun p hp ↦ hge2 p hp
  have hdouble : (∑ p ∈ activeCycleRows H_Δ (cycleSetCols f g C),
        (rowSupport H_Δ p ∩ cycleSetCols f g C).card) =
      ∑ q ∈ cycleSetCols f g C, (colSupport H_Δ q).card := by
    calc (∑ p ∈ activeCycleRows H_Δ (cycleSetCols f g C),
            (rowSupport H_Δ p ∩ cycleSetCols f g C).card)
      _ = ∑ p ∈ activeCycleRows H_Δ (cycleSetCols f g C),
            ∑ q ∈ cycleSetCols f g C, if H_Δ p q ≠ 0 then 1 else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
            exact Finset.sum_congr rfl fun q _ ↦ by simp [mem_rowSupport_iff]
      _ = ∑ q ∈ cycleSetCols f g C, ∑ p ∈ activeCycleRows H_Δ (cycleSetCols f g C),
            if H_Δ p q ≠ 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ cycleSetCols f g C, (colSupport H_Δ q).card :=
          Finset.sum_congr rfl fun q hq ↦ by
            rw [← Finset.card_filter]; congr 1; ext p
            simp only [Finset.mem_filter, mem_activeCycleRows_iff, mem_colSupport_iff]
            exact ⟨fun h ↦ h.2, fun h ↦
              ⟨⟨q, Finset.mem_inter.mpr ⟨mem_rowSupport_iff.mpr h, hq⟩⟩, h⟩⟩
  have hcol2 : ∀ q : (ZMod m ⊕ ZMod m) × ZMod P, (colSupport H_Δ q).card = 2 := fun q ↦ by
    simpa [Fintype.card_fin] using card_colSupport_of_iff_expandPermArray
      (protographPermArrayZ 2 f g) H_Δ ((hasBinarySupport_iff _ _).mp hsupp) q
  have hcolsum : ∑ q ∈ cycleSetCols f g C, (colSupport H_Δ q).card =
      2 * (cycleSetCols f g C).card := by simp [hcol2, mul_comm]
  have hle : (activeCycleRows H_Δ (cycleSetCols f g C)).card ≤ (cycleSetCols f g C).card := by omega
  exact ⟨hle, heq ▸ hle, card_cycleSetCols_le f g C⟩

/-- Dual $X$-side active check rows on `cycleSetColsX f g C` equal `cycleSetRowsX f g C`. -/
theorem activeCycleRows_cycleSetColsX_eq_cycleSetRowsX {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    {H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayX 2 f g)) H_Γ)
    (C : Finset (ZMod m × ZMod P)) (hcomm : ∀ cr ∈ C, ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (g (cr.1 - ℓ)) (f (ℓ - (j.val : ZMod m)))) :
    activeCycleRows H_Γ (cycleSetColsX f g C) = cycleSetRowsX f g C := by
  have hd : protographPermArrayX 2 f g =
      protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) := by
    rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq,
      dualPermSeq_dualPermSeq]
  rw [hd] at hsupp; rw [cycleSetColsX_def, cycleSetRowsX_def]
  exact activeCycleRows_cycleSetCols_eq_cycleSetRowsZ (dualPermSeq g) (dualPermSeq f) hsupp C
    fun cr hcr j ℓ ↦ by
      simpa [dualPermSeq_at, neg_sub] using (commute_inv_triple (hcomm cr hcr j ℓ)).1

/-- Dual $X$-side **Active-Check Counting Bound (`main.tex:2238–2240`)**. -/
theorem card_activeCycleRows_le_card_cycleSetColsX {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    {H_Γ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayX 2 f g)) H_Γ)
    (C : Finset (ZMod m × ZMod P)) (hcomm : ∀ cr ∈ C, ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (g (cr.1 - ℓ)) (f (ℓ - (j.val : ZMod m)))) :
    (activeCycleRows H_Γ (cycleSetColsX f g C)).card ≤ (cycleSetColsX f g C).card ∧
      (cycleSetRowsX f g C).card ≤ (cycleSetColsX f g C).card ∧
      (cycleSetColsX f g C).card ≤ C.card * (2 * m) := by
  have hd : protographPermArrayX 2 f g =
      protographPermArrayZ 2 (dualPermSeq g) (dualPermSeq f) := by
    rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq, dualPermSeq_dualPermSeq,
      dualPermSeq_dualPermSeq]
  rw [hd] at hsupp; rw [cycleSetColsX_def, cycleSetRowsX_def]
  exact card_activeCycleRows_le_card_cycleSetCols (dualPermSeq g) (dualPermSeq f) hsupp C
    fun cr hcr j ℓ ↦ by
      simpa [dualPermSeq_at, neg_sub] using (commute_inv_triple (hcomm cr hcr j ℓ)).1

/-- Active-equation count bound on Algorithm 4 output: `|I(C_hat)| ≤ |K(C_hat)| ≤ u * (2 * m)`. -/
theorem card_activeCycleRows_estimateCycleSet_le {Fq : Type*} [Zero Fq] [DecidableEq Fq]
    {H_Δ : Matrix (Fin 2 × ZMod P) ((ZMod m ⊕ ZMod m) × ZMod P) Fq}
    (hsupp : HasBinarySupport (expandPermArray (protographPermArrayZ 2 f g)) H_Δ) {u : ℕ}
    {K_d : Finset ((ZMod m ⊕ ZMod m) × ZMod P)} {hatC : Finset (ZMod m × ZMod P)}
    (hest : estimateCycleSet f g u K_d = some hatC)
    (hcomm : ∀ cr ∈ hatC, ∀ (j : Fin 2) (ℓ : ZMod m),
      Commute (f (ℓ - cr.1)) (g ((j.val : ZMod m) - ℓ))) :
    (activeCycleRows H_Δ (cycleSetCols f g hatC)).card ≤ (cycleSetCols f g hatC).card ∧
      (cycleSetCols f g hatC).card ≤ u * (2 * m) :=
  ⟨(card_activeCycleRows_le_card_cycleSetCols f g hsupp hatC hcomm).1,
    (estimateCycleSet_eq_some_spec hest).2.2.1⟩
end WithNeZeroP
end CheckRowCounting
end PartitionSystem
end Papers.arxiv_2506_15636
