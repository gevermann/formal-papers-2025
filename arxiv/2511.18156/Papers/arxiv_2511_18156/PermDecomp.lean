module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.RimHookRemoval
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.List
public import Papers.arxiv_2511_18156.SpecialRimHook
public import Papers.arxiv_2511_18156.Tableaux
public import Papers.arxiv_2511_18156.TunnelHook

import Mathlib.Tactic.FinCases

/-!
# Cycle Decompositions and Row-by-Row Computation for SRT and THC

Formalizes Section 6.1 (`prop:permutation-SRHT-cycle-decomp`,
`prop:permutation-THC-cycle-decomp`, `prop:THC-perm-comp-row-by-row`) and Appendix A of
`arXiv:2511.18156v1`, together with the concrete THC witness `thcWitness2321` under standard
Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_18156

open Finset
open Equiv (Perm)
open Equiv.Perm (viaFintypeEmbedding_apply_notMem_range viaFintypeEmbedding_apply_image)
open YoungDiagram (ofPartition colLen_zero_ofPartition rowLen_ofPartition mem_iff_lt_rowLen
  mem_iff_lt_colLen mem_cells)


/-! ### Cycle Decomposition for Special Rim Hook Tableaux (`prop:permutation-SRHT-cycle-decomp`) -/

section SRTCycleDecomp

/-- Terminal rows of distinct blocks of a special rim hook tableau are distinct. -/
theorem SpecialRimHookTableau.injOn_termRow_blocks {μ : YoungDiagram}
    (R : SpecialRimHookTableau μ) : Set.InjOn termRow (R.blocks : Set (Finset (ℕ × ℕ))) :=
  fun _ hg₁ _ hg₂ htr ↦ R.block_eq_of_mem hg₁ hg₂
    (termCell_of_isSpecial (R.isSpecial _ hg₁) ▸ termCell_mem (R.isSpecial _ hg₁).1)
    (htr ▸ termCell_of_isSpecial (R.isSpecial _ hg₂) ▸ termCell_mem (R.isSpecial _ hg₂).1)

/-- Every block of a special rim hook tableau has `initRow g ≤ termRow g`. -/
theorem SpecialRimHookTableau.initRow_le_termRow {μ : YoungDiagram}
    (R : SpecialRimHookTableau μ) {g : Finset (ℕ × ℕ)} (hg : g ∈ R.blocks) :
    initRow g ≤ termRow g :=
  initRow_le_fst (termCell_mem (R.isSpecial g hg).1)

private def viaEmbHom {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β) :
    Perm α →* Perm β where
  toFun σ := σ.viaFintypeEmbedding e
  map_one' := by
    ext x; by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨_, rfl⟩; simp [viaFintypeEmbedding_apply_image]
    · simp [viaFintypeEmbedding_apply_notMem_range _ _ hx]
  map_mul' _ _ := by
    ext x; by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨_, rfl⟩; simp [Perm.mul_apply, viaFintypeEmbedding_apply_image]
    · simp [Perm.mul_apply, viaFintypeEmbedding_apply_notMem_range _ _ hx]

private lemma viaEmb_cycleIcc_castSucc {k : ℕ} (a b : Fin k) (hab : a ≤ b) :
    (Fin.cycleIcc a b).viaFintypeEmbedding Fin.castSuccEmb =
      Fin.cycleIcc a.castSucc b.castSucc := by
  have : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt a.2)⟩
  ext x; cases x using Fin.lastCases with
  | last =>
    rw [viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj,
      Fin.cycleIcc_of_gt (Fin.castSucc_lt_last b)]
  | cast y =>
    rw [← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image, Fin.castSuccEmb_apply,
      Fin.castSuccEmb_apply]
    rcases lt_or_ge y a with hlt | hge
    · rw [Fin.cycleIcc_of_lt hlt, Fin.cycleIcc_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
    · rcases lt_trichotomy y b with hltb | rfl | hgtb
      · rw [Fin.cycleIcc_of_ge_of_lt hge hltb, Fin.cycleIcc_of_ge_of_lt
          (Fin.castSucc_le_castSucc_iff.mpr hge) (Fin.castSucc_lt_castSucc_iff.mpr hltb)]
        have hy1 : y.1 + 1 < k := Nat.lt_of_lt_of_le (Nat.add_lt_add_right hltb 1) b.2
        simp [Fin.add_def, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hy1)]
      · rw [Fin.cycleIcc_of_last hab, Fin.cycleIcc_of_last (Fin.castSucc_le_castSucc_iff.mpr hab)]
      · rw [Fin.cycleIcc_of_gt hgtb, Fin.cycleIcc_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgtb)]

private lemma map_prod_cycleIcc_inv {μ : YoungDiagram} {m k : ℕ} (R : SpecialRimHookTableau μ)
    (hk : μ.colLen 0 ≤ k) (g : Fin m → Finset (ℕ × ℕ)) (hg_im : Finset.univ.image g = R.blocks) :
    viaEmbHom Fin.castSuccEmb (List.ofFn fun r : Fin m ↦
      have hmem : g r ∈ R.blocks := hg_im ▸ mem_image_of_mem g (mem_univ r)
      have hj : termRow (g r) < k := (R.termRow_lt_colLen hmem).trans_le hk
      (Fin.cycleIcc ⟨initRow (g r), (R.initRow_le_termRow hmem).trans_lt hj⟩
        ⟨termRow (g r), hj⟩)⁻¹).prod = (List.ofFn fun r : Fin m ↦
      have hmem : g r ∈ R.blocks := hg_im ▸ mem_image_of_mem g (mem_univ r)
      have hj : termRow (g r) < k + 1 :=
        (R.termRow_lt_colLen hmem).trans_le (hk.trans (Nat.le_succ k))
      (Fin.cycleIcc ⟨initRow (g r), (R.initRow_le_termRow hmem).trans_lt hj⟩
        ⟨termRow (g r), hj⟩)⁻¹).prod := by
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
  have hmem : g r ∈ R.blocks := hg_im ▸ mem_image_of_mem g (mem_univ r)
  have hle := R.initRow_le_termRow hmem; have hj' := (R.termRow_lt_colLen hmem).trans_le hk
  change (viaEmbHom Fin.castSuccEmb) _ = _; rw [map_inv]; congr 1
  exact viaEmb_cycleIcc_castSucc ⟨_, hle.trans_lt hj'⟩ ⟨_, hj'⟩ hle

private lemma permSRTDiag_cast_succ' {μ : YoungDiagram} {k : ℕ} (hk : μ.colLen 0 ≤ k)
    (R : SpecialRimHookTableau μ) :
    permSRTDiag (hk.trans (Nat.le_succ k)) R =
      (permSRTDiag hk R).viaFintypeEmbedding Fin.castSuccEmb := by
  have hfix := permToSRT_fix_last hk (σ := permSRTDiag (hk.trans (Nat.le_succ k)) R) fun i ↦ by
    rw [← gammaDiag_eq _ R i]; exact Nat.cast_nonneg _
  ext x; cases x using Fin.lastCases with
  | last =>
    rw [viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj]
    exact congrArg Fin.val hfix
  | cast j =>
    rw [← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image, Fin.castSuccEmb_apply,
      Fin.castSuccEmb_apply, Fin.val_castSucc]
    have h1 := permSRTDiag_apply (hk.trans (Nat.le_succ k)) R j.castSucc
    have h2 := permSRTDiag_apply hk R j; rw [Fin.val_castSucc] at h1; omega

private lemma peel_outer_via_aux {μ : YoungDiagram} {k : ℕ} (hμ : μ.colLen 0 = k + 1)
    (R : SpecialRimHookTableau μ) :
    ∃ (r₀ : Fin (k + 1)) (R' : SpecialRimHookTableau (μ.removeRimHook (r₀.1, 0))),
      let h := μ.rimHookCells (r₀.1, 0)
      h ∈ R.blocks ∧ (k, 0) ∈ h ∧ initRow h = r₀.1 ∧ termRow h = k ∧
      R'.blocks = R.blocks.erase h := by
  let σ := permSRTDiag hμ.le R
  have hσ : ∀ i : Fin (k + 1), 0 ≤ (μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (σ i : ℕ) :=
    fun i ↦ by rw [← gammaDiag_eq _ R i]; exact Nat.cast_nonneg _
  let r₀ := σ.symm (Fin.last k); have hr₀ : (r₀.1, 0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
  let hfix : (σ * Fin.cycleIcc r₀ (Fin.last k)) (Fin.last k) = Fin.last k := by
    rw [Perm.mul_apply, Fin.cycleIcc_of_last (Fin.le_last _)]; exact σ.apply_symm_apply _
  let aux := permToSRTDiagAux k (μ.removeRimHook (r₀.1, 0)) (permToSRT_step_col hμ r₀)
    (restrictFixLast (σ * Fin.cycleIcc r₀ (Fin.last k)) hfix) (permToSRT_step_cond hμ σ hσ hfix)
  have hR_eq : R = permToSRTCons hr₀ aux.1 :=
    permSRTDiag_injective hμ.le ((permToSRT_cons_perm hμ σ hfix aux.1 aux.2).symm)
  let h := μ.rimHookCells (r₀.1, 0); have hh : h ∈ R.blocks := hR_eq ▸ mem_insert_self _ _
  have hk0 : (k, 0) ∈ h := YoungDiagram.mem_rimHookCells.mpr
    ⟨hr₀, mem_iff_lt_colLen.mpr (by omega), fun hm ↦ by
      have := YoungDiagram.lt_colLen_zero_of_mem hm
      have := permToSRT_step_col hμ r₀; omega⟩
  have htr : termRow h = k := le_antisymm
    (by have := R.termRow_lt_colLen hh; omega) (fst_le_termRow hk0)
  refine ⟨r₀, aux.1, hh, hk0, initRow_rimHookCells hr₀, htr, ?_⟩
  rw [hR_eq, permToSRTCons_blocks, erase_insert (permToSRT_cons_notMem hr₀ aux.1)]

/-- **`prop:permutation-SRHT-cycle-decomp` (diagram form)**: if `g : Fin m → Finset (ℕ × ℕ)`
enumerates `R.blocks` in strictly increasing order of `termRow`, then `permSRTDiag hk R` is the
product of the decreasing cycles `(j_r, j_r - 1, ..., x_r + 1, x_r)`. -/
theorem permSRTDiag_eq_prod_of_strictMono {μ : YoungDiagram} {ℓ m : ℕ} (hk : μ.colLen 0 ≤ ℓ)
    (R : SpecialRimHookTableau μ) (g : Fin m → Finset (ℕ × ℕ))
    (hg_im : Finset.univ.image g = R.blocks) (hmono : StrictMono fun r : Fin m ↦ termRow (g r)) :
    permSRTDiag hk R = (List.ofFn fun r : Fin m ↦
      have hmem : g r ∈ R.blocks := hg_im ▸ mem_image_of_mem g (mem_univ r)
      have hj : termRow (g r) < ℓ := (R.termRow_lt_colLen hmem).trans_le hk
      (Fin.cycleIcc ⟨initRow (g r), (R.initRow_le_termRow hmem).trans_lt hj⟩
        ⟨termRow (g r), hj⟩)⁻¹).prod := by
  induction ℓ generalizing μ m with
  | zero =>
    obtain rfl : m = 0 := by_contra fun hne ↦ by
      have := (R.termRow_lt_colLen (hg_im ▸ mem_image_of_mem g
        (mem_univ (⟨0, Nat.pos_of_ne_zero hne⟩ : Fin m)))).trans_le hk; omega
    exact Subsingleton.elim _ _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with hμ | hlt
    · obtain ⟨r₀, R', hh, hk0, hinit, htr, hR'⟩ := peel_outer_via_aux hμ R
      have hν_col := permToSRT_step_col hμ r₀
      obtain ⟨r_max, _, hr_max_eq⟩ := mem_image.mp (hg_im.symm ▸ hh)
      cases m with
      | zero => exact Fin.elim0 r_max
      | succ m' =>
        obtain rfl : r_max = Fin.last m' := by_contra fun hne ↦ by
          have hlt_tr : termRow (g r_max) < termRow (g (Fin.last m')) :=
            hmono (lt_of_le_of_ne (Fin.le_last r_max) hne)
          have := R.termRow_lt_colLen (hg_im ▸ mem_image_of_mem g (mem_univ (Fin.last m')))
          rw [hr_max_eq, htr] at hlt_tr; omega
        let g' : Fin m' → Finset (ℕ × ℕ) := fun r ↦ g r.castSucc
        have hg'_im : Finset.univ.image g' = R'.blocks := by
          rw [hR']; ext x; simp only [g', mem_image, mem_univ, true_and, mem_erase]
          refine ⟨fun ⟨r, hr⟩ ↦ ⟨?_, hr ▸ hg_im ▸ mem_image_of_mem g (mem_univ r.castSucc)⟩,
            fun ⟨hne, hx⟩ ↦ ?_⟩
          · rw [← hr, ← hr_max_eq]
            exact fun heq ↦ (Fin.castSucc_lt_last r).ne (hmono.injective (congrArg termRow heq))
          · obtain ⟨r, _, rfl⟩ := mem_image.mp (hg_im.symm ▸ hx)
            exact Fin.lastCases (fun h ↦ absurd hr_max_eq h) (fun j _ ↦ ⟨j, rfl⟩) r hne
        rw [permSRTDiag_recurrence hμ R hh hk0 (by rw [hinit]) hν_col R' hR',
          ih hν_col R' g' hg'_im fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)]
        change (viaEmbHom Fin.castSuccEmb) (List.ofFn _).prod * _ = _
        rw [map_prod_cycleIcc_inv R' hν_col g' hg'_im, List.ofFn_succ', List.prod_concat]
        exact congrArg₂ (· * ·) (congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ rfl)))
          (congrArg Inv.inv (congrArg₂ Fin.cycleIcc
            (Fin.ext (by dsimp; rw [hr_max_eq])) (Fin.ext (by dsimp; rw [hr_max_eq, htr]))))
    · have hk' : μ.colLen 0 ≤ k := Nat.lt_succ_iff.mp hlt
      rw [permSRTDiag_cast_succ' hk' R, ih hk' R g hg_im hmono]
      exact map_prod_cycleIcc_inv R hk' g hg_im

/-- **`prop:permutation-SRHT-cycle-decomp` (indexed form)**: for `R : SRT_λ` with special rim
hooks `g_1, ..., g_m` ordered so that `termRow (g_1) < ... < termRow (g_m)`, `permSRT R` equals
the product of `(j_1, ..., x_1) ... (j_m, ..., x_m)`. -/
theorem permSRT_eq_prod_of_strictMono {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) {m : ℕ} (g : Fin m → Finset (ℕ × ℕ))
    (hg_im : Finset.univ.image g = R.blocks) (hmono : StrictMono fun r : Fin m ↦ termRow (g r)) :
    permSRT R = (List.ofFn fun r : Fin m ↦
      have hmem : g r ∈ R.blocks := hg_im ▸ mem_image_of_mem g (mem_univ r)
      have hj : termRow (g r) < lam.parts.card :=
        (R.termRow_lt_colLen hmem).trans_le (colLen_zero_ofPartition lam).le
      (Fin.cycleIcc ⟨initRow (g r), (R.initRow_le_termRow hmem).trans_lt hj⟩
        ⟨termRow (g r), hj⟩)⁻¹).prod :=
  permSRTDiag_eq_prod_of_strictMono (colLen_zero_ofPartition lam).le R g hg_im hmono

theorem SpecialRimHookTableau.existsUnique_block_termRow {μ : YoungDiagram}
    (R : SpecialRimHookTableau μ) {y : ℕ} (hy : y ∈ R.blocks.image termRow) :
    ∃! g, g ∈ R.blocks ∧ termRow g = y := by
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
  exact ⟨g, ⟨hg, rfl⟩, fun g' ⟨hg', htr⟩ ↦ R.injOn_termRow_blocks hg' hg htr⟩

/-- Canonical enumeration of `R.blocks` in strictly increasing order of `termRow`. -/
def SpecialRimHookTableau.sortedBlocks {μ : YoungDiagram} (R : SpecialRimHookTableau μ)
    (r : Fin R.blocks.card) : {g // g ∈ R.blocks} :=
  let hy := orderEmbOfFin_mem (R.blocks.image termRow)
    (card_image_of_injOn R.injOn_termRow_blocks) r
  ⟨Finset.choose _ R.blocks (R.existsUnique_block_termRow hy),
    Finset.choose_mem _ R.blocks (R.existsUnique_block_termRow hy)⟩

theorem SpecialRimHookTableau.strictMono_termRow_sortedBlocks {μ : YoungDiagram}
    (R : SpecialRimHookTableau μ) :
    StrictMono fun r : Fin R.blocks.card ↦ termRow (R.sortedBlocks r).1 := fun a b hab ↦ by
  let hc := card_image_of_injOn R.injOn_termRow_blocks
  have htr (r) : termRow (R.sortedBlocks r).1 = (R.blocks.image termRow).orderEmbOfFin hc r :=
    (Finset.choose_spec (fun g ↦ termRow g = _) R.blocks _).2
  dsimp; rw [htr a, htr b]; exact ((R.blocks.image termRow).orderEmbOfFin hc).strictMono hab

theorem SpecialRimHookTableau.image_sortedBlocks_eq_blocks {μ : YoungDiagram}
    (R : SpecialRimHookTableau μ) :
    (Finset.univ.image fun r : Fin R.blocks.card ↦ (R.sortedBlocks r).1) = R.blocks :=
  eq_of_subset_of_card_le (fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨r, _, rfl⟩; exact (R.sortedBlocks r).2)
    (by rw [card_image_of_injective _ fun _ _ h ↦ R.strictMono_termRow_sortedBlocks.injective
      (congrArg termRow h), card_univ, Fintype.card_fin])

/-- **`prop:permutation-SRHT-cycle-decomp` (canonical sorted form)**: `permSRT R` equals the
product of `(j_r, ..., x_r)` over `R.sortedBlocks`. -/
theorem permSRT_eq_prod_cycleIcc_inv {n : ℕ} {lam : n.Partition}
    (R : SpecialRimHookTableau (ofPartition lam)) :
    permSRT R = (List.ofFn fun r : Fin R.blocks.card ↦
      have hj : termRow (R.sortedBlocks r).1 < lam.parts.card :=
        (R.termRow_lt_colLen (R.sortedBlocks r).2).trans_le (colLen_zero_ofPartition lam).le
      (Fin.cycleIcc ⟨initRow (R.sortedBlocks r).1,
          (R.initRow_le_termRow (R.sortedBlocks r).2).trans_lt hj⟩
        ⟨termRow (R.sortedBlocks r).1, hj⟩)⁻¹).prod :=
  permSRT_eq_prod_of_strictMono R (fun r ↦ (R.sortedBlocks r).1)
    R.image_sortedBlocks_eq_blocks R.strictMono_termRow_sortedBlocks

end SRTCycleDecomp

/-! ### Cycle Decomposition for Tunnel Hook Coverings (`prop:permutation-THC-cycle-decomp`) -/

section THCCycleDecomp

private def suffixCycleProd {ℓ : ℕ} (j : Fin ℓ → Fin ℓ) (k : ℕ) : Perm (Fin ℓ) :=
  (((List.finRange ℓ).drop k).map fun r ↦ (Fin.cycleIcc r (j r))⁻¹).prod

private lemma suffixCycleProd_step {ℓ : ℕ} (j : Fin ℓ → Fin ℓ) {k : ℕ} (hk : k < ℓ) :
    suffixCycleProd j k = (Fin.cycleIcc ⟨k, hk⟩ (j ⟨k, hk⟩))⁻¹ * suffixCycleProd j (k + 1) := by
  have hdrop : (List.finRange ℓ).drop k = ⟨k, hk⟩ :: (List.finRange ℓ).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp
  rw [suffixCycleProd, hdrop, List.map_cons, List.prod_cons]; rfl

private lemma suffixCycleProd_apply_of_lt {ℓ : ℕ} (j : Fin ℓ → Fin ℓ) :
    ∀ k : ℕ, ∀ i : Fin ℓ, i.1 < k → suffixCycleProd j k i = i := by
  suffices ∀ d k : ℕ, ℓ - k = d → ∀ i : Fin ℓ, i.1 < k → suffixCycleProd j k i = i from
    fun k i hik ↦ this (ℓ - k) k rfl i hik
  intro d; induction d with
  | zero => intro k _ i _; rw [suffixCycleProd, List.drop_of_length_le (by simp; omega)]; rfl
  | succ d ih =>
    intro k _ i hik; have hk_lt : k < ℓ := by omega
    rw [suffixCycleProd_step j hk_lt, Perm.mul_apply, ih (k + 1) (by omega) i (by omega)]
    exact Perm.inv_eq_iff_eq.mpr (Fin.cycleIcc_of_lt (Fin.mk_lt_mk.mpr hik)).symm

private lemma le_suffixCycleProd_iff {ℓ : ℕ} (j : Fin ℓ → Fin ℓ) (k : ℕ) (i : Fin ℓ) :
    k ≤ (suffixCycleProd j k i).1 ↔ k ≤ i.1 :=
  ⟨fun hge ↦ not_lt.mp fun hlt ↦ by rw [suffixCycleProd_apply_of_lt j k i hlt] at hge; omega,
    fun _ ↦ not_lt.mp fun hlt ↦ by
      have := (suffixCycleProd j k).injective
        (suffixCycleProd_apply_of_lt j k (suffixCycleProd j k i) hlt)
      rw [this] at hlt; omega⟩

private lemma cycleIcc_inv_apply_ge {ℓ : ℕ} {r b y : Fin ℓ} (_hrb : r ≤ b) (hry : r < y) :
    (Fin.cycleIcc r b)⁻¹ y = if y ≤ b then ⟨y.1 - 1, by omega⟩ else y := by
  have : NeZero ℓ := ⟨Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt y.2)⟩
  split_ifs with hyb
  · refine Perm.inv_eq_iff_eq.mpr (Eq.symm ?_)
    change Fin.cycleIcc r b ⟨y.1 - 1, by omega⟩ = y
    rw [Fin.cycleIcc_of_ge_of_lt (Fin.mk_le_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by have := Fin.le_def.mp hyb; omega))]
    have h1 : 1 < ℓ := by have := Fin.lt_def.mp hry; omega
    have hy1 : y.1 - 1 + 1 = y.1 := by have := Fin.lt_def.mp hry; omega
    exact Fin.ext (by simp [Fin.add_def, Nat.mod_eq_of_lt h1, hy1, Nat.mod_eq_of_lt y.2])
  · exact Perm.inv_eq_iff_eq.mpr (Fin.cycleIcc_of_gt (not_le.mp hyb)).symm

private lemma lehmerCode_suffixCycleProd_step {ℓ : ℕ} (j : Fin ℓ → Fin ℓ)
    (hj : ∀ r : Fin ℓ, r ≤ j r) {k : ℕ} (hk : k < ℓ) {i : Fin ℓ} (hki : k < i.1) :
    lehmerCode (suffixCycleProd j k) i = lehmerCode (suffixCycleProd j (k + 1)) i := by
  rw [lehmerCode_def, lehmerCode_def]; congr 1; ext m
  simp only [mem_filter, mem_univ, true_and]; refine and_congr_right fun him ↦ ?_
  have hm_ge := (le_suffixCycleProd_iff j (k + 1) m).mpr (hki.trans him)
  have hi_ge := (le_suffixCycleProd_iff j (k + 1) i).mpr hki
  rw [suffixCycleProd_step j hk, Perm.mul_apply, Perm.mul_apply,
    cycleIcc_inv_apply_ge (hj ⟨k, hk⟩) (Fin.mk_lt_mk.mpr hm_ge),
    cycleIcc_inv_apply_ge (hj ⟨k, hk⟩) (Fin.mk_lt_mk.mpr hi_ge)]
  split_ifs with h1 h2 h2 <;> simp only [Fin.lt_def, Fin.le_def] at * <;> omega

private lemma lehmerCode_suffixCycleProd_diag {ℓ : ℕ} (j : Fin ℓ → Fin ℓ)
    (hj : ∀ r : Fin ℓ, r ≤ j r) (r : Fin ℓ) :
    lehmerCode (suffixCycleProd j r.1) r = (j r).1 - r.1 := by
  have : NeZero ℓ := ⟨Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt r.2)⟩
  let π := suffixCycleProd j r.1
  have hπr : π r = j r := by
    change suffixCycleProd j r.1 r = j r
    rw [suffixCycleProd_step j r.2, Perm.mul_apply,
      suffixCycleProd_apply_of_lt j (r.1 + 1) r (Nat.lt_succ_self r.1)]
    exact Perm.inv_eq_iff_eq.mpr (Fin.cycleIcc_of_last (hj r)).symm
  let S := Finset.univ.filter fun m : Fin ℓ ↦ r < m ∧ π m < π r
  have himg : S.image π = Finset.Ico r (j r) := by
    ext v; simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_Ico, hπr]
    refine ⟨fun ⟨m, ⟨hrm, hlt⟩, hm⟩ ↦ ⟨hm ▸ Fin.mk_le_mk.mpr
        ((le_suffixCycleProd_iff j r.1 m).mpr hrm.le), hm ▸ hlt⟩,
      fun ⟨hrv, hvj⟩ ↦ ⟨π.symm v, ⟨by_contra fun hle ↦ ?_, by simpa [π] using hvj⟩,
        π.apply_symm_apply v⟩⟩
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · have := hπr ▸ congrArg π heq; simp [π] at this; omega
    · have := suffixCycleProd_apply_of_lt j r.1 (π.symm v) hlt
      change π (π.symm v) = π.symm v at this; rw [π.apply_symm_apply] at this
      rw [← this] at hlt; exact not_le_of_gt hlt hrv
  rw [lehmerCode_def, show (Finset.univ.filter fun m : Fin ℓ ↦ r < m ∧ π m < π r) = S from rfl,
    ← card_image_of_injective S π.injective, himg, Fin.card_Ico]

/-- Lehmer code of a decreasing-cycle product `(j_1, ..., 1)(j_2, ..., 2)...(ℓ)` equals
`j_r - r` (Appendix A, `eq:cycle-computation`). -/
theorem lehmerCode_prod_cycleIcc_inv {ℓ : ℕ} (j : Fin ℓ → Fin ℓ) (hj : ∀ r : Fin ℓ, r ≤ j r)
    (r : Fin ℓ) :
    lehmerCode (List.ofFn fun s : Fin ℓ ↦ (Fin.cycleIcc s (j s))⁻¹).prod r = (j r).1 - r.1 := by
  have hind : ∀ k ≤ r.1, lehmerCode (suffixCycleProd j 0) r = lehmerCode (suffixCycleProd j k) r :=
    Nat.rec (fun _ ↦ rfl) fun k ih hk ↦ (ih (Nat.lt_of_succ_le hk).le).trans
      (lehmerCode_suffixCycleProd_step j hj ((Nat.lt_of_succ_le hk).trans r.2)
        (Nat.lt_of_succ_le hk))
  rw [show (List.ofFn fun s : Fin ℓ ↦ (Fin.cycleIcc s (j s))⁻¹).prod = suffixCycleProd j 0 by
      rw [suffixCycleProd, List.drop_zero, List.ofFn_eq_map],
    hind r.1 le_rfl, lehmerCode_suffixCycleProd_diag j hj r]

/-- **`prop:permutation-THC-cycle-decomp`**: for any tunnel hook covering `T` with terminal cells
in rows `j_0, ..., j_{ℓ-1}`, `T.perm` equals `(j_0, ..., 0)(j_1, ..., 1)...(ℓ - 1)`. -/
theorem TunnelHookCovering.perm_eq_prod_cycleIcc_inv {ℓ : ℕ} {a : Fin ℓ → ℤ}
    (T : TunnelHookCovering a) :
    T.perm = (List.ofFn fun r : Fin ℓ ↦
      (Fin.cycleIcc r ⟨T.termRow r, T.termRow_lt r⟩)⁻¹).prod :=
  lehmerCode_injective <| funext fun r ↦ (T.termRow_sub_eq_lehmerCode r).symm.trans
    (lehmerCode_prod_cycleIcc_inv (fun s ↦ ⟨T.termRow s, T.termRow_lt s⟩) T.row_le_termRow r).symm

end THCCycleDecomp

/-! ### Row-by-Row Computation of THC Permutations (`prop:THC-perm-comp-row-by-row`) -/

section THCRowByRow

private lemma rowCellsInStartRow_eq {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) :
    rowCellsInStartRow a ν r = if a r = (ν r : ℤ) then {(r.1, ν r)}
      else (Finset.range (a r - (ν r : ℤ)).natAbs).image fun k ↦ (r.1, ν r + k) := rfl
private lemma boundaryRowCells_eq {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ) :
    boundaryRowCells a ν i = ((Finset.range (Finset.univ.sup ν + 1)).filter
      (fun j ↦ isBoundaryCell a ν i j)).image (i.1, ·) := rfl
private lemma tunnelHookCells_eq {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) (p : ℕ) :
    tunnelHookCells a ν r p = rowCellsInStartRow a ν r ∪
      ((Finset.univ.filter fun i : Fin ℓ ↦ r.1 < i.1 ∧ i.1 ≤ p).biUnion
        (boundaryRowCells a ν)) := rfl
/-- Initial tunnel-hook column-length sequence is identically zero. -/
theorem nuSeq_zero_eq {ℓ : ℕ} (a : Fin ℓ → ℤ) (tr : Fin ℓ → ℕ) :
    nuSeq a tr 0 = fun _ ↦ 0 := rfl
private lemma nuSeq_succ_lt {ℓ : ℕ} (a : Fin ℓ → ℤ) (tr : Fin ℓ → ℕ) {k : ℕ} (hk : k < ℓ) :
    nuSeq a tr (k + 1) = nextNu a (nuSeq a tr k) ⟨k, hk⟩ (tr ⟨k, hk⟩) := by
  have h : nuSeq a tr (k + 1) =
      if hr : k < ℓ then nextNu a (nuSeq a tr k) ⟨k, hr⟩ (tr ⟨k, hr⟩) else nuSeq a tr k := rfl
  rw [h, dite_eq_left hk]
private lemma nextNu_apply {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ) (p : ℕ)
    (i : Fin ℓ) :
    nextNu a ν r p i = ν i + ((tunnelHookCells a ν r p).filter fun c ↦ c.1 = i.1).card := rfl

private lemma mem_rowStart_fst {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ)
    {c : ℕ × ℕ} (hc : c ∈ rowCellsInStartRow a ν r) : c.1 = r.1 := by
  rw [rowCellsInStartRow_eq] at hc; split_ifs at hc
  · rw [mem_singleton.mp hc]
  · rcases mem_image.mp hc with ⟨_, _, rfl⟩; rfl

private lemma mem_boundaryRow_iff {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (i : Fin ℓ)
    (c : ℕ × ℕ) : c ∈ boundaryRowCells a ν i ↔ c.1 = i.1 ∧ isBoundaryCell a ν i c.2 := by
  rw [boundaryRowCells_eq, mem_image]
  refine ⟨fun ⟨_, hj, h⟩ ↦ ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2 ▸ (mem_filter.mp hj).2⟩,
    fun ⟨hc1, hbc⟩ ↦ ⟨c.2, mem_filter.mpr ⟨mem_range.mpr ?_, hbc⟩, Prod.ext hc1.symm rfl⟩⟩
  rcases hbc with ⟨_, hc0 | ⟨i', _, j', _⟩⟩; · rw [hc0]; omega
  have := j'.2; have := le_sup (f := ν) (mem_univ i'); omega

private lemma boundaryRowCells_of_anti {ℓ : ℕ} (a : Fin ℓ → ℤ) {ν : Fin ℓ → ℕ} {r : ℕ}
    (hanti : ∀ u v : Fin ℓ, r ≤ u.1 → u ≤ v → ν v ≤ ν u) {i : Fin ℓ} (hri : r < i.1) :
    boundaryRowCells a ν i = (Icc (ν i) (ν ⟨i.1 - 1, by omega⟩)).image (i.1, ·) := by
  ext ⟨x, y⟩; rw [mem_boundaryRow_iff, mem_image, isBoundaryCell_iff_of_antitone a hanti hri]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨y, mem_Icc.mpr hy, Prod.ext hx.symm rfl⟩,
    fun ⟨_, hj, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨rfl, mem_Icc.mp hj⟩⟩

private lemma filter_tunnelCells_row {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r i : Fin ℓ)
    (p : ℕ) :
    (tunnelHookCells a ν r p).filter (fun c ↦ c.1 = i.1) =
      if i = r then rowCellsInStartRow a ν r
      else if r.1 < i.1 ∧ i.1 ≤ p then boundaryRowCells a ν i else ∅ := by
  ext c; simp only [tunnelHookCells_eq, mem_filter, mem_union, mem_biUnion, mem_univ, true_and]
  split_ifs with hir hrip
  · subst i; exact ⟨fun ⟨hc, _⟩ ↦ hc.elim id fun ⟨u, _, hcu⟩ ↦
      absurd ((mem_boundaryRow_iff a ν u c).mp hcu).1 (by omega),
      fun hc ↦ ⟨Or.inl hc, mem_rowStart_fst a ν r hc⟩⟩
  · exact ⟨fun ⟨hc, hci⟩ ↦ hc.elim (fun h ↦ absurd (mem_rowStart_fst a ν r h) (by omega))
      fun ⟨u, _, hcu⟩ ↦ (Fin.ext (hci ▸ ((mem_boundaryRow_iff a ν u c).mp hcu).1.symm)) ▸ hcu,
      fun hc ↦ ⟨Or.inr ⟨i, hrip, hc⟩, ((mem_boundaryRow_iff a ν i c).mp hc).1⟩⟩
  · simp only [notMem_empty, iff_false, not_and]; rintro (hc | ⟨u, ⟨_, _⟩, hcu⟩) hci
    · exact hir (Fin.ext (hci.symm.trans (mem_rowStart_fst a ν r hc)))
    · have := ((mem_boundaryRow_iff a ν u c).mp hcu).1; omega

private lemma mem_tunnelHookCells_iff {ℓ : ℕ} (a : Fin ℓ → ℤ) (ν : Fin ℓ → ℕ) (r : Fin ℓ)
    (p x y : ℕ) :
    (x, y) ∈ tunnelHookCells a ν r p ↔ ∃ hx : x < ℓ,
      (x = r.1 ∧ (x, y) ∈ rowCellsInStartRow a ν r) ∨
      (r.1 < x ∧ x ≤ p ∧ (x, y) ∈ boundaryRowCells a ν ⟨x, hx⟩) := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, h⟩ ↦ ?_⟩
  · rw [tunnelHookCells_eq, mem_union] at h; rcases h with hs | hb
    · have h1 : x = r.1 := mem_rowStart_fst a ν r hs
      exact ⟨by omega, Or.inl ⟨h1, hs⟩⟩
    · rcases mem_biUnion.mp hb with ⟨i, hi, hbi⟩
      have h1 : x = i.1 := ((mem_boundaryRow_iff a ν i (x, y)).mp hbi).1
      have hm := (mem_filter.mp hi).2
      have hx : x < ℓ := by omega
      exact ⟨hx, Or.inr ⟨by omega, by omega, (Fin.ext h1.symm : i = ⟨x, hx⟩) ▸ hbi⟩⟩
  · have hflt : (x, y) ∈ (tunnelHookCells a ν r p).filter (·.1 = (⟨x, hx⟩ : Fin ℓ).1) := by
      rw [filter_tunnelCells_row]
      rcases h with ⟨hxr, hy⟩ | ⟨hrx, hxp, hy⟩
      · have h_eq : (⟨x, hx⟩ : Fin ℓ) = r := Fin.ext hxr; simp only [h_eq, ↓reduceIte, hy]
      · have hne : (⟨x, hx⟩ : Fin ℓ) ≠ r := Fin.ne_of_gt hrx
        simp only [hne, ↓reduceIte, hrx, hxp, and_self, hy]
    exact (mem_filter.mp hflt).1

private lemma nextNu_apply_gt {ℓ : ℕ} (a : Fin ℓ → ℤ) {ν : Fin ℓ → ℕ} {r u : Fin ℓ}
    (hanti : ∀ x y : Fin ℓ, r.1 ≤ x.1 → x ≤ y → ν y ≤ ν x) (hru : r < u) (p : ℕ) :
    nextNu a ν r p u = if u.1 ≤ p then ν ⟨u.1 - 1, by omega⟩ + 1 else ν u := by
  have hlt : r.1 < u.1 := hru; rw [nextNu_apply, filter_tunnelCells_row a ν r u p]
  simp only [Fin.ne_of_gt hlt, ↓reduceIte, hlt, true_and]; split_ifs
  · rw [boundaryRowCells_of_anti a hanti hlt,
      card_image_of_injective _ (Prod.mk_right_injective u.1), Nat.card_Icc]
    have := hanti ⟨u.1 - 1, by omega⟩ u (by dsimp; omega) (Nat.sub_le _ 1); omega
  · rw [card_empty, Nat.add_zero]

/-- Diagonal strict monotonicity and antitone column lengths along the `nu` sequence. -/
theorem nu_strictMono_diag {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) :
    ∀ k ≤ ℓ, (∀ u v : Fin ℓ, k ≤ u.1 → u < v → diag0 u.1 (T.nu k u) < diag0 v.1 (T.nu k v)) ∧
      (∀ u v : Fin ℓ, k ≤ u.1 → u ≤ v → T.nu k v ≤ T.nu k u) := by
  have to_anti {ν : Fin ℓ → ℕ} {k : ℕ}
      (hm : ∀ u v : Fin ℓ, k ≤ u.1 → u < v → diag0 u.1 (ν u) < diag0 v.1 (ν v)) :
      ∀ u v : Fin ℓ, k ≤ u.1 → u ≤ v → ν v ≤ ν u := fun u v hku huv ↦ by
    suffices ∀ m, u.1 ≤ m → ∀ hm' : m < ℓ, ν ⟨m, hm'⟩ ≤ ν u from this v.1 huv v.2
    intro m hum; induction m, hum using Nat.le_induction with
    | base => intro _; exact (congrArg ν (Fin.ext rfl)).le
    | succ m _ ih =>
      intro hm1; have hlt := hm ⟨m, by omega⟩ ⟨m + 1, hm1⟩ (by dsimp; omega) (Nat.lt_succ_self m)
      rw [diag0_def, diag0_def] at hlt; dsimp at hlt; have := ih (by omega); omega
  intro k; induction k with
  | zero =>
    intro _; refine (fun hm ↦ ⟨hm, to_anti hm⟩) fun u v _ huv ↦ ?_
    simp only [TunnelHookCovering.nu_def, nuSeq_zero_eq, diag0_def, Nat.cast_zero, sub_zero]
    exact Int.ofNat_lt.mpr huv
  | succ k ih =>
    intro hk_lt; obtain ⟨hm_k, hanti_k⟩ := ih (Nat.le_of_lt hk_lt)
    have hstep (u : Fin ℓ) (hku : k + 1 ≤ u.1) : T.nu (k + 1) u =
        if u.1 ≤ T.termRow ⟨k, hk_lt⟩ then T.nu k ⟨u.1 - 1, by omega⟩ + 1 else T.nu k u := by
      rw [TunnelHookCovering.nu_def, nuSeq_succ_lt a T.termRow hk_lt, ← TunnelHookCovering.nu_def]
      exact nextNu_apply_gt a hanti_k (Fin.mk_lt_mk.mpr hku) (T.termRow ⟨k, hk_lt⟩)
    refine (fun hm ↦ ⟨hm, to_anti hm⟩) fun u v hku huv ↦ ?_
    have : u.1 < v.1 := huv; rw [diag0_def, diag0_def, hstep u hku, hstep v (by omega)]
    split_ifs with hu hv hv'
    · have h := hm_k ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩ (by dsimp; omega)
        (Fin.mk_lt_mk.mpr (by omega)); rw [diag0_def, diag0_def] at h; dsimp at h; omega
    · have h := hm_k ⟨u.1 - 1, by omega⟩ v (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))
      rw [diag0_def, diag0_def] at h; dsimp at h; omega
    · omega
    · have h := hm_k u v (by omega) huv; rw [diag0_def, diag0_def] at h; omega

/-- One-step recurrence for `T.nu` on rows strictly below `r`. -/
theorem nu_step_gt {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) (r u : Fin ℓ)
    (hru : r < u) : T.nu (r.1 + 1) u =
      if u.1 ≤ T.termRow r then T.nu r.1 ⟨u.1 - 1, by omega⟩ + 1 else T.nu r.1 u := by
  rw [TunnelHookCovering.nu_def, nuSeq_succ_lt a T.termRow r.2, ← TunnelHookCovering.nu_def]
  exact nextNu_apply_gt a (nu_strictMono_diag T r.1 r.2.le).2 hru (T.termRow r)

/-- Membership characterization for `T.hookCells r` when `T.nu r.1 r < a r`. -/
theorem mem_hookCells_iff_of_lt {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a)
    {r : Fin ℓ} (hnu : (T.nu r.1 r : ℤ) < a r) (x y : ℕ) :
    (x, y) ∈ T.hookCells r ↔ ∃ hx : x < ℓ,
      (x = r.1 ∧ T.nu r.1 r ≤ y ∧ (y : ℤ) < a r) ∨
      (r.1 < x ∧ x ≤ T.termRow r ∧ T.nu r.1 ⟨x, hx⟩ ≤ y ∧ y ≤ T.nu r.1 ⟨x - 1, by omega⟩) := by
  have hanti := (nu_strictMono_diag T r.1 r.2.le).2
  change (x, y) ∈ tunnelHookCells a (T.nu r.1) r (T.termRow r) ↔ _
  rw [mem_tunnelHookCells_iff]; refine exists_congr fun hx ↦ or_congr ?_ ?_
  · rw [rowCellsInStartRow_eq, ite_eq_right (by omega)]
    simp only [mem_image, mem_range, Prod.mk.injEq]
    exact and_congr_right fun hxr ↦ ⟨fun ⟨k, hk, _, hy⟩ ↦ by omega,
      fun ⟨h1, h2⟩ ↦ ⟨y - T.nu r.1 r, by omega, hxr.symm, by omega⟩⟩
  · refine and_congr_right fun hrx ↦ and_congr_right fun _ ↦ ?_
    rw [boundaryRowCells_of_anti a hanti hrx]; simp only [mem_image, mem_Icc, Prod.mk.injEq]
    exact ⟨fun ⟨z, hz, _, hy⟩ ↦ hy ▸ hz, fun hy ↦ ⟨y, hy, trivial, rfl⟩⟩

/-- Truncated integer shape `(a_0, ..., a_{k-1})` of the first `k` rows. -/
def truncShape {ℓ : ℕ} (a : Fin ℓ → ℤ) {k : ℕ} (hk : k ≤ ℓ) : Fin k → ℤ :=
  fun i ↦ a ⟨i.1, i.2.trans_le hk⟩
theorem truncShape_def {ℓ : ℕ} (a : Fin ℓ → ℤ) {k : ℕ} (hk : k ≤ ℓ) :
    truncShape a hk = fun i ↦ a ⟨i.1, i.2.trans_le hk⟩ := rfl
@[simp] theorem truncShape_apply {ℓ : ℕ} (a : Fin ℓ → ℤ) {k : ℕ} (hk : k ≤ ℓ) (i : Fin k) :
    truncShape a hk i = a ⟨i.1, i.2.trans_le hk⟩ := rfl

/-- The row-truncated tunnel hook covering $\hat T^k$ obtained by keeping rows `< k`
(`prop:THC-perm-comp-row-by-row`). -/
def hatTHC {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k : ℕ} (hk : k ≤ ℓ) :
    TunnelHookCovering (truncShape a hk) where
  termRow i := min (T.termRow ⟨i.1, i.2.trans_le hk⟩) (k - 1)
  row_le_termRow i := le_min (T.row_le_termRow ⟨i.1, i.2.trans_le hk⟩) (Nat.le_sub_one_of_lt i.2)
  termRow_lt i :=
    (min_le_right _ _).trans_lt (Nat.sub_lt (Nat.zero_le _ |>.trans_lt i.2) zero_lt_one)
  terminal_spec _ := (isTerminalCell_iff _ _ _ _).mpr rfl

@[simp] theorem hatTHC_termRow {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k : ℕ}
    (hk : k ≤ ℓ) (i : Fin k) :
    (hatTHC T hk).termRow i = min (T.termRow ⟨i.1, i.2.trans_le hk⟩) (k - 1) := rfl
@[simp] theorem hatTHC_self {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) :
    hatTHC T le_rfl = T := by
  ext i; rw [hatTHC_termRow]; exact min_eq_left (Nat.le_sub_one_of_lt (T.termRow_lt i))
theorem hatTHC_hatTHC {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ ℓ) :
    hatTHC (hatTHC T hk₂) hk₁ = hatTHC T (hk₁.trans hk₂) := by
  ext i; simp only [hatTHC_termRow, min_assoc]; congr 1
  exact min_eq_right (Nat.sub_le_sub_right hk₁ 1)

private lemma hatTHC_cells_step {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k : ℕ}
    (hk : k ≤ ℓ) (r : Fin k)
    (hnu : ∀ u : Fin k, (hatTHC T hk).nu r.1 u = T.nu r.1 ⟨u.1, u.2.trans_le hk⟩) :
    (hatTHC T hk).hookCells r =
      (T.hookCells ⟨r.1, r.2.trans_le hk⟩).filter (fun c ↦ c.1 < k) := by
  let rL : Fin ℓ := ⟨r.1, r.2.trans_le hk⟩
  have hantiT := (nu_strictMono_diag T r.1 rL.2.le).2
  have hantiH := (nu_strictMono_diag (hatTHC T hk) r.1 r.2.le).2
  ext ⟨x, y⟩; change (x, y) ∈ tunnelHookCells _ _ r _ ↔
    (x, y) ∈ (tunnelHookCells _ _ rL _).filter (·.1 < k)
  rw [mem_filter, mem_tunnelHookCells_iff, mem_tunnelHookCells_iff]
  refine ⟨fun ⟨hxk, h⟩ ↦ ⟨⟨hxk.trans_le hk, h.elim (fun ⟨hx, hs⟩ ↦ Or.inl ⟨hx, by
      rw [rowCellsInStartRow_eq, truncShape_apply, hnu r] at hs; exact hs⟩)
    fun ⟨hrx, hxp, hb⟩ ↦ Or.inr ⟨hrx, hxp.trans (min_le_left _ _), by
      rw [boundaryRowCells_of_anti _ hantiH hrx, hnu ⟨x, hxk⟩, hnu ⟨x - 1, by omega⟩] at hb
      dsimp only [rL] at *; rwa [boundaryRowCells_of_anti _ hantiT hrx]⟩⟩, hxk⟩,
    fun ⟨⟨_, h⟩, hxk⟩ ↦ ⟨hxk, h.elim (fun ⟨hx, hs⟩ ↦ Or.inl ⟨hx, by
      rw [rowCellsInStartRow_eq, truncShape_apply, hnu r]; exact hs⟩)
    fun ⟨hrx, hxp, hb⟩ ↦ Or.inr ⟨hrx, le_min hxp (Nat.le_sub_one_of_lt hxk), by
      dsimp only [rL] at hb; rw [boundaryRowCells_of_anti _ hantiH hrx, hnu ⟨x, hxk⟩,
        hnu ⟨x - 1, by omega⟩]
      rwa [boundaryRowCells_of_anti _ hantiT hrx] at hb⟩⟩⟩

/-- Grey row-length profiles of $\hat T^k$ agree identically with those of $T$ on rows `< k`. -/
theorem hatTHC_nu_eq {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k : ℕ} (hk : k ≤ ℓ)
    {m : ℕ} (hm : m ≤ k) (u : Fin k) :
    (hatTHC T hk).nu m u = T.nu m ⟨u.1, u.2.trans_le hk⟩ := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have hmk : m < k := Nat.lt_of_succ_le hm; have hmℓ : m < ℓ := hmk.trans_le hk
    rw [TunnelHookCovering.nu_def, TunnelHookCovering.nu_def, nuSeq_succ_lt _ _ hmk,
      nuSeq_succ_lt _ _ hmℓ, nextNu_apply, nextNu_apply, ← TunnelHookCovering.nu_def,
      ← TunnelHookCovering.nu_def, ih hmk.le u]
    change _ + (((hatTHC T hk).hookCells ⟨m, hmk⟩).filter (·.1 = u.1)).card =
      _ + ((T.hookCells ⟨m, hmℓ⟩).filter (·.1 = u.1)).card
    rw [hatTHC_cells_step T hk ⟨m, hmk⟩ (fun v ↦ ih hmk.le v), filter_filter]
    congr 3; ext c; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ u.2, h⟩⟩

/-- Every tunnel hook of $\hat T^k$ is the exact geometric restriction of the corresponding
tunnel hook of $T$ to rows `< k`. -/
theorem hatTHC_hookCells_eq_filter {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k : ℕ}
    (hk : k ≤ ℓ) (r : Fin k) :
    (hatTHC T hk).hookCells r =
      (T.hookCells ⟨r.1, r.2.trans_le hk⟩).filter (fun c ↦ c.1 < k) :=
  hatTHC_cells_step T hk r (fun u ↦ hatTHC_nu_eq T hk r.2.le u)

/-- Embed `Perm (Fin k)` into `Perm (Fin ℓ)` (`k ≤ ℓ`) by fixing indices `≥ k`. -/
def extendPerm {k ℓ : ℕ} (hk : k ≤ ℓ) (σ : Perm (Fin k)) : Perm (Fin ℓ) :=
  σ.viaFintypeEmbedding (Fin.castLEEmb hk)
theorem extendPerm_def {k ℓ : ℕ} (hk : k ≤ ℓ) (σ : Perm (Fin k)) :
    extendPerm hk σ = σ.viaFintypeEmbedding (Fin.castLEEmb hk) := rfl
@[simp] theorem extendPerm_apply_castLE {k ℓ : ℕ} (hk : k ≤ ℓ) (σ : Perm (Fin k)) (i : Fin k) :
    extendPerm hk σ (Fin.castLE hk i) = Fin.castLE hk (σ i) := by
  rw [extendPerm_def, ← Fin.castLEEmb_apply, viaFintypeEmbedding_apply_image, Fin.castLEEmb_apply]
@[simp] theorem extendPerm_apply_of_ge {k ℓ : ℕ} (hk : k ≤ ℓ) (σ : Perm (Fin k)) {x : Fin ℓ}
    (hx : k ≤ x.1) : extendPerm hk σ x = x :=
  viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨_, hj⟩ ↦ by
    have := congrArg Fin.val hj; dsimp at this; omega

/-- Sorted list `d_1 < ... < d_j` in `Fin (k + 1)` of diagonals of terminal cells in row `k`. -/
def rowTermDiagsFin {k : ℕ} {a : Fin (k + 1) → ℤ} (T : TunnelHookCovering a) :
    List (Fin (k + 1)) :=
  ((Finset.univ.filter fun r : Fin (k + 1) ↦ T.termRow r = k).image T.perm).sort (· ≤ ·)

/-- Sorted list `d_1 < ... < d_j` in `Fin ℓ` of diagonals of terminal cells in row `k` of
$\hat T^{k+1}$. -/
def rowTermDiags {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a) {k : ℕ} (hk : k + 1 ≤ ℓ) :
    List (Fin ℓ) := (rowTermDiagsFin (hatTHC T hk)).map (Fin.castLE hk)

private lemma sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hs := s.pairwise_sort (· ≤ ·); have hnd := s.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hs ⊢
  exact fun i j hi hj hij ↦ lt_of_le_of_ne (hs i j hi hj hij) fun heq ↦
    hij.ne ((List.Nodup.getElem_inj_iff hnd).mp heq)

private lemma formPerm_apply_of_consecutive {α : Type*} [DecidableEq α] [LinearOrder α]
    {L : List α} (hL : L.Pairwise (· < ·)) {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hxy : x < y)
    (hbet : ∀ z ∈ L, ¬ (x < z ∧ z < y)) : L.formPerm x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hij : i < j := by_contra fun hle ↦ by
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
    exacts [lt_irrefl _ hxy, lt_asymm hxy (List.pairwise_iff_getElem.mp hL j i hj hi hgt)]
  obtain rfl : j = i + 1 := by_contra fun hne ↦ by
    have hmid : i + 1 < j := lt_of_le_of_ne hij (Ne.symm hne)
    exact hbet L[i + 1] (List.getElem_mem _)
      ⟨List.pairwise_iff_getElem.mp hL i (i + 1) hi (hmid.trans hj) (Nat.lt_succ_self i),
        List.pairwise_iff_getElem.mp hL (i + 1) j (hmid.trans hj) hj hmid⟩
  exact List.formPerm_apply_lt_getElem L hL.nodup i hj

private lemma formPerm_apply_of_max_min {α : Type*} [DecidableEq α] [LinearOrder α]
    {L : List α} (hL : L.Pairwise (· < ·)) {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (hmax : ∀ z ∈ L, z ≤ x) (hmin : ∀ z ∈ L, y ≤ z) : L.formPerm x = y := by
  cases L with
  | nil => cases hx
  | cons a tl =>
    have hya : y = a := le_antisymm (hmin a List.mem_cons_self)
      ((List.mem_cons.mp hy).elim (·.symm.le) fun hyt ↦ (List.rel_of_pairwise_cons hL hyt).le)
    have hxl : x = (a :: tl).getLast (List.cons_ne_nil a tl) := le_antisymm (by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; rw [List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
      · simp [heq]
      · exact (List.pairwise_iff_getElem.mp hL i ((a :: tl).length - 1) hi (by simp) hlt).le)
      (hmax _ (List.getLast_mem _))
    rw [hxl, hya, List.formPerm_apply_getLast]

private lemma nu_last_step {k : ℕ} {a : Fin (k + 1) → ℤ} (T : TunnelHookCovering a)
    {m : ℕ} (hm : m < k) :
    T.nu (m + 1) (Fin.last k) = if T.termRow ⟨m, Nat.lt_succ_of_lt hm⟩ = k
      then T.nu m ⟨k - 1, by omega⟩ + 1 else T.nu m (Fin.last k) := by
  let r : Fin (k + 1) := ⟨m, Nat.lt_succ_of_lt hm⟩
  have hstep := nu_step_gt T r (Fin.last k) (Fin.mk_lt_mk.mpr hm)
  have htr : T.termRow r ≤ k := Nat.le_of_lt_succ (T.termRow_lt r)
  have hval : (Fin.last k).1 = k := Fin.val_last k
  change T.nu (r.1 + 1) (Fin.last k) = if T.termRow r = k
    then T.nu r.1 ⟨k - 1, by omega⟩ + 1 else T.nu r.1 (Fin.last k)
  by_cases h : T.termRow r = k
  · rw [ite_eq_left h, hstep, ite_eq_left (by rw [hval, h])]; simp only [Fin.val_last]
  · rw [ite_eq_right h, hstep, ite_eq_right (by rw [hval]; omega)]

private lemma nu_last_mono {k : ℕ} {a : Fin (k + 1) → ℤ} (T : TunnelHookCovering a)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ k) : T.nu s (Fin.last k) ≤ T.nu t (Fin.last k) := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    have htk : t < k := Nat.lt_of_succ_le ht
    refine (ih htk.le).trans ?_; rw [nu_last_step T htk]; split_ifs
    · have := (nu_strictMono_diag T t (by omega)).2 ⟨k - 1, by omega⟩ (Fin.last k)
        (by dsimp; omega) (Fin.mk_le_mk.mpr (by simp)); omega
    · exact le_rfl

private lemma nu_last_const_of_lt {k : ℕ} {a : Fin (k + 1) → ℤ} (T : TunnelHookCovering a)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ k)
    (hnone : ∀ u : ℕ, ∀ hu : u < t, s ≤ u →
      T.termRow ⟨u, Nat.lt_succ_of_lt (hu.trans_le ht)⟩ ≠ k) :
    T.nu t (Fin.last k) = T.nu s (Fin.last k) := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have htk : t < k := Nat.lt_of_succ_le ht
    rw [nu_last_step T htk, ite_eq_right (hnone t (Nat.lt_succ_self t) hst)]
    exact ih htk.le fun u hu hsu ↦ hnone u (Nat.lt_succ_of_lt hu) hsu

/-- Core step of **`prop:THC-perm-comp-row-by-row`** (Appendix A): for `T` on `k + 1` rows,
`T.perm = (rowTermDiagsFin T).formPerm * perm(\hat T^k)`. -/
theorem perm_eq_formPerm_mul_hatTHC {k : ℕ} {a : Fin (k + 1) → ℤ} (T : TunnelHookCovering a) :
    T.perm = (rowTermDiagsFin T).formPerm *
      ((hatTHC T (Nat.le_succ k)).perm).viaFintypeEmbedding Fin.castSuccEmb := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · ext i; omega
  let T₀ := hatTHC T (Nat.le_succ k); let π₀ := T₀.perm.viaFintypeEmbedding Fin.castSuccEmb
  let F := Finset.univ.filter fun r : Fin (k + 1) ↦ T.termRow r = k
  let D := F.image T.perm; let L := rowTermDiagsFin T
  have hL_pair : L.Pairwise (· < ·) := sort_pairwise_lt D
  have hmemL {x : Fin (k + 1)} : x ∈ L ↔ x ∈ D := Finset.mem_sort (· ≤ ·)
  have hlast_tr : T.termRow (Fin.last k) = k :=
    le_antisymm (Nat.le_of_lt_succ (T.termRow_lt _)) (T.row_le_termRow (Fin.last k))
  have hlast_F : Fin.last k ∈ F := mem_filter.mpr ⟨mem_univ _, hlast_tr⟩
  have hperm_last {r : Fin (k + 1)} (hr : T.termRow r = k) :
      ((T.perm r : ℕ) : ℤ) = (k : ℤ) - (T.nu r.1 (Fin.last k) : ℤ) := by
    rw [T.perm_apply r, diag0_def, TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def,
      congrArg (T.nu r.1) (Fin.ext hr : (⟨T.termRow r, T.termRow_lt r⟩ : Fin (k + 1)) = Fin.last k),
      hr]
  ext i : 1; rw [Perm.mul_apply]; cases i using Fin.lastCases with
  | last =>
    rw [show π₀ (Fin.last k) = Fin.last k from
      viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj]
    let r_min := F.min' ⟨Fin.last k, hlast_F⟩; have hr_min_F : r_min ∈ F := min'_mem F _
    have hr_min_nu : T.nu r_min.1 (Fin.last k) = 0 := by
      rw [nu_last_const_of_lt T (Nat.zero_le r_min.1) (Fin.is_le r_min) fun u hu _ htr ↦
        not_lt_of_ge (min'_le F ⟨u, Nat.lt_succ_of_lt (hu.trans_le (Fin.is_le r_min))⟩
          (mem_filter.mpr ⟨mem_univ _, htr⟩)) hu]; rfl
    have hlast_memD : Fin.last k ∈ D := mem_image.mpr ⟨r_min, hr_min_F, Fin.ext (by
      have hp := hperm_last (mem_filter.mp hr_min_F).2; rw [hr_min_nu] at hp; dsimp at hp ⊢; omega)⟩
    rw [formPerm_apply_of_max_min hL_pair (hmemL.mpr hlast_memD)
      (hmemL.mpr (mem_image_of_mem T.perm hlast_F)) (fun z _ ↦ Fin.le_last z) fun z hz ↦ ?_]
    obtain ⟨r, hrF, rfl⟩ := mem_image.mp (hmemL.mp hz)
    have h1 := hperm_last (mem_filter.mp hrF).2; have h2 := hperm_last hlast_tr
    have := nu_last_mono T (Fin.is_le r) le_rfl; rw [Fin.val_last] at h2; rw [Fin.le_def]; omega
  | cast j =>
    have hπ₀ : π₀ j.castSucc = (T₀.perm j).castSucc := by
      rw [← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image, Fin.castSuccEmb_apply]
    by_cases htr : T.termRow j.castSucc = k
    · let S := Finset.univ.filter fun r : Fin (k + 1) ↦ j.castSucc < r ∧ T.termRow r = k
      have hSne : S.Nonempty := ⟨Fin.last k, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_last j,
        hlast_tr⟩⟩
      let m₀ := S.min' hSne; have hm₀S : m₀ ∈ S := min'_mem S hSne
      have hm₀_tr : T.termRow m₀ = k := (mem_filter.mp hm₀S).2.2
      have hconst : T.nu m₀.1 (Fin.last k) = T.nu (j.1 + 1) (Fin.last k) :=
        nu_last_const_of_lt T (mem_filter.mp hm₀S).2.1 (Fin.is_le m₀) fun u hu hju htru ↦
          not_lt_of_ge (min'_le S ⟨u, Nat.lt_succ_of_lt (hu.trans_le (Fin.is_le m₀))⟩
            (mem_filter.mpr ⟨mem_univ _, Fin.mk_lt_mk.mpr hju, htru⟩)) hu
      have hπ₀_val : ((π₀ j.castSucc : ℕ) : ℤ) = (k : ℤ) - (T.nu (j.1 + 1) (Fin.last k) : ℤ) := by
        rw [hπ₀, Fin.val_castSucc, T₀.perm_apply j, diag0_def, TunnelHookCovering.termCol_def,
          ← TunnelHookCovering.nu_def]
        have htr₀ : T₀.termRow j = k - 1 := by
          rw [hatTHC_termRow]; change min (T.termRow j.castSucc) (k - 1) = k - 1; omega
        rw [(hatTHC_nu_eq T (Nat.le_succ k) j.2.le ⟨T₀.termRow j, T₀.termRow_lt j⟩).trans
          (congrArg (T.nu j.1) (Fin.ext htr₀ :
            (⟨T₀.termRow j, (T₀.termRow_lt j).trans_le (Nat.le_succ k)⟩ : Fin (k + 1)) =
            ⟨k - 1, by omega⟩)), htr₀, nu_last_step T j.2]
        have htr' : T.termRow ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = k := htr
        simp only [htr', ↓reduceIte]; omega
      have hπ₀_eq : π₀ j.castSucc = T.perm m₀ := Fin.ext (by
        have hm := hperm_last hm₀_tr; rw [hconst] at hm; omega)
      have hxy : π₀ j.castSucc < T.perm j.castSucc := by
        have hj_val := hperm_last htr; have hstep := nu_last_step T j.2
        have htr' : T.termRow ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = k := htr
        simp only [htr', ↓reduceIte] at hstep
        have := (nu_strictMono_diag T j.1 (Nat.le_succ_of_le j.2.le)).2 ⟨k - 1, by omega⟩
          (Fin.last k) (by dsimp; omega) (Fin.mk_le_mk.mpr (by simp))
        rw [Fin.lt_def]; rw [Fin.val_castSucc] at hj_val; omega
      rw [formPerm_apply_of_consecutive hL_pair
        (hmemL.mpr (hπ₀_eq ▸ mem_image_of_mem T.perm (mem_filter.mpr ⟨mem_univ _, hm₀_tr⟩)))
        (hmemL.mpr (mem_image_of_mem T.perm (mem_filter.mpr ⟨mem_univ _, htr⟩))) hxy]
      rintro z hz ⟨hxz, hzy⟩; obtain ⟨r, hrF, rfl⟩ := mem_image.mp (hmemL.mp hz)
      have hr_tr := (mem_filter.mp hrF).2; have hr_val := hperm_last hr_tr
      rcases le_or_gt r j.castSucc with hr_le | hr_gt
      · have := nu_last_mono T (show r.1 ≤ j.1 from hr_le) j.2.le
        have hj_val := hperm_last htr
        rw [Fin.val_castSucc] at hj_val; rw [Fin.lt_def] at hzy; omega
      · have hm₀_le : m₀.1 ≤ r.1 := min'_le S r (mem_filter.mpr ⟨mem_univ _, hr_gt, hr_tr⟩)
        have := nu_last_mono T hm₀_le (Fin.is_le r)
        have hm_val := hperm_last hm₀_tr; rw [hπ₀_eq, Fin.lt_def] at hxz; omega
    · have htr₀ : T₀.termRow j = T.termRow j.castSucc := by
        rw [hatTHC_termRow]
        exact min_eq_left (Nat.le_sub_one_of_lt
          (lt_of_le_of_ne (Nat.le_of_lt_succ (T.termRow_lt j.castSucc)) htr))
      have hπ₀_eq : π₀ j.castSucc = T.perm j.castSucc := Fin.ext (by
        rw [hπ₀, Fin.val_castSucc]; have h1 := T₀.perm_apply j; have h2 := T.perm_apply j.castSucc
        rw [diag0_def, TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def] at h1 h2
        have hnu := (hatTHC_nu_eq T (Nat.le_succ k) j.2.le ⟨T₀.termRow j, T₀.termRow_lt j⟩).trans
          (congrArg (T.nu j.1) (Fin.ext htr₀ : (⟨T₀.termRow j, _⟩ : Fin (k + 1)) =
            ⟨T.termRow j.castSucc, T.termRow_lt j.castSucc⟩))
        change ((T₀.perm j : ℕ) : ℤ) = (T₀.termRow j : ℤ) - (T₀.nu j.1 ⟨T₀.termRow j, _⟩ : ℤ) at h1
        rw [hnu, htr₀] at h1; rw [Fin.val_castSucc] at h2; omega)
      rw [hπ₀_eq, List.formPerm_apply_of_notMem fun hm ↦ by
        obtain ⟨r, hrF, heq⟩ := mem_image.mp (hmemL.mp hm)
        exact htr (T.perm.injective heq ▸ (mem_filter.mp hrF).2)]

private lemma viaEmb_formPerm {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (e : α ↪ β) (l : List α) :
    l.formPerm.viaFintypeEmbedding e = (l.map e).formPerm := by
  induction l with
  | nil => exact (viaEmbHom e).map_one
  | cons x tl ih => cases tl with
    | nil =>
      rw [List.map_cons, List.map_nil, List.formPerm_singleton, List.formPerm_singleton]
      exact (viaEmbHom e).map_one
    | cons y rest =>
      rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons]
      change (viaEmbHom e) (Equiv.swap x y * (y :: rest).formPerm) = _; rw [map_mul]
      change (Equiv.swap x y).viaFintypeEmbedding e * (y :: rest).formPerm.viaFintypeEmbedding e = _
      rw [ih]; congr 1; ext z; by_cases hz : z ∈ Set.range e
      · rcases hz with ⟨a, rfl⟩
        rw [viaFintypeEmbedding_apply_image, Equiv.swap_apply_def, Equiv.swap_apply_def]
        simp only [e.injective.eq_iff]; split_ifs <;> rfl
      · rw [viaFintypeEmbedding_apply_notMem_range _ _ hz, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hz ⟨x, h.symm⟩) (fun h ↦ hz ⟨y, h.symm⟩)]

/-- **`prop:THC-perm-comp-row-by-row`**: for any tunnel hook covering `T` of length `ℓ` and
`k + 1 ≤ ℓ`, $\mathrm{perm}(\hat T^{k+1}) = (d_1, \dots, d_j) \mathrm{perm}(\hat T^k)$. -/
theorem perm_hatTHC_succ_eq_formPerm_mul {ℓ : ℕ} {a : Fin ℓ → ℤ} (T : TunnelHookCovering a)
    {k : ℕ} (hk : k + 1 ≤ ℓ) :
    extendPerm hk (hatTHC T hk).perm =
      (rowTermDiags T hk).formPerm * extendPerm (Nat.le_of_succ_le hk)
        (hatTHC T (Nat.le_of_succ_le hk)).perm := by
  have hstep := perm_eq_formPerm_mul_hatTHC (hatTHC T hk)
  rw [hatTHC_hatTHC T (Nat.le_succ k) hk] at hstep
  have hcomp (σ : Perm (Fin k)) : extendPerm hk (σ.viaFintypeEmbedding Fin.castSuccEmb) =
      extendPerm (Nat.le_of_succ_le hk) σ := by
    ext x; by_cases hxk : x.1 < k
    · let j : Fin k := ⟨x.1, hxk⟩
      have hl : extendPerm hk (σ.viaFintypeEmbedding Fin.castSuccEmb) x =
          Fin.castLE hk (σ j).castSucc := by
        rw [show x = Fin.castLE hk j.castSucc from Fin.ext rfl, extendPerm_apply_castLE,
          ← Fin.castSuccEmb_apply, viaFintypeEmbedding_apply_image]; rfl
      have hr : extendPerm (Nat.le_of_succ_le hk) σ x =
          Fin.castLE (Nat.le_of_succ_le hk) (σ j) := by
        rw [show x = Fin.castLE (Nat.le_of_succ_le hk) j from Fin.ext rfl, extendPerm_apply_castLE]
      rw [hl, hr]; rfl
    · rw [extendPerm_apply_of_ge _ _ (not_lt.mp hxk)]; by_cases hxk1 : x.1 = k
      · rw [show x = Fin.castLE hk (Fin.last k) from Fin.ext hxk1, extendPerm_apply_castLE,
          viaFintypeEmbedding_apply_notMem_range _ _ fun ⟨j, hj⟩ ↦ (Fin.castSucc_lt_last j).ne hj]
      · rw [extendPerm_apply_of_ge _ _ (by omega)]
  change (viaEmbHom (Fin.castLEEmb hk)) (hatTHC T hk).perm = _
  rw [hstep, map_mul, ← hcomp]
  congr 1; exact viaEmb_formPerm (Fin.castLEEmb hk) (rowTermDiagsFin (hatTHC T hk))

/-- Iterated row-by-row cycle factorization of `T.perm` from row `ℓ - 1` down to row `0`. -/
theorem TunnelHookCovering.perm_eq_prod_rowTermDiags {ℓ : ℕ} {a : Fin ℓ → ℤ}
    (T : TunnelHookCovering a) :
    T.perm = ((List.finRange ℓ).reverse.map fun r : Fin ℓ ↦
      (rowTermDiags T r.2).formPerm).prod := by
  have hind : ∀ k : ℕ, ∀ hk : k ≤ ℓ, extendPerm hk (hatTHC T hk).perm =
      ((((List.finRange ℓ).take k).reverse).map fun r : Fin ℓ ↦
        (rowTermDiags T r.2).formPerm).prod := by
    intro k; induction k with
    | zero => intro hk; ext x; rw [extendPerm_apply_of_ge hk _ (Nat.zero_le _)]; simp
    | succ k ih =>
      intro hk
      rw [perm_hatTHC_succ_eq_formPerm_mul T hk, ih (Nat.le_of_succ_le hk),
        show (List.finRange ℓ).take (k + 1) = (List.finRange ℓ).take k ++ [⟨k, hk⟩] by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]; simp,
        List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.prod_cons]
  have hfull := hind ℓ le_rfl; rw [List.take_of_length_le (by simp)] at hfull
  refine (Eq.symm ?_).trans hfull
  have h1 : (hatTHC T le_rfl).perm = T.perm := congrArg TunnelHookCovering.perm (hatTHC_self T)
  ext x; have h2 := congrArg Fin.val (extendPerm_apply_castLE le_rfl (hatTHC T le_rfl).perm x)
  dsimp at h2; rw [h2, h1]

end THCRowByRow

/-! ### Concrete THC Witness -/

section THCWitness

/-- Concrete THC of shape $\alpha = [2, 3, 2, 1]$ with terminal rows `![1, 3, 2, 3]` and 0-based
permutation `[1, 3, 0, 2]` (1-based `[2, 4, 1, 3]`, paper lines 2662–2707 & 2808–3020). -/
def thcWitness2321 : THC [(2 : ℕ+), 3, 2, 1] :=
  ⟨![1, 3, 2, 3], fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
    fun _ ↦ (isTerminalCell_iff _ _ _ _).mpr rfl⟩

private lemma thcW_perm_aux {m : ℕ} {hm : m ≤ 4}
    (T : TunnelHookCovering (truncShape (fun i : Fin 4 ↦ (([(2 : ℕ+), 3, 2, 1][i].val) : ℤ)) hm))
    (vals nuVals : Fin m → ℕ)
    (hnu : ∀ i : Fin m, T.nu i.1 ⟨T.termRow i, T.termRow_lt i⟩ = nuVals i)
    (heq : ∀ i : Fin m, ((T.termRow i : ℕ) : ℤ) - (nuVals i : ℤ) = (vals i : ℤ))
    (i : Fin m) : (T.perm i : ℕ) = vals i := Int.ofNat.inj <| by
  have hp := T.perm_apply i
  rw [diag0_def, TunnelHookCovering.termCol_def, ← TunnelHookCovering.nu_def, hnu i, heq i] at hp
  exact hp

private lemma thcW_row {k : ℕ} (hk : k + 1 ≤ 4) {s : Finset (Fin (k + 1))}
    {l : List (Fin (k + 1))}
    (hs : (Finset.univ.filter fun r : Fin (k + 1) ↦
        (hatTHC thcWitness2321 hk).termRow r = k).image (hatTHC thcWitness2321 hk).perm = s)
    (hpair : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ s) :
    rowTermDiags thcWitness2321 hk = l.map (Fin.castLE hk) := by
  have hsort : s.sort (· ≤ ·) = l := List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
    (s.pairwise_sort _) (hpair.imp le_of_lt) ((List.perm_ext_iff_of_nodup (s.sort_nodup _)
      hpair.nodup).mpr fun x ↦ (Finset.mem_sort (· ≤ ·)).trans (hmem x).symm)
  rw [rowTermDiags, rowTermDiagsFin, hs, hsort]

/-- Verification of cycle decomposition and row-by-row factorization on `thcWitness2321`. -/
theorem thcWitness2321_spec :
    (∀ i : Fin 4, (thcWitness2321.perm i : ℕ) = ![1, 3, 0, 2] i) ∧
    (rowTermDiags thcWitness2321 (by decide : 1 ≤ 4) = [0] ∧
      rowTermDiags thcWitness2321 (by decide : 2 ≤ 4) = [0, 1] ∧
      rowTermDiags thcWitness2321 (by decide : 3 ≤ 4) = [0, 2] ∧
      rowTermDiags thcWitness2321 (by decide : 4 ≤ 4) = [2, 3]) ∧
    thcWitness2321.perm = ((List.finRange 4).reverse.map fun r : Fin 4 ↦
      (rowTermDiags thcWitness2321 r.2).formPerm).prod := by
  have hp4 (i : Fin 4) : (thcWitness2321.perm i : ℕ) = ![1, 3, 0, 2] i := by
    have := thcW_perm_aux (hatTHC thcWitness2321 (by decide : 4 ≤ 4)) ![1, 3, 0, 2] ![0, 0, 2, 1]
      (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide) i
    rwa [hatTHC_self] at this
  have hp1 : ((hatTHC thcWitness2321 (by decide : 1 ≤ 4)).perm 0 : ℕ) = 0 :=
    thcW_perm_aux (hatTHC thcWitness2321 (by decide : 1 ≤ 4)) ![0] ![0]
      (fun j ↦ by fin_cases j; decide) (fun j ↦ by fin_cases j; decide) 0
  have hp2 (i : Fin 2) : ((hatTHC thcWitness2321 (by decide : 2 ≤ 4)).perm i : ℕ) = ![1, 0] i :=
    thcW_perm_aux (hatTHC thcWitness2321 (by decide : 2 ≤ 4)) ![1, 0] ![0, 1]
      (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide) i
  have hp3 (i : Fin 3) :
      ((hatTHC thcWitness2321 (by decide : 3 ≤ 4)).perm i : ℕ) = ![1, 2, 0] i :=
    thcW_perm_aux (hatTHC thcWitness2321 (by decide : 3 ≤ 4)) ![1, 2, 0] ![0, 0, 2]
      (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide) i
  have h0 : rowTermDiags thcWitness2321 (by decide : 1 ≤ 4) = [0] := by
    have hf : (Finset.univ.filter fun r : Fin 1 ↦
        (hatTHC thcWitness2321 (by decide : 1 ≤ 4)).termRow r = 0) = {0} := by
      ext r; fin_cases r; decide
    have h01 : (hatTHC thcWitness2321 (by decide : 1 ≤ 4)).perm 0 = 0 := Fin.ext hp1
    rw [thcW_row (by decide : 1 ≤ 4) (s := {0}) (l := [0])
      (by rw [hf, image_singleton, h01]) (by decide) (fun _ ↦ by simp)]; decide
  have h1 : rowTermDiags thcWitness2321 (by decide : 2 ≤ 4) = [0, 1] := by
    have hf : (Finset.univ.filter fun r : Fin 2 ↦
        (hatTHC thcWitness2321 (by decide : 2 ≤ 4)).termRow r = 1) = {0, 1} := by
      ext r; fin_cases r <;> decide
    have h20 : (hatTHC thcWitness2321 (by decide : 2 ≤ 4)).perm 0 = 1 := Fin.ext (hp2 0)
    have h21 : (hatTHC thcWitness2321 (by decide : 2 ≤ 4)).perm 1 = 0 := Fin.ext (hp2 1)
    rw [thcW_row (by decide : 2 ≤ 4) (s := {0, 1}) (l := [0, 1])
      (by rw [hf, image_insert, image_singleton, h20, h21, Finset.pair_comm])
      (by decide) (fun _ ↦ by simp)]; decide
  have h2 : rowTermDiags thcWitness2321 (by decide : 3 ≤ 4) = [0, 2] := by
    have hf : (Finset.univ.filter fun r : Fin 3 ↦
        (hatTHC thcWitness2321 (by decide : 3 ≤ 4)).termRow r = 2) = {1, 2} := by
      ext r; fin_cases r <;> decide
    have h31 : (hatTHC thcWitness2321 (by decide : 3 ≤ 4)).perm 1 = 2 := Fin.ext (hp3 1)
    have h32 : (hatTHC thcWitness2321 (by decide : 3 ≤ 4)).perm 2 = 0 := Fin.ext (hp3 2)
    rw [thcW_row (by decide : 3 ≤ 4) (s := {0, 2}) (l := [0, 2])
      (by rw [hf, image_insert, image_singleton, h31, h32, Finset.pair_comm])
      (by decide) (fun _ ↦ by simp)]; decide
  have h3 : rowTermDiags thcWitness2321 (by decide : 4 ≤ 4) = [2, 3] := by
    have hf : (Finset.univ.filter fun r : Fin 4 ↦
        (hatTHC thcWitness2321 (by decide : 4 ≤ 4)).termRow r = 3) = {1, 3} := by
      ext r; fin_cases r <;> decide
    have h41 : (hatTHC thcWitness2321 (by decide : 4 ≤ 4)).perm 1 = 3 := by
      rw [hatTHC_self]; exact Fin.ext (hp4 1)
    have h43 : (hatTHC thcWitness2321 (by decide : 4 ≤ 4)).perm 3 = 2 := by
      rw [hatTHC_self]; exact Fin.ext (hp4 3)
    rw [thcW_row (by decide : 4 ≤ 4) (s := {2, 3}) (l := [2, 3])
      (by rw [hf, image_insert, image_singleton, h41, h43, Finset.pair_comm])
      (by decide) (fun _ ↦ by simp)]; decide
  exact ⟨hp4, ⟨h0, h1, h2, h3⟩, thcWitness2321.perm_eq_prod_rowTermDiags⟩


end THCWitness

end Papers.arxiv_2511_18156
