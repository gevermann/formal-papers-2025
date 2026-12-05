module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import Papers.arxiv_2510_16278.ColumnRowPolytopes
public import Papers.arxiv_2510_16278.Cones
public import Papers.arxiv_2510_16278.Defs
public import Papers.arxiv_2510_16278.RobinsonTaulbee
public import TauCeti.Combinatorics.Young.Kostka

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions

/-!
# Hook-Partition Feasibility and the Clausen–Meier / Dvir Bound

Formalization of Section 6 (`\label{teor:cdm}` and the Clausen–Meier / Dvir corollary including
`\label{ecua:young-escuadra}`) of *On the computation of Kronecker coefficients I: column-row
polytopes* (`arXiv:2510.16278`) under standard Lean axioms. Section 7 is formalized separately
in `PolytopeDimBounds.lean`.

## Main declarations

* `Papers.arxiv_2510_16278.rowLen_zero_le_partInterSize_of_nonempty_crPolytope`:
  necessary condition $\nu_1 \le |\lambda \cap \mu|$ for nonemptiness of
  $\mathrm{CR}(\lambda, \mu; \nu)$.
* `Papers.arxiv_2510_16278.intPointCount_crPolytope_hook_pos`:
  feasibility `# CR(lam, mu; zeta) > 0` for hook partitions $\zeta = (k, 1^\ell)$ with
  $k \le |\lambda \cap \mu|$.
* `Papers.arxiv_2510_16278.intPointCount_crPolytope_eq_sum_kostkaNumber_mul_spechtKroneckerCoeff`,
  `Papers.arxiv_2510_16278.rowLen_zero_le_partInterSize_of_spechtKroneckerCoeff_pos`,
  `Papers.arxiv_2510_16278.exists_spechtKroneckerCoeff_pos_rowLen_zero_eq_partInterSize`:
  Clausen–Meier / Dvir corollary characterizing $\max \{\nu_1 \mid g(\lambda, \mu, \nu) > 0\} =
  |\lambda \cap \mu|$.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{teor:cdm}` (1)–(2): `rowLen_zero_le_partInterSize_of_nonempty_crPolytope`,
  `intPointCount_crPolytope_hook_pos`.
* Clausen–Meier / Dvir Corollary (1)–(2) & `\label{ecua:young-escuadra}`:
  `rowLen_zero_le_partInterSize_of_spechtKroneckerCoeff_pos`,
  `intPointCount_crPolytope_eq_sum_kostkaNumber_mul_spechtKroneckerCoeff`,
  `exists_spechtKroneckerCoeff_pos_rowLen_zero_eq_partInterSize`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### Hook-partition feasibility and intersection bound (`teor:cdm`) -/

section HookFeasibility

private lemma nonempty_crPolytope_hook_zero_self {n : ℕ} (lam zeta : n.Partition)
    (hrow0 : (YoungDiagram.ofPartition zeta).rowLen 0 = n) :
    0 < intPointCount (crPolytope lam lam (partVec zeta)) := by
  by_cases hn : n = 0
  · subst hn
    have h0 : lam.parts.card = 0 := by
      by_contra hne
      have hp : 0 < lam.parts.card := Nat.pos_of_ne_zero hne
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hp⟩ : Fin _))).trans_eq (sum_partVec lam)
      have := partVec_pos lam ⟨0, hp⟩; omega
    have hz : zeta.parts.card = 0 := by
      by_contra hne
      have hp : 0 < zeta.parts.card := Nat.pos_of_ne_zero hne
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hp⟩ : Fin _))).trans_eq (sum_partVec zeta)
      have := partVec_pos zeta ⟨0, hp⟩; omega
    have hm : (0 : Tensor3 lam.parts.card lam.parts.card zeta.parts.card ℝ) ∈
        crPolytope lam lam (partVec zeta) := by
      rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
        mem_marginalAffineSpace_iff]
      refine ⟨⟨funext fun i ↦ Fin.elim0 ⟨i.1, by omega⟩,
        funext fun j ↦ Fin.elim0 ⟨j.1, by omega⟩,
        funext fun k ↦ Fin.elim0 ⟨k.1, by omega⟩⟩, zero_mem_crCone _ _ _⟩
    rw [intPointCount_def, Nat.card_pos_iff]
    exact ⟨⟨⟨0, hm, isIntTensor_iff.mpr fun _ _ _ ↦ ⟨0, by simp⟩⟩⟩, inferInstance⟩
  · have hzp : zeta.parts.card = 1 := by
      have hpos : 0 < zeta.parts.card := by
        by_contra h0
        have hcol := (YoungDiagram.colLen_zero_ofPartition zeta).trans (Nat.eq_zero_of_not_pos h0)
        have hrow := (YoungDiagram.ofPartition zeta).rowLen_eq_zero_of_colLen_le hcol.le (i := 0)
        omega
      by_contra hne
      have hgt : 1 < zeta.parts.card := lt_of_le_of_ne hpos (Ne.symm hne)
      let k0 : Fin zeta.parts.card := ⟨0, hpos⟩
      let k1 : Fin zeta.parts.card := ⟨1, hgt⟩
      have hsum := Finset.add_sum_erase Finset.univ (partVec zeta) (Finset.mem_univ k0)
      rw [sum_partVec zeta, partVec_apply,
        show (YoungDiagram.ofPartition zeta).rowLen 0 = n from hrow0] at hsum
      have hk1 : k1 ∈ Finset.univ.erase k0 :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k0, k1]), Finset.mem_univ _⟩
      have hle := Finset.single_le_sum (f := partVec zeta)
        (fun _ _ ↦ Nat.zero_le _) hk1
      have := partVec_pos zeta k1; omega
    let p := lam.parts.card
    have hp0 : 0 < p := by
      by_contra h0
      have hp_eq : lam.parts.card = 0 := Nat.eq_zero_of_not_pos h0
      have hsum0 : (∑ i : Fin lam.parts.card, partVec lam i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
      have := sum_partVec lam; omega
    let diff (d : ℕ) : ℕ :=
      if hd : d < p then partVec lam ⟨d, hd⟩ -
        if hd1 : d + 1 < p then partVec lam ⟨d + 1, hd1⟩ else 0 else 0
    let A : Tensor3 p p zeta.parts.card ℕ := fun _ ↦ Matrix.of fun i j ↦ diff (i.1 + j.1)
    have hdiff_tele (a : ℕ) (ha : a ≤ p) :
        (∑ u ∈ Finset.Ico a p, diff u) = if h : a < p then partVec lam ⟨a, h⟩ else 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
      induction d generalizing a with
      | zero =>
        rw [show a = p by omega, Finset.Ico_self, Finset.sum_empty,
          dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl p)]
      | succ d ih =>
        have hap : a < p := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hap, ih (a + 1) (by omega) (by omega)]
        simp only [diff, dite_eq_left_of_eq_true (eq_true hap)]
        by_cases ha1 : a + 1 < p
        · have hanti : partVec lam ⟨a + 1, ha1⟩ ≤ partVec lam ⟨a, hap⟩ :=
            antitone_partVec lam (Fin.mk_le_mk.mpr (Nat.le_succ a))
          simp only [dite_eq_left_of_eq_true (eq_true ha1)]; omega
        · simp [ha1]
    have hrow_A (i : Fin p) : (∑ j : Fin p, A ⟨0, by omega⟩ i j) = partVec lam i := by
      have hbij : (∑ j : Fin p, A ⟨0, by omega⟩ i j) = ∑ u ∈ Finset.Ico i.1 p, diff u := by
        calc (∑ j : Fin p, A ⟨0, by omega⟩ i j)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ i.1 + j.1 < p), diff (i.1 + j.1) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [A, Matrix.of_apply, diff]; split_ifs <;> rfl
          _ = ∑ u ∈ Finset.Ico i.1 p, diff u := Finset.sum_bij (fun j _ ↦ i.1 + j.1)
                (fun j hj ↦ Finset.mem_Ico.mpr
                  ⟨Nat.le_add_right _ _, (Finset.mem_filter.mp hj).2⟩)
                (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
                (fun u hu ↦ ⟨⟨u - i.1, by have := Finset.mem_Ico.mp hu; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
                  by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
                fun _ _ ↦ rfl
      rw [hbij, hdiff_tele i.1 i.isLt.le, dite_eq_left_of_eq_true (eq_true i.isLt)]
    let X : Tensor3 p p zeta.parts.card ℝ := natToRealTensor A
    have hX_val (k : Fin zeta.parts.card) (i j : Fin p) : X k i j = (diff (i.1 + j.1) : ℝ) := by
      simp [X, A]
    have hX0 : ∀ k i j, 0 ≤ X k i j := fun _ _ _ ↦ by
      simp [X, Nat.cast_nonneg]
    have hvanX : SatisfiesVanishing X := by
      rw [satisfiesVanishing_iff_entries]
      refine ⟨fun k i j h ↦ ?_, fun k i j h ↦ ?_⟩ <;>
        (have hk0 : k.1 = 0 := by omega
         obtain rfl : k = ⟨0, hzp ▸ zero_lt_one⟩ := Fin.ext hk0
         simp only [zero_add, mul_one] at h
         simp [hX_val, diff, show ¬ i.1 + j.1 < p by omega])
    have hpc : p * zeta.parts.card = p := by rw [hzp, mul_one]
    have hcolX : SatisfiesColIneq X := by
      rw [satisfiesColIneq_iff, matrixColIneq_iff]; intro j hj i hi1 hij
      have hj' : j + 1 < p := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have hij' : i + j < p := hpc ▸ hij
      refine le_of_eq (Finset.sum_bij
        (fun k hk ↦ (⟨k.1 + 1, by simp only [Finset.mem_filter] at hk; omega⟩ :
          Fin (p * zeta.parts.card)))
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h))
        (fun k' hk' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          exact ⟨⟨k'.1 - 1, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by dsimp; omega)⟩)
        fun k hk ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk2 : k.1 + j + 1 < p := by omega
      have hkp : k.1 < p := by omega
      have hk1p : k.1 + 1 < p := by omega
      simp only [matCol_apply, hX_val, Nat.mod_eq_of_lt hkp, Nat.mod_eq_of_lt hk1p]; ring_nf
    have hrowX : SatisfiesRowIneq X := by
      rw [satisfiesRowIneq_iff, matrixRowIneq_iff]; intro i hi j hj1 hji
      have hi' : i + 1 < p := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hji' : j + i < p := hpc ▸ hji
      refine le_of_eq (Finset.sum_bij
        (fun l hl ↦ (⟨l.1 + 1, by simp only [Finset.mem_filter] at hl; omega⟩ :
          Fin (p * zeta.parts.card)))
        (fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega)
        (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h))
        (fun l' hl' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
          exact ⟨⟨l'.1 - 1, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            Fin.ext (by dsimp; omega)⟩)
        fun l hl ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hl2 : l.1 + i + 1 < p := by omega
      have hlp : l.1 < p := by omega
      have hl1p : l.1 + 1 < p := by omega
      simp only [matRow_apply, hX_val, Nat.mod_eq_of_lt hlp, Nat.mod_eq_of_lt hl1p]; ring_nf
    have hm_X : X ∈ crPolytope lam lam (partVec zeta) := by
      rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
        mem_marginalAffineSpace_iff, mem_crCone_iff]
      refine ⟨⟨funext fun i ↦ ?_, funext fun j ↦ ?_, funext fun k ↦ ?_⟩,
        hX0, hvanX, hcolX, hrowX⟩
      · rw [rowMarginal_apply]
        have : ∀ k : Fin zeta.parts.card, k = ⟨0, by omega⟩ := fun k ↦ Fin.ext (by omega)
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk ↦ absurd (this k) hk)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [X, natToRealTensor_apply]; exact_mod_cast hrow_A i
      · rw [colMarginal_apply]
        have : ∀ k : Fin zeta.parts.card, k = ⟨0, by omega⟩ := fun k ↦ Fin.ext (by omega)
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk ↦ absurd (this k) hk)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hsym : ∑ i : Fin p, A ⟨0, by omega⟩ i j = ∑ i : Fin p, A ⟨0, by omega⟩ j i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [A, Nat.add_comm]
        simp only [X, natToRealTensor_apply]; exact_mod_cast hsym.trans (hrow_A j)
      · obtain rfl : k = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [levelMarginal_apply]
        have hsumA : ∑ i : Fin p, ∑ j : Fin p, A ⟨0, by omega⟩ i j = n := by
          simp_rw [hrow_A]; exact sum_partVec lam
        have hzk : partVec zeta ⟨0, by omega⟩ = n := by rw [partVec_apply, hrow0]
        simp only [X, natToRealTensor_apply]; rw [hzk]; exact_mod_cast hsumA
    rw [intPointCount_def, Nat.card_pos_iff]
    exact ⟨⟨⟨X, hm_X, isIntTensor_natToRealTensor A⟩⟩, inferInstance⟩

private lemma exists_subDiagram_of_le_card (D : YoungDiagram) {k : ℕ} (hk : k ≤ D.card) :
    ∃ ρ : YoungDiagram, ρ ≤ D ∧ ρ.card = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing D with
  | zero => exact ⟨D, le_rfl, by omega⟩
  | succ d ih =>
    have hD : 0 < D.card := by omega
    obtain ⟨c, hc⟩ := D.exists_isCorner hD
    have hc_eq := hc.card_erase
    obtain ⟨ρ, hρ_le, hρ_card⟩ := ih (D.erase c) (by omega) (by omega)
    exact ⟨ρ, hρ_le.trans (D.erase_le c), hρ_card⟩

private lemma exists_corner_notMem_of_lt {ρ D : YoungDiagram} (_hle : ρ ≤ D)
    (hlt : ρ.card < D.card) : ∃ c : ℕ × ℕ, D.IsCorner c ∧ c ∉ ρ := by
  have hne : (D.cells \ ρ.cells).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    exact hlt.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he))
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image (D.cells \ ρ.cells)
    (fun x : ℕ × ℕ ↦ x.1 + x.2) hne
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc_mem
  refine ⟨c, (YoungDiagram.isCorner_def D c).mpr ⟨hc_mem.1, fun hr ↦ ?_, fun hb ↦ ?_⟩, hc_mem.2⟩
  · have hnr : (c.1, c.2 + 1) ∉ ρ := fun h ↦ hc_mem.2 (ρ.up_left_mem le_rfl (Nat.le_succ _) h)
    have := hc_max (c.1, c.2 + 1)
      (by simp only [Finset.mem_sdiff, YoungDiagram.mem_cells]; exact ⟨hr, hnr⟩)
    omega
  · have hnb : (c.1 + 1, c.2) ∉ ρ := fun h ↦ hc_mem.2 (ρ.up_left_mem (Nat.le_succ _) le_rfl h)
    have := hc_max (c.1 + 1, c.2)
      (by simp only [Finset.mem_sdiff, YoungDiagram.mem_cells]; exact ⟨hb, hnb⟩)
    omega

private lemma exists_hookPartition {n k ℓ : ℕ} (hkl : k + ℓ = n) (hvalid : n = 0 ∨ 0 < k) :
    ∃ zeta : n.Partition,
      (YoungDiagram.ofPartition zeta).rowLen 0 = k ∧
      ∀ i : ℕ, 1 ≤ i → (YoungDiagram.ofPartition zeta).rowLen i = if i ≤ ℓ then 1 else 0 := by
  by_cases hn : n = 0
  · obtain rfl := hn
    obtain rfl : k = 0 := by omega
    obtain rfl : ℓ = 0 := by omega
    exact ⟨Nat.Partition.indiscrete 0, by simp, fun i hi ↦ by simp [Nat.not_le_of_gt hi]⟩
  · have hk : 0 < k := hvalid.resolve_left hn
    let parts : Multiset ℕ := k ::ₘ Multiset.replicate ℓ 1
    let zeta : n.Partition :=
      { parts := parts
        parts_pos := fun hx ↦ by
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact hk
          · rw [(Multiset.mem_replicate.mp hx).2]; exact one_pos
        parts_sum := by simp [parts, hkl] }
    have hsort : zeta.parts.sort (· ≥ ·) = k :: List.replicate ℓ 1 := by
      have hperm : (zeta.parts.sort (· ≥ ·)).Perm (k :: List.replicate ℓ 1) :=
        Multiset.coe_eq_coe.mp ((zeta.parts.sort_eq (· ≥ ·)).trans (by
          simp [zeta, parts, ← Multiset.coe_replicate]))
      refine hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
        (zeta.parts.pairwise_sort _) ?_
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
      rw [(List.mem_replicate.mp hx).2]; exact hk
    refine ⟨zeta, ?_, fun i hi ↦ ?_⟩
    · simp [YoungDiagram.rowLen_ofPartition, hsort]
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [YoungDiagram.rowLen_ofPartition, hsort, List.getD_cons_succ, List.getD_eq_getElem?_getD]
      by_cases hlt : i' < ℓ
      · simp [hlt, show i' + 1 ≤ ℓ by omega]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp [show ¬ i' + 1 ≤ ℓ by omega]

private lemma parts_card_eq_succ_of_hook {n k ℓ : ℕ} (zeta : n.Partition) (hk : 0 < k)
    (hrow0 : (YoungDiagram.ofPartition zeta).rowLen 0 = k)
    (hrows : ∀ i : ℕ, 1 ≤ i → (YoungDiagram.ofPartition zeta).rowLen i = if i ≤ ℓ then 1 else 0) :
    zeta.parts.card = ℓ + 1 := by
  rw [← YoungDiagram.colLen_zero_ofPartition zeta]
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (YoungDiagram.mem_iff_lt_colLen.mp ?_)
  · have hm := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [YoungDiagram.mem_iff_lt_rowLen, hrows (ℓ + 1) (by omega)] at hm
    simp at hm
  · rw [YoungDiagram.mem_iff_lt_rowLen]
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simpa [hrow0] using hk
    · rw [hrows ℓ hℓ]; simp

private lemma partVec_hook_apply {n k ℓ : ℕ} (zeta : n.Partition) (hk : 0 < k)
    (hrow0 : (YoungDiagram.ofPartition zeta).rowLen 0 = k)
    (hrows : ∀ i : ℕ, 1 ≤ i → (YoungDiagram.ofPartition zeta).rowLen i = if i ≤ ℓ then 1 else 0)
    (m : Fin zeta.parts.card) : partVec zeta m = if m.1 = 0 then k else 1 := by
  have hcard := parts_card_eq_succ_of_hook zeta hk hrow0 hrows
  rw [partVec_apply]
  split_ifs with hm
  · rw [hm, hrow0]
  · rw [hrows m.1 (Nat.pos_of_ne_zero hm),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m.1 ≤ ℓ) h]

private lemma colLen_zero_le_add_card_sdiff {D ρ : YoungDiagram} (_hρ : ρ ≤ D) :
    D.colLen 0 ≤ ρ.colLen 0 + (D.cells \ ρ.cells).card := by
  have hpart : D.colLen 0 =
      (Finset.univ.filter fun i : Fin (D.colLen 0) ↦ (i.1, 0) ∈ ρ).card +
      (Finset.univ.filter fun i : Fin (D.colLen 0) ↦ (i.1, 0) ∉ ρ).card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
  have h1 : (Finset.univ.filter fun i : Fin (D.colLen 0) ↦ (i.1, 0) ∈ ρ).card ≤ ρ.colLen 0 := by
    rw [← Finset.card_range (ρ.colLen 0)]
    refine Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hi ⊢
      exact (YoungDiagram.mem_iff_lt_colLen.mp hi)) fun _ _ _ _ h ↦ Fin.ext h
  have h2 : (Finset.univ.filter fun i : Fin (D.colLen 0) ↦ (i.1, 0) ∉ ρ).card ≤
      (D.cells \ ρ.cells).card :=
    Finset.card_le_card_of_injOn (fun i : Fin (D.colLen 0) ↦ (i.1, 0))
      (fun i hi ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, YoungDiagram.mem_cells] at hi ⊢
        exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr i.isLt, hi⟩)
      fun _ _ _ _ h ↦ Fin.ext (congrArg Prod.fst h)
  omega

private lemma sum_matCol_eq_colMarginal {p q r : ℕ} (X : Tensor3 p q r ℝ) (j : Fin q) :
    (∑ u : Fin (p * r), matCol X u j) = colMarginal X j := by
  rw [colMarginal_apply, ← Fintype.sum_prod_type (f := fun x : Fin r × Fin p ↦ X x.1 x.2 j)]
  symm
  refine Finset.sum_bij (fun x _ ↦ levelBlockIdx x.1 x.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨k₁, i₁⟩ _ ⟨k₂, i₂⟩ _ h ↦ by
      have hp := Nat.zero_lt_of_lt i₁.isLt
      have hv : p * k₁.rev.1 + i₁.1 = p * k₂.rev.1 + i₂.1 := by
        simpa [val_levelBlockIdx] using congrArg Fin.val h
      have h1 : (p * k₁.rev.1 + i₁.1) / p = k₁.rev.1 ∧ (p * k₁.rev.1 + i₁.1) % p = i₁.1 :=
        ⟨by rw [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr i₁.isLt), Nat.add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i₁.isLt]⟩
      have h2 : (p * k₂.rev.1 + i₂.1) / p = k₂.rev.1 ∧ (p * k₂.rev.1 + i₂.1) % p = i₂.1 :=
        ⟨by rw [Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr i₂.isLt), Nat.add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i₂.isLt]⟩
      exact Prod.ext (Fin.rev_inj.mp (Fin.ext (by rw [← h1.1, hv, h2.1])))
        (Fin.ext (by rw [← h1.2, hv, h2.2])))
    (fun u _ ↦ by
      have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ absurd u.isLt (by simp [h0])
      refine ⟨(Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩, ⟨u.1 % p, Nat.mod_lt u.1 hp⟩),
        Finset.mem_univ _, Fin.ext ?_⟩
      simp [val_levelBlockIdx, Nat.div_add_mod])
    fun x _ ↦ (matCol_levelBlockIdx X x.1 x.2 j).symm

private lemma colIneq_add_lastLevel_unit {p q r : ℕ} (Z : Tensor3 p q (r + 1) ℝ)
    (hZ : Z ∈ crCone p q (r + 1)) (hZ_top : ∀ i j, Z (Fin.last r) i j = 0)
    (i₀ : Fin p) (j₀ : Fin q) (hc1 : i₀.1 + j₀.1 < p * (r + 1))
    (hstep : ∀ j' (hj' : j' + 1 = j₀.1),
      colMarginal Z j₀ + 1 ≤ colMarginal Z ⟨j', by have := j₀.isLt; omega⟩) :
    SatisfiesColIneq (Z + fun k ↦ Matrix.of fun i j ↦
      if k = Fin.last r ∧ i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) := by
  let U : Tensor3 p q (r + 1) ℝ := fun k ↦ Matrix.of fun i j ↦
    if k = Fin.last r ∧ i = i₀ ∧ j = j₀ then (1 : ℝ) else 0
  let W := Z + U
  have hU0 : ∀ k i j, 0 ≤ U k i j := fun _ _ _ ↦ by dsimp [U]; split_ifs <;> norm_num
  have hZ0 := (mem_crCone_iff.mp hZ).1
  have hZvan := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hZ).2.1).1
  have hZc := matrixColIneq_iff.mp (satisfiesColIneq_iff.mp (mem_crCone_iff.mp hZ).2.2.1)
  rw [satisfiesColIneq_iff, matrixColIneq_iff]
  intro j hj i hi1 hij
  have hj0 : j < q := Nat.lt_of_succ_lt (lt_of_lt_of_le hj (Nat.min_le_right _ _))
  have hj1 : j + 1 < q := lt_of_lt_of_le hj (Nat.min_le_right _ _)
  have hR_le :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 ∧ k.1 + j < p * (r + 1)),
        matCol Z k ⟨j, hj0⟩) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 ∧ k.1 + j < p * (r + 1)),
        matCol W k ⟨j, hj0⟩ :=
    Finset.sum_le_sum fun k _ ↦ by
      simp only [W, matCol_apply, Pi.add_apply, Matrix.add_apply, le_add_iff_nonneg_right]
      exact hU0 _ _ _
  by_cases hjb : j + 1 = j₀.1
  · by_cases hi0 : i ≤ i₀.1 + 1
    · have hL_Z : (∑ k ∈ Finset.univ.filter
          (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
          matCol Z k ⟨j + 1, hj1⟩) ≤ colMarginal Z j₀ := by
        rw [show (⟨j + 1, hj1⟩ : Fin q) = j₀ from Fin.ext hjb, ← sum_matCol_eq_colMarginal Z j₀]
        exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ by rw [matCol_apply]; exact hZ0 _ _ _
      have hL_U : (∑ k ∈ Finset.univ.filter
          (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
          matCol U k ⟨j + 1, hj1⟩) ≤ 1 := by
        have hlt : i₀.1 < p * (r + 1) := lt_of_le_of_lt (Nat.le_add_right _ _) hc1
        let u₀ : Fin (p * (r + 1)) := ⟨i₀.1, hlt⟩
        have hzero : ∀ k : Fin (p * (r + 1)), k ≠ u₀ → matCol U k ⟨j + 1, hj1⟩ = 0 := fun k hk ↦ by
          rw [matCol_apply]; dsimp [U]; rw [ite_eq_right_iff]
          rintro ⟨hrev, hi_eq, _⟩; exfalso
          have hkdiv : k.1 / p = 0 := by
            simpa [Fin.rev_rev, Fin.rev_last] using
              congrArg (fun x : Fin (r + 1) ↦ x.rev.1) hrev
          have hmod := Nat.div_add_mod k.1 p
          rw [hkdiv, mul_zero, zero_add] at hmod
          exact absurd (Fin.ext (hmod.symm.trans (congrArg Fin.val hi_eq))) hk
        have hval : matCol U u₀ ⟨j + 1, hj1⟩ = 1 := by
          rw [matCol_apply]; dsimp [U]; rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot
          refine ⟨Fin.rev_eq_iff.mpr (Fin.ext ?_), Fin.ext ?_, Fin.ext hjb⟩
          · rw [Fin.rev_last, Fin.val_zero]; exact Nat.div_eq_zero_iff.mpr (Or.inr i₀.isLt)
          · simp [u₀, Nat.mod_eq_of_lt i₀.isLt]
        refine (Finset.sum_le_univ_sum_of_nonneg fun k ↦ by
          rw [matCol_apply]; exact hU0 _ _ _).trans ?_
        rw [Finset.sum_eq_single u₀ (fun k _ hk ↦ hzero k hk)
          (fun h ↦ absurd (Finset.mem_univ _) h), hval]
      have hL : (∑ k ∈ Finset.univ.filter
          (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
          matCol W k ⟨j + 1, hj1⟩) ≤ colMarginal Z j₀ + 1 := by
        have hsplit : (∑ k ∈ Finset.univ.filter
            (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
            matCol W k ⟨j + 1, hj1⟩) =
          (∑ k ∈ Finset.univ.filter
            (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
            matCol Z k ⟨j + 1, hj1⟩) +
          (∑ k ∈ Finset.univ.filter
            (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
            matCol U k ⟨j + 1, hj1⟩) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [W, matCol_apply]
        rw [hsplit]; exact add_le_add hL_Z hL_U
      have hR_Z : colMarginal Z ⟨j, hj0⟩ =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 ∧ k.1 + j < p * (r + 1)),
            matCol Z k ⟨j, hj0⟩ := by
        rw [← sum_matCol_eq_colMarginal Z ⟨j, hj0⟩]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnk
        rw [matCol_apply]
        by_cases hki : i ≤ k.1
        · have hkle := hnk hki
          have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ absurd k.isLt (by simp [hp0])
          have hr1 := Nat.div_lt_of_lt_mul k.isLt
          have hdm := Nat.div_add_mod k.1 p
          have hm1 : p * (r + 1) = p * (k.1 / p) + p * ((Fin.rev ⟨k.1 / p, hr1⟩).1 + 1) := by
            rw [← Nat.mul_add]; congr 1
            simp only [Fin.val_rev]; omega
          refine hZvan _ _ ⟨j, hj0⟩ ?_
          dsimp only; omega
        · have hklt : k.1 < p := by omega
          have hdiv : (⟨k.1 / p, Nat.div_lt_of_lt_mul k.isLt⟩ : Fin (r + 1)).rev = Fin.last r :=
            Fin.rev_eq_iff.mpr (Fin.ext (by
              rw [Fin.rev_last, Fin.val_zero]; exact Nat.div_eq_zero_iff.mpr (Or.inr hklt)))
          rw [hdiv]; exact hZ_top _ _
      exact hL.trans ((hstep j hjb).trans (hR_Z.le.trans hR_le))
    · have hL_eq : (∑ k ∈ Finset.univ.filter
          (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
          matCol W k ⟨j + 1, hj1⟩) =
        ∑ k ∈ Finset.univ.filter
          (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
          matCol Z k ⟨j + 1, hj1⟩ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hU0' : matCol U k ⟨j + 1, hj1⟩ = 0 := by
          rw [matCol_apply]; dsimp [U]; rw [ite_eq_right_iff]
          rintro ⟨hrev, hi_eq, _⟩; exfalso
          have hkdiv : k.1 / p = 0 := by
            simpa [Fin.rev_rev, Fin.rev_last] using
              congrArg (fun x : Fin (r + 1) ↦ x.rev.1) hrev
          have hmod := Nat.div_add_mod k.1 p
          rw [hkdiv, mul_zero, zero_add] at hmod
          have : k.1 = i₀.1 := hmod.symm.trans (congrArg Fin.val hi_eq)
          omega
        rw [matCol_apply] at hU0'
        simp [W, matCol_apply, hU0']
      rw [hL_eq]; exact (hZc j hj i hi1 hij).trans hR_le
  · have hL_eq : (∑ k ∈ Finset.univ.filter
        (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
        matCol W k ⟨j + 1, hj1⟩) =
      ∑ k ∈ Finset.univ.filter
        (fun k : Fin (p * (r + 1)) ↦ i ≤ k.1 + 1 ∧ k.1 + j + 1 < p * (r + 1)),
        matCol Z k ⟨j + 1, hj1⟩ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hU0' : matCol U k ⟨j + 1, hj1⟩ = 0 := by
        rw [matCol_apply]; dsimp [U]; rw [ite_eq_right_iff]
        rintro ⟨_, _, hjeq⟩; exact absurd (congrArg Fin.val hjeq) hjb
      rw [matCol_apply] at hU0'
      simp [W, matCol_apply, hU0']
    rw [hL_eq]; exact (hZc j hj i hi1 hij).trans hR_le

/-- **Theorem `\label{teor:cdm}` (1)**: if `crPolytope lam mu (partVec nu)` is nonempty, then
$\nu_1 \le |\lambda \cap \mu|$. -/
theorem rowLen_zero_le_partInterSize_of_nonempty_crPolytope {n : ℕ} (lam mu nu : n.Partition)
    (hne : (crPolytope lam mu (partVec nu)).Nonempty) :
    (YoungDiagram.ofPartition nu).rowLen 0 ≤ partInterSize lam mu := by
  suffices hle : ∀ (lam' mu' : n.Partition), lam'.parts.card ≤ mu'.parts.card →
      (crPolytope lam' mu' (partVec nu)).Nonempty →
      (YoungDiagram.ofPartition nu).rowLen 0 ≤ partInterSize lam' mu' by
    by_cases hpq : lam.parts.card ≤ mu.parts.card
    · exact hle lam mu hpq hne
    · obtain ⟨X, hX⟩ := hne
      have hres := hle mu lam (by omega) ⟨transpose3 X, mem_crPolytope_transpose3_iff.mpr hX⟩
      rw [partInterSize_def, partInterDiagram_def, inf_comm] at hres
      rwa [partInterSize_def, partInterDiagram_def]
  intro lam' mu' hpq ⟨X, hX⟩
  by_cases hr0 : nu.parts.card = 0
  · have hcol := (YoungDiagram.colLen_zero_ofPartition nu).trans hr0
    rw [(YoungDiagram.ofPartition nu).rowLen_eq_zero_of_colLen_le hcol.le]; exact Nat.zero_le _
  have hr : 0 < nu.parts.card := Nat.pos_of_ne_zero hr0
  let p := lam'.parts.card; let q := mu'.parts.card
  rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
    mem_marginalAffineSpace_iff] at hX
  rcases hX with ⟨⟨hrm, hcm, hlm⟩, hXc⟩
  have hX0 := (mem_crCone_iff.mp hXc).1
  have hfl := firstLevel_apply_eq_diagEntry hpq hr hXc
  have hdiag_bound (i : Fin p) :
      (∑ u ∈ Finset.Ico i.1 p, diagEntry X u) ≤
        min ((YoungDiagram.ofPartition lam').rowLen i.1)
          ((YoungDiagram.ofPartition mu').rowLen i.1) := by
    have hsum_row : (∑ u ∈ Finset.Ico i.1 p, diagEntry X u) =
        ∑ j : Fin q, X ⟨0, hr⟩ i j := by
      symm
      calc ∑ j : Fin q, X ⟨0, hr⟩ i j
          = ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i.1 + j.1 < p), diagEntry X (i.1 + j.1) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact hfl i j
        _ = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := Finset.sum_bij (fun j _ ↦ i.1 + j.1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by omega))
              (fun u hu ↦ ⟨⟨u - i.1, lt_of_lt_of_le (by have := Finset.mem_Ico.mp hu; omega) hpq⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
              fun _ _ ↦ rfl
    have hsum_col : (∑ u ∈ Finset.Ico i.1 p, diagEntry X u) =
        ∑ a : Fin p, X ⟨0, hr⟩ a ⟨i.1, lt_of_lt_of_le i.isLt hpq⟩ := by
      symm
      calc ∑ a : Fin p, X ⟨0, hr⟩ a ⟨i.1, lt_of_lt_of_le i.isLt hpq⟩
          = ∑ a ∈ Finset.univ.filter (fun a : Fin p ↦ a.1 + i.1 < p), diagEntry X (a.1 + i.1) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              exact hfl a ⟨i.1, lt_of_lt_of_le i.isLt hpq⟩
        _ = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := Finset.sum_bij (fun a _ ↦ a.1 + i.1)
              (fun a ha ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, (Finset.mem_filter.mp ha).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by omega))
              (fun u hu ↦ ⟨⟨u - i.1, by have := Finset.mem_Ico.mp hu; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
              fun _ _ ↦ rfl
    have hle_lam : (∑ u ∈ Finset.Ico i.1 p, diagEntry X u) ≤
        ((YoungDiagram.ofPartition lam').rowLen i.1 : ℝ) := by
      rw [hsum_row, ← partVec_apply lam' i, ← congrFun hrm i, rowMarginal_apply]
      exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hX0 k i j)
        (Finset.mem_univ (⟨0, hr⟩ : Fin nu.parts.card))
    have hle_mu : (∑ u ∈ Finset.Ico i.1 p, diagEntry X u) ≤
        ((YoungDiagram.ofPartition mu').rowLen i.1 : ℝ) := by
      let iq : Fin q := ⟨i.1, lt_of_lt_of_le i.isLt hpq⟩
      rw [hsum_col, ← partVec_apply mu' iq, ← congrFun hcm iq, colMarginal_apply]
      exact Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun a _ ↦ hX0 k a iq)
        (Finset.mem_univ (⟨0, hr⟩ : Fin nu.parts.card))
    exact_mod_cast le_min hle_lam hle_mu
  have hnu0 : ((YoungDiagram.ofPartition nu).rowLen 0 : ℝ) =
      ∑ i : Fin p, ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := by
    rw [← partVec_apply nu ⟨0, hr⟩, ← congrFun hlm ⟨0, hr⟩, levelMarginal_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ j : Fin q, X ⟨0, hr⟩ i j
        = ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ i.1 + j.1 < p), diagEntry X (i.1 + j.1) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact hfl i j
      _ = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := Finset.sum_bij (fun j _ ↦ i.1 + j.1)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun u hu ↦ ⟨⟨u - i.1, lt_of_lt_of_le (by have := Finset.mem_Ico.mp hu; omega) hpq⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩,
              by dsimp only; have := Finset.mem_Ico.mp hu; omega⟩)
            fun _ _ ↦ rfl
  have hsum_cast : ((YoungDiagram.ofPartition nu).rowLen 0 : ℝ) ≤ (partInterSize lam' mu' : ℝ) := by
    rw [hnu0, partInterSize_eq_sum_min, ← Fin.sum_univ_eq_sum_range]
    push_cast
    exact Finset.sum_le_sum fun i _ ↦ by simpa only [Nat.cast_min] using hdiag_bound i
  exact Nat.cast_le.mp hsum_cast

private lemma crCone_cast {p q r₁ r₂ : ℕ} (hr : r₁ = r₂) {Z₁ : Tensor3 p q r₁ ℝ}
    {Z₂ : Tensor3 p q r₂ ℝ} (hZ : ∀ k, Z₁ k = Z₂ (Fin.cast hr k)) :
    Z₁ ∈ crCone p q r₁ ↔ Z₂ ∈ crCone p q r₂ := by
  subst hr
  obtain rfl : Z₁ = Z₂ := funext fun k ↦ hZ k
  rfl

/-- **Theorem `\label{teor:cdm}` (2)**: for any partitions $\lambda, \mu \vdash n$ and hook
partition $\zeta = (k, 1^\ell) \vdash n$ with $k \le |\lambda \cap \mu|$,
$\#\mathrm{CR}(\lambda, \mu; \zeta) > 0$. -/
theorem intPointCount_crPolytope_hook_pos :
    ∀ (ℓ n k : ℕ) (lam mu zeta : n.Partition),
      k + ℓ = n →
      (YoungDiagram.ofPartition zeta).rowLen 0 = k →
      (∀ i : ℕ, 1 ≤ i → (YoungDiagram.ofPartition zeta).rowLen i = if i ≤ ℓ then 1 else 0) →
      k ≤ partInterSize lam mu →
      0 < intPointCount (crPolytope lam mu (partVec zeta)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n k lam mu zeta hkl hrow0 _ hk_le
    obtain rfl : k = n := by omega
    have hsub : partInterDiagram (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) =
        YoungDiagram.ofPartition lam := by
      rw [partInterDiagram_def]
      refine YoungDiagram.ext <| Finset.eq_of_subset_of_card_le
        (by rw [YoungDiagram.cells_inf]; exact Finset.inter_subset_left) ?_
      change (YoungDiagram.ofPartition lam).card ≤
        (YoungDiagram.ofPartition lam ⊓ YoungDiagram.ofPartition mu).card
      rw [← partInterDiagram_def, ← partInterSize_def, YoungDiagram.card_ofPartition]; exact hk_le
    have hsub' : partInterDiagram (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) =
        YoungDiagram.ofPartition mu := by
      rw [partInterDiagram_def]
      refine YoungDiagram.ext <| Finset.eq_of_subset_of_card_le
        (by rw [YoungDiagram.cells_inf]; exact Finset.inter_subset_right) ?_
      change (YoungDiagram.ofPartition mu).card ≤
        (YoungDiagram.ofPartition lam ⊓ YoungDiagram.ofPartition mu).card
      rw [← partInterDiagram_def, ← partInterSize_def, YoungDiagram.card_ofPartition]; exact hk_le
    obtain rfl : lam = mu := YoungDiagram.ofPartition_injective (hsub.symm.trans hsub')
    exact nonempty_crPolytope_hook_zero_self lam zeta hrow0
  | succ ℓ ih =>
    intro n k lam mu zeta hkl hrow0 hrows hk_le
    have hk_pos : 0 < k := by
      have h1 := hrows 1 (le_refl 1)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left 1 ℓ) h] at h1
      have hanti := (YoungDiagram.ofPartition zeta).rowLen_anti 0 1 (Nat.zero_le 1)
      omega
    have hk_le_card : k ≤ (partInterDiagram (YoungDiagram.ofPartition lam)
        (YoungDiagram.ofPartition mu)).card := by simpa [partInterSize_def] using hk_le
    obtain ⟨ρ, hρ_le, hρ_card⟩ := exists_subDiagram_of_le_card _ hk_le_card
    have hρ_lam : ρ ≤ YoungDiagram.ofPartition lam :=
      hρ_le.trans (by rw [partInterDiagram_def]; exact inf_le_left)
    have hρ_mu : ρ ≤ YoungDiagram.ofPartition mu :=
      hρ_le.trans (by rw [partInterDiagram_def]; exact inf_le_right)
    have hlt_lam : ρ.card < (YoungDiagram.ofPartition lam).card := by
      rw [hρ_card, YoungDiagram.card_ofPartition]; omega
    have hlt_mu : ρ.card < (YoungDiagram.ofPartition mu).card := by
      rw [hρ_card, YoungDiagram.card_ofPartition]; omega
    obtain ⟨c1, hc1, hc1_not⟩ := exists_corner_notMem_of_lt hρ_lam hlt_lam
    obtain ⟨c2, hc2, hc2_not⟩ := exists_corner_notMem_of_lt hρ_mu hlt_mu
    let Dα : YoungDiagram := (YoungDiagram.ofPartition lam).erase c1
    let Dβ : YoungDiagram := (YoungDiagram.ofPartition mu).erase c2
    have hDα_card : Dα.card = n - 1 := by
      have hc1' := hc1.card_erase
      change Dα.card + 1 = (YoungDiagram.ofPartition lam).card at hc1'
      rw [YoungDiagram.card_ofPartition] at hc1'
      omega
    have hDβ_card : Dβ.card = n - 1 := by
      have hc2' := hc2.card_erase
      change Dβ.card + 1 = (YoungDiagram.ofPartition mu).card at hc2'
      rw [YoungDiagram.card_ofPartition] at hc2'
      omega
    let α : (n - 1).Partition := Dα.toPartition hDα_card
    let β : (n - 1).Partition := Dβ.toPartition hDβ_card
    have hDα_eq : YoungDiagram.ofPartition α = Dα := YoungDiagram.ofPartition_toPartition hDα_card
    have hDβ_eq : YoungDiagram.ofPartition β = Dβ := YoungDiagram.ofPartition_toPartition hDβ_card
    have hρ_Dα : ρ ≤ Dα := fun x hx ↦
      (hc1.mem_erase_iff).mpr ⟨hρ_lam hx, fun heq ↦ hc1_not (heq ▸ hx)⟩
    have hρ_Dβ : ρ ≤ Dβ := fun x hx ↦
      (hc2.mem_erase_iff).mpr ⟨hρ_mu hx, fun heq ↦ hc2_not (heq ▸ hx)⟩
    have hk_inter' : k ≤ partInterSize α β := by
      rw [partInterSize_def, partInterDiagram_def, hDα_eq, hDβ_eq, ← hρ_card]
      exact Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (le_inf hρ_Dα hρ_Dβ))
    obtain ⟨zeta', hrow0', hrows'⟩ :=
      exists_hookPartition (n := n - 1) (k := k) (ℓ := ℓ) (by omega) (Or.inr hk_pos)
    have hpos' := ih (n - 1) k α β zeta' (by omega) hrow0' hrows' hk_inter'
    rw [intPointCount_def, Nat.card_pos_iff] at hpos'
    obtain ⟨⟨Y, hY_mem, hY_int⟩⟩ := hpos'
    have hαp : α.parts.card ≤ lam.parts.card := by
      rw [← YoungDiagram.colLen_zero_ofPartition α, ← YoungDiagram.colLen_zero_ofPartition lam,
        hDα_eq]
      exact YoungDiagram.colLen_le_of_le ((YoungDiagram.ofPartition lam).erase_le c1) 0
    have hβq : β.parts.card ≤ mu.parts.card := by
      rw [← YoungDiagram.colLen_zero_ofPartition β, ← YoungDiagram.colLen_zero_ofPartition mu,
        hDβ_eq]
      exact YoungDiagram.colLen_le_of_le ((YoungDiagram.ofPartition mu).erase_le c2) 0
    have hζ'_card : zeta'.parts.card = ℓ + 1 :=
      parts_card_eq_succ_of_hook zeta' hk_pos hrow0' hrows'
    have hζ_card : zeta.parts.card = ℓ + 2 := parts_card_eq_succ_of_hook zeta hk_pos hrow0 hrows
    have hζ_le : zeta'.parts.card ≤ zeta.parts.card := by omega
    let p := lam.parts.card; let q := mu.parts.card
    let Y' : Tensor3 p q zeta.parts.card ℝ := extendTensor3 hαp hβq hζ_le Y
    rw [crPolytope_eq_marginalAffineSpace_inter_crCone, Set.mem_inter_iff,
      mem_marginalAffineSpace_iff] at hY_mem
    have hY'cone : Y' ∈ crCone p q zeta.parts.card :=
      (mem_crCone_extendTensor3_iff hαp hβq hζ_le).mpr hY_mem.2
    have hY'row (a : Fin p) : rowMarginal Y' a = (Dα.rowLen a.1 : ℝ) := by
      rw [rowMarginal_apply]
      have h1 : ∀ k' : Fin zeta.parts.card, (∑ j : Fin q, Y' k' a j) =
          if hk' : k'.1 < zeta'.parts.card then if ha' : a.1 < α.parts.card then
            ∑ j' : Fin β.parts.card, Y ⟨k'.1, hk'⟩ ⟨a.1, ha'⟩ j' else 0 else 0 := by
        intro k'; dsimp [Y']; split_ifs with hk' ha'
        · refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin q ↦ j.1 < β.parts.card))
            (Finset.filter_subset _ _) fun j _ hnj ↦ ?_).symm.trans ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnj
            exact extendTensor3_apply_of_not hαp hβq hζ_le Y (Or.inr (Or.inr hnj))
          · refine Finset.sum_bij
              (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin β.parts.card))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j' _ ↦ ⟨⟨j'.1, lt_of_lt_of_le j'.isLt hβq⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j'.isLt⟩, rfl⟩)
              fun j hj ↦ extendTensor3_apply_of_lt hαp hβq hζ_le Y ⟨k'.1, hk'⟩ ⟨a.1, ha'⟩
                ⟨j.1, (Finset.mem_filter.mp hj).2⟩
        all_goals
          exact Finset.sum_eq_zero fun j _ ↦ extendTensor3_apply_of_not hαp hβq hζ_le Y (by omega)
      simp_rw [h1]; split_ifs with ha'
      · have heq : (∑ k' : Fin zeta.parts.card, if hk' : k'.1 < zeta'.parts.card then
            ∑ j' : Fin β.parts.card, Y ⟨k'.1, hk'⟩ ⟨a.1, ha'⟩ j' else 0) =
            rowMarginal Y ⟨a.1, ha'⟩ := by
          rw [rowMarginal_apply]
          refine (Finset.sum_subset (s₁ := Finset.univ.filter
            (fun k' : Fin zeta.parts.card ↦ k'.1 < zeta'.parts.card))
            (Finset.filter_subset _ _) fun k' _ hnk ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnk
              exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hnk)).symm.trans ?_
          refine Finset.sum_bij
            (fun k' hk' ↦ (⟨k'.1, (Finset.mem_filter.mp hk').2⟩ : Fin zeta'.parts.card))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k_s _ ↦ ⟨⟨k_s.1, lt_of_lt_of_le k_s.isLt hζ_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_s.isLt⟩, rfl⟩)
            fun k' hk' ↦ by
              split_ifs with h
              · rfl
              · exact absurd (Finset.mem_filter.mp hk').2 h
        rw [heq, congrFun hY_mem.1.1 ⟨a.1, ha'⟩, partVec_apply, hDα_eq]
      · have hcol0 : Dα.colLen 0 ≤ a.1 := by
          rw [← hDα_eq, YoungDiagram.colLen_zero_ofPartition]; omega
        rw [Dα.rowLen_eq_zero_of_colLen_le hcol0]; simp
    have hY'col (b : Fin q) : colMarginal Y' b = (Dβ.rowLen b.1 : ℝ) := by
      rw [colMarginal_apply]
      have h1 : ∀ k' : Fin zeta.parts.card, (∑ i : Fin p, Y' k' i b) =
          if hk' : k'.1 < zeta'.parts.card then if hb' : b.1 < β.parts.card then
            ∑ i' : Fin α.parts.card, Y ⟨k'.1, hk'⟩ i' ⟨b.1, hb'⟩ else 0 else 0 := by
        intro k'; dsimp [Y']; split_ifs with hk' hb'
        · refine (Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin p ↦ i.1 < α.parts.card))
            (Finset.filter_subset _ _) fun i _ hni ↦ ?_).symm.trans ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
            exact extendTensor3_apply_of_not hαp hβq hζ_le Y (Or.inr (Or.inl hni))
          · refine Finset.sum_bij
              (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin α.parts.card))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun i' _ ↦ ⟨⟨i'.1, lt_of_lt_of_le i'.isLt hαp⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i'.isLt⟩, rfl⟩)
              fun i hi ↦ extendTensor3_apply_of_lt hαp hβq hζ_le Y ⟨k'.1, hk'⟩
                ⟨i.1, (Finset.mem_filter.mp hi).2⟩ ⟨b.1, hb'⟩
        all_goals
          exact Finset.sum_eq_zero fun i _ ↦ extendTensor3_apply_of_not hαp hβq hζ_le Y (by omega)
      simp_rw [h1]; split_ifs with hb'
      · have heq : (∑ k' : Fin zeta.parts.card, if hk' : k'.1 < zeta'.parts.card then
            ∑ i' : Fin α.parts.card, Y ⟨k'.1, hk'⟩ i' ⟨b.1, hb'⟩ else 0) =
            colMarginal Y ⟨b.1, hb'⟩ := by
          rw [colMarginal_apply]
          refine (Finset.sum_subset (s₁ := Finset.univ.filter
            (fun k' : Fin zeta.parts.card ↦ k'.1 < zeta'.parts.card))
            (Finset.filter_subset _ _) fun k' _ hnk ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnk
              exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hnk)).symm.trans ?_
          refine Finset.sum_bij
            (fun k' hk' ↦ (⟨k'.1, (Finset.mem_filter.mp hk').2⟩ : Fin zeta'.parts.card))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k_s _ ↦ ⟨⟨k_s.1, lt_of_lt_of_le k_s.isLt hζ_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k_s.isLt⟩, rfl⟩)
            fun k' hk' ↦ by
              split_ifs with h
              · rfl
              · exact absurd (Finset.mem_filter.mp hk').2 h
        rw [heq, congrFun hY_mem.1.2.1 ⟨b.1, hb'⟩, partVec_apply, hDβ_eq]
      · have hcol0 : Dβ.colLen 0 ≤ b.1 := by
          rw [← hDβ_eq, YoungDiagram.colLen_zero_ofPartition]; omega
        rw [Dβ.rowLen_eq_zero_of_colLen_le hcol0]; simp
    have hi₀_lt : c1.1 < p := by
      simpa [p, YoungDiagram.colLen_zero_ofPartition] using hc1.fst_lt_colLen_zero
    have hj₀_lt : c2.1 < q := by
      simpa [q, YoungDiagram.colLen_zero_ofPartition] using hc2.fst_lt_colLen_zero
    have hq_le : q ≤ p + (ℓ + 1) := by
      have h1 := colLen_zero_le_add_card_sdiff hρ_mu
      have h2 : ρ.colLen 0 ≤ p := by
        simpa [p, YoungDiagram.colLen_zero_ofPartition] using YoungDiagram.colLen_le_of_le hρ_lam 0
      have h3 : ((YoungDiagram.ofPartition mu).cells \ ρ.cells).card = ℓ + 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (YoungDiagram.cells_subset_iff.mpr hρ_mu)]
        change (YoungDiagram.ofPartition mu).card - ρ.card = ℓ + 1
        rw [YoungDiagram.card_ofPartition, hρ_card]; omega
      simpa [q, YoungDiagram.colLen_zero_ofPartition] using h1.trans (add_le_add h2 h3.le)
    have hp_le : p ≤ q + (ℓ + 1) := by
      have h1 := colLen_zero_le_add_card_sdiff hρ_lam
      have h2 : ρ.colLen 0 ≤ q := by
        simpa [q, YoungDiagram.colLen_zero_ofPartition] using YoungDiagram.colLen_le_of_le hρ_mu 0
      have h3 : ((YoungDiagram.ofPartition lam).cells \ ρ.cells).card = ℓ + 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (YoungDiagram.cells_subset_iff.mpr hρ_lam)]
        change (YoungDiagram.ofPartition lam).card - ρ.card = ℓ + 1
        rw [YoungDiagram.card_ofPartition, hρ_card]; omega
      simpa [p, YoungDiagram.colLen_zero_ofPartition] using h1.trans (add_le_add h2 h3.le)
    have hc1_bound : c1.1 + c2.1 < p * (ℓ + 2) := by
      have : 1 ≤ p := lt_of_le_of_lt (Nat.zero_le _) hi₀_lt
      have : ℓ ≤ p * ℓ := Nat.le_mul_of_pos_left ℓ this
      nlinarith
    have hr1_bound : c2.1 + c1.1 < q * (ℓ + 2) := by
      have : 1 ≤ q := lt_of_le_of_lt (Nat.zero_le _) hj₀_lt
      have : ℓ ≤ q * ℓ := Nat.le_mul_of_pos_left ℓ this
      nlinarith
    let eζ : Fin zeta.parts.card ≃ Fin ((ℓ + 1) + 1) := finCongr hζ_card
    let Y₂ : Tensor3 p q ((ℓ + 1) + 1) ℝ := fun k ↦ Y' (eζ.symm k)
    let U₂ : Tensor3 p q ((ℓ + 1) + 1) ℝ := fun k ↦ Matrix.of fun i j ↦
      if k = Fin.last (ℓ + 1) ∧ i = ⟨c1.1, hi₀_lt⟩ ∧ j = ⟨c2.1, hj₀_lt⟩ then (1 : ℝ) else 0
    let X : Tensor3 p q zeta.parts.card ℝ := fun k ↦ (Y₂ + U₂) (eζ k)
    have hX_apply (k : Fin zeta.parts.card) (i : Fin p) (j : Fin q) :
        X k i j = Y' k i j +
          if k.1 = ℓ + 1 ∧ i.1 = c1.1 ∧ j.1 = c2.1 then (1 : ℝ) else 0 := by
      simp only [X, Y₂, U₂, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, Equiv.symm_apply_apply]
      congr 1; refine if_congr ?_ rfl rfl
      simp [eζ, Fin.ext_iff, Fin.last]
    have hY₂_mem : Y₂ ∈ crCone p q ((ℓ + 1) + 1) :=
      (crCone_cast hζ_card (Z₁ := Y') (Z₂ := Y₂) fun k' ↦ by dsimp only [Y₂]; congr 1).mp hY'cone
    have hY₂_top (a : Fin p) (b : Fin q) : Y₂ (Fin.last (ℓ + 1)) a b = 0 := by
      dsimp [Y₂, Y']
      exact extendTensor3_apply_of_not hαp hβq hζ_le Y (Or.inl (by simp [eζ, hζ'_card, Fin.last]))
    have hY₂_col (j : Fin q) : colMarginal Y₂ j = (Dβ.rowLen j.1 : ℝ) := by
      rw [← hY'col j, colMarginal_apply, colMarginal_apply]
      exact Equiv.sum_comp eζ.symm fun k ↦ ∑ i : Fin p, Y' k i j
    have hY₂_row (i : Fin p) : rowMarginal Y₂ i = (Dα.rowLen i.1 : ℝ) := by
      rw [← hY'row i, rowMarginal_apply, rowMarginal_apply]
      exact Equiv.sum_comp eζ.symm fun k ↦ ∑ j : Fin q, Y' k i j
    have hcol_U : SatisfiesColIneq (Y₂ + U₂) :=
      colIneq_add_lastLevel_unit Y₂ hY₂_mem hY₂_top ⟨c1.1, hi₀_lt⟩ ⟨c2.1, hj₀_lt⟩
        (by simpa using hc1_bound) fun j' hj' ↦ by
      dsimp only [Fin.val_mk] at hj'
      rw [hY₂_col ⟨c2.1, hj₀_lt⟩, hY₂_col ⟨j', by omega⟩]
      dsimp only [Dβ]
      rw [hc2.rowLen_erase, hc2.rowLen_erase]
      have hpos_mu : 0 < (YoungDiagram.ofPartition mu).rowLen c2.1 := by
        rw [hc2.rowLen_eq_snd_add_one]; exact Nat.succ_pos _
      have hanti := (YoungDiagram.ofPartition mu).rowLen_anti j' c2.1 (by omega)
      split_ifs <;> try omega
      exact_mod_cast (show (YoungDiagram.ofPartition mu).rowLen c2.1 - 1 + 1 ≤
        (YoungDiagram.ofPartition mu).rowLen j' by omega)
    have hrow_U : SatisfiesRowIneq (Y₂ + U₂) := by
      rw [satisfiesRowIneq_iff_colIneq_transpose3]
      have htr : transpose3 (Y₂ + U₂) = transpose3 Y₂ +
          fun k ↦ Matrix.of fun j i ↦
            if k = Fin.last (ℓ + 1) ∧ j = ⟨c2.1, hj₀_lt⟩ ∧ i = ⟨c1.1, hi₀_lt⟩ then
              (1 : ℝ)
            else 0 := by
        ext k j i; simp only [transpose3_apply, Pi.add_apply, Matrix.add_apply, U₂, Matrix.of_apply]
        congr 1; exact if_congr (by tauto) rfl rfl
      rw [htr]
      refine colIneq_add_lastLevel_unit (transpose3 Y₂) (mem_crCone_transpose3_iff.mpr hY₂_mem)
        (fun j i ↦ (transpose3_apply Y₂ (Fin.last (ℓ + 1)) j i).trans (hY₂_top i j))
        ⟨c2.1, hj₀_lt⟩ ⟨c1.1, hi₀_lt⟩ (by simpa using hr1_bound) fun i' hi' ↦ ?_
      dsimp only [Fin.val_mk] at hi'
      rw [colMarginal_transpose3, hY₂_row ⟨c1.1, hi₀_lt⟩, hY₂_row ⟨i', by omega⟩]
      dsimp only [Dα]
      rw [hc1.rowLen_erase, hc1.rowLen_erase]
      have hpos_lam : 0 < (YoungDiagram.ofPartition lam).rowLen c1.1 := by
        rw [hc1.rowLen_eq_snd_add_one]; exact Nat.succ_pos _
      have hanti := (YoungDiagram.ofPartition lam).rowLen_anti i' c1.1 (by omega)
      split_ifs <;> try omega
      exact_mod_cast (show (YoungDiagram.ofPartition lam).rowLen c1.1 - 1 + 1 ≤
        (YoungDiagram.ofPartition lam).rowLen i' by omega)
    have hYU_mem : Y₂ + U₂ ∈ crCone p q ((ℓ + 1) + 1) := by
      have h0 : ∀ k i j, 0 ≤ (Y₂ + U₂) k i j := fun k i j ↦ by
        refine add_nonneg ((mem_crCone_iff.mp hY₂_mem).1 k i j) ?_
        dsimp [U₂]; split_ifs <;> norm_num
      have hvan : SatisfiesVanishing (Y₂ + U₂) := by
        have hv' := satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hY₂_mem).2.1
        rw [satisfiesVanishing_iff_entries]
        refine ⟨fun k i j h ↦ ?_, fun k i j h ↦ ?_⟩
        · change Y₂ k i j + U₂ k i j = 0
          rw [hv'.1 k i j h, zero_add]; dsimp [U₂]; rw [ite_eq_right_iff]
          rintro ⟨rfl, rfl, rfl⟩; simp only [Fin.val_last] at h
          rw [show ℓ + 1 + 1 = ℓ + 2 by ring] at h; omega
        · change Y₂ k i j + U₂ k i j = 0
          rw [hv'.2 k i j h, zero_add]; dsimp [U₂]; rw [ite_eq_right_iff]
          rintro ⟨rfl, rfl, rfl⟩; simp only [Fin.val_last] at h
          rw [show ℓ + 1 + 1 = ℓ + 2 by ring] at h; omega
      exact mem_crCone_iff.mpr ⟨h0, hvan, hcol_U, hrow_U⟩
    have hX_cone : X ∈ crCone p q zeta.parts.card :=
      (crCone_cast hζ_card.symm (Z₁ := Y₂ + U₂) (Z₂ := X) fun k ↦ by
        dsimp only [X]; congr 1).mp hYU_mem
    have hX_marg : X ∈ marginalAffineSpace lam mu (partVec zeta) := by
      rw [mem_marginalAffineSpace_iff]
      refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_, funext fun k ↦ ?_⟩
      · rw [rowMarginal_apply]
        simp_rw [hX_apply, Finset.sum_add_distrib, ← rowMarginal_apply, hY'row i]
        dsimp only [Dα]
        rw [hc1.rowLen_erase, partVec_apply]
        have h1 : (∑ k : Fin zeta.parts.card, ∑ j : Fin q,
            if k.1 = ℓ + 1 ∧ i.1 = c1.1 ∧ j.1 = c2.1 then (1 : ℝ) else 0) =
            if i.1 = c1.1 then 1 else 0 := by
          split_ifs with hi
          · simp only [hi, true_and]
            rw [Finset.sum_eq_single ⟨ℓ + 1, by omega⟩
              (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hk)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single ⟨c2.1, hj₀_lt⟩
              (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2) hj)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          · exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hi
        rw [h1]
        by_cases hi : i.1 = c1.1
        · have hpos_lam : 0 < (YoungDiagram.ofPartition lam).rowLen c1.1 := by
            rw [hc1.rowLen_eq_snd_add_one]; exact Nat.succ_pos _
          simp only [hi, ↓reduceIte, Nat.cast_sub hpos_lam]; ring
        · simp only [hi, Ne.symm hi, ↓reduceIte, add_zero]
      · rw [colMarginal_apply]
        simp_rw [hX_apply, Finset.sum_add_distrib, ← colMarginal_apply, hY'col j]
        dsimp only [Dβ]
        rw [hc2.rowLen_erase, partVec_apply]
        have h1 : (∑ k : Fin zeta.parts.card, ∑ i : Fin p,
            if k.1 = ℓ + 1 ∧ i.1 = c1.1 ∧ j.1 = c2.1 then (1 : ℝ) else 0) =
            if j.1 = c2.1 then 1 else 0 := by
          split_ifs with hj
          · simp only [hj, and_true]
            rw [Finset.sum_eq_single ⟨ℓ + 1, by omega⟩
              (fun k _ hk ↦ Finset.sum_eq_zero fun i _ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.1) hk)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single ⟨c1.1, hi₀_lt⟩
              (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2) hi)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          · exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun i _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hj
        rw [h1]
        by_cases hj : j.1 = c2.1
        · have hpos_mu : 0 < (YoungDiagram.ofPartition mu).rowLen c2.1 := by
            rw [hc2.rowLen_eq_snd_add_one]; exact Nat.succ_pos _
          simp only [hj, ↓reduceIte, Nat.cast_sub hpos_mu]; ring
        · simp only [hj, Ne.symm hj, ↓reduceIte, add_zero]
      · rw [levelMarginal_apply]
        simp_rw [hX_apply, Finset.sum_add_distrib, partVec_hook_apply zeta hk_pos hrow0 hrows]
        by_cases hk1 : k.1 = ℓ + 1
        · have hY0 : (∑ i : Fin p, ∑ j : Fin q, Y' k i j) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
              extendTensor3_apply_of_not hαp hβq hζ_le Y (Or.inl (by omega))
          have hU1 : (∑ i : Fin p, ∑ j : Fin q,
              if k.1 = ℓ + 1 ∧ i.1 = c1.1 ∧ j.1 = c2.1 then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨c1.1, hi₀_lt⟩
              (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2.1) hi)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single ⟨c2.1, hj₀_lt⟩
              (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.2.2) hj)
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp [hk1]
          rw [hY0, hU1, zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; norm_num
        · have hklt : k.1 < zeta'.parts.card := by omega
          have hYsum : (∑ i : Fin p, ∑ j : Fin q, Y' k i j) =
              levelMarginal Y ⟨k.1, hklt⟩ := by
            rw [levelMarginal_apply]
            have hin (i : Fin p) : (∑ j : Fin q, Y' k i j) =
                if hi' : i.1 < α.parts.card then
                  ∑ j' : Fin β.parts.card, Y ⟨k.1, hklt⟩ ⟨i.1, hi'⟩ j' else 0 := by
              dsimp [Y']; split_ifs with hi'
              · refine (Finset.sum_subset
                    (s₁ := Finset.univ.filter (fun j : Fin q ↦ j.1 < β.parts.card))
                  (Finset.filter_subset _ _) fun j _ hnj ↦ ?_).symm.trans ?_
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnj
                  exact extendTensor3_apply_of_not hαp hβq hζ_le Y (Or.inr (Or.inr hnj))
                · refine Finset.sum_bij
                    (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin β.parts.card))
                    (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
                    (fun j' _ ↦ ⟨⟨j'.1, lt_of_lt_of_le j'.isLt hβq⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j'.isLt⟩, rfl⟩)
                    fun j hj ↦ extendTensor3_apply_of_lt
                      hαp hβq hζ_le Y ⟨k.1, hklt⟩ ⟨i.1, hi'⟩ ⟨j.1, (Finset.mem_filter.mp hj).2⟩
              · exact Finset.sum_eq_zero fun j _ ↦
                  extendTensor3_apply_of_not hαp hβq hζ_le Y (Or.inr (Or.inl (not_lt.mp hi')))
            simp_rw [hin]
            refine (Finset.sum_subset
                (s₁ := Finset.univ.filter (fun i : Fin p ↦ i.1 < α.parts.card))
              (Finset.filter_subset _ _) fun i _ hni ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hni
                exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hni)).symm.trans ?_
            refine Finset.sum_bij
              (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin α.parts.card))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun i' _ ↦ ⟨⟨i'.1, lt_of_lt_of_le i'.isLt hαp⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i'.isLt⟩, rfl⟩)
              fun i hi ↦ by
                split_ifs with h
                · rfl
                · exact absurd (Finset.mem_filter.mp hi).2 h
          have hU0 : (∑ i : Fin p, ∑ j : Fin q,
              if k.1 = ℓ + 1 ∧ i.1 = c1.1 ∧ j.1 = c2.1 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.1 hk1
          rw [hYsum, hU0, add_zero, congrFun hY_mem.1.2.2 ⟨k.1, hklt⟩,
            partVec_hook_apply zeta' hk_pos hrow0' hrows' ⟨k.1, hklt⟩]
    have hX_int : IsIntTensor X := by
      rw [isIntTensor_iff]
      intro k i j; rw [hX_apply]
      have hY'int : ∃ z : ℤ, Y' k i j = z := by
        dsimp only [Y']; rw [extendTensor3_apply]; split_ifs with h
        · exact (isIntTensor_iff.mp hY_int) ⟨k.1, h.1⟩ ⟨i.1, h.2.1⟩ ⟨j.1, h.2.2⟩
        · exact ⟨0, by norm_num⟩
      obtain ⟨z, hz⟩ := hY'int; rw [hz]
      split_ifs
      · exact ⟨z + 1, by push_cast; ring⟩
      · exact ⟨z, by simp⟩
    rw [intPointCount_def, Nat.card_pos_iff]
    exact ⟨⟨X, by
      rw [crPolytope_eq_marginalAffineSpace_inter_crCone]; exact ⟨hX_marg, hX_cone⟩, hX_int⟩,
      inferInstance⟩

end HookFeasibility

/-! ### Clausen–Meier / Dvir corollary (`ecua:young-escuadra`) -/

section ClausenMeierDvir

/-- **Equation `\label{ecua:young-escuadra}`**: for any partitions $\lambda, \mu, \zeta \vdash n$,
the number of integer points in $\mathrm{CR}(\lambda, \mu; \zeta)$ equals
$\sum_{\nu \vdash n} K_{\nu \zeta}\, g(\lambda, \mu, \nu)$. -/
theorem intPointCount_crPolytope_eq_sum_kostkaNumber_mul_spechtKroneckerCoeff {n : ℕ}
    (lam mu zeta : n.Partition) :
    intPointCount (crPolytope lam mu (partVec zeta)) =
      ∑ nu : n.Partition,
        TauCeti.kostkaNumber nu zeta * TauCeti.spechtKroneckerCoeff lam mu nu := by
  rw [← lrMultitableauCount_eq_intPointCount_crPolytope,
    lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber lam mu (partVec zeta)
      (isWeakComp_iff.mpr (sum_partVec zeta)), compPartition_partVec]
  exact Finset.sum_congr rfl fun nu _ ↦ mul_comm _ _

/-- **Clausen–Meier / Dvir Corollary (1)**: if $g(\lambda, \mu, \nu) > 0$, then
$\nu_1 \le |\lambda \cap \mu|$. -/
theorem rowLen_zero_le_partInterSize_of_spechtKroneckerCoeff_pos {n : ℕ}
    (lam mu nu : n.Partition) (hpos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu) :
    (YoungDiagram.ofPartition nu).rowLen 0 ≤ partInterSize lam mu := by
  have hcnt : 0 < intPointCount (crPolytope lam mu (partVec nu)) := by
    rw [intPointCount_crPolytope_eq_sum_kostkaNumber_mul_spechtKroneckerCoeff]
    have hle := Finset.single_le_sum
      (f := fun α : n.Partition ↦
        TauCeti.kostkaNumber α nu * TauCeti.spechtKroneckerCoeff lam mu α)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ nu)
    rw [TauCeti.kostkaNumber_self, one_mul] at hle
    exact lt_of_lt_of_le hpos hle
  rw [intPointCount_def, Nat.card_pos_iff] at hcnt
  obtain ⟨⟨X, hX, _⟩⟩ := hcnt
  exact rowLen_zero_le_partInterSize_of_nonempty_crPolytope lam mu nu ⟨X, hX⟩

/-- **Clausen–Meier / Dvir Corollary (2)**: for any partitions $\lambda, \mu \vdash n$, there
exists a partition $\nu \vdash n$ such that $g(\lambda, \mu, \nu) > 0$ and
$\nu_1 = |\lambda \cap \mu|$. -/
theorem exists_spechtKroneckerCoeff_pos_rowLen_zero_eq_partInterSize {n : ℕ}
    (lam mu : n.Partition) :
    ∃ nu : n.Partition, 0 < TauCeti.spechtKroneckerCoeff lam mu nu ∧
      (YoungDiagram.ofPartition nu).rowLen 0 = partInterSize lam mu := by
  let k := partInterSize lam mu
  have hk_le_n : k ≤ n := by
    calc k = (partInterDiagram (YoungDiagram.ofPartition lam)
          (YoungDiagram.ofPartition mu)).card := partInterSize_def lam mu
      _ ≤ (YoungDiagram.ofPartition lam).card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
            (by rw [partInterDiagram_def]; exact inf_le_left))
      _ = n := YoungDiagram.card_ofPartition lam
  have hn0k : n = 0 ∨ 0 < k := by
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      have hmem (D : YoungDiagram) (hD : D.card = n) : (0, 0) ∈ D := by
        by_contra h00
        have he : D.cells = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h00 (D.up_left_mem (Nat.zero_le x.1) (Nat.zero_le x.2) hx)
        have hc : D.card = 0 := by change D.cells.card = 0; rw [he, Finset.card_empty]
        exact hn (hD.symm.trans hc)
      have h00 : (0, 0) ∈ partInterDiagram (YoungDiagram.ofPartition lam)
          (YoungDiagram.ofPartition mu) := by
        rw [← YoungDiagram.mem_cells, cells_partInterDiagram, Finset.mem_inter,
          YoungDiagram.mem_cells, YoungDiagram.mem_cells]
        exact ⟨hmem _ (YoungDiagram.card_ofPartition lam),
          hmem _ (YoungDiagram.card_ofPartition mu)⟩
      dsimp only [k]; rw [partInterSize_def]
      exact Finset.card_pos.mpr ⟨(0, 0), (YoungDiagram.mem_cells _).mpr h00⟩
  obtain ⟨zeta, hrow0, hrows⟩ :=
    exists_hookPartition (n := n) (k := k) (ℓ := n - k) (Nat.add_sub_of_le hk_le_n) hn0k
  have hpos := intPointCount_crPolytope_hook_pos (n - k) n k lam mu zeta
    (Nat.add_sub_of_le hk_le_n) hrow0 hrows le_rfl
  rw [intPointCount_crPolytope_eq_sum_kostkaNumber_mul_spechtKroneckerCoeff] at hpos
  have hex : ∃ nu : n.Partition,
      0 < TauCeti.kostkaNumber nu zeta * TauCeti.spechtKroneckerCoeff lam mu nu := by
    by_contra h
    push Not at h
    have h0 : (∑ nu : n.Partition,
        TauCeti.kostkaNumber nu zeta * TauCeti.spechtKroneckerCoeff lam mu nu) = 0 :=
      Finset.sum_eq_zero fun nu _ ↦ Nat.eq_zero_of_le_zero (h nu)
    omega
  obtain ⟨nu, hterm⟩ := hex
  have hk_pos : 0 < TauCeti.kostkaNumber nu zeta := Nat.pos_of_mul_pos_right hterm
  have hg_pos : 0 < TauCeti.spechtKroneckerCoeff lam mu nu := Nat.pos_of_mul_pos_left hterm
  have hle_row : k ≤ (YoungDiagram.ofPartition nu).rowLen 0 := by
    have hsum := TauCeti.sum_le_sum_take_rowLens_of_diagramKostkaNumber_ne_zero
      (by simpa [TauCeti.kostkaNumber_def] using hk_pos.ne') 1
    rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, Finset.sum_range_one,
      Finset.sum_range_one, hrow0] at hsum
    exact hsum
  have hge_row : (YoungDiagram.ofPartition nu).rowLen 0 ≤ k :=
    rowLen_zero_le_partInterSize_of_spechtKroneckerCoeff_pos lam mu nu hg_pos
  exact ⟨nu, hg_pos, le_antisymm hge_row hle_row⟩

end ClausenMeierDvir

end Papers.arxiv_2510_16278
