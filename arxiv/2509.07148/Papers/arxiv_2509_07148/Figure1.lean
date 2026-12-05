module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On algebras of conjugacy
   classes of symmetric groups with respect to Young subgroups", arXiv:2509.07148 (v1),
   https://arxiv.org/abs/2509.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2509_07148.Necklaces

import Mathlib.Tactic.FinCases

/-!
# Figure 1: Five Necklaces and Their Neck-Mess Automorphism Group

This module formalizes Figure 1 (`\label{fig:1}`,
`hurwitz.tex:369-379` and MetaPost figures
`necklace.1`–`necklace.5`) of Yury A. Neretin, *On algebras of conjugacy classes of symmetric
groups with respect to Young subgroups* (`arXiv:2509.07148v1`).

Reading the bead circles of `necklace.1`–`necklace.5` counterclockwise starting from the top bead
$90^\circ$ (`0` = white, `1` = black):

1. `fig1Necklace1`: 6 beads `![0, 1, 0, 0, 0, 1]` (black beads at $150^\circ, 30^\circ$;
   reflection-symmetric across the vertical axis, rotationally trivial: $\mathrm{Aut} \cong
   \mathbb{Z}_1$).
2. `fig1Necklace2`: 6 beads `![0, 1, 0, 0, 1, 0]` (antipodal black beads at $150^\circ, 330^\circ$:
   $\mathrm{Aut} \cong \mathbb{Z}_2$).
3. `fig1Necklace3`: 6 alternating beads `![0, 1, 0, 1, 0, 1]` (black beads at $150^\circ, 270^\circ,
   30^\circ$: $\mathrm{Aut} \cong \mathbb{Z}_3$).
4. `fig1Necklace4`: 6 alternating beads `![1, 0, 1, 0, 1, 0]` (black beads at $90^\circ, 210^\circ,
   330^\circ$; distinct bead record isomorphic to `fig1Necklace3`, with $\mathrm{Aut} \cong
   \mathbb{Z}_3$).
5. `fig1Necklace5`: 1 black bead `![1]` of length 1 ($\mathrm{Aut} \cong \mathbb{Z}_1$).

## Main declarations

- `Papers.«arxiv-2509.07148».fig1Necklace1`–`fig1Necklace5` and `fig1NeckMess`: the five drawn
  2-color necklaces and their 5-component neck mess.
- `Papers.«arxiv-2509.07148».fig1Necklace3_ne_fig1Necklace4`, `fig1Iso34`, and
  `fig1BlockRep_pairwise`: distinctness and isomorphism of necklaces 3) and 4), together with
  pairwise non-isomorphism of the four representative types `{1, 2, 3, 5}`.
- `Papers.«arxiv-2509.07148».autFig1Necklace1MulEquiv`–`autFig1Necklace5MulEquiv` and
  `card_aut_fig1Necklaces`: cyclic group isomorphisms onto `Multiplicative (ZMod n)` for
  $n = 1, 2, 3, 3, 1$.
- `Papers.«arxiv-2509.07148».autFig1NeckMessMulEquiv` and `card_aut_fig1NeckMess`: explicit
  multiplicative group isomorphism
  `NeckMess.Aut fig1NeckMess ≃* Multiplicative (ZMod 2) ×
    TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 2)` (of order $36$).

## Source correspondence

- Figure 1 (`\label{fig:1}`, `hurwitz.tex:369-379`,
  `necklace.1`–`necklace.5`): `fig1Necklace1`–`fig1Necklace5`, `fig1NeckMess`, `fig1Iso34`,
  `autFig1Necklace1MulEquiv`–`autFig1Necklace5MulEquiv`, `autFig1NeckMessMulEquiv`.
-/

public section

namespace Papers.arxiv_2509_07148

/-! ### 1. The Five Necklaces of Figure 1 (`necklace.1`–`necklace.5`) -/

/-- Necklace 1) of Figure 1 (`necklace.1`): 6 beads `(W, B, W, W, W, B)` counterclockwise from
$90^\circ$ (`0` = white, `1` = black). Has reflection symmetry across the vertical axis, while its
rotational automorphism group `Necklace.Aut` is trivial ($\mathbb{Z}_1$). -/
@[expose] def fig1Necklace1 : Necklace (Fin 2) where
  lenPred := 5
  bead
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 1

/-- Necklace 2) of Figure 1 (`necklace.2`): 6 beads `(W, B, W, W, B, W)` with two antipodal black
beads and rotational symmetry of order $2$ ($\mathbb{Z}_2$). -/
@[expose] def fig1Necklace2 : Necklace (Fin 2) where
  lenPred := 5
  bead
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 0
    | 4 => 1
    | 5 => 0

/-- Necklace 3) of Figure 1 (`necklace.3`): 6 alternating beads `(W, B, W, B, W, B)` with
rotational symmetry of order $3$ ($\mathbb{Z}_3$). -/
@[expose] def fig1Necklace3 : Necklace (Fin 2) where
  lenPred := 5
  bead
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 1
    | 4 => 0
    | 5 => 1

/-- Necklace 4) of Figure 1 (`necklace.4`): 6 alternating beads `(B, W, B, W, B, W)`, distinct as
a parameterized bead tuple from `fig1Necklace3` and isomorphic to it via a one-step rotation. -/
@[expose] def fig1Necklace4 : Necklace (Fin 2) where
  lenPred := 5
  bead
    | 0 => 1
    | 1 => 0
    | 2 => 1
    | 3 => 0
    | 4 => 1
    | 5 => 0

/-- Necklace 5) of Figure 1 (`necklace.5`): 1 black bead `(B)` of length $1$ ($\mathbb{Z}_1$). -/
@[expose] def fig1Necklace5 : Necklace (Fin 2) where
  lenPred := 0
  bead _ := 1

/-- The 5-component neck mess `P = {p₁, p₂, p₃, p₄, p₅}` depicted in Figure 1. -/
@[expose] def fig1NeckMess : NeckMess (Fin 2) where
  count := 5
  item
    | 0 => fig1Necklace1
    | 1 => fig1Necklace2
    | 2 => fig1Necklace3
    | 3 => fig1Necklace4
    | 4 => fig1Necklace5

/-! ### 2. Isomorphism `3) ≅ 4)` and Pairwise Non-Isomorphism of `{1, 2, 3, 5}` -/

/-- Necklaces 3) and 4) in Figure 1 have distinct bead colorings at position `0`. -/
theorem fig1Necklace3_ne_fig1Necklace4 : fig1Necklace3 ≠ fig1Necklace4 := by
  intro h
  have h0 : fig1Necklace3.bead 0 = fig1Necklace4.bead 0 := by rw [h]
  revert h0
  decide

/-- Explicit one-step cyclic rotation isomorphism between necklaces 3) and 4) of Figure 1. -/
@[expose] def fig1Iso34 : Necklace.Iso fig1Necklace3 fig1Necklace4 where
  toEquiv := finRotate 6
  bead_apply i := by
    fin_cases i <;> rfl
  rotate_apply _ := rfl

/-- Necklaces 3) and 4) of Figure 1 are isomorphic (`\label{fig:1}`). -/
theorem fig1Necklace3_iso_fig1Necklace4 :
    Nonempty (Necklace.Iso fig1Necklace3 fig1Necklace4) :=
  ⟨fig1Iso34⟩

private lemma blackCount_eq_of_iso {p q : Necklace (Fin 2)} (φ : Necklace.Iso p q) :
    (Finset.univ.filter fun i : Fin (p.lenPred + 1) => p.bead i = 1).card =
      (Finset.univ.filter fun j : Fin (q.lenPred + 1) => q.bead j = 1).card := by
  refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [φ.map_bead, hi]
  · intro i₁ _ i₂ _ h
    exact φ.toEquiv.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨φ.symm j, ?_, φ.self_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← φ.map_bead, φ.self_symm_apply, hj]

/-- The four pairwise non-isomorphic representative necklaces `{1), 2), 3), 5)}` of Figure 1. -/
@[expose] def fig1BlockRep : Fin 4 → Necklace (Fin 2)
  | 0 => fig1Necklace1
  | 1 => fig1Necklace2
  | 2 => fig1Necklace3
  | 3 => fig1Necklace5

/-- Multiplicities `(1, 1, 2, 1)` of the four representative necklaces in `fig1NeckMess`. -/
@[expose] def fig1BlockMult : Fin 4 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 1

/-- The four representative necklaces `fig1Necklace1`, `fig1Necklace2`, `fig1Necklace3`, and
`fig1Necklace5` are pairwise non-isomorphic. -/
theorem fig1BlockRep_pairwise :
    Pairwise fun l₁ l₂ : Fin 4 => IsEmpty (Necklace.Iso (fig1BlockRep l₁) (fig1BlockRep l₂)) := by
  have h12 : IsEmpty (Necklace.Iso fig1Necklace1 fig1Necklace2) := by
    refine ⟨fun φ => ?_⟩
    have hb1 : fig1Necklace2.bead
        ((finRotate (fig1Necklace2.lenPred + 1))^[1] (φ 0)) = 1 := by
      have h := φ.map_bead 1
      rwa [φ.apply_eq_finRotate_iterate 1] at h
    have hb5 : fig1Necklace2.bead
        ((finRotate (fig1Necklace2.lenPred + 1))^[5] (φ 0)) = 1 := by
      have h := φ.map_bead 5
      rwa [φ.apply_eq_finRotate_iterate 5] at h
    generalize φ 0 = j at hb1 hb5
    fin_cases j <;> revert hb1 hb5 <;> decide
  have hdiff : ∀ {p q : Necklace (Fin 2)},
      (p.lenPred ≠ q.lenPred ∨
        (Finset.univ.filter fun i : Fin (p.lenPred + 1) => p.bead i = 1).card ≠
          (Finset.univ.filter fun j : Fin (q.lenPred + 1) => q.bead j = 1).card) →
      IsEmpty (Necklace.Iso p q) := by
    intro p q h
    refine ⟨fun φ => ?_⟩
    rcases h with hlen | hcnt
    · exact hlen φ.lenPred_eq
    · exact hcnt (blackCount_eq_of_iso φ)
  intro l₁ l₂ hne
  fin_cases l₁ <;> fin_cases l₂
  · exact absurd rfl hne
  · exact h12
  · exact hdiff (Or.inr (by decide))
  · exact hdiff (Or.inl (by decide))
  · exact ⟨fun φ => h12.false φ.symm⟩
  · exact absurd rfl hne
  · exact hdiff (Or.inr (by decide))
  · exact hdiff (Or.inl (by decide))
  · exact hdiff (Or.inr (by decide))
  · exact hdiff (Or.inr (by decide))
  · exact absurd rfl hne
  · exact hdiff (Or.inl (by decide))
  · exact hdiff (Or.inl (by decide))
  · exact hdiff (Or.inl (by decide))
  · exact hdiff (Or.inl (by decide))
  · exact absurd rfl hne

/-! ### 3. Cyclic Automorphism Groups of Orders `1, 2, 3, 3, 1` -/

/-- `Necklace.Aut fig1Necklace1` has cardinality `1` (reflection does not preserve cyclic order). -/
theorem card_aut_fig1Necklace1 : Fintype.card (Necklace.Aut fig1Necklace1) = 1 := by
  have hsub : Subsingleton (Necklace.Aut fig1Necklace1) := by
    refine ⟨fun φ ψ => ?_⟩
    have htriv : ∀ χ : Necklace.Aut fig1Necklace1, χ = 1 := by
      intro χ
      have hb1 : fig1Necklace1.bead
          ((finRotate (fig1Necklace1.lenPred + 1))^[1] (χ 0)) = 1 := by
        have h := χ.map_bead 1
        rwa [χ.apply_eq_finRotate_iterate 1] at h
      have hb5 : fig1Necklace1.bead
          ((finRotate (fig1Necklace1.lenPred + 1))^[5] (χ 0)) = 1 := by
        have h := χ.map_bead 5
        rwa [χ.apply_eq_finRotate_iterate 5] at h
      have hχ0 : χ 0 = 0 := by
        generalize χ 0 = j at hb1 hb5
        fin_cases j <;> first | rfl | (exfalso; revert hb1 hb5; decide)
      exact Necklace.Iso.ext_zero hχ0
    exact (htriv φ).trans (htriv ψ).symm
  exact Fintype.card_eq_one_iff.mpr ⟨1, fun φ => Subsingleton.elim φ 1⟩

/-- Explicit order-2 rotation automorphism of `fig1Necklace2` (`i ↦ i + 3 mod 6`). -/
@[expose] def fig1Aut2Gen : Necklace.Aut fig1Necklace2 where
  toEquiv := finRotate 6 ^ 3
  bead_apply i := by fin_cases i <;> decide
  rotate_apply i := by fin_cases i <;> decide

/-- `Necklace.Aut fig1Necklace2` has cardinality `2`. -/
theorem card_aut_fig1Necklace2 : Fintype.card (Necklace.Aut fig1Necklace2) = 2 := by
  have hle : Fintype.card (Necklace.Aut fig1Necklace2) ≤ 2 := by
    let S : Finset (Fin (fig1Necklace2.lenPred + 1)) := {1, 4}
    have hf : Function.Injective (fun φ : Necklace.Aut fig1Necklace2 =>
        (⟨φ 1, by
          have hb : fig1Necklace2.bead (φ 1) = 1 := φ.map_bead 1
          generalize φ 1 = j at hb ⊢
          fin_cases j <;> revert hb <;> decide⟩ :
          {j : Fin (fig1Necklace2.lenPred + 1) // j ∈ S})) := by
      intro φ ψ h
      have h1 : φ 1 = ψ 1 := congrArg Subtype.val h
      have h0 : φ 0 = ψ 0 := (finRotate (fig1Necklace2.lenPred + 1)).injective (by
        have hp : φ 1 = finRotate (fig1Necklace2.lenPred + 1) (φ 0) := φ.map_finRotate 0
        have hq : ψ 1 = finRotate (fig1Necklace2.lenPred + 1) (ψ 0) := ψ.map_finRotate 0
        exact hp.symm.trans (h1.trans hq))
      exact Necklace.Iso.ext_zero h0
    have hcardSub : Fintype.card {j : Fin (fig1Necklace2.lenPred + 1) // j ∈ S} = 2 := by
      rw [Fintype.card_coe]
      decide
    simpa [hcardSub] using Fintype.card_le_of_injective _ hf
  have hne : (1 : Necklace.Aut fig1Necklace2) ≠ fig1Aut2Gen := by
    intro h
    have h0 : (1 : Necklace.Aut fig1Necklace2) 0 = fig1Aut2Gen 0 := by rw [h]
    revert h0; decide
  have hge : 2 ≤ Fintype.card (Necklace.Aut fig1Necklace2) :=
    Fintype.one_lt_card_iff.mpr ⟨1, fig1Aut2Gen, hne⟩
  exact Nat.le_antisymm hle hge

/-- Explicit order-3 rotation automorphism of `fig1Necklace3` (`i ↦ i + 2 mod 6`). -/
@[expose] def fig1Aut3Gen : Necklace.Aut fig1Necklace3 where
  toEquiv := finRotate 6 ^ 2
  bead_apply i := by fin_cases i <;> decide
  rotate_apply i := by fin_cases i <;> decide

/-- `Necklace.Aut fig1Necklace3` has cardinality `3`. -/
theorem card_aut_fig1Necklace3 : Fintype.card (Necklace.Aut fig1Necklace3) = 3 := by
  have hle : Fintype.card (Necklace.Aut fig1Necklace3) ≤ 3 := by
    let S : Finset (Fin (fig1Necklace3.lenPred + 1)) := {0, 2, 4}
    have hf : Function.Injective (fun φ : Necklace.Aut fig1Necklace3 =>
        (⟨φ 0, by
          have hb : fig1Necklace3.bead (φ 0) = 0 := φ.map_bead 0
          generalize φ 0 = j at hb ⊢
          fin_cases j <;> revert hb <;> decide⟩ :
          {j : Fin (fig1Necklace3.lenPred + 1) // j ∈ S})) := by
      intro φ ψ h
      exact Necklace.Iso.ext_zero (congrArg Subtype.val h)
    have hcardSub : Fintype.card {j : Fin (fig1Necklace3.lenPred + 1) // j ∈ S} = 3 := by
      rw [Fintype.card_coe]
      decide
    simpa [hcardSub] using Fintype.card_le_of_injective _ hf
  have hne : (1 : Necklace.Aut fig1Necklace3) ≠ fig1Aut3Gen := by
    intro h
    have h0 : (1 : Necklace.Aut fig1Necklace3) 0 = fig1Aut3Gen 0 := by rw [h]
    revert h0; decide
  have hne2 : (fig1Aut3Gen * fig1Aut3Gen) ≠ 1 ∧ fig1Aut3Gen * fig1Aut3Gen ≠ fig1Aut3Gen := by
    constructor
    · intro h
      have h0 : (fig1Aut3Gen * fig1Aut3Gen) 0 = (1 : Necklace.Aut fig1Necklace3) 0 := by rw [h]
      revert h0; decide
    · intro h
      have h0 : (fig1Aut3Gen * fig1Aut3Gen) 0 = fig1Aut3Gen 0 := by rw [h]
      revert h0; decide
  have hge : 3 ≤ ({1, fig1Aut3Gen, fig1Aut3Gen * fig1Aut3Gen} :
      Finset (Necklace.Aut fig1Necklace3)).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne2.2.symm]
    · simp [hne, hne2.1.symm]
  have hge' : 3 ≤ Fintype.card (Necklace.Aut fig1Necklace3) :=
    hge.trans (Finset.card_le_univ _)
  exact Nat.le_antisymm hle hge'

/-- Conjugation group isomorphism `Necklace.Aut fig1Necklace3 ≃* Necklace.Aut fig1Necklace4`
induced by `fig1Iso34`. -/
def autFig1Necklace3MulEquiv4 :
    Necklace.Aut fig1Necklace3 ≃* Necklace.Aut fig1Necklace4 where
  toFun φ := (fig1Iso34.symm.trans φ).trans fig1Iso34
  invFun ψ := (fig1Iso34.trans ψ).trans fig1Iso34.symm
  left_inv φ := by
    dsimp only
    rw [← Necklace.Iso.trans_assoc, ← Necklace.Iso.trans_assoc, Necklace.Iso.self_trans_symm,
      Necklace.Iso.refl_trans, Necklace.Iso.trans_assoc, Necklace.Iso.self_trans_symm,
      Necklace.Iso.trans_refl]
  right_inv ψ := by
    dsimp only
    rw [← Necklace.Iso.trans_assoc, ← Necklace.Iso.trans_assoc, Necklace.Iso.symm_trans_self,
      Necklace.Iso.refl_trans, Necklace.Iso.trans_assoc, Necklace.Iso.symm_trans_self,
      Necklace.Iso.trans_refl]
  map_mul' φ ψ := by
    change (fig1Iso34.symm.trans (ψ.trans φ)).trans fig1Iso34 =
      ((fig1Iso34.symm.trans ψ).trans fig1Iso34).trans ((fig1Iso34.symm.trans φ).trans fig1Iso34)
    rw [Necklace.Iso.trans_assoc (fig1Iso34.symm.trans ψ) fig1Iso34 _,
      ← Necklace.Iso.trans_assoc fig1Iso34 (fig1Iso34.symm.trans φ) fig1Iso34,
      ← Necklace.Iso.trans_assoc fig1Iso34 fig1Iso34.symm φ,
      Necklace.Iso.self_trans_symm, Necklace.Iso.refl_trans,
      ← Necklace.Iso.trans_assoc, ← Necklace.Iso.trans_assoc]

/-- `Necklace.Aut fig1Necklace4` has cardinality `3`. -/
theorem card_aut_fig1Necklace4 : Fintype.card (Necklace.Aut fig1Necklace4) = 3 :=
  (Fintype.card_congr autFig1Necklace3MulEquiv4.symm.toEquiv).trans card_aut_fig1Necklace3

/-- `Necklace.Aut fig1Necklace5` has cardinality `1`. -/
theorem card_aut_fig1Necklace5 : Fintype.card (Necklace.Aut fig1Necklace5) = 1 :=
  Nat.eq_one_of_dvd_one (Necklace.card_aut_dvd_length fig1Necklace5)

/-- Combined cardinality check for all five necklaces of Figure 1: `(1, 2, 3, 3, 1)`. -/
theorem card_aut_fig1Necklaces :
    Fintype.card (Necklace.Aut fig1Necklace1) = 1 ∧
      Fintype.card (Necklace.Aut fig1Necklace2) = 2 ∧
      Fintype.card (Necklace.Aut fig1Necklace3) = 3 ∧
      Fintype.card (Necklace.Aut fig1Necklace4) = 3 ∧
      Fintype.card (Necklace.Aut fig1Necklace5) = 1 :=
  ⟨card_aut_fig1Necklace1, card_aut_fig1Necklace2, card_aut_fig1Necklace3,
    card_aut_fig1Necklace4, card_aut_fig1Necklace5⟩

private noncomputable def zmodMulEquivOfCyclicCard {G : Type*} [Group G] [Fintype G]
    (hcyc : IsCyclic G) {n : ℕ} (hn : Fintype.card G = n) :
    G ≃* Multiplicative (ZMod n) := by
  have hnat : Nat.card G = n := (Nat.card_eq_fintype_card (α := G)).trans hn
  exact (hnat ▸ (zmodCyclicMulEquiv hcyc).symm)

/-- `Necklace.Aut fig1Necklace1 ≃* Multiplicative (ZMod 1)`. -/
noncomputable def autFig1Necklace1MulEquiv :
    Necklace.Aut fig1Necklace1 ≃* Multiplicative (ZMod 1) :=
  zmodMulEquivOfCyclicCard (Necklace.isCyclic_aut fig1Necklace1) card_aut_fig1Necklace1

/-- `Necklace.Aut fig1Necklace2 ≃* Multiplicative (ZMod 2)`. -/
noncomputable def autFig1Necklace2MulEquiv :
    Necklace.Aut fig1Necklace2 ≃* Multiplicative (ZMod 2) :=
  zmodMulEquivOfCyclicCard (Necklace.isCyclic_aut fig1Necklace2) card_aut_fig1Necklace2

/-- `Necklace.Aut fig1Necklace3 ≃* Multiplicative (ZMod 3)`. -/
noncomputable def autFig1Necklace3MulEquiv :
    Necklace.Aut fig1Necklace3 ≃* Multiplicative (ZMod 3) :=
  zmodMulEquivOfCyclicCard (Necklace.isCyclic_aut fig1Necklace3) card_aut_fig1Necklace3

/-- `Necklace.Aut fig1Necklace4 ≃* Multiplicative (ZMod 3)`. -/
noncomputable def autFig1Necklace4MulEquiv :
    Necklace.Aut fig1Necklace4 ≃* Multiplicative (ZMod 3) :=
  zmodMulEquivOfCyclicCard (Necklace.isCyclic_aut fig1Necklace4) card_aut_fig1Necklace4

/-- `Necklace.Aut fig1Necklace5 ≃* Multiplicative (ZMod 1)`. -/
noncomputable def autFig1Necklace5MulEquiv :
    Necklace.Aut fig1Necklace5 ≃* Multiplicative (ZMod 1) :=
  zmodMulEquivOfCyclicCard (Necklace.isCyclic_aut fig1Necklace5) card_aut_fig1Necklace5

/-! ### 4. Neck-Mess Automorphism Group $\mathbb{Z}_2 \times (S_2 \ltimes (\mathbb{Z}_3)^2)$ -/

private def fig1IndexToSigma : Fin 5 ≃ Σ l : Fin 4, Fin (fig1BlockMult l) where
  toFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩
    | 1 => ⟨1, ⟨0, by decide⟩⟩
    | 2 => ⟨2, ⟨0, by decide⟩⟩
    | 3 => ⟨2, ⟨1, by decide⟩⟩
    | 4 => ⟨3, ⟨0, by decide⟩⟩
  invFun
    | ⟨0, ⟨0, _⟩⟩ => 0
    | ⟨1, ⟨0, _⟩⟩ => 1
    | ⟨2, ⟨0, _⟩⟩ => 2
    | ⟨2, ⟨1, _⟩⟩ => 3
    | ⟨3, ⟨0, _⟩⟩ => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨l, b⟩
    fin_cases l <;> fin_cases b <;> rfl

private def fig1ComponentIso : (i : Fin 5) →
    Necklace.Iso (fig1NeckMess.item i) (fig1BlockRep (fig1IndexToSigma i).1)
  | ⟨0, _⟩ => Necklace.Iso.refl fig1Necklace1
  | ⟨1, _⟩ => Necklace.Iso.refl fig1Necklace2
  | ⟨2, _⟩ => Necklace.Iso.refl fig1Necklace3
  | ⟨3, _⟩ => fig1Iso34.symm
  | ⟨4, _⟩ => Necklace.Iso.refl fig1Necklace5

/-- Explicit neck-mess isomorphism grouping `fig1NeckMess = [p₁, p₂, p₃, p₄, p₅]` into the block
decomposition `NeckMess.ofBlocks fig1BlockMult fig1BlockRep` (using `fig1Iso34.symm` on the 4th
component). -/
noncomputable def fig1NeckMessIsoBlocks :
    NeckMess.Iso fig1NeckMess (NeckMess.ofBlocks fig1BlockMult fig1BlockRep) where
  perm := fig1IndexToSigma.trans
    (NeckMess.ofBlocksIndexEquiv fig1BlockMult fig1BlockRep)
  beadIso i :=
    (fig1ComponentIso i).congr rfl
      (NeckMess.ofBlocks_item_indexEquiv fig1BlockMult fig1BlockRep
        (fig1IndexToSigma i).1 (fig1IndexToSigma i).2).symm

private def wreathMapMulEquiv {D D' ι : Type*} [Group D] [Group D'] (f : D ≃* D') :
    TauCeti.WreathProduct D ι ≃* TauCeti.WreathProduct D' ι where
  toFun := TauCeti.WreathProduct.map f.toMonoidHom
  invFun := TauCeti.WreathProduct.map f.symm.toMonoidHom
  left_inv w := by
    have h := DFunLike.congr_fun
      (TauCeti.WreathProduct.map_comp (ι := ι) f.symm.toMonoidHom f.toMonoidHom) w
    have hid : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id D := by
      ext x; exact f.symm_apply_apply x
    rw [hid, TauCeti.WreathProduct.map_id] at h
    exact h.symm
  right_inv w := by
    have h := DFunLike.congr_fun
      (TauCeti.WreathProduct.map_comp (ι := ι) f.toMonoidHom f.symm.toMonoidHom) w
    have hid : f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id D' := by
      ext x; exact f.apply_symm_apply x
    rw [hid, TauCeti.WreathProduct.map_id] at h
    exact h.symm
  map_mul' := map_mul _

private def piFin4DropTrivial (G : Fin 4 → Type*) [∀ l, Group (G l)]
    (h0 : Subsingleton (G 0)) (h3 : Subsingleton (G 3)) :
    (∀ l : Fin 4, G l) ≃* G 1 × G 2 where
  toFun w := (w 1, w 2)
  invFun p l :=
    match l with
    | 0 => 1
    | 1 => p.1
    | 2 => p.2
    | 3 => 1
  left_inv w := by
    funext l
    fin_cases l
    · exact @Subsingleton.elim _ h0 _ (w 0)
    · rfl
    · rfl
    · exact @Subsingleton.elim _ h3 _ (w 3)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **Figure 1 Neck-Mess Automorphism Theorem** (`\label{fig:1}`, `hurwitz.tex:376-378`):
the automorphism group of the 5-component neck mess `fig1NeckMess` is isomorphic to
`Multiplicative (ZMod 2) × TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 2)`
($\mathbb{Z}_2 \times (S_2 \ltimes (\mathbb{Z}_3)^2)$). -/
noncomputable def autFig1NeckMessMulEquiv :
    NeckMess.Aut fig1NeckMess ≃*
      Multiplicative (ZMod 2) × TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 2) := by
  have hsub0 : Subsingleton (Necklace.Aut (fig1BlockRep 0)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [show fig1BlockRep 0 = fig1Necklace1 from rfl,
      card_aut_fig1Necklace1])
  have hsub3 : Subsingleton (Necklace.Aut (fig1BlockRep 3)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [show fig1BlockRep 3 = fig1Necklace5 from rfl,
      card_aut_fig1Necklace5])
  have hw0 : Subsingleton (TauCeti.WreathProduct (Necklace.Aut (fig1BlockRep 0))
      (Fin (fig1BlockMult 0))) :=
    @Equiv.subsingleton _ _
      (TauCeti.WreathProduct.finOneEquiv (D := Necklace.Aut (fig1BlockRep 0))).toEquiv hsub0
  have hw3 : Subsingleton (TauCeti.WreathProduct (Necklace.Aut (fig1BlockRep 3))
      (Fin (fig1BlockMult 3))) :=
    @Equiv.subsingleton _ _
      (TauCeti.WreathProduct.finOneEquiv (D := Necklace.Aut (fig1BlockRep 3))).toEquiv hsub3
  let eBlocks := (NeckMess.Aut.mulEquivOfIso fig1NeckMessIsoBlocks).trans
    (NeckMess.autOfBlocksMulEquiv fig1BlockMult fig1BlockRep fig1BlockRep_pairwise)
  let eDrop := piFin4DropTrivial
    (fun l : Fin 4 => TauCeti.WreathProduct (Necklace.Aut (fig1BlockRep l)) (Fin (fig1BlockMult l)))
    hw0 hw3
  let eFactor1 : TauCeti.WreathProduct (Necklace.Aut fig1Necklace2) (Fin 1) ≃*
      Multiplicative (ZMod 2) :=
    TauCeti.WreathProduct.finOneEquiv.trans autFig1Necklace2MulEquiv
  let eFactor2 : TauCeti.WreathProduct (Necklace.Aut fig1Necklace3) (Fin 2) ≃*
      TauCeti.WreathProduct (Multiplicative (ZMod 3)) (Fin 2) :=
    wreathMapMulEquiv autFig1Necklace3MulEquiv
  exact (eBlocks.trans eDrop).trans (eFactor1.prodCongr eFactor2)

/-- The automorphism group of `fig1NeckMess` has order $2 \cdot (2! \cdot 3^2) = 36$. -/
theorem card_aut_fig1NeckMess : Fintype.card (NeckMess.Aut fig1NeckMess) = 36 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr autFig1NeckMessMulEquiv.toEquiv,
    Nat.card_prod, TauCeti.WreathProduct.card]
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)
  have hf2 : Nat.card (Fin 2) = 2 := Nat.card_fin 2
  rw [h2, h3, hf2]
  decide

end Papers.arxiv_2509_07148

end
