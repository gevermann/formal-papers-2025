module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.CombinedReduction

import Mathlib.Tactic.FinCases

/-!
# Section 6.2, Example 2: `H` and `⟨H, γ_T⟩` Orbit Partitions and Reduced Sums on `G₂`

Formalizes Section 6.2, Example 2 (`CountingEuerian.tex`, lines
919–971): the automorphism subgroup `H = ⟨τ₁, τ₂, τ₃, τ₄, τ₅⟩ ≤ exampleG2.Aut`, exact orbit
partitions and cardinalities (`|M₂/H| = 16`, `|S₁/H| = 10`, `|S₂/H| = 11`, and
`|M₂/⟨H,γ_T⟩| = |S₁/⟨H,γ_T⟩| = |S₂/⟨H,γ_T⟩| = 8`), explicit separation witnesses correcting lines
928, 945, 953, 960–961 (`15`, `10`, `7`), and evaluation of all reduced trace sums to `ec(G₂) = 88`.

## Main declarations

* `g2Tau1`, `g2Tau2`, `g2Tau3`, `g2Tau4`, `g2Tau5`, `g2AutSubgroup`: automorphism generators of
  `H ≤ exampleG2.Aut`.
* `exampleG2_ex2_orbit_counts_and_errata`: exact orbit counts (`16, 10, 11, 8, 8, 8`) and explicit
  separation of `{e₂+e₄+e₇}` from `{e₄+e₅+e₇, e₄+e₆+e₇}` under `H` and `{e₂+e₅+e₆, e₂+e₄+e₇}`
  from `{e₂, e₅, e₆}` under `⟨H, γ_T⟩`.
* `exampleG2_ex2_reduced_trace_sums`: all 6 reduced orbit trace sums for `W_{1,γ}` and `A_γ`
  evaluating to `88`.

## Source correspondence

Source file: `CountingEuerian.tex`, lines 919–971.

## Formalization Notes

* Lines 928, 943, 945, 953, 960–961: claims `|M_2/H| = 15`, `|S₂/H| = 10`, and `|·/⟨H,γ_T⟩| = 7`
  by grouping `{e₂+e₄+e₇}` with `{e₄+e₅+e₇, e₄+e₆+e₇}` and `{e₂+e₅+e₆, e₂+e₄+e₇}` with
  `{e₂, e₅, e₆, e₄+e₅+e₇, e₄+e₆+e₇, e₂+e₄+e₅+e₆+e₇}`; actual counts are `16`, `11`, and `8`.
-/

public section

open scoped BigOperators Nat Papers.arxiv_2502_02915

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-- Automorphism `τ₁` (`e₁ ↔ e₂`) of `G₂`. -/
def g2Tau1 : exampleG2.Aut where
  equivV := Equiv.refl _
  equivE :=
    { toFun := ![0, 10, 9, 3, 4, 5, 6, 7, 8, 2, 1, 11, 12, 13, 14, 15]
      invFun := ![0, 10, 9, 3, 4, 5, 6, 7, 8, 2, 1, 11, 12, 13, 14, 15]
      left_inv := by decide, right_inv := by decide }
  map_src := by decide
  map_rev := by decide

/-- Automorphism `τ₂` (`e₅ ↔ e₆`) of `G₂`. -/
def g2Tau2 : exampleG2.Aut where
  equivV := Equiv.refl _
  equivE :=
    { toFun := ![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 14, 13, 15]
      invFun := ![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 14, 13, 15]
      left_inv := by decide, right_inv := by decide }
  map_src := by decide
  map_rev := by decide

/-- Automorphism `τ₃` (`v₁ ↔ v₃`, `e₀ ↔ e₃`, `e₄ ↔ e₇`) of `G₂`. -/
def g2Tau3 : exampleG2.Aut where
  equivV :=
    { toFun := ![0, 3, 2, 1], invFun := ![0, 3, 2, 1]
      left_inv := by decide, right_inv := by decide }
  equivE :=
    { toFun := ![11, 1, 2, 8, 15, 13, 14, 12, 3, 9, 10, 0, 7, 5, 6, 4]
      invFun := ![11, 1, 2, 8, 15, 13, 14, 12, 3, 9, 10, 0, 7, 5, 6, 4]
      left_inv := by decide, right_inv := by decide }
  map_src := by decide
  map_rev := by decide

/-- Automorphism `τ₄` (`v₀ ↔ v₂`, `e₀ ↔ e₄`, `e₃ ↔ e₇`) of `G₂`. -/
def g2Tau4 : exampleG2.Aut where
  equivV :=
    { toFun := ![2, 1, 0, 3], invFun := ![2, 1, 0, 3]
      left_inv := by decide, right_inv := by decide }
  equivE :=
    { toFun := ![4, 9, 10, 7, 0, 5, 6, 3, 12, 1, 2, 15, 8, 13, 14, 11]
      invFun := ![4, 9, 10, 7, 0, 5, 6, 3, 12, 1, 2, 15, 8, 13, 14, 11]
      left_inv := by decide, right_inv := by decide }
  map_src := by decide
  map_rev := by decide

/-- Automorphism `τ₅` (`v₀ ↔ v₁, v₂ ↔ v₃, e₁ ↔ e₅, e₂ ↔ e₆, e₃ ↔ e₄`) of `G₂`. -/
def g2Tau5 : exampleG2.Aut where
  equivV :=
    { toFun := ![1, 0, 3, 2], invFun := ![1, 0, 3, 2]
      left_inv := by decide, right_inv := by decide }
  equivE :=
    { toFun := ![8, 5, 14, 4, 3, 1, 10, 15, 0, 13, 6, 12, 11, 9, 2, 7]
      invFun := ![8, 5, 14, 4, 3, 1, 10, 15, 0, 13, 6, 12, 11, 9, 2, 7]
      left_inv := by decide, right_inv := by decide }
  map_src := by decide
  map_rev := by decide

/-- Automorphism subgroup `H = ⟨τ₁, τ₂, τ₃, τ₄, τ₅⟩ ≤ exampleG2.Aut` from Section 6.2 Ex 2. -/
noncomputable def g2AutSubgroup : Subgroup exampleG2.Aut :=
  Subgroup.closure {g2Tau1, g2Tau2, g2Tau3, g2Tau4, g2Tau5}

private def fin256EquivFun8 : Fin 256 ≃ (Fin 8 → ZMod 2) where
  toFun m i := if (m.1 >>> i.1) % 2 == 1 then 1 else 0
  invFun f :=
    ⟨(f 0).val + 2 * (f 1).val + 4 * (f 2).val + 8 * (f 3).val + 16 * (f 4).val +
      32 * (f 5).val + 64 * (f 6).val + 128 * (f 7).val, by
      have h0 := (f 0).val_lt; have h1 := (f 1).val_lt; have h2 := (f 2).val_lt
      have h3 := (f 3).val_lt; have h4 := (f 4).val_lt; have h5 := (f 5).val_lt
      have h6 := (f 6).val_lt; have h7 := (f 7).val_lt; omega⟩
  left_inv m := by
    apply Fin.ext; dsimp
    have hval : ∀ c : ℕ, c < 2 →
        (if c == 1 then (1 : ZMod 2) else 0).val = c := by decide
    have hbit0 : (if m.1 % 2 == 1 then (1 : ZMod 2) else 0).val = m.1 % 2 :=
      hval _ (Nat.mod_lt _ (by decide))
    have hbit : ∀ i : ℕ,
        (if (m.1 >>> i) % 2 == 1 then (1 : ZMod 2) else 0).val = (m.1 / 2 ^ i) % 2 := fun i => by
      rw [Nat.shiftRight_eq_div_pow]; exact hval _ (Nat.mod_lt _ (by decide))
    rw [hbit0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6, hbit 7]
    have hm := m.2
    norm_num; omega
  right_inv f := by
    have hv : ∀ i : Fin 8, (f i).val < 2 := fun i => (f i).val_lt
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
    have h4 := hv 4; have h5 := hv 5; have h6 := hv 6; have h7 := hv 7
    have hb : ∀ i : Fin 8,
        ((if ((((f 0).val + 2 * (f 1).val + 4 * (f 2).val + 8 * (f 3).val + 16 * (f 4).val +
          32 * (f 5).val + 64 * (f 6).val + 128 * (f 7).val) >>> i.1) % 2 == 1) then
          (1 : ZMod 2) else 0) = f i) := fun i => by
      have hid : ∀ c : ZMod 2, (if c.val == 1 then (1 : ZMod 2) else 0) = c := by decide
      have hbit : (((f 0).val + 2 * (f 1).val + 4 * (f 2).val + 8 * (f 3).val + 16 * (f 4).val +
          32 * (f 5).val + 64 * (f 6).val + 128 * (f 7).val) >>> i.1) % 2 = (f i).val := by
        fin_cases i <;> simp [Nat.shiftRight_eq_div_pow] <;> omega
      rw [hbit]; exact hid (f i)
    exact funext hb

private noncomputable def g2EdgeEquivFin8 : exampleG2.Edge ≃ Fin 8 :=
  (orientationEdgeEquiv exampleG2 hExampleG2Orientation).symm.trans exampleG2OrientationEquivFin8

private theorem g2EdgeEquivFin8_symm_apply (i : Fin 8) :
    g2EdgeEquivFin8.symm i = exampleG2.edge ⟨i.1, by omega⟩ := by
  dsimp [g2EdgeEquivFin8]; rw [orientationEdgeEquiv_apply]; rfl

private theorem g2EdgeEquivFin8_edge (d : exampleG2.E) :
    g2EdgeEquivFin8 (exampleG2.edge d) = ⟨Fin.val d % 8, Nat.mod_lt _ (by decide)⟩ := by
  by_cases hd : d.1 < 8
  · have hmem : d ∈ exampleG2Orientation := (mem_exampleG2Orientation_iff d).mpr hd
    have heq : exampleG2.edge d =
        orientationEdgeEquiv exampleG2 hExampleG2Orientation ⟨d, hmem⟩ :=
      (orientationEdgeEquiv_apply exampleG2 hExampleG2Orientation ⟨d, hmem⟩).symm
    rw [g2EdgeEquivFin8, Equiv.trans_apply, heq, Equiv.symm_apply_apply]
    exact Fin.ext (Nat.mod_eq_of_lt hd).symm
  · have hmem : exampleG2.rev d ∈ exampleG2Orientation :=
      (IsOrientation.mem_rev_iff exampleG2 hExampleG2Orientation d).mpr
        (mt (mem_exampleG2Orientation_iff d).mp hd)
    have heq : exampleG2.edge d =
        orientationEdgeEquiv exampleG2 hExampleG2Orientation ⟨exampleG2.rev d, hmem⟩ :=
      (exampleG2.edge_rev d).symm.trans
        (orientationEdgeEquiv_apply exampleG2 hExampleG2Orientation ⟨exampleG2.rev d, hmem⟩).symm
    rw [g2EdgeEquivFin8, Equiv.trans_apply, heq, Equiv.symm_apply_apply]
    apply Fin.ext; rw [exampleG2OrientationEquivFin8_val]
    change (exampleG2.rev d).1 = d.1 % 8
    rw [exampleG2_rev_apply]; dsimp; omega

private noncomputable def g2Chain256Equiv : Chain₁ exampleG2 (ZMod 2) ≃ Fin 256 :=
  (chain₁ZModTwoEquivEdge exampleG2).toEquiv.trans
    ((Equiv.arrowCongr g2EdgeEquivFin8 (Equiv.refl (ZMod 2))).trans fin256EquivFun8.symm)

private def g2CoTo256Mask (x : Fin 32) : Fin 256 := ⟨4 * (x.1 % 2) + 16 * (x.1 / 2), by omega⟩

private theorem g2Chain256Equiv_coTreeBitChain (x : Fin 32) :
    g2Chain256Equiv (exampleG2BitChain x).1 = g2CoTo256Mask x := by
  dsimp only [g2Chain256Equiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  rw [Equiv.symm_apply_eq]; funext i
  change chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain x).1 (g2EdgeEquivFin8.symm i) =
    fin256EquivFun8 (g2CoTo256Mask x) i
  have hco (j : Fin 5) (d : Fin 16) (hd : (exampleG2CoEquiv j).1 = d) :
      chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain x).1 (exampleG2.edge d) =
        exampleG2BitEquiv x j := hd ▸ exampleG2BitChain_coord x j
  have htree (d : Fin 16) (hd : d ∈ exampleG2Tree.darts) :
      chain₁ZModTwoEquivEdge exampleG2 (exampleG2BitChain x).1 (exampleG2.edge d) = 0 :=
    (mem_edgeSubmodChain_iff exampleG2 (coTreeEdges exampleG2 exampleG2Tree)
      (exampleG2BitChain x).1).mp (exampleG2BitChain x).2 (exampleG2.edge d) (by simp [hd])
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> decide
  rw [g2EdgeEquivFin8_symm_apply]
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (⟨(0 : Fin 8).1, by omega⟩ : Fin 16) = 0 from rfl,
      htree 0 ((mem_exampleG2Tree_darts_iff 0).mpr (by decide))]
    exact (by decide : ∀ z : Fin 32, 0 = fin256EquivFun8 (g2CoTo256Mask z) 0) x
  · rw [show (⟨(1 : Fin 8).1, by omega⟩ : Fin 16) = 1 from rfl,
      htree 1 ((mem_exampleG2Tree_darts_iff 1).mpr (by decide))]
    exact (by decide : ∀ z : Fin 32, 0 = fin256EquivFun8 (g2CoTo256Mask z) 1) x
  · rw [show (⟨(2 : Fin 8).1, by omega⟩ : Fin 16) = 2 from rfl,
      hco 0 2 (exampleG2CoEquiv_val 0)]
    exact (by decide : ∀ z : Fin 32, exampleG2BitEquiv z 0 = fin256EquivFun8 (g2CoTo256Mask z) 2) x
  · rw [show (⟨(3 : Fin 8).1, by omega⟩ : Fin 16) = 3 from rfl,
      htree 3 ((mem_exampleG2Tree_darts_iff 3).mpr (by decide))]
    exact (by decide : ∀ z : Fin 32, 0 = fin256EquivFun8 (g2CoTo256Mask z) 3) x
  · rw [show (⟨(4 : Fin 8).1, by omega⟩ : Fin 16) = 4 from rfl,
      hco 1 4 (exampleG2CoEquiv_val 1)]
    exact (by decide : ∀ z : Fin 32, exampleG2BitEquiv z 1 = fin256EquivFun8 (g2CoTo256Mask z) 4) x
  · rw [show (⟨(5 : Fin 8).1, by omega⟩ : Fin 16) = 5 from rfl,
      hco 2 5 (exampleG2CoEquiv_val 2)]
    exact (by decide : ∀ z : Fin 32, exampleG2BitEquiv z 2 = fin256EquivFun8 (g2CoTo256Mask z) 5) x
  · rw [show (⟨(6 : Fin 8).1, by omega⟩ : Fin 16) = 6 from rfl,
      hco 3 6 (exampleG2CoEquiv_val 3)]
    exact (by decide : ∀ z : Fin 32, exampleG2BitEquiv z 3 = fin256EquivFun8 (g2CoTo256Mask z) 6) x
  · rw [show (⟨(7 : Fin 8).1, by omega⟩ : Fin 16) = 7 from rfl,
      hco 4 7 (exampleG2CoEquiv_val 4)]
    exact (by decide : ∀ z : Fin 32, exampleG2BitEquiv z 4 = fin256EquivFun8 (g2CoTo256Mask z) 7) x

private def g2TauPermFin8 : Fin 5 → Fin 8 → Fin 8 :=
  ![![0, 2, 1, 3, 4, 5, 6, 7], ![0, 1, 2, 3, 4, 6, 5, 7], ![3, 1, 2, 0, 7, 5, 6, 4],
    ![4, 1, 2, 7, 0, 5, 6, 3], ![0, 5, 6, 4, 3, 1, 2, 7]]

private def g2GenAut : Fin 5 → exampleG2.Aut := ![g2Tau1, g2Tau2, g2Tau3, g2Tau4, g2Tau5]

private def g2ActMask (p : Fin 8 → Fin 8) (m : Fin 256) : Fin 256 :=
  fin256EquivFun8.symm fun j => fin256EquivFun8 m (p j)

private def g2ActMaskNat (p : Fin 8 → Fin 8) (m : Fin 256) : Fin 256 :=
  ⟨(m.1 >>> (p 0).1) % 2 + 2 * ((m.1 >>> (p 1).1) % 2) +
    4 * ((m.1 >>> (p 2).1) % 2) + 8 * ((m.1 >>> (p 3).1) % 2) +
    16 * ((m.1 >>> (p 4).1) % 2) + 32 * ((m.1 >>> (p 5).1) % 2) +
    64 * ((m.1 >>> (p 6).1) % 2) + 128 * ((m.1 >>> (p 7).1) % 2), by
    have hlt (j : Fin 8) : (m.1 >>> (p j).1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
    have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6; have h7 := hlt 7; omega⟩

private theorem g2ActMask_eq_nat (p : Fin 8 → Fin 8) (m : Fin 256) :
    g2ActMask p m = g2ActMaskNat p m := by
  apply Fin.ext
  have hval : ∀ c : ℕ, c < 2 →
      (if c == 1 then (1 : ZMod 2) else 0).val = c := by decide
  have hb (j : Fin 8) :
      ((if (m.1 >>> (p j).1) % 2 == 1 then (1 : ZMod 2) else 0) : ZMod 2).val =
        (m.1 >>> (p j).1) % 2 := hval _ (Nat.mod_lt _ (by decide))
  dsimp [g2ActMask, fin256EquivFun8, g2ActMaskNat]
  rw [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7]

private theorem forall_fin256_of_fin16 {p : Fin 256 → Prop}
    (h16 : ∀ hi lo : Fin 16, p ⟨16 * hi.1 + lo.1, by omega⟩) (m : Fin 256) : p m := by
  have hm : (⟨16 * (m.1 / 16) + m.1 % 16, by omega⟩ : Fin 256) = m := Fin.ext (by dsimp; omega)
  exact hm ▸ h16 ⟨m.1 / 16, by omega⟩ ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩

private theorem g2_chain256Equiv_aut (k : Fin 5) (γ : Chain₁ exampleG2 (ZMod 2)) :
    g2Chain256Equiv (autChainEquiv exampleG2 (ZMod 2) (g2GenAut k) γ) =
      g2ActMask (g2TauPermFin8 k) (g2Chain256Equiv γ) := by
  have hinv : ∀ i : Fin 8, g2TauPermFin8 k (g2TauPermFin8 k i) = i :=
    (by decide : ∀ (a : Fin 5) (i : Fin 8), g2TauPermFin8 a (g2TauPermFin8 a i) = i) k
  have hmod : ∀ (a : Fin 5) (b : Fin 8),
      Fin.val ((g2GenAut a).equivE ⟨b.1, by omega⟩) % 8 = (g2TauPermFin8 a b).1 := by
    decide
  have hact : ∀ i : Fin 8,
      autEdgeEquiv exampleG2 (g2GenAut k) (g2EdgeEquivFin8.symm i) =
        g2EdgeEquivFin8.symm (g2TauPermFin8 k i) := fun i => by
    rw [g2EdgeEquivFin8_symm_apply, g2EdgeEquivFin8_symm_apply, autEdgeEquiv_edge]
    apply g2EdgeEquivFin8.injective; rw [g2EdgeEquivFin8_edge, g2EdgeEquivFin8_edge]
    apply Fin.ext; dsimp [Aut.smul_dart_def]
    rw [Aut.smul_dart_def]; exact (hmod k i).trans (Nat.mod_eq_of_lt (g2TauPermFin8 k i).2).symm
  dsimp only [g2Chain256Equiv, g2ActMask, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  congr 1; funext j
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    fin256EquivFun8.apply_symm_apply]
  have hc := chain₁ZModTwoEquivEdge_autChainEquiv exampleG2 (g2GenAut k) γ
    (g2EdgeEquivFin8.symm (g2TauPermFin8 k j))
  rw [hact, hinv j] at hc; exact hc

private theorem g2_chain256Equiv_add_canonical (γ : Chain₁ exampleG2 (ZMod 2)) :
    g2Chain256Equiv (γ + (canonicalElem exampleG2 exampleG2Tree).1) =
      ⟨(g2Chain256Equiv γ).1 ^^^ 240,
        Nat.xor_lt_two_pow (n := 8) (g2Chain256Equiv γ).2 (by decide)⟩ := by
  have hcan : g2Chain256Equiv (canonicalElem exampleG2 exampleG2Tree).1 = 240 := by
    rw [canonicalElem_exampleG2_eq, g2Chain256Equiv_coTreeBitChain]; decide
  have hlin : ∀ a b : Chain₁ exampleG2 (ZMod 2), ∀ j : Fin 8,
      fin256EquivFun8 (g2Chain256Equiv (a + b)) j =
        fin256EquivFun8 (g2Chain256Equiv a) j + fin256EquivFun8 (g2Chain256Equiv b) j := by
    intro a b j
    dsimp only [g2Chain256Equiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv]
    rw [fin256EquivFun8.apply_symm_apply]; simp [Equiv.arrowCongr]
  apply fin256EquivFun8.injective; funext j
  rw [hlin, hcan]
  refine forall_fin256_of_fin16 (p := fun m =>
    fin256EquivFun8 m j + fin256EquivFun8 240 j =
      fin256EquivFun8 ⟨m.1 ^^^ 240, Nat.xor_lt_two_pow (n := 8) m.2 (by decide)⟩ j)
    ?_ (g2Chain256Equiv γ)
  fin_cases j <;> decide

private def g2CompHRows : Fin 16 → Fin 16 → Fin 39 := ![
  ![0, 1, 2, 3, 2, 3, 4, 5, 1, 6, 3, 7, 3, 7, 5, 8],
  ![1, 6, 3, 9, 3, 9, 5, 10, 11, 12, 13, 14, 13, 14, 15, 16],
  ![2, 3, 17, 18, 17, 18, 19, 20, 3, 9, 18, 21, 18, 21, 20, 22],
  ![3, 7, 18, 21, 18, 21, 20, 23, 13, 14, 24, 25, 24, 25, 26, 27],
  ![2, 3, 17, 18, 17, 18, 19, 20, 3, 9, 18, 21, 18, 21, 20, 22],
  ![3, 7, 18, 21, 18, 21, 20, 23, 13, 14, 24, 25, 24, 25, 26, 27],
  ![4, 5, 19, 20, 19, 20, 28, 29, 5, 10, 20, 23, 20, 23, 29, 30],
  ![5, 8, 20, 22, 20, 22, 29, 30, 15, 16, 26, 27, 26, 27, 31, 32],
  ![1, 11, 3, 13, 3, 13, 5, 15, 6, 12, 9, 14, 9, 14, 10, 16],
  ![6, 12, 7, 14, 7, 14, 8, 16, 12, 33, 14, 34, 14, 34, 16, 35],
  ![3, 13, 18, 24, 18, 24, 20, 26, 7, 14, 21, 25, 21, 25, 23, 27],
  ![9, 14, 21, 25, 21, 25, 22, 27, 14, 34, 25, 36, 25, 36, 27, 37],
  ![3, 13, 18, 24, 18, 24, 20, 26, 7, 14, 21, 25, 21, 25, 23, 27],
  ![9, 14, 21, 25, 21, 25, 22, 27, 14, 34, 25, 36, 25, 36, 27, 37],
  ![5, 15, 20, 26, 20, 26, 29, 31, 8, 16, 22, 27, 22, 27, 30, 32],
  ![10, 16, 23, 27, 23, 27, 30, 32, 16, 35, 27, 37, 27, 37, 32, 38]]

private def g2CompH (m : Fin 256) : Fin 39 :=
  g2CompHRows ⟨m.1 / 16, by omega⟩ ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩

private def g2CompCombRows : Fin 16 → Fin 16 → Fin 9 := ![
  ![0, 1, 2, 3, 2, 3, 4, 1, 1, 4, 3, 5, 3, 5, 1, 6],
  ![1, 4, 3, 2, 3, 2, 1, 0, 6, 1, 5, 3, 5, 3, 4, 1],
  ![2, 3, 7, 8, 7, 8, 5, 3, 3, 2, 8, 7, 8, 7, 3, 5],
  ![3, 5, 8, 7, 8, 7, 3, 2, 5, 3, 7, 8, 7, 8, 2, 3],
  ![2, 3, 7, 8, 7, 8, 5, 3, 3, 2, 8, 7, 8, 7, 3, 5],
  ![3, 5, 8, 7, 8, 7, 3, 2, 5, 3, 7, 8, 7, 8, 2, 3],
  ![4, 1, 5, 3, 5, 3, 6, 1, 1, 0, 3, 2, 3, 2, 1, 4],
  ![1, 6, 3, 5, 3, 5, 1, 4, 4, 1, 2, 3, 2, 3, 0, 1],
  ![1, 6, 3, 5, 3, 5, 1, 4, 4, 1, 2, 3, 2, 3, 0, 1],
  ![4, 1, 5, 3, 5, 3, 6, 1, 1, 0, 3, 2, 3, 2, 1, 4],
  ![3, 5, 8, 7, 8, 7, 3, 2, 5, 3, 7, 8, 7, 8, 2, 3],
  ![2, 3, 7, 8, 7, 8, 5, 3, 3, 2, 8, 7, 8, 7, 3, 5],
  ![3, 5, 8, 7, 8, 7, 3, 2, 5, 3, 7, 8, 7, 8, 2, 3],
  ![2, 3, 7, 8, 7, 8, 5, 3, 3, 2, 8, 7, 8, 7, 3, 5],
  ![1, 4, 3, 2, 3, 2, 1, 0, 6, 1, 5, 3, 5, 3, 4, 1],
  ![0, 1, 2, 3, 2, 3, 4, 1, 1, 4, 3, 5, 3, 5, 1, 6]]

private def g2CompComb (m : Fin 256) : Fin 9 :=
  g2CompCombRows ⟨m.1 / 16, by omega⟩ ⟨m.1 % 16, Nat.mod_lt _ (by decide)⟩

private theorem g2CompH_inv : ∀ τ ∈ g2AutSubgroup, ∀ γ : Chain₁ exampleG2 (ZMod 2),
    g2CompH (g2Chain256Equiv (autChainEquiv exampleG2 (ZMod 2) τ γ)) =
      g2CompH (g2Chain256Equiv γ) := by
  intro τ hτ
  induction hτ using Subgroup.closure_induction with
  | mem g hg =>
    intro γ
    have hex : ∃ k : Fin 5, g = g2GenAut k := by
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    obtain ⟨k, rfl⟩ := hex; rw [g2_chain256Equiv_aut, g2ActMask_eq_nat]
    refine forall_fin256_of_fin16
      (p := fun m => g2CompH (g2ActMaskNat (g2TauPermFin8 k) m) = g2CompH m)
      ?_ (g2Chain256Equiv γ)
    fin_cases k <;> decide
  | one => intro γ; simp
  | mul g₁ g₂ _ _ ih₁ ih₂ => intro γ; rw [autChainEquiv_mul, ih₁, ih₂]
  | inv g _ ih => intro γ; rw [← ih (autChainEquiv exampleG2 (ZMod 2) g⁻¹ γ),
      ← autChainEquiv_mul, mul_inv_cancel, autChainEquiv_one]; rfl

private theorem g2CompComb_inv (γ : Chain₁ exampleG2 (ZMod 2)) :
    g2CompComb (g2Chain256Equiv (γ + (canonicalElem exampleG2 exampleG2Tree).1)) =
      g2CompComb (g2Chain256Equiv γ) := by
  rw [g2_chain256Equiv_add_canonical]
  refine forall_fin256_of_fin16
    (p := fun m => g2CompComb ⟨m.1 ^^^ 240, Nat.xor_lt_two_pow (n := 8) m.2 (by decide)⟩ =
      g2CompComb m)
    (by decide) (g2Chain256Equiv γ)

private theorem g2CompComb_inv_aut : ∀ τ ∈ g2AutSubgroup, ∀ γ : Chain₁ exampleG2 (ZMod 2),
    g2CompComb (g2Chain256Equiv (autChainEquiv exampleG2 (ZMod 2) τ γ)) =
      g2CompComb (g2Chain256Equiv γ) := by
  intro τ hτ; induction hτ using Subgroup.closure_induction with
  | mem g hg =>
    intro γ
    have hex : ∃ k : Fin 5, g = g2GenAut k := by
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    obtain ⟨k, rfl⟩ := hex; rw [g2_chain256Equiv_aut, g2ActMask_eq_nat]
    refine forall_fin256_of_fin16
      (p := fun m => g2CompComb (g2ActMaskNat (g2TauPermFin8 k) m) = g2CompComb m)
      ?_ (g2Chain256Equiv γ)
    fin_cases k <;> decide
  | one => intro γ; simp
  | mul g₁ g₂ _ _ ih₁ ih₂ => intro γ; rw [autChainEquiv_mul, ih₁, ih₂]
  | inv g _ ih => intro γ; rw [← ih (autChainEquiv exampleG2 (ZMod 2) g⁻¹ γ),
      ← autChainEquiv_mul, mul_inv_cancel, autChainEquiv_one]; rfl

private def g2RepH : Fin 32 → Fin 32 := ![
  0, 1, 2, 3, 1, 5, 3, 7, 1, 5, 3, 7, 12, 13, 14, 15, 2, 3, 18, 19, 3, 7, 22, 23, 3, 7, 22, 23,
  14, 15, 30, 31]

private def g2WordH : Fin 32 → List (Fin 5) :=
  ![[], [], [], [], [4, 0], [], [4, 3, 2, 0], [], [4], [1], [4, 3, 2], [1], [], [], [], [],
    [2], [2], [], [], [4, 2, 0], [2], [], [], [4, 2], [2, 1], [1], [1], [2], [2], [], []]

private def g2RepComb : Fin 32 → Fin 32 := ![
  0, 1, 2, 3, 1, 5, 3, 7, 1, 5, 3, 7, 12, 13, 2, 3, 2, 3, 12, 13, 3, 7, 1, 5, 3, 7, 1, 5, 2, 3,
  0, 1]

private def g2WordComb : Fin 32 → List (Option (Fin 5)) :=
  ![[], [], [], [], [some 4, some 0], [], [none, some 4, some 2], [], [some 4], [some 1],
    [some 4, some 3, some 2], [some 1], [], [], [none, some 2], [none, some 2], [some 2], [some 2],
    [none], [none], [some 4, some 2, some 0], [some 2], [none, some 4], [none, some 1],
    [some 4, some 2], [none], [none, some 4, some 0], [none], [none], [none], [none], [none]]

private def evalWordMaskH : List (Fin 5) → Fin 256 → Fin 256
  | [], m => m | k :: ks, m => g2ActMask (g2TauPermFin8 k) (evalWordMaskH ks m)

private noncomputable def evalWordAut : List (Fin 5) → exampleG2.Aut
  | [] => 1 | k :: ks => g2GenAut k * evalWordAut ks

private theorem evalWordAut_mem (w : List (Fin 5)) : evalWordAut w ∈ g2AutSubgroup := by
  induction w with
  | nil => exact g2AutSubgroup.one_mem
  | cons k ks ih =>
    refine g2AutSubgroup.mul_mem (Subgroup.subset_closure ?_) ih
    fin_cases k <;> simp [g2GenAut]

private theorem g2_chain256Equiv_evalWordAut (w : List (Fin 5)) (γ : Chain₁ exampleG2 (ZMod 2)) :
    g2Chain256Equiv (autChainEquiv exampleG2 (ZMod 2) (evalWordAut w) γ) =
      evalWordMaskH w (g2Chain256Equiv γ) := by
  induction w with
  | nil => simp [evalWordAut, evalWordMaskH]
  | cons k ks ih => simp [evalWordAut, evalWordMaskH, autChainEquiv_mul, g2_chain256Equiv_aut, ih]

private def evalWordMaskComb : List (Option (Fin 5)) → Fin 256 → Fin 256
  | [], m => m
  | some k :: ks, m => g2ActMask (g2TauPermFin8 k) (evalWordMaskComb ks m)
  | none :: ks, m => let r := evalWordMaskComb ks m
    ⟨r.1 ^^^ 240, Nat.xor_lt_two_pow (n := 8) r.2 (by decide)⟩

private noncomputable def evalWordPermComb :
    List (Option (Fin 5)) → Equiv.Perm (Chain₁ exampleG2 (ZMod 2))
  | [] => 1
  | some k :: ks => (autChainEquiv exampleG2 (ZMod 2) (g2GenAut k)).toEquiv * evalWordPermComb ks
  | none :: ks => canonicalElemPerm exampleG2 exampleG2Tree * evalWordPermComb ks

private theorem evalWordPermComb_mem (w : List (Option (Fin 5))) :
    evalWordPermComb w ∈ combinedPermSubgroup exampleG2 exampleG2Tree g2AutSubgroup := by
  rw [combinedPermSubgroup_def]
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons o ks ih =>
    cases o with
    | none =>
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.subset_closure rfl)) ih
    | some k =>
      refine Subgroup.mul_mem _ (Subgroup.mem_sup_left
        ((mem_autPermSubgroup_iff _ _ _ _).mpr ⟨g2GenAut k, Subgroup.subset_closure ?_, rfl⟩)) ih
      fin_cases k <;> simp [g2GenAut]

private theorem g2_chain256Equiv_evalWordPermComb (w : List (Option (Fin 5)))
    (γ : Chain₁ exampleG2 (ZMod 2)) :
    g2Chain256Equiv (evalWordPermComb w γ) = evalWordMaskComb w (g2Chain256Equiv γ) := by
  induction w with
  | nil => simp [evalWordPermComb, evalWordMaskComb]
  | cons o ks ih =>
    cases o with
    | none =>
      rw [evalWordPermComb, evalWordMaskComb, Equiv.Perm.mul_apply, canonicalElemPerm_apply,
        g2_chain256Equiv_add_canonical, ih]
    | some k =>
      simp [evalWordPermComb, evalWordMaskComb, Equiv.Perm.mul_apply, g2_chain256Equiv_aut, ih]

private noncomputable def restrictedOrbitEquivFin {m k C : ℕ}
    (P : Subgroup (Equiv.Perm (Chain₁ exampleG2 (ZMod 2))))
    (S : Set (Chain₁ exampleG2 (ZMod 2))) (mask : Fin m ≃ S) (comp : Fin 256 → Fin C)
    (hrel : ∀ x y : Fin m, (restrictedOrbitSetoid P S).r (mask x) (mask y) ↔
      comp (g2Chain256Equiv (mask x).1) = comp (g2Chain256Equiv (mask y).1))
    (reps : Fin k → Fin m)
    (hsurj : ∀ i : Fin m, ∃ j : Fin k,
      comp (g2Chain256Equiv (mask i).1) = comp (g2Chain256Equiv (mask (reps j)).1))
    (hinj : ∀ j₁ j₂ : Fin k,
      comp (g2Chain256Equiv (mask (reps j₁)).1) = comp (g2Chain256Equiv (mask (reps j₂)).1) →
      j₁ = j₂) : RestrictedOrbitQuotient P S ≃ Fin k where
  toFun q := by
    refine Quotient.liftOn q (fun s => (hsurj (mask.symm s)).choose) fun s₁ s₂ hs => ?_
    refine hinj ((hsurj (mask.symm s₁)).choose) ((hsurj (mask.symm s₂)).choose) ?_
    have h1 := (hsurj (mask.symm s₁)).choose_spec
    have h2 := (hsurj (mask.symm s₂)).choose_spec
    have hs' : (restrictedOrbitSetoid P S).r
        (mask (mask.symm s₁)) (mask (mask.symm s₂)) := by
      simpa only [Equiv.apply_symm_apply] using hs
    exact h1.symm.trans (((hrel (mask.symm s₁) (mask.symm s₂)).mp hs').trans h2)
  invFun j := Quotient.mk (restrictedOrbitSetoid P S) (mask (reps j))
  left_inv q := by
    induction q using Quotient.ind with | _ s =>
    refine Quotient.sound ?_
    have h1 := (hsurj (mask.symm s)).choose_spec
    have hr := (hrel (reps (hsurj (mask.symm s)).choose) (mask.symm s)).mpr h1.symm
    exact Eq.mp
      (congrArg (fun x => (restrictedOrbitSetoid P S).r _ x) (mask.apply_symm_apply s)) hr
  right_inv j := by
    dsimp only; refine hinj _ _ ?_
    have hk := (hsurj (mask.symm (mask (reps j)))).choose_spec
    exact hk.symm.trans (congrArg (fun x : S => comp (g2Chain256Equiv x.1))
      (mask.apply_symm_apply (mask (reps j))))

private noncomputable def g2MaskM2 :
    Fin 32 ≃ (edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree) :
      Set (Chain₁ exampleG2 (ZMod 2))) where
  toFun x := ⟨(exampleG2BitChain x).1, (exampleG2BitChain x).2⟩
  invFun s := exampleG2BitChain.symm ⟨s.1, s.2⟩
  left_inv x := exampleG2BitChain.symm_apply_apply x
  right_inv s :=
    Subtype.ext (congrArg Subtype.val (exampleG2BitChain.apply_symm_apply ⟨s.1, s.2⟩))

private noncomputable def g2MaskS1 :
    Fin 16 ≃ (coTreeSubset exampleG2 exampleG2Tree exampleG2S1 : Set (Chain₁ exampleG2 (ZMod 2))) :=
  { toFun := fun x => ⟨(exampleG2BitChain ⟨x.1, by omega⟩).1,
      (mem_coTreeSubset_iff _ _ _ _).mpr
        ⟨_, (mem_exampleG2S1_bit_iff ⟨x.1, by omega⟩).mpr x.2, rfl⟩⟩
    invFun := fun s =>
      let y := exampleG2BitChain.symm ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose
      ⟨y.1, (mem_exampleG2S1_bit_iff y).mp (by
        have hc := ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose_spec
        simpa [y] using hc.1)⟩
    left_inv := fun x => by
      apply Fin.ext; dsimp
      have hc := ((mem_coTreeSubset_iff _ _ _ _).mp ((mem_coTreeSubset_iff _ _ _ _).mpr
        ⟨_, (mem_exampleG2S1_bit_iff ⟨x.1, by omega⟩).mpr x.2, rfl⟩)).choose_spec
      exact congrArg Fin.val (exampleG2BitChain.symm_apply_eq.mpr (Subtype.ext hc.2))
    right_inv := fun s => Subtype.ext (by
      have hc := ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose_spec
      exact (congrArg Subtype.val (exampleG2BitChain.apply_symm_apply _)).trans hc.2) }

private noncomputable def g2MaskS2 :
    Fin 16 ≃ (coTreeSubset exampleG2 exampleG2Tree exampleG2S2 : Set (Chain₁ exampleG2 (ZMod 2))) :=
  { toFun := fun x => ⟨(exampleG2BitChain ⟨x.1 + 16, by omega⟩).1,
      (mem_coTreeSubset_iff _ _ _ _).mpr
        ⟨_, (mem_exampleG2S2_bit_iff ⟨x.1 + 16, by omega⟩).mpr (by dsimp; omega), rfl⟩⟩
    invFun := fun s =>
      let y := exampleG2BitChain.symm ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose
      ⟨y.1 - 16, by
        have hc := ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose_spec
        have hge := (mem_exampleG2S2_bit_iff y).mp (by simpa [y] using hc.1); omega⟩
    left_inv := fun x => by
      apply Fin.ext; dsimp
      have hc := ((mem_coTreeSubset_iff _ _ _ _).mp ((mem_coTreeSubset_iff _ _ _ _).mpr
        ⟨_, (mem_exampleG2S2_bit_iff ⟨x.1 + 16, by omega⟩).mpr (by dsimp; omega), rfl⟩)).choose_spec
      have heq := congrArg Fin.val (exampleG2BitChain.symm_apply_eq.mpr (Subtype.ext hc.2))
      dsimp at heq; omega
    right_inv := fun s => Subtype.ext (by
      dsimp only
      let c := ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose
      have hc : c ∈ exampleG2S2 ∧ c.1 = s.1 :=
        ((mem_coTreeSubset_iff _ _ _ _).mp s.2).choose_spec
      have hge : 16 ≤ (exampleG2BitChain.symm c).1 :=
        (mem_exampleG2S2_bit_iff (exampleG2BitChain.symm c)).mp
          (by simpa using hc.1)
      have hfin : (⟨(exampleG2BitChain.symm c).1 - 16 + 16, by omega⟩ : Fin 32) =
          exampleG2BitChain.symm c := Fin.ext (by dsimp; omega)
      change (exampleG2BitChain ⟨(exampleG2BitChain.symm c).1 - 16 + 16, _⟩).1 = s.1
      rw [hfin]; exact (congrArg Subtype.val (exampleG2BitChain.apply_symm_apply c)).trans hc.2) }

private theorem g2_relH_iff {S : Set (Chain₁ exampleG2 (ZMod 2))} (x y : Fin 32)
    (hx : (exampleG2BitChain x).1 ∈ S) (hy : (exampleG2BitChain y).1 ∈ S) :
    (restrictedOrbitSetoid (autPermSubgroup exampleG2 (ZMod 2) g2AutSubgroup) S).r
      ⟨(exampleG2BitChain x).1, hx⟩ ⟨(exampleG2BitChain y).1, hy⟩ ↔
      g2CompH (g2CoTo256Mask x) = g2CompH (g2CoTo256Mask y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨τ, hτ, heq⟩ := (restrictedOrbitSetoid_autPermSubgroup_iff _ _ _ _ _ _).mp h
    have hinv := congrArg (fun z => g2CompH (g2Chain256Equiv z)) heq
    rw [g2CompH_inv τ hτ, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain] at hinv
    exact hinv
  · have hcomp : ∀ z : Fin 32, g2CompH (g2CoTo256Mask z) =
        g2CompH (g2CoTo256Mask (g2RepH z)) := by decide
    have hword : ∀ z : Fin 32,
        evalWordMaskH (g2WordH z) (g2CoTo256Mask (g2RepH z)) = g2CoTo256Mask z := by decide
    have hinj : ∀ a b : Fin 32,
        g2CompH (g2CoTo256Mask (g2RepH a)) = g2CompH (g2CoTo256Mask (g2RepH b)) →
        g2RepH a = g2RepH b := by decide
    have hrep : g2RepH x = g2RepH y := hinj x y ((hcomp x).symm.trans (h.trans (hcomp y)))
    have step : ∀ z : Fin 32,
        autChainEquiv exampleG2 (ZMod 2) (evalWordAut (g2WordH z))
          (exampleG2BitChain (g2RepH z)).1 = (exampleG2BitChain z).1 := fun z => by
      apply g2Chain256Equiv.injective
      rw [g2_chain256Equiv_evalWordAut, g2Chain256Equiv_coTreeBitChain,
        g2Chain256Equiv_coTreeBitChain, hword z]
    refine (restrictedOrbitSetoid_autPermSubgroup_iff _ _ _ _ _ _).mpr
      ⟨evalWordAut (g2WordH y) * (evalWordAut (g2WordH x))⁻¹,
        g2AutSubgroup.mul_mem (evalWordAut_mem _) (g2AutSubgroup.inv_mem (evalWordAut_mem _)), ?_⟩
    have hxinv :
        autChainEquiv exampleG2 (ZMod 2) (evalWordAut (g2WordH x))⁻¹ (exampleG2BitChain x).1 =
          (exampleG2BitChain (g2RepH x)).1 := by
      rw [← step x, ← autChainEquiv_mul, inv_mul_cancel, autChainEquiv_one]; rfl
    rw [autChainEquiv_mul, hxinv, hrep, step y]

private theorem g2_relComb_iff {S : Set (Chain₁ exampleG2 (ZMod 2))} (x y : Fin 32)
    (hx : (exampleG2BitChain x).1 ∈ S) (hy : (exampleG2BitChain y).1 ∈ S) :
    (restrictedOrbitSetoid (combinedPermSubgroup exampleG2 exampleG2Tree g2AutSubgroup) S).r
      ⟨(exampleG2BitChain x).1, hx⟩ ⟨(exampleG2BitChain y).1, hy⟩ ↔
      g2CompComb (g2CoTo256Mask x) = g2CompComb (g2CoTo256Mask y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨π, hπ, heq⟩ := (restrictedOrbitSetoid_rel_iff _ _ _ _).mp h
    have hinv := invariant_of_mem_combinedPermSubgroup exampleG2Tree g2AutSubgroup
      (fun γ => g2CompComb (g2Chain256Equiv γ)) g2CompComb_inv_aut g2CompComb_inv hπ
      (exampleG2BitChain x).1
    rw [heq, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain] at hinv
    exact hinv.symm
  · have hcomp : ∀ z : Fin 32, g2CompComb (g2CoTo256Mask z) =
        g2CompComb (g2CoTo256Mask (g2RepComb z)) := by decide
    have hword : ∀ z : Fin 32,
        evalWordMaskComb (g2WordComb z) (g2CoTo256Mask (g2RepComb z)) =
          g2CoTo256Mask z := by decide
    have hinj : ∀ a b : Fin 32,
        g2CompComb (g2CoTo256Mask (g2RepComb a)) = g2CompComb (g2CoTo256Mask (g2RepComb b)) →
        g2RepComb a = g2RepComb b := by decide
    have hrep : g2RepComb x = g2RepComb y :=
      hinj x y ((hcomp x).symm.trans (h.trans (hcomp y)))
    have step : ∀ z : Fin 32,
        evalWordPermComb (g2WordComb z) (exampleG2BitChain (g2RepComb z)).1 =
          (exampleG2BitChain z).1 := fun z => by
      apply g2Chain256Equiv.injective
      rw [g2_chain256Equiv_evalWordPermComb, g2Chain256Equiv_coTreeBitChain,
        g2Chain256Equiv_coTreeBitChain, hword z]
    refine (restrictedOrbitSetoid_rel_iff _ _ _ _).mpr
      ⟨evalWordPermComb (g2WordComb y) * (evalWordPermComb (g2WordComb x))⁻¹,
        Subgroup.mul_mem _ (evalWordPermComb_mem _) (Subgroup.inv_mem _ (evalWordPermComb_mem _)),
        ?_⟩
    change (evalWordPermComb (g2WordComb y) * (evalWordPermComb (g2WordComb x))⁻¹)
      (exampleG2BitChain x).1 = (exampleG2BitChain y).1
    have hxinv :
        (evalWordPermComb (g2WordComb x))⁻¹ (exampleG2BitChain x).1 =
          (exampleG2BitChain (g2RepComb x)).1 := by
      rw [← step x, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [Equiv.Perm.mul_apply, hxinv, hrep, step y]

/-- Exact Section 6.2 Example 2 orbit cardinalities (`16`, `10`, `11`, `8`, `8`, `8`) and explicit
orbit separations (`e₂+e₄+e₇` vs `{e₄+e₅+e₇, e₄+e₆+e₇}` under `H`, `e₂+e₅+e₆` vs `{e₂, e₅, e₆}`
under `⟨H, γ_T⟩`), correcting the source claims `15`, `10`, and `7` (lines 928, 945, 953, 960). -/
theorem exampleG2_ex2_orbit_counts_and_errata :
    let PH := autPermSubgroup exampleG2 (ZMod 2) g2AutSubgroup
    let PC := combinedPermSubgroup exampleG2 exampleG2Tree g2AutSubgroup
    let M₂ : Set (Chain₁ exampleG2 (ZMod 2)) := edgeSubmodChain exampleG2 (coTreeEdges exampleG2
      exampleG2Tree)
    let U₁ : Set (Chain₁ exampleG2 (ZMod 2)) := coTreeSubset exampleG2 exampleG2Tree exampleG2S1
    let U₂ : Set (Chain₁ exampleG2 (ZMod 2)) := coTreeSubset exampleG2 exampleG2Tree exampleG2S2
    let m : Fin 32 → M₂ := fun x => ⟨(exampleG2BitChain x).1, (exampleG2BitChain x).2⟩
    Fintype.card (RestrictedOrbitQuotient PH M₂) = 16 ∧
    Fintype.card (RestrictedOrbitQuotient PH U₁) = 10 ∧
    Fintype.card (RestrictedOrbitQuotient PH U₂) = 11 ∧
    Fintype.card (RestrictedOrbitQuotient PC M₂) = 8 ∧
    Fintype.card (RestrictedOrbitQuotient PC U₁) = 8 ∧
    Fintype.card (RestrictedOrbitQuotient PC U₂) = 8 ∧
    (orbitClassFinset PH M₂ (Quotient.mk (restrictedOrbitSetoid PH M₂) (m 19)) : Set M₂) =
      {m 19} ∧
    (orbitClassFinset PH M₂ (Quotient.mk (restrictedOrbitSetoid PH M₂) (m 22)) : Set M₂) =
      {m 22, m 26} ∧
    ¬ (restrictedOrbitSetoid PH M₂).r (m 19) (m 22) ∧
    ¬ (restrictedOrbitSetoid PH M₂).r (m 19) (m 26) ∧
    ¬ (restrictedOrbitSetoid PC M₂).r (m 13) (m 1) ∧
    ¬ (restrictedOrbitSetoid PC M₂).r (m 13) (m 4) ∧
    ¬ (restrictedOrbitSetoid PC M₂).r (m 13) (m 8) ∧
    (orbitClassFinset PC M₂ (Quotient.mk (restrictedOrbitSetoid PC M₂) (m 13)) : Set M₂) =
      {m 13, m 19} := by
  intro PH PC M₂ U₁ U₂ m
  let rH16 : Fin 16 → Fin 32 := ![0, 1, 2, 3, 5, 7, 12, 13, 14, 15, 18, 19, 22, 23, 30, 31]
  let rHS1 : Fin 10 → Fin 16 := ![0, 1, 2, 3, 5, 7, 12, 13, 14, 15]
  let rHS2 : Fin 11 → Fin 16 := ![0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15]
  let rC8 : Fin 8 → Fin 32 := ![0, 1, 2, 3, 5, 7, 12, 13]
  let rCS1 : Fin 8 → Fin 16 := ![0, 1, 2, 3, 5, 7, 12, 13]
  let rCS2 : Fin 8 → Fin 16 := ![0, 1, 2, 3, 6, 7, 9, 14]
  have hmM2 : ∀ x : Fin 32, (g2MaskM2 x).1 = (exampleG2BitChain x).1 := fun _ => rfl
  have hmS1 : ∀ x : Fin 16, (g2MaskS1 x).1 = (exampleG2BitChain ⟨x.1, by omega⟩).1 :=
    fun _ => rfl
  have hmS2 : ∀ x : Fin 16, (g2MaskS2 x).1 = (exampleG2BitChain ⟨x.1 + 16, by omega⟩).1 :=
    fun _ => rfl
  have hrH : ∀ x y : Fin 32,
      (restrictedOrbitSetoid PH M₂).r (g2MaskM2 x) (g2MaskM2 y) ↔
        g2CompH (g2Chain256Equiv (g2MaskM2 x).1) =
          g2CompH (g2Chain256Equiv (g2MaskM2 y).1) := fun x y => by
    rw [hmM2, hmM2, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain]
    exact g2_relH_iff (S := M₂) x y (exampleG2BitChain x).2 (exampleG2BitChain y).2
  have hrHS1 : ∀ x y : Fin 16,
      (restrictedOrbitSetoid PH U₁).r (g2MaskS1 x) (g2MaskS1 y) ↔
        g2CompH (g2Chain256Equiv (g2MaskS1 x).1) =
          g2CompH (g2Chain256Equiv (g2MaskS1 y).1) := fun x y => by
    rw [hmS1, hmS1, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain]
    exact g2_relH_iff (S := U₁) ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ (g2MaskS1 x).2 (g2MaskS1 y).2
  have hrHS2 : ∀ x y : Fin 16,
      (restrictedOrbitSetoid PH U₂).r (g2MaskS2 x) (g2MaskS2 y) ↔
        g2CompH (g2Chain256Equiv (g2MaskS2 x).1) =
          g2CompH (g2Chain256Equiv (g2MaskS2 y).1) := fun x y => by
    rw [hmS2, hmS2, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain]
    exact g2_relH_iff (S := U₂) ⟨x.1 + 16, by omega⟩ ⟨y.1 + 16, by omega⟩
      (g2MaskS2 x).2 (g2MaskS2 y).2
  have hrC : ∀ x y : Fin 32,
      (restrictedOrbitSetoid PC M₂).r (g2MaskM2 x) (g2MaskM2 y) ↔
        g2CompComb (g2Chain256Equiv (g2MaskM2 x).1) =
          g2CompComb (g2Chain256Equiv (g2MaskM2 y).1) := fun x y => by
    rw [hmM2, hmM2, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain]
    exact g2_relComb_iff (S := M₂) x y (exampleG2BitChain x).2 (exampleG2BitChain y).2
  have hrCS1 : ∀ x y : Fin 16,
      (restrictedOrbitSetoid PC U₁).r (g2MaskS1 x) (g2MaskS1 y) ↔
        g2CompComb (g2Chain256Equiv (g2MaskS1 x).1) =
          g2CompComb (g2Chain256Equiv (g2MaskS1 y).1) := fun x y => by
    rw [hmS1, hmS1, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain]
    exact g2_relComb_iff (S := U₁) ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ (g2MaskS1 x).2 (g2MaskS1 y).2
  have hrCS2 : ∀ x y : Fin 16,
      (restrictedOrbitSetoid PC U₂).r (g2MaskS2 x) (g2MaskS2 y) ↔
        g2CompComb (g2Chain256Equiv (g2MaskS2 x).1) =
          g2CompComb (g2Chain256Equiv (g2MaskS2 y).1) := fun x y => by
    rw [hmS2, hmS2, g2Chain256Equiv_coTreeBitChain, g2Chain256Equiv_coTreeBitChain]
    exact g2_relComb_iff (S := U₂) ⟨x.1 + 16, by omega⟩ ⟨y.1 + 16, by omega⟩
      (g2MaskS2 x).2 (g2MaskS2 y).2
  have eH := restrictedOrbitEquivFin PH M₂ g2MaskM2 g2CompH hrH rH16
    (by simp only [hmM2, g2Chain256Equiv_coTreeBitChain]; decide)
    (by simp only [hmM2, g2Chain256Equiv_coTreeBitChain]; decide)
  have eHS1 := restrictedOrbitEquivFin PH U₁ g2MaskS1 g2CompH hrHS1 rHS1
    (by simp only [hmS1, g2Chain256Equiv_coTreeBitChain]; decide)
    (by simp only [hmS1, g2Chain256Equiv_coTreeBitChain]; decide)
  have eHS2 := restrictedOrbitEquivFin PH U₂ g2MaskS2 g2CompH hrHS2 rHS2
    (by simp only [hmS2, g2Chain256Equiv_coTreeBitChain]; decide)
    (by simp only [hmS2, g2Chain256Equiv_coTreeBitChain]; decide)
  have eC := restrictedOrbitEquivFin PC M₂ g2MaskM2 g2CompComb hrC rC8
    (by simp only [hmM2, g2Chain256Equiv_coTreeBitChain]; decide)
    (by simp only [hmM2, g2Chain256Equiv_coTreeBitChain]; decide)
  have eCS1 := restrictedOrbitEquivFin PC U₁ g2MaskS1 g2CompComb hrCS1 rCS1
    (by simp only [hmS1, g2Chain256Equiv_coTreeBitChain]; decide)
    (by simp only [hmS1, g2Chain256Equiv_coTreeBitChain]; decide)
  have eCS2 := restrictedOrbitEquivFin PC U₂ g2MaskS2 g2CompComb hrCS2 rCS2
    (by simp only [hmS2, g2Chain256Equiv_coTreeBitChain]; decide)
    (by simp only [hmS2, g2Chain256Equiv_coTreeBitChain]; decide)
  have hc19 : (orbitClassFinset PH M₂ (Quotient.mk _ (g2MaskM2 19)) : Set M₂) =
      {g2MaskM2 19} := by
    ext s; rw [Finset.mem_coe, ← g2MaskM2.apply_symm_apply s, mem_orbitClassFinset_iff,
      Quotient.eq, hrH]
    simp only [hmM2, g2Chain256Equiv_coTreeBitChain, Set.mem_singleton_iff, Equiv.apply_eq_iff_eq]
    generalize g2MaskM2.symm s = i; revert i; decide
  have hc22 : (orbitClassFinset PH M₂ (Quotient.mk _ (g2MaskM2 22)) : Set M₂) =
      {g2MaskM2 22, g2MaskM2 26} := by
    ext s; rw [Finset.mem_coe, ← g2MaskM2.apply_symm_apply s, mem_orbitClassFinset_iff,
      Quotient.eq, hrH]
    simp only [hmM2, g2Chain256Equiv_coTreeBitChain, Set.mem_insert_iff, Set.mem_singleton_iff,
      Equiv.apply_eq_iff_eq]
    generalize g2MaskM2.symm s = i; revert i; decide
  have hc13 : (orbitClassFinset PC M₂ (Quotient.mk _ (g2MaskM2 13)) : Set M₂) =
      {g2MaskM2 13, g2MaskM2 19} := by
    ext s; rw [Finset.mem_coe, ← g2MaskM2.apply_symm_apply s, mem_orbitClassFinset_iff,
      Quotient.eq, hrC]
    simp only [hmM2, g2Chain256Equiv_coTreeBitChain, Set.mem_insert_iff, Set.mem_singleton_iff,
      Equiv.apply_eq_iff_eq]
    generalize g2MaskM2.symm s = i; revert i; decide
  have hm_eq : ∀ x, m x = g2MaskM2 x := fun _ => rfl
  refine ⟨(Fintype.card_congr eH).trans (Fintype.card_fin 16),
    (Fintype.card_congr eHS1).trans (Fintype.card_fin 10),
    (Fintype.card_congr eHS2).trans (Fintype.card_fin 11),
    (Fintype.card_congr eC).trans (Fintype.card_fin 8),
    (Fintype.card_congr eCS1).trans (Fintype.card_fin 8),
    (Fintype.card_congr eCS2).trans (Fintype.card_fin 8),
    hc19, hc22, ?_, ?_, ?_, ?_, ?_, hc13⟩ <;>
  · simp only [hm_eq]; first | rw [hrH] | rw [hrC]
    simp only [hmM2, g2Chain256Equiv_coTreeBitChain]; decide

/-- Invariance of the `8`-step twisted edge trace sum term on `exampleG2` under `Γ.Aut`. -/
theorem g2_fW_aut (τ : exampleG2.Aut) (γ : Chain₁ exampleG2 (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2 (autChainEquiv exampleG2 (ZMod 2) τ γ)).val *
        ((twistedEdgeAdjZModTwo exampleG2 (autChainEquiv exampleG2 (ZMod 2) τ γ)) ^ 8).trace =
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
        ((twistedEdgeAdjZModTwo exampleG2 γ) ^ 8).trace := by
  have h := signed_edgeTrace_aut exampleG2 τ γ
  have h1 := congrArg (fun n =>
    (twistedEdgeAdjZModTwo exampleG2 (autChainEquiv exampleG2 (ZMod 2) τ γ)) ^ n)
    card_exampleG2_edge
  have h2 := congrArg (fun n => (twistedEdgeAdjZModTwo exampleG2 γ) ^ n) card_exampleG2_edge
  rwa [h1, h2] at h

/-- Invariance of the `8`-step twisted vertex trace sum term on `exampleG2` under `Γ.Aut`. -/
theorem g2_fA_aut (τ : exampleG2.Aut) (γ : Chain₁ exampleG2 (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2 (autChainEquiv exampleG2 (ZMod 2) τ γ)).val *
        ((twistedVertexAdjZModTwo exampleG2 (autChainEquiv exampleG2 (ZMod 2) τ γ)) ^ 8).trace =
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
        ((twistedVertexAdjZModTwo exampleG2 γ) ^ 8).trace := by
  have h := signed_vertexTrace_aut exampleG2 τ γ
  have h1 := congrArg (fun n =>
    (twistedVertexAdjZModTwo exampleG2 (autChainEquiv exampleG2 (ZMod 2) τ γ)) ^ n)
    card_exampleG2_edge
  have h2 := congrArg (fun n => (twistedVertexAdjZModTwo exampleG2 γ) ^ n) card_exampleG2_edge
  rwa [h1, h2] at h

/-- Invariance of the `8`-step twisted edge trace sum term on `exampleG2` under `+ γ_T`. -/
theorem g2_fW_shift (γ : Chain₁ exampleG2 (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2 (γ + (canonicalElem exampleG2 exampleG2Tree).1)).val *
        ((twistedEdgeAdjZModTwo exampleG2
          (γ + (canonicalElem exampleG2 exampleG2Tree).1)) ^ 8).trace =
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
        ((twistedEdgeAdjZModTwo exampleG2 γ) ^ 8).trace := by
  have h := signed_trace_add_canonicalElem_edge exampleG2
    nonempty_eulerianCircuit_exampleG2 exampleG2Tree γ
  have h1 := congrArg (fun n =>
    (twistedEdgeAdjZModTwo exampleG2 (γ + (canonicalElem exampleG2 exampleG2Tree).1)) ^ n)
    card_exampleG2_edge
  have h2 := congrArg (fun n => (twistedEdgeAdjZModTwo exampleG2 γ) ^ n) card_exampleG2_edge
  rwa [h1, h2] at h

/-- Invariance of the `8`-step twisted vertex trace sum term on `exampleG2` under `+ γ_T`. -/
theorem g2_fA_shift (γ : Chain₁ exampleG2 (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2 (γ + (canonicalElem exampleG2 exampleG2Tree).1)).val *
        ((twistedVertexAdjZModTwo exampleG2
          (γ + (canonicalElem exampleG2 exampleG2Tree).1)) ^ 8).trace =
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
        ((twistedVertexAdjZModTwo exampleG2 γ) ^ 8).trace := by
  have h := signed_trace_add_canonicalElem_vertex exampleG2
    nonempty_eulerianCircuit_exampleG2 exampleG2Tree γ
  have h1 := congrArg (fun n =>
    (twistedVertexAdjZModTwo exampleG2 (γ + (canonicalElem exampleG2 exampleG2Tree).1)) ^ n)
    card_exampleG2_edge
  have h2 := congrArg (fun n => (twistedVertexAdjZModTwo exampleG2 γ) ^ n) card_exampleG2_edge
  rwa [h1, h2] at h

/-- Section 6.2 Example 2: all 6 reduced orbit trace sums from `T:red_counting_eulerian` and
`T:red_counting_eulerian_combined` (`M₂/H`, `S₁/H`, `S₂/H`, `M₂/⟨H,γ_T⟩`, `S₁/⟨H,γ_T⟩`,
`S₂/⟨H,γ_T⟩`) equal `88 = ec(G₂)` for both `W_{1,γ}` and `A_γ`. -/
theorem exampleG2_ex2_reduced_trace_sums :
    let PH := autPermSubgroup exampleG2 (ZMod 2) g2AutSubgroup
    let PC := combinedPermSubgroup exampleG2 exampleG2Tree g2AutSubgroup
    let M₂ : Set (Chain₁ exampleG2 (ZMod 2)) := edgeSubmodChain exampleG2 (coTreeEdges exampleG2
      exampleG2Tree)
    let U₁ : Set (Chain₁ exampleG2 (ZMod 2)) := coTreeSubset exampleG2 exampleG2Tree exampleG2S1
    let U₂ : Set (Chain₁ exampleG2 (ZMod 2)) := coTreeSubset exampleG2 exampleG2Tree exampleG2S2
    let fW : Chain₁ exampleG2 (ZMod 2) → ℂ := fun γ =>
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val * ((twistedEdgeAdjZModTwo exampleG2 γ) ^ 8).trace
    let fA : Chain₁ exampleG2 (ZMod 2) → ℂ := fun γ =>
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
        ((twistedVertexAdjZModTwo exampleG2 γ) ^ 8).trace
    1 / ((8 : ℂ) * (2 : ℂ) ^ 5) * ∑ q : RestrictedOrbitQuotient PH M₂,
        ((orbitClassFinset PH M₂ q).card : ℂ) *
          liftOrbitChain g2AutSubgroup M₂ fW (fun τ _ => g2_fW_aut τ) q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 5) * ∑ q : RestrictedOrbitQuotient PH M₂,
        ((orbitClassFinset PH M₂ q).card : ℂ) *
          liftOrbitChain g2AutSubgroup M₂ fA (fun τ _ => g2_fA_aut τ) q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PH U₁,
        ((orbitClassFinset PH U₁ q).card : ℂ) *
          liftOrbitChain g2AutSubgroup U₁ fW (fun τ _ => g2_fW_aut τ) q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PH U₁,
        ((orbitClassFinset PH U₁ q).card : ℂ) *
          liftOrbitChain g2AutSubgroup U₁ fA (fun τ _ => g2_fA_aut τ) q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PH U₂,
        ((orbitClassFinset PH U₂ q).card : ℂ) *
          liftOrbitChain g2AutSubgroup U₂ fW (fun τ _ => g2_fW_aut τ) q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PH U₂,
        ((orbitClassFinset PH U₂ q).card : ℂ) *
          liftOrbitChain g2AutSubgroup U₂ fA (fun τ _ => g2_fA_aut τ) q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 5) * ∑ q : RestrictedOrbitQuotient PC M₂,
        ((orbitClassFinset PC M₂ q).card : ℂ) *
          liftCombinedOrbitChain exampleG2Tree g2AutSubgroup M₂ fW
            (fun τ _ => g2_fW_aut τ) g2_fW_shift q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 5) * ∑ q : RestrictedOrbitQuotient PC M₂,
        ((orbitClassFinset PC M₂ q).card : ℂ) *
          liftCombinedOrbitChain exampleG2Tree g2AutSubgroup M₂ fA
            (fun τ _ => g2_fA_aut τ) g2_fA_shift q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PC U₁,
        ((orbitClassFinset PC U₁ q).card : ℂ) *
          liftCombinedOrbitChain exampleG2Tree g2AutSubgroup U₁ fW
            (fun τ _ => g2_fW_aut τ) g2_fW_shift q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PC U₁,
        ((orbitClassFinset PC U₁ q).card : ℂ) *
          liftCombinedOrbitChain exampleG2Tree g2AutSubgroup U₁ fA
            (fun τ _ => g2_fA_aut τ) g2_fA_shift q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PC U₂,
        ((orbitClassFinset PC U₂ q).card : ℂ) *
          liftCombinedOrbitChain exampleG2Tree g2AutSubgroup U₂ fW
            (fun τ _ => g2_fW_aut τ) g2_fW_shift q = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 4) * ∑ q : RestrictedOrbitQuotient PC U₂,
        ((orbitClassFinset PC U₂ q).card : ℂ) *
          liftCombinedOrbitChain exampleG2Tree g2AutSubgroup U₂ fA
            (fun τ _ => g2_fA_aut τ) g2_fA_shift q = 88 := by
  intro PH PC M₂ U₁ U₂ fW fA
  obtain ⟨hdisj, huniv, hpart⟩ := partition_exampleG2S1_S2
  have hm : 1 ≤ Fintype.card exampleG2.Edge := by simp
  have hfullE := ec_eq_orbit_trace_twistedEdgeAdjZModTwo exampleG2
    nonempty_eulerianCircuit_exampleG2 hm exampleG2Tree g2AutSubgroup
  have hfullV := ec_eq_orbit_trace_twistedVertexAdjZModTwo exampleG2
    nonempty_eulerianCircuit_exampleG2 hm exampleG2Tree g2AutSubgroup
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ :=
    ec_eq_combined_orbit_reduction exampleG2 exampleG2_not_isBipartite
      nonempty_eulerianCircuit_exampleG2 hm exampleG2Tree g2AutSubgroup hdisj huniv hpart
  have hec : (ec exampleG2 : ℂ) = 88 := by exact_mod_cast ec_exampleG2
  have hcard : (Fintype.card exampleG2.Edge : ℂ) = 8 := by exact_mod_cast card_exampleG2_edge
  have hgen : genus exampleG2 = 5 := genus_exampleG2
  have hs5 : 1 / ((Fintype.card exampleG2.Edge : ℂ) * (2 : ℂ) ^ genus exampleG2) =
      1 / ((8 : ℂ) * (2 : ℂ) ^ 5) := by rw [hcard, hgen]
  have hs4 : 1 / ((Fintype.card exampleG2.Edge : ℂ) * (2 : ℂ) ^ (genus exampleG2 - 1)) =
      1 / ((8 : ℂ) * (2 : ℂ) ^ 4) := by rw [hcard, hgen]
  let fW0 : Chain₁ exampleG2 (ZMod 2) → ℂ := fun γ =>
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
      ((twistedEdgeAdjZModTwo exampleG2 γ) ^ Fintype.card exampleG2.Edge).trace
  let fA0 : Chain₁ exampleG2 (ZMod 2) → ℂ := fun γ =>
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
      ((twistedVertexAdjZModTwo exampleG2 γ) ^ Fintype.card exampleG2.Edge).trace
  have hfW_eq : ∀ γ : Chain₁ exampleG2 (ZMod 2), fW γ = fW0 γ := fun γ =>
    (congrArg (fun n => (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
      ((twistedEdgeAdjZModTwo exampleG2 γ) ^ n).trace) card_exampleG2_edge).symm
  have hfA_eq : ∀ γ : Chain₁ exampleG2 (ZMod 2), fA γ = fA0 γ := fun γ =>
    (congrArg (fun n => (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ).val *
      ((twistedVertexAdjZModTwo exampleG2 γ) ^ n).trace) card_exampleG2_edge).symm
  have hliftH_W : ∀ (S : Set (Chain₁ exampleG2 (ZMod 2))) (hf₁ hf₂)
      (q : RestrictedOrbitQuotient PH S),
      liftOrbitChain g2AutSubgroup S fW hf₁ q = liftOrbitChain g2AutSubgroup S fW0 hf₂ q :=
    fun _ _ _ q => by
      induction q using Quotient.ind with | _ γ =>
      rw [liftOrbitChain_mk, liftOrbitChain_mk, hfW_eq γ.1]
  have hliftH_A : ∀ (S : Set (Chain₁ exampleG2 (ZMod 2))) (hf₁ hf₂)
      (q : RestrictedOrbitQuotient PH S),
      liftOrbitChain g2AutSubgroup S fA hf₁ q = liftOrbitChain g2AutSubgroup S fA0 hf₂ q :=
    fun _ _ _ q => by
      induction q using Quotient.ind with | _ γ =>
      rw [liftOrbitChain_mk, liftOrbitChain_mk, hfA_eq γ.1]
  have hliftC_W : ∀ (S : Set (Chain₁ exampleG2 (ZMod 2))) (hf₁ hs₁ hf₂ hs₂)
      (q : RestrictedOrbitQuotient PC S),
      liftCombinedOrbitChain exampleG2Tree g2AutSubgroup S fW hf₁ hs₁ q =
        liftCombinedOrbitChain exampleG2Tree g2AutSubgroup S fW0 hf₂ hs₂ q :=
    fun _ _ _ _ _ q => by
      induction q using Quotient.ind with | _ γ =>
      rw [liftCombinedOrbitChain_mk, liftCombinedOrbitChain_mk, hfW_eq γ.1]
  have hliftC_A : ∀ (S : Set (Chain₁ exampleG2 (ZMod 2))) (hf₁ hs₁ hf₂ hs₂)
      (q : RestrictedOrbitQuotient PC S),
      liftCombinedOrbitChain exampleG2Tree g2AutSubgroup S fA hf₁ hs₁ q =
        liftCombinedOrbitChain exampleG2Tree g2AutSubgroup S fA0 hf₂ hs₂ q :=
    fun _ _ _ _ _ q => by
      induction q using Quotient.ind with | _ γ =>
      rw [liftCombinedOrbitChain_mk, liftCombinedOrbitChain_mk, hfA_eq γ.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hec, hfullE, hs5]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftH_W _ _ _ q))
  · rw [← hec, hfullV, hs5]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftH_A _ _ _ q))
  · rw [← hec, r1, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftH_W _ _ _ q))
  · rw [← hec, r2, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftH_A _ _ _ q))
  · rw [← hec, r3, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftH_W _ _ _ q))
  · rw [← hec, r4, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftH_A _ _ _ q))
  · rw [← hec, r5, hs5]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftC_W _ _ _ _ _ q))
  · rw [← hec, r6, hs5]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftC_A _ _ _ _ _ q))
  · rw [← hec, r7, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftC_W _ _ _ _ _ q))
  · rw [← hec, r8, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftC_A _ _ _ _ _ q))
  · rw [← hec, r9, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftC_W _ _ _ _ _ q))
  · rw [← hec, r10, hs4]
    exact congrArg _ (Finset.sum_congr rfl fun q _ => congrArg _ (hliftC_A _ _ _ _ _ q))

end Papers.arxiv_2502_02915
