module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.NPHardnessDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computability of the RGCN Reduction (Section 4.2)

This module proves `computableInPolyTime_olaToRGCN`, certifying that the many-one reduction
`olaToRGCN : OLAInstance → RGCNInstance` from Optimal Linear Arrangement (`OLA`) to Generic
Reeb Graph Crossing Number (`RGCN`) runs in polynomial time (`encOLA` to `encRGCN`).

## Main results

* `computableInPolyTime_olaToRGCN`: `olaToRGCN` is polynomial-time computable.
-/

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Papers.arxiv_2504_21329

public section

/-! ### Polynomial-Time Computability of `olaToRGCN` -/

private theorem computableInPolyTime_rgcnInstance_mk {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {h : α → List ℤ} {b : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hh : ComputableInPolyTime h enc (encList encIntBin))
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x ↦ RGCNInstance.mk (g x) (h x) (b x)) enc encRGCN :=
  (ComputableInPolyTime.of_eq
    (f := fun p : (Cslib.Complexity.Graph × List ℤ) × ℕ ↦ RGCNInstance.mk p.1.1 p.1.2 p.2)
    (fun ⟨⟨g', h'⟩, b'⟩ ↦ encRGCN_apply ⟨g', h', b'⟩)).comp ((hg.prod hh).prod hb)

private theorem computableInPolyTime_mapNatCast {α : Type} {enc : α ↪ List Bool}
    {l : α → List ℕ} (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x ↦ (l x).map fun v : ℕ ↦ (v : ℤ))
      enc (encList encIntBin) :=
  (ComputableInPolyTime.map ComputableInPolyTime.intBin_natCast).comp hl

private theorem computableInPolyTime_listSingleton {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun x ↦ [f x]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod (ComputableInPolyTime.const []))

private theorem computableInPolyTime_listPair {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x ↦ [f x, g x]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod (computableInPolyTime_listSingleton hg))

private theorem computableInPolyTime_listAppend' {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → List β}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x ↦ f x ++ g x) encA (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hf.prod hg)

private theorem computableInPolyTime_binary_div' {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ f x / g x) enc encNat :=
  ComputableInPolyTime.binary_div.comp (hf.prod hg)

private theorem computableInPolyTime_binary_mod' {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ f x % g x) enc encNat :=
  ComputableInPolyTime.binary_mod.comp (hf.prod hg)

private theorem computableInPolyTime_boolOr {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) enc encBool := by
  have h : ComputableInPolyTime (fun x ↦ if f x then true else g x) enc encBool :=
    ComputableInPolyTime.ite' hf (ComputableInPolyTime.const true) hg
  convert h using 1; funext x; cases f x <;> rfl

private theorem computableInPolyTime_boolAnd {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool := by
  have h : ComputableInPolyTime (fun x ↦ if f x then g x else false) enc encBool :=
    ComputableInPolyTime.ite' hf hg (ComputableInPolyTime.const false)
  convert h using 1; funext x; cases f x <;> rfl

private theorem computableInPolyTime_boolNot {α : Type} {enc : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ !f x) enc encBool := by
  have h : ComputableInPolyTime (fun x ↦ if f x then false else true) enc encBool :=
    ComputableInPolyTime.ite' hf (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)
  convert h using 1; funext x; cases f x <;> rfl

private theorem computableInPolyTime_decideEqNat {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) enc encBool := by
  have h := ComputableInPolyTime.beq hf hg
  convert h using 1

private theorem computableInPolyTime_decideNeNat {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x ↦ decide (f x ≠ g x)) enc encBool := by
  have h := computableInPolyTime_boolNot (computableInPolyTime_decideEqNat hf hg)
  have heq : (fun x ↦ decide (f x ≠ g x)) = (fun x ↦ !decide (f x = g x)) :=
    funext fun x ↦ by by_cases hx : f x = g x <;> simp [hx]
  rw [heq]; exact h

private theorem computableInPolyTime_rgcnW_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnW (n x)) enc encNat := by
  simp_rw [rgcnW_eq]
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hn hn) hn) hn)
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_rgcnC_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnC (n x)) enc encNat := by
  simp_rw [rgcnC_eq]
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (computableInPolyTime_rgcnW_bin hn))
    hn

private theorem computableInPolyTime_rgcnR_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnR (n x)) enc encNat := by
  simp_rw [rgcnR_eq]
  have hn3 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hn hn) hn
  have hn4 := ComputableInPolyTime.binary_mul' hn3 hn
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
          (computableInPolyTime_rgcnW_bin hn))
        hn3)
      hn4)
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_rgcnBotWallBase_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnBotWallBase (n x)) enc encNat :=
  ComputableInPolyTime.binary_mul' hn (computableInPolyTime_rgcnC_bin hn)

private theorem computableInPolyTime_rgcnPortBase_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnPortBase (n x)) enc encNat := by
  simp_rw [rgcnPortBase_eq]
  have hC := computableInPolyTime_rgcnC_bin hn
  have hR := computableInPolyTime_rgcnR_bin hn
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hn hC)
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hR) hn) hC)

private theorem computableInPolyTime_rgcnTopWallBase_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnTopWallBase (n x)) enc encNat :=
  ComputableInPolyTime.binary_add' (computableInPolyTime_rgcnPortBase_bin hn)
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hn) hn)

private theorem computableInPolyTime_rgcnTopLeafBase_bin {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun x ↦ rgcnTopLeafBase (n x)) enc encNat := by
  simp_rw [rgcnTopLeafBase_eq]
  have hC := computableInPolyTime_rgcnC_bin hn
  have hR := computableInPolyTime_rgcnR_bin hn
  exact ComputableInPolyTime.binary_add'
    (computableInPolyTime_rgcnTopWallBase_bin hn)
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hR) hn) hC)

private theorem computableInPolyTime_idBotLeaf_bin {α : Type} {enc : α ↪ List Bool}
    {n u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hu : ComputableInPolyTime u enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idBotLeaf (n x) (u x) (c x)) enc encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hu (computableInPolyTime_rgcnC_bin hn)) hc

private theorem computableInPolyTime_idBotWall_bin {α : Type} {enc : α ↪ List Bool}
    {n r s u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hu : ComputableInPolyTime u enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idBotWall (n x) (r x) (s x) (u x) (c x)) enc encNat := by
  simp_rw [idBotWall_eq]
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (computableInPolyTime_rgcnBotWallBase_bin hn)
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_mul' hr (ComputableInPolyTime.const 2)) hs) hn) hu)
        (computableInPolyTime_rgcnC_bin hn)))
    hc

private theorem computableInPolyTime_idBotWallBot_bin {α : Type} {enc : α ↪ List Bool}
    {n r u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idBotWallBot (n x) (r x) (u x) (c x)) enc encNat := by
  have hcond := computableInPolyTime_decideEqNat hc (ComputableInPolyTime.const 0)
  have h1 := computableInPolyTime_idBotWall_bin hn hr (ComputableInPolyTime.const 1) hu
    (ComputableInPolyTime.const 0)
  have h2 := computableInPolyTime_idBotWall_bin hn hr (ComputableInPolyTime.const 0) hu hc
  have h := ComputableInPolyTime.ite' hcond h1 h2
  convert h using 1; funext x; simp [idBotWallBot_eq]

private theorem computableInPolyTime_idBotWallTop_bin {α : Type} {enc : α ↪ List Bool}
    {n r u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idBotWallTop (n x) (r x) (u x) (c x)) enc encNat := by
  have hcond := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 1))
    (computableInPolyTime_rgcnC_bin hn)
  have h1 := computableInPolyTime_idBotWall_bin hn hr (ComputableInPolyTime.const 1) hu hc
  have h2 := computableInPolyTime_idBotWall_bin hn hr (ComputableInPolyTime.const 0) hu hc
  have h := ComputableInPolyTime.ite' hcond h1 h2
  convert h using 1; funext x; simp [idBotWallTop_eq]

private theorem computableInPolyTime_idPort_bin {α : Type} {enc : α ↪ List Bool}
    {n u v : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x ↦ idPort (n x) (u x) (v x)) enc encNat := by
  have hlt := ComputableInPolyTime.binary_lt' hu hv
  have h1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hu hn) hv)
  have h2 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv hn) hu))
    (ComputableInPolyTime.const 1)
  have h := ComputableInPolyTime.binary_add' (computableInPolyTime_rgcnPortBase_bin hn)
    (ComputableInPolyTime.ite' hlt h1 h2)
  convert h using 1; funext x; simp [idPort_eq]

private theorem computableInPolyTime_idTopWall_bin {α : Type} {enc : α ↪ List Bool}
    {n r s u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hu : ComputableInPolyTime u enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idTopWall (n x) (r x) (s x) (u x) (c x)) enc encNat := by
  simp_rw [idTopWall_eq]
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (computableInPolyTime_rgcnTopWallBase_bin hn)
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_mul' hr (ComputableInPolyTime.const 2)) hs) hn) hu)
        (computableInPolyTime_rgcnC_bin hn)))
    hc

private theorem computableInPolyTime_idTopWallBot_bin {α : Type} {enc : α ↪ List Bool}
    {n r u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idTopWallBot (n x) (r x) (u x) (c x)) enc encNat := by
  have hcond := computableInPolyTime_decideEqNat hc (ComputableInPolyTime.const 0)
  have h1 := computableInPolyTime_idTopWall_bin hn hr (ComputableInPolyTime.const 1) hu
    (ComputableInPolyTime.const 0)
  have h2 := computableInPolyTime_idTopWall_bin hn hr (ComputableInPolyTime.const 0) hu hc
  have h := ComputableInPolyTime.ite' hcond h1 h2
  convert h using 1; funext x; simp [idTopWallBot_eq]

private theorem computableInPolyTime_idTopWallTop_bin {α : Type} {enc : α ↪ List Bool}
    {n r u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idTopWallTop (n x) (r x) (u x) (c x)) enc encNat := by
  have hcond := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 1))
    (computableInPolyTime_rgcnC_bin hn)
  have h1 := computableInPolyTime_idTopWall_bin hn hr (ComputableInPolyTime.const 1) hu hc
  have h2 := computableInPolyTime_idTopWall_bin hn hr (ComputableInPolyTime.const 0) hu hc
  have h := ComputableInPolyTime.ite' hcond h1 h2
  convert h using 1; funext x; simp [idTopWallTop_eq]

private theorem computableInPolyTime_idTopLeaf_bin {α : Type} {enc : α ↪ List Bool}
    {n u c : α → ℕ} (hn : ComputableInPolyTime n enc encNat)
    (hu : ComputableInPolyTime u enc encNat) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x ↦ idTopLeaf (n x) (u x) (c x)) enc encNat :=
  ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (computableInPolyTime_rgcnTopLeafBase_bin hn)
      (ComputableInPolyTime.binary_mul' hu (computableInPolyTime_rgcnC_bin hn))) hc

private theorem computableInPolyTime_rgcnW_unary {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ rgcnW (n x)) enc encUnary := by
  simp_rw [rgcnW_eq]; fun_prop

private theorem computableInPolyTime_rgcnC_unary {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ rgcnC (n x)) enc encUnary := by
  simp_rw [rgcnC_eq]; have hW := computableInPolyTime_rgcnW_unary hn; fun_prop

private theorem computableInPolyTime_rgcnR_unary {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ rgcnR (n x)) enc encUnary := by
  simp_rw [rgcnR_eq]; have hW := computableInPolyTime_rgcnW_unary hn; fun_prop

private theorem computableInPolyTime_graphAdjIdx_comp {α : Type} {enc : α ↪ List Bool}
    {g : α → Cslib.Complexity.Graph} {u v : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ graphAdjIdx (g x) (u x) (v x)) enc encBool := by
  simp_rw [graphAdjIdx_eq]
  have hvs : ComputableInPolyTime (fun x ↦ (g x).distinctVertices) enc (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hg
  have hgu : ComputableInPolyTime (fun x ↦ (g x).distinctVertices.getD (u x) 0) enc encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp (hvs.prod hu)
  have hgv : ComputableInPolyTime (fun x ↦ (g x).distinctVertices.getD (v x) 0) enc encNat :=
    (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp (hvs.prod hv)
  have hadj : ComputableInPolyTime (fun x ↦ (g x).adjBool
      ((g x).distinctVertices.getD (u x) 0) ((g x).distinctVertices.getD (v x) 0)) enc encBool :=
    Graph.computableInPolyTime_adjBool_comp hg hgu hgv
  have hne := computableInPolyTime_decideNeNat
    (ComputableInPolyTime.unary_to_binary.comp hu) (ComputableInPolyTime.unary_to_binary.comp hv)
  exact computableInPolyTime_boolAnd hne hadj

private theorem computableInPolyTime_graphHasEdge :
    ComputableInPolyTime graphHasEdge encGraph encBool := by
  rw [show graphHasEdge = fun G ↦ _ from funext graphHasEdge_eq]
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.unary_range' hn
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).filter fun v ↦
          decide (p.2 < v) && graphAdjIdx p.1 p.2 v)
      (encPair encGraph encUnary) (encList encUnary) := by
    have hrange_p : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ List.range p.1.distinctVertices.length)
        (encPair encGraph encUnary) (encList encUnary) := by
      exact hrange.comp (ComputableInPolyTime.fst encGraph encUnary)
    have hpred : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          decide (q.1.2 < q.2) && graphAdjIdx q.1.1 q.1.2 q.2)
        (encPair (encPair encGraph encUnary) encUnary) encBool := by
      have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have hu : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hv : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hlt : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          decide (q.1.2 < q.2)) (encPair (encPair encGraph encUnary) encUnary) encBool := by
            fun_prop
      exact computableInPolyTime_boolAnd hlt (computableInPolyTime_graphAdjIdx_comp hG hu hv)
    exact ComputableInPolyTime.filterWithInput hrange_p hpred
  have hflat : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (List.range G.distinctVertices.length).flatMap fun u ↦
          (List.range G.distinctVertices.length).filter fun v ↦
            decide (u < v) && graphAdjIdx G u v)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput hrange hinner
  have hlen : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ((List.range G.distinctVertices.length).flatMap fun u ↦
          (List.range G.distinctVertices.length).filter fun v ↦
            decide (u < v) && graphAdjIdx G u v).length)
      encGraph encUnary := by
    exact (ComputableInPolyTime.length encUnary).comp hflat
  have hne := computableInPolyTime_decideNeNat
    (ComputableInPolyTime.unary_to_binary.comp hlen) (ComputableInPolyTime.const 0)
  have heq : (fun G : Cslib.Complexity.Graph ↦
        (((List.range G.distinctVertices.length).flatMap fun u ↦
          (List.range G.distinctVertices.length).filter fun v ↦
            decide (u < v) && graphAdjIdx G u v).length != 0)) =
      (fun G : Cslib.Complexity.Graph ↦
        decide (((List.range G.distinctVertices.length).flatMap fun u ↦
          (List.range G.distinctVertices.length).filter fun v ↦
            decide (u < v) && graphAdjIdx G u v).length ≠ 0)) :=
    funext fun G ↦ by
      cases ((List.range G.distinctVertices.length).flatMap fun u ↦
        (List.range G.distinctVertices.length).filter fun v ↦
          decide (u < v) && graphAdjIdx G u v).length <;> rfl
  rw [heq]; exact hne

private theorem computableInPolyTime_rgcnVertices :
    ComputableInPolyTime rgcnVertices encGraph (encList encNat) := by
  rw [show rgcnVertices = fun G ↦ _ from funext rgcnVertices_eq]
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encNat := ComputableInPolyTime.unary_to_binary.comp hn_u
  have hC_u := computableInPolyTime_rgcnC_unary hn_u
  have hR_u := computableInPolyTime_rgcnR_unary hn_u
  have hbotL : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦ List.range (G.distinctVertices.length *
        rgcnC G.distinctVertices.length))
      encGraph (encList encNat) := by
    have hmul : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length *
          rgcnC G.distinctVertices.length) encGraph encUnary := by fun_prop
    have hr := ComputableInPolyTime.unary_range' hmul
    simpa [List.map_id] using
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hr
  have hwallFilt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (List.range (2 * rgcnR G.distinctVertices.length * G.distinctVertices.length *
          rgcnC G.distinctVertices.length)).filter fun idx ↦
          let s := (idx / (G.distinctVertices.length * rgcnC G.distinctVertices.length)) % 2
          let c := idx % rgcnC G.distinctVertices.length
          (decide (s = 0) && decide (0 < c)) ||
            (decide (s = 1) && decide (c + 1 < rgcnC G.distinctVertices.length)))
      encGraph (encList encUnary) := by
    have hlim : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦
          2 * rgcnR G.distinctVertices.length * G.distinctVertices.length *
            rgcnC G.distinctVertices.length) encGraph encUnary := by fun_prop
    have hr := ComputableInPolyTime.unary_range' hlim
    have hpred : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          let s := (p.2 / (p.1.distinctVertices.length * rgcnC p.1.distinctVertices.length)) % 2
          let c := p.2 % rgcnC p.1.distinctVertices.length
          (decide (s = 0) && decide (0 < c)) ||
            (decide (s = 1) && decide (c + 1 < rgcnC p.1.distinctVertices.length)))
        (encPair encGraph encUnary) encBool := by
      have hn' : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦
          p.1.distinctVertices.length) (encPair encGraph encUnary) encNat :=
        hn_b.comp (ComputableInPolyTime.fst encGraph encUnary)
      have hC' := computableInPolyTime_rgcnC_bin hn'
      have hidx : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦ p.2)
          (encPair encGraph encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encGraph encUnary)
      have hnc := ComputableInPolyTime.binary_mul' hn' hC'
      have hs := computableInPolyTime_binary_mod' (computableInPolyTime_binary_div' hidx hnc)
        (ComputableInPolyTime.const 2)
      have hc := computableInPolyTime_binary_mod' hidx hC'
      have ha1 := computableInPolyTime_boolAnd
        (computableInPolyTime_decideEqNat hs (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hc)
      have ha2 := computableInPolyTime_boolAnd
        (computableInPolyTime_decideEqNat hs (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 1)) hC')
      exact computableInPolyTime_boolOr ha1 ha2
    exact ComputableInPolyTime.filterWithInput hr hpred
  have hbotW : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ((List.range (2 * rgcnR G.distinctVertices.length * G.distinctVertices.length *
          rgcnC G.distinctVertices.length)).filter fun idx ↦
          let s := (idx / (G.distinctVertices.length * rgcnC G.distinctVertices.length)) % 2
          let c := idx % rgcnC G.distinctVertices.length
          (decide (s = 0) && decide (0 < c)) ||
            (decide (s = 1) && decide (c + 1 < rgcnC G.distinctVertices.length))).map fun idx ↦
          rgcnBotWallBase G.distinctVertices.length + idx)
      encGraph (encList encNat) := by
    have hf : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ rgcnBotWallBase p.1.distinctVertices.length + p.2)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (computableInPolyTime_rgcnBotWallBase_bin
          (hn_b.comp (ComputableInPolyTime.fst encGraph encUnary)))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encGraph encUnary))
    exact ComputableInPolyTime.mapWithInput hwallFilt hf
  have htopW : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ((List.range (2 * rgcnR G.distinctVertices.length * G.distinctVertices.length *
          rgcnC G.distinctVertices.length)).filter fun idx ↦
          let s := (idx / (G.distinctVertices.length * rgcnC G.distinctVertices.length)) % 2
          let c := idx % rgcnC G.distinctVertices.length
          (decide (s = 0) && decide (0 < c)) ||
            (decide (s = 1) && decide (c + 1 < rgcnC G.distinctVertices.length))).map fun idx ↦
          rgcnTopWallBase G.distinctVertices.length + idx)
      encGraph (encList encNat) := by
    have hf : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ rgcnTopWallBase p.1.distinctVertices.length + p.2)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (computableInPolyTime_rgcnTopWallBase_bin
          (hn_b.comp (ComputableInPolyTime.fst encGraph encUnary)))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encGraph encUnary))
    exact ComputableInPolyTime.mapWithInput hwallFilt hf
  have htopL : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (List.range (G.distinctVertices.length * rgcnC G.distinctVertices.length)).map fun idx ↦
          rgcnTopLeafBase G.distinctVertices.length + idx)
      encGraph (encList encNat) := by
    have hmul : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length *
          rgcnC G.distinctVertices.length) encGraph encUnary := by fun_prop
    have hr := ComputableInPolyTime.unary_range' hmul
    have hf : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦ rgcnTopLeafBase p.1.distinctVertices.length + p.2)
        (encPair encGraph encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (computableInPolyTime_rgcnTopLeafBase_bin
          (hn_b.comp (ComputableInPolyTime.fst encGraph encUnary)))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encGraph encUnary))
    exact ComputableInPolyTime.mapWithInput hr hf
  have hports : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        (List.range G.distinctVertices.length).flatMap fun a ↦
          (List.range G.distinctVertices.length).flatMap fun b ↦
            if decide (a < b) && graphAdjIdx G a b then
              [rgcnPortBase G.distinctVertices.length + 2 * (a * G.distinctVertices.length + b),
               rgcnPortBase G.distinctVertices.length +
                 2 * (a * G.distinctVertices.length + b) + 1]
            else [])
      encGraph (encList encNat) := by
    have hrn := ComputableInPolyTime.unary_range' hn_u
    have hinner : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ ↦
          (List.range p.1.distinctVertices.length).flatMap fun b ↦
            if decide (p.2 < b) && graphAdjIdx p.1 p.2 b then
              [rgcnPortBase p.1.distinctVertices.length +
                 2 * (p.2 * p.1.distinctVertices.length + b),
               rgcnPortBase p.1.distinctVertices.length +
                 2 * (p.2 * p.1.distinctVertices.length + b) + 1]
            else [])
        (encPair encGraph encUnary) (encList encNat) := by
      have hrp := hrn.comp (ComputableInPolyTime.fst encGraph encUnary)
      have hbody : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            if decide (q.1.2 < q.2) && graphAdjIdx q.1.1 q.1.2 q.2 then
              [rgcnPortBase q.1.1.distinctVertices.length +
                 2 * (q.1.2 * q.1.1.distinctVertices.length + q.2),
               rgcnPortBase q.1.1.distinctVertices.length +
                 2 * (q.1.2 * q.1.1.distinctVertices.length + q.2) + 1]
            else [])
          (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by
        have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
            (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
        have ha_u : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
            (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
        have hb_u : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
            (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
        have hn_q := hn_b.comp hG
        have ha_b := ComputableInPolyTime.unary_to_binary.comp ha_u
        have hb_b := ComputableInPolyTime.unary_to_binary.comp hb_u
        have hcond := computableInPolyTime_boolAnd
          (ComputableInPolyTime.binary_lt' ha_b hb_b)
          (computableInPolyTime_graphAdjIdx_comp hG ha_u hb_u)
        have hv1 := ComputableInPolyTime.binary_add' (computableInPolyTime_rgcnPortBase_bin hn_q)
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
            (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' ha_b hn_q) hb_b))
        have hv2 := ComputableInPolyTime.binary_add' hv1 (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.ite' hcond (computableInPolyTime_listPair hv1 hv2)
          (ComputableInPolyTime.const [])
      exact ComputableInPolyTime.flatMapWithInput hrp hbody
    exact ComputableInPolyTime.flatMapWithInput hrn hinner
  exact computableInPolyTime_listAppend'
    (computableInPolyTime_listAppend'
      (computableInPolyTime_listAppend'
        (computableInPolyTime_listAppend' hbotL hbotW) hports) htopW) htopL

private theorem computableInPolyTime_rgcnBotLeafEdges :
    ComputableInPolyTime rgcnBotLeafEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show rgcnBotLeafEdges = fun n ↦ _ from funext rgcnBotLeafEdges_eq]
  have hrn : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (rgcnC p.1)).map fun c ↦
        (idBotLeaf p.1 p.2 c, idBotWallBot p.1 0 p.2 c))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    have hrc := ComputableInPolyTime.unary_range'
      (computableInPolyTime_rgcnC_unary (ComputableInPolyTime.fst encUnary encUnary))
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (idBotLeaf q.1.1 q.1.2 q.2, idBotWallBot q.1.1 0 q.1.2 q.2))
        (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encNat) := by
      have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encUnary encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encUnary encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encUnary encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact (computableInPolyTime_idBotLeaf_bin hn hu hc).prod
        (computableInPolyTime_idBotWallBot_bin hn (ComputableInPolyTime.const 0) hu hc)
    exact ComputableInPolyTime.mapWithInput hrc hbody
  exact ComputableInPolyTime.flatMapWithInput hrn hinner

private theorem computableInPolyTime_rgcnTopLeafEdges :
    ComputableInPolyTime rgcnTopLeafEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show rgcnTopLeafEdges = fun n ↦ _ from funext rgcnTopLeafEdges_eq]
  have hrn : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range (rgcnC p.1)).map fun c ↦
        (idTopWallTop p.1 (rgcnR p.1 - 1) p.2 c, idTopLeaf p.1 p.2 c))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    have hrc := ComputableInPolyTime.unary_range'
      (computableInPolyTime_rgcnC_unary (ComputableInPolyTime.fst encUnary encUnary))
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦
          (idTopWallTop q.1.1 (rgcnR q.1.1 - 1) q.1.2 q.2, idTopLeaf q.1.1 q.1.2 q.2))
        (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encNat) := by
      have hn : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encUnary encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encUnary encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hc : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encUnary encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hr := ComputableInPolyTime.binary_sub' (computableInPolyTime_rgcnR_bin hn)
        (ComputableInPolyTime.const 1)
      exact (computableInPolyTime_idTopWallTop_bin hn hr hu hc).prod
        (computableInPolyTime_idTopLeaf_bin hn hu hc)
    exact ComputableInPolyTime.mapWithInput hrc hbody
  exact ComputableInPolyTime.flatMapWithInput hrn hinner

/-- Shared triple-loop flatMap combinator for bottom and top wall inner edges. -/
private theorem computableInPolyTime_wallQuad_flatMap
    {rBound : ℕ → ℕ} (hrBound : ComputableInPolyTime rBound encUnary encUnary)
    {body : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)}
    (hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ body q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList (encPair encNat encNat))) :
    ComputableInPolyTime
      (fun n : ℕ ↦ (List.range (rBound n)).flatMap fun r ↦
        (List.range n).flatMap fun u ↦ (List.range (rgcnC n)).flatMap fun c ↦ body n r u c)
      encUnary (encList (encPair encNat encNat)) := by
  have hrR := ComputableInPolyTime.unary_range' hrBound
  have hL1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).flatMap fun u ↦
        (List.range (rgcnC p.1)).flatMap fun c ↦ body p.1 p.2 u c)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    have hrn := ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary encUnary)
    have hL2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ ↦ (List.range (rgcnC p.1.1)).flatMap fun c ↦ body p.1.1 p.1.2 p.2 c)
        (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hrc := ComputableInPolyTime.unary_range'
        (computableInPolyTime_rgcnC_unary
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)))
      exact ComputableInPolyTime.flatMapWithInput hrc hbody
    exact ComputableInPolyTime.flatMapWithInput hrn hL2
  exact ComputableInPolyTime.flatMapWithInput hrR hL1

/-- Shared triple-loop map combinator for bottom and top wall step edges. -/
private theorem computableInPolyTime_wallQuad_map
    {rBound : ℕ → ℕ} (hrBound : ComputableInPolyTime rBound encUnary encUnary)
    {body : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ}
    (hbody : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ body q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encPair encNat encNat)) :
    ComputableInPolyTime
      (fun n : ℕ ↦ (List.range (rBound n)).flatMap fun r ↦
        (List.range n).flatMap fun u ↦ (List.range (rgcnC n)).map fun c ↦ body n r u c)
      encUnary (encList (encPair encNat encNat)) := by
  have hrR := ComputableInPolyTime.unary_range' hrBound
  have hL1 : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).flatMap fun u ↦
        (List.range (rgcnC p.1)).map fun c ↦ body p.1 p.2 u c)
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    have hrn := ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary encUnary)
    have hL2 : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ ↦ (List.range (rgcnC p.1.1)).map fun c ↦ body p.1.1 p.1.2 p.2 c)
        (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hrc := ComputableInPolyTime.unary_range'
        (computableInPolyTime_rgcnC_unary
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)))
      exact ComputableInPolyTime.mapWithInput hrc hbody
    exact ComputableInPolyTime.flatMapWithInput hrn hL2
  exact ComputableInPolyTime.flatMapWithInput hrR hL1

/-- Shared inner-edge body polytime lemma for both bottom and top wall IDs. -/
private theorem computableInPolyTime_wallInner_body
    {wallId : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hwall : ∀ {α : Type} {enc : α ↪ List Bool} {n r s u c : α → ℕ},
      ComputableInPolyTime n enc encNat → ComputableInPolyTime r enc encNat →
      ComputableInPolyTime s enc encNat → ComputableInPolyTime u enc encNat →
      ComputableInPolyTime c enc encNat →
      ComputableInPolyTime (fun x ↦ wallId (n x) (r x) (s x) (u x) (c x)) enc encNat) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (if decide (0 < q.2) && decide (q.2 + 1 < rgcnC q.1.1.1) then
          [(wallId q.1.1.1 q.1.1.2 0 q.1.2 q.2, wallId q.1.1.1 q.1.1.2 1 q.1.2 q.2)] else []) ++
        (if decide (q.2 + 1 < rgcnC q.1.1.1) then
          [(wallId q.1.1.1 q.1.1.2 0 q.1.2 (q.2 + 1), wallId q.1.1.1 q.1.1.2 1 q.1.2 q.2)]
        else []))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  have hn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hc1 := ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const 1)
  have hC := computableInPolyTime_rgcnC_bin hn
  have hltC := ComputableInPolyTime.binary_lt' hc1 hC
  have hgt0 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hc
  have he1 := (hwall hn hr (ComputableInPolyTime.const 0) hu hc).prod
    (hwall hn hr (ComputableInPolyTime.const 1) hu hc)
  have he2 := (hwall hn hr (ComputableInPolyTime.const 0) hu hc1).prod
    (hwall hn hr (ComputableInPolyTime.const 1) hu hc)
  exact computableInPolyTime_listAppend'
    (ComputableInPolyTime.ite' (computableInPolyTime_boolAnd hgt0 hltC)
      (computableInPolyTime_listSingleton he1) (ComputableInPolyTime.const []))
    (ComputableInPolyTime.ite' hltC
      (computableInPolyTime_listSingleton he2) (ComputableInPolyTime.const []))

/-- Shared step-edge body polytime lemma for both bottom and top wall IDs. -/
private theorem computableInPolyTime_wallStep_body
    {wallTop wallBot : ℕ → ℕ → ℕ → ℕ → ℕ}
    (htop : ∀ {α : Type} {enc : α ↪ List Bool} {n r u c : α → ℕ},
      ComputableInPolyTime n enc encNat → ComputableInPolyTime r enc encNat →
      ComputableInPolyTime u enc encNat → ComputableInPolyTime c enc encNat →
      ComputableInPolyTime (fun x ↦ wallTop (n x) (r x) (u x) (c x)) enc encNat)
    (hbot : ∀ {α : Type} {enc : α ↪ List Bool} {n r u c : α → ℕ},
      ComputableInPolyTime n enc encNat → ComputableInPolyTime r enc encNat →
      ComputableInPolyTime u enc encNat → ComputableInPolyTime c enc encNat →
      ComputableInPolyTime (fun x ↦ wallBot (n x) (r x) (u x) (c x)) enc encNat) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (wallTop q.1.1.1 q.1.1.2 q.1.2 q.2, wallBot q.1.1.1 (q.1.1.2 + 1) q.1.2 q.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encPair encNat encNat) := by
  have hn : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hc : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr1 := ComputableInPolyTime.binary_add' hr (ComputableInPolyTime.const 1)
  exact (htop hn hr hu hc).prod (hbot hn hr1 hu hc)

private theorem computableInPolyTime_rgcnBotWallInnerEdges :
    ComputableInPolyTime rgcnBotWallInnerEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show rgcnBotWallInnerEdges = fun n ↦ _ from funext rgcnBotWallInnerEdges_eq]
  exact computableInPolyTime_wallQuad_flatMap
    (computableInPolyTime_rgcnR_unary ComputableInPolyTime.id')
    (computableInPolyTime_wallInner_body fun hn hr hs hu hc ↦
      computableInPolyTime_idBotWall_bin hn hr hs hu hc)

private theorem computableInPolyTime_rgcnTopWallInnerEdges :
    ComputableInPolyTime rgcnTopWallInnerEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show rgcnTopWallInnerEdges = fun n ↦ _ from funext rgcnTopWallInnerEdges_eq]
  exact computableInPolyTime_wallQuad_flatMap
    (computableInPolyTime_rgcnR_unary ComputableInPolyTime.id')
    (computableInPolyTime_wallInner_body fun hn hr hs hu hc ↦
      computableInPolyTime_idTopWall_bin hn hr hs hu hc)

private theorem computableInPolyTime_rgcnBotWallStepEdges :
    ComputableInPolyTime rgcnBotWallStepEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show rgcnBotWallStepEdges = fun n ↦ _ from funext rgcnBotWallStepEdges_eq]
  have hRsub : ComputableInPolyTime (fun n : ℕ ↦ rgcnR n - 1) encUnary encUnary := by
    have hR := computableInPolyTime_rgcnR_unary ComputableInPolyTime.id'; fun_prop
  exact computableInPolyTime_wallQuad_map hRsub
    (computableInPolyTime_wallStep_body
      (fun hn hr hu hc ↦ computableInPolyTime_idBotWallTop_bin hn hr hu hc)
      (fun hn hr hu hc ↦ computableInPolyTime_idBotWallBot_bin hn hr hu hc))

private theorem computableInPolyTime_rgcnTopWallStepEdges :
    ComputableInPolyTime rgcnTopWallStepEdges encUnary (encList (encPair encNat encNat)) := by
  rw [show rgcnTopWallStepEdges = fun n ↦ _ from funext rgcnTopWallStepEdges_eq]
  have hRsub : ComputableInPolyTime (fun n : ℕ ↦ rgcnR n - 1) encUnary encUnary := by
    have hR := computableInPolyTime_rgcnR_unary ComputableInPolyTime.id'; fun_prop
  exact computableInPolyTime_wallQuad_map hRsub
    (computableInPolyTime_wallStep_body
      (fun hn hr hu hc ↦ computableInPolyTime_idTopWallTop_bin hn hr hu hc)
      (fun hn hr hu hc ↦ computableInPolyTime_idTopWallBot_bin hn hr hu hc))

private theorem computableInPolyTime_rgcnMidColEdges :
    ComputableInPolyTime rgcnMidColEdges encGraph (encList (encPair encNat encNat)) := by
  rw [show rgcnMidColEdges = fun G ↦ _ from funext rgcnMidColEdges_eq]
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hrn := ComputableInPolyTime.unary_range' hn_u
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (List.range (rgcnC p.1.distinctVertices.length)).flatMap fun c ↦
          if decide (rgcnW p.1.distinctVertices.length ≤ c) &&
              decide (c < rgcnW p.1.distinctVertices.length + p.1.distinctVertices.length) &&
              graphAdjIdx p.1 p.2 (c - rgcnW p.1.distinctVertices.length) then
            [(idBotWallTop p.1.distinctVertices.length
                (rgcnR p.1.distinctVertices.length - 1) p.2 c,
              idPort p.1.distinctVertices.length p.2 (c - rgcnW p.1.distinctVertices.length)),
             (idPort p.1.distinctVertices.length p.2 (c - rgcnW p.1.distinctVertices.length),
              idTopWallBot p.1.distinctVertices.length 0 p.2 c)]
          else
            [(idBotWallTop p.1.distinctVertices.length
                (rgcnR p.1.distinctVertices.length - 1) p.2 c,
              idTopWallBot p.1.distinctVertices.length 0 p.2 c)])
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
    have hrc := ComputableInPolyTime.unary_range'
      (computableInPolyTime_rgcnC_unary (hn_u.comp (ComputableInPolyTime.fst encGraph encUnary)))
    have hbody : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          if decide (rgcnW q.1.1.distinctVertices.length ≤ q.2) &&
              decide (q.2 < rgcnW q.1.1.distinctVertices.length +
                q.1.1.distinctVertices.length) &&
              graphAdjIdx q.1.1 q.1.2 (q.2 - rgcnW q.1.1.distinctVertices.length) then
            [(idBotWallTop q.1.1.distinctVertices.length
                (rgcnR q.1.1.distinctVertices.length - 1) q.1.2 q.2,
              idPort q.1.1.distinctVertices.length q.1.2
                (q.2 - rgcnW q.1.1.distinctVertices.length)),
             (idPort q.1.1.distinctVertices.length q.1.2
                (q.2 - rgcnW q.1.1.distinctVertices.length),
              idTopWallBot q.1.1.distinctVertices.length 0 q.1.2 q.2)]
          else
            [(idBotWallTop q.1.1.distinctVertices.length
                (rgcnR q.1.1.distinctVertices.length - 1) q.1.2 q.2,
              idTopWallBot q.1.1.distinctVertices.length 0 q.1.2 q.2)])
        (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have hu_u : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hc_u : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hn_q_u := hn_u.comp hG
      have hW_u := computableInPolyTime_rgcnW_unary hn_q_u
      have hsub_u : ComputableInPolyTime
          (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
            q.2 - rgcnW q.1.1.distinctVertices.length)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hn_q := ComputableInPolyTime.unary_to_binary.comp hn_q_u
      have hW_b := computableInPolyTime_rgcnW_bin hn_q
      have hu_b := ComputableInPolyTime.unary_to_binary.comp hu_u
      have hc_b := ComputableInPolyTime.unary_to_binary.comp hc_u
      have hsub_b := ComputableInPolyTime.binary_sub' hc_b hW_b
      have hcond := computableInPolyTime_boolAnd
        (computableInPolyTime_boolAnd
          (ComputableInPolyTime.binary_le' hW_b hc_b)
          (ComputableInPolyTime.binary_lt' hc_b
            (ComputableInPolyTime.binary_add' hW_b hn_q)))
        (computableInPolyTime_graphAdjIdx_comp hG hu_u hsub_u)
      have hR1 := ComputableInPolyTime.binary_sub' (computableInPolyTime_rgcnR_bin hn_q)
        (ComputableInPolyTime.const 1)
      have hbot := computableInPolyTime_idBotWallTop_bin hn_q hR1 hu_b hc_b
      have hprt := computableInPolyTime_idPort_bin hn_q hu_b hsub_b
      have htop := computableInPolyTime_idTopWallBot_bin hn_q (ComputableInPolyTime.const 0)
        hu_b hc_b
      exact ComputableInPolyTime.ite' hcond
        (computableInPolyTime_listPair (hbot.prod hprt) (hprt.prod htop))
        (computableInPolyTime_listSingleton (hbot.prod htop))
    exact ComputableInPolyTime.flatMapWithInput hrc hbody
  exact ComputableInPolyTime.flatMapWithInput hrn hinner

private theorem computableInPolyTime_rgcnBridgeEdges :
    ComputableInPolyTime rgcnBridgeEdges encGraph (encList (encPair encNat encNat)) := by
  rw [show rgcnBridgeEdges = fun G ↦ _ from funext rgcnBridgeEdges_eq]
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have hrn := ComputableInPolyTime.unary_range' hn_u
  have hinner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        (List.range p.1.distinctVertices.length).flatMap fun b ↦
          if decide (p.2 < b) && graphAdjIdx p.1 p.2 b then
            [(idPort p.1.distinctVertices.length p.2 b,
              idPort p.1.distinctVertices.length b p.2)]
          else [])
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
    have hrp := hrn.comp (ComputableInPolyTime.fst encGraph encUnary)
    have hbody : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
          if decide (q.1.2 < q.2) && graphAdjIdx q.1.1 q.1.2 q.2 then
            [(idPort q.1.1.distinctVertices.length q.1.2 q.2,
              idPort q.1.1.distinctVertices.length q.2 q.1.2)]
          else [])
        (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
          (encPair (encPair encGraph encUnary) encUnary) encGraph := by fun_prop
      have ha_u : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hb_u : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.2)
          (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
      have hn_q := ComputableInPolyTime.unary_to_binary.comp (hn_u.comp hG)
      have ha_b := ComputableInPolyTime.unary_to_binary.comp ha_u
      have hb_b := ComputableInPolyTime.unary_to_binary.comp hb_u
      have hcond := computableInPolyTime_boolAnd
        (ComputableInPolyTime.binary_lt' ha_b hb_b)
        (computableInPolyTime_graphAdjIdx_comp hG ha_u hb_u)
      have he := (computableInPolyTime_idPort_bin hn_q ha_b hb_b).prod
        (computableInPolyTime_idPort_bin hn_q hb_b ha_b)
      exact ComputableInPolyTime.ite' hcond (computableInPolyTime_listSingleton he)
        (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.flatMapWithInput hrp hbody
  exact ComputableInPolyTime.flatMapWithInput hrn hinner

private theorem computableInPolyTime_rgcnEdges :
    ComputableInPolyTime rgcnEdges encGraph (encList (encPair encNat encNat)) := by
  rw [show rgcnEdges = fun G ↦ _ from funext rgcnEdges_eq]
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      encGraph encUnary := by fun_prop
  have h1 := computableInPolyTime_rgcnBotLeafEdges.comp hn_u
  have h2 := computableInPolyTime_rgcnBotWallInnerEdges.comp hn_u
  have h3 := computableInPolyTime_rgcnBotWallStepEdges.comp hn_u
  have h4 := computableInPolyTime_rgcnMidColEdges
  have h5 := computableInPolyTime_rgcnBridgeEdges
  have h6 := computableInPolyTime_rgcnTopWallInnerEdges.comp hn_u
  have h7 := computableInPolyTime_rgcnTopWallStepEdges.comp hn_u
  have h8 := computableInPolyTime_rgcnTopLeafEdges.comp hn_u
  exact computableInPolyTime_listAppend'
    (computableInPolyTime_listAppend'
      (computableInPolyTime_listAppend'
        (computableInPolyTime_listAppend'
          (computableInPolyTime_listAppend'
            (computableInPolyTime_listAppend'
              (computableInPolyTime_listAppend' h1 h2) h3) h4) h5) h6) h7) h8

/-- The reduction `olaToRGCN : OLAInstance → RGCNInstance` is computable in polynomial time. -/
theorem computableInPolyTime_olaToRGCN :
    ComputableInPolyTime olaToRGCN encOLA encRGCN := by
  have hG : ComputableInPolyTime (fun x : OLAInstance ↦ x.graph) encOLA encGraph :=
    computableInPolyTime_olaInstance_graph
  have hk : ComputableInPolyTime (fun x : OLAInstance ↦ x.bound) encOLA encNat :=
    computableInPolyTime_olaInstance_bound
  have hn_u : ComputableInPolyTime (fun x : OLAInstance ↦ x.graph.distinctVertices.length)
      encOLA encUnary := by fun_prop
  have hn_b : ComputableInPolyTime (fun x : OLAInstance ↦ x.graph.distinctVertices.length)
      encOLA encNat := ComputableInPolyTime.unary_to_binary.comp hn_u
  have hverts : ComputableInPolyTime (fun x : OLAInstance ↦ rgcnVertices x.graph)
      encOLA (encList encNat) := computableInPolyTime_rgcnVertices.comp hG
  have hedges : ComputableInPolyTime (fun x : OLAInstance ↦ rgcnEdges x.graph)
      encOLA (encList (encPair encNat encNat)) := computableInPolyTime_rgcnEdges.comp hG
  have hgraph_main : ComputableInPolyTime
      (fun x : OLAInstance ↦ Cslib.Complexity.Graph.mk (rgcnVertices x.graph) (rgcnEdges x.graph))
      encOLA encGraph := by
    fun_prop
  have hheights : ComputableInPolyTime
      (fun x : OLAInstance ↦ List.map (fun v : ℕ ↦ (v : ℤ)) (rgcnVertices x.graph))
      encOLA (encList encIntBin) :=
    computableInPolyTime_mapNatCast hverts
  have hbound : ComputableInPolyTime
      (fun x : OLAInstance ↦
        2 * rgcnW x.graph.distinctVertices.length * x.bound +
          x.graph.distinctVertices.length * x.graph.distinctVertices.length *
            x.graph.distinctVertices.length * x.graph.distinctVertices.length + 1)
      encOLA encNat := by
    have hW := computableInPolyTime_rgcnW_bin hn_b
    have hn4 := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hn_b hn_b) hn_b) hn_b
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hW) hk) hn4)
      (ComputableInPolyTime.const 1)
  have hmain : ComputableInPolyTime (fun x : OLAInstance ↦ rgcnMainInstance x.graph x.bound)
      encOLA encRGCN := by
    have hm := computableInPolyTime_rgcnInstance_mk hgraph_main hheights hbound
    have heq : (fun x : OLAInstance ↦
        RGCNInstance.mk (Cslib.Complexity.Graph.mk (rgcnVertices x.graph) (rgcnEdges x.graph))
          (List.map (fun v : ℕ ↦ (v : ℤ)) (rgcnVertices x.graph))
          (2 * rgcnW x.graph.distinctVertices.length * x.bound +
            x.graph.distinctVertices.length * x.graph.distinctVertices.length *
              x.graph.distinctVertices.length * x.graph.distinctVertices.length + 1)) =
        (fun x : OLAInstance ↦ rgcnMainInstance x.graph x.bound) := by
      funext x; rw [rgcnMainInstance_eq]; congr 1
      generalize rgcnVertices x.graph = l
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [← heq]
    exact hm
  have hc1 : ComputableInPolyTime
      (fun x : OLAInstance ↦ decide (x.graph.distinctVertices.length ≤ 1))
      encOLA encBool :=
    ComputableInPolyTime.binary_le' hn_b (ComputableInPolyTime.const 1)
  have hc2 : ComputableInPolyTime
      (fun x : OLAInstance ↦
        decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
          x.graph.distinctVertices.length ≤ x.bound))
      encOLA encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hn_b hn_b) hn_b) hk
  have hc3 : ComputableInPolyTime (fun x : OLAInstance ↦ x.bound == 0) encOLA encBool :=
    ComputableInPolyTime.beq hk (ComputableInPolyTime.const 0)
  have hhe : ComputableInPolyTime (fun x : OLAInstance ↦ graphHasEdge x.graph) encOLA encBool :=
    computableInPolyTime_graphHasEdge.comp hG
  have h3 : ComputableInPolyTime
      (fun x : OLAInstance ↦
        if x.bound == 0 then
          if graphHasEdge x.graph then rgcnNoInstance else rgcnYesInstance
        else rgcnMainInstance x.graph x.bound)
      encOLA encRGCN :=
    ComputableInPolyTime.ite' hc3
      (ComputableInPolyTime.ite' hhe (ComputableInPolyTime.const rgcnNoInstance)
        (ComputableInPolyTime.const rgcnYesInstance))
      hmain
  have h2 : ComputableInPolyTime
      (fun x : OLAInstance ↦
        if decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
            x.graph.distinctVertices.length ≤ x.bound) then rgcnYesInstance
        else if x.bound == 0 then
          if graphHasEdge x.graph then rgcnNoInstance else rgcnYesInstance
        else rgcnMainInstance x.graph x.bound)
      encOLA encRGCN :=
    ComputableInPolyTime.ite' hc2 (ComputableInPolyTime.const rgcnYesInstance) h3
  have h1 : ComputableInPolyTime
      (fun x : OLAInstance ↦
        if decide (x.graph.distinctVertices.length ≤ 1) then rgcnYesInstance
        else if decide (x.graph.distinctVertices.length * x.graph.distinctVertices.length *
            x.graph.distinctVertices.length ≤ x.bound) then rgcnYesInstance
        else if x.bound == 0 then
          if graphHasEdge x.graph then rgcnNoInstance else rgcnYesInstance
        else rgcnMainInstance x.graph x.bound)
      encOLA encRGCN :=
    ComputableInPolyTime.ite' hc1 (ComputableInPolyTime.const rgcnYesInstance) h2
  have hcongr : ∀ {f g : OLAInstance → RGCNInstance}, f = g →
      ComputableInPolyTime f encOLA encRGCN → ComputableInPolyTime g encOLA encRGCN :=
    fun h hf ↦ h ▸ hf
  refine hcongr (funext fun x ↦ ?_) h1
  simp only [olaToRGCN_eq, decide_eq_true_eq]

end

end Papers.arxiv_2504_21329
