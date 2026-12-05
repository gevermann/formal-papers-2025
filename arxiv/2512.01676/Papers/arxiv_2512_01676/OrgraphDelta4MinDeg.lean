module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup
public import Papers.arxiv_2512_01676.OrgraphDelta4Cuts
public import Papers.arxiv_2512_01676.OrgraphDelta4SubclaimE1

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Claim E: Minimum Total Degree at Least `3` for Minimal Counterexamples

This module completes the proof of Subclaim E.2 (`subclaimE2_not_two_regular_nbrs`) and Claim E
(`claimE_three_le_totalDegree`) of `arXiv:2512.01676v1`, proving that every vertex of a minimal
counterexample `D` to Theorem `main4` has total degree at least `3`.

## Main declarations

- `subclaimE2_not_two_regular_nbrs`: if `d^+(x) = d^-(x) = 1` with `N^-(x) = {y}` and
  `N^+(x) = {z}`, it is impossible that both `y` and `z` satisfy `d^+ = 2` and `d^- = 2`.
- `claimE_three_le_totalDegree`: every vertex `x` of `D` satisfies `3 ≤ D.totalDegree x`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  Subclaim E.2 and Claim E.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

section ClaimE

private lemma subclaimE2_case1 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y z : V} (hout : D.outDegree x = 1)
    (hin : D.inDegree x = 1) (hyx : D.Adj y x) (hxz : D.Adj x z) (hzy : D.Adj z y)
    (hy_ne : y ≠ x) (hz_ne : z ≠ x) (hyz : y ≠ z)
    (hx_deg : D.totalDegree x = 2) (hy_deg : D.totalDegree y = 4) (hz_deg : D.totalDegree z = 4)
    [Fintype (({x, z} : Set V)ᶜ : Set V)]
    (hDxz_inH : InClassH (D.induce (({x, z} : Set V)ᶜ : Set V)))
    (hz_syx : z ∈ (({y, x} : Set V)ᶜ : Set V))
    (hy_sxz : y ∈ (({x, z} : Set V)ᶜ : Set V))
    (hy_deg_Dxz : (D.induce (({x, z} : Set V)ᶜ : Set V)).totalDegree ⟨y, hy_sxz⟩ = 2)
    (φ1 : ((D.induce (({y, x} : Set V)ᶜ : Set V)).induce
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hz_syx⟩).carrier).Iso H1) :
    False := by
  classical
  let Syx : Set V := ({y, x} : Set V)ᶜ
  let Sxz : Set V := ({x, z} : Set V)ᶜ
  let Dyx := D.induce Syx
  let Dxz := D.induce Sxz
  let C : Dyx.SCC := Dyx.toSCC ⟨z, hz_syx⟩
  have hzC : (⟨z, hz_syx⟩ : Syx) ∈ C.carrier := rfl
  let i : Fin 3 := φ1 ⟨⟨z, hz_syx⟩, hzC⟩
  have hi_prop := H1_cycle_step i
  let u1 : C.carrier := φ1.symm (i + 1)
  let u2 : C.carrier := φ1.symm (i + 2)
  let z' : V := u1.1.1
  let z'' : V := u2.1.1
  have hz_u1 : z ≠ z' := fun h ↦ hi_prop.2.2.2.1 (by
    have heq : (⟨⟨z, hz_syx⟩, hzC⟩ : C.carrier) = u1 := Subtype.ext (Subtype.ext h)
    simpa [i, u1] using congrArg φ1 heq)
  have hz_u2 : z ≠ z'' := fun h ↦ hi_prop.2.2.2.2.1 (by
    have heq : (⟨⟨z, hz_syx⟩, hzC⟩ : C.carrier) = u2 := Subtype.ext (Subtype.ext h)
    simpa [i, u2] using congrArg φ1 heq)
  have hz12 : z' ≠ z'' := fun h ↦ hi_prop.2.2.2.2.2 (by
    have heq : u1 = u2 := Subtype.ext (Subtype.ext h)
    simpa [u1, u2] using congrArg φ1 heq)
  have hDzz' : D.Adj z z' := by
    have hC : (Dyx.induce C.carrier).Adj (φ1.symm i) u1 := φ1.symm.map_rel_iff.mpr hi_prop.1
    have h1 : φ1.symm i = ⟨⟨z, hz_syx⟩, hzC⟩ := φ1.symm_apply_apply _
    rw [h1] at hC
    exact (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hDz'z'' : D.Adj z' z'' := by
    have hC : (Dyx.induce C.carrier).Adj u1 u2 := φ1.symm.map_rel_iff.mpr hi_prop.2.1
    exact (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hDz''z : D.Adj z'' z := by
    have hC : (Dyx.induce C.carrier).Adj u2 (φ1.symm i) := φ1.symm.map_rel_iff.mpr hi_prop.2.2.1
    have h1 : φ1.symm i = ⟨⟨z, hz_syx⟩, hzC⟩ := φ1.symm_apply_apply _
    rw [h1] at hC
    exact (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hC_cov : ∀ w : C.carrier, w.1.1 = z ∨ w.1.1 = z' ∨ w.1.1 = z'' := fun w ↦ by
    rcases fin3_eq_shift i (φ1 w) with h | h | h
    · exact .inl (congrArg (fun q : C.carrier ↦ q.1.1) (φ1.injective h))
    · exact .inr (.inl (congrArg (fun q : C.carrier ↦ q.1.1)
        (φ1.injective (h.trans (φ1.apply_symm_apply _).symm))))
    · exact .inr (.inr (congrArg (fun q : C.carrier ↦ q.1.1)
        (φ1.injective (h.trans (φ1.apply_symm_apply _).symm))))
  have hno_cyc_z' : ¬ TransGen (fun a b : Syx ↦ Dyx.Adj a b ∧ a.1 ≠ z ∧ b.1 ≠ z)
      u1.1 u1.1 := by
    intro htg
    obtain ⟨w, hzw, hwz⟩ := TransGen.head'_iff.mp htg
    have hreach_u1w : ReflTransGen Dyx.Adj u1.1 w := ReflTransGen.single hzw.1
    have hreach_wu1 : ReflTransGen Dyx.Adj w u1.1 := lift_rtg_first And.left hwz
    have hwC : w ∈ C.carrier :=
      (Digraph.toSCC_eq_iff.mpr ⟨hreach_wu1, hreach_u1w⟩).trans u1.2
    have hw_ne_u1 : w ≠ u1.1 := fun heq ↦
      hmin.isLoopless _ ((Digraph.induce_adj (D := D) (S := Syx)).mp (heq ▸ hzw.1))
    have hw_eq_z'' : w = u2.1 := by
      rcases hC_cov ⟨w, hwC⟩ with h | h | h
      · exact (hzw.2.2 h).elim
      · exact (hw_ne_u1 (Subtype.ext h)).elim
      · exact Subtype.ext h
    have hwz' : ReflTransGen (fun a b : Syx ↦ Dyx.Adj a b ∧ a.1 ≠ z ∧ b.1 ≠ z) u2.1 u1.1 :=
      hw_eq_z'' ▸ hwz
    rcases Relation.ReflTransGen.cases_head hwz' with hrefl | ⟨u, hzu, huu1⟩
    · exact hz12 (congrArg Subtype.val hrefl).symm
    · have hreach_z''u : ReflTransGen Dyx.Adj u2.1 u := ReflTransGen.single hzu.1
      have hreach_uu1 : ReflTransGen Dyx.Adj u u1.1 := lift_rtg_first And.left huu1
      have huC : u ∈ C.carrier :=
        (Digraph.toSCC_eq_iff.mpr
          ⟨hreach_uu1, hreach_u1w.trans (hw_eq_z'' ▸ hreach_z''u)⟩).trans u1.2
      rcases hC_cov ⟨u, huC⟩ with h | h | h
      · exact hzu.2.2 h
      · exact hmin.isOriented.not_adj_symm hDz'z''
          (h ▸ (Digraph.induce_adj (D := D) (S := Syx)).mp hzu.1)
      · exact hmin.isLoopless _ (h ▸ (Digraph.induce_adj (D := D) (S := Syx)).mp hzu.1)
  have hno_cyc_z'' : ¬ TransGen (fun a b : Syx ↦ Dyx.Adj a b ∧ a.1 ≠ z ∧ b.1 ≠ z)
      u2.1 u2.1 := by
    intro htg
    obtain ⟨w, hzw, hwz⟩ := TransGen.head'_iff.mp htg
    have hreach_u2w : ReflTransGen Dyx.Adj u2.1 w := ReflTransGen.single hzw.1
    have hreach_wu2 : ReflTransGen Dyx.Adj w u2.1 := lift_rtg_first And.left hwz
    have hwC : w ∈ C.carrier :=
      (Digraph.toSCC_eq_iff.mpr ⟨hreach_wu2, hreach_u2w⟩).trans u2.2
    rcases hC_cov ⟨w, hwC⟩ with h | h | h
    · exact hzw.2.2 h
    · exact hmin.isOriented.not_adj_symm hDz'z''
        (h ▸ (Digraph.induce_adj (D := D) (S := Syx)).mp hzw.1)
    · exact hmin.isLoopless _ (h ▸ (Digraph.induce_adj (D := D) (S := Syx)).mp hzw.1)
  have hz'_sxz : z' ∈ Sxz := fun h ↦ h.elim (fun h1 ↦ u1.1.2 (.inr h1)) hz_u1.symm
  have hz''_sxz : z'' ∈ Sxz := fun h ↦ h.elim (fun h1 ↦ u2.1.2 (.inr h1)) hz_u2.symm
  let C' : Dxz.SCC := Dxz.toSCC ⟨y, hy_sxz⟩
  have hyC' : (⟨y, hy_sxz⟩ : Sxz) ∈ C'.carrier := rfl
  have hmem_C' : ∀ {w : V} (hw_syx : w ∈ Syx) (hw_sxz : w ∈ Sxz)
      (hno : ¬ TransGen (fun a b : Syx ↦ Dyx.Adj a b ∧ a.1 ≠ z ∧ b.1 ≠ z)
        ⟨w, hw_syx⟩ ⟨w, hw_syx⟩), ⟨w, hw_sxz⟩ ∈ C'.carrier := by
    intro w hw_syx hw_sxz hno
    have htg := inClassH_transGen_self hDxz_inH ⟨w, hw_sxz⟩
    have hwy : (⟨w, hw_sxz⟩ : Sxz) ≠ ⟨y, hy_sxz⟩ := fun h ↦
      hw_syx (.inl (congrArg Subtype.val h))
    rcases transGen_split_avoiding Dxz.Adj ⟨y, hy_sxz⟩ htg hwy hwy with ⟨h1, h2⟩ | havoid
    · exact Digraph.toSCC_eq_iff.mpr ⟨h1, h2⟩
    · exfalso; apply hno
      have hlift : ∀ {a b : Sxz}, TransGen (fun p q : Sxz ↦ Dxz.Adj p q ∧ p ≠ ⟨y, hy_sxz⟩ ∧
          q ≠ ⟨y, hy_sxz⟩) a b →
          ∀ (ha : a.1 ∈ Syx) (hb : b.1 ∈ Syx),
          TransGen (fun p q : Syx ↦ Dyx.Adj p q ∧ p.1 ≠ z ∧ q.1 ≠ z) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b hab; induction hab with
        | @single c h =>
          intro ha hc
          refine .single ⟨Digraph.induce_adj.mpr
            ((Digraph.induce_adj (D := D) (S := Sxz)).mp h.1), ?_, ?_⟩
          · intro haz; exact a.2 (.inr haz)
          · intro hcz; exact c.2 (.inr hcz)
        | @tail m c _ hmc ih =>
          intro ha hc
          have hm : m.1 ∈ Syx := fun h ↦ h.elim (fun h1 ↦ hmc.2.1 (Subtype.ext h1))
            (fun h2 ↦ m.2 (.inl h2))
          refine (ih ha hm).tail ⟨Digraph.induce_adj.mpr
            ((Digraph.induce_adj (D := D) (S := Sxz)).mp hmc.1), ?_, ?_⟩
          · intro hmz; exact m.2 (.inr hmz)
          · intro hcz; exact c.2 (.inr hcz)
      exact hlift havoid hw_syx hw_syx
  have hz'_C' : ⟨z', hz'_sxz⟩ ∈ C'.carrier := hmem_C' u1.1.2 hz'_sxz hno_cyc_z'
  have hz''_C' : ⟨z'', hz''_sxz⟩ ∈ C'.carrier := hmem_C' u2.1.2 hz''_sxz hno_cyc_z''
  have hC'_deg_le : (Dxz.induce C'.carrier).totalDegree ⟨⟨y, hy_sxz⟩, hyC'⟩ ≤ 2 :=
    hy_deg_Dxz ▸ Dxz.totalDegree_induce_le C'.carrier ⟨⟨y, hy_sxz⟩, hyC'⟩
  have hC'_iso_H1 : Nonempty ((Dxz.induce C'.carrier).Iso H1) := by
    rcases hDxz_inH.scc_iso C' with h1 | h2 | h3
    · exact h1
    · obtain ⟨ψ2⟩ := h2
      exfalso; apply hno_cyc_z'
      have hy_psi : ψ2 ⟨⟨y, hy_sxz⟩, hyC'⟩ = 1 := by
        refine (H2_totalDegree_eq_two_iff _).mp ?_
        have hge : 2 ≤ H2.totalDegree (ψ2 ⟨⟨y, hy_sxz⟩, hyC'⟩) := by
          have ho := H2_outDegree_pos (ψ2 ⟨⟨y, hy_sxz⟩, hyC'⟩)
          have hi := H2_inDegree_pos (ψ2 ⟨⟨y, hy_sxz⟩, hyC'⟩)
          rw [Digraph.totalDegree_def]; omega
        have hle : H2.totalDegree (ψ2 ⟨⟨y, hy_sxz⟩, hyC'⟩) ≤ 2 := by
          rw [ψ2.totalDegree_eq]; convert hC'_deg_le
        omega
      have hz'_ne_y : ⟨⟨z', hz'_sxz⟩, hz'_C'⟩ ≠ (⟨⟨y, hy_sxz⟩, hyC'⟩ : C'.carrier) := fun h ↦
        u1.1.2 (.inl (congrArg (fun q : C'.carrier ↦ q.1.1) h))
      have hz''_ne_y : ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩ ≠ (⟨⟨y, hy_sxz⟩, hyC'⟩ : C'.carrier) :=
        fun h ↦ u2.1.2 (.inl (congrArg (fun q : C'.carrier ↦ q.1.1) h))
      have hr := H2_compl_one_stronglyConnected
        ⟨ψ2 ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩, fun h ↦ hz''_ne_y (ψ2.injective (h.trans hy_psi.symm))⟩
        ⟨ψ2 ⟨⟨z', hz'_sxz⟩, hz'_C'⟩, fun h ↦ hz'_ne_y (ψ2.injective (h.trans hy_psi.symm))⟩
      have back : ∀ {p q : (({1} : Set (Fin 5))ᶜ : Set (Fin 5))},
          ReflTransGen (H2.induce (({1} : Set (Fin 5))ᶜ : Set (Fin 5))).Adj p q →
          ∀ (hp : (ψ2.symm p.1).1.1 ∈ Syx) (hq : (ψ2.symm q.1).1.1 ∈ Syx),
          ReflTransGen (fun a b : Syx ↦ Dyx.Adj a b ∧ a.1 ≠ z ∧ b.1 ≠ z)
            ⟨(ψ2.symm p.1).1.1, hp⟩ ⟨(ψ2.symm q.1).1.1, hq⟩ := by
        intro p q hpq; induction hpq with
        | refl => intro hp hq; exact (Subtype.ext rfl : (⟨_, hp⟩ : Syx) = ⟨_, hq⟩) ▸ .refl
        | @tail m n _ hmn ih =>
          intro hp hn
          have hm_ne_y : ψ2.symm m.1 ≠ ⟨⟨y, hy_sxz⟩, hyC'⟩ := fun h ↦
            m.2 (by simpa [hy_psi] using congrArg ψ2 h)
          have hm_syx : (ψ2.symm m.1).1.1 ∈ Syx := fun h ↦ h.elim
            (fun h1 ↦ hm_ne_y (Subtype.ext (Subtype.ext h1)))
            (fun h2 ↦ (ψ2.symm m.1).1.2 (.inl h2))
          have hDmn : Dyx.Adj ⟨(ψ2.symm m.1).1.1, hm_syx⟩ ⟨(ψ2.symm n.1).1.1, hn⟩ :=
            Digraph.induce_adj.mpr ((Digraph.induce_adj (D := D) (S := Sxz)).mp
              ((Digraph.induce_adj (D := Dxz) (S := C'.carrier)).mp
                (ψ2.symm.map_rel_iff.mpr (Digraph.induce_adj.mp hmn))))
          exact (ih hp hm_syx).tail ⟨hDmn,
            fun h ↦ (ψ2.symm m.1).1.2 (.inr h), fun h ↦ (ψ2.symm n.1).1.2 (.inr h)⟩
      let hp2 : (ψ2.symm (ψ2 ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩)).1.1 ∈ Syx := by
        rw [RelIso.symm_apply_apply]; exact u2.1.2
      let hp1 : (ψ2.symm (ψ2 ⟨⟨z', hz'_sxz⟩, hz'_C'⟩)).1.1 ∈ Syx := by
        rw [RelIso.symm_apply_apply]; exact u1.1.2
      have hr' := back hr hp2 hp1
      have heq2 : (⟨(ψ2.symm (ψ2 ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩)).1.1, hp2⟩ : Syx) = u2.1 :=
        Subtype.ext (congrArg (fun q : C'.carrier ↦ q.1.1) (ψ2.symm_apply_apply _))
      have heq1 : (⟨(ψ2.symm (ψ2 ⟨⟨z', hz'_sxz⟩, hz'_C'⟩)).1.1, hp1⟩ : Syx) = u1.1 :=
        Subtype.ext (congrArg (fun q : C'.carrier ↦ q.1.1) (ψ2.symm_apply_apply _))
      rw [heq2, heq1] at hr'
      have hz_step : (fun a b : Syx ↦ Dyx.Adj a b ∧ a.1 ≠ z ∧ b.1 ≠ z) u1.1 u2.1 :=
        ⟨Digraph.induce_adj.mpr hDz'z'', fun h ↦ hz_u1 h.symm, fun h ↦ hz_u2 h.symm⟩
      exact TransGen.head'_iff.mpr ⟨u2.1, hz_step, hr'⟩
    · obtain ⟨ψ3⟩ := h3
      exfalso
      have h1 : H3.totalDegree (ψ3 ⟨⟨y, hy_sxz⟩, hyC'⟩) ≤ 2 := by
        rw [ψ3.totalDegree_eq]; exact hC'_deg_le
      have h2 := H3_three_le_totalDegree (ψ3 ⟨⟨y, hy_sxz⟩, hyC'⟩)
      omega
  obtain ⟨ψ1⟩ := hC'_iso_H1
  have hDz''y_Dz'y : D.Adj z'' y ∧ D.Adj y z' := by
    have hne_yz' : ψ1 ⟨⟨y, hy_sxz⟩, hyC'⟩ ≠ ψ1 ⟨⟨z', hz'_sxz⟩, hz'_C'⟩ := fun h ↦
      u1.1.2 (.inl (congrArg (fun q : C'.carrier ↦ q.1.1) (ψ1.injective h)).symm)
    have hne_yz'' : ψ1 ⟨⟨y, hy_sxz⟩, hyC'⟩ ≠ ψ1 ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩ := fun h ↦
      u2.1.2 (.inl (congrArg (fun q : C'.carrier ↦ q.1.1) (ψ1.injective h)).symm)
    have hne_z'z'' : ψ1 ⟨⟨z', hz'_sxz⟩, hz'_C'⟩ ≠ ψ1 ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩ := fun h ↦
      hz12 (congrArg (fun q : C'.carrier ↦ q.1.1) (ψ1.injective h))
    have hadj : H1.Adj (ψ1 ⟨⟨z', hz'_sxz⟩, hz'_C'⟩) (ψ1 ⟨⟨z'', hz''_sxz⟩, hz''_C'⟩) :=
      ψ1.map_rel_iff.mpr (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr hDz'z''))
    have ⟨hA1, hA2⟩ := H1_third_arc hne_z'z'' hne_yz'.symm hne_yz''.symm hadj
    exact ⟨(Digraph.induce_adj (D := D) (S := Sxz)).mp
        ((Digraph.induce_adj (D := Dxz) (S := C'.carrier)).mp (ψ1.map_rel_iff.mp hA1)),
      (Digraph.induce_adj (D := D) (S := Sxz)).mp
        ((Digraph.induce_adj (D := Dxz) (S := C'.carrier)).mp (ψ1.map_rel_iff.mp hA2))⟩
  let S5 : Finset V := {y, x, z, z', z''}
  let g5 : Fin 5 → V := fun k ↦ match k with
    | ⟨0, _⟩ => y | ⟨1, _⟩ => x | ⟨2, _⟩ => z | ⟨3, _⟩ => z' | ⟨4, _⟩ => z''
  have hx1 : x ≠ z' := fun h ↦ u1.1.2 (.inr h.symm)
  have hx2 : x ≠ z'' := fun h ↦ u2.1.2 (.inr h.symm)
  have hy1 : y ≠ z' := fun h ↦ u1.1.2 (.inl h.symm)
  have hy2 : y ≠ z'' := fun h ↦ u2.1.2 (.inl h.symm)
  have hg5_inj : Injective g5 :=
    fin5_fun_inj g5 hy_ne hyz hy1 hy2 hz_ne.symm hx1 hx2 hz_u1 hz_u2 hz12
  let ψ5 : H2.Iso (D.induce (S5 : Set V)) :=
    H2_iso_of_finset hmin.isOriented hg5_inj
      (fun k ↦ by fin_cases k <;> simp [g5, S5])
      (fun w hw ↦ by
        simp only [S5, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩])
      hyx hxz hzy hDz'z'' hDz''y_Dz'y.1 hDz''y_Dz'y.2 hDz''z hDzz'
      (fun h ↦ hz_u1 (unique_out_neighbor_of_eq_one hout hxz h).symm)
      (fun h ↦ u1.1.2 (.inl (unique_in_neighbor_of_eq_one hin hyx h)))
      (fun h ↦ hz_u2 (unique_out_neighbor_of_eq_one hout hxz h).symm)
      (fun h ↦ u2.1.2 (.inl (unique_in_neighbor_of_eq_one hin hyx h)))
  have hS5_inH : InClassH (D.induce (S5 : Set V)) := inClassH_H2.iso ψ5
  have h3 := claimC_three_le_boundary_arcs hmin hS5_inH
  have hbd_le : D.arcCountBetween S5 S5ᶜ + D.arcCountBetween S5ᶜ S5 ≤ 2 := by
    rw [← sum_totalDegree_sub_induce_eq_arcCountBetween D S5]
    have hterm : ∀ v : (S5 : Set V), D.totalDegree v.1 - (D.induce (S5 : Set V)).totalDegree v ≤
        if v.1 = z' ∨ v.1 = z'' then 1 else 0 := fun v ↦ by
      obtain ⟨k, rfl⟩ := ψ5.surjective v
      have hψk : (ψ5 k).1 = g5 k :=
        H2_iso_of_finset_apply_val _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k
      have hdeg_ind : (D.induce (S5 : Set V)).totalDegree (ψ5 k) = H2.totalDegree k :=
        ψ5.totalDegree_eq k
      have hD_le := hmin.totalDegree_le (ψ5 k).1
      rw [hdeg_ind, H2_totalDegree k, hψk]
      rw [hψk] at hD_le
      fin_cases k <;> dsimp only [g5] at hD_le ⊢
      · rw [hy_deg]; simp
      · rw [hx_deg]; simp
      · rw [hz_deg]; simp
      · simp; omega
      · simp; omega
    have hsum_le : ∑ v : (S5 : Set V), (D.totalDegree v.1 - (D.induce (S5 : Set V)).totalDegree v) ≤
        ∑ v : (S5 : Set V), (if v.1 = z' ∨ v.1 = z'' then 1 else 0) :=
      Finset.sum_le_sum fun v _ ↦ hterm v
    have hrhs : (∑ v : (S5 : Set V), (if v.1 = z' ∨ v.1 = z'' then (1 : ℕ) else 0)) = 2 := by
      have hcoe : (∑ v : (S5 : Set V), (if v.1 = z' ∨ v.1 = z'' then (1 : ℕ) else 0)) =
          ∑ v ∈ S5, (if v = z' ∨ v = z'' then (1 : ℕ) else 0) :=
        Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hcoe]
      dsimp only [S5]
      rw [Finset.sum_insert (by simp [hy_ne, hyz, hy1, hy2]),
        Finset.sum_insert (by simp [hz_ne.symm, hx1, hx2]),
        Finset.sum_insert (by simp [hz_u1, hz_u2]),
        Finset.sum_insert (by simp [hz12]), Finset.sum_singleton]
      simp [hy1, hy2, hx1, hx2, hz_u1, hz_u2, hz12]
    omega
  omega

private lemma subclaimE2_case2 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y z : V}
    (hz_ne : z ≠ x) (hyz : y ≠ z) (hz_deg : D.totalDegree z = 4)
    (hxz : D.Adj x z) (hzy : D.Adj z y)
    [Fintype (({x, z} : Set V)ᶜ : Set V)]
    (hDxz_inH : InClassH (D.induce (({x, z} : Set V)ᶜ : Set V)))
    (hz_syx : z ∈ (({y, x} : Set V)ᶜ : Set V))
    (hy_sxz : y ∈ (({x, z} : Set V)ᶜ : Set V))
    (hy_deg_Dxz : (D.induce (({x, z} : Set V)ᶜ : Set V)).totalDegree ⟨y, hy_sxz⟩ = 2)
    (φ2 : ((D.induce (({y, x} : Set V)ᶜ : Set V)).induce
      ((D.induce (({y, x} : Set V)ᶜ : Set V)).toSCC ⟨z, hz_syx⟩).carrier).Iso H2) :
    False := by
  classical
  let Syx : Set V := ({y, x} : Set V)ᶜ
  let Sxz : Set V := ({x, z} : Set V)ᶜ
  let Dyx := D.induce Syx
  let Dxz := D.induce Sxz
  have hz_deg_Dyx : Dyx.totalDegree ⟨z, hz_syx⟩ = 2 :=
    totalDegree_compl_pair_eq_two hmin.isOriented hyz hz_ne.symm hz_deg hxz hzy
  let C : Dyx.SCC := Dyx.toSCC ⟨z, hz_syx⟩
  have hzC : (⟨z, hz_syx⟩ : Syx) ∈ C.carrier := rfl
  have hC_deg_le : (Dyx.induce C.carrier).totalDegree ⟨⟨z, hz_syx⟩, hzC⟩ ≤ 2 :=
    hz_deg_Dyx ▸ Dyx.totalDegree_induce_le C.carrier ⟨⟨z, hz_syx⟩, hzC⟩
  have hz_phi2 : φ2 ⟨⟨z, hz_syx⟩, hzC⟩ = 1 := by
    refine (H2_totalDegree_eq_two_iff _).mp ?_
    have hge : 2 ≤ H2.totalDegree (φ2 ⟨⟨z, hz_syx⟩, hzC⟩) := by
      have ho := H2_outDegree_pos (φ2 ⟨⟨z, hz_syx⟩, hzC⟩)
      have hi := H2_inDegree_pos (φ2 ⟨⟨z, hz_syx⟩, hzC⟩)
      rw [Digraph.totalDegree_def]; omega
    have hle : H2.totalDegree (φ2 ⟨⟨z, hz_syx⟩, hzC⟩) ≤ 2 := by
      rw [φ2.totalDegree_eq]; convert hC_deg_le
    omega
  let uz'' : C.carrier := φ2.symm 0
  let uz' : C.carrier := φ2.symm 2
  let ua : C.carrier := φ2.symm 3
  let ub : C.carrier := φ2.symm 4
  let z'' : V := uz''.1.1
  let z' : V := uz'.1.1
  let a : V := ua.1.1
  let b : V := ub.1.1
  have hnot_y_adj : ∀ (u : C.carrier), (Dyx.induce C.carrier).totalDegree u = 4 →
      ¬ D.Adj y u.1.1 ∧ ¬ D.Adj u.1.1 y := fun u hC_deg4 ↦ by
    have hDyx_deg4 : 4 ≤ Dyx.totalDegree u.1 :=
      hC_deg4 ▸ Dyx.totalDegree_induce_le C.carrier u
    have hsplit : ∀ (hy_adj : D.Adj y u.1.1 ∨ D.Adj u.1.1 y), False := fun hy_adj ↦ by
      rcases hy_adj with hyu | huy
      · have hin_lt : Dyx.inDegree u.1 + 1 ≤ D.inDegree u.1.1 := by
          have hin_sub : Subtype.val '' (Dyx.inNeighborSet u.1) ⊆
              D.inNeighborSet u.1.1 \ {y} := by
            rintro _ ⟨w, hw, rfl⟩
            exact ⟨(Digraph.induce_adj (D := D) (S := Syx)).mp hw, fun h ↦ w.2 (.inl h)⟩
          have hcard1 : Dyx.inDegree u.1 ≤ (D.inNeighborSet u.1.1 \ {y}).ncard := by
            rw [Digraph.inDegree_eq_ncard,
              ← Set.ncard_image_of_injective _ Subtype.val_injective]
            exact Set.ncard_le_ncard hin_sub (Set.toFinite _)
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hyu) (Set.toFinite _),
            Set.ncard_singleton, ← Digraph.inDegree_eq_ncard] at hcard1
          have hpos : 1 ≤ D.inDegree u.1.1 := by
            rw [Digraph.inDegree_eq_ncard, ← Set.ncard_singleton y]
            exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hyu) (Set.toFinite _)
          omega
        have hout_le : Dyx.outDegree u.1 ≤ D.outDegree u.1.1 := by
          rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
            ← Set.ncard_image_of_injective (Dyx.outNeighborSet u.1) Subtype.val_injective]
          exact Set.ncard_le_ncard
            (by rintro _ ⟨w, hw, rfl⟩; exact (Digraph.induce_adj (D := D) (S := Syx)).mp hw)
            (Set.toFinite _)
        have := hmin.totalDegree_le u.1.1
        rw [Digraph.totalDegree_def] at this hDyx_deg4; omega
      · have hout_lt : Dyx.outDegree u.1 + 1 ≤ D.outDegree u.1.1 := by
          have hout_sub : Subtype.val '' (Dyx.outNeighborSet u.1) ⊆
              D.outNeighborSet u.1.1 \ {y} := by
            rintro _ ⟨w, hw, rfl⟩
            exact ⟨(Digraph.induce_adj (D := D) (S := Syx)).mp hw, fun h ↦ w.2 (.inl h)⟩
          have hcard1 : Dyx.outDegree u.1 ≤ (D.outNeighborSet u.1.1 \ {y}).ncard := by
            rw [Digraph.outDegree_eq_ncard,
              ← Set.ncard_image_of_injective _ Subtype.val_injective]
            exact Set.ncard_le_ncard hout_sub (Set.toFinite _)
          rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr huy) (Set.toFinite _),
            Set.ncard_singleton, ← Digraph.outDegree_eq_ncard] at hcard1
          have hpos : 1 ≤ D.outDegree u.1.1 := by
            rw [Digraph.outDegree_eq_ncard, ← Set.ncard_singleton y]
            exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr huy) (Set.toFinite _)
          omega
        have hin_le : Dyx.inDegree u.1 ≤ D.inDegree u.1.1 := by
          rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
            ← Set.ncard_image_of_injective (Dyx.inNeighborSet u.1) Subtype.val_injective]
          exact Set.ncard_le_ncard
            (by rintro _ ⟨w, hw, rfl⟩; exact (Digraph.induce_adj (D := D) (S := Syx)).mp hw)
            (Set.toFinite _)
        have := hmin.totalDegree_le u.1.1
        rw [Digraph.totalDegree_def] at this hDyx_deg4; omega
    exact ⟨fun h ↦ hsplit (.inl h), fun h ↦ hsplit (.inr h)⟩
  have hnot_y_adj_z'' : ¬ D.Adj y z'' ∧ ¬ D.Adj z'' y :=
    hnot_y_adj uz'' (by rw [← φ2.totalDegree_eq]; simp [uz'', H2_totalDegree])
  have hnot_y_adj_z' : ¬ D.Adj y z' ∧ ¬ D.Adj z' y :=
    hnot_y_adj uz' (by rw [← φ2.totalDegree_eq]; simp [uz', H2_totalDegree])
  have hne_z_fn : ∀ {k : Fin 5} (hk : k ≠ 1), (φ2.symm k).1.1 ≠ z := fun hk h ↦
    hk (by
      have heq : φ2.symm _ = ⟨⟨z, hz_syx⟩, hzC⟩ := Subtype.ext (Subtype.ext h)
      simpa [hz_phi2] using congrArg φ2 heq)
  have hz''_sxz : z'' ∈ Sxz := fun h ↦ h.elim (fun h1 ↦ uz''.1.2 (.inr h1)) (hne_z_fn (by decide))
  have hz'_sxz : z' ∈ Sxz := fun h ↦ h.elim (fun h1 ↦ uz'.1.2 (.inr h1)) (hne_z_fn (by decide))
  have ha_sxz : a ∈ Sxz := fun h ↦ h.elim (fun h1 ↦ ua.1.2 (.inr h1)) (hne_z_fn (by decide))
  have hb_sxz : b ∈ Sxz := fun h ↦ h.elim (fun h1 ↦ ub.1.2 (.inr h1)) (hne_z_fn (by decide))
  have hDz'z'' : D.Adj z' z'' :=
    have hC : (Dyx.induce C.carrier).Adj uz' uz'' := φ2.symm.map_rel_iff.mpr H2_adj_20
    (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hDz''a : D.Adj z'' a :=
    have hC : (Dyx.induce C.carrier).Adj uz'' ua := φ2.symm.map_rel_iff.mpr H2_adj_03
    (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hDab : D.Adj a b :=
    have hC : (Dyx.induce C.carrier).Adj ua ub := φ2.symm.map_rel_iff.mpr H2_adj_34
    (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hDbz' : D.Adj b z' :=
    have hC : (Dyx.induce C.carrier).Adj ub uz' := φ2.symm.map_rel_iff.mpr H2_adj_42
    (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  have hDbz'' : D.Adj b z'' :=
    have hC : (Dyx.induce C.carrier).Adj ub uz'' := φ2.symm.map_rel_iff.mpr H2_adj_40
    (Digraph.induce_adj (D := D) (S := Syx)).mp
      ((Digraph.induce_adj (D := Dyx) (S := C.carrier)).mp hC)
  let Cstar : Dxz.SCC := Dxz.toSCC ⟨z'', hz''_sxz⟩
  have hz''Cstar : (⟨z'', hz''_sxz⟩ : Sxz) ∈ Cstar.carrier := rfl
  have h_z'z'' : Dxz.Adj ⟨z', hz'_sxz⟩ ⟨z'', hz''_sxz⟩ := Digraph.induce_adj.mpr hDz'z''
  have h_z''a : Dxz.Adj ⟨z'', hz''_sxz⟩ ⟨a, ha_sxz⟩ := Digraph.induce_adj.mpr hDz''a
  have h_ab : Dxz.Adj ⟨a, ha_sxz⟩ ⟨b, hb_sxz⟩ := Digraph.induce_adj.mpr hDab
  have h_bz' : Dxz.Adj ⟨b, hb_sxz⟩ ⟨z', hz'_sxz⟩ := Digraph.induce_adj.mpr hDbz'
  have hz'_Cstar : ⟨z', hz'_sxz⟩ ∈ Cstar.carrier := Digraph.toSCC_eq_iff.mpr
    ⟨ReflTransGen.single h_z'z'', ((ReflTransGen.single h_z''a).tail h_ab).tail h_bz'⟩
  have ha_Cstar : ⟨a, ha_sxz⟩ ∈ Cstar.carrier := Digraph.toSCC_eq_iff.mpr
    ⟨((ReflTransGen.single h_ab).tail h_bz').tail h_z'z'', ReflTransGen.single h_z''a⟩
  have hb_Cstar : ⟨b, hb_sxz⟩ ∈ Cstar.carrier := Digraph.toSCC_eq_iff.mpr
    ⟨(ReflTransGen.single h_bz').tail h_z'z'', (ReflTransGen.single h_z''a).tail h_ab⟩
  have hsub4 : ({⟨z'', hz''_sxz⟩, ⟨z', hz'_sxz⟩, ⟨a, ha_sxz⟩, ⟨b, hb_sxz⟩} :
      Set Sxz) ⊆ Cstar.carrier := by
    rintro w (rfl | rfl | rfl | rfl)
    exacts [hz''Cstar, hz'_Cstar, ha_Cstar, hb_Cstar]
  have hdistinct : ({⟨z'', hz''_sxz⟩, ⟨z', hz'_sxz⟩, ⟨a, ha_sxz⟩, ⟨b, hb_sxz⟩} :
      Finset Sxz).card = 4 := by
    have hne_φ : ∀ {i j : Fin 5}, i ≠ j → (φ2.symm i).1.1 ≠ (φ2.symm j).1.1 := fun hij h ↦
      hij (φ2.symm.injective (Subtype.ext (Subtype.ext h)))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Subtype.ext_iff]
      exact hne_φ (by decide : (3 : Fin 5) ≠ 4)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]
      exact ⟨hne_φ (by decide : (2 : Fin 5) ≠ 3), hne_φ (by decide : (2 : Fin 5) ≠ 4)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]
      exact ⟨hne_φ (by decide : (0 : Fin 5) ≠ 2), hne_φ (by decide : (0 : Fin 5) ≠ 3),
        hne_φ (by decide : (0 : Fin 5) ≠ 4)⟩
  have h4_le_card : 4 ≤ Nat.card Cstar.carrier := by
    have : Fintype Cstar.carrier := Fintype.ofFinite _
    rw [Nat.card_coe_set_eq, ← hdistinct, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (by simpa using hsub4) (Set.toFinite _)
  have hCstar_not_H1 : IsEmpty ((Dxz.induce Cstar.carrier).Iso H1) := ⟨fun ψ1 ↦ by
    have h3 := Nat.card_congr ψ1.toEquiv
    rw [Nat.card_fin] at h3; omega⟩
  have hy_Cstar : ⟨y, hy_sxz⟩ ∈ Cstar.carrier := by
    by_contra hny
    have hall_syx : ∀ w : Cstar.carrier, w.1.1 ∈ Syx := fun w h ↦
      h.elim (fun h1 ↦ hny ((Subtype.ext h1 : w.1 = ⟨y, hy_sxz⟩) ▸ w.2))
        (fun h2 ↦ w.1.2 (.inl h2))
    have hall_C : ∀ w : Cstar.carrier, ⟨w.1.1, hall_syx w⟩ ∈ C.carrier := fun w ↦ by
      have hsc := Digraph.isStronglyConnected_induce_scc Cstar
      have lift_rtg : ∀ {p q : Cstar.carrier},
          ReflTransGen (Dxz.induce Cstar.carrier).Adj p q →
          ReflTransGen Dyx.Adj ⟨p.1.1, hall_syx p⟩ ⟨q.1.1, hall_syx q⟩ := by
        intro p q hpq; induction hpq with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail (Digraph.induce_adj.mpr
            ((Digraph.induce_adj (D := D) (S := Sxz)).mp
              ((Digraph.induce_adj (D := Dxz) (S := Cstar.carrier)).mp h)))
      have hp1 := lift_rtg (hsc ⟨⟨z'', hz''_sxz⟩, hz''Cstar⟩ w)
      have hp2 := lift_rtg (hsc w ⟨⟨z'', hz''_sxz⟩, hz''Cstar⟩)
      exact (Digraph.toSCC_eq_iff.mpr ⟨hp2, hp1⟩).trans uz''.2
    let f : Cstar.carrier → (({⟨⟨z, hz_syx⟩, hzC⟩} : Set C.carrier)ᶜ : Set C.carrier) :=
      fun w ↦ ⟨⟨⟨w.1.1, hall_syx w⟩, hall_C w⟩, fun h ↦ w.1.2 (.inr (congrArg
        (fun q : C.carrier ↦ q.1.1) h))⟩
    have hf_inj : Injective f := fun w₁ w₂ h ↦ Subtype.ext (Subtype.ext
      (congrArg (fun q : (({⟨⟨z, hz_syx⟩, hzC⟩} : Set C.carrier)ᶜ : Set C.carrier) ↦ q.1.1.1)
        h))
    have : Fintype Cstar.carrier := Fintype.ofFinite _
    have : Fintype C.carrier := Fintype.ofFinite _
    have hcard_Cstar : Nat.card Cstar.carrier = 5 := by
      rcases hDxz_inH.scc_iso Cstar with h1 | h2' | h3'
      · exact (hCstar_not_H1.false h1.some).elim
      · obtain ⟨ψ2⟩ := h2'; rw [Nat.card_congr ψ2.toEquiv, Nat.card_fin]
      · obtain ⟨ψ3⟩ := h3'; rw [Nat.card_congr ψ3.toEquiv, Nat.card_fin]
    have hcard_C : Nat.card C.carrier = 5 := by rw [Nat.card_congr φ2.toEquiv, Nat.card_fin]
    have hle_diff := Nat.card_le_card_of_injective f hf_inj
    have hdiff_eq : Nat.card (({⟨⟨z, hz_syx⟩, hzC⟩} : Set C.carrier)ᶜ : Set C.carrier) + 1 =
        Nat.card C.carrier := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
      omega
    omega
  have hCstar_deg_le : (Dxz.induce Cstar.carrier).totalDegree ⟨⟨y, hy_sxz⟩, hy_Cstar⟩ ≤ 2 :=
    hy_deg_Dxz ▸ Dxz.totalDegree_induce_le Cstar.carrier ⟨⟨y, hy_sxz⟩, hy_Cstar⟩
  have hCstar_not_H3 : IsEmpty ((Dxz.induce Cstar.carrier).Iso H3) := ⟨fun ψ3 ↦ by
    have h1 : H3.totalDegree (ψ3 ⟨⟨y, hy_sxz⟩, hy_Cstar⟩) ≤ 2 := by
      rw [ψ3.totalDegree_eq]; exact hCstar_deg_le
    have h2 := H3_three_le_totalDegree (ψ3 ⟨⟨y, hy_sxz⟩, hy_Cstar⟩)
    omega⟩
  have hCstar_iso_H2 : Nonempty ((Dxz.induce Cstar.carrier).Iso H2) := by
    rcases hDxz_inH.scc_iso Cstar with h1 | h2' | h3'
    · exact (hCstar_not_H1.false h1.some).elim
    · exact h2'
    · exact (hCstar_not_H3.false h3'.some).elim
  obtain ⟨ψ⟩ := hCstar_iso_H2
  have hy_psi : ψ ⟨⟨y, hy_sxz⟩, hy_Cstar⟩ = 1 := by
    refine (H2_totalDegree_eq_two_iff _).mp ?_
    have hge : 2 ≤ H2.totalDegree (ψ ⟨⟨y, hy_sxz⟩, hy_Cstar⟩) := by
      have ho := H2_outDegree_pos (ψ ⟨⟨y, hy_sxz⟩, hy_Cstar⟩)
      have hi := H2_inDegree_pos (ψ ⟨⟨y, hy_sxz⟩, hy_Cstar⟩)
      rw [Digraph.totalDegree_def]; omega
    have hle : H2.totalDegree (ψ ⟨⟨y, hy_sxz⟩, hy_Cstar⟩) ≤ 2 := by
      rw [ψ.totalDegree_eq]; convert hCstar_deg_le
    omega
  let v0 : Cstar.carrier := ψ.symm 0
  let v2 : Cstar.carrier := ψ.symm 2
  let v4 : Cstar.carrier := ψ.symm 4
  have hv1 : ψ.symm 1 = ⟨⟨y, hy_sxz⟩, hy_Cstar⟩ := by
    rw [← hy_psi]; exact ψ.symm_apply_apply _
  have hDy_v0 : D.Adj v0.1.1 y := by
    have hC : (Dxz.induce Cstar.carrier).Adj v0 (ψ.symm 1) := ψ.symm.map_rel_iff.mpr H2_adj_01
    rw [hv1] at hC
    exact (Digraph.induce_adj (D := D) (S := Sxz)).mp
      ((Digraph.induce_adj (D := Dxz) (S := Cstar.carrier)).mp hC)
  have hDy_v2 : D.Adj y v2.1.1 := by
    have hC : (Dxz.induce Cstar.carrier).Adj (ψ.symm 1) v2 := ψ.symm.map_rel_iff.mpr H2_adj_12
    rw [hv1] at hC
    exact (Digraph.induce_adj (D := D) (S := Sxz)).mp
      ((Digraph.induce_adj (D := Dxz) (S := Cstar.carrier)).mp hC)
  have hv4_v0 : D.Adj v4.1.1 v0.1.1 :=
    have hC : (Dxz.induce Cstar.carrier).Adj v4 v0 := ψ.symm.map_rel_iff.mpr H2_adj_40
    (Digraph.induce_adj (D := D) (S := Sxz)).mp
      ((Digraph.induce_adj (D := Dxz) (S := Cstar.carrier)).mp hC)
  have hv4_v2 : D.Adj v4.1.1 v2.1.1 :=
    have hC : (Dxz.induce Cstar.carrier).Adj v4 v2 := ψ.symm.map_rel_iff.mpr H2_adj_42
    (Digraph.induce_adj (D := D) (S := Sxz)).mp
      ((Digraph.induce_adj (D := Dxz) (S := Cstar.carrier)).mp hC)
  let kz'' := ψ ⟨⟨z'', hz''_sxz⟩, hz''Cstar⟩
  let kz' := ψ ⟨⟨z', hz'_sxz⟩, hz'_Cstar⟩
  have hkz''_34 : kz'' = 3 ∨ kz'' = 4 := fin5_eq_34
    (fun h ↦ hnot_y_adj_z''.2 (by
      have heq : z'' = v0.1.1 := congrArg (fun q : Cstar.carrier ↦ q.1.1)
        (ψ.injective (h.trans (ψ.apply_symm_apply 0).symm))
      rw [heq]; exact hDy_v0))
    (fun h ↦ uz''.1.2 (.inl (congrArg
      (fun q : Cstar.carrier ↦ q.1.1) (ψ.injective (h.trans hy_psi.symm)))))
    (fun h ↦ hnot_y_adj_z''.1 (by
      have heq : z'' = v2.1.1 := congrArg (fun q : Cstar.carrier ↦ q.1.1)
        (ψ.injective (h.trans (ψ.apply_symm_apply 2).symm))
      rw [heq]; exact hDy_v2))
  have hkz'_34 : kz' = 3 ∨ kz' = 4 := fin5_eq_34
    (fun h ↦ hnot_y_adj_z'.2 (by
      have heq : z' = v0.1.1 := congrArg (fun q : Cstar.carrier ↦ q.1.1)
        (ψ.injective (h.trans (ψ.apply_symm_apply 0).symm))
      rw [heq]; exact hDy_v0))
    (fun h ↦ uz'.1.2 (.inl (congrArg
      (fun q : Cstar.carrier ↦ q.1.1) (ψ.injective (h.trans hy_psi.symm)))))
    (fun h ↦ hnot_y_adj_z'.1 (by
      have heq : z' = v2.1.1 := congrArg (fun q : Cstar.carrier ↦ q.1.1)
        (ψ.injective (h.trans (ψ.apply_symm_apply 2).symm))
      rw [heq]; exact hDy_v2))
  have hkz_ne : kz'' ≠ kz' := fun h ↦ by
    have heq : (⟨⟨z'', hz''_sxz⟩, hz''Cstar⟩ : Cstar.carrier) = ⟨⟨z', hz'_sxz⟩, hz'_Cstar⟩ :=
      ψ.injective h
    have heq' : uz'' = uz' := Subtype.ext (Subtype.ext (congrArg
      (fun q : Cstar.carrier ↦ q.1.1) heq))
    exact (by decide : (0 : Fin 5) ≠ 2) (by simpa [uz'', uz'] using congrArg φ2 heq')
  let kb := ψ ⟨⟨b, hb_sxz⟩, hb_Cstar⟩
  have hkb_02 : kb = 0 ∨ kb = 2 := by
    have hne1 : kb ≠ 1 := fun h ↦ ub.1.2 (.inl (congrArg
      (fun q : Cstar.carrier ↦ q.1.1) (ψ.injective (h.trans hy_psi.symm))))
    have hne_z'' : kb ≠ kz'' := fun h ↦ by
      have heq : ub = uz'' := Subtype.ext (Subtype.ext (congrArg
        (fun q : Cstar.carrier ↦ q.1.1) (ψ.injective h)))
      exact (by decide : (4 : Fin 5) ≠ 0) (by simpa [ub, uz''] using congrArg φ2 heq)
    have hne_z' : kb ≠ kz' := fun h ↦ by
      have heq : ub = uz' := Subtype.ext (Subtype.ext (congrArg
        (fun q : Cstar.carrier ↦ q.1.1) (ψ.injective h)))
      exact (by decide : (4 : Fin 5) ≠ 2) (by simpa [ub, uz'] using congrArg φ2 heq)
    rcases hkz''_34 with h1 | h1 <;> rcases hkz'_34 with h2 | h2
    · exact (hkz_ne (h1.trans h2.symm)).elim
    · exact fin5_eq_02 hne1 (h1 ▸ hne_z'') (h2 ▸ hne_z')
    · exact fin5_eq_02 hne1 (h2 ▸ hne_z') (h1 ▸ hne_z'')
    · exact (hkz_ne (h1.trans h2.symm)).elim
  have hv4_or : v4.1.1 = z'' ∨ v4.1.1 = z' := by
    rcases hkz''_34 with h1 | h1 <;> rcases hkz'_34 with h2 | h2
    · exact (hkz_ne (h1.trans h2.symm)).elim
    · right
      have heq : (⟨⟨z', hz'_sxz⟩, hz'_Cstar⟩ : Cstar.carrier) = v4 :=
        ψ.injective (h2.trans (ψ.apply_symm_apply 4).symm)
      exact congrArg (fun q : Cstar.carrier ↦ q.1.1) heq.symm
    · left
      have heq : (⟨⟨z'', hz''_sxz⟩, hz''Cstar⟩ : Cstar.carrier) = v4 :=
        ψ.injective (h1.trans (ψ.apply_symm_apply 4).symm)
      exact congrArg (fun q : Cstar.carrier ↦ q.1.1) heq.symm
    · exact (hkz_ne (h1.trans h2.symm)).elim
  have hv4_b : D.Adj v4.1.1 b := by
    rcases hkb_02 with h0 | h2
    · have heq : b = v0.1.1 := congrArg (fun q : Cstar.carrier ↦ q.1.1)
        (ψ.injective (h0.trans (ψ.apply_symm_apply 0).symm))
      rw [heq]; exact hv4_v0
    · have heq : b = v2.1.1 := congrArg (fun q : Cstar.carrier ↦ q.1.1)
        (ψ.injective (h2.trans (ψ.apply_symm_apply 2).symm))
      rw [heq]; exact hv4_v2
  rcases hv4_or with h | h
  · exact hmin.isOriented.not_adj_symm hDbz'' (h ▸ hv4_b)
  · exact hmin.isOriented.not_adj_symm hDbz' (h ▸ hv4_b)

/-- **Subclaim E.2**: if `x` has `d^+(x) = d^-(x) = 1` with `N^-(x) = {y}` and `N^+(x) = {z}`, then
not both `y` and `z` satisfy `d^+ = 2` and `d^- = 2`. -/
theorem subclaimE2_not_two_regular_nbrs {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y z : V} (hout : D.outDegree x = 1)
    (hin : D.inDegree x = 1) (hyx : D.Adj y x) (hxz : D.Adj x z) :
    ¬ (D.outDegree y = 2 ∧ D.inDegree y = 2 ∧ D.outDegree z = 2 ∧ D.inDegree z = 2) := by
  classical
  rintro ⟨hy_out, hy_in, hz_out, hz_in⟩
  have hzy : D.Adj z y := subclaimE1_adj hmin hout hin hyx hxz
  have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
  have hz_ne : z ≠ x := (hmin.isLoopless.ne_of_adj hxz).symm
  have hyz : y ≠ z := fun h ↦ hmin.isOriented.not_adj_symm hyx (h ▸ hxz)
  have hx_deg : D.totalDegree x = 2 := by rw [Digraph.totalDegree_def, hout, hin]
  have hy_deg : D.totalDegree y = 4 := by rw [Digraph.totalDegree_def, hy_out, hy_in]
  have hz_deg : D.totalDegree z = 4 := by rw [Digraph.totalDegree_def, hz_out, hz_in]
  let Syx : Set V := ({y, x} : Set V)ᶜ
  let Sxz : Set V := ({x, z} : Set V)ᶜ
  let Dyx := D.induce Syx
  let Dxz := D.induce Sxz
  have hDyx_inH : InClassH Dyx := subclaimE2_induce_compl_yx hmin hx_deg hin hyx hy_deg
  have hDxz_inH : InClassH Dxz := by
    have hrev := subclaimE2_induce_compl_yx hmin.reverse (x := x) (y := z)
      (by simpa [Digraph.totalDegree_reverse] using hx_deg)
      (by simpa [Digraph.inDegree_reverse] using hout)
      hxz (by simpa [Digraph.totalDegree_reverse] using hz_deg)
    rw [← Digraph.reverse_induce, inClassH_reverse_iff] at hrev
    exact hrev.iso (isoInduceOfEq D (by ext w; simp [Sxz, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_comm]))
  have hz_syx : z ∈ Syx := fun h ↦ h.elim hyz.symm hz_ne
  have hy_sxz : y ∈ Sxz := fun h ↦ h.elim hy_ne hyz
  have hz_deg_Dyx : Dyx.totalDegree ⟨z, hz_syx⟩ = 2 :=
    totalDegree_compl_pair_eq_two hmin.isOriented hyz hz_ne.symm hz_deg hxz hzy
  have hy_deg_Dxz : Dxz.totalDegree ⟨y, hy_sxz⟩ = 2 :=
    totalDegree_compl_pair_eq_two hmin.isOriented hy_ne.symm hyz.symm hy_deg hzy hyx
  let C : Dyx.SCC := Dyx.toSCC ⟨z, hz_syx⟩
  have hzC : (⟨z, hz_syx⟩ : Syx) ∈ C.carrier := rfl
  have hC_deg_le : (Dyx.induce C.carrier).totalDegree ⟨⟨z, hz_syx⟩, hzC⟩ ≤ 2 :=
    hz_deg_Dyx ▸ Dyx.totalDegree_induce_le C.carrier ⟨⟨z, hz_syx⟩, hzC⟩
  rcases hDyx_inH.scc_iso C with ⟨⟨φ1⟩⟩ | ⟨⟨φ2⟩⟩ | ⟨⟨φ3⟩⟩
  · exact subclaimE2_case1 hmin hout hin hyx hxz hzy hy_ne hz_ne hyz hx_deg hy_deg hz_deg
      hDxz_inH hz_syx hy_sxz hy_deg_Dxz φ1
  · exact subclaimE2_case2 hmin hz_ne hyz hz_deg hxz hzy
      hDxz_inH hz_syx hy_sxz hy_deg_Dxz φ2
  · have h1 : H3.totalDegree (φ3 ⟨⟨z, hz_syx⟩, hzC⟩) ≤ 2 := by
      rw [φ3.totalDegree_eq]; exact hC_deg_le
    have h2 := H3_three_le_totalDegree (φ3 ⟨⟨z, hz_syx⟩, hzC⟩)
    omega

private lemma claimE_aux_not_two_reg_y {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y z : V} (hx_out : D.outDegree x = 1)
    (hx_in : D.inDegree x = 1) (hyx : D.Adj y x) (hxz : D.Adj x z) (hzy : D.Adj z y)
    (hy_not : ¬ (D.outDegree y = 2 ∧ D.inDegree y = 2)) : False := by
  classical
  have hy_ne : y ≠ x := hmin.isLoopless.ne_of_adj hyx
  have hz_ne : z ≠ x := (hmin.isLoopless.ne_of_adj hxz).symm
  have hyz : y ≠ z := fun h ↦ hmin.isOriented.not_adj_symm hyx (h ▸ hxz)
  have hy_out_pos := claimD_one_le_outDegree hmin y
  have hy_in_pos := claimD_one_le_inDegree hmin y
  have hy_deg_le := hmin.totalDegree_le y
  rw [Digraph.totalDegree_def] at hy_deg_le
  have hy_one : D.outDegree y = 1 ∨ D.inDegree y = 1 := by omega
  let S : Finset V := {y, x, z}
  let D' := D.induce (S : Set V)ᶜ
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hz_ne.symm]
    simp [hy_ne, hyz]
  have hcard_D' : Fintype.card ((S : Set V)ᶜ : Set V) + 3 = Fintype.card V := by
    have hS_ncard : (S : Set V).ncard = 3 := by rw [Set.ncard_coe_finset, hS_card]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_compl, hS_ncard, Nat.card_eq_fintype_card]
    have := claimB_four_le_card hmin; omega
  have hD'_lt : Fintype.card ((S : Set V)ᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber + 1 := by
    obtain ⟨F', hF', hF'card⟩ := D'.exists_isFeedbackVertexSet_ncard_eq
    let F : Set V := insert z (Subtype.val '' F')
    have hF : D.IsFeedbackVertexSet F := by
      rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
      have hno_x : ∀ a b : (Fᶜ : Set V), (D.induce Fᶜ).Adj a b → a.1 ≠ x := fun a b hab hax ↦ by
        have hxb : D.Adj x b.1 := hax ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hab
        exact b.2 ((unique_out_neighbor_of_eq_one hx_out hxz hxb) ▸ Set.mem_insert z _)
      have hcyc_good : ∀ {w : (Fᶜ : Set V)},
          TransGen (D.induce Fᶜ).Adj w w → w.1 ∈ (S : Set V)ᶜ := by
        intro w hw
        obtain ⟨u, hwu, huw⟩ := TransGen.head'_iff.mp hw
        have huu : TransGen (D.induce Fᶜ).Adj u u := TransGen.tail'_iff.mpr ⟨w, huw, hwu⟩
        obtain ⟨u', huu', _⟩ := TransGen.head'_iff.mp huu
        obtain ⟨p, _, hpw⟩ := TransGen.tail'_iff.mp hw
        have hwx : w.1 ≠ x := hno_x w u hwu
        have hux : u.1 ≠ x := hno_x u u' huu'
        have hwy : w.1 ≠ y := by
          intro hway
          rcases hy_one with ho | hi
          · have hyu : D.Adj y u.1 := hway ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hwu
            exact hux (unique_out_neighbor_of_eq_one ho hyx hyu)
          · have hpy : D.Adj p.1 y := hway ▸ (Digraph.induce_adj (D := D) (S := Fᶜ)).mp hpw
            exact p.2 ((unique_in_neighbor_of_eq_one hi hzy hpy) ▸ Set.mem_insert z _)
        intro hS
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with h1 | h2 | h3
        · exact hwy h1
        · exact hwx h2
        · exact w.2 (h3 ▸ Set.mem_insert z _)
      intro v hvv
      have hlift : ∀ {a b : (Fᶜ : Set V)}, (hab : TransGen (D.induce Fᶜ).Adj a b) →
          ReflTransGen (D.induce Fᶜ).Adj b v → ReflTransGen (D.induce Fᶜ).Adj v a →
          ∀ (ha : a.1 ∈ (S : Set V)ᶜ) (hb : b.1 ∈ (S : Set V)ᶜ),
          TransGen (D'.induce F'ᶜ).Adj
            ⟨⟨a.1, ha⟩, fun h ↦ a.2 (.inr ⟨_, h, rfl⟩)⟩
            ⟨⟨b.1, hb⟩, fun h ↦ b.2 (.inr ⟨_, h, rfl⟩)⟩ := by
        intro a b hab
        induction hab with
        | @single c h =>
          intro _ _ ha hc
          exact .single (Digraph.induce_adj.mpr (Digraph.induce_adj.mpr
            ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp h)))
        | @tail m c hma hmc ih =>
          intro hcv hva ha hc
          have hmv : ReflTransGen (D.induce Fᶜ).Adj m v := hcv.head hmc
          have hmm : TransGen (D.induce Fᶜ).Adj m m := by
            rcases Relation.ReflTransGen.cases_head (hmv.trans hva) with h_eq | ⟨q, hmq, hqa⟩
            · exact h_eq ▸ hma
            · exact TransGen.head'_iff.mpr ⟨q, hmq, hqa.trans hma.to_reflTransGen⟩
          exact (ih hmv hva ha (hcyc_good hmm)).tail (Digraph.induce_adj.mpr
            (Digraph.induce_adj.mpr ((Digraph.induce_adj (D := D) (S := Fᶜ)).mp hmc)))
      exact hF' _ (hlift hvv .refl .refl (hcyc_good hvv) (hcyc_good hvv))
    have hle_ncard : F.ncard ≤ F'.ncard + 1 := by
      refine (Set.ncard_insert_le z (Subtype.val '' F')).trans_eq ?_
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, add_comm]
    rw [← hF'card]
    exact (Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF).trans hle_ncard
  let g3 : Fin 3 → V := fun k ↦ match k with | ⟨0, _⟩ => y | ⟨1, _⟩ => x | ⟨2, _⟩ => z
  have hg3_inj : Injective g3 := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [g3]
  have hg3_mem : ∀ k : Fin 3, g3 k ∈ (S : Set V) := fun k ↦ by fin_cases k <;> simp [g3, S]
  let e3 : Fin 3 → (S : Set V) := fun k ↦ ⟨g3 k, hg3_mem k⟩
  have he3_bij : Bijective e3 := by
    refine ⟨fun a b h ↦ hg3_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ ?_⟩
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let φ1 : H1.Iso (D.induce (S : Set V)) :=
    { toEquiv := Equiv.ofBijective e3 he3_bij
      map_rel_iff' := by
        intro a b
        simp only [Equiv.ofBijective_apply, Digraph.induce_adj, H1_adj, e3]
        fin_cases a <;> fin_cases b <;> dsimp only [g3]
        · exact iff_of_false (hmin.isLoopless _) (by simp)
        · exact iff_of_true hyx (by simp)
        · exact iff_of_false (hmin.isOriented.not_adj_symm hzy) (by simp)
        · exact iff_of_false (hmin.isOriented.not_adj_symm hyx) (by simp)
        · exact iff_of_false (hmin.isLoopless _) (by simp)
        · exact iff_of_true hxz (by simp)
        · exact iff_of_true hzy (by simp)
        · exact iff_of_false (hmin.isOriented.not_adj_symm hxz) (by simp)
        · exact iff_of_false (hmin.isLoopless _) (by simp) }
  have hS_inH : InClassH (D.induce (S : Set V)) := inClassH_H1.iso φ1
  have h3_le_bd := claimC_three_le_boundary_arcs hmin hS_inH
  have h_arc_S : (D.induce (S : Set V)).arcCount = 3 := by
    rw [φ1.arcCount_eq, H1_arcCount]
  have hbd_le4 : D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S ≤ 4 := by
    rw [← sum_totalDegree_sub_induce_eq_arcCountBetween D S]
    have hterm : ∀ v : (S : Set V), D.totalDegree v.1 - (D.induce (S : Set V)).totalDegree v ≤
        if v.1 = x then 0 else 2 := fun v ↦ by
      obtain ⟨k, rfl⟩ := φ1.surjective v
      have hdeg_ind : (D.induce (S : Set V)).totalDegree (φ1 k) = H1.totalDegree k :=
        φ1.totalDegree_eq k
      have hD_le := hmin.totalDegree_le (φ1 k).1
      have hx_deg : D.totalDegree x = 2 := by rw [Digraph.totalDegree_def, hx_out, hx_in]
      rw [hdeg_ind, H1_totalDegree k]
      fin_cases k <;>
        simp only [φ1, RelIso.coe_fn_mk, Equiv.ofBijective_apply, e3, g3] at hD_le ⊢
      · simp [hy_ne]; omega
      · simp [hx_deg]
      · simp [hz_ne]; omega
    have hsum_le : ∑ v : (S : Set V), (D.totalDegree v.1 - (D.induce (S : Set V)).totalDegree v) ≤
        ∑ v : (S : Set V), (if v.1 = x then (0 : ℕ) else 2) := Finset.sum_le_sum fun v _ ↦ hterm v
    have hrhs : (∑ v : (S : Set V), (if v.1 = x then (0 : ℕ) else 2)) = 4 := by
      rw [← φ1.toEquiv.sum_comp]
      have hsum3 : (∑ k : Fin 3, (if (φ1 k).1 = x then (0 : ℕ) else 2)) =
          ∑ k : Fin 3, (if k = 1 then (0 : ℕ) else 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        fin_cases k <;> simp [φ1, e3, g3, hy_ne, hz_ne]
      simp only [RelIso.coe_fn_toEquiv] at hsum3 ⊢
      rw [hsum3]; decide
    omega
  have hh_le : hCount D' ≤ 1 := hCount_induce_compl_le_one_of_boundary_le_five hmin (by omega)
  have harc_split := arcCount_eq_induce_add_boundary D S
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  dsimp only [D'] at hcard_D' hD'_bound hfvs_le hh_le
  omega

/-- **Claim E**: every vertex `x` of a minimal counterexample `D` satisfies
`3 ≤ D.totalDegree x`. -/
theorem claimE_three_le_totalDegree {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (x : V) : 3 ≤ D.totalDegree x := by
  by_contra hlt
  have hout_ge := claimD_one_le_outDegree hmin x
  have hin_ge := claimD_one_le_inDegree hmin x
  have htot := D.totalDegree_def x
  have hout : D.outDegree x = 1 := by omega
  have hin : D.inDegree x = 1 := by omega
  obtain ⟨y, hyx⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < D.inDegree x)
  obtain ⟨z, hxz⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < D.outDegree x)
  have hzy := subclaimE1_adj hmin hout hin hyx hxz
  have hnot := subclaimE2_not_two_regular_nbrs hmin hout hin hyx hxz
  by_cases hy_reg : D.outDegree y = 2 ∧ D.inDegree y = 2
  · have hz_not : ¬ (D.outDegree z = 2 ∧ D.inDegree z = 2) := fun hz_reg ↦ hnot ⟨hy_reg.1,
      hy_reg.2, hz_reg.1, hz_reg.2⟩
    exact claimE_aux_not_two_reg_y hmin.reverse (x := x) (y := z) (z := y)
      (by simpa [Digraph.outDegree_reverse] using hin)
      (by simpa [Digraph.inDegree_reverse] using hout)
      hxz hyx hzy (by simpa [Digraph.outDegree_reverse, Digraph.inDegree_reverse, and_comm]
        using hz_not)
  · exact claimE_aux_not_two_reg_y hmin hout hin hyx hxz hzy hy_reg

end ClaimE

end Papers.arxiv_2512_01676
