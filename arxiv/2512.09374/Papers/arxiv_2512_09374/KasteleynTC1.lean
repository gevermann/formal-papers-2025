module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.KasteleynTC1Phase2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Correctness of `kasteleynOriBlock`

Proves `kasteleynOriBlock_eval`: for every simple genus-zero planar graph `P` with at most `Ecap`
edges, the `O(log Ecap)`-depth threshold circuit `kasteleynOriBlock Ecap` evaluates on any wire
vector encoding `P.rot.faceNext` and edge-presence bits to the exact deterministic BFS
dual-spanning-forest Kasteleyn orientation `kasteleynOriOfForest P (detBfsDualSpanningForest P)`.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph Equiv Equiv.Perm

section KasEval

/-- Phase 4 (`kasS11a`..`kasS11e`): reads out the subtree-parity Kasteleyn orientation
`kasteleynOriOfForest P (detBfsDualSpanningForest P) e` onto output wire `e < E`. -/
private theorem kas_phase4_eval {m Ecap : ℕ} (hEcap : 0 < Ecap) (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (y10 : Fin (kasWidth Ecap) → Bool)
    (heven : ∀ f : Fin (kasD Ecap), ∀ hlt : kasOffEven Ecap + f.val < kasWidth Ecap,
      y10 ⟨kasOffEven Ecap + f.val, hlt⟩ =
        @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          !(faceOrientParity P.rot (fun _ => false) f') = true) (Classical.propDecidable _))
    (hpe : ∀ (f : Fin (kasD Ecap)) (e : Fin Ecap),
      ∀ hlt : kasOffPE Ecap + f.val * Ecap + e.val < kasWidth Ecap,
      y10 ⟨kasOffPE Ecap + f.val * Ecap + e.val, hlt⟩ =
        @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          ∃ he : e.val < P.graph.edges.length,
            (detBfsDualSpanningForest P).parentEdge f' = some ⟨e.val, he⟩)
          (Classical.propDecidable _))
    (hsub : ∀ f g : P.rot.Face,
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; unfold kasD; omega)⟩
      let gi : Fin (kasD Ecap) :=
        ⟨faceIdOf P g, (by have := faceIdOf_lt P g; unfold kasD; omega)⟩
      y10 ⟨kasWimm Ecap + gi.val * kasD Ecap + fi.val, by
        have h1 : gi.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [gi.isLt, fi.isLt]
        have hcube := two_mul_cube_lt_kasWimm Ecap
        have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by
          ring
        have := two_mul_kasWimm_le_kasWidth Ecap; nlinarith only [h1, hcube, h3, this]⟩ =
        @decide ((detBfsDualSpanningForest P).inSubtree f g) (Classical.propDecidable _))
    (e : Fin P.graph.edges.length) :
    let y11a := (kasS11aBlock Ecap).eval y10
    let y11b := (kasS11bBlock Ecap).eval y11a
    let y11c := (kasS11cBlock Ecap).eval y11b
    let y11d := (kasS11dBlock Ecap).eval y11c
    let y11e := (kasS11eBlock Ecap).eval y11d
    y11e ⟨e.val, by
      have : e.val < kasWimm Ecap := lt_of_lt_of_le (lt_of_lt_of_le e.isLt hE)
        (by have := kasCarryEnd_lt_kasWimm Ecap; dsimp only [kasCarryEnd_eq, kasOffPE_eq,
          kasD_eq] at this; omega)
      exact lt_of_lt_of_le this (kasWimm_le_kasWidth Ecap)⟩ =
      kasteleynOriOfForest P (detBfsDualSpanningForest P) e := by
  classical
  let : Fintype P.rot.Face := Fintype.ofFinite P.rot.Face
  intro y11a y11b y11c y11d y11e
  have hne0 : Ecap ≠ 0 := by omega
  have hD : 0 < kasD Ecap := by dsimp only [kasD_eq]; omega
  have hCE : kasCarryEnd Ecap < kasWimm Ecap := kasCarryEnd_lt_kasWimm Ecap
  have hcube : 2 * (kasD Ecap + 1) ^ 3 < kasWimm Ecap := two_mul_cube_lt_kasWimm Ecap
  have hW2 : 2 * kasWimm Ecap ≤ kasWidth Ecap := two_mul_kasWimm_le_kasWidth Ecap
  have hW1 : kasWimm Ecap ≤ kasWidth Ecap := kasWimm_le_kasWidth Ecap
  have hfit11 : Ecap * kasD Ecap * kasD Ecap < kasWimm Ecap ∧
      Ecap * (kasD Ecap + 1) * 2 < kasWimm Ecap := by
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    dsimp only [kasD_eq] at hcube h3 ⊢; constructor <;> nlinarith only [hcube, h3]
  let ef : Fin Ecap := ⟨e.val, lt_of_lt_of_le e.isLt hE⟩
  -- Stage 11a: `subFacePair[e, f, g]`.
  have hy11a : ∀ f g : Fin (kasD Ecap),
      y11a ⟨kasWimm Ecap + ((ef.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
        have h1 : ef.val * kasD Ecap + f.val < Ecap * kasD Ecap := by
          nlinarith only [ef.isLt, f.isLt]
        have : (ef.val * kasD Ecap + f.val) * kasD Ecap + g.val < Ecap * kasD Ecap * kasD Ecap := by
          nlinarith only [h1, g.isLt]
        omega⟩ =
        decide (∃ f' g' : P.rot.Face, faceIdOf P f' = f.val ∧ faceIdOf P g' = g.val ∧
          (detBfsDualSpanningForest P).parentEdge f' = some e ∧
          (detBfsDualSpanningForest P).inSubtree f' g' ∧
          !(faceOrientParity P.rot (fun _ => false) g') = true) := by
    intro f g
    have h1 : ef.val * kasD Ecap + f.val < Ecap * kasD Ecap := by nlinarith only [ef.isLt, f.isLt]
    have h2 : (ef.val * kasD Ecap + f.val) * kasD Ecap + g.val < Ecap * kasD Ecap * kasD Ecap := by
      nlinarith only [h1, g.isLt]
    set rel := (ef.val * kasD Ecap + f.val) * kasD Ecap + g.val
    have hgd : rel % kasD Ecap = g.val := mul_add_mod_right g.isLt
    have hr1 : rel / kasD Ecap = ef.val * kasD Ecap + f.val := mul_add_div_right hD g.isLt
    have hfd : rel / kasD Ecap % kasD Ecap = f.val := by rw [hr1]; exact mul_add_mod_right f.isLt
    have hed : rel / kasD Ecap / kasD Ecap = ef.val := by
      rw [hr1]; exact mul_add_div_right hD f.isLt
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧
        kasWimm Ecap + rel < kasWimm Ecap + Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [y11a, kasS11aBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y10 ⟨kasWimm Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS11aWW_eq, kasS11aTh_eq]
    simp only [and_self, hne0, hrg, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor, hgd, hfd,
      hed]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        (((if src.val = kasOffPE Ecap + f.val * Ecap + ef.val then 1 else 0) +
          (if src.val = kasWimm Ecap + g.val * kasD Ecap + f.val then 1 else 0)) +
          (if src.val = kasOffEven Ecap + g.val then 1 else 0)) * (y10 src).toNat =
        (if src.val = kasOffPE Ecap + f.val * Ecap + ef.val then 1 else 0) * (y10 src).toNat +
        (if src.val = kasWimm Ecap + g.val * kasD Ecap + f.val then 1 else 0) * (y10 src).toNat +
        (if src.val = kasOffEven Ecap + g.val then 1 else 0) * (y10 src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hw1 : kasOffPE Ecap + f.val * Ecap + ef.val < kasWidth Ecap := by
      have : f.val * Ecap + ef.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, ef.isLt]
      dsimp only [kasCarryEnd_eq] at hCE; omega
    have hw2 : kasWimm Ecap + g.val * kasD Ecap + f.val < kasWidth Ecap := by
      have : g.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by nlinarith only [g.isLt, f.isLt]
      have : kasD Ecap * kasD Ecap < kasWimm Ecap := by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
      omega
    have hw3 : kasOffEven Ecap + g.val < kasWidth Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    rw [sum_single_fin y10 _ hw1, sum_single_fin y10 _ hw2, sum_single_fin y10 _ hw3,
      hpe f ef hw1, heven g hw3]
    have hdt : ∀ {p : Prop} {d : Decidable p}, p → @decide p d = true :=
      fun {_ _} h => decide_eq_true h
    have hdf : ∀ {p : Prop} {d : Decidable p}, ¬ p → @decide p d = false :=
      fun {_ _} h => decide_eq_false h
    by_cases h1' : ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
        ∃ he : ef.val < P.graph.edges.length,
          (detBfsDualSpanningForest P).parentEdge f' = some ⟨ef.val, he⟩
    · obtain ⟨f', hf', _, hpe'⟩ := h1'
      by_cases h3' : ∃ g' : P.rot.Face, faceIdOf P g' = g.val ∧
          !(faceOrientParity P.rot (fun _ => false) g') = true
      · obtain ⟨g', hg', hpar'⟩ := h3'
        have hs := hsub f' g'
        have hs_eq : (⟨kasWimm Ecap + g.val * kasD Ecap + f.val, hw2⟩ : Fin (kasWidth Ecap)) =
            ⟨kasWimm Ecap + faceIdOf P g' * kasD Ecap + faceIdOf P f', by
              rw [hg', hf']; exact hw2⟩ := Fin.ext (by dsimp; rw [hg', hf'])
        rw [hs_eq, hs]
        have hex1 : ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
            ∃ he : ef.val < P.graph.edges.length,
              (detBfsDualSpanningForest P).parentEdge f' = some ⟨ef.val, he⟩ :=
          ⟨f', hf', e.isLt, hpe'⟩
        have hex3 : ∃ g' : P.rot.Face, faceIdOf P g' = g.val ∧
            !(faceOrientParity P.rot (fun _ => false) g') = true := ⟨g', hg', hpar'⟩
        rw [hdt hex1, hdt hex3]
        simp only [Bool.toNat_true]
        by_cases hst : (detBfsDualSpanningForest P).inSubtree f' g'
        · have hyes : ∃ f'' g'' : P.rot.Face, faceIdOf P f'' = f.val ∧ faceIdOf P g'' = g.val ∧
              (detBfsDualSpanningForest P).parentEdge f'' = some e ∧
              (detBfsDualSpanningForest P).inSubtree f'' g'' ∧
              !(faceOrientParity P.rot (fun _ => false) g'') = true :=
            ⟨f', g', hf', hg', hpe', hst, hpar'⟩
          rw [hdt hst, hdt hyes]; decide
        · have hno : ¬ ∃ f'' g'' : P.rot.Face, faceIdOf P f'' = f.val ∧ faceIdOf P g'' = g.val ∧
              (detBfsDualSpanningForest P).parentEdge f'' = some e ∧
              (detBfsDualSpanningForest P).inSubtree f'' g'' ∧
              !(faceOrientParity P.rot (fun _ => false) g'') = true := by
            rintro ⟨f'', g'', hf'', hg'', _, hst'', _⟩
            have hfe := faceIdOf_injective P (hf''.trans hf'.symm)
            have hge := faceIdOf_injective P (hg''.trans hg'.symm)
            exact hst (hfe ▸ hge ▸ hst'')
          rw [hdf hst, hdf hno]; decide
      · have hno : ¬ ∃ f'' g'' : P.rot.Face, faceIdOf P f'' = f.val ∧ faceIdOf P g'' = g.val ∧
            (detBfsDualSpanningForest P).parentEdge f'' = some e ∧
            (detBfsDualSpanningForest P).inSubtree f'' g'' ∧
            !(faceOrientParity P.rot (fun _ => false) g'') = true :=
          fun ⟨_, g'', _, hg'', _, _, hpar''⟩ => h3' ⟨g'', hg'', hpar''⟩
        have hex1 : ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
            ∃ he : ef.val < P.graph.edges.length,
              (detBfsDualSpanningForest P).parentEdge f' = some ⟨ef.val, he⟩ :=
          ⟨f', hf', e.isLt, hpe'⟩
        rw [hdt hex1, hdf h3', hdf hno]
        cases y10 ⟨kasWimm Ecap + g.val * kasD Ecap + f.val, hw2⟩ <;> decide
    · have hno : ¬ ∃ f'' g'' : P.rot.Face, faceIdOf P f'' = f.val ∧ faceIdOf P g'' = g.val ∧
          (detBfsDualSpanningForest P).parentEdge f'' = some e ∧
          (detBfsDualSpanningForest P).inSubtree f'' g'' ∧
          !(faceOrientParity P.rot (fun _ => false) g'') = true :=
        fun ⟨f'', _, hf'', _, hpe'', _, _⟩ => h1' ⟨f'', hf'', e.isLt, hpe''⟩
      rw [hdf h1', hdf hno]
      have hle2 : ∀ b₁ b₂ : Bool, decide (3 ≤ false.toNat + b₁.toNat + b₂.toNat) = false :=
        fun b₁ b₂ => by cases b₁ <;> cases b₂ <;> decide
      exact hle2 _ _
  -- Stage 11b: `subFace[e, g]`.
  have hy11b : ∀ g : Fin (kasD Ecap),
      y11b ⟨kasWimm Ecap + ef.val * kasD Ecap + g.val, by
        have : ef.val * kasD Ecap + g.val < Ecap * kasD Ecap := by nlinarith only [ef.isLt, g.isLt]
        have : Ecap * kasD Ecap ≤ Ecap * kasD Ecap * kasD Ecap :=
          Nat.le_mul_of_pos_right _ hD
        omega⟩ =
        decide (∃ g' : P.rot.Face, faceIdOf P g' = g.val ∧
          (∃ f' : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f' = some e ∧
            (detBfsDualSpanningForest P).inSubtree f' g') ∧
          !(faceOrientParity P.rot (fun _ => false) g') = true) := by
    intro g
    have h1 : ef.val * kasD Ecap + g.val < Ecap * kasD Ecap := by nlinarith only [ef.isLt, g.isLt]
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + ef.val * kasD Ecap + g.val ∧
        kasWimm Ecap + ef.val * kasD Ecap + g.val < kasWimm Ecap + Ecap * kasD Ecap := by omega
    have hsub1 : kasWimm Ecap + ef.val * kasD Ecap + g.val - kasWimm Ecap =
        ef.val * kasD Ecap + g.val := by omega
    have hed : (ef.val * kasD Ecap + g.val) / kasD Ecap = ef.val := mul_add_div_right hD g.isLt
    have hgd : (ef.val * kasD Ecap + g.val) % kasD Ecap = g.val := mul_add_mod_right g.isLt
    dsimp only [y11b, kasS11bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS11bWW_eq]
    simp only [and_self, hne0, hrg, hsub1, ↓reduceIte, Bool.false_xor, hed, hgd]
    apply decide_eq_decide.mpr
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if kasWimm Ecap ≤ src.val ∧ src.val < kasWimm Ecap + Ecap * kasD Ecap * kasD Ecap ∧
              (src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = ef.val ∧
              (src.val - kasWimm Ecap) % kasD Ecap = g.val then 1 else 0) *
            (y11a src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : kasWimm Ecap ≤ src.val ∧ src.val < kasWimm Ecap + Ecap * kasD Ecap * kasD Ecap ∧
          (src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = ef.val ∧
          (src.val - kasWimm Ecap) % kasD Ecap = g.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hy11at : y11a src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      let f : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) / kasD Ecap % kasD Ecap, Nat.mod_lt _ hD⟩
      have hlt_s : kasWimm Ecap + ((ef.val * kasD Ecap + f.val) * kasD Ecap +
        g.val) < kasWidth Ecap := by
        have h1' : ef.val * kasD Ecap + f.val < Ecap * kasD Ecap := by
          nlinarith only [ef.isLt, f.isLt]
        have h2' : (ef.val * kasD Ecap + f.val) * kasD Ecap +
          g.val < Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1', g.isLt]
        omega
      have hsrc : src = ⟨kasWimm Ecap + ((ef.val * kasD Ecap + f.val) * kasD Ecap + g.val),
          hlt_s⟩ := by
        apply Fin.ext; dsimp [f]
        have e1 := Nat.div_add_mod (src.val - kasWimm Ecap) (kasD Ecap)
        have e2 := Nat.div_add_mod ((src.val - kasWimm Ecap) / kasD Ecap) (kasD Ecap)
        rw [hc.2.2.1] at e2; rw [hc.2.2.2] at e1
        have hre : src.val - kasWimm Ecap =
            (ef.val * kasD Ecap + (src.val - kasWimm Ecap) / kasD Ecap % kasD Ecap) * kasD Ecap +
              g.val := by
          rw [mul_comm ef.val (kasD Ecap), e2, mul_comm _ (kasD Ecap), e1]
        omega
      rw [hsrc, hy11a f g, decide_eq_true_eq] at hy11at
      obtain ⟨f', g', _, hg', hpe', hst', hpar'⟩ := hy11at
      exact ⟨g', hg', ⟨f', hpe', hst'⟩, hpar'⟩
    · rintro ⟨g', hg', ⟨f', hpe', hst'⟩, hpar'⟩
      let f : Fin (kasD Ecap) :=
        ⟨faceIdOf P f', (by have := faceIdOf_lt P f'; dsimp only [kasD_eq]; omega)⟩
      let w : Fin (kasWidth Ecap) :=
        ⟨kasWimm Ecap + ((ef.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
          have : ef.val * kasD Ecap + f.val < Ecap * kasD Ecap := by
            nlinarith only [ef.isLt, f.isLt]
          have : (ef.val * kasD Ecap + f.val) * kasD Ecap + g.val < Ecap * kasD Ecap * kasD Ecap :=
            by nlinarith only [this, g.isLt]
          omega⟩
      have hterm : 1 ≤ (if kasWimm Ecap ≤ w.val ∧
          w.val < kasWimm Ecap + Ecap * kasD Ecap * kasD Ecap ∧
          (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = ef.val ∧
          (w.val - kasWimm Ecap) % kasD Ecap = g.val then 1 else 0) * (y11a w).toNat := by
        have hsub2 : w.val - kasWimm Ecap = (ef.val * kasD Ecap + f.val) * kasD Ecap + g.val :=
          Nat.add_sub_cancel_left _ _
        have hm1 : (w.val - kasWimm Ecap) % kasD Ecap = g.val := by
          rw [hsub2]; exact mul_add_mod_right g.isLt
        have hd1 : (w.val - kasWimm Ecap) / kasD Ecap = ef.val * kasD Ecap + f.val := by
          rw [hsub2]; exact mul_add_div_right hD g.isLt
        have hd2 : (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = ef.val := by
          rw [hd1]; exact mul_add_div_right hD f.isLt
        have hlt3 : (ef.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            Ecap * kasD Ecap * kasD Ecap := by
          have : ef.val * kasD Ecap + f.val < Ecap * kasD Ecap := by
            nlinarith only [ef.isLt, f.isLt]
          nlinarith only [this, g.isLt]
        have hc : kasWimm Ecap ≤ w.val ∧ w.val < kasWimm Ecap + Ecap * kasD Ecap * kasD Ecap ∧
            (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = ef.val ∧
            (w.val - kasWimm Ecap) % kasD Ecap = g.val :=
          ⟨Nat.le_add_right _ _, by dsimp [w]; omega, hd2, hm1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
        dsimp only [w]; rw [hy11a f g]
        rw [decide_eq_true ⟨f', g', rfl, hg', hpe', hst', hpar'⟩]; decide
      exact one_le_sum_of_mem w hterm
  -- Exact subtree count `subCnt = #{g' : Face | (∃ f', parentEdge f' = some e ∧ inSubtree f' g') ∧
  -- !parity g'}`
  let subCnt : ℕ :=
    (Finset.univ.filter fun g' : P.rot.Face =>
      (∃ f' : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f' = some e ∧
        (detBfsDualSpanningForest P).inSubtree f' g') ∧
      !(faceOrientParity P.rot (fun _ => false) g') = true).card
  have hsubCnt_le : subCnt ≤ kasD Ecap := by
    have hmap : ∀ g' ∈ (Finset.univ.filter fun g' : P.rot.Face =>
        (∃ f' : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f' = some e ∧
          (detBfsDualSpanningForest P).inSubtree f' g') ∧
        !(faceOrientParity P.rot (fun _ => false) g') = true),
        faceIdOf P g' ∈ Finset.range (kasD Ecap) := fun g' _ =>
      Finset.mem_range.mpr ((by have := faceIdOf_lt P g'; dsimp only [kasD_eq]; omega))
    calc subCnt ≤ (Finset.range (kasD Ecap)).card :=
          Finset.card_le_card_of_injOn (faceIdOf P) hmap (fun _ _ _ _ h => faceIdOf_injective P h)
      _ = kasD Ecap := Finset.card_range _
  -- Stages 11c, 11d, 11e: exact count comparison and odd-parity readout!
  have hy11c : ∀ (c : Fin (kasD Ecap + 1)) (side : Fin 2),
      y11c ⟨kasWimm Ecap + ((ef.val * (kasD Ecap + 1) + c.val) * 2 + side.val), by
        have h1 : ef.val * (kasD Ecap + 1) + c.val < Ecap * (kasD Ecap + 1) := by
          nlinarith only [ef.isLt, c.isLt]
        have : (ef.val * (kasD Ecap + 1) + c.val) * 2 + side.val < Ecap * (kasD Ecap + 1) * 2 := by
          nlinarith only [h1, side.isLt]
        omega⟩ = if side.val = 0 then decide (c.val ≤ subCnt) else decide (subCnt ≤ c.val) := by
    intro c side
    have h1 : ef.val * (kasD Ecap + 1) + c.val < Ecap * (kasD Ecap + 1) := by
      nlinarith only [ef.isLt, c.isLt]
    have h2 : (ef.val * (kasD Ecap + 1) + c.val) * 2 + side.val < Ecap * (kasD Ecap + 1) * 2 := by
      nlinarith only [h1, side.isLt]
    set rel := (ef.val * (kasD Ecap + 1) + c.val) * 2 + side.val
    have hsd : rel % 2 = side.val := mul_add_mod_right side.isLt
    have hd1 : rel / 2 = ef.val * (kasD Ecap + 1) + c.val := mul_add_div_right (by omega) side.isLt
    have hcd : rel / 2 % (kasD Ecap + 1) = c.val := by rw [hd1]; exact mul_add_mod_right c.isLt
    have hed : rel / 2 / (kasD Ecap + 1) = ef.val := by
      rw [hd1]; exact mul_add_div_right (Nat.succ_pos _) c.isLt
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧
        kasWimm Ecap + rel < kasWimm Ecap + Ecap * (kasD Ecap + 1) * 2 := by omega
    dsimp only [y11c, kasS11cBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y11b ⟨kasWimm Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS11cWW_eq, kasS11cTh_eq, kasS11cNeg_eq]
    simp only [and_self, hne0, hrg, Nat.add_sub_cancel_left, ↓reduceIte, hsd, hcd, hed]
    have hsum : (∑ src : Fin (kasWidth Ecap),
        (if kasWimm Ecap + ef.val * kasD Ecap ≤ src.val ∧
            src.val < kasWimm Ecap + ef.val * kasD Ecap + kasD Ecap then 1 else 0) *
          (y11b src).toNat) = subCnt := by
      unfold subCnt
      rw [Finset.card_eq_sum_ones]
      symm
      refine Finset.sum_bij_ne_zero
        (fun g' _ _ => ⟨kasWimm Ecap + ef.val * kasD Ecap + faceIdOf P g', by
          have hg_lt : faceIdOf P g' < kasD Ecap :=
            (by have := faceIdOf_lt P g'; dsimp only [kasD_eq]; omega)
          have : ef.val * kasD Ecap + faceIdOf P g' < Ecap * kasD Ecap := by
            nlinarith only [ef.isLt, hg_lt]
          have : Ecap * kasD Ecap ≤ Ecap * kasD Ecap * kasD Ecap := Nat.le_mul_of_pos_right _ hD
          omega⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun g₁ _ _ g₂ _ _ heq => faceIdOf_injective P (by
          have hv := congrArg Fin.val heq; dsimp only at hv; omega))
        (fun src _ hnz => by
          have hc : kasWimm Ecap + ef.val * kasD Ecap ≤ src.val ∧
              src.val < kasWimm Ecap + ef.val * kasD Ecap + kasD Ecap := by
            by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
          have hy11bt : y11b src = true := by
            by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
          let g : Fin (kasD Ecap) := ⟨src.val - (kasWimm Ecap + ef.val * kasD Ecap), by omega⟩
          have hlt_s : kasWimm Ecap + ef.val * kasD Ecap + g.val < kasWidth Ecap := by
            dsimp [g]; omega
          have hsrc : src = ⟨kasWimm Ecap + ef.val * kasD Ecap + g.val, hlt_s⟩ :=
            Fin.ext (by dsimp [g]; omega)
          rw [hsrc, hy11b g, decide_eq_true_eq] at hy11bt
          obtain ⟨g', hg', hsub', hpar'⟩ := hy11bt
          refine ⟨g', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub', hpar'⟩, by omega, ?_⟩
          apply Fin.ext; dsimp only; rw [hg']; exact (congrArg Fin.val hsrc).symm)
        (fun g' hg' _ => by
          have hmf := (Finset.mem_filter.mp hg').2
          have hg_lt : faceIdOf P g' < kasD Ecap :=
            (by have := faceIdOf_lt P g'; dsimp only [kasD_eq]; omega)
          have hc : kasWimm Ecap + ef.val * kasD Ecap ≤
              kasWimm Ecap + ef.val * kasD Ecap + faceIdOf P g' ∧
              kasWimm Ecap + ef.val * kasD Ecap + faceIdOf P g' <
              kasWimm Ecap + ef.val * kasD Ecap + kasD Ecap := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
          rw [hy11b ⟨faceIdOf P g', hg_lt⟩]
          rw [decide_eq_true ⟨g', rfl, hmf.1, hmf.2⟩]; rfl)
    rw [hsum]
    rcases side with ⟨_ | _ | _, hs'⟩
    · simp
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_true, Bool.true_xor]
      by_cases hle : subCnt ≤ c.val <;>
        simp [hle, show c.val + 1 ≤ subCnt ↔ ¬ subCnt ≤ c.val by omega]
    · omega
  have hy11d : ∀ c : Fin (kasD Ecap + 1),
      y11d ⟨kasWimm Ecap + (ef.val * (kasD Ecap + 1) + c.val), by
        have h1 : ef.val * (kasD Ecap + 1) + c.val < Ecap * (kasD Ecap + 1) := by
          nlinarith only [ef.isLt, c.isLt]
        omega⟩ = decide (c.val % 2 = 1 ∧ subCnt = c.val) := by
    intro c
    have h1 : ef.val * (kasD Ecap + 1) + c.val < Ecap * (kasD Ecap + 1) := by
      nlinarith only [ef.isLt, c.isLt]
    set rel := ef.val * (kasD Ecap + 1) + c.val
    have hcd : rel % (kasD Ecap + 1) = c.val := mul_add_mod_right c.isLt
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧
        kasWimm Ecap + rel < kasWimm Ecap + Ecap * (kasD Ecap + 1) := by omega
    dsimp only [y11d, kasS11dBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y11c ⟨kasWimm Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS11dWW_eq, kasS11dTh_eq]
    simp only [and_self, hne0, hrg, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor, hcd]
    by_cases hpar : c.val % 2 = 1
    · simp only [hpar, true_and, ↓reduceIte]
      have hsp : ∀ src : Fin (kasWidth Ecap),
          ((if src.val = kasWimm Ecap + rel * 2 then 1 else 0) +
            (if src.val = kasWimm Ecap + rel * 2 + 1 then 1 else 0)) * (y11c src).toNat =
          (if src.val = kasWimm Ecap + rel * 2 then 1 else 0) * (y11c src).toNat +
          (if src.val = kasWimm Ecap + rel * 2 + 1 then 1 else 0) * (y11c src).toNat :=
        fun _ => by ring
      simp_rw [hsp]; rw [Finset.sum_add_distrib]
      have hw0 : kasWimm Ecap + rel * 2 < kasWidth Ecap := by omega
      have hw1 : kasWimm Ecap + rel * 2 + 1 < kasWidth Ecap := by omega
      have he0 : (⟨kasWimm Ecap + rel * 2, hw0⟩ : Fin (kasWidth Ecap)) =
          ⟨kasWimm Ecap + ((ef.val * (kasD Ecap + 1) + c.val) * 2 + 0), by omega⟩ :=
        Fin.ext (by dsimp [rel])
      have he1 : (⟨kasWimm Ecap + rel * 2 + 1, hw1⟩ : Fin (kasWidth Ecap)) =
          ⟨kasWimm Ecap + ((ef.val * (kasD Ecap + 1) + c.val) * 2 + 1), by omega⟩ :=
        Fin.ext (by dsimp [rel]; omega)
      rw [sum_single_fin y11c _ hw0, sum_single_fin y11c _ hw1, he0, he1,
        hy11c c ⟨0, by omega⟩, hy11c c ⟨1, by omega⟩]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      by_cases ha : c.val ≤ subCnt <;> by_cases hb : subCnt ≤ c.val
      · have heq : subCnt = c.val := by omega
        simp [heq]
      · have hne : subCnt ≠ c.val := by omega
        simp [ha, hb, hne]
      · have hne : subCnt ≠ c.val := by omega
        simp [ha, hb, hne]
      · omega
    · simp [hpar]
  -- Stage 11e: final OR over `c ≤ D`!
  rw [kasteleynOriOfForest_detBfs_eq_parity]
  have hsubCnt_eq : (@Finset.filter _ (fun g' : P.rot.Face =>
      (∃ f' : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f' = some e ∧
        (detBfsDualSpanningForest P).inSubtree f' g') ∧
      !(faceOrientParity P.rot (fun _ => false) g') = true)
      (fun _ => Classical.propDecidable _) Finset.univ).card = subCnt :=
    congrArg Finset.card (@Finset.filter_congr_decidable _ Finset.univ _ _
      (fun _ => Classical.propDecidable _)).symm
  rw [hsubCnt_eq]
  dsimp only [y11e, kasS11eBlock_eq]; rw [LayeredBlock.eval_oneLayer]
  dsimp only [kasS11eWW_eq]
  have he_ltE : e.val < Ecap := ef.isLt
  simp only [hne0, he_ltE, ↓reduceIte, Bool.false_xor]
  apply decide_eq_decide.mpr
  constructor
  · intro hge
    have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
        (if kasWimm Ecap + ef.val * (kasD Ecap + 1) ≤ src.val ∧
            src.val < kasWimm Ecap + ef.val * (kasD Ecap + 1) + (kasD Ecap + 1) then 1 else 0) *
          (y11d src).toNat := Nat.lt_of_lt_of_le Nat.zero_lt_one hge
    obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hc : kasWimm Ecap + ef.val * (kasD Ecap + 1) ≤ src.val ∧
        src.val < kasWimm Ecap + ef.val * (kasD Ecap + 1) + (kasD Ecap + 1) := by
      by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
    have hy11dt : y11d src = true := by
      by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
    let c : Fin (kasD Ecap + 1) := ⟨src.val - (kasWimm Ecap + ef.val * (kasD Ecap + 1)), by omega⟩
    have hlt_s : kasWimm Ecap + (ef.val * (kasD Ecap + 1) + c.val) < kasWidth Ecap := by
      dsimp [c]; omega
    have hsrc : src = ⟨kasWimm Ecap + (ef.val * (kasD Ecap + 1) + c.val), hlt_s⟩ :=
      Fin.ext (by dsimp [c]; omega)
    rw [hsrc, hy11d c, decide_eq_true_eq] at hy11dt
    rw [hy11dt.2]; exact hy11dt.1
  · intro hodd
    let c : Fin (kasD Ecap + 1) := ⟨subCnt, Nat.lt_succ_of_le hsubCnt_le⟩
    let w : Fin (kasWidth Ecap) := ⟨kasWimm Ecap + (ef.val * (kasD Ecap + 1) + c.val), by
      have : ef.val * (kasD Ecap + 1) + c.val < Ecap * (kasD Ecap + 1) := by
        nlinarith only [ef.isLt, c.isLt]
      omega⟩
    have hterm : 1 ≤ (if kasWimm Ecap + ef.val * (kasD Ecap + 1) ≤ w.val ∧
        w.val < kasWimm Ecap + ef.val * (kasD Ecap + 1) + (kasD Ecap + 1) then 1 else 0) *
        (y11d w).toNat := by
      have hc : kasWimm Ecap + ef.val * (kasD Ecap + 1) ≤ w.val ∧
          w.val < kasWimm Ecap + ef.val * (kasD Ecap + 1) + (kasD Ecap + 1) := by dsimp [w]; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
      dsimp only [w]; rw [hy11d c, decide_eq_true ⟨hodd, rfl⟩]; decide
    exact one_le_sum_of_mem w hterm

/-- **Exact Semantic Correctness of `kasteleynOriBlock`**: for any simple genus-zero planar graph
`P` with `P.graph.edges.length ≤ Ecap` and any input wire vector `x` encoding `P.rot.faceNext` and
edge-presence bits, wire `e` of `(kasteleynOriBlock Ecap).eval x` equals the deterministic BFS
dual-spanning-forest Kasteleyn orientation `kasteleynOriOfForest P (detBfsDualSpanningForest P) e`.
-/
theorem kasteleynOriBlock_eval {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (x : Fin (kasWidth Ecap) → Bool)
    (hx : EncodesPlanarFaceNext P hE x) (e : Fin P.graph.edges.length) :
    (kasteleynOriBlock Ecap).eval x ⟨e.val, by
      have h1 : e.val < kasWimm Ecap := lt_of_lt_of_le (lt_of_lt_of_le e.isLt hE)
        (by have := kasCarryEnd_lt_kasWimm Ecap; dsimp only [kasCarryEnd_eq, kasOffPE_eq,
          kasD_eq] at this; omega)
      exact lt_of_lt_of_le h1 (kasWimm_le_kasWidth Ecap)⟩ =
      kasteleynOriOfForest P (detBfsDualSpanningForest P) e := by
  have hEcap : 0 < Ecap := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le e.isLt hE)
  dsimp only [kasteleynOriBlock_eq]
  simp only [LayeredBlock.eval_seq]
  obtain ⟨hface1, hpres1⟩ := kas_phase1_eval hEcap P hE x hx
  obtain ⟨hface2, _, heven2, hreach2⟩ := kas_phase2_eval hEcap P hE _ hface1 hpres1
  obtain ⟨hcarry3a, hcloser3a⟩ := kas_phase3a_eval hEcap P hE _ hreach2
  have hface3a : ∀ d f : Fin (kasD Ecap), ∀ hlt : d.val * kasD Ecap + f.val < kasWidth Ecap,
      ((kasS7bBlock Ecap).eval ((kasS7aBlock Ecap).eval ((kasS6dBlock Ecap).eval
        ((kasS6cBlock Ecap).eval ((kasS6bBlock Ecap).eval ((kasS6aBlock Ecap).eval
          ((kasImmStage Ecap).eval ((kasS4cBlock Ecap).eval ((kasS4bBlock Ecap).eval
            ((kasS4aBlock Ecap).eval ((kasS3bBlock Ecap).eval ((kasS3aBlock Ecap).eval
              ((kasImmStage Ecap).eval ((kasS1Block Ecap).eval x))))))))))))))
        ⟨d.val * kasD Ecap + f.val, hlt⟩ =
      decide (∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val) := by
    intro d f hlt
    have hw : d.val * kasD Ecap + f.val < kasOffPE Ecap := by
      have : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by nlinarith only [d.isLt, f.isLt]
      dsimp only [kasOffPE_eq]; omega
    exact (hcarry3a _ hw).trans (hface2 d f hlt)
  have heven3a : ∀ f : Fin (kasD Ecap), ∀ hlt : kasOffEven Ecap + f.val < kasWidth Ecap,
      ((kasS7bBlock Ecap).eval ((kasS7aBlock Ecap).eval ((kasS6dBlock Ecap).eval
        ((kasS6cBlock Ecap).eval ((kasS6bBlock Ecap).eval ((kasS6aBlock Ecap).eval
          ((kasImmStage Ecap).eval ((kasS4cBlock Ecap).eval ((kasS4bBlock Ecap).eval
            ((kasS4aBlock Ecap).eval ((kasS3bBlock Ecap).eval ((kasS3aBlock Ecap).eval
              ((kasImmStage Ecap).eval ((kasS1Block Ecap).eval x))))))))))))))
        ⟨kasOffEven Ecap + f.val, hlt⟩ =
      @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
        !(faceOrientParity P.rot (fun _ => false) f') = true) (Classical.propDecidable _) := by
    intro f hlt
    have hw : kasOffEven Ecap + f.val < kasOffPE Ecap := by
      dsimp only [kasOffEven_eq, kasOffPE_eq]; omega
    exact (hcarry3a _ hw).trans (heven2 f hlt)
  obtain ⟨heven3b, hpe3b, hsub3b⟩ := kas_phase3b_eval hEcap P hE _ hface3a heven3a hcloser3a
  exact kas_phase4_eval hEcap P hE _ heven3b hpe3b hsub3b e

end KasEval

end Papers.arxiv_2512_09374
