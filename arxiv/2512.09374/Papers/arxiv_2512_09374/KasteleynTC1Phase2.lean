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

public import Papers.arxiv_2512_09374.KasteleynTC1Phase1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kasteleyn `TC¹` Semantic Evaluation: Phases 3a–3b

Proves semantic correctness of Phases 3a and 3b of `kasteleynOriBlock`: dual BFS depths,
parent-edge selection, and subtree reachability.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph Equiv Equiv.Perm

/-- Phase 3a (`kasS6a`..`kasS7b`): computes `closer[g, f]` = `dualBfsDepth g < dualBfsDepth f`
for active faces while preserving Slots A, B, C (`< kasOffPE Ecap`). -/
theorem kas_phase3a_eval {m Ecap : ℕ} (hEcap : 0 < Ecap) (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (y5 : Fin (kasWidth Ecap) → Bool)
    (hreach : ∀ (t : Fin (kasD Ecap + 1)) (f g : Fin (kasD Ecap)),
      y5 ⟨kasWimm Ecap + t.val * kasWimm Ecap + f.val * kasD Ecap + g.val, by
        have hbw : boolMatWire (kasD Ecap) 0 f.val g.val < kasWimm Ecap :=
          boolMatWire_lt (Nat.pow_pos (by omega)) f.isLt g.isLt
        have h1 := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt hbw
        unfold kasWidth; simp only [boolMatWire, zero_mul, zero_add] at h1; omega⟩ =
        boolMatListProd (List.ofFn (boolPowBank (kasDualAdjMat P) (kasL Ecap) t.val)) f g) :
    let y6a := (kasS6aBlock Ecap).eval y5
    let y6b := (kasS6bBlock Ecap).eval y6a
    let y6c := (kasS6cBlock Ecap).eval y6b
    let y6d := (kasS6dBlock Ecap).eval y6c
    let y7a := (kasS7aBlock Ecap).eval y6d
    let y7b := (kasS7bBlock Ecap).eval y7a
    (∀ w : ℕ, ∀ hw : w < kasOffPE Ecap,
      y7b ⟨w, lt_of_lt_of_le (lt_trans hw (kasOffPE_lt_kasWimm Ecap))
        (kasWimm_le_kasWidth Ecap)⟩ =
      y5 ⟨w, lt_of_lt_of_le (lt_trans hw (kasOffPE_lt_kasWimm Ecap))
        (kasWimm_le_kasWidth Ecap)⟩) ∧
    (∀ f g : P.rot.Face,
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; dsimp only [kasD_eq]; omega)⟩
      let gi : Fin (kasD Ecap) :=
        ⟨faceIdOf P g, (by have := faceIdOf_lt P g; dsimp only [kasD_eq]; omega)⟩
      y7b ⟨kasWimm Ecap + gi.val * kasD Ecap + fi.val, by
        have h1 : gi.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [gi.isLt, fi.isLt]
        have hcube := two_mul_cube_lt_kasWimm Ecap
        have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by
          ring
        have := two_mul_kasWimm_le_kasWidth Ecap; nlinarith only [h1, hcube, h3, this]⟩ =
        decide (dualBfsDepth P g < dualBfsDepth P f)) := by
  classical
  intro y6a y6b y6c y6d y7a y7b
  have hne0 : Ecap ≠ 0 := by omega
  have hD : 0 < kasD Ecap := by dsimp only [kasD_eq]; omega
  have hW : 0 < kasWimm Ecap := kasWimm_pos Ecap
  have hCE : kasCarryEnd Ecap < kasWimm Ecap := kasCarryEnd_lt_kasWimm Ecap
  have hPE_ltW : kasOffPE Ecap < kasWimm Ecap := by dsimp only [kasCarryEnd_eq] at hCE; omega
  have hcube : 2 * (kasD Ecap + 1) ^ 3 < kasWimm Ecap := two_mul_cube_lt_kasWimm Ecap
  have hW2 : 2 * kasWimm Ecap ≤ kasWidth Ecap := two_mul_kasWimm_le_kasWidth Ecap
  have hW1 : kasWimm Ecap ≤ kasWidth Ecap := kasWimm_le_kasWidth Ecap
  have hD3_ltW : kasD Ecap * kasD Ecap * kasD Ecap < kasWimm Ecap := by
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    nlinarith only [hcube, h3]
  have h2D2_ltW : 2 * (kasD Ecap * kasD Ecap) < kasWimm Ecap := by
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    nlinarith only [hcube, h3]
  -- Bank-0 carry `< kasOffPE Ecap` across 6a..7b.
  have hcarry : ∀ w : ℕ, (hw : w < kasOffPE Ecap) →
      y7b ⟨w, lt_of_lt_of_le (lt_trans hw hPE_ltW) hW1⟩ =
      y5 ⟨w, lt_of_lt_of_le (lt_trans hw hPE_ltW) hW1⟩ := by
    intro w hw
    have hwW : w < kasWimm Ecap := lt_trans hw hPE_ltW
    have hw' : w < kasWidth Ecap := lt_of_lt_of_le hwW hW1
    have h6a : y6a ⟨w, hw'⟩ = y5 ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap + kasD Ecap * kasD Ecap ≤ w ∧
          w < kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap)) := by omega
      dsimp only [y6a, kasS6aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6aWW_eq, kasS6aNeg_eq]; simp only [hne0, hw, hnot, ↓reduceIte, decide_false,
        Bool.false_xor]
      rw [sum_single_fin y5 w hw', bool_one_le_toNat]
    have h6b : y6b ⟨w, hw'⟩ = y5 ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap + kasD Ecap * kasD Ecap ≤ w ∧
          w < kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap)) := by omega
      dsimp only [y6b, kasS6bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6bWW_eq, kasS6bTh_eq]; simp only [hne0, hw, hnot, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y6a w hw', h6a, bool_one_le_toNat]
    have h6c : y6c ⟨w, hw'⟩ = y5 ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap ≤ w ∧ (w - kasWimm Ecap) / kasWimm Ecap < kasD Ecap ∧
          (w - kasWimm Ecap) % kasWimm Ecap < kasD Ecap * kasD Ecap) := by omega
      dsimp only [y6c, kasS6cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6cWW_eq, kasS6cTh_eq]; simp only [hne0, hw, hnot, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y6b w hw', h6b, bool_one_le_toNat]
    have h6d : y6d ⟨w, hw'⟩ = y5 ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap + kasD Ecap * kasD Ecap ≤ w ∧
          w < kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap)) := by omega
      dsimp only [y6d, kasS6dBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6dWW_eq, kasS6dNeg_eq]; simp only [hne0, hw, hnot, ↓reduceIte, decide_false,
        Bool.false_xor]
      rw [sum_single_fin y6c w hw', h6c, bool_one_le_toNat]
    have h7a : y7a ⟨w, hw'⟩ = y5 ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap ≤ w ∧ w < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap) := by
        omega
      dsimp only [y7a, kasS7aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS7aWW_eq, kasS7aTh_eq]; simp only [hne0, hw, hnot, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y6d w hw', h6d, bool_one_le_toNat]
    dsimp only [y7b, kasS7bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS7bWW_eq]; simp only [hne0, hw, ↓reduceIte, Bool.false_xor]
    rw [sum_single_fin y7a w hw', h7a, bool_one_le_toNat]
  -- Preserve `reachLe[t, f, g]` across 6a and 6b.
  have hkeep_r : ∀ (t : Fin (kasD Ecap + 1)) (f g : Fin (kasD Ecap)),
      let pos := kasWimm Ecap + t.val * kasWimm Ecap + f.val * kasD Ecap + g.val
      have hpos : pos < kasWidth Ecap := by
        have h1 : f.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
          nlinarith only [f.isLt, g.isLt]
        have := LayeredBlock.mul_add_lt_mul (W :=
          kasWimm Ecap) t.isLt (by omega : f.val * kasD Ecap + g.val < kasWimm Ecap)
        dsimp only [kasWidth_eq]; omega
      y6a ⟨pos, hpos⟩ = y5 ⟨pos, hpos⟩ ∧ y6b ⟨pos, hpos⟩ = y5 ⟨pos, hpos⟩ := by
    intro t f g pos hpos
    have h1 : f.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
      nlinarith only [f.isLt, g.isLt]
    have hsub : pos - kasWimm Ecap = t.val * kasWimm Ecap + (f.val * kasD Ecap + g.val) := by
      dsimp [pos]; omega
    have hdiv : (pos - kasWimm Ecap) / kasWimm Ecap = t.val := by
      rw [hsub]; exact mul_add_div_right hW (by omega)
    have hmod : (pos - kasWimm Ecap) % kasWimm Ecap = f.val * kasD Ecap + g.val := by
      rw [hsub]; exact mul_add_mod_right (by omega)
    have hnotPE : ¬ pos < kasOffPE Ecap := by dsimp [pos]; omega
    have hnotNS : ¬ (kasWimm Ecap + kasD Ecap * kasD Ecap ≤ pos ∧
        pos < kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap)) := by
      by_cases ht0 : t.val = 0
      · dsimp [pos]; rw [ht0, zero_mul, add_zero]; omega
      · have h1w : kasWimm Ecap ≤ t.val * kasWimm Ecap :=
          Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht0)
        dsimp [pos]; omega
    have hrg : kasWimm Ecap ≤ pos ∧ (pos - kasWimm Ecap) / kasWimm Ecap ≤ kasD Ecap ∧
        (pos - kasWimm Ecap) % kasWimm Ecap < kasD Ecap * kasD Ecap := by
      rw [hdiv, hmod]; exact ⟨by dsimp [pos]; omega, Nat.lt_succ_iff.mp t.isLt, h1⟩
    have ha : y6a ⟨pos, hpos⟩ = y5 ⟨pos, hpos⟩ := by
      dsimp only [y6a, kasS6aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6aWW_eq, kasS6aNeg_eq]
      simp only [and_self, hne0, hnotPE, hnotNS, hrg, ↓reduceIte, decide_false, Bool.false_xor]
      rw [sum_single_fin y5 pos hpos, bool_one_le_toNat]
    have hb : y6b ⟨pos, hpos⟩ = y5 ⟨pos, hpos⟩ := by
      dsimp only [y6b, kasS6bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6bWW_eq, kasS6bTh_eq]
      simp only [and_self, hne0, hnotPE, hnotNS, hrg, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y6a pos hpos, ha, bool_one_le_toNat]
    exact ⟨ha, hb⟩
  -- Semantic meaning of `y5` at `t = D`: `SameComponent` on active faces!
  have hy5_comp : ∀ (f : P.rot.Face) (r : Fin (kasD Ecap)),
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; dsimp only [kasD_eq]; omega)⟩
      y5 ⟨kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val, by
        have h1 : fi.val * kasD Ecap + r.val < kasD Ecap * kasD Ecap := by
          nlinarith only [fi.isLt, r.isLt]
        have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_self (kasD Ecap))
          (by omega : fi.val * kasD Ecap + r.val < kasWimm Ecap)
        simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; omega⟩ =
        decide (RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) r.val) := by
    intro f r fi
    rw [hreach ⟨kasD Ecap, Nat.lt_succ_self _⟩ fi r]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,
      boolMatListProd_powBank_eq_true_iff _ (kasD_lt_two_pow_kasL Ecap).le,
      kasDualAdj_walk_iff P hE (kasD Ecap) fi r (faceIdOf_mem_dualVertices P f)]
    constructor
    · rintro ⟨hr, p, _⟩
      exact ⟨faceIdOf_mem_dualVertices P f, hr, p.reachable⟩
    · rintro ⟨_, hr, hrc⟩
      obtain ⟨p⟩ := hrc
      let q := p.toPath
      have hlen : q.val.length ≤ kasD Ecap := by
        have hnd := q.property.support_nodup.map Subtype.val_injective
        have hsub : (q.val.support.map Subtype.val).toFinset ⊆ Finset.range (kasD Ecap) := by
          intro v hv
          rw [List.mem_toFinset, List.mem_map] at hv
          obtain ⟨w, _, rfl⟩ := hv
          rw [Finset.mem_range]
          obtain ⟨d, hd⟩ := P.rot.dualGraph_no_isolates w.val w.2
          have hd' := P.rot.vertex_dualDartEquiv (P.rot.dualDartEquiv.symm d)
          rw [Equiv.apply_symm_apply, hd] at hd'
          have := P.rot.faceId_lt (P.rot.dualDartEquiv.symm d); dsimp only [kasD_eq]; omega
        have hcard : q.val.support.length ≤ kasD Ecap := by
          calc q.val.support.length
              = (q.val.support.map Subtype.val).length := (List.length_map _).symm
            _ = (q.val.support.map Subtype.val).toFinset.card :=
                (List.toFinset_card_of_nodup hnd).symm
            _ ≤ (Finset.range (kasD Ecap)).card := Finset.card_le_card hsub
            _ = kasD Ecap := Finset.card_range _
        have hs := SimpleGraph.Walk.length_support q.val
        omega
      exact ⟨hr, q.val, hlen⟩
  -- Stage 6a + 6b: `isRoot[fi, r]` ↔ `r.val = dualRootId P f`.
  have hy6b_root : ∀ (f : P.rot.Face) (r : Fin (kasD Ecap)),
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; dsimp only [kasD_eq]; omega)⟩
      y6b ⟨kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val, by
        have : fi.val * kasD Ecap + r.val < kasD Ecap * kasD Ecap := by
          nlinarith only [fi.isLt, r.isLt]
        omega⟩ = decide (r.val = dualRootId P f) := by
    intro f r fi
    have h1 : fi.val * kasD Ecap + r.val < kasD Ecap * kasD Ecap := by
      nlinarith only [fi.isLt, r.isLt]
    have hnotPE : ¬ kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val <
        kasOffPE Ecap := by omega
    have hrg : kasWimm Ecap + kasD Ecap * kasD Ecap ≤
        kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val ∧
        kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val <
        kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap) := by omega
    have hsub : kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val -
        (kasWimm Ecap + kasD Ecap * kasD Ecap) = fi.val * kasD Ecap + r.val := by omega
    have hfd : (fi.val * kasD Ecap + r.val) / kasD Ecap = fi.val := mul_add_div_right hD r.isLt
    have hrd : (fi.val * kasD Ecap + r.val) % kasD Ecap = r.val := mul_add_mod_right r.isLt
    have hy6a_ns : y6a ⟨kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap +
      r.val, by omega⟩ =
        decide (∀ r' : Fin (kasD Ecap), r'.val < r.val →
          ¬ RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) r'.val) := by
      dsimp only [y6a, kasS6aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6aWW_eq, kasS6aNeg_eq]
      simp only [and_self, hne0, hnotPE, hrg, ↓reduceIte, hsub, hfd, hrd, decide_true,
        Bool.true_xor]
      rw [Bool.not_eq_eq_eq_not, kas_not_decide]
      apply decide_eq_decide.mpr
      constructor
      · intro hge hall
        have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
            (if kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap ≤ src.val ∧
                src.val < kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val
              then 1 else 0) * (y5 src).toNat := by omega
        obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        have hc : kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap ≤ src.val ∧
            src.val < kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val := by
          by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
        have hy5t : y5 src = true := by
          by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
        let r' : Fin (kasD Ecap) :=
          ⟨src.val - (kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap), by omega⟩
        have hlt_s : kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap +
          r'.val < kasWidth Ecap := by dsimp [r']; omega
        have hsrc : src = ⟨kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r'.val,
            hlt_s⟩ := Fin.ext (by dsimp [r']; omega)
        rw [hsrc, hy5_comp f r', decide_eq_true_eq] at hy5t
        exact hall r' (by dsimp [r']; omega) hy5t
      · intro hnot; push Not at hnot
        obtain ⟨r', hr'_lt, hsc⟩ := hnot
        let w : Fin (kasWidth Ecap) :=
          ⟨kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r'.val, by
            have : fi.val * kasD Ecap + r'.val < kasD Ecap * kasD Ecap := by
              nlinarith only [fi.isLt, r'.isLt]
            have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_self (kasD Ecap))
              (by omega : fi.val * kasD Ecap + r'.val < kasWimm Ecap)
            simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; omega⟩
        have hterm : 1 ≤ (if kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap ≤ w.val ∧
            w.val < kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val
            then 1 else 0) * (y5 w).toNat := by
          have hc : kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap ≤ w.val ∧
              w.val < kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val := by
            dsimp [w]; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
          dsimp only [w]; rw [hy5_comp f r', decide_eq_true hsc]; decide
        exact one_le_sum_of_mem w hterm
    dsimp only [y6b, kasS6bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS6bWW_eq, kasS6bTh_eq]
    simp only [and_self, hne0, hnotPE, hrg, ↓reduceIte, Bool.false_xor, hsub, hfd, hrd]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        ((if src.val = kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val
            then 1 else 0) +
          (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val
            then 1 else 0)) * (y6a src).toNat =
        (if src.val = kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val
          then 1 else 0) * (y6a src).toNat +
        (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val
          then 1 else 0) * (y6a src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib]
    have hw1 : kasWimm Ecap + kasD Ecap * kasWimm Ecap + fi.val * kasD Ecap + r.val <
        kasWidth Ecap := by
      have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_self (kasD Ecap))
        (by omega : fi.val * kasD Ecap + r.val < kasWimm Ecap)
      simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; omega
    have hw2 : kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val <
        kasWidth Ecap := by omega
    rw [sum_single_fin y6a _ hw1, sum_single_fin y6a _ hw2,
      (hkeep_r ⟨kasD Ecap, Nat.lt_succ_self _⟩ fi r).1, hy5_comp f r, hy6a_ns]
    have hiff : (RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) r.val ∧
        ∀ r' : Fin (kasD Ecap), r'.val < r.val →
          ¬ RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) r'.val) ↔
        r.val = dualRootId P f := by
      have hrmem := dualRootId_mem P f
      have hrsc := dualRootId_sameComponent P f
      have hr_lt : dualRootId P f < kasD Ecap := by
        obtain ⟨d, hd⟩ := P.rot.dualGraph_no_isolates (dualRootId P f) hrmem
        have hd' := P.rot.vertex_dualDartEquiv (P.rot.dualDartEquiv.symm d)
        rw [Equiv.apply_symm_apply, hd] at hd'
        have := P.rot.faceId_lt (P.rot.dualDartEquiv.symm d); dsimp only [kasD_eq]; omega
      have hroot_le : ∀ v,
          RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) v →
          dualRootId P f ≤ v := by
        intro v hscv
        obtain ⟨d, hd⟩ := P.rot.dualGraph_no_isolates v hscv.2.1
        have hd' := P.rot.vertex_dualDartEquiv (P.rot.dualDartEquiv.symm d)
        rw [Equiv.apply_symm_apply, hd] at hd'
        have hfg : faceIdOf P (Quotient.mk _ (P.rot.dualDartEquiv.symm d)) = v := by
          rw [faceIdOf_mk]; exact hd'.symm
        exact hfg ▸ dualRootId_le_of_sameComponent P (hfg.symm ▸ hscv)
      constructor
      · rintro ⟨hsc, hmin⟩
        have hle1 : dualRootId P f ≤ r.val := hroot_le r.val hsc
        have hle2 : r.val ≤ dualRootId P f := by
          by_contra hlt
          exact hmin ⟨dualRootId P f, hr_lt⟩ (by dsimp; omega) hrsc
        omega
      · intro heq
        refine ⟨heq ▸ hrsc, fun r' hr'_lt hsc' => ?_⟩
        have hle : dualRootId P f ≤ r'.val := hroot_le r'.val hsc'
        omega
    apply decide_eq_decide.mpr
    rw [← hiff]
    have h2 : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (2 ≤ (decide P).toNat + (decide Q).toNat ↔ P ∧ Q) := fun P Q _ _ => by
      by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    exact h2 _ _
  -- Stage 6c & 6d: `distLe[t, fi]` = `dualBfsDepth P f ≤ t`, `notDistLe[t, fi]` = `¬ (...)`.
  have hy6c_rr : ∀ (t : Fin (kasD Ecap)) (f : P.rot.Face) (r : Fin (kasD Ecap)),
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; dsimp only [kasD_eq]; omega)⟩
      y6c ⟨kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + r.val, by
        have h1 : fi.val * kasD Ecap + r.val < kasD Ecap * kasD Ecap := by
          nlinarith only [fi.isLt, r.isLt]
        have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_of_lt t.isLt)
          (by omega : fi.val * kasD Ecap + r.val < kasWimm Ecap)
        simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; omega⟩ =
        decide (r.val = dualRootId P f ∧ dualBfsDepth P f ≤ t.val) := by
    intro t f r fi
    have h1 : fi.val * kasD Ecap + r.val < kasD Ecap * kasD Ecap := by
      nlinarith only [fi.isLt, r.isLt]
    set pos := kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + r.val
    have hsub : pos - kasWimm Ecap = t.val * kasWimm Ecap + (fi.val * kasD Ecap + r.val) := by
      dsimp [pos]; omega
    have hdivT : (pos - kasWimm Ecap) / kasWimm Ecap = t.val := by
      rw [hsub]; exact mul_add_div_right hW (by omega)
    have hmodT : (pos - kasWimm Ecap) % kasWimm Ecap = fi.val * kasD Ecap + r.val := by
      rw [hsub]; exact mul_add_mod_right (by omega)
    have hfd : (fi.val * kasD Ecap + r.val) / kasD Ecap = fi.val := mul_add_div_right hD r.isLt
    have hrd : (fi.val * kasD Ecap + r.val) % kasD Ecap = r.val := mul_add_mod_right r.isLt
    have hnotPE : ¬ pos < kasOffPE Ecap := by dsimp [pos]; omega
    have hpos_ge : kasWimm Ecap ≤ pos := by dsimp [pos]; omega
    dsimp only [y6c, kasS6cBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y6b ⟨pos, by
      have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_of_lt t.isLt)
        (by omega : fi.val * kasD Ecap + r.val < kasWimm Ecap)
      simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; dsimp [pos]; omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS6cWW_eq, kasS6cTh_eq]
    simp only [hne0, hnotPE, hdivT, hmodT, hfd, hrd, hpos_ge, t.isLt, h1, and_self, ↓reduceIte,
      Bool.false_xor]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        ((if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val
            then 1 else 0) +
          (if src.val = kasWimm Ecap + t.val * kasWimm Ecap + r.val * kasD Ecap + fi.val
            then 1 else 0)) * (y6b src).toNat =
        (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val
          then 1 else 0) * (y6b src).toNat +
        (if src.val = kasWimm Ecap + t.val * kasWimm Ecap + r.val * kasD Ecap + fi.val
          then 1 else 0) * (y6b src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib]
    have hw1 : kasWimm Ecap + kasD Ecap * kasD Ecap + fi.val * kasD Ecap + r.val <
        kasWidth Ecap := by omega
    have hrf : r.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
      nlinarith only [r.isLt, fi.isLt]
    have hw2 : kasWimm Ecap + t.val * kasWimm Ecap + r.val * kasD Ecap + fi.val <
        kasWidth Ecap := by
      have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_of_lt t.isLt)
        (by omega : r.val * kasD Ecap + fi.val < kasWimm Ecap)
      simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; omega
    rw [sum_single_fin y6b _ hw1, sum_single_fin y6b _ hw2, hy6b_root f r,
      (hkeep_r ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ r fi).2,
      hreach ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ r fi]
    by_cases hreq : r.val = dualRootId P f
    · have hwalk_eq : boolMatListProd (List.ofFn (boolPowBank (kasDualAdjMat P) (kasL Ecap) t.val))
          r fi = decide (dualBfsDepth P f ≤ t.val) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq,
          boolMatListProd_powBank_eq_true_iff _
            (le_trans t.isLt.le (kasD_lt_two_pow_kasL Ecap).le),
          kasDualAdj_walk_iff P hE t.val r fi (hreq ▸ dualRootId_mem P f),
          dualBfsDepth_le_iff]
        constructor
        · rintro ⟨_, p, hp⟩
          exact ⟨p.copy (Subtype.ext hreq) rfl, by simpa using hp⟩
        · rintro ⟨p, hp⟩
          exact ⟨faceIdOf_mem_dualVertices P f, p.copy (Subtype.ext hreq.symm) rfl,
            by simpa using hp⟩
      rw [hwalk_eq]
      by_cases hdle : dualBfsDepth P f ≤ t.val <;> simp [hreq, hdle]
    · simp only [hreq, decide_false, Bool.toNat_false, zero_add]
      generalize boolMatListProd
        (List.ofFn (boolPowBank (kasDualAdjMat P) (kasL Ecap) t.val)) r fi = b
      cases b <;> rfl
  have hy6d_dist : ∀ (t : Fin (kasD Ecap)) (f : P.rot.Face),
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; dsimp only [kasD_eq]; omega)⟩
      y6d ⟨kasWimm Ecap + t.val * kasD Ecap + fi.val, by
        have : t.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [t.isLt, fi.isLt]
        omega⟩ = decide (dualBfsDepth P f ≤ t.val) ∧
      y6d ⟨kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val, by
        have : t.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [t.isLt, fi.isLt]
        omega⟩ = decide (¬ dualBfsDepth P f ≤ t.val) := by
    intro t f fi
    have h1 : t.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
      nlinarith only [t.isLt, fi.isLt]
    have hsum_iff : (1 ≤ ∑ src : Fin (kasWidth Ecap),
        (if kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap ≤ src.val ∧
            src.val < kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + kasD Ecap
          then 1 else 0) * (y6c src).toNat) ↔ dualBfsDepth P f ≤ t.val := by
      constructor
      · intro hge
        have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
            (if kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap ≤ src.val ∧
                src.val < kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + kasD Ecap
              then 1 else 0) * (y6c src).toNat := by omega
        obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        have hc : kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap ≤ src.val ∧
            src.val < kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + kasD Ecap := by
          by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
        have hy6ct : y6c src = true := by
          by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
        let r : Fin (kasD Ecap) :=
          ⟨src.val - (kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap), by omega⟩
        have hlt_s : kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap +
          r.val < kasWidth Ecap := by dsimp [r]; omega
        have hsrc : src = ⟨kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + r.val,
            hlt_s⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hsrc, hy6c_rr t f r, decide_eq_true_eq] at hy6ct
        exact hy6ct.2
      · intro hdle
        have hr_lt : dualRootId P f < kasD Ecap := by
          obtain ⟨d, hd⟩ := P.rot.dualGraph_no_isolates (dualRootId P f) (dualRootId_mem P f)
          have hd' := P.rot.vertex_dualDartEquiv (P.rot.dualDartEquiv.symm d)
          rw [Equiv.apply_symm_apply, hd] at hd'
          have := P.rot.faceId_lt (P.rot.dualDartEquiv.symm d); dsimp only [kasD_eq]; omega
        let r : Fin (kasD Ecap) := ⟨dualRootId P f, hr_lt⟩
        let w : Fin (kasWidth Ecap) :=
          ⟨kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + r.val, by
            have : fi.val * kasD Ecap + r.val < kasD Ecap * kasD Ecap := by
              nlinarith only [fi.isLt, r.isLt]
            have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) (Nat.lt_succ_of_lt t.isLt)
              (by omega : fi.val * kasD Ecap + r.val < kasWimm Ecap)
            simp only [Nat.succ_eq_add_one] at this; dsimp only [kasWidth_eq]; omega⟩
        have hterm : 1 ≤ (if kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap ≤ w.val ∧
            w.val < kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + kasD Ecap
            then 1 else 0) * (y6c w).toNat := by
          have hc : kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap ≤ w.val ∧
              w.val < kasWimm Ecap + t.val * kasWimm Ecap + fi.val * kasD Ecap + kasD Ecap := by
            dsimp [w]; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
          dsimp only [w]; rw [hy6c_rr t f r, decide_eq_true ⟨rfl, hdle⟩]; decide
        exact one_le_sum_of_mem w hterm
    have htd : (t.val * kasD Ecap + fi.val) / kasD Ecap = t.val := mul_add_div_right hD fi.isLt
    have hfd : (t.val * kasD Ecap + fi.val) % kasD Ecap = fi.val := mul_add_mod_right fi.isLt
    constructor
    · have hnotPE : ¬ kasWimm Ecap + t.val * kasD Ecap + fi.val < kasOffPE Ecap := by omega
      have hrg : kasWimm Ecap ≤ kasWimm Ecap + t.val * kasD Ecap + fi.val ∧
          kasWimm Ecap + t.val * kasD Ecap + fi.val <
          kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap) := by omega
      have hnotN : ¬ kasWimm Ecap + kasD Ecap * kasD Ecap ≤
          kasWimm Ecap + t.val * kasD Ecap + fi.val := by omega
      have hsub : kasWimm Ecap + t.val * kasD Ecap + fi.val - kasWimm Ecap =
          t.val * kasD Ecap + fi.val := by omega
      dsimp only [y6d, kasS6dBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6dWW_eq, kasS6dNeg_eq]
      simp only [hne0, hnotPE, hrg, hnotN, false_and, ↓reduceIte, decide_false, Bool.false_xor,
        hsub, Nat.mod_eq_of_lt h1, htd, hfd]
      exact decide_eq_decide.mpr hsum_iff
    · have hnotPE : ¬ kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val <
          kasOffPE Ecap := by omega
      have hrg : kasWimm Ecap ≤ kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val ∧
          kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val <
          kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap) := by omega
      have hrgN : kasWimm Ecap + kasD Ecap * kasD Ecap ≤
          kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val ∧
          kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val <
          kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap) := by omega
      have hsub : kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val -
          kasWimm Ecap = 1 * (kasD Ecap * kasD Ecap) + (t.val * kasD Ecap + fi.val) := by omega
      dsimp only [y6d, kasS6dBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS6dWW_eq, kasS6dNeg_eq]
      simp only [and_self, hne0, hnotPE, hrg, hrgN, ↓reduceIte, decide_true, Bool.true_xor, hsub,
        mul_add_mod_right h1, htd, hfd]
      rw [kas_not_decide]; exact decide_eq_decide.mpr (not_congr hsum_iff)
  -- Stage 7a & 7b: `closer[gi, fi]` = `decide (dualBfsDepth P g < dualBfsDepth P f)`.
  refine ⟨hcarry, fun f g => ?_⟩
  intro fi gi
  have hy7a : ∀ t : Fin (kasD Ecap),
      y7a ⟨kasWimm Ecap + ((t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val), by
        have h1 : t.val * kasD Ecap + gi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [t.isLt, gi.isLt]
        have : (t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, fi.isLt]
        omega⟩ = decide (dualBfsDepth P g ≤ t.val ∧ ¬ dualBfsDepth P f ≤ t.val) := by
    intro t
    have h1 : t.val * kasD Ecap + gi.val < kasD Ecap * kasD Ecap := by
      nlinarith only [t.isLt, gi.isLt]
    have h2 : (t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val <
        kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, fi.isLt]
    set rel := (t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val
    have hfd : rel % kasD Ecap = fi.val := mul_add_mod_right fi.isLt
    have hr1 : rel / kasD Ecap = t.val * kasD Ecap + gi.val := mul_add_div_right hD fi.isLt
    have hgd : rel / kasD Ecap % kasD Ecap = gi.val := by rw [hr1]; exact mul_add_mod_right gi.isLt
    have htd : rel / kasD Ecap / kasD Ecap = t.val := by
      rw [hr1]; exact mul_add_div_right hD gi.isLt
    have hnotPE : ¬ kasWimm Ecap + rel < kasOffPE Ecap := by omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧
        kasWimm Ecap + rel < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [y7a, kasS7aBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y6d ⟨kasWimm Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS7aWW_eq, kasS7aTh_eq]
    simp only [and_self, hne0, hnotPE, hrg, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor,
      hfd, hgd, htd]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        ((if src.val = kasWimm Ecap + t.val * kasD Ecap + gi.val then 1 else 0) +
          (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val
            then 1 else 0)) * (y6d src).toNat =
        (if src.val = kasWimm Ecap + t.val * kasD Ecap + gi.val then 1 else 0) * (y6d src).toNat +
        (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val
          then 1 else 0) * (y6d src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib]
    have hw1 : kasWimm Ecap + t.val * kasD Ecap + gi.val < kasWidth Ecap := by omega
    have hw2 : kasWimm Ecap + kasD Ecap * kasD Ecap + t.val * kasD Ecap + fi.val <
        kasWidth Ecap := by
      have : t.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
        nlinarith only [t.isLt, fi.isLt]
      omega
    rw [sum_single_fin y6d _ hw1, sum_single_fin y6d _ hw2, (hy6d_dist t g).1, (hy6d_dist t f).2]
    by_cases ha : dualBfsDepth P g ≤ t.val <;> by_cases hb : dualBfsDepth P f ≤ t.val <;>
      simp [ha, hb]
  have h1 : gi.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
    nlinarith only [gi.isLt, fi.isLt]
  have hnotPE : ¬ kasWimm Ecap + gi.val * kasD Ecap + fi.val < kasOffPE Ecap := by omega
  have hrg : kasWimm Ecap ≤ kasWimm Ecap + gi.val * kasD Ecap + fi.val ∧
      kasWimm Ecap + gi.val * kasD Ecap + fi.val < kasWimm Ecap + kasD Ecap * kasD Ecap := by omega
  have hsub : kasWimm Ecap + gi.val * kasD Ecap + fi.val - kasWimm Ecap =
      gi.val * kasD Ecap + fi.val := by omega
  dsimp only [y7b, kasS7bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
  dsimp only [kasS7bWW_eq]
  simp only [and_self, hne0, hnotPE, hrg, hsub, ↓reduceIte, Bool.false_xor]
  apply decide_eq_decide.mpr
  constructor
  · intro hge
    have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
        (if kasWimm Ecap ≤ src.val ∧ src.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
            (src.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = gi.val * kasD Ecap + fi.val
          then 1 else 0) * (y7a src).toNat := by omega
    obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hc : kasWimm Ecap ≤ src.val ∧ src.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
        (src.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = gi.val * kasD Ecap + fi.val := by
      by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
    have hy7at : y7a src = true := by
      by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
    have hlt_rel : src.val - kasWimm Ecap < kasD Ecap * (kasD Ecap * kasD Ecap) := by
      have h1 := hc.1
      have h2 := hc.2.1
      have ha : kasD Ecap * kasD Ecap * kasD Ecap = kasD Ecap * (kasD Ecap * kasD Ecap) := by ring
      omega
    let t : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) / (kasD Ecap * kasD Ecap),
      Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap) (kasD Ecap * kasD Ecap) ▸ hlt_rel)⟩
    have hlt_s : kasWimm Ecap + ((t.val * kasD Ecap + gi.val) * kasD Ecap +
      fi.val) < kasWidth Ecap := by
      have h1' : t.val * kasD Ecap + gi.val < kasD Ecap * kasD Ecap := by
        nlinarith only [t.isLt, gi.isLt]
      have h2' : (t.val * kasD Ecap + gi.val) * kasD Ecap +
        fi.val < kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1', fi.isLt]
      omega
    have hsrc : src = ⟨kasWimm Ecap + ((t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val),
        hlt_s⟩ := by
      apply Fin.ext; dsimp [t]
      have e1 := Nat.div_add_mod (src.val - kasWimm Ecap) (kasD Ecap * kasD Ecap)
      rw [hc.2.2] at e1
      have hmul : (src.val - kasWimm Ecap) / (kasD Ecap * kasD Ecap) * (kasD Ecap * kasD Ecap) +
          (gi.val * kasD Ecap + fi.val) =
          ((src.val - kasWimm Ecap) / (kasD Ecap * kasD Ecap) * kasD Ecap + gi.val) * kasD Ecap +
            fi.val := by ring
      rw [mul_comm (kasD Ecap * kasD Ecap)] at e1; omega
    rw [hsrc, hy7a t, decide_eq_true_eq] at hy7at
    omega
  · intro hlt
    have hg_lt : dualBfsDepth P g < kasD Ecap :=
      lt_of_lt_of_le (dualBfsDepth_lt P g) (by dsimp only [kasD_eq]; omega)
    let t : Fin (kasD Ecap) := ⟨dualBfsDepth P g, hg_lt⟩
    let w : Fin (kasWidth Ecap) :=
      ⟨kasWimm Ecap + ((t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val), by
        have : t.val * kasD Ecap + gi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [t.isLt, gi.isLt]
        have : (t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [this, fi.isLt]
        omega⟩
    have hterm : 1 ≤ (if kasWimm Ecap ≤ w.val ∧
        w.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
        (w.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = gi.val * kasD Ecap + fi.val
        then 1 else 0) * (y7a w).toNat := by
      have hlt3 : (t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val <
          kasD Ecap * kasD Ecap * kasD Ecap := by
        have : t.val * kasD Ecap + gi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [t.isLt, gi.isLt]
        nlinarith only [this, fi.isLt]
      have hmod : ((t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val) %
          (kasD Ecap * kasD Ecap) = gi.val * kasD Ecap + fi.val := by
        rw [show (t.val * kasD Ecap + gi.val) * kasD Ecap + fi.val =
          t.val * (kasD Ecap * kasD Ecap) + (gi.val * kasD Ecap + fi.val) by ring]
        exact mul_add_mod_right h1
      have hc : kasWimm Ecap ≤ w.val ∧ w.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
          (w.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = gi.val * kasD Ecap + fi.val :=
        ⟨Nat.le_add_right _ _, by dsimp [w]; omega, by
          dsimp [w]; rw [Nat.add_sub_cancel_left]; exact hmod⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
      dsimp only [w]; rw [hy7a t, decide_eq_true ⟨le_rfl, by dsimp [t]; omega⟩]; decide
    exact one_le_sum_of_mem w hterm

/-- Phase 3b (`kasS8a`..`kasS8e` → `kasImmStage`): computes `parentEdge[f, e]` in Slot D and
`inSubtree[g, f]` in bank 1 while preserving `faceEvenBase` in Slot C. -/
theorem kas_phase3b_eval {m Ecap : ℕ} (hEcap : 0 < Ecap) (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (y7b : Fin (kasWidth Ecap) → Bool)
    (hface : ∀ d f : Fin (kasD Ecap), ∀ hlt : d.val * kasD Ecap + f.val < kasWidth Ecap,
      y7b ⟨d.val * kasD Ecap + f.val, hlt⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val))
    (heven : ∀ f : Fin (kasD Ecap), ∀ hlt : kasOffEven Ecap + f.val < kasWidth Ecap,
      y7b ⟨kasOffEven Ecap + f.val, hlt⟩ =
        @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          !(faceOrientParity P.rot (fun _ => false) f') = true) (Classical.propDecidable _))
    (hcloser : ∀ f g : P.rot.Face,
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; unfold kasD; omega)⟩
      let gi : Fin (kasD Ecap) :=
        ⟨faceIdOf P g, (by have := faceIdOf_lt P g; unfold kasD; omega)⟩
      y7b ⟨kasWimm Ecap + gi.val * kasD Ecap + fi.val, by
        have h1 : gi.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [gi.isLt, fi.isLt]
        have hcube := two_mul_cube_lt_kasWimm Ecap
        have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by
          ring
        have := two_mul_kasWimm_le_kasWidth Ecap; nlinarith only [h1, hcube, h3, this]⟩ =
        decide (dualBfsDepth P g < dualBfsDepth P f)) :
    let y8a := (kasS8aBlock Ecap).eval y7b
    let y8b := (kasS8bBlock Ecap).eval y8a
    let y8c := (kasS8cBlock Ecap).eval y8b
    let y8d := (kasS8dBlock Ecap).eval y8c
    let y8e := (kasS8eBlock Ecap).eval y8d
    let y10 := (kasImmStage Ecap).eval y8e
    (∀ f : Fin (kasD Ecap), ∀ hlt : kasOffEven Ecap + f.val < kasWidth Ecap,
      y10 ⟨kasOffEven Ecap + f.val, hlt⟩ =
        @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          !(faceOrientParity P.rot (fun _ => false) f') = true) (Classical.propDecidable _)) ∧
    (∀ (f : Fin (kasD Ecap)) (e : Fin Ecap), ∀ hlt : kasOffPE Ecap + f.val * Ecap +
      e.val < kasWidth Ecap,
      y10 ⟨kasOffPE Ecap + f.val * Ecap + e.val, hlt⟩ =
        @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          ∃ he : e.val < P.graph.edges.length,
            (detBfsDualSpanningForest P).parentEdge f' = some ⟨e.val, he⟩)
          (Classical.propDecidable _)) ∧
    (∀ f g : P.rot.Face,
      let fi : Fin (kasD Ecap) :=
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; dsimp only [kasD_eq]; omega)⟩
      let gi : Fin (kasD Ecap) :=
        ⟨faceIdOf P g, (by have := faceIdOf_lt P g; dsimp only [kasD_eq]; omega)⟩
      y10 ⟨kasWimm Ecap + gi.val * kasD Ecap + fi.val, by
        have h1 : gi.val * kasD Ecap + fi.val < kasD Ecap * kasD Ecap := by
          nlinarith only [gi.isLt, fi.isLt]
        have hcube := two_mul_cube_lt_kasWimm Ecap
        have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by
          ring
        have := two_mul_kasWimm_le_kasWidth Ecap; nlinarith only [h1, hcube, h3, this]⟩ =
        @decide ((detBfsDualSpanningForest P).inSubtree f g) (Classical.propDecidable _)) := by
  classical
  intro y8a y8b y8c y8d y8e y10
  have hne0 : Ecap ≠ 0 := by omega
  have hD : 0 < kasD Ecap := by dsimp only [kasD_eq]; omega
  have hW : 0 < kasWimm Ecap := kasWimm_pos Ecap
  have hCE : kasCarryEnd Ecap < kasWimm Ecap := kasCarryEnd_lt_kasWimm Ecap
  have hPE_ltW : kasOffPE Ecap < kasWimm Ecap := by dsimp only [kasCarryEnd_eq] at hCE; omega
  have hcube : 2 * (kasD Ecap + 1) ^ 3 < kasWimm Ecap := two_mul_cube_lt_kasWimm Ecap
  have hW2 : 2 * kasWimm Ecap ≤ kasWidth Ecap := two_mul_kasWimm_le_kasWidth Ecap
  have hW1 : kasWimm Ecap ≤ kasWidth Ecap := kasWimm_le_kasWidth Ecap
  have hD3_ltW : kasD Ecap * kasD Ecap * kasD Ecap + 2 * (kasD Ecap * Ecap) < kasWimm Ecap := by
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    dsimp only [kasD_eq] at hcube h3 ⊢; nlinarith only [hcube, h3]
  -- Carry `< kasOffPE Ecap` through 8a..8e, and `< kasCarryEnd Ecap` through 8d..8e.
  have hcarryPE : ∀ w : ℕ, (hw : w < kasOffPE Ecap) →
      y8c ⟨w, lt_of_lt_of_le (lt_trans hw hPE_ltW) hW1⟩ =
      y7b ⟨w, lt_of_lt_of_le (lt_trans hw hPE_ltW) hW1⟩ := by
    intro w hw
    have hwW : w < kasWimm Ecap := lt_trans hw hPE_ltW
    have hw' : w < kasWidth Ecap := lt_of_lt_of_le hwW hW1
    have h8a : y8a ⟨w, hw'⟩ = y7b ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap ≤ w ∧ w < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap) := by
        omega
      dsimp only [y8a, kasS8aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS8aWW_eq, kasS8aTh_eq]; simp only [hne0, hw, hnot, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y7b w hw', bool_one_le_toNat]
    have h8b : y8b ⟨w, hw'⟩ = y7b ⟨w, hw'⟩ := by
      have hnot : ¬ (kasS8bOffNS Ecap ≤ w ∧ w < kasS8bOffNS Ecap + kasD Ecap * Ecap) := by
        dsimp only [kasS8bOffNS_eq, kasS8bOffCE_eq]; omega
      dsimp only [y8b, kasS8bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS8bWW_eq, kasS8bNeg_eq]
      simp only [hne0, Or.inl hw, hnot, ↓reduceIte, decide_false, Bool.false_xor]
      rw [sum_single_fin y8a w hw', h8a, bool_one_le_toNat]
    have hnotC : ¬ (kasOffPE Ecap ≤ w ∧ w < kasCarryEnd Ecap) := by omega
    dsimp only [y8c, kasS8cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8cWW_eq, kasS8cTh_eq]; simp only [hne0, Or.inl hw, hnotC, ↓reduceIte,
      Bool.false_xor]
    rw [sum_single_fin y8b w hw', h8b, bool_one_le_toNat]
  have hcarryCE : ∀ w : ℕ, (hw : w < kasCarryEnd Ecap) →
      y10 ⟨w, lt_of_lt_of_le (lt_trans hw hCE) hW1⟩ =
      y8c ⟨w, lt_of_lt_of_le (lt_trans hw hCE) hW1⟩ := by
    intro w hw
    have hwW : w < kasWimm Ecap := lt_trans hw hCE
    have hw' : w < kasWidth Ecap := lt_of_lt_of_le hwW hW1
    have h8d : y8d ⟨w, hw'⟩ = y8c ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap ≤ w ∧ w < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap) := by
        omega
      dsimp only [y8d, kasS8dBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS8dWW_eq, kasS8dTh_eq]; simp only [hne0, hw, hnot, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y8c w hw', bool_one_le_toNat]
    have h8e : y8e ⟨w, hw'⟩ = y8c ⟨w, hw'⟩ := by
      have hnot : ¬ (kasWimm Ecap ≤ w ∧ w < kasWimm Ecap + 2 ^ kasL Ecap * kasD Ecap * kasD Ecap) :=
        by omega
      dsimp only [y8e, kasS8eBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS8eWW_eq, kasS8eTh_eq]; simp only [hne0, hw, hnot, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y8d w hw', h8d, bool_one_le_toNat]
    exact (kasImmStage_eval_bank0 y8e w hwW).trans h8e
  -- Stage 8a: `candDart[d, f, g]` (and carried unchanged through 8b, 8c).
  have hy8a_cd : ∀ d f g : Fin (kasD Ecap),
      y8a ⟨kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
        have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
        omega⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val ∧
          P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd))) := by
    intro d f g
    have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have h2 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
        kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
    set rel := (d.val * kasD Ecap + f.val) * kasD Ecap + g.val
    have hgd : rel % kasD Ecap = g.val := mul_add_mod_right g.isLt
    have hr1 : rel / kasD Ecap = d.val * kasD Ecap + f.val := mul_add_div_right hD g.isLt
    have hfd : rel / kasD Ecap % kasD Ecap = f.val := by rw [hr1]; exact mul_add_mod_right f.isLt
    have hdd : rel / kasD Ecap / kasD Ecap = d.val := by rw [hr1]; exact mul_add_div_right hD f.isLt
    have hnotPE : ¬ kasWimm Ecap + rel < kasOffPE Ecap := by omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧
        kasWimm Ecap + rel < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [y8a, kasS8aBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y7b ⟨kasWimm Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8aWW_eq, kasS8aTh_eq]
    simp only [and_self, hne0, hnotPE, hrg, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor,
      hgd, hfd, hdd]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        (((if src.val = d.val * kasD Ecap + f.val then 1 else 0) +
          (if src.val = revDartIdx d.val * kasD Ecap + g.val then 1 else 0)) +
          (if src.val = kasWimm Ecap + g.val * kasD Ecap + f.val then 1 else 0)) *
          (y7b src).toNat =
        (if src.val = d.val * kasD Ecap + f.val then 1 else 0) * (y7b src).toNat +
        (if src.val = revDartIdx d.val * kasD Ecap + g.val then 1 else 0) * (y7b src).toNat +
        (if src.val = kasWimm Ecap + g.val * kasD Ecap + f.val then 1 else 0) *
          (y7b src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hrev_lt : revDartIdx d.val < kasD Ecap := revDartIdx_lt d.isLt
    have hw1 : d.val * kasD Ecap + f.val < kasWidth Ecap := by
      have : kasD Ecap * kasD Ecap < kasWimm Ecap := by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
      omega
    have hw2 : revDartIdx d.val * kasD Ecap + g.val < kasWidth Ecap := by
      have : revDartIdx d.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
        nlinarith only [hrev_lt, g.isLt]
      have : kasD Ecap * kasD Ecap < kasWimm Ecap := by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
      omega
    have hw3 : kasWimm Ecap + g.val * kasD Ecap + f.val < kasWidth Ecap := by
      have : g.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
        nlinarith only [g.isLt, f.isLt]
      have : kasD Ecap * kasD Ecap < kasWimm Ecap := by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
      omega
    rw [sum_single_fin y7b _ hw1, sum_single_fin y7b _ hw2, sum_single_fin y7b _ hw3,
      hface d f hw1, hface ⟨revDartIdx d.val, hrev_lt⟩ g hw2]
    by_cases h1' : ∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val
    · obtain ⟨hd, hfid⟩ := h1'
      have hd' : revDartIdx d.val < 2 * P.graph.edges.length := revDartIdx_lt hd
      have hreq : dartOfIdx hd' = (dartOfIdx hd).reverse := by
        apply (Dart.indexEquiv P.graph).injective; apply Fin.ext
        change (dartOfIdx hd').index = (dartOfIdx hd).reverse.index
        rw [← revDartIdx_dart_index, dartOfIdx_index, dartOfIdx_index]
      by_cases h2' : P.rot.faceId (dartOfIdx hd).reverse = g.val
      · have hex2 : ∃ hd0 : revDartIdx d.val < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd0) = g.val := ⟨hd', by rw [hreq, h2']⟩
        have hcl := hcloser (Quotient.mk _ (dartOfIdx hd)) (Quotient.mk _ (dartOfIdx hd).reverse)
        have hcl_eq : (⟨kasWimm Ecap + g.val * kasD Ecap + f.val, hw3⟩ : Fin (kasWidth Ecap)) =
            ⟨kasWimm Ecap + faceIdOf P (Quotient.mk _ (dartOfIdx hd).reverse) * kasD Ecap +
              faceIdOf P (Quotient.mk _ (dartOfIdx hd)), by
                have := faceIdOf_lt P (Quotient.mk _ (dartOfIdx hd))
                have := faceIdOf_lt P (Quotient.mk _ (dartOfIdx hd).reverse)
                rw [faceIdOf_mk, faceIdOf_mk, hfid, h2']; exact hw3⟩ := by
          apply Fin.ext; dsimp only; rw [faceIdOf_mk, faceIdOf_mk, hfid, h2']
        rw [hcl_eq, hcl]
        have hex1 : ∃ hd0 : d.val < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd0) = f.val := ⟨hd, hfid⟩
        simp only [decide_eq_true hex1, decide_eq_true hex2, Bool.toNat_true]
        by_cases hlt : dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd))
        · have hyes : ∃ hd0 : d.val < 2 * P.graph.edges.length,
              P.rot.faceId (dartOfIdx hd0) = f.val ∧
              P.rot.faceId (dartOfIdx hd0).reverse = g.val ∧
              dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0).reverse) <
                dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0)) := ⟨hd, hfid, h2', hlt⟩
          rw [decide_eq_true hlt, decide_eq_true hyes]; decide
        · have hno : ¬ ∃ hd0 : d.val < 2 * P.graph.edges.length,
              P.rot.faceId (dartOfIdx hd0) = f.val ∧
              P.rot.faceId (dartOfIdx hd0).reverse = g.val ∧
              dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0).reverse) <
                dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0)) := fun ⟨_, _, _, h⟩ => hlt h
          rw [decide_eq_false hlt, decide_eq_false hno]; decide
      · have hno2 : ¬ ∃ hd0 : revDartIdx d.val < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd0) = g.val := by
          rintro ⟨hd0, h0⟩; exact h2' (by rw [← hreq]; exact h0)
        have hno3 : ¬ ∃ hd0 : d.val < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd0) = f.val ∧
            P.rot.faceId (dartOfIdx hd0).reverse = g.val ∧
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0).reverse) <
              dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0)) := fun ⟨_, _, h, _⟩ => h2' h
        rw [decide_eq_false hno2, decide_eq_false hno3]
        cases y7b ⟨kasWimm Ecap + g.val * kasD Ecap + f.val, hw3⟩ <;>
          cases decide (∃ hd0 : d.val < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd0) = f.val) <;> simp
    · have hno3 : ¬ ∃ hd0 : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd0) = f.val ∧
          P.rot.faceId (dartOfIdx hd0).reverse = g.val ∧
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0).reverse) <
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd0)) := fun ⟨hd0, h, _⟩ => h1' ⟨hd0, h⟩
      rw [decide_eq_false h1', decide_eq_false hno3]
      cases y7b ⟨kasWimm Ecap + g.val * kasD Ecap + f.val, hw3⟩ <;>
        cases decide (∃ hd' : revDartIdx d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd') = g.val) <;> simp
  -- Carry `candDart` unchanged through 8b and 8c.
  have hkeep_cd : ∀ d f g : Fin (kasD Ecap),
      let pos := kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val)
      have hpos : pos < kasWidth Ecap := by
        have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
        omega
      y8c ⟨pos, hpos⟩ = y8a ⟨pos, hpos⟩ := by
    intro d f g pos hpos
    have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have h2 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
        kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
    have hrg : kasWimm Ecap ≤ pos ∧ pos < kasS8bOffCE Ecap := by
      dsimp [pos]; dsimp only [kasS8bOffCE_eq]; omega
    have hnotNS : ¬ (kasS8bOffNS Ecap ≤ pos ∧ pos < kasS8bOffNS Ecap + kasD Ecap * Ecap) := by
      dsimp only [kasS8bOffNS_eq]; omega
    have hnotPE : ¬ (kasOffPE Ecap ≤ pos ∧ pos < kasCarryEnd Ecap) := by dsimp [pos]; omega
    have h8b : y8b ⟨pos, hpos⟩ = y8a ⟨pos, hpos⟩ := by
      dsimp only [y8b, kasS8bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS8bWW_eq, kasS8bNeg_eq]
      simp only [hne0, Or.inr hrg, hnotNS, ↓reduceIte, decide_false, Bool.false_xor]
      rw [sum_single_fin y8a pos hpos, bool_one_le_toNat]
    dsimp only [y8c, kasS8cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8cWW_eq, kasS8cTh_eq]
    simp only [hne0, Or.inr hrg, hnotPE, ↓reduceIte, Bool.false_xor]
    rw [sum_single_fin y8b pos hpos, h8b, bool_one_le_toNat]
  -- Stage 8b: `candEdge[f, e]` and `noSmallerCand[f, e]`.
  have hcand_iff : ∀ (f : Fin (kasD Ecap)) (e : ℕ),
      (∃ (d g : Fin (kasD Ecap)), d.val / 2 = e ∧
        ∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val ∧
          P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd))) ↔
      ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e := by
    intro f e
    constructor
    · rintro ⟨d, g, hde, hd, hfid, _, hlt⟩
      refine ⟨Quotient.mk _ (dartOfIdx hd), (faceIdOf_mk P _).trans hfid,
        by omega, decide (d.val % 2 = 1), ?_, ?_⟩
      · have heq : ((⟨e, by omega⟩, decide (d.val % 2 = 1)) : Dart P.graph) = dartOfIdx hd := by
          dsimp only [dartOfIdx_eq]; exact Prod.ext (Fin.ext hde.symm) rfl
        rw [heq]
      · have heq : ((⟨e, by omega⟩, !decide (d.val % 2 = 1)) : Dart P.graph) =
            (dartOfIdx hd).reverse := by
          unfold Dart.reverse; dsimp only [dartOfIdx_eq]; exact Prod.ext (Fin.ext hde.symm) rfl
        rw [heq]; exact hlt
    · rintro ⟨f', hf', he, b, hfb, hlt⟩
      let dt : Dart P.graph := (⟨e, he⟩, b)
      have hdt_lt : dt.index < kasD Ecap :=
        lt_of_lt_of_le (dart_index_lt dt) (by dsimp only [kasD_eq]; omega)
      have hgt_lt : P.rot.faceId dt.reverse < kasD Ecap :=
        lt_of_lt_of_le (P.rot.faceId_lt _) (by dsimp only [kasD_eq]; omega)
      refine ⟨⟨dt.index, hdt_lt⟩, ⟨P.rot.faceId dt.reverse, hgt_lt⟩, ?_, (dart_index_lt dt), ?_, ?_,
        ?_⟩
      · dsimp [dt, Dart.index]; cases b with | false => simp | true => simp; omega
      · rw [dartOfIdx_eq_of_index, ← faceIdOf_mk, hfb, hf']
      · rw [dartOfIdx_eq_of_index]
      · rw [dartOfIdx_eq_of_index, hfb]; exact hlt
  have hy8b_ce : ∀ (f : Fin (kasD Ecap)) (e : Fin Ecap),
      y8b ⟨kasS8bOffCE Ecap + f.val * Ecap + e.val, by
        have h1 : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
        dsimp only [kasS8bOffCE_eq]; omega⟩ =
        decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e.val) := by
    intro f e
    have h1 : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
    have hnot1 : ¬ (kasS8bOffCE Ecap + f.val * Ecap + e.val < kasOffPE Ecap ∨
        (kasWimm Ecap ≤ kasS8bOffCE Ecap + f.val * Ecap + e.val ∧
          kasS8bOffCE Ecap + f.val * Ecap + e.val < kasS8bOffCE Ecap)) := by
      dsimp only [kasS8bOffCE_eq]; omega
    have hrg : kasS8bOffCE Ecap ≤ kasS8bOffCE Ecap + f.val * Ecap + e.val ∧
        kasS8bOffCE Ecap + f.val * Ecap + e.val < kasS8bOffNS Ecap := by
      dsimp only [kasS8bOffNS_eq]; omega
    have hnotNS : ¬ (kasS8bOffNS Ecap ≤ kasS8bOffCE Ecap + f.val * Ecap + e.val ∧
        kasS8bOffCE Ecap + f.val * Ecap + e.val < kasS8bOffNS Ecap + kasD Ecap * Ecap) := by omega
    have hsub : kasS8bOffCE Ecap + f.val * Ecap + e.val - kasS8bOffCE Ecap =
        f.val * Ecap + e.val := by omega
    have hfd : (f.val * Ecap + e.val) / Ecap = f.val := mul_add_div_right hEcap e.isLt
    have hed : (f.val * Ecap + e.val) % Ecap = e.val := mul_add_mod_right e.isLt
    dsimp only [y8b, kasS8bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8bWW_eq, kasS8bNeg_eq]
    simp only [and_self, hne0, hnot1, hrg, hnotNS, ↓reduceIte, decide_false, Bool.false_xor, hsub,
      hfd, hed]
    apply decide_eq_decide.mpr
    rw [← hcand_iff f e.val]
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if kasWimm Ecap ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
              (src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 = e.val ∧
              (src.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val then 1 else 0) *
            (y8a src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : kasWimm Ecap ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
          (src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 = e.val ∧
          (src.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hy8at : y8a src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      have hlt3 : src.val - kasWimm Ecap < kasD Ecap * kasD Ecap * kasD Ecap := by
        have := hc.2.1; dsimp only [kasS8bOffCE_eq] at this; omega
      have hd1 : (src.val - kasWimm Ecap) / kasD Ecap < kasD Ecap * kasD Ecap :=
        Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap * kasD Ecap) (kasD Ecap) ▸ hlt3)
      let d : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap,
        Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap) (kasD Ecap) ▸ hd1)⟩
      let g : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) % kasD Ecap, Nat.mod_lt _ hD⟩
      have hlt_s : kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap +
        g.val) < kasWidth Ecap := by
        have h1' : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have h2' : (d.val * kasD Ecap + f.val) * kasD Ecap +
          g.val < kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1', g.isLt]
        omega
      have hsrc : src = ⟨kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val),
          hlt_s⟩ := by
        apply Fin.ext; dsimp [d, g]
        have e1 := Nat.div_add_mod (src.val - kasWimm Ecap) (kasD Ecap)
        have e2 := Nat.div_add_mod ((src.val - kasWimm Ecap) / kasD Ecap) (kasD Ecap)
        rw [hc.2.2.2] at e2
        have hre : src.val - kasWimm Ecap =
            ((src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap * kasD Ecap + f.val) * kasD Ecap +
              (src.val - kasWimm Ecap) % kasD Ecap := by
          rw [mul_comm ((src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap) (kasD Ecap),
            e2, mul_comm _ (kasD Ecap), e1]
        omega
      rw [hsrc, hy8a_cd d f g, decide_eq_true_eq] at hy8at
      exact ⟨d, g, hc.2.2.1, hy8at⟩
    · rintro ⟨d, g, hde, hcd⟩
      let w : Fin (kasWidth Ecap) :=
        ⟨kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
          have : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [d.isLt, f.isLt]
          have : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
              kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [this, g.isLt]
          omega⟩
      have hterm : 1 ≤ (if kasWimm Ecap ≤ w.val ∧ w.val < kasS8bOffCE Ecap ∧
          (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 = e.val ∧
          (w.val - kasWimm Ecap) / kasD Ecap % kasD Ecap =
            f.val then 1 else 0) * (y8a w).toNat := by
        have hsub : w.val - kasWimm Ecap = (d.val * kasD Ecap + f.val) * kasD Ecap + g.val :=
          Nat.add_sub_cancel_left _ _
        have hd1 : (w.val - kasWimm Ecap) / kasD Ecap = d.val * kasD Ecap + f.val := by
          rw [hsub]; exact mul_add_div_right hD g.isLt
        have hm2 : (w.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val := by
          rw [hd1]; exact mul_add_mod_right f.isLt
        have hd2 : (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = d.val := by
          rw [hd1]; exact mul_add_div_right hD f.isLt
        have hlt3 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by
          have : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [d.isLt, f.isLt]
          nlinarith only [this, g.isLt]
        have hc : kasWimm Ecap ≤ w.val ∧ w.val < kasS8bOffCE Ecap ∧
            (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 = e.val ∧
            (w.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val :=
          ⟨Nat.le_add_right _ _, by dsimp only [kasS8bOffCE_eq]; dsimp [w]; omega,
            by rw [hd2]; exact hde,
            hm2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
        dsimp only [w]; rw [hy8a_cd d f g, decide_eq_true hcd]; decide
      exact one_le_sum_of_mem w hterm
  have hy8b_ns : ∀ (f : Fin (kasD Ecap)) (e : Fin Ecap),
      y8b ⟨kasS8bOffNS Ecap + f.val * Ecap + e.val, by
        have h1 : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
        dsimp only [kasS8bOffNS_eq, kasS8bOffCE_eq]; omega⟩ =
        decide (∀ e' < e.val,
          ¬ ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e') := by
    intro f e
    have h1 : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
    have hnot1 : ¬ (kasS8bOffNS Ecap + f.val * Ecap + e.val < kasOffPE Ecap ∨
        (kasWimm Ecap ≤ kasS8bOffNS Ecap + f.val * Ecap + e.val ∧
          kasS8bOffNS Ecap + f.val * Ecap + e.val < kasS8bOffCE Ecap)) := by
      dsimp only [kasS8bOffNS_eq, kasS8bOffCE_eq]; omega
    have hnot2 : ¬ (kasS8bOffCE Ecap ≤ kasS8bOffNS Ecap + f.val * Ecap + e.val ∧
        kasS8bOffNS Ecap + f.val * Ecap + e.val < kasS8bOffNS Ecap) := by omega
    have hrg : kasS8bOffNS Ecap ≤ kasS8bOffNS Ecap + f.val * Ecap + e.val ∧
        kasS8bOffNS Ecap + f.val * Ecap + e.val < kasS8bOffNS Ecap + kasD Ecap * Ecap := by omega
    have hsub : kasS8bOffNS Ecap + f.val * Ecap + e.val - kasS8bOffNS Ecap =
        f.val * Ecap + e.val := by omega
    have hfd : (f.val * Ecap + e.val) / Ecap = f.val := mul_add_div_right hEcap e.isLt
    have hed : (f.val * Ecap + e.val) % Ecap = e.val := mul_add_mod_right e.isLt
    dsimp only [y8b, kasS8bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8bWW_eq, kasS8bNeg_eq]
    simp only [and_self, hne0, hnot1, hnot2, hrg, ↓reduceIte, decide_true, Bool.true_xor, hsub, hfd,
      hed]
    rw [Bool.not_eq_eq_eq_not, kas_not_decide]
    apply decide_eq_decide.mpr
    constructor
    · intro hge hall
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if kasWimm Ecap ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
              (src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 < e.val ∧
              (src.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val then 1 else 0) *
            (y8a src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : kasWimm Ecap ≤ src.val ∧ src.val < kasS8bOffCE Ecap ∧
          (src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 < e.val ∧
          (src.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hy8at : y8a src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      have hlt3 : src.val - kasWimm Ecap < kasD Ecap * kasD Ecap * kasD Ecap := by
        have := hc.2.1; dsimp only [kasS8bOffCE_eq] at this; omega
      have hd1 : (src.val - kasWimm Ecap) / kasD Ecap < kasD Ecap * kasD Ecap :=
        Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap * kasD Ecap) (kasD Ecap) ▸ hlt3)
      let d : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap,
        Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap) (kasD Ecap) ▸ hd1)⟩
      let g : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) % kasD Ecap, Nat.mod_lt _ hD⟩
      have hlt_s : kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap +
        g.val) < kasWidth Ecap := by
        have h1' : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have h2' : (d.val * kasD Ecap + f.val) * kasD Ecap +
          g.val < kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1', g.isLt]
        omega
      have hsrc : src = ⟨kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val),
          hlt_s⟩ := by
        apply Fin.ext; dsimp [d, g]
        have e1 := Nat.div_add_mod (src.val - kasWimm Ecap) (kasD Ecap)
        have e2 := Nat.div_add_mod ((src.val - kasWimm Ecap) / kasD Ecap) (kasD Ecap)
        rw [hc.2.2.2] at e2
        have hre : src.val - kasWimm Ecap =
            ((src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap * kasD Ecap + f.val) * kasD Ecap +
              (src.val - kasWimm Ecap) % kasD Ecap := by
          rw [mul_comm ((src.val - kasWimm Ecap) / kasD Ecap / kasD Ecap) (kasD Ecap),
            e2, mul_comm _ (kasD Ecap), e1]
        omega
      rw [hsrc, hy8a_cd d f g, decide_eq_true_eq] at hy8at
      exact hall (d.val / 2) hc.2.2.1 ((hcand_iff f (d.val / 2)).mp ⟨d, g, rfl, hy8at⟩)
    · intro hnot; push Not at hnot
      obtain ⟨e', he'_lt, hcand⟩ := hnot
      obtain ⟨d, g, hde, hcd⟩ := (hcand_iff f e').mpr hcand
      let w : Fin (kasWidth Ecap) :=
        ⟨kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
          have : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [d.isLt, f.isLt]
          have : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
              kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [this, g.isLt]
          omega⟩
      have hterm : 1 ≤ (if kasWimm Ecap ≤ w.val ∧ w.val < kasS8bOffCE Ecap ∧
          (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 < e.val ∧
          (w.val - kasWimm Ecap) / kasD Ecap % kasD Ecap =
            f.val then 1 else 0) * (y8a w).toNat := by
        have hsub : w.val - kasWimm Ecap = (d.val * kasD Ecap + f.val) * kasD Ecap + g.val :=
          Nat.add_sub_cancel_left _ _
        have hd1 : (w.val - kasWimm Ecap) / kasD Ecap = d.val * kasD Ecap + f.val := by
          rw [hsub]; exact mul_add_div_right hD g.isLt
        have hm2 : (w.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val := by
          rw [hd1]; exact mul_add_mod_right f.isLt
        have hd2 : (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap = d.val := by
          rw [hd1]; exact mul_add_div_right hD f.isLt
        have hlt3 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by
          have : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [d.isLt, f.isLt]
          nlinarith only [this, g.isLt]
        have hc : kasWimm Ecap ≤ w.val ∧ w.val < kasS8bOffCE Ecap ∧
            (w.val - kasWimm Ecap) / kasD Ecap / kasD Ecap / 2 < e.val ∧
            (w.val - kasWimm Ecap) / kasD Ecap % kasD Ecap = f.val :=
          ⟨Nat.le_add_right _ _, by dsimp only [kasS8bOffCE_eq]; dsimp [w]; omega,
            by rw [hd2, hde]; exact he'_lt, hm2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
        dsimp only [w]; rw [hy8a_cd d f g, decide_eq_true hcd]; decide
      exact one_le_sum_of_mem w hterm
  -- Stage 8c: `parentEdge[f, e]` in Slot D!
  have hy8c_pe : ∀ (f : Fin (kasD Ecap)) (e : Fin Ecap),
      y8c ⟨kasOffPE Ecap + f.val * Ecap + e.val, by
        have : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
        dsimp only [kasCarryEnd_eq] at hCE; omega⟩ =
        decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          ∃ he : e.val < P.graph.edges.length,
            (detBfsDualSpanningForest P).parentEdge f' = some ⟨e.val, he⟩) := by
    intro f e
    have h1 : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
    have hnot1 : ¬ (kasOffPE Ecap + f.val * Ecap + e.val < kasOffPE Ecap ∨
        (kasWimm Ecap ≤ kasOffPE Ecap + f.val * Ecap + e.val ∧
          kasOffPE Ecap + f.val * Ecap + e.val < kasS8bOffCE Ecap)) := by
      dsimp only [kasCarryEnd_eq] at hCE; omega
    have hrg : kasOffPE Ecap ≤ kasOffPE Ecap + f.val * Ecap + e.val ∧
        kasOffPE Ecap + f.val * Ecap + e.val < kasCarryEnd Ecap := by
      dsimp only [kasCarryEnd_eq]; omega
    have hsub : kasOffPE Ecap + f.val * Ecap + e.val - kasOffPE Ecap = f.val * Ecap + e.val := by
      omega
    dsimp only [y8c, kasS8cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8cWW_eq, kasS8cTh_eq]
    simp only [and_self, hne0, hnot1, hrg, ↓reduceIte, Bool.false_xor, hsub]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        ((if src.val = kasS8bOffCE Ecap + (f.val * Ecap + e.val) then 1 else 0) +
          (if src.val = kasS8bOffNS Ecap + (f.val * Ecap +
            e.val) then 1 else 0)) * (y8b src).toNat =
        (if src.val = kasS8bOffCE Ecap + (f.val * Ecap + e.val) then 1 else 0) * (y8b src).toNat +
        (if src.val = kasS8bOffNS Ecap + (f.val * Ecap + e.val) then 1 else 0) * (y8b src).toNat :=
      fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib]
    have hw1 : kasS8bOffCE Ecap + (f.val * Ecap + e.val) < kasWidth Ecap := by
      dsimp only [kasS8bOffCE_eq]; omega
    have hw2 : kasS8bOffNS Ecap + (f.val * Ecap + e.val) < kasWidth Ecap := by
      dsimp only [kasS8bOffNS_eq, kasS8bOffCE_eq]; omega
    have ha1 : (⟨kasS8bOffCE Ecap + (f.val * Ecap + e.val), hw1⟩ : Fin (kasWidth Ecap)) =
        ⟨kasS8bOffCE Ecap + f.val * Ecap + e.val, by dsimp only [kasS8bOffCE_eq]; omega⟩ :=
      Fin.ext (by dsimp; omega)
    have ha2 : (⟨kasS8bOffNS Ecap + (f.val * Ecap + e.val), hw2⟩ : Fin (kasWidth Ecap)) =
        ⟨kasS8bOffNS Ecap + f.val * Ecap +
          e.val, by dsimp only [kasS8bOffNS_eq, kasS8bOffCE_eq]; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [sum_single_fin y8b _ hw1, sum_single_fin y8b _ hw2, ha1, ha2, hy8b_ce f e, hy8b_ns f e]
    have hiff : ((∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e.val) ∧
        (∀ e' < e.val, ¬ ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e')) ↔
        (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          ∃ he : e.val < P.graph.edges.length,
            (detBfsDualSpanningForest P).parentEdge f' = some ⟨e.val, he⟩) := by
      constructor
      · rintro ⟨⟨f', hf', hcand⟩, hmin⟩
        refine ⟨f', hf', hcand.1, ?_⟩
        rw [detBfsDualSpanningForest_parentEdge_eq_some_iff]
        exact ⟨hcand, fun e' he' hc' => hmin e' he' ⟨f', hf', hc'⟩⟩
      · rintro ⟨f', hf', he, hpe⟩
        rw [detBfsDualSpanningForest_parentEdge_eq_some_iff] at hpe
        refine ⟨⟨f', hf', hpe.1⟩, fun e' he' ⟨f'', hf'', hc''⟩ => ?_⟩
        have hfeq := faceIdOf_injective P (hf''.trans hf'.symm)
        exact hpe.2 e' he' (hfeq ▸ hc'')
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← hiff]
    by_cases ha : ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e.val
    · by_cases hb : ∀ e' < e.val,
        ¬ ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e'
      · rw [decide_eq_true ha, decide_eq_true hb]
        exact ⟨fun _ => ⟨ha, hb⟩, fun _ => by decide⟩
      · rw [decide_eq_true ha, decide_eq_false hb]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 hb⟩
    · simp only [ha, decide_false, Bool.toNat_false, zero_add, false_and, iff_false, not_le]
      cases decide (∀ e' < e.val,
        ¬ ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧ IsParentEdgeCand P f' e') <;> decide
  -- Stage 8d: `parentDart[d, f, g]`.
  have hy8d_pd : ∀ d f g : Fin (kasD Ecap),
      y8d ⟨kasWimm Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
        have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
        omega⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val ∧
          P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd)) ∧
          (detBfsDualSpanningForest P).parentEdge (Quotient.mk _ (dartOfIdx hd)) =
            some (dartOfIdx hd).1) := by
    intro d f g
    have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have h2 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
        kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
    set rel := (d.val * kasD Ecap + f.val) * kasD Ecap + g.val
    have hr1 : rel / kasD Ecap = d.val * kasD Ecap + f.val := mul_add_div_right hD g.isLt
    have hfd : rel / kasD Ecap % kasD Ecap = f.val := by rw [hr1]; exact mul_add_mod_right f.isLt
    have hdd : rel / kasD Ecap / kasD Ecap = d.val := by rw [hr1]; exact mul_add_div_right hD f.isLt
    have hnotCE : ¬ kasWimm Ecap + rel < kasCarryEnd Ecap := by omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧
        kasWimm Ecap + rel < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [y8d, kasS8dBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y8c ⟨kasWimm Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8dWW_eq, kasS8dTh_eq]
    simp only [and_self, hne0, hnotCE, hrg, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor,
      hfd, hdd]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        ((if src.val = kasOffPE Ecap + f.val * Ecap + d.val / 2 then 1 else 0) +
          (if src.val = kasWimm Ecap + rel then 1 else 0)) * (y8c src).toNat =
        (if src.val = kasOffPE Ecap + f.val * Ecap + d.val / 2 then 1 else 0) * (y8c src).toNat +
        (if src.val = kasWimm Ecap + rel then 1 else 0) * (y8c src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib]
    have he_lt : d.val / 2 < Ecap := by have := d.isLt; dsimp only [kasD_eq] at this; omega
    have hw1 : kasOffPE Ecap + f.val * Ecap + d.val / 2 < kasWidth Ecap := by
      have : f.val * Ecap + d.val / 2 < kasD Ecap * Ecap := by nlinarith only [f.isLt, he_lt]
      dsimp only [kasCarryEnd_eq] at hCE; omega
    have hw2 : kasWimm Ecap + rel < kasWidth Ecap := by omega
    rw [sum_single_fin y8c _ hw1, sum_single_fin y8c _ hw2, hy8c_pe f ⟨d.val / 2, he_lt⟩]
    dsimp only [rel]; rw [hkeep_cd d f g, hy8a_cd d f g]
    have hiff : ((∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
            ∃ he : d.val / 2 < P.graph.edges.length,
              (detBfsDualSpanningForest P).parentEdge f' = some ⟨d.val / 2, he⟩) ∧
          (∃ hd : d.val < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd) = f.val ∧
            P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
              dualBfsDepth P (Quotient.mk _ (dartOfIdx hd)))) ↔
        (∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val ∧
          P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
            dualBfsDepth P (Quotient.mk _ (dartOfIdx hd)) ∧
          (detBfsDualSpanningForest P).parentEdge (Quotient.mk _ (dartOfIdx hd)) =
            some (dartOfIdx hd).1) := by
      constructor
      · rintro ⟨⟨f', hf', he, hpe⟩, ⟨hd, hfid, hgid, hlt⟩⟩
        have hfeq : f' = Quotient.mk _ (dartOfIdx hd) :=
          faceIdOf_injective P (hf'.trans ((faceIdOf_mk P _).trans hfid).symm)
        refine ⟨hd, hfid, hgid, hlt, ?_⟩
        rw [← hfeq, hpe]; rfl
      · rintro ⟨hd, hfid, hgid, hlt, hpe⟩
        exact ⟨⟨Quotient.mk _ (dartOfIdx hd), (faceIdOf_mk P _).trans hfid, by omega, hpe⟩,
          ⟨hd, hfid, hgid, hlt⟩⟩
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← hiff]
    by_cases ha : ∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
        ∃ he : d.val / 2 < P.graph.edges.length,
          (detBfsDualSpanningForest P).parentEdge f' = some ⟨d.val / 2, he⟩
    · by_cases hb : ∃ hd : d.val < 2 * P.graph.edges.length,
        P.rot.faceId (dartOfIdx hd) = f.val ∧
        P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
        dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd))
      · simp [ha, hb]
      · simp [ha, hb]
    · simp only [ha, decide_false, Bool.toNat_false, zero_add, false_and, iff_false, not_le]
      cases decide (∃ hd : d.val < 2 * P.graph.edges.length,
        P.rot.faceId (dartOfIdx hd) = f.val ∧
        P.rot.faceId (dartOfIdx hd).reverse = g.val ∧
        dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
          dualBfsDepth P (Quotient.mk _ (dartOfIdx hd))) <;> decide
  -- Stage 8e: bank 1 encodes `boolPowBank (kasParentFaceMat P) (kasL Ecap) (kasD Ecap)`.
  have hy8e_bank :
      EncodesBoolBank (boolPowBank (kasParentFaceMat (Ecap := Ecap) P) (kasL Ecap) (kasD Ecap))
      fun i : Fin (kasWimm Ecap) => y8e ⟨kasWimm Ecap + (0 * kasWimm Ecap + i.val), by
        have := i.isLt; omega⟩ := by
    intro q g f hbw
    have hbw_lt : boolMatWire (kasD Ecap) q.val g.val f.val <
        2 ^ kasL Ecap * kasD Ecap * kasD Ecap := by
      dsimp only [boolMatWire_eq]
      have h1 : q.val * kasD Ecap + g.val < 2 ^ kasL Ecap * kasD Ecap := by
        nlinarith only [q.isLt, g.isLt]
      nlinarith only [h1, f.isLt]
    obtain ⟨hq_d, hg_d, hf_d⟩ := boolMatWire_decode (q := q.val) g.isLt f.isLt
    have hnotCE : ¬ kasWimm Ecap + boolMatWire (kasD Ecap) q.val g.val f.val <
        kasCarryEnd Ecap := by omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + boolMatWire (kasD Ecap) q.val g.val f.val ∧
        kasWimm Ecap + boolMatWire (kasD Ecap) q.val g.val f.val <
        kasWimm Ecap + 2 ^ kasL Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [y8e, kasS8eBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS8eWW_eq, kasS8eTh_eq, boolPowBank_apply]
    simp only [and_self, zero_mul, zero_add, hne0, hnotCE, hrg, Nat.add_sub_cancel_left, ↓reduceIte,
      Bool.false_xor, hf_d, hg_d, hq_d]
    by_cases hgf : g.val = f.val
    · have hfin : g = f := Fin.ext hgf
      subst hfin
      by_cases hqD : q.val < kasD Ecap <;> simp [hqD, boolReflMat_apply, boolMatOne_apply]
    · have hfin : g ≠ f := fun h => hgf (congrArg Fin.val h)
      have hne : g.val ≠ f.val := hgf
      by_cases hqD : q.val < kasD Ecap
      · simp only [hqD, hgf, eq_true hne, hfin, true_and, ↓reduceIte, boolReflMat_apply,
          decide_false, Bool.false_or]
        dsimp only [kasParentFaceMat_apply]
        apply decide_eq_decide.mpr
        constructor
        · intro hge
          have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
              (if kasWimm Ecap ≤ src.val ∧
                src.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
                  (src.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = g.val * kasD Ecap + f.val
                then 1 else 0) * (y8d src).toNat := by omega
          obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
          have hc : kasWimm Ecap ≤ src.val ∧
              src.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
              (src.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = g.val * kasD Ecap + f.val := by
            by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
          have hy8dt : y8d src = true := by
            by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
          have hlt3 : src.val - kasWimm Ecap < kasD Ecap * (kasD Ecap * kasD Ecap) := by
            have h1 := hc.1; have h2 := hc.2.1
            have ha : kasD Ecap * kasD Ecap * kasD Ecap =
                kasD Ecap * (kasD Ecap * kasD Ecap) := by ring
            omega
          let d : Fin (kasD Ecap) := ⟨(src.val - kasWimm Ecap) / (kasD Ecap * kasD Ecap),
            Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap) (kasD Ecap * kasD Ecap) ▸ hlt3)⟩
          have hlt_s : kasWimm Ecap + ((d.val * kasD Ecap + g.val) * kasD Ecap +
            f.val) < kasWidth Ecap := by
            have h1' : d.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
              nlinarith only [d.isLt, g.isLt]
            have h2' : (d.val * kasD Ecap + g.val) * kasD Ecap +
              f.val < kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1', f.isLt]
            omega
          have hsrc : src = ⟨kasWimm Ecap + ((d.val * kasD Ecap + g.val) * kasD Ecap + f.val),
              hlt_s⟩ := by
            apply Fin.ext; dsimp [d]
            have e1 := Nat.div_add_mod (src.val - kasWimm Ecap) (kasD Ecap * kasD Ecap)
            rw [hc.2.2] at e1
            have hmul : (src.val - kasWimm Ecap) / (kasD Ecap * kasD Ecap) *
                (kasD Ecap * kasD Ecap) + (g.val * kasD Ecap + f.val) =
                ((src.val - kasWimm Ecap) / (kasD Ecap * kasD Ecap) * kasD Ecap + g.val) *
                  kasD Ecap + f.val := by ring
            rw [mul_comm (kasD Ecap * kasD Ecap)] at e1; omega
          rw [hsrc, hy8d_pd d g f, decide_eq_true_eq] at hy8dt
          obtain ⟨hd, hgid, hfid, hlt, hpe⟩ := hy8dt
          refine ⟨Quotient.mk _ (dartOfIdx hd), Quotient.mk _ (dartOfIdx hd).reverse,
            (faceIdOf_mk P _).trans hgid, (faceIdOf_mk P _).trans hfid, ?_⟩
          rw [detBfsDualSpanningForest_parentFace_eq_some_iff]
          exact ⟨(dartOfIdx hd).1, hpe, (dartOfIdx hd).2, rfl, rfl, hlt⟩
        · rintro ⟨g', f', hg', hf', hpf⟩
          rw [detBfsDualSpanningForest_parentFace_eq_some_iff] at hpf
          obtain ⟨e, hpe, b, hgb, hfb, hlt⟩ := hpf
          let dt : Dart P.graph := (e, b)
          have hdt_lt : dt.index < kasD Ecap :=
            lt_of_lt_of_le (dart_index_lt dt) (by dsimp only [kasD_eq]; omega)
          let w : Fin (kasWidth Ecap) :=
            ⟨kasWimm Ecap + ((dt.index * kasD Ecap + g.val) * kasD Ecap + f.val), by
              have : dt.index * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
                nlinarith only [hdt_lt, g.isLt]
              have : (dt.index * kasD Ecap + g.val) * kasD Ecap + f.val <
                  kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [this, f.isLt]
              omega⟩
          have hterm : 1 ≤ (if kasWimm Ecap ≤ w.val ∧
              w.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
              (w.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = g.val * kasD Ecap + f.val
              then 1 else 0) * (y8d w).toNat := by
            have h1 : g.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
              nlinarith only [g.isLt, f.isLt]
            have hlt3 : (dt.index * kasD Ecap + g.val) * kasD Ecap + f.val <
                kasD Ecap * kasD Ecap * kasD Ecap := by
              have : dt.index * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
                nlinarith only [hdt_lt, g.isLt]
              nlinarith only [this, f.isLt]
            have hmod : ((dt.index * kasD Ecap + g.val) * kasD Ecap + f.val) %
                (kasD Ecap * kasD Ecap) = g.val * kasD Ecap + f.val := by
              rw [show (dt.index * kasD Ecap + g.val) * kasD Ecap + f.val =
                dt.index * (kasD Ecap * kasD Ecap) + (g.val * kasD Ecap + f.val) by ring]
              exact mul_add_mod_right h1
            have hc : kasWimm Ecap ≤ w.val ∧
                w.val < kasWimm Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
                (w.val - kasWimm Ecap) % (kasD Ecap * kasD Ecap) = g.val * kasD Ecap + f.val :=
              ⟨Nat.le_add_right _ _, by dsimp [w]; omega, by
                dsimp [w]; rw [Nat.add_sub_cancel_left]; exact hmod⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
            dsimp only [w]; rw [hy8d_pd ⟨dt.index, hdt_lt⟩ g f]
            have hok : ∃ hd : dt.index < 2 * P.graph.edges.length,
                P.rot.faceId (dartOfIdx hd) = g.val ∧
                P.rot.faceId (dartOfIdx hd).reverse = f.val ∧
                dualBfsDepth P (Quotient.mk _ (dartOfIdx hd).reverse) <
                  dualBfsDepth P (Quotient.mk _ (dartOfIdx hd)) ∧
                (detBfsDualSpanningForest P).parentEdge (Quotient.mk _ (dartOfIdx hd)) =
                  some (dartOfIdx hd).1 := by
              refine ⟨(dart_index_lt dt), ?_, ?_, ?_, ?_⟩
              · rw [dartOfIdx_eq_of_index, ← faceIdOf_mk, hgb, hg']
              · rw [dartOfIdx_eq_of_index, ← faceIdOf_mk, show dt.reverse = (e, !b) from rfl, hfb,
                  hf']
              · rw [dartOfIdx_eq_of_index, hgb, show dt.reverse = (e, !b) from rfl, hfb]; exact hlt
              · rw [dartOfIdx_eq_of_index, hgb]; exact hpe
            rw [decide_eq_true hok]; decide
          exact one_le_sum_of_mem w hterm
      · simp [hqD, hgf, hfin, boolMatOne_apply]
  -- Stage 10 (`kasImmStage`): leaves Slots C, D intact and computes `inSubtree[g, f]`.
  refine ⟨fun f hlt => ?_, fun f e hlt => ?_, fun f g => ?_⟩
  · have hltPE : kasOffEven Ecap + f.val < kasOffPE Ecap := by
      dsimp only [kasOffEven_eq, kasOffPE_eq]; omega
    have hltCE : kasOffEven Ecap + f.val < kasCarryEnd Ecap := by dsimp only [kasCarryEnd_eq]; omega
    exact (hcarryCE _ hltCE).trans ((hcarryPE _ hltPE).trans (heven f hlt))
  · have hltCE : kasOffPE Ecap + f.val * Ecap + e.val < kasCarryEnd Ecap := by
      have : f.val * Ecap + e.val < kasD Ecap * Ecap := by nlinarith only [f.isLt, e.isLt]
      dsimp only [kasCarryEnd_eq]; omega
    exact (hcarryCE _ hltCE).trans ((hy8c_pe f e).trans (decide_eq_decide.mpr Iff.rfl))
  · intro fi gi
    have himm := kasImmStage_eval_copy hEcap y8e ⟨0, Nat.succ_pos _⟩ _ hy8e_bank gi fi
    simp only [zero_mul, add_zero] at himm
    dsimp only [y10]
    rw [himm, Bool.eq_iff_iff, decide_eq_true_eq,
      boolMatListProd_powBank_eq_true_iff _ (kasD_lt_two_pow_kasL Ecap).le,
      exists_boolStepPath_iff_reflTransGen _ le_rfl]
    exact kasParentFaceMat_reflTransGen_iff P hE f g


end Papers.arxiv_2512_09374
