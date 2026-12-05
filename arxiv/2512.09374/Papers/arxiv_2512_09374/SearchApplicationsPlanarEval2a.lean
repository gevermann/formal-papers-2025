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

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarEval1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Planar Matching `TC¹` Stages 5a–5b Semantic Evaluation

Evaluates stages 5a (`plS5aUniform`) and 5b (`plS5bUniform`) of the planar matching `TC¹` circuit
on any valid planar query word, providing the literal-expanded, component-size, edge-exponent,
threshold, red-budget, endpoint, and orientation wires consumed by stages 5c–6.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Cslib.Complexity.Graph Polynomial Matrix

section PlanarCircuitEval5ab

private theorem plS5a_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : ℕ) (hdst : dst < plWtot cW isRB L) :
    ((plS5aUniform cW isRB).block L).eval x ⟨dst, hdst⟩ =
      xor (plS5aNeg cW isRB L dst) (decide (plS5aTh cW isRB L dst ≤
        ∑ src : Fin (plWtot cW isRB L), plS5aWW cW isRB L dst src.val * (x src).toNat)) := by
  rw [plS5aUniform_block]
  exact LayeredBlock.eval_oneLayer _ _ _ _ _ x ⟨dst, hdst⟩

private theorem plS5b_eval_apply (cW : ℕ) (isRB : Bool) (L : ℕ)
    (x : Fin (plWtot cW isRB L) → Bool) (dst : ℕ) (hdst : dst < plWtot cW isRB L) :
    ((plS5bUniform cW isRB).block L).eval x ⟨dst, hdst⟩ =
      xor false (decide (plS5bTh cW isRB L dst ≤
        ∑ src : Fin (plWtot cW isRB L), plS5bWW cW isRB L dst src.val * (x src).toNat)) := by
  rw [plS5bUniform_block]
  exact LayeredBlock.eval_oneLayer _ _ _ _ _ x ⟨dst, hdst⟩

/-- Wire vector after Stages 1–4 of the planar matching `TC^1` pipeline on query word `w`. -/
abbrev plStage4Vec (cW : ℕ) (isRB : Bool) (w : List Bool) :
    Fin (plWtot cW isRB w.length) → Bool :=
  let L := w.length
  let x0 : Fin (plWtot cW isRB L) → Bool := fun r => if h : r.val < L then w[r.val]'h else false
  ((plS4Uniform cW isRB).block L).eval (((plS3bUniform cW isRB).block L).eval
    (((plS3aUniform cW isRB).block L).eval (((plS2Uniform cW isRB).block L).eval
      (((plS1Uniform cW isRB).block L).eval x0))))

/-- Wire vector after Stage 5a of the planar matching `TC^1` pipeline on query word `w`. -/
abbrev plStage5aVec (cW : ℕ) (isRB : Bool) (w : List Bool) :
    Fin (plWtot cW isRB w.length) → Bool :=
  ((plS5aUniform cW isRB).block w.length).eval (plStage4Vec cW isRB w)

/-- Wire vector after Stage 5b of the planar matching `TC^1` pipeline on query word `w`. -/
abbrev plStage5bVec (cW : ℕ) (isRB : Bool) (w : List Bool) :
    Fin (plWtot cW isRB w.length) → Bool :=
  ((plS5bUniform cW isRB).block w.length).eval (plStage5aVec cW isRB w)

theorem pl_eval_stage5a {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let x4 : Fin Wtot → Bool := plStage4Vec cW isRB w
    let x5a : Fin Wtot → Bool := plStage5aVec cW isRB w
    (∀ (k : ℕ) (hk : k < L + planarEcap m),
      (∀ h0 : 2 * k < Wtot, x5a ⟨2 * k, h0⟩ = x4 ⟨k, by
        have := (plWtot_all_bounds cW isRB L).2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
          plOff5Ge_eq] at this
        have hEL : plEcapL cW isRB L = planarEcap m := by
          dsimp only [plEcapL_eq]; rw [(planar_stages14_eval hw).1]
        rw [hEL] at this; omega⟩) ∧
      (∀ h1 : 2 * k + 1 < Wtot, x5a ⟨2 * k + 1, h1⟩ = !(x4 ⟨k, by
        have := (plWtot_all_bounds cW isRB L).2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
          plOff5Ge_eq] at this
        have hEL : plEcapL cW isRB L = planarEcap m := by
          dsimp only [plEcapL_eq]; rw [(planar_stages14_eval hw).1]
        rw [hEL] at this; omega⟩))) ∧
    (∀ (u : Fin (2 * m)) (c : Fin (m + 1)),
      (∀ hge : plOff5Ge cW isRB L + (u.val * (m + 1) + c.val) < Wtot,
        x5a ⟨plOff5Ge cW isRB L + (u.val * (m + 1) + c.val), hge⟩ =
          decide (2 * c.val ≤ (P.graph.componentVertexSet u.val).card)) ∧
      (∀ hle : plOff5Le cW isRB L + (u.val * (m + 1) + c.val) < Wtot,
        x5a ⟨plOff5Le cW isRB L + (u.val * (m + 1) + c.val), hle⟩ =
          decide ((P.graph.componentVertexSet u.val).card ≤ 2 * c.val))) := by
  classical
  intro L Wtot x4 x5a
  let x0 : Fin Wtot → Bool := fun r => if h : r.val < L then w[r.val]'h else false
  obtain ⟨hmL', _, _, hx4_reach'⟩ := planar_stages14_eval hw
  have hmL : plML cW isRB L = m := hmL'
  have hx4_reach : ∀ (u v : Fin (2 * m))
      (huv : L + planarEcap m + (u.val * (2 * m) + v.val) < Wtot),
      x4 ⟨L + planarEcap m + (u.val * (2 * m) + v.val), huv⟩ =
        decide (RotationCertificate.SameComponent P.graph u.val v.val) := hx4_reach'
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hW_all := plWtot_all_bounds cW isRB L
  have hcomp_sum : ∀ u : Fin (2 * m),
      (∑ v : Fin (2 * m), (x4 ⟨L + planarEcap m + (u.val * (2 * m) + v.val), by
        have h1 := Nat.mul_le_mul_right (2 * m) u.isLt; rw [Nat.succ_mul] at h1
        have hbi := boolMatWire_lt (s := 2 * m) (L := plLreachL cW isRB L) (q := 0) (by positivity)
          u.isLt v.isLt
        dsimp only [boolMatWire_eq] at hbi; simp only [zero_mul, zero_add] at hbi
        have := hW_all.2.2.1; dsimp only [plS3bEnd_eq] at this; rw [hEL,
          hVL] at this; omega⟩).toNat) =
      (P.graph.componentVertexSet u.val).card := by
    intro u
    have heq : (∑ v : Fin (2 * m),
      (decide (RotationCertificate.SameComponent P.graph u.val v.val)).toNat) =
        (P.graph.componentVertexSet u.val).card := by
      have h1 : (∑ v : Fin (2 * m),
        (decide (RotationCertificate.SameComponent P.graph u.val v.val)).toNat) =
          (Finset.univ.filter fun v : Fin (2 * m) =>
            RotationCertificate.SameComponent P.graph u.val v.val).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : RotationCertificate.SameComponent P.graph u.val v.val <;> simp [h]
      rw [h1]
      refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ?_)
      · exact Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (by rw [P.vertices_eq, List.mem_range]; exact v.isLt),
           (Finset.mem_filter.mp hv).2⟩
      · have hxlt : x < 2 * m := by
          have := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
          rwa [P.vertices_eq, List.mem_range] at this
        exact ⟨⟨x, hxlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
          rfl⟩
    rw [← heq]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hx4_reach u v]
  constructor
  · intro k hk
    have hge_W : 2 * (L + planarEcap m) ≤ Wtot := by
      have := hW_all.2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
        plOff5Ge_eq] at this; rw [hEL] at this; omega
    constructor
    · intro h0
      have hlt : 2 * k < plOff5Ge cW isRB L := by dsimp only [plOff5Ge_eq]; rw [hEL]; omega
      dsimp only [x5a, plStage5aVec]; rw [plS5a_eval_apply]
      have hneg : plS5aNeg cW isRB L (2 * k) = false := by dsimp only [plS5aNeg_eq]; simp [hlt]
      have hth : plS5aTh cW isRB L (2 * k) = 1 := by dsimp only [plS5aTh_eq]; simp [hlt]
      have hww : ∀ src : Fin (plWtot cW isRB L), plS5aWW cW isRB L (2 * k) src.val =
          if src.val = k then 1 else 0 := fun src => by dsimp only [plS5aWW_eq]; simp [hlt]
      rw [hneg, Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
      rw [pl_sum_single ⟨k, by omega⟩ x4]; cases x4 ⟨k, by omega⟩ <;> rfl
    · intro h1
      have hlt : 2 * k + 1 < plOff5Ge cW isRB L := by dsimp only [plOff5Ge_eq]; rw [hEL]; omega
      dsimp only [x5a, plStage5aVec]; rw [plS5a_eval_apply]
      have hneg : plS5aNeg cW isRB L (2 * k + 1) = true := by dsimp only [plS5aNeg_eq]; simp [hlt]
      have hth : plS5aTh cW isRB L (2 * k + 1) = 1 := by dsimp only [plS5aTh_eq]; simp [hlt]
      have hww : ∀ src : Fin (plWtot cW isRB L), plS5aWW cW isRB L (2 * k + 1) src.val =
          if src.val = k then 1 else 0 := fun src => by
        dsimp only [plS5aWW_eq]; simp [hlt, show (2 * k + 1) / 2 = k by omega]
      rw [hneg, Bool.true_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
      rw [pl_sum_single ⟨k, by omega⟩ x4]; cases x4 ⟨k, by omega⟩ <;> rfl
  · intro u c
    have hrel_lt : u.val * (m + 1) + c.val < 2 * m * (m + 1) := by
      have h1 := Nat.mul_le_mul_right (m + 1) u.isLt; rw [Nat.succ_mul] at h1; omega
    have hdiv : (u.val * (m + 1) + c.val) / (m + 1) = u.val := by
      rw [mul_comm u.val, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt c.isLt, add_zero]
    have hmod : (u.val * (m + 1) + c.val) % (m + 1) = c.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    have hsum_u : (∑ src : Fin Wtot,
        (if L + planarEcap m + u.val * (2 * m) ≤ src.val ∧
            src.val < L + planarEcap m + (u.val + 1) * (2 * m) then 1 else 0) * (x4 src).toNat) =
        (P.graph.componentVertexSet u.val).card := by
      rw [← hcomp_sum u]
      let g : Fin (2 * m) → Fin Wtot := fun v =>
        ⟨L + planarEcap m + (u.val * (2 * m) + v.val), by
          have h1 := Nat.mul_le_mul_right (2 * m) u.isLt; rw [Nat.succ_mul] at h1
          have hbi := boolMatWire_lt (s := 2 * m) (L := plLreachL cW isRB L) (q := 0)
            (by positivity) u.isLt v.isLt
          dsimp only [boolMatWire_eq] at hbi; simp only [zero_mul, zero_add] at hbi
          have := hW_all.2.2.1; dsimp only [plS3bEnd_eq] at this; rw [hEL, hVL] at this; omega⟩
      have hginj : Function.Injective g := fun a b h => Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
      · rw [Finset.sum_image (fun a _ b _ h => hginj h)]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hrg : L + planarEcap m + u.val * (2 * m) ≤ (g v).val ∧
            (g v).val < L + planarEcap m + (u.val + 1) * (2 * m) := by
          dsimp only [g]; rw [Nat.add_mul, one_mul]; omega
        rw [ite_eq_left hrg, one_mul]
      · intro src _ hnot
        by_cases hrg : L + planarEcap m + u.val * (2 * m) ≤ src.val ∧
            src.val < L + planarEcap m + (u.val + 1) * (2 * m)
        · exfalso; apply hnot
          have hvlt : src.val - (L + planarEcap m + u.val * (2 * m)) < 2 * m := by
            rw [Nat.add_mul, one_mul] at hrg; omega
          exact Finset.mem_image.mpr ⟨⟨src.val - (L + planarEcap m + u.val * (2 * m)), hvlt⟩,
            Finset.mem_univ _, Fin.ext (by dsimp only [g]; omega)⟩
        · simp [hrg]
    constructor
    · intro hge
      set dst := plOff5Ge cW isRB L + (u.val * (m + 1) + c.val)
      have hge1 : ¬ dst < plOff5Ge cW isRB L := by omega
      have hltLe : dst < plOff5Le cW isRB L := by
        unfold dst; dsimp only [plOff5Le_eq]; rw [hVL, hmL]; omega
      have hltEnd : dst < plS5aEnd cW isRB L := by
        unfold dst; dsimp only [plS5aEnd_eq, plOff5Le_eq]; rw [hVL, hmL]; omega
      have hsub : dst - plOff5Ge cW isRB L = u.val * (m + 1) + c.val := by omega
      dsimp only [x5a, plStage5aVec]; rw [plS5a_eval_apply]
      have hneg : plS5aNeg cW isRB L dst = false := by
        dsimp only [plS5aNeg_eq]; simp [hge1, show ¬ plOff5Le cW isRB L ≤ dst by omega]
      have hth : plS5aTh cW isRB L dst = 2 * c.val := by
        dsimp only [plS5aTh_eq]; simp [hge1, hltLe, hsub, hmL, hmod]
      have hww : ∀ src : Fin (plWtot cW isRB L), plS5aWW cW isRB L dst src.val =
          if L + planarEcap m + u.val * (2 * m) ≤ src.val ∧
              src.val < L + planarEcap m + (u.val + 1) * (2 * m) then 1 else 0 := fun src => by
        dsimp only [plS5aWW_eq]; simp [hge1, hltEnd, hltLe, hsub, hmL, hVL, hEL, hdiv]
      rw [hneg, Bool.false_xor, hth, Finset.sum_congr rfl fun src _ => by rw [hww src], hsum_u]
    · intro hle
      set dst := plOff5Le cW isRB L + (u.val * (m + 1) + c.val)
      have hge1 : ¬ dst < plOff5Ge cW isRB L := by unfold dst; dsimp only [plOff5Le_eq]; omega
      have hgeLe : ¬ dst < plOff5Le cW isRB L := by omega
      have hltEnd : dst < plS5aEnd cW isRB L := by
        unfold dst; dsimp only [plS5aEnd_eq]; rw [hVL, hmL]; omega
      have hsub : dst - plOff5Le cW isRB L = u.val * (m + 1) + c.val := by omega
      dsimp only [x5a, plStage5aVec]; rw [plS5a_eval_apply]
      have hneg : plS5aNeg cW isRB L dst = true := by
        dsimp only [plS5aNeg_eq]; simp [hge1, show plOff5Le cW isRB L ≤ dst by omega, hltEnd]
      have hth : plS5aTh cW isRB L dst = 2 * c.val + 1 := by
        dsimp only [plS5aTh_eq]; simp [hge1, hgeLe, hltEnd, hsub, hmL, hmod]
      have hww : ∀ src : Fin (plWtot cW isRB L), plS5aWW cW isRB L dst src.val =
          if L + planarEcap m + u.val * (2 * m) ≤ src.val ∧
              src.val < L + planarEcap m + (u.val + 1) * (2 * m) then 1 else 0 := fun src => by
        dsimp only [plS5aWW_eq]; simp [hge1, hltEnd, hgeLe, hsub, hmL, hVL, hEL, hdiv]
      rw [hneg, Bool.true_xor, hth, Finset.sum_congr rfl fun src _ => by rw [hww src], hsum_u]
      by_cases h : (P.graph.componentVertexSet u.val).card ≤ 2 * c.val
      · simp [h, show ¬ 2 * c.val + 1 ≤ (P.graph.componentVertexSet u.val).card by omega]
      · simp [h, show 2 * c.val + 1 ≤ (P.graph.componentVertexSet u.val).card by omega]

theorem pl_eval_stage5b_exp {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let mult := plMultL cW isRB L
    let wExp (e : Fin P.graph.edges.length) : ℕ :=
      mult * W ⟨e.val, lt_of_lt_of_le e.isLt P.edges_length_le_ecap⟩ +
        if isRed e = true then 1 else 0
    let x5b : Fin Wtot → Bool := plStage5bVec cW isRB w
    ∀ (e : Fin (planarEcap m)) (d : Fin (plMBL cW isRB L))
      (hdst : e.val * plMBL cW isRB L + d.val < Wtot),
      x5b ⟨e.val * plMBL cW isRB L + d.val, hdst⟩ =
        decide (∃ he : e.val < P.graph.edges.length, wExp ⟨e.val, he⟩ = d.val) := by
  classical
  intro L Wtot mult wExp x5b e d hdst
  let x4 : Fin Wtot → Bool := plStage4Vec cW isRB w
  let x5a : Fin Wtot → Bool := plStage5aVec cW isRB w
  obtain ⟨hmL', hx4_w', _, _⟩ := planar_stages14_eval hw
  obtain ⟨hx5a_lit', _⟩ := pl_eval_stage5a hw
  have hmL : plML cW isRB L = m := hmL'
  have hx4_w : ∀ (i : Fin L) (hi : i.val < Wtot), x4 ⟨i.val, hi⟩ = w[i.val] := hx4_w'
  have hx5a_lit : ∀ (k : ℕ) (hk : k < L + planarEcap m),
      (∀ h0 : 2 * k < Wtot, x5a ⟨2 * k, h0⟩ = x4 ⟨k, by
        have := (plWtot_all_bounds cW isRB L).2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
          plOff5Ge_eq] at this
        have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
        rw [hEL] at this; omega⟩) ∧
      (∀ h1 : 2 * k + 1 < Wtot, x5a ⟨2 * k + 1, h1⟩ = !(x4 ⟨k, by
        have := (plWtot_all_bounds cW isRB L).2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
          plOff5Ge_eq] at this
        have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
        rw [hEL] at this; omega⟩)) := hx5a_lit'
  let bW := plBWL cW isRB L
  let B := plBL cW isRB L
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hBWL : bW = srchBFn (planarEcap m) (planarInBits cW m) := by
    unfold bW; dsimp only [plBWL_eq, plBInL_eq]; rw [hmL, hEL]
  have hNIL : plNInstL cW isRB L = planarGenInstLen cW isRB m := by
    dsimp only [plNInstL_eq]; rw [hmL]
  have hORedL : plOffRedL cW isRB L = planarInstLen cW m := by dsimp only [plOffRedL_eq]; rw [hmL]
  have hMult_eq : mult = if isRB then m + 1 else 1 := by
    unfold mult; dsimp only [plMultL_eq]; rw [hmL]
  have hMpos : 0 < mult := plMultL_pos cW isRB L
  have hMBpos : 0 < plMBL cW isRB L := plMBL_pos cW isRB L
  have hW_all := plWtot_all_bounds cW isRB L
  have hL_ge_inst : planarInstLen cW m ≤ L := by
    dsimp only [L]; rw [hw.hlen]
    dsimp only [planarQueryLen_eq, planarGenInstLen_eq, planarRBInstLen_eq]; split_ifs <;> omega
  have hE_le_inst : planarEcap m ≤ planarInstLen cW m := by
    dsimp only [planarInstLen_eq]; omega
  let MB := plMBL cW isRB L
  set dst := e.val * MB + d.val
  have hltT : dst < plOff5bT cW isRB L := by
    unfold dst; dsimp only [plOff5bT_eq]; rw [hEL]
    have h1 := Nat.mul_le_mul_right MB e.isLt; rw [Nat.succ_mul] at h1
    dsimp only [MB] at h1 ⊢; omega
  have hdivMB : dst / MB = e.val := by
    unfold dst; rw [mul_comm e.val MB, Nat.mul_add_div hMBpos, Nat.div_eq_of_lt d.isLt, add_zero]
  have hmodMB : dst % MB = d.val := by
    unfold dst; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  set qW := d.val / mult
  set rC := d.val % mult
  have hqW_lt : qW < B := Nat.div_lt_of_lt_mul d.isLt
  have hrC_lt : rC < mult := Nat.mod_lt _ hMpos
  have h2Le : 2 * (L + planarEcap m) ≤ Wtot := by
    have := hW_all.2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
      plOff5Ge_eq] at this; rw [hEL] at this; omega
  have hoffW_le : planarGenInstLen cW isRB m + e.val * bW + bW ≤ L := by
    have h1 := Nat.mul_le_mul_right bW e.isLt; rw [Nat.succ_mul] at h1
    dsimp only [L]; rw [hw.hlen]; dsimp only [planarQueryLen_eq]; rw [hBWL] at h1 ⊢; omega
  have hbm := pl_bitMatch_sum_eq (W := Wtot) (off := plNInstL cW isRB L + e.val * bW) (b := bW)
    (val := W e) (d := qW) (hBWL ▸ hw.hW_lt e) (by rw [hNIL]; omega) x5a
    (fun bit hb h2 => by
      rw [(hx5a_lit _ (by rw [hNIL]; omega)).1 h2, hx4_w ⟨_, by rw [hNIL]; omega⟩ _]
      simpa only [hNIL, hBWL] using hw.hWbit e bit (hBWL ▸ hb)
        (by dsimp only [L] at hoffW_le; rw [← hBWL]; omega))
    (fun bit hb h2 => by
      rw [(hx5a_lit _ (by rw [hNIL]; omega)).2 h2, hx4_w ⟨_, by rw [hNIL]; omega⟩ _]
      simpa only [hNIL, hBWL] using congrArg (!·) (hw.hWbit e bit (hBWL ▸ hb)
        (by dsimp only [L] at hoffW_le; rw [← hBWL]; omega)))
  have hbm_le : (∑ bit ∈ Finset.range bW, if Nat.testBit (W e) bit =
    Nat.testBit qW bit then 1 else 0) ≤ bW := by
    calc _ ≤ ∑ _i ∈ Finset.range bW, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = bW := by simp
  have heL : e.val < L := by have := e.isLt; omega
  have h2eW : 2 * e.val < Wtot := by omega
  have hpres_eq : x5a ⟨2 * e.val, h2eW⟩ = decide (e.val < P.graph.edges.length) := by
    rw [(hx5a_lit e.val (by omega)).1 h2eW, hx4_w ⟨e.val, heL⟩ _, hw.hpres e heL]
  dsimp only [x5b, plStage5bVec]
  rw [show (⟨e.val * plMBL cW isRB L + d.val, hdst⟩ : Fin Wtot) = ⟨dst, hdst⟩ from rfl,
    plS5b_eval_apply, Bool.false_xor]
  have hW_lt' : W e < 2 ^ bW := by rw [hBWL]; exact hw.hW_lt e
  cases isRB with
  | false =>
    have hm1 : mult = 1 := by simp [hMult_eq]
    have hth : plS5bTh cW false L dst = bW + 1 := by dsimp only [plS5bTh_eq]; simp [hltT, bW]
    have hdivMB' : dst / plMBL cW false L = e.val := hdivMB
    have hmodMB' : dst % plMBL cW false L = d.val := hmodMB
    have hsplit : ∀ src : Fin (plWtot cW false L),
        plS5bWW cW false L dst src.val * (x5a src).toNat =
        (if src.val = 2 * e.val then 1 else 0) * (x5a src).toNat +
        (if 2 * (plNInstL cW false L + e.val * bW) ≤ src.val ∧
            src.val < 2 * (plNInstL cW false L + e.val * bW + bW) then
          if (src.val - 2 * (plNInstL cW false L + e.val * bW)) % 2 =
              (if decide ((qW / 2 ^ min ((src.val - 2 * (plNInstL cW false L +
                e.val * bW)) / 2) bW) % 2 = 1)
               then 0 else 1) then 1 else 0 else 0) * (x5a src).toNat := fun src => by
      dsimp only [plS5bWW_eq]
      simp only [hltT, ↓reduceIte, hdivMB', hmodMB', Bool.not_false, true_or]
      have hdisj : 2 * e.val < 2 * (plNInstL cW false L + e.val * bW) := by
        rw [hNIL]; dsimp only [planarGenInstLen_eq, planarInstLen_eq]; simp; omega
      have heq1 : plNInstL cW false L + (e.val + 1) * plBWL cW false L =
          plNInstL cW false L + e.val * plBWL cW false L + plBWL cW false L := by
        ring
      change (if src.val = 2 * e.val then 1 else
          if 2 * (plNInstL cW false L + e.val * plBWL cW false L) ≤ src.val ∧
              src.val < 2 * (plNInstL cW false L + (e.val + 1) * plBWL cW false L) then
            if (src.val - 2 * (plNInstL cW false L + e.val * plBWL cW false L)) % 2 =
                (if decide ((qW / 2 ^ min ((src.val - 2 * (plNInstL cW false L +
                  e.val * plBWL cW false L)) / 2) (plBWL cW false L)) % 2 = 1)
                 then 0 else 1) then 1 else 0 else 0) * (x5a src).toNat = _
      rw [heq1]
      change (if src.val = 2 * e.val then 1 else
          if 2 * (plNInstL cW false L + e.val * bW) ≤ src.val ∧
              src.val < 2 * (plNInstL cW false L + e.val * bW + bW) then
            if (src.val - 2 * (plNInstL cW false L + e.val * bW)) % 2 =
                (if decide ((qW / 2 ^ min ((src.val - 2 * (plNInstL cW false L +
                  e.val * bW)) / 2) bW) % 2 = 1)
                 then 0 else 1) then 1 else 0 else 0) * (x5a src).toNat = _
      by_cases h1 : src.val = 2 * e.val
      · simp [h1]; omega
      · simp [h1]
    rw [hth, Finset.sum_congr rfl fun src _ => hsplit src, Finset.sum_add_distrib,
      pl_sum_single ⟨2 * e.val, h2eW⟩ x5a, hpres_eq, hbm]
    refine decide_eq_decide.mpr ?_
    have hred0 := (hw.hred0 rfl).1
    constructor
    · intro hge
      have he : e.val < P.graph.edges.length := by
        by_contra hno; simp only [hno, decide_false, Bool.toNat_false, zero_add] at hge
        have := hbm_le; omega
      have hge' : bW ≤ ∑ bit ∈ Finset.range bW,
          if Nat.testBit (W e) bit = Nat.testBit qW bit then 1 else 0 := by
        simp only [he, decide_true, Bool.toNat_true] at hge; omega
      have hbm' := (pl_sum_range_eq_iff bW
        (fun bit => Nat.testBit (W e) bit = Nat.testBit qW bit)).mp hge'
      have hWeq : W e = qW := (pl_nat_eq_iff_testBit hW_lt' hqW_lt).mpr hbm'
      refine ⟨he, ?_⟩
      unfold wExp; simp [hm1, hred0 ⟨e.val, he⟩, hWeq, qW]
    · rintro ⟨he, hwE⟩
      have hWeq : W e = qW := by
        unfold wExp at hwE; simp [hm1, hred0 ⟨e.val, he⟩] at hwE; simp [qW, hm1, hwE]
      have hbm' : bW ≤ ∑ bit ∈ Finset.range bW,
          if Nat.testBit (W e) bit = Nat.testBit qW bit then 1 else 0 :=
        (pl_sum_range_eq_iff bW
          (fun bit => Nat.testBit (W e) bit = Nat.testBit qW bit)).mpr fun bit _ => by rw [hWeq]
      simp only [he, decide_true, Bool.toNat_true]; omega
  | true =>
    have hm_eq : mult = m + 1 := by simp [hMult_eq]
    have hdivMB' : dst / plMBL cW true L = e.val := hdivMB
    have hmodMB' : dst % plMBL cW true L = d.val := hmodMB
    have hrC' : d.val % plMultL cW true L = rC := rfl
    by_cases hrc2 : rC < 2
    · have hth : plS5bTh cW true L dst = bW + 2 := by
        dsimp only [plS5bTh_eq]; simp [hltT, hmodMB', hrC', hrc2, bW]
      set redW := 2 * (plOffRedL cW true L + e.val) + if rC = 1 then 0 else 1
      have hred_lt_L : plOffRedL cW true L + e.val < L := by
        dsimp only [L]; rw [hORedL, hw.hlen]
        dsimp only [planarQueryLen_eq, planarGenInstLen_eq, planarRBInstLen_eq]; simp; omega
      have hredW_lt : redW < Wtot := by unfold redW; split_ifs <;> omega
      have hsplit : ∀ src : Fin (plWtot cW true L),
          plS5bWW cW true L dst src.val * (x5a src).toNat =
          (if src.val = 2 * e.val then 1 else 0) * (x5a src).toNat +
          (if 2 * (plNInstL cW true L + e.val * bW) ≤ src.val ∧
              src.val < 2 * (plNInstL cW true L + e.val * bW + bW) then
            if (src.val - 2 * (plNInstL cW true L + e.val * bW)) % 2 =
                (if decide ((qW / 2 ^ min ((src.val - 2 * (plNInstL cW true L +
                  e.val * bW)) / 2) bW) % 2 = 1)
                 then 0 else 1) then 1 else 0 else 0) * (x5a src).toNat +
          (if src.val = redW then 1 else 0) * (x5a src).toNat := fun src => by
        dsimp only [plS5bWW_eq]
        simp only [hltT, ↓reduceIte, hdivMB', hmodMB', hrC', Bool.not_true, hrc2, true_and]
        have hdisj1 : 2 * e.val < 2 * (plNInstL cW true L + e.val * bW) := by
          rw [hNIL]; dsimp only [planarGenInstLen_eq, planarRBInstLen_eq, planarInstLen_eq]
          simp; omega
        have hdisj2 : 2 * e.val < redW := by
          unfold redW; rw [hORedL]; split_ifs <;> omega
        have hdisj3 : redW < 2 * (plNInstL cW true L + e.val * bW) := by
          unfold redW; rw [hORedL, hNIL]; dsimp only [planarGenInstLen_eq, planarRBInstLen_eq]
          have := e.isLt; simp; split_ifs <;> omega
        have heq1 : plNInstL cW true L + (e.val + 1) * plBWL cW true L =
            plNInstL cW true L + e.val * plBWL cW true L + plBWL cW true L := by
          ring
        change (if src.val = 2 * e.val then 1 else
            if 2 * (plNInstL cW true L + e.val * plBWL cW true L) ≤ src.val ∧
                src.val < 2 * (plNInstL cW true L + (e.val + 1) * plBWL cW true L) then
              if (src.val - 2 * (plNInstL cW true L + e.val * plBWL cW true L)) % 2 =
                  (if decide ((qW / 2 ^ min ((src.val - 2 * (plNInstL cW true L +
                    e.val * plBWL cW true L)) / 2) (plBWL cW true L)) % 2 = 1)
                   then 0 else 1) then 1 else 0 else
            if src.val = redW then 1 else 0) * (x5a src).toNat = _
        rw [heq1]
        change (if src.val = 2 * e.val then 1 else
            if 2 * (plNInstL cW true L + e.val * bW) ≤ src.val ∧
                src.val < 2 * (plNInstL cW true L + e.val * bW + bW) then
              if (src.val - 2 * (plNInstL cW true L + e.val * bW)) % 2 =
                  (if decide ((qW / 2 ^ min ((src.val - 2 * (plNInstL cW true L +
                    e.val * bW)) / 2) bW) % 2 = 1)
                   then 0 else 1) then 1 else 0 else
            if src.val = redW then 1 else 0) * (x5a src).toNat = _
        by_cases h1 : src.val = 2 * e.val
        · have hne : 2 * e.val ≠ redW := by omega
          simp [h1, hne]; omega
        · by_cases h2 : 2 * (plNInstL cW true L + e.val * bW) ≤ src.val ∧
              src.val < 2 * (plNInstL cW true L + e.val * bW + bW)
          · simp [h1, h2, show src.val ≠ redW by omega]
          · simp [h1, h2]
      rw [hth, Finset.sum_congr rfl fun src _ => hsplit src,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        pl_sum_single ⟨2 * e.val, h2eW⟩ x5a, hpres_eq, hbm,
        pl_sum_single ⟨redW, hredW_lt⟩ x5a]
      have hred_val : x5a ⟨redW, hredW_lt⟩ =
          if he : e.val < P.graph.edges.length then
            decide ((if isRed ⟨e.val, he⟩ = true then 1 else 0) = rC)
          else decide (rC ≠ 1) := by
        by_cases hr1 : rC = 1
        · have hreq : (⟨redW, hredW_lt⟩ : Fin Wtot) =
              ⟨2 * (plOffRedL cW true L + e.val), by omega⟩ :=
            Fin.ext (by unfold redW; simp [hr1])
          rw [hreq, (hx5a_lit _ (by omega)).1 (by omega), hx4_w ⟨_, hred_lt_L⟩ _]
          have hrw := hw.hred rfl e (hORedL ▸ hred_lt_L)
          simp only [hORedL] at hrw ⊢; rw [hrw, hr1]
          by_cases he : e.val < P.graph.edges.length
          · simp only [he, ↓reduceDIte]; cases isRed ⟨e.val, he⟩ <;> decide
          · simp only [he, ↓reduceDIte]; decide
        · have hr0 : rC = 0 := by omega
          have hreq : (⟨redW, hredW_lt⟩ : Fin Wtot) =
              ⟨2 * (plOffRedL cW true L + e.val) + 1, by omega⟩ :=
            Fin.ext (by unfold redW; simp [hr1])
          rw [hreq, (hx5a_lit _ (by omega)).2 (by omega), hx4_w ⟨_, hred_lt_L⟩ _]
          have hrw := hw.hred rfl e (hORedL ▸ hred_lt_L)
          simp only [hORedL] at hrw ⊢; rw [hrw, hr0]
          by_cases he : e.val < P.graph.edges.length
          · simp only [he, ↓reduceDIte]; cases isRed ⟨e.val, he⟩ <;> decide
          · simp only [he, ↓reduceDIte]; decide
      rw [hred_val]
      refine decide_eq_decide.mpr ?_
      constructor
      · intro hge
        have he : e.val < P.graph.edges.length := by
          by_contra hno
          simp only [hno, decide_false, Bool.toNat_false, zero_add, ↓reduceDIte] at hge
          have : (decide (rC ≠ 1)).toNat ≤ 1 := by cases decide (rC ≠ 1) <;> decide
          have := hbm_le; omega
        simp only [he, decide_true, Bool.toNat_true, ↓reduceDIte] at hge
        have hrc_eq : (if isRed ⟨e.val, he⟩ = true then 1 else 0) = rC := by
          by_contra hne; simp only [hne, decide_false, Bool.toNat_false, add_zero] at hge
          have := hbm_le; omega
        have hge' : bW ≤ ∑ bit ∈ Finset.range bW,
            if Nat.testBit (W e) bit = Nat.testBit qW bit then 1 else 0 := by
          simp only [hrc_eq, decide_true, Bool.toNat_true] at hge; omega
        have hbm' := (pl_sum_range_eq_iff bW
          (fun bit => Nat.testBit (W e) bit = Nat.testBit qW bit)).mp hge'
        have hWeq : W e = qW := (pl_nat_eq_iff_testBit hW_lt' hqW_lt).mpr hbm'
        refine ⟨he, ?_⟩
        unfold wExp; rw [hWeq, hrc_eq]; exact Nat.div_add_mod d.val mult
      · rintro ⟨he, hwE⟩
        have h1lt : (if isRed ⟨e.val, he⟩ = true then 1 else 0) < mult := by
          have := hw.hm; rw [hm_eq]; split_ifs <;> omega
        have hWeq : W e = qW := by
          unfold qW; rw [← hwE]; unfold wExp
          rw [Nat.mul_add_div hMpos, Nat.div_eq_of_lt h1lt, add_zero]
        have hrc_eq : (if isRed ⟨e.val, he⟩ = true then 1 else 0) = rC := by
          unfold rC; rw [← hwE]; unfold wExp
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
        have hbm' : bW ≤ ∑ bit ∈ Finset.range bW,
            if Nat.testBit (W e) bit = Nat.testBit qW bit then 1 else 0 :=
          (pl_sum_range_eq_iff bW
            (fun bit => Nat.testBit (W e) bit = Nat.testBit qW bit)).mpr fun bit _ => by
            rw [hWeq]
        simp only [he, decide_true, Bool.toNat_true, hrc_eq, ↓reduceDIte]; omega
    · have hth : plS5bTh cW true L dst = 1 := by
        dsimp only [plS5bTh_eq]; simp [hltT, hmodMB', hrC', hrc2]
      have hww : ∀ src : Fin (plWtot cW true L), plS5bWW cW true L dst src.val = 0 := fun src => by
        dsimp only [plS5bWW_eq]; simp [hltT, hmodMB', hrC', hrc2]
      rw [hth, Finset.sum_congr rfl fun src _ => by rw [hww src]]
      simp only [zero_mul, Finset.sum_const_zero]
      symm; refine decide_eq_false ?_
      rintro ⟨he, hwE⟩
      have h1lt : (if isRed ⟨e.val, he⟩ = true then 1 else 0) < mult := by
        have := hw.hm; rw [hm_eq]; split_ifs <;> omega
      have hrc_eq : rC = if isRed ⟨e.val, he⟩ = true then 1 else 0 := by
        unfold rC; rw [← hwE]; unfold wExp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1lt]
      split_ifs at hrc_eq <;> omega

theorem pl_eval_stage5b_rest {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let B := plBL cW isRB L
    let mult := plMultL cW isRB L
    let ori := kasteleynOriOfForest P (detBfsDualSpanningForest P)
    let x5b : Fin Wtot → Bool := plStage5bVec cW isRB w
    (∀ (t : Fin B) (ht : plOff5bT cW isRB L + t.val < Wtot),
      x5b ⟨plOff5bT cW isRB L + t.val, ht⟩ = decide (thr = t.val)) ∧
    (∀ (r : Fin mult) (hr : plOff5bK cW isRB L + r.val < Wtot),
      x5b ⟨plOff5bK cW isRB L + r.val, hr⟩ = decide (r.val = kRed.val)) ∧
    (∀ (e : Fin (planarEcap m)) (u : Fin (2 * m))
      (hdst : plOff5bE0 cW isRB L + (e.val * (2 * m) + u.val) < Wtot),
      x5b ⟨plOff5bE0 cW isRB L + (e.val * (2 * m) + u.val), hdst⟩ =
        if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).1 = u.val)
        else false) ∧
    (∀ (e : Fin (planarEcap m)) (v : Fin (2 * m))
      (hdst : plOff5bE1 cW isRB L + (e.val * (2 * m) + v.val) < Wtot),
      x5b ⟨plOff5bE1 cW isRB L + (e.val * (2 * m) + v.val), hdst⟩ =
        if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).2 = v.val)
        else false) ∧
    (∀ (e : Fin P.graph.edges.length),
      (∀ hp : plOff5bOriP cW isRB L + e.val < Wtot, x5b ⟨plOff5bOriP cW isRB L + e.val, hp⟩ =
        ori e) ∧
      (∀ hn : plOff5bOriN cW isRB L + e.val < Wtot, x5b ⟨plOff5bOriN cW isRB L + e.val, hn⟩ =
        !(ori e))) ∧
    (∀ (u : Fin (2 * m)) (c : Fin (m + 1))
      (hdst : plOff5bSz cW isRB L + (u.val * (m + 1) + c.val) < Wtot),
      x5b ⟨plOff5bSz cW isRB L + (u.val * (m + 1) + c.val), hdst⟩ =
        decide ((P.graph.componentVertexSet u.val).card = 2 * c.val)) := by
  classical
  intro L Wtot B mult ori x5b
  let x4 : Fin Wtot → Bool := plStage4Vec cW isRB w
  let x5a : Fin Wtot → Bool := plStage5aVec cW isRB w
  obtain ⟨hmL', hx4_w', hx4_ori', _⟩ := planar_stages14_eval hw
  obtain ⟨hx5a_lit', hx5a_sz'⟩ := pl_eval_stage5a hw
  have hmL : plML cW isRB L = m := hmL'
  have hx4_w : ∀ (i : Fin L) (hi : i.val < Wtot), x4 ⟨i.val, hi⟩ = w[i.val] := hx4_w'
  have hx4_ori : ∀ (e : Fin P.graph.edges.length) (he : L + e.val < Wtot),
      x4 ⟨L + e.val, he⟩ = ori e := hx4_ori'
  have hx5a_lit : ∀ (k : ℕ) (hk : k < L + planarEcap m),
      (∀ h0 : 2 * k < Wtot, x5a ⟨2 * k, h0⟩ = x4 ⟨k, by
        have := (plWtot_all_bounds cW isRB L).2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
          plOff5Ge_eq] at this
        have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
        rw [hEL] at this; omega⟩) ∧
      (∀ h1 : 2 * k + 1 < Wtot, x5a ⟨2 * k + 1, h1⟩ = !(x4 ⟨k, by
        have := (plWtot_all_bounds cW isRB L).2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
          plOff5Ge_eq] at this
        have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
        rw [hEL] at this; omega⟩)) := hx5a_lit'
  have hx5a_sz : ∀ (u : Fin (2 * m)) (c : Fin (m + 1)),
      (∀ hge : plOff5Ge cW isRB L + (u.val * (m + 1) + c.val) < Wtot,
        x5a ⟨plOff5Ge cW isRB L + (u.val * (m + 1) + c.val), hge⟩ =
          decide (2 * c.val ≤ (P.graph.componentVertexSet u.val).card)) ∧
      (∀ hle : plOff5Le cW isRB L + (u.val * (m + 1) + c.val) < Wtot,
        x5a ⟨plOff5Le cW isRB L + (u.val * (m + 1) + c.val), hle⟩ =
          decide ((P.graph.componentVertexSet u.val).card ≤ 2 * c.val)) := hx5a_sz'
  let bW := plBWL cW isRB L
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hBWL : bW = srchBFn (planarEcap m) (planarInBits cW m) := by
    unfold bW; dsimp only [plBWL_eq, plBInL_eq]; rw [hmL, hEL]
  have hNIL : plNInstL cW isRB L = planarGenInstLen cW isRB m := by
    dsimp only [plNInstL_eq]; rw [hmL]
  have hORedL : plOffRedL cW isRB L = planarInstLen cW m := by dsimp only [plOffRedL_eq]; rw [hmL]
  have hOTL : plOffTL cW isRB L = planarGenInstLen cW isRB m + planarEcap m * bW := by
    dsimp only [plOffTL_eq]; rw [hNIL, hEL]
  have hMult_eq : mult = if isRB then m + 1 else 1 := by
    unfold mult; dsimp only [plMultL_eq]; rw [hmL]
  have hE_le : P.graph.edges.length ≤ planarEcap m := P.edges_length_le_ecap
  have hW_all := plWtot_all_bounds cW isRB L
  have hL_ge_inst : planarInstLen cW m ≤ L := by
    dsimp only [L]; rw [hw.hlen]
    dsimp only [planarQueryLen_eq, planarGenInstLen_eq, planarRBInstLen_eq]; split_ifs <;> omega
  have h2Le : 2 * (L + planarEcap m) ≤ Wtot := by
    have := hW_all.2.2.2.1; dsimp only [plS5aEnd_eq, plOff5Le_eq,
      plOff5Ge_eq] at this; rw [hEL] at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    set dst := plOff5bT cW isRB L + t.val
    have hgeT : ¬ dst < plOff5bT cW isRB L := by omega
    have hltK : dst < plOff5bK cW isRB L := by unfold dst; dsimp only [plOff5bK_eq]; omega
    have hoffT_le : plOffTL cW isRB L + bW ≤ L := by
      dsimp only [L]; rw [hOTL, hw.hlen]; dsimp only [planarQueryLen_eq]; rw [hBWL]
    dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply]
    have hth : plS5bTh cW isRB L dst = bW := by dsimp only [plS5bTh_eq]; simp [hgeT, hltK, bW]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS5bWW cW isRB L dst src.val =
        if 2 * plOffTL cW isRB L ≤ src.val ∧ src.val < 2 * (plOffTL cW isRB L + bW) then
          if (src.val - 2 * plOffTL cW isRB L) % 2 =
              (if decide ((t.val / 2 ^ min ((src.val - 2 * plOffTL cW isRB L) / 2) bW) % 2 = 1)
               then 0 else 1) then 1 else 0 else 0 := fun src => by
      dsimp only [plS5bWW_eq]; simp [hgeT, hltK, dst, bW]
    rw [Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
    rw [pl_bitMatch_sum_eq (W := Wtot) (off := plOffTL cW isRB L) (b := bW) (val := thr)
      (d := t.val) (hBWL ▸ hw.hthr_lt) (by omega) x5a
      (fun bit hb h2 => by
        rw [(hx5a_lit _ (by omega)).1 h2, hx4_w ⟨_, by omega⟩ _]
        simpa only [hOTL, hBWL] using hw.hTbit bit (hBWL ▸ hb)
          (by dsimp only [L] at hoffT_le; rw [hOTL] at hoffT_le; rw [← hBWL]; omega))
      (fun bit hb h2 => by
        rw [(hx5a_lit _ (by omega)).2 h2, hx4_w ⟨_, by omega⟩ _]
        simpa only [hOTL, hBWL] using congrArg (!·) (hw.hTbit bit (hBWL ▸ hb)
          (by dsimp only [L] at hoffT_le; rw [hOTL] at hoffT_le; rw [← hBWL]; omega)))]
    refine decide_eq_decide.mpr ?_
    rw [pl_sum_range_eq_iff,
      pl_nat_eq_iff_testBit (by change thr < 2 ^ bW; rw [hBWL]; exact hw.hthr_lt) t.isLt]
  · intro r hr
    set dst := plOff5bK cW isRB L + r.val
    have hgeT : ¬ dst < plOff5bT cW isRB L := by unfold dst; dsimp only [plOff5bK_eq]; omega
    have hgeK : ¬ dst < plOff5bK cW isRB L := by omega
    have hltE0 : dst < plOff5bE0 cW isRB L := by unfold dst; dsimp only [plOff5bE0_eq]; omega
    dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply, Bool.false_xor]
    cases isRB with
    | false =>
      have hm1 : mult = 1 := by simp [hMult_eq]
      have hr0 : r.val = 0 := by have := r.isLt; omega
      have hk0 : kRed.val = 0 := (hw.hred0 rfl).2
      have hth : plS5bTh cW false L dst = 0 := by dsimp only [plS5bTh_eq]; simp [hgeT, hgeK, hltE0]
      rw [hth]; simp [hr0, hk0]
    | true =>
      have hm_eq : mult = m + 1 := by simp [hMult_eq]
      have hth : plS5bTh cW true L dst = 1 := by dsimp only [plS5bTh_eq]; simp [hgeT, hgeK, hltE0]
      set s0 := 2 * (plOffRedL cW true L + plEcapL cW true L + r.val)
      have hww : ∀ src : Fin (plWtot cW true L), plS5bWW cW true L dst src.val =
          if src.val = s0 then 1 else 0 := fun src => by
        dsimp only [plS5bWW_eq]; simp [hgeT, hgeK, hltE0, dst, s0]
      have hpos_L : planarInstLen cW m + planarEcap m + r.val < L := by
        dsimp only [L]; rw [hw.hlen]
        dsimp only [planarQueryLen_eq, planarGenInstLen_eq, planarRBInstLen_eq]; simp; omega
      have hs0_W : s0 < Wtot := by unfold s0; rw [hORedL, hEL]; omega
      rw [hth, Finset.sum_congr rfl fun src _ => by rw [hww src],
        pl_sum_single ⟨s0, hs0_W⟩ x5a]
      rw [(hx5a_lit _ (by rw [hORedL, hEL]; omega)).1 hs0_W,
        hx4_w ⟨_, by rw [hORedL, hEL]; omega⟩ _]
      have hkr := hw.hkred rfl ⟨r.val, hm_eq ▸ r.isLt⟩ hpos_L
      simp only [hORedL, hEL] at hkr ⊢; rw [hkr]
      cases h : decide ((⟨r.val, hm_eq ▸ r.isLt⟩ : Fin (m + 1)) = kRed) <;>
        simp [Fin.ext_iff] at h ⊢
  · intro e u hdst
    set rel := e.val * (2 * m) + u.val; set dst := plOff5bE0 cW isRB L + rel
    have hrel_lt : rel < planarEcap m * (2 * m) := by
      have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1; omega
    have hge1 : ¬ dst < plOff5bT cW isRB L := by
      unfold dst; dsimp only [plOff5bE0_eq, plOff5bK_eq]; omega
    have hge2 : ¬ dst < plOff5bK cW isRB L := by unfold dst; dsimp only [plOff5bE0_eq]; omega
    have hge3 : ¬ dst < plOff5bE0 cW isRB L := by omega
    have hlt4 : dst < plOff5bE1 cW isRB L := by
      unfold dst; dsimp only [plOff5bE1_eq]; rw [hEL, hVL]; omega
    have hltSz : dst < plOff5bSz cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq]; rw [hEL,
        hVL]; omega
    dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply]
    have hth : plS5bTh cW isRB L dst = 1 := by
      dsimp only [plS5bTh_eq]; simp [hge1, hge2, hge3, hltSz]
    set s0 := 2 * (planarEcap m + rel)
    have hww : ∀ src : Fin (plWtot cW isRB L),
        plS5bWW cW isRB L dst src.val = if src.val = s0 then 1 else 0 :=
      fun src => by dsimp only [plS5bWW_eq]; simp [hge1, hge2, hge3, hlt4, dst, s0, hEL]
    have hpos_L : planarEcap m + rel < L := by
      dsimp only [planarInstLen_eq, planarV_eq] at hL_ge_inst; omega
    have hs0_W : s0 < Wtot := by unfold s0; omega
    rw [Bool.false_xor, hth, Finset.sum_congr rfl fun src _ => by rw [hww src],
      pl_sum_single ⟨s0, hs0_W⟩ x5a]
    rw [(hx5a_lit _ (by omega)).1 hs0_W, hx4_w ⟨_, hpos_L⟩ _]
    have h0 := hw.hend0 e u (by dsimp only [planarV_eq]; exact hpos_L)
    simp only [planarV_eq] at h0; rw [h0]; cases (if he : e.val < P.graph.edges.length then
      decide ((P.graph.edges[e.val]'he).1 = u.val) else false) <;> rfl
  · intro e v hdst
    set rel := e.val * (2 * m) + v.val; set dst := plOff5bE1 cW isRB L + rel
    have hrel_lt : rel < planarEcap m * (2 * m) := by
      have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1; omega
    have hge1 : ¬ dst < plOff5bT cW isRB L := by
      unfold dst; dsimp only [plOff5bE1_eq, plOff5bE0_eq, plOff5bK_eq]; omega
    have hge2 : ¬ dst < plOff5bK cW isRB L := by
      unfold dst; dsimp only [plOff5bE1_eq, plOff5bE0_eq]; omega
    have hge3 : ¬ dst < plOff5bE0 cW isRB L := by unfold dst; dsimp only [plOff5bE1_eq]; omega
    have hge4 : ¬ dst < plOff5bE1 cW isRB L := by omega
    have hlt5 : dst < plOff5bOriP cW isRB L := by
      unfold dst; dsimp only [plOff5bOriP_eq]; rw [hEL, hVL]; omega
    have hltSz : dst < plOff5bSz cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq]; rw [hEL, hVL]; omega
    dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply]
    have hth : plS5bTh cW isRB L dst = 1 := by
      dsimp only [plS5bTh_eq]; simp [hge1, hge2, hge3, hltSz]
    set s0 := 2 * (planarEcap m + planarEcap m * (2 * m) + rel)
    have hww : ∀ src : Fin (plWtot cW isRB L),
        plS5bWW cW isRB L dst src.val = if src.val = s0 then 1 else 0 :=
      fun src => by dsimp only [plS5bWW_eq]; simp [hge1, hge2, hge3, hge4, hlt5, dst, s0, hEL, hVL]
    have hpos_L : planarEcap m + planarEcap m * (2 * m) + rel < L := by
      dsimp only [planarInstLen_eq, planarV_eq] at hL_ge_inst; omega
    have hs0_W : s0 < Wtot := by unfold s0; omega
    rw [Bool.false_xor, hth, Finset.sum_congr rfl fun src _ => by rw [hww src],
      pl_sum_single ⟨s0, hs0_W⟩ x5a]
    rw [(hx5a_lit _ (by omega)).1 hs0_W, hx4_w ⟨_, hpos_L⟩ _]
    have h1 := hw.hend1 e v (by dsimp only [planarV_eq]; exact hpos_L)
    simp only [planarV_eq] at h1; rw [h1]; cases (if he : e.val < P.graph.edges.length then
      decide ((P.graph.edges[e.val]'he).2 = v.val) else false) <;> rfl
  · intro e
    have he_ec : e.val < planarEcap m := lt_of_lt_of_le e.isLt hE_le
    constructor
    · intro hp
      set dst := plOff5bOriP cW isRB L + e.val
      have hge1 : ¬ dst < plOff5bT cW isRB L := by
        unfold dst; dsimp only [plOff5bOriP_eq, plOff5bE1_eq, plOff5bE0_eq, plOff5bK_eq]; omega
      have hge2 : ¬ dst < plOff5bK cW isRB L := by
        unfold dst; dsimp only [plOff5bOriP_eq, plOff5bE1_eq, plOff5bE0_eq]; omega
      have hge3 : ¬ dst < plOff5bE0 cW isRB L := by
        unfold dst; dsimp only [plOff5bOriP_eq, plOff5bE1_eq]; omega
      have hge4 : ¬ dst < plOff5bE1 cW isRB L := by unfold dst; dsimp only [plOff5bOriP_eq]; omega
      have hge5 : ¬ dst < plOff5bOriP cW isRB L := by omega
      have hlt6 : dst < plOff5bOriN cW isRB L := by
        unfold dst; dsimp only [plOff5bOriN_eq]; rw [hEL]; omega
      have hltSz : dst < plOff5bSz cW isRB L := by
        unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq]; rw [hEL]; omega
      dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply]
      have hth : plS5bTh cW isRB L dst = 1 := by
        dsimp only [plS5bTh_eq]; simp [hge1, hge2, hge3, hltSz]
      have hww : ∀ src : Fin (plWtot cW isRB L), plS5bWW cW isRB L dst src.val =
          if src.val = 2 * (L + e.val) then 1 else 0 := fun src => by
        dsimp only [plS5bWW_eq]; simp [hge1, hge2, hge3, hge4, hge5, hlt6, dst]
      rw [Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
      rw [pl_sum_single ⟨2 * (L + e.val), by omega⟩ x5a,
        (hx5a_lit (L + e.val) (by omega)).1 (by omega), hx4_ori e (by omega)]
      cases ori e <;> rfl
    · intro hn
      set dst := plOff5bOriN cW isRB L + e.val
      have hge1 : ¬ dst < plOff5bT cW isRB L := by
        unfold dst; dsimp only [plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq, plOff5bE0_eq,
          plOff5bK_eq]; omega
      have hge2 : ¬ dst < plOff5bK cW isRB L := by
        unfold dst; dsimp only [plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq, plOff5bE0_eq]; omega
      have hge3 : ¬ dst < plOff5bE0 cW isRB L := by
        unfold dst; dsimp only [plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq]; omega
      have hge4 : ¬ dst < plOff5bE1 cW isRB L := by
        unfold dst; dsimp only [plOff5bOriN_eq, plOff5bOriP_eq]; omega
      have hge5 : ¬ dst < plOff5bOriP cW isRB L := by unfold dst; dsimp only [plOff5bOriN_eq]; omega
      have hge6 : ¬ dst < plOff5bOriN cW isRB L := by omega
      have hltSz : dst < plOff5bSz cW isRB L := by
        unfold dst; dsimp only [plOff5bSz_eq]; rw [hEL]; omega
      dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply]
      have hth : plS5bTh cW isRB L dst = 1 := by
        dsimp only [plS5bTh_eq]; simp [hge1, hge2, hge3, hltSz]
      have hww : ∀ src : Fin (plWtot cW isRB L), plS5bWW cW isRB L dst src.val =
          if src.val = 2 * (L + e.val) + 1 then 1 else 0 := fun src => by
        dsimp only [plS5bWW_eq]; simp [hge1, hge2, hge3, hge4, hge5, hge6, hltSz, dst]
      rw [Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
      rw [pl_sum_single ⟨2 * (L + e.val) + 1, by omega⟩ x5a,
        (hx5a_lit (L + e.val) (by omega)).2 (by omega), hx4_ori e (by omega)]
      cases ori e <;> rfl
  · intro u c hdst
    set rel := u.val * (m + 1) + c.val; set dst := plOff5bSz cW isRB L + rel
    have hrel_lt : rel < 2 * m * (m + 1) := by
      have h1 := Nat.mul_le_mul_right (m + 1) u.isLt; rw [Nat.succ_mul] at h1; omega
    have hge1 : ¬ dst < plOff5bT cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq,
        plOff5bE0_eq, plOff5bK_eq]; omega
    have hge2 : ¬ dst < plOff5bK cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq,
        plOff5bE0_eq]; omega
    have hge3 : ¬ dst < plOff5bE0 cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq, plOff5bE1_eq]; omega
    have hge4 : ¬ dst < plOff5bE1 cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq, plOff5bOriP_eq]; omega
    have hge5 : ¬ dst < plOff5bOriP cW isRB L := by
      unfold dst; dsimp only [plOff5bSz_eq, plOff5bOriN_eq]; omega
    have hge6 : ¬ dst < plOff5bOriN cW isRB L := by unfold dst; dsimp only [plOff5bSz_eq]; omega
    have hge7 : ¬ dst < plOff5bSz cW isRB L := by omega
    have hlt8 : dst < plS5bEnd cW isRB L := by
      unfold dst; dsimp only [plS5bEnd_eq]; rw [hVL, hmL]; omega
    dsimp only [x5b, plStage5bVec]; rw [plS5b_eval_apply]
    have hth : plS5bTh cW isRB L dst = 2 := by
      dsimp only [plS5bTh_eq]; simp [hge1, hge2, hge3, hge7, hlt8]
    have hww : ∀ src : Fin (plWtot cW isRB L), plS5bWW cW isRB L dst src.val =
        if src.val = plOff5Ge cW isRB L + rel ∨ src.val = plOff5Le cW isRB L + rel then 1 else 0 :=
      fun src => by
        dsimp only [plS5bWW_eq]
        simp [hge1, hge2, hge3, hge4, hge5, hge6, hge7, hlt8, dst]
    have hs5a_W := hW_all.2.2.2.1
    have hs1_W : plOff5Ge cW isRB L + rel < Wtot := by
      dsimp only [plS5aEnd_eq, plOff5Le_eq] at hs5a_W; rw [hVL, hmL] at hs5a_W; omega
    have hs2_W : plOff5Le cW isRB L + rel < Wtot := by
      dsimp only [plS5aEnd_eq] at hs5a_W; rw [hVL, hmL] at hs5a_W; omega
    have hne : plOff5Ge cW isRB L + rel ≠ plOff5Le cW isRB L + rel := by
      dsimp only [plOff5Le_eq]; rw [hVL, hmL]
      have : 0 < 2 * m * (m + 1) := by have := hw.hm; positivity
      omega
    rw [Bool.false_xor, hth]; rw [Finset.sum_congr rfl fun src _ => by rw [hww src]]
    rw [pl_sum_two (s1 := ⟨plOff5Ge cW isRB L + rel, hs1_W⟩)
      (s2 := ⟨plOff5Le cW isRB L + rel, hs2_W⟩) hne x5a,
      (hx5a_sz u c).1 hs1_W, (hx5a_sz u c).2 hs2_W]
    by_cases h : (P.graph.componentVertexSet u.val).card = 2 * c.val
    · simp [h]
    · rcases lt_or_gt_of_ne h with h1 | h2
      · simp [h, show ¬ 2 * c.val ≤ (P.graph.componentVertexSet u.val).card by omega,
          show (P.graph.componentVertexSet u.val).card ≤ 2 * c.val by omega]
      · simp [h, show 2 * c.val ≤ (P.graph.componentVertexSet u.val).card by omega,
          show ¬ (P.graph.componentVertexSet u.val).card ≤ 2 * c.val by omega]

end PlanarCircuitEval5ab

end Papers.arxiv_2512_09374
