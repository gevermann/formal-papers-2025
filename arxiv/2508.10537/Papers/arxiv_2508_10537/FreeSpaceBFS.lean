module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobus Conradi, Ivor van der Hoog, Thijs
   van der Horst, Tim Ophelders, "Computing the Fréchet Distance When Just One Curve is
   $c$-Packed: A Simple Almost-Tight Algorithm", arXiv:2508.10537,
   https://arxiv.org/abs/2508.10537. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10537.RealRAM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal-Wave BFS Free-Space Explorer

This module implements `exploreReachableM`, a diagonal-wave breadth-first search over the
`δ`-free space of two polygonal curves with an optional active-cell budget `B`, and proves its
exact Alt–Godau soundness (`exploreReachableM_sound`), timeout characterization, and
`O(d)`-per-cell running time bounds (`exploreReachableM_time_le_freeCells`,
`exploreReachableM_time_le_budget`).
-/

public section

namespace Papers.arxiv_2508_10537

open Cslib.Algorithms.Lean
open scoped BigOperators

private noncomputable def evalCandsM {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (s : ℕ)
    (budget : Option ℕ) : List DiagCand → ℕ → TimeM ℕ (Option (List DiagEntry × ℕ))
  | [], acc => do
      TimeM.tick 1
      pure (some ([], acc))
  | (i, fromLeft, fromBot) :: rest, acc => do
      let val ← stepCellM P Q δ i (s - i) fromLeft fromBot
      TimeM.tick 2
      if val.1.isSome || val.2.isSome then
        let acc' := acc + 1
        match budget with
        | some B =>
          if B < acc' then
            pure none
          else do
            let next ← evalCandsM P Q δ s (some B) rest acc'
            match next with
            | none => pure none
            | some (L, finalAcc) => pure (some ((i, val) :: L, finalAcc))
        | none => do
          let next ← evalCandsM P Q δ s none rest acc'
          match next with
          | none => pure none
          | some (L, finalAcc) => pure (some ((i, val) :: L, finalAcc))
      else
        evalCandsM P Q δ s budget rest acc

private theorem evalCandsM_time_le {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (s : ℕ)
    (budget : Option ℕ) :
    ∀ (cands : List DiagCand) (acc : ℕ),
      (evalCandsM P Q δ s budget cands acc).time ≤ (16 * d + 38) * cands.length + 1
  | [], acc => by simp [evalCandsM]
  | (i, fromLeft, fromBot) :: rest, acc => by
      simp only [evalCandsM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have hstep := stepCellM_time_le P Q δ i (s - i) fromLeft fromBot
      split_ifs with hact
      · cases budget with
        | none =>
          simp only [TimeM.time_bind]
          have hih := evalCandsM_time_le P Q δ s none rest (acc + 1)
          cases hnext : (evalCandsM P Q δ s none rest (acc + 1)).ret <;>
            simp only [TimeM.time_pure] <;> nlinarith
        | some B =>
          dsimp only
          split_ifs
          · simp only [TimeM.time_pure]; nlinarith
          · simp only [TimeM.time_bind]
            have hih := evalCandsM_time_le P Q δ s (some B) rest (acc + 1)
            cases hnext : (evalCandsM P Q δ s (some B) rest (acc + 1)).ret <;>
              simp only [TimeM.time_pure] <;> nlinarith
      · have hih := evalCandsM_time_le P Q δ s budget rest acc
        nlinarith

private def cellActive {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (i j : ℕ) : Prop :=
  (cellReach P Q δ i j).1.isSome ∨ (cellReach P Q δ i j).2.isSome

private def DiagInv {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ) (s : ℕ)
    (L : List DiagEntry) : Prop :=
  L.Pairwise (fun a b => a.1 < b.1) ∧
  (∀ x ∈ L, x.1 < P.numEdges ∧ x.1 ≤ s ∧ s - x.1 < Q.numEdges ∧
    x.2 = cellReach P Q δ x.1 (s - x.1) ∧ (x.2.1.isSome ∨ x.2.2.isSome)) ∧
  (∀ i j : ℕ, i < P.numEdges → j < Q.numEdges → i + j = s → cellActive P Q δ i j →
    (i, cellReach P Q δ i j) ∈ L)

private theorem diagInv_card_diag {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} (hδ : 0 ≤ δ)
    {s : ℕ} {L : List DiagEntry} (hinv : DiagInv P Q δ s L) :
    L.length ≤ ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s).card := by
  let f : Fin L.length → Fin P.numEdges × Fin Q.numEdges := fun idx =>
    let x := L[idx.1]
    have hx := hinv.2.1 x (List.getElem_mem idx.2)
    (⟨x.1, hx.1⟩, ⟨s - x.1, hx.2.2.1⟩)
  have hf_mem : ∀ idx : Fin L.length,
      f idx ∈ (freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s := by
    intro idx
    have hx := hinv.2.1 L[idx.1] (List.getElem_mem idx.2)
    rw [Finset.mem_filter]
    refine ⟨?_, by dsimp [f]; omega⟩
    have hact : (cellReach P Q δ L[idx.1].1 (s - L[idx.1].1)).1.isSome ∨
        (cellReach P Q δ L[idx.1].1 (s - L[idx.1].1)).2.isSome := by
      rw [← hx.2.2.2.1]; exact hx.2.2.2.2
    exact cellReach_isSome_mem_freeCells P Q hδ ⟨L[idx.1].1, hx.1⟩ ⟨s - L[idx.1].1, hx.2.2.1⟩ hact
  have hf_inj : Function.Injective f := by
    intro a b hEq
    have h1 : L[a.1].1 = L[b.1].1 := by
      have := congrArg (fun p : Fin P.numEdges × Fin Q.numEdges => p.1.1) hEq
      simpa [f] using this
    have hpw := List.pairwise_iff_getElem.mp hinv.1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Nat.ne_of_lt (hpw a.1 b.1 a.2 b.2 hlt) h1
    · exact Nat.ne_of_gt (hpw b.1 a.1 b.2 a.2 hgt) h1
  calc
    L.length = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s).card := by
      refine Finset.card_le_card fun c hc => ?_
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hc
      exact hf_mem idx

private theorem evalCandsM_spec {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (budget : Option ℕ) :
    ∀ (cands : List DiagCand) (acc : ℕ),
      cands.Pairwise (fun a b => a.1 < b.1) →
      (∀ c ∈ cands, c.1 < P.numEdges ∧ c.1 ≤ s ∧ s - c.1 < Q.numEdges ∧
        (c.1 > 0 → c.2.1 = cellReach P Q δ (c.1 - 1) (s - c.1)) ∧
        (s - c.1 > 0 → c.2.2 = cellReach P Q δ c.1 (s - c.1 - 1))) →
      (∀ B, budget = some B → acc ≤ B) →
      match (evalCandsM P Q δ s budget cands acc).ret with
      | some (L, finalAcc) =>
          L.Pairwise (fun a b => a.1 < b.1) ∧
          finalAcc = acc + L.length ∧
          (∀ B, budget = some B → finalAcc ≤ B) ∧
          (∀ x ∈ L, ∃ c ∈ cands, c.1 = x.1) ∧
          (∀ x ∈ L, x.1 < P.numEdges ∧ x.1 ≤ s ∧ s - x.1 < Q.numEdges ∧
            x.2 = cellReach P Q δ x.1 (s - x.1) ∧ (x.2.1.isSome ∨ x.2.2.isSome)) ∧
          (∀ c ∈ cands, cellActive P Q δ c.1 (s - c.1) →
            (c.1, cellReach P Q δ c.1 (s - c.1)) ∈ L)
      | none =>
          ∃ B, budget = some B ∧
            B < acc + (cands.filter fun c =>
              (cellReach P Q δ c.1 (s - c.1)).1.isSome ||
                (cellReach P Q δ c.1 (s - c.1)).2.isSome).length
  | [], acc, _, _, haccB => by
      simp only [evalCandsM, TimeM.ret_bind, TimeM.ret_pure, List.length_nil]
      exact ⟨List.Pairwise.nil, by omega, haccB, by simp, by simp, by simp⟩
  | (i, fromLeft, fromBot) :: rest, acc, hpw, hcands, haccB => by
      rw [List.pairwise_cons] at hpw
      have hc0 := hcands (i, fromLeft, fromBot) (List.mem_cons_self ..)
      have hcRest : ∀ c ∈ rest, c.1 < P.numEdges ∧ c.1 ≤ s ∧ s - c.1 < Q.numEdges ∧
          (c.1 > 0 → c.2.1 = cellReach P Q δ (c.1 - 1) (s - c.1)) ∧
          (s - c.1 > 0 → c.2.2 = cellReach P Q δ c.1 (s - c.1 - 1)) :=
        fun c hc => hcands c (List.mem_cons_of_mem _ hc)
      have hval : (stepCellM P Q δ i (s - i) fromLeft fromBot).ret = cellReach P Q δ i (s - i) :=
        stepCellM_ret P Q hδ hc0.1 hc0.2.2.1 fromLeft fromBot hc0.2.2.2.1 hc0.2.2.2.2
      simp only [evalCandsM, TimeM.ret_bind, hval]
      split_ifs with hact
      · have hactProp : (cellReach P Q δ i (s - i)).1.isSome ∨
            (cellReach P Q δ i (s - i)).2.isSome := by
          simpa [Bool.or_eq_true] using hact
        cases budget with
        | none =>
          have hih := evalCandsM_spec P Q hδ s none rest (acc + 1) hpw.2 hcRest (by simp)
          simp only [TimeM.ret_bind]
          cases hnext : (evalCandsM P Q δ s none rest (acc + 1)).ret with
          | none =>
            rw [hnext] at hih
            obtain ⟨B, hB, _⟩ := hih
            simp at hB
          | some pair =>
            obtain ⟨L, finalAcc⟩ := pair
            rw [hnext] at hih
            simp only [TimeM.ret_pure]
            refine ⟨?_, ?_, by simp, ?_, ?_, ?_⟩
            · rw [List.pairwise_cons]
              refine ⟨fun x hx => ?_, hih.1⟩
              obtain ⟨c, hc, hci⟩ := hih.2.2.2.1 x hx
              rw [← hci]; exact hpw.1 c hc
            · simp only [List.length_cons]; omega
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ⟨(i, fromLeft, fromBot), List.mem_cons_self .., rfl⟩
              · obtain ⟨c, hc, hci⟩ := hih.2.2.2.1 x htl
                exact ⟨c, List.mem_cons_of_mem _ hc, hci⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ⟨hc0.1, hc0.2.1, hc0.2.2.1, rfl, hactProp⟩
              · exact hih.2.2.2.2.1 x htl
            · intro c hc hcAct
              rcases List.mem_cons.mp hc with rfl | htl
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hih.2.2.2.2.2 c htl hcAct)
        | some B =>
          dsimp only
          split_ifs with hgt
          · simp only [TimeM.ret_pure]
            refine ⟨B, rfl, ?_⟩
            simp only [List.filter_cons, hact, ↓reduceIte, List.length_cons]
            omega
          · have hacc'B : ∀ B', some B = some B' → acc + 1 ≤ B' := by
              intro B' hEq; cases hEq; omega
            have hih := evalCandsM_spec P Q hδ s (some B) rest (acc + 1) hpw.2 hcRest hacc'B
            simp only [TimeM.ret_bind]
            cases hnext : (evalCandsM P Q δ s (some B) rest (acc + 1)).ret with
            | none =>
              rw [hnext] at hih
              simp only [TimeM.ret_pure]
              obtain ⟨B', hB', hlt⟩ := hih
              cases hB'
              refine ⟨B, rfl, ?_⟩
              simp only [List.filter_cons, hact, ↓reduceIte, List.length_cons]
              omega
            | some pair =>
              obtain ⟨L, finalAcc⟩ := pair
              rw [hnext] at hih
              simp only [TimeM.ret_pure]
              refine ⟨?_, ?_, hih.2.2.1, ?_, ?_, ?_⟩
              · rw [List.pairwise_cons]
                refine ⟨fun x hx => ?_, hih.1⟩
                obtain ⟨c, hc, hci⟩ := hih.2.2.2.1 x hx
                rw [← hci]; exact hpw.1 c hc
              · simp only [List.length_cons]; omega
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact ⟨(i, fromLeft, fromBot), List.mem_cons_self .., rfl⟩
                · obtain ⟨c, hc, hci⟩ := hih.2.2.2.1 x htl
                  exact ⟨c, List.mem_cons_of_mem _ hc, hci⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact ⟨hc0.1, hc0.2.1, hc0.2.2.1, rfl, hactProp⟩
                · exact hih.2.2.2.2.1 x htl
              · intro c hc hcAct
                rcases List.mem_cons.mp hc with rfl | htl
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (hih.2.2.2.2.2 c htl hcAct)
      · have hnotAct : ¬ cellActive P Q δ i (s - i) := by
          unfold cellActive
          intro h
          have : ((cellReach P Q δ i (s - i)).1.isSome ||
              (cellReach P Q δ i (s - i)).2.isSome) = true := by
            simpa [Bool.or_eq_true] using h
          exact hact this
        have hih := evalCandsM_spec P Q hδ s budget rest acc hpw.2 hcRest haccB
        cases hnext : (evalCandsM P Q δ s budget rest acc).ret with
        | none =>
          rw [hnext] at hih
          obtain ⟨B, hB, hlt⟩ := hih
          refine ⟨B, hB, ?_⟩
          simp only [List.filter_cons, Bool.not_eq_true] at hact ⊢
          rw [hact]
          simpa using hlt
        | some pair =>
          obtain ⟨L, finalAcc⟩ := pair
          rw [hnext] at hih
          refine ⟨hih.1, hih.2.1, hih.2.2.1, fun x hx => ?_,
            hih.2.2.2.2.1, fun c hc hcAct => ?_⟩
          · obtain ⟨c, hc, hci⟩ := hih.2.2.2.1 x hx
            exact ⟨c, List.mem_cons_of_mem _ hc, hci⟩
          · rcases List.mem_cons.mp hc with rfl | htl
            · exact absurd hcAct hnotAct
            · exact hih.2.2.2.2.2 c htl hcAct

private theorem not_cellActive_eq_none {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} {i j : ℕ}
    (h : ¬ cellActive P Q δ i j) : cellReach P Q δ i j = (none, none) := by
  unfold cellActive at h
  push Not at h
  rcases h1 : (cellReach P Q δ i j).1 with _ | r1
  · rcases h2 : (cellReach P Q δ i j).2 with _ | r2
    · exact Prod.ext h1 h2
    · simp [h2] at h
  · simp [h1] at h

private theorem propEdge_none_none (f : Option (ℝ × ℝ)) :
    propEdge none none f = none := by
  rw [propEdge_eq]
  cases f <;> rfl

private theorem cellActive_pred {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} {i j : ℕ}
    (hact : cellActive P Q δ i j) (hpos : 0 < i + j) :
    (i > 0 ∧ cellActive P Q δ (i - 1) j) ∨ (j > 0 ∧ cellActive P Q δ i (j - 1)) := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j' =>
      right
      refine ⟨Nat.succ_pos j', ?_⟩
      by_contra hnot
      have hnone := not_cellActive_eq_none hnot
      simp only [Nat.add_sub_cancel] at hnone
      have hcr : cellReach P Q δ 0 (j' + 1) = (none, none) := by
        rw [cellReach_zero_succ, hnone]
        dsimp only
        rw [propEdge_none_none]
        classical
        simp
      unfold cellActive at hact
      rw [hcr] at hact
      simp at hact
  | succ i' =>
    cases j with
    | zero =>
      left
      refine ⟨Nat.succ_pos i', ?_⟩
      by_contra hnot
      have hnone := not_cellActive_eq_none hnot
      simp only [Nat.add_sub_cancel] at hnone
      have hcr : cellReach P Q δ (i' + 1) 0 = (none, none) := by
        rw [cellReach_succ_zero, hnone]
        dsimp only
        rw [propEdge_none_none]
        classical
        simp
      unfold cellActive at hact
      rw [hcr] at hact
      simp at hact
    | succ j' =>
      by_contra hneither
      push Not at hneither
      have hL := not_cellActive_eq_none (hneither.1 (Nat.succ_pos i'))
      have hB := not_cellActive_eq_none (hneither.2 (Nat.succ_pos j'))
      have hcr : cellReach P Q δ (i' + 1) (j' + 1) = (none, none) := by
        rw [cellReach_succ_succ]
        simp only [Nat.add_sub_cancel] at hL hB
        rw [hL, hB]
        dsimp only
        rw [propEdge_none_none, propEdge_none_none]
      unfold cellActive at hact
      rw [hcr] at hact
      simp at hact

private theorem not_cellActive_of_empty_diag {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} {s : ℕ}
    (hempty : ∀ i j : ℕ,
      i < P.numEdges → j < Q.numEdges → i + j = s → ¬ cellActive P Q δ i j) :
    ∀ (k i j : ℕ),
      i < P.numEdges → j < Q.numEdges → i + j = s + k → ¬ cellActive P Q δ i j
  | 0, i, j, hi, hj, hsum => hempty i j hi hj (by omega)
  | k + 1, i, j, hi, hj, hsum => fun hact => by
      rcases cellActive_pred hact (by omega) with ⟨hi0, hL⟩ | ⟨hj0, hB⟩
      · exact not_cellActive_of_empty_diag hempty k (i - 1) j (by omega) hj (by omega) hL
      · exact not_cellActive_of_empty_diag hempty k i (j - 1) hi (by omega) (by omega) hB

private theorem merge_cands_inv {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} {s : ℕ}
    {frontier : List DiagEntry} (hinv : DiagInv P Q δ s frontier) :
    let toRight := (genRightM P.numEdges frontier).ret
    let toUp := (genUpM s Q.numEdges frontier).ret
    let cands := (mergeCandsM toRight toUp).ret
    cands.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ c ∈ cands, c.1 < P.numEdges ∧ c.1 ≤ s + 1 ∧ s + 1 - c.1 < Q.numEdges ∧
      (c.1 > 0 → c.2.1 = cellReach P Q δ (c.1 - 1) (s + 1 - c.1)) ∧
      (s + 1 - c.1 > 0 → c.2.2 = cellReach P Q δ c.1 (s + 1 - c.1 - 1))) ∧
    (∀ i j : ℕ, i < P.numEdges → j < Q.numEdges →
      i + j = s + 1 → cellActive P Q δ i j →
      ∃ l b, (i, l, b) ∈ cands) := by
  intro toRight toUp cands
  have hpwR := genRightM_pairwise P.numEdges frontier hinv.1
  have hpwU := genUpM_pairwise s Q.numEdges frontier hinv.1
  have hspec := mergeCandsM_spec toRight toUp hpwR hpwU
  refine ⟨hspec.1, ?_, ?_⟩
  · intro ⟨i, l, b⟩ hc
    have h := hspec.2.1 i l b hc
    have hbounds : i < P.numEdges ∧ i ≤ s + 1 ∧ s + 1 - i < Q.numEdges := by
      rcases h.2.2 with ⟨l', hl'⟩ | ⟨b', hb'⟩
      · obtain ⟨i₀, hEq, hi₀m, hmem⟩ := (genRightM_mem P.numEdges frontier (i, l')).mp hl'
        have hiEq : i = i₀ + 1 := congrArg Prod.fst hEq
        have hx := hinv.2.1 (i₀, l') hmem
        refine ⟨by omega, by omega, ?_⟩
        have hsub : s + 1 - i = s - i₀ := by omega
        rw [hsub]; exact hx.2.2.1
      · obtain ⟨hup, hmem⟩ := (genUpM_mem s Q.numEdges frontier (i, b')).mp hb'
        have hx := hinv.2.1 (i, b') hmem
        refine ⟨hx.1, by omega, ?_⟩
        have hsub : s + 1 - i = (s - i) + 1 := by omega
        rw [hsub]; exact hup
    refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2, ?_, ?_⟩
    · intro hi0
      rcases h.1 with hmR | ⟨rfl, hnR⟩
      · obtain ⟨i₀, hEq, _, hmem⟩ := (genRightM_mem P.numEdges frontier (i, l)).mp hmR
        have hiEq : i = i₀ + 1 := congrArg Prod.fst hEq
        have hx := hinv.2.1 (i₀, l) hmem
        have h1 : i - 1 = i₀ := by omega
        have h2 : s + 1 - i = s - i₀ := by omega
        rw [h1, h2]; exact hx.2.2.2.1
      · symm
        refine not_cellActive_eq_none fun hact => ?_
        have hmem := hinv.2.2 (i - 1) (s + 1 - i) (by omega) hbounds.2.2 (by omega) hact
        have hmR : (i, cellReach P Q δ (i - 1) (s + 1 - i)) ∈ toRight := by
          rw [genRightM_mem]
          exact ⟨i - 1, Prod.ext (by omega) rfl, by omega, hmem⟩
        exact hnR _ hmR
    · intro hj0
      rcases h.2.1 with hmU | ⟨rfl, hnU⟩
      · obtain ⟨_, hmem⟩ := (genUpM_mem s Q.numEdges frontier (i, b)).mp hmU
        have hx := hinv.2.1 (i, b) hmem
        have hsub : s + 1 - i - 1 = s - i := by omega
        rw [hsub]; exact hx.2.2.2.1
      · symm
        refine not_cellActive_eq_none fun hact => ?_
        have hmem := hinv.2.2 i (s + 1 - i - 1) hbounds.1 (by omega) (by omega) hact
        have hmU : (i, cellReach P Q δ i (s + 1 - i - 1)) ∈ toUp := by
          rw [genUpM_mem]
          exact ⟨by omega, hmem⟩
        exact hnU _ hmU
  · intro i j hi hj hsum hact
    refine hspec.2.2 i ?_
    rcases cellActive_pred hact (by omega) with ⟨hi0, hL⟩ | ⟨hj0, hB⟩
    · left
      refine ⟨cellReach P Q δ (i - 1) j, ?_⟩
      rw [genRightM_mem]
      exact ⟨i - 1, Prod.ext (by omega) rfl, by omega,
        hinv.2.2 (i - 1) j (by omega) hj (by omega) hL⟩
    · right
      refine ⟨cellReach P Q δ i (j - 1), ?_⟩
      rw [genUpM_mem]
      exact ⟨by omega, hinv.2.2 i (j - 1) hi (by omega) (by omega) hB⟩

private theorem filter_cands_card_le {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} (hδ : 0 ≤ δ)
    {s : ℕ} {cands : List DiagCand} (hpw : cands.Pairwise (fun a b => a.1 < b.1))
    (hbounds : ∀ c ∈ cands, c.1 < P.numEdges ∧ c.1 ≤ s ∧ s - c.1 < Q.numEdges) :
    (cands.filter fun c =>
      (cellReach P Q δ c.1 (s - c.1)).1.isSome ||
        (cellReach P Q δ c.1 (s - c.1)).2.isSome).length ≤
      ((freeCells P Q δ).filter fun cell => cell.1.1 + cell.2.1 = s).card := by
  set F := cands.filter fun c =>
    (cellReach P Q δ c.1 (s - c.1)).1.isSome || (cellReach P Q δ c.1 (s - c.1)).2.isSome
  have hFpw : F.Pairwise (fun a b => a.1 < b.1) := hpw.filter _
  let f : Fin F.length → Fin P.numEdges × Fin Q.numEdges := fun idx =>
    have hmem : F[idx.1] ∈ F := List.getElem_mem idx.2
    have hmemC : F[idx.1] ∈ cands := (List.mem_filter.mp hmem).1
    have hb := hbounds F[idx.1] hmemC
    (⟨F[idx.1].1, hb.1⟩, ⟨s - F[idx.1].1, hb.2.2⟩)
  have hf_mem : ∀ idx : Fin F.length,
      f idx ∈ (freeCells P Q δ).filter fun cell => cell.1.1 + cell.2.1 = s := by
    intro idx
    have hmem := List.mem_filter.mp (List.getElem_mem idx.2)
    have hb := hbounds F[idx.1] hmem.1
    have hact : (cellReach P Q δ F[idx.1].1 (s - F[idx.1].1)).1.isSome ∨
        (cellReach P Q δ F[idx.1].1 (s - F[idx.1].1)).2.isSome := by
      simpa [Bool.or_eq_true] using hmem.2
    rw [Finset.mem_filter]
    exact ⟨cellReach_isSome_mem_freeCells P Q hδ ⟨F[idx.1].1, hb.1⟩ ⟨s - F[idx.1].1, hb.2.2⟩ hact,
      by dsimp [f]; omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hEq
    have h1 : F[a.1].1 = F[b.1].1 := by
      have := congrArg (fun p : Fin P.numEdges × Fin Q.numEdges => p.1.1) hEq
      simpa [f] using this
    have hpwF := List.pairwise_iff_getElem.mp hFpw
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Nat.ne_of_lt (hpwF a.1 b.1 a.2 b.2 hlt) h1
    · exact Nat.ne_of_gt (hpwF b.1 a.1 b.2 a.2 hgt) h1
  calc
    F.length = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((freeCells P Q δ).filter fun cell => cell.1.1 + cell.2.1 = s).card := by
      refine Finset.card_le_card fun cell hc => ?_
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hc
      exact hf_mem idx

private noncomputable def bfsLoopM {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (budget : Option ℕ) : ℕ → ℕ → List DiagEntry → ℕ → TimeM ℕ DeciderOutcome
  | _, _, [], _ => do
      TimeM.tick 1
      pure DeciderOutcome.no
  | 0, _, _ :: _, _ => by
      classical
      exact do
        let dEnd ← distM
          (P.vertex ⟨P.numVertices - 1, Nat.sub_lt P.numVertices_pos Nat.zero_lt_one⟩)
          (Q.vertex ⟨Q.numVertices - 1, Nat.sub_lt Q.numVertices_pos Nat.zero_lt_one⟩)
        TimeM.tick 1
        pure (if dEnd ≤ δ then DeciderOutcome.yes else DeciderOutcome.no)
  | rem + 1, s, frontier, accCount => do
      let toRight ← genRightM P.numEdges frontier
      let toUp ← genUpM s Q.numEdges frontier
      let cands ← mergeCandsM toRight toUp
      let res ← evalCandsM P Q δ (s + 1) budget cands accCount
      match res with
      | none => pure DeciderOutcome.timeout
      | some (nextFrontier, count') =>
          bfsLoopM P Q δ budget rem (s + 1) nextFrontier count'

private theorem diagInv_succ_of_evalCands {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ} {s : ℕ}
    {cands : List DiagCand} {nextFrontier : List DiagEntry}
    (hpw : nextFrontier.Pairwise (fun a b => a.1 < b.1))
    (hmem : ∀ x ∈ nextFrontier, x.1 < P.numEdges ∧ x.1 ≤ s + 1 ∧ s + 1 - x.1 < Q.numEdges ∧
      x.2 = cellReach P Q δ x.1 (s + 1 - x.1) ∧ (x.2.1.isSome ∨ x.2.2.isSome))
    (hcov : ∀ c ∈ cands, cellActive P Q δ c.1 (s + 1 - c.1) →
      (c.1, cellReach P Q δ c.1 (s + 1 - c.1)) ∈ nextFrontier)
    (hmerge : ∀ i j : ℕ, i < P.numEdges → j < Q.numEdges → i + j = s + 1 →
      cellActive P Q δ i j → ∃ l b, (i, l, b) ∈ cands) :
    DiagInv P Q δ (s + 1) nextFrontier := by
  refine ⟨hpw, hmem, fun i j hi hj hij hact => ?_⟩
  obtain ⟨l, b, hmemC⟩ := hmerge i j hi hj hij hact
  have hsub : s + 1 - i = j := by omega
  have h := hcov (i, l, b) hmemC (by rwa [hsub])
  rwa [hsub] at h

private theorem bfs_step_time_le {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (budget : Option ℕ) (s accCount : ℕ) (e : DiagEntry) (es : List DiagEntry) :
    let frontier := e :: es
    let toRight := (genRightM P.numEdges frontier).ret
    let toUp := (genUpM s Q.numEdges frontier).ret
    let cands := (mergeCandsM toRight toUp).ret
    (genRightM P.numEdges frontier).time + (genUpM s Q.numEdges frontier).time +
      (mergeCandsM toRight toUp).time +
      (evalCandsM P Q δ (s + 1) budget cands accCount).time ≤
      (32 * d + 86) * frontier.length := by
  intro frontier toRight toUp cands
  have hlenR : toRight.length ≤ frontier.length := genRightM_length_le P.numEdges frontier
  have hlenU : toUp.length ≤ frontier.length := genUpM_length_le s Q.numEdges frontier
  have hlenC : cands.length ≤ 2 * frontier.length := by
    have := mergeCandsM_length_le toRight toUp; dsimp only [cands]; omega
  have htimeR := genRightM_time P.numEdges frontier
  have htimeU := genUpM_time s Q.numEdges frontier
  have htimeM := mergeCandsM_time_le toRight toUp
  have htimeE := evalCandsM_time_le P Q δ (s + 1) budget cands accCount
  have hflen : 1 ≤ frontier.length := by simp [frontier]
  nlinarith

private theorem bfsLoopM_sound {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (budget : Option ℕ) (hP2 : 2 ≤ P.numVertices) (hQ2 : 2 ≤ Q.numVertices) :
    ∀ (rem s : ℕ) (frontier : List DiagEntry) (accCount : ℕ),
      s + rem = (P.numEdges - 1) + (Q.numEdges - 1) →
      DiagInv P Q δ s frontier →
      accCount ≤ ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s).card →
      (∀ B, budget = some B → accCount ≤ B) →
      match (bfsLoopM P Q δ budget rem s frontier accCount).ret with
      | DeciderOutcome.yes => altGodauReachable P Q δ
      | DeciderOutcome.no => ¬ altGodauReachable P Q δ
      | DeciderOutcome.timeout => ∃ B, budget = some B ∧ B < (freeCells P Q δ).card
  | rem, s, [], accCount, hsum, hinv, _, _ => by
      simp only [bfsLoopM, TimeM.ret_bind, TimeM.ret_pure]
      rw [altGodauReachable_iff_of_two_le P Q δ hP2 hQ2]
      rintro ⟨hact, _⟩
      have hempty : ∀ i j : ℕ, i < P.numEdges → j < Q.numEdges → i + j = s →
          ¬ cellActive P Q δ i j := fun i j hi hj hij ha => by
        have hmem := hinv.2.2 i j hi hj hij ha
        simp at hmem
      have hi_lt : P.numEdges - 1 < P.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; omega
      have hj_lt : Q.numEdges - 1 < Q.numEdges := by
        rw [PolygonalCurve.numEdges_eq]; omega
      exact not_cellActive_of_empty_diag hempty rem (P.numEdges - 1) (Q.numEdges - 1)
        hi_lt hj_lt hsum.symm hact
  | 0, s, e :: es, accCount, hsum, hinv, _, _ => by
      classical
      simp only [bfsLoopM, TimeM.ret_bind, TimeM.ret_pure, distM_ret]
      have he := hinv.2.1 e (List.mem_cons_self ..)
      have he1 : e.1 = P.numEdges - 1 := by omega
      have he2 : s - e.1 = Q.numEdges - 1 := by omega
      have hact : (cellReach P Q δ (P.numEdges - 1) (Q.numEdges - 1)).1.isSome ∨
          (cellReach P Q δ (P.numEdges - 1) (Q.numEdges - 1)).2.isSome := by
        rw [← he1, ← he2, ← he.2.2.2.1]; exact he.2.2.2.2
      rw [altGodauReachable_iff_of_two_le P Q δ hP2 hQ2]
      split_ifs with hd
      · exact ⟨hact, hd⟩
      · rintro ⟨_, hd'⟩; exact hd hd'
  | rem + 1, s, e :: es, accCount, hsum, hinv, haccCard, haccB => by
      simp only [bfsLoopM, TimeM.ret_bind]
      set frontier := e :: es
      have hm := merge_cands_inv hinv
      set toRight := (genRightM P.numEdges frontier).ret
      set toUp := (genUpM s Q.numEdges frontier).ret
      set cands := (mergeCandsM toRight toUp).ret
      have heval := evalCandsM_spec P Q hδ (s + 1) budget cands accCount hm.1 hm.2.1 haccB
      cases hres : (evalCandsM P Q δ (s + 1) budget cands accCount).ret with
      | none =>
        rw [hres] at heval
        simp only [TimeM.ret_pure]
        obtain ⟨B, hB, hlt⟩ := heval
        have hdiag := filter_cands_card_le hδ hm.1 fun c hc =>
          ⟨(hm.2.1 c hc).1, (hm.2.1 c hc).2.1, (hm.2.1 c hc).2.2.1⟩
        have hdisj : Disjoint
            ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s)
            ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s + 1) := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          have h1 := (Finset.mem_filter.mp hc1).2
          have h2 := (Finset.mem_filter.mp hc2).2
          omega
        have hsub : ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s) ∪
            ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s + 1) ⊆ freeCells P Q δ := by
          intro c hc
          rcases Finset.mem_union.mp hc with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        have htot : ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s).card +
            ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s + 1).card ≤
            (freeCells P Q δ).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub
        dsimp only [cands] at hlt
        exact ⟨B, hB, by omega⟩
      | some pair =>
        obtain ⟨nextFrontier, count'⟩ := pair
        rw [hres] at heval
        have hnextInv :=
          diagInv_succ_of_evalCands heval.1 heval.2.2.2.2.1 heval.2.2.2.2.2 hm.2.2
        have hnextCard : count' ≤
            ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s + 1).card := by
          have hlen := diagInv_card_diag hδ hnextInv
          have hdisj : Disjoint
              ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s)
              ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s + 1) := by
            rw [Finset.disjoint_left]
            intro c hc1 hc2
            have h1 := (Finset.mem_filter.mp hc1).2
            have h2 := (Finset.mem_filter.mp hc2).2
            omega
          have hsub : ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s) ∪
              ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s + 1) ⊆
              (freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ s + 1 := by
            intro c hc
            rw [Finset.mem_filter]
            rcases Finset.mem_union.mp hc with h1 | h2
            · exact ⟨(Finset.mem_filter.mp h1).1,
                by have := (Finset.mem_filter.mp h1).2; omega⟩
            · exact ⟨(Finset.mem_filter.mp h2).1,
                by have := (Finset.mem_filter.mp h2).2; omega⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at hle
          omega
        exact bfsLoopM_sound P Q hδ budget hP2 hQ2 rem (s + 1) nextFrontier count'
          (by omega) hnextInv hnextCard heval.2.2.1

private theorem bfsLoopM_time_freeCells {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ}
    (hδ : 0 ≤ δ) (budget : Option ℕ) :
    ∀ (rem s : ℕ) (frontier : List DiagEntry) (accCount : ℕ),
      DiagInv P Q δ s frontier →
      (∀ B, budget = some B → accCount ≤ B) →
      (bfsLoopM P Q δ budget rem s frontier accCount).time ≤
        (32 * d + 86) * ((freeCells P Q δ).filter fun c => s ≤ c.1.1 + c.2.1).card +
          (3 * d + 4)
  | _, _, [], _, _, _ => by
      simp only [bfsLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega
  | 0, _, _ :: _, _, _, _ => by
      simp only [bfsLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distM_time]
      omega
  | rem + 1, s, e :: es, accCount, hinv, haccB => by
      simp only [bfsLoopM, TimeM.time_bind]
      set frontier := e :: es
      have hm := merge_cands_inv hinv
      set toRight := (genRightM P.numEdges frontier).ret
      set toUp := (genUpM s Q.numEdges frontier).ret
      set cands := (mergeCandsM toRight toUp).ret
      have hstepCost := bfs_step_time_le P Q δ budget s accCount e es
      dsimp only at hstepCost
      have hdiag := diagInv_card_diag hδ hinv
      have hpart : ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s).card +
          ((freeCells P Q δ).filter fun c => s + 1 ≤ c.1.1 + c.2.1).card ≤
          ((freeCells P Q δ).filter fun c => s ≤ c.1.1 + c.2.1).card := by
        have hdisj : Disjoint
            ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 = s)
            ((freeCells P Q δ).filter fun c => s + 1 ≤ c.1.1 + c.2.1) := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          have h1 := (Finset.mem_filter.mp hc1).2
          have h2 := (Finset.mem_filter.mp hc2).2
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_le_card fun c hc => ?_
        rw [Finset.mem_filter]
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact ⟨(Finset.mem_filter.mp h1).1, by have := (Finset.mem_filter.mp h1).2; omega⟩
        · exact ⟨(Finset.mem_filter.mp h2).1, by have := (Finset.mem_filter.mp h2).2; omega⟩
      have heval := evalCandsM_spec P Q hδ (s + 1) budget cands accCount hm.1 hm.2.1 haccB
      cases hres : (evalCandsM P Q δ (s + 1) budget cands accCount).ret with
      | none =>
        simp only [TimeM.time_pure]
        nlinarith
      | some pair =>
        obtain ⟨nextFrontier, count'⟩ := pair
        rw [hres] at heval
        have hnextInv :=
          diagInv_succ_of_evalCands heval.1 heval.2.2.2.2.1 heval.2.2.2.2.2 hm.2.2
        have hih := bfsLoopM_time_freeCells P Q hδ budget rem (s + 1) nextFrontier count'
          hnextInv heval.2.2.1
        nlinarith

private theorem bfsLoopM_time_budget {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (B : ℕ) :
    ∀ (rem s : ℕ) (frontier : List DiagEntry) (accCount : ℕ),
      DiagInv P Q δ s frontier →
      frontier.length ≤ accCount →
      accCount ≤ B →
      (bfsLoopM P Q δ (some B) rem s frontier accCount).time ≤
        (32 * d + 86) * (B - (accCount - frontier.length)) + (3 * d + 4)
  | _, _, [], _, _, _, _ => by
      simp only [bfsLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega
  | 0, _, _ :: _, _, _, _, _ => by
      simp only [bfsLoopM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distM_time]
      omega
  | rem + 1, s, e :: es, accCount, hinv, hfl, haccB => by
      simp only [bfsLoopM, TimeM.time_bind]
      set frontier := e :: es
      have hm := merge_cands_inv hinv
      set toRight := (genRightM P.numEdges frontier).ret
      set toUp := (genUpM s Q.numEdges frontier).ret
      set cands := (mergeCandsM toRight toUp).ret
      have hstepCost := bfs_step_time_le P Q δ (some B) s accCount e es
      dsimp only at hstepCost
      have haccB' : ∀ B', some B = some B' → accCount ≤ B' := by
        intro B' hEq; cases hEq; exact haccB
      have heval := evalCandsM_spec P Q hδ (s + 1) (some B) cands accCount hm.1 hm.2.1 haccB'
      cases hres : (evalCandsM P Q δ (s + 1) (some B) cands accCount).ret with
      | none =>
        simp only [TimeM.time_pure]
        have hle : frontier.length ≤ B - (accCount - frontier.length) := by omega
        nlinarith
      | some pair =>
        obtain ⟨nextFrontier, count'⟩ := pair
        rw [hres] at heval
        have hnextInv :=
          diagInv_succ_of_evalCands heval.1 heval.2.2.2.2.1 heval.2.2.2.2.2 hm.2.2
        have hcntEq : count' = accCount + nextFrontier.length := heval.2.1
        have hih := bfsLoopM_time_budget P Q hδ B rem (s + 1) nextFrontier count'
          hnextInv (by omega) (heval.2.2.1 B rfl)
        have htele : frontier.length + (B - (count' - nextFrontier.length)) =
            B - (accCount - frontier.length) := by omega
        nlinarith

private noncomputable def checkAllVertsM {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (Q : PolygonalCurve d) (δ : ℝ) : ∀ (n : ℕ), n ≤ Q.numVertices → TimeM ℕ Bool
  | 0, _ => do TimeM.tick 1; pure true
  | n + 1, hn => by
      classical
      exact do
        let ok ← checkAllVertsM p Q δ n (Nat.le_of_succ_le hn)
        if !ok then
          pure false
        else
          let distVal ← distM p (Q.vertex ⟨n, hn⟩)
          TimeM.tick 1
          pure (decide (distVal ≤ δ))

private theorem checkAllVertsM_ret {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (Q : PolygonalCurve d) (δ : ℝ) :
    ∀ (n : ℕ) (hn : n ≤ Q.numVertices),
      (checkAllVertsM p Q δ n hn).ret = true ↔
        ∀ j : Fin n, dist p (Q.vertex ⟨j.1, lt_of_lt_of_le j.2 hn⟩) ≤ δ
  | 0, _ => by simp [checkAllVertsM]
  | n + 1, hn => by
      classical
      have hih := checkAllVertsM_ret p Q δ n (Nat.le_of_succ_le hn)
      simp only [checkAllVertsM, TimeM.ret_bind]
      cases hok : (checkAllVertsM p Q δ n (Nat.le_of_succ_le hn)).ret with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, TimeM.ret_pure, Bool.false_eq_true, false_iff]
        intro hall
        have : (checkAllVertsM p Q δ n (Nat.le_of_succ_le hn)).ret = true :=
          hih.mpr fun j => hall ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        rw [hok] at this; simp at this
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
          TimeM.ret_pure, distM_ret, decide_eq_true_eq]
        constructor
        · intro hlast j
          by_cases hlt : j.1 < n
          · exact hih.mp hok ⟨j.1, hlt⟩
          · have hEq : j.1 = n := by omega
            simpa [hEq] using hlast
        · intro hall
          exact hall ⟨n, Nat.lt_succ_self n⟩

private theorem checkAllVertsM_time_le {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (Q : PolygonalCurve d) (δ : ℝ) :
    ∀ (n : ℕ) (hn : n ≤ Q.numVertices),
      (checkAllVertsM p Q δ n hn).time ≤ (3 * d + 4) * n + 1
  | 0, _ => by simp [checkAllVertsM]
  | n + 1, hn => by
      classical
      simp only [checkAllVertsM, TimeM.time_bind]
      have hih := checkAllVertsM_time_le p Q δ n (Nat.le_of_succ_le hn)
      split_ifs
      · simp only [TimeM.time_pure]; nlinarith
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, distM_time]
        nlinarith

/-- Diagonal-wave BFS explorer deciding whether `d_F(P, Q) ≤ δ` with optional active-cell budget
`budget : Option ℕ`. When `budget = none`, performs an exact search; when `budget = some B`,
returns `.timeout` if more than `B` reachable cells are discovered. -/
noncomputable def exploreReachableM {d : ℕ} (P Q : PolygonalCurve d) (δ : ℝ)
    (budget : Option ℕ) : TimeM ℕ DeciderOutcome :=
  if P.numVertices = 1 then do
    let ok ← checkAllVertsM (P.vertex ⟨0, P.numVertices_pos⟩) Q δ Q.numVertices le_rfl
    pure (if ok then DeciderOutcome.yes else DeciderOutcome.no)
  else if Q.numVertices = 1 then do
    let ok ← checkAllVertsM (Q.vertex ⟨0, Q.numVertices_pos⟩) P δ P.numVertices le_rfl
    pure (if ok then DeciderOutcome.yes else DeciderOutcome.no)
  else by
    classical
    exact do
      let d0 ← distM (P.vertex ⟨0, P.numVertices_pos⟩) (Q.vertex ⟨0, Q.numVertices_pos⟩)
      TimeM.tick 1
      if d0 ≤ δ then
        match budget with
        | some 0 => pure DeciderOutcome.timeout
        | some (B' + 1) =>
          let rem := (P.numEdges - 1) + (Q.numEdges - 1)
          bfsLoopM P Q δ (some (B' + 1)) rem 0 [(0, (some 0, some 0))] 1
        | none =>
          let rem := (P.numEdges - 1) + (Q.numEdges - 1)
          bfsLoopM P Q δ none rem 0 [(0, (some 0, some 0))] 1
      else
        pure DeciderOutcome.no

private theorem diagInv_zero_singleton {d : ℕ} {P Q : PolygonalCurve d} {δ : ℝ}
    (hPe : 0 < P.numEdges) (hQe : 0 < Q.numEdges)
    (h00 : cellReach P Q δ 0 0 = (some 0, some 0)) :
    DiagInv P Q δ 0 [(0, (some 0, some 0))] := by
  refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
  · intro x hx
    rcases List.mem_singleton.mp hx with rfl
    exact ⟨hPe, le_rfl, hQe, h00.symm, Or.inl rfl⟩
  · intro i j _ _ hij _
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [h00]; exact List.mem_singleton.mpr rfl

/-- Complete correctness of `exploreReachableM` for `0 ≤ δ`:
- `.yes` implies `frechetDist P Q ≤ δ`,
- `.no` implies `δ < frechetDist P Q`,
- `.timeout` implies `budget = some B` with `B < (freeCells P Q δ).card`. -/
theorem exploreReachableM_sound {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ)
    (budget : Option ℕ) :
    match (exploreReachableM P Q δ budget).ret with
    | DeciderOutcome.yes => frechetDist P Q ≤ δ
    | DeciderOutcome.no => δ < frechetDist P Q
    | DeciderOutcome.timeout => ∃ B, budget = some B ∧ B < (freeCells P Q δ).card := by
  unfold exploreReachableM
  by_cases hP1 : P.numVertices = 1
  · rw [ite_eq_left hP1]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    cases hok :
        (checkAllVertsM (P.vertex ⟨0, P.numVertices_pos⟩) Q δ Q.numVertices le_rfl).ret with
    | true =>
      simp only [↓reduceIte]
      rw [frechetDist_le_iff_altGodau P Q hδ, altGodauReachable_iff_of_one_left P Q δ hP1]
      exact (checkAllVertsM_ret _ Q δ Q.numVertices le_rfl).mp hok
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hle
      push Not at hle
      have hall := (altGodauReachable_iff_of_one_left P Q δ hP1).mp
        ((frechetDist_le_iff_altGodau P Q hδ).mp hle)
      have ht := (checkAllVertsM_ret _ Q δ Q.numVertices le_rfl).mpr hall
      rw [hok] at ht; simp at ht
  · rw [ite_eq_right hP1]
    by_cases hQ1 : Q.numVertices = 1
    · rw [ite_eq_left hQ1]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      cases hok :
          (checkAllVertsM (Q.vertex ⟨0, Q.numVertices_pos⟩) P δ P.numVertices le_rfl).ret with
      | true =>
        simp only [↓reduceIte]
        rw [frechetDist_le_iff_altGodau P Q hδ,
          altGodauReachable_iff_of_one_right P Q δ hP1 hQ1]
        intro i
        rw [dist_comm]
        exact (checkAllVertsM_ret _ P δ P.numVertices le_rfl).mp hok i
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hle
        push Not at hle
        have hall := (altGodauReachable_iff_of_one_right P Q δ hP1 hQ1).mp
          ((frechetDist_le_iff_altGodau P Q hδ).mp hle)
        have ht := (checkAllVertsM_ret _ P δ P.numVertices le_rfl).mpr fun i => by
          rw [dist_comm]; exact hall i
        rw [hok] at ht; simp at ht
    · rw [ite_eq_right hQ1]
      have hP2 : 2 ≤ P.numVertices := by have := P.numVertices_pos; omega
      have hQ2 : 2 ≤ Q.numVertices := by have := Q.numVertices_pos; omega
      have hPe : 0 < P.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hQe : 0 < Q.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      classical
      simp only [TimeM.ret_bind, distM_ret]
      split_ifs with hd0
      · have h00 : cellReach P Q δ 0 0 = (some 0, some 0) := by
          rw [cellReach_zero_zero, ite_eq_left hd0]
        have h00_mem : (⟨0, hPe⟩, ⟨0, hQe⟩) ∈ freeCells P Q δ :=
          cellReach_isSome_mem_freeCells P Q hδ ⟨0, hPe⟩ ⟨0, hQe⟩ (by rw [h00]; left; simp)
        have h00_diag : 1 ≤ ((freeCells P Q δ).filter fun c => c.1.1 + c.2.1 ≤ 0).card := by
          refine Finset.card_pos.mpr ⟨(⟨0, hPe⟩, ⟨0, hQe⟩), ?_⟩
          rw [Finset.mem_filter]; exact ⟨h00_mem, by simp⟩
        have hinv0 := diagInv_zero_singleton hPe hQe h00
        cases budget with
        | none =>
          have hbfs := bfsLoopM_sound P Q hδ none hP2 hQ2
            ((P.numEdges - 1) + (Q.numEdges - 1)) 0 [(0, (some 0, some 0))] 1
            (by omega) hinv0 h00_diag (by simp)
          cases hres : (bfsLoopM P Q δ none ((P.numEdges - 1) + (Q.numEdges - 1)) 0
              [(0, (some 0, some 0))] 1).ret with
          | yes =>
            rw [hres] at hbfs
            exact (frechetDist_le_iff_altGodau P Q hδ).mpr hbfs
          | no =>
            rw [hres] at hbfs
            by_contra hle; push Not at hle
            exact hbfs ((frechetDist_le_iff_altGodau P Q hδ).mp hle)
          | timeout =>
            rw [hres] at hbfs; exact hbfs
        | some B =>
          cases B with
          | zero =>
            simp only [TimeM.ret_pure]
            exact ⟨0, rfl, Finset.card_pos.mpr ⟨_, h00_mem⟩⟩
          | succ B' =>
            have hbfs := bfsLoopM_sound P Q hδ (some (B' + 1)) hP2 hQ2
              ((P.numEdges - 1) + (Q.numEdges - 1)) 0 [(0, (some 0, some 0))] 1
              (by omega) hinv0 h00_diag (fun B'' hEq => by cases hEq; omega)
            cases hres : (bfsLoopM P Q δ (some (B' + 1)) ((P.numEdges - 1) + (Q.numEdges - 1)) 0
                [(0, (some 0, some 0))] 1).ret with
            | yes =>
              rw [hres] at hbfs
              exact (frechetDist_le_iff_altGodau P Q hδ).mpr hbfs
            | no =>
              rw [hres] at hbfs
              by_contra hle; push Not at hle
              exact hbfs ((frechetDist_le_iff_altGodau P Q hδ).mp hle)
            | timeout =>
              rw [hres] at hbfs; exact hbfs
      · simp only [TimeM.ret_pure]
        have hstart := dist_start_le_frechetDist P Q
        linarith

/-- When invoked without a budget (`budget = none`), `exploreReachableM` never times out. -/
theorem exploreReachableM_none_ne_timeout {d : ℕ} (P Q : PolygonalCurve d) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (exploreReachableM P Q δ none).ret ≠ DeciderOutcome.timeout := by
  have hs := exploreReachableM_sound P Q hδ none
  cases h : (exploreReachableM P Q δ none).ret with
  | yes => simp
  | no => simp
  | timeout =>
    rw [h] at hs
    obtain ⟨B, hB, _⟩ := hs
    simp at hB

/-- Running time of `exploreReachableM` bounded by the free-space complexity
`|(freeCells P Q δ)|` (for any budget, including `none`). -/
theorem exploreReachableM_time_le_freeCells {d : ℕ} (hd : 1 ≤ d)
    (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ) (budget : Option ℕ) :
    (exploreReachableM P Q δ budget).time ≤
      120 * d * ((freeCells P Q δ).card + P.numVertices + Q.numVertices) := by
  unfold exploreReachableM
  by_cases hP1 : P.numVertices = 1
  · rw [ite_eq_left hP1]
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    have ht := checkAllVertsM_time_le
      (P.vertex ⟨0, P.numVertices_pos⟩) Q δ Q.numVertices le_rfl
    have hQpos : 1 ≤ Q.numVertices := Q.numVertices_pos
    nlinarith
  · rw [ite_eq_right hP1]
    by_cases hQ1 : Q.numVertices = 1
    · rw [ite_eq_left hQ1]
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have ht := checkAllVertsM_time_le
        (Q.vertex ⟨0, Q.numVertices_pos⟩) P δ P.numVertices le_rfl
      have hPpos : 1 ≤ P.numVertices := P.numVertices_pos
      nlinarith
    · rw [ite_eq_right hQ1]
      have hP2 : 2 ≤ P.numVertices := by have := P.numVertices_pos; omega
      have hQ2 : 2 ≤ Q.numVertices := by have := Q.numVertices_pos; omega
      have hPe : 0 < P.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hQe : 0 < Q.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      classical
      simp only [TimeM.time_bind, TimeM.time_tick, distM_time, distM_ret]
      split_ifs with hd0
      · have h00 : cellReach P Q δ 0 0 = (some 0, some 0) := by
          rw [cellReach_zero_zero, ite_eq_left hd0]
        have hinv0 := diagInv_zero_singleton hPe hQe h00
        cases budget with
        | none =>
          have ht := bfsLoopM_time_freeCells P Q hδ none
            ((P.numEdges - 1) + (Q.numEdges - 1)) 0 [(0, (some 0, some 0))] 1 hinv0 (by simp)
          have hsub : ((freeCells P Q δ).filter fun c => 0 ≤ c.1.1 + c.2.1).card ≤
              (freeCells P Q δ).card := Finset.card_filter_le _ _
          nlinarith
        | some B =>
          cases B with
          | zero =>
            simp only [TimeM.time_pure]; nlinarith
          | succ B' =>
            have ht := bfsLoopM_time_freeCells P Q hδ (some (B' + 1))
              ((P.numEdges - 1) + (Q.numEdges - 1)) 0 [(0, (some 0, some 0))] 1 hinv0
              (fun B'' hEq => by cases hEq; omega)
            have hsub : ((freeCells P Q δ).filter fun c => 0 ≤ c.1.1 + c.2.1).card ≤
                (freeCells P Q δ).card := Finset.card_filter_le _ _
            nlinarith
      · simp only [TimeM.time_pure]; nlinarith

/-- Running time of budgeted `exploreReachableM` bounded strictly by the cell budget `B` (plus
linear curve size for 1-vertex inputs). -/
theorem exploreReachableM_time_le_budget {d : ℕ} (hd : 1 ≤ d)
    (P Q : PolygonalCurve d) {δ : ℝ} (hδ : 0 ≤ δ) (B : ℕ) :
    (exploreReachableM P Q δ (some B)).time ≤
      120 * d * (B + P.numVertices + Q.numVertices) := by
  unfold exploreReachableM
  by_cases hP1 : P.numVertices = 1
  · rw [ite_eq_left hP1]
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    have ht := checkAllVertsM_time_le
      (P.vertex ⟨0, P.numVertices_pos⟩) Q δ Q.numVertices le_rfl
    have hQpos : 1 ≤ Q.numVertices := Q.numVertices_pos
    nlinarith
  · rw [ite_eq_right hP1]
    by_cases hQ1 : Q.numVertices = 1
    · rw [ite_eq_left hQ1]
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have ht := checkAllVertsM_time_le
        (Q.vertex ⟨0, Q.numVertices_pos⟩) P δ P.numVertices le_rfl
      have hPpos : 1 ≤ P.numVertices := P.numVertices_pos
      nlinarith
    · rw [ite_eq_right hQ1]
      have hP2 : 2 ≤ P.numVertices := by have := P.numVertices_pos; omega
      have hQ2 : 2 ≤ Q.numVertices := by have := Q.numVertices_pos; omega
      have hPe : 0 < P.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      have hQe : 0 < Q.numEdges := by rw [PolygonalCurve.numEdges_eq]; omega
      classical
      simp only [TimeM.time_bind, TimeM.time_tick, distM_time, distM_ret]
      split_ifs with hd0
      · have h00 : cellReach P Q δ 0 0 = (some 0, some 0) := by
          rw [cellReach_zero_zero, ite_eq_left hd0]
        have hinv0 := diagInv_zero_singleton hPe hQe h00
        cases B with
        | zero =>
          simp only [TimeM.time_pure]; nlinarith
        | succ B' =>
          have ht := bfsLoopM_time_budget P Q hδ (B' + 1)
            ((P.numEdges - 1) + (Q.numEdges - 1)) 0 [(0, (some 0, some 0))] 1 hinv0
            (by simp) (by omega)
          simp only [List.length_singleton, Nat.sub_self, Nat.sub_zero] at ht
          nlinarith
      · simp only [TimeM.time_pure]; nlinarith

end Papers.arxiv_2508_10537

