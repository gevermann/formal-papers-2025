module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.GPSSConstruction
public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of General Position Subset Selection (`GPSS`) over `ℚ`

This module completes the `NP`-hardness proof of **General Position Subset Selection** (`GPSS`) over
rational planar coordinates (Froese et al., 2017), invoked in the proof of Theorem 2 (`thm:hard-r`)
of Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle, *Fault-Tolerant Matroid
Bases* (`arXiv:2506.22010`).

## Main results

- `gpssReduction_mem_iff`: soundness and completeness of `gpssReduction` from `ExactThreeSAT`.
- `computableInPolyTime_gpssReduction`: polynomial-time computability of `gpssReduction`.
- `gpss_npHard`: `NPHard encGPSSInstance GPSS`.
-/

public section

open Set Function Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Papers.arxiv_2506_22010

section GPSSHardnessProof

/-- Correctness of `gpssReduction`: `φ ∈ ExactThreeSAT ↔ gpssReduction φ ∈ GPSS`. -/
theorem gpssReduction_mem_iff (φ : CNF ℕ) :
    φ ∈ ExactThreeSAT ↔ gpssReduction φ ∈ GPSS := by
  classical
  rw [gpssReduction_eq]
  change ((∀ c ∈ φ, c.length = 3) ∧ φ.Satisfiable) ↔ _
  by_cases hemp : φ.isEmpty = true
  · simp only [hemp, ↓reduceIte, mem_GPSS_iff, le_refl, true_and]
    have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    refine ⟨fun _ ↦ ⟨{((0 : ℚ), (0 : ℚ))}, by simp, by simp, ?_⟩,
      fun _ ↦ ⟨fun _ h ↦ by simp at h, ⟨fun _ ↦ false, rfl⟩⟩⟩
    intro a ha b hb c hc hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases h3b : (φ.all fun c ↦ c.length == 3) = true
    · simp only [h3b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_GPSS_iff]
      have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc ↦ by
        have := List.all_eq_true.mp h3b c hc; simpa using this
      let vars := φ.distinctVars
      let n := vars.length
      let m := φ.length
      have hm_pos : 1 ≤ m := by
        have hne : φ ≠ [] := fun h ↦ hemp (by simp [h])
        exact Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_ne_nil hne).ne'
      have hp_pos : 1 ≤ 2 * φ.distinctVars.length + 9 * φ.length := by omega
      rw [iff_true_intro h3, true_and]
      simp only [hp_pos, true_and]
      let ops := buildGPSSOps φ
      let B := coordBound ops.length
      let pts := ops.foldl (gpssStep (coordBound ops.length)) []
      have hspec := foldl_gpssStep_spec ops (opsValid2_buildGPSSOps φ h3) ops.length le_rfl
      simp only [List.take_length] at hspec
      obtain ⟨hpts_len, hpts_nd, hpts_col, _⟩ := hspec
      change pts.length = ops.length at hpts_len
      change pts.Nodup at hpts_nd
      have hops_len : ops.length = 3 * n + 12 * m := length_buildGPSSOps φ
      let qpt (idx : ℕ) (hidx : idx < 3 * n + 12 * m) : ℚ × ℚ :=
        let p := pts[idx]'(by omega)
        ((p.1 : ℚ), (p.2 : ℚ))
      have hqpt_inj : ∀ i j (hi : i < 3 * n + 12 * m) (hj : j < 3 * n + 12 * m),
          qpt i hi = qpt j hj → i = j := by
        intro i j hi hj h
        have hp : pts[i]'(by omega) = pts[j]'(by omega) := by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
        exact (hpts_nd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hp
      have hqpt_mem : ∀ i (hi : i < 3 * n + 12 * m),
          qpt i hi ∈ pts.map fun p ↦ ((p.1 : ℚ), (p.2 : ℚ)) := fun i hi ↦
        List.mem_map.mpr ⟨pts[i]'(by omega), List.getElem_mem _, rfl⟩
      have hget_var_ops : ∀ i (hi : i < n),
          ops[3 * i + 2]'(by omega) = (true, (3 * i, 3 * i + 1)) := by
        intro i hi
        let Lvar := (List.range n).flatMap fun i ↦
          [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))]
        let Lcls := (List.range m).flatMap fun j ↦
          let base := 3 * n + 12 * j; let c := φ.getD j []
          [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
           (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
           (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
           (false, (0, 0)), (true, (base + 2, base + 9)), (true, (base + 9, litPointIdx vars c 2))]
        have hlenv : Lvar.length = 3 * n := by
          rw [length_flatMap_const _ _ 3 (fun _ _ ↦ rfl), List.length_range]; ring
        have h1 : (Lvar ++ Lcls)[3 * i + 2]'(by rw [List.length_append, hlenv]; omega) =
            Lvar[3 * i + 2]'(by rw [hlenv]; omega) :=
          List.getElem_append_left (by rw [hlenv]; omega)
        have h2 := getElem_flatMap_range n 3 (fun i ↦
            [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))])
          (by omega) (fun _ _ ↦ rfl) (3 * i + 2) (by rw [hlenv]; omega)
        exact h1.trans (h2.trans (by
          simp [show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega]))
      have hget_cls_ops : ∀ j (hj : j < m), ∀ o (ho : o < 12),
          ops[3 * n + 12 * j + o]'(by omega) =
            (let base := 3 * n + 12 * j; let c := φ.getD j []
             [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
              (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
              (false, (0, 0)), (true, (base + 1, base + 6)),
              (true, (base + 6, litPointIdx vars c 1)),
              (false, (0, 0)), (true, (base + 2, base + 9)),
              (true, (base + 9, litPointIdx vars c 2))])[o]'ho := by
        intro j hj o ho
        let Lvar := (List.range n).flatMap fun i ↦
          [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))]
        let Lcls := (List.range m).flatMap fun j ↦
          let base := 3 * n + 12 * j; let c := φ.getD j []
          [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
           (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
           (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
           (false, (0, 0)), (true, (base + 2, base + 9)), (true, (base + 9, litPointIdx vars c 2))]
        have hlenv : Lvar.length = 3 * n := by
          rw [length_flatMap_const _ _ 3 (fun _ _ ↦ rfl), List.length_range]; ring
        have hlenc : Lcls.length = 12 * m := by
          rw [length_flatMap_const _ _ 12 (fun _ _ ↦ rfl), List.length_range]; ring
        have h1 : (Lvar ++ Lcls)[3 * n + 12 * j + o]'(by
              rw [List.length_append, hlenv, hlenc]; omega) =
            Lcls[3 * n + 12 * j + o - Lvar.length]'(by rw [hlenv, hlenc]; omega) :=
          List.getElem_append_right (by rw [hlenv]; omega)
        have h := getElem_flatMap_range m 12 (fun j ↦
          let base := 3 * n + 12 * j; let c := φ.getD j []
          [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
           (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
           (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
           (false, (0, 0)), (true, (base + 2, base + 9)),
           (true, (base + 9, litPointIdx vars c 2))]) (by omega) (fun _ _ ↦ rfl)
          (12 * j + o) (by rw [hlenc]; omega)
        have hsub : 3 * n + 12 * j + o - Lvar.length = 12 * j + o := by omega
        exact h1.trans (by
          simpa only [hsub, show (12 * j + o) / 12 = j by omega,
            show (12 * j + o) % 12 = o by omega] using h)
      have hlit_lt : ∀ j < m, ∀ a < 3, litPointIdx vars (φ.getD j []) a < 3 * n := by
        intro j hj a ha
        rw [litPointIdx_eq, List.getD_eq_getElem _ _ hj]
        have hcl : φ[j].length = 3 := h3 φ[j] (List.getElem_mem hj)
        rw [List.getD_eq_getElem _ _ (by omega)]
        have hmem : (φ[j][a]'(by omega)).1 ∈ vars :=
          CNF.mem_distinctVars.mpr
            (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, (φ[j][a]'(by omega)).2,
              List.getElem_mem _⟩)
        have hidx : vars.idxOf (φ[j][a]'(by omega)).1 < n := List.idxOf_lt_length_of_mem hmem
        split_ifs <;> omega
      constructor
      · -- Completeness (`→`): satisfying `σ` gives a `(2n + 9m)`-point general-position set
        rintro ⟨σ, hσ⟩
        have hσ_clauses := (CNF.eval_eq_true_iff σ φ).mp hσ
        have hsat_idx : ∀ j : Fin m, ∃ a : Fin 3,
            (φ[j.1][a.1]'(by have := h3 φ[j.1] (List.getElem_mem j.2); omega)).eval σ = true := by
          intro j
          have hcl := hσ_clauses φ[j.1] (List.getElem_mem j.2)
          obtain ⟨lit, hlit_mem, hlit_eval⟩ := (Clause.eval_eq_true_iff σ φ[j.1]).mp hcl
          obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hlit_mem
          have ha3 : a < 3 := by have := h3 φ[j.1] (List.getElem_mem j.2); omega
          exact ⟨⟨a, ha3⟩, by simpa [Literal.eval] using hlit_eval⟩
        let pick (j : Fin m) : Fin 3 := Classical.choose (hsat_idx j)
        have hpick : ∀ j : Fin m,
            (φ[j.1][(pick j).1]'(by have := h3 φ[j.1] (List.getElem_mem j.2); omega)).eval σ =
              true := fun j ↦ Classical.choose_spec (hsat_idx j)
        let keepIdx (idx : ℕ) : Prop :=
          if idx < 3 * n then
            let i := idx / 3
            if idx % 3 = 0 then σ (vars.getD i 0) = false
            else if idx % 3 = 1 then σ (vars.getD i 0) = true
            else True
          else
            let j := (idx - 3 * n) / 12
            let o := (idx - 3 * n) % 12
            if hj : j < m then
              let astar := (pick ⟨j, hj⟩).1
              match o with
              | 0 => astar ≠ 0
              | 1 => astar ≠ 1
              | 2 => astar ≠ 2
              | 3 => astar = 0
              | 6 => astar = 1
              | 9 => astar = 2
              | _ => True
            else False
        let Sidx : Finset (Fin (3 * n + 12 * m)) :=
          Finset.univ.filter fun idx ↦ keepIdx idx.1
        let Q : Finset (ℚ × ℚ) := Sidx.image fun idx ↦ qpt idx.1 idx.2
        have hQ_sub : ∀ q ∈ Q, q ∈ pts.map fun p ↦ ((p.1 : ℚ), (p.2 : ℚ)) := by
          intro q hq
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hq
          exact hqpt_mem idx.1 idx.2
        have hQ_card : Q.card = 2 * n + 9 * m := by
          rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (hqpt_inj a.1 b.1 a.2 b.2 h)]
          let varF : Fin n → Finset (Fin (3 * n + 12 * m)) := fun i ↦
            Finset.univ.filter fun idx ↦ idx.1 / 3 = i.1 ∧ idx.1 < 3 * n ∧ keepIdx idx.1
          let clsF : Fin m → Finset (Fin (3 * n + 12 * m)) := fun j ↦
            Finset.univ.filter fun idx ↦ 3 * n ≤ idx.1 ∧ (idx.1 - 3 * n) / 12 = j.1 ∧ keepIdx idx.1
          have hS_eq : Sidx = (Finset.univ.biUnion varF) ∪ (Finset.univ.biUnion clsF) := by
            ext idx
            simp only [Sidx, varF, clsF, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro hk
              by_cases hv : idx.1 < 3 * n
              · exact Or.inl ⟨⟨idx.1 / 3, by omega⟩, rfl, hv, hk⟩
              · exact Or.inr ⟨⟨(idx.1 - 3 * n) / 12, by omega⟩, by omega, rfl, hk⟩
            · rintro (⟨_, _, _, hk⟩ | ⟨_, _, _, hk⟩) <;> exact hk
          have hdisj_vc : Disjoint (Finset.univ.biUnion varF) (Finset.univ.biUnion clsF) := by
            rw [Finset.disjoint_left]
            intro idx h1 h2
            obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
            obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
            simp only [varF, clsF, Finset.mem_filter] at h1' h2'
            omega
          have hdisj_v : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
              varF := by
            intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro idx h1 h2
            simp only [varF, Finset.mem_filter] at h1 h2
            exact hne (Fin.ext (h1.2.1.symm.trans h2.2.1))
          have hdisj_c : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
              clsF := by
            intro j₁ _ j₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro idx h1 h2
            simp only [clsF, Finset.mem_filter] at h1 h2
            exact hne (Fin.ext (h1.2.2.1.symm.trans h2.2.2.1))
          have hvar_card : ∀ i : Fin n, (varF i).card = 2 := by
            intro i
            let tV : Fin (3 * n + 12 * m) := ⟨3 * i.1, by omega⟩
            let fV : Fin (3 * n + 12 * m) := ⟨3 * i.1 + 1, by omega⟩
            let gV : Fin (3 * n + 12 * m) := ⟨3 * i.1 + 2, by omega⟩
            cases hσi : σ (vars.getD i.1 0) with
            | true =>
              have heq : varF i = {fV, gV} := by
                ext idx
                simp only [varF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, fV, gV]
                constructor
                · rintro ⟨hdiv, hlt, hk⟩
                  simp only [keepIdx, hlt, ↓reduceIte, hdiv, hσi] at hk
                  have hm3 : idx.1 % 3 < 3 := Nat.mod_lt _ (by omega)
                  have hd := Nat.div_add_mod idx.1 3
                  interval_cases hrem : idx.1 % 3
                  · simp only [↓reduceIte, Bool.true_eq_false] at hk
                  · left; omega
                  · right; omega
                · rintro (h | h)
                  · rw [h]; refine ⟨by omega, by omega, ?_⟩
                    simp only [keepIdx, show 3 * i.1 + 1 < 3 * n by omega, ↓reduceIte,
                      show (3 * i.1 + 1) % 3 = 1 by omega, Nat.reduceEqDiff,
                      show (3 * i.1 + 1) / 3 = i.1 by omega, hσi]
                  · rw [h]; refine ⟨by omega, by omega, ?_⟩
                    simp only [keepIdx, show 3 * i.1 + 2 < 3 * n by omega, ↓reduceIte,
                      show (3 * i.1 + 2) % 3 = 2 by omega, Nat.reduceEqDiff]
              rw [heq, Finset.card_pair (by simp [Fin.ext_iff, fV, gV])]
            | false =>
              have heq : varF i = {tV, gV} := by
                ext idx
                simp only [varF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, tV, gV]
                constructor
                · rintro ⟨hdiv, hlt, hk⟩
                  simp only [keepIdx, hlt, ↓reduceIte, hdiv, hσi] at hk
                  have hm3 : idx.1 % 3 < 3 := Nat.mod_lt _ (by omega)
                  have hd := Nat.div_add_mod idx.1 3
                  interval_cases hrem : idx.1 % 3
                  · left; omega
                  · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true] at hk
                  · right; omega
                · rintro (h | h)
                  · rw [h]; refine ⟨by omega, by omega, ?_⟩
                    simp only [keepIdx, show 3 * i.1 < 3 * n by omega, ↓reduceIte,
                      show (3 * i.1) % 3 = 0 by omega, show (3 * i.1) / 3 = i.1 by omega, hσi]
                  · rw [h]; refine ⟨by omega, by omega, ?_⟩
                    simp only [keepIdx, show 3 * i.1 + 2 < 3 * n by omega, ↓reduceIte,
                      show (3 * i.1 + 2) % 3 = 2 by omega, Nat.reduceEqDiff]
              rw [heq, Finset.card_pair (by simp [Fin.ext_iff, tV, gV])]
          have hcls_card : ∀ j : Fin m, (clsF j).card = 9 := by
            intro j
            let astar := (pick j).1
            have hastar : astar < 3 := (pick j).2
            let goodBool (a : ℕ) (o : Fin 12) : Bool :=
              match o.1 with
              | 0 => a != 0 | 1 => a != 1 | 2 => a != 2
              | 3 => a == 0 | 6 => a == 1 | 9 => a == 2
              | _ => true
            let goodOff : Finset (Fin 12) := Finset.univ.filter fun o ↦ goodBool astar o = true
            have hgoodOff_card : goodOff.card = 9 := by
              dsimp only [goodOff]
              have h0 : (Finset.univ.filter fun o : Fin 12 ↦ goodBool 0 o = true).card = 9 := by
                decide
              have h1 : (Finset.univ.filter fun o : Fin 12 ↦ goodBool 1 o = true).card = 9 := by
                decide
              have h2 : (Finset.univ.filter fun o : Fin 12 ↦ goodBool 2 o = true).card = 9 := by
                decide
              interval_cases astar <;> assumption
            have hgb_iff : ∀ o : Fin 12, goodBool astar o = true ↔
                match o.1 with
                | 0 => astar ≠ 0 | 1 => astar ≠ 1 | 2 => astar ≠ 2
                | 3 => astar = 0 | 6 => astar = 1 | 9 => astar = 2
                | _ => True := fun ⟨o, ho⟩ ↦ by
              interval_cases o <;> simp [goodBool]
            have himg : goodOff.image (fun o : Fin 12 ↦
                (⟨3 * n + 12 * j.1 + o.1, by omega⟩ : Fin (3 * n + 12 * m))) = clsF j := by
              ext idx
              simp only [Finset.mem_image, goodOff, clsF, Finset.mem_filter, Finset.mem_univ,
                true_and]
              constructor
              · rintro ⟨o, ho, rfl⟩
                dsimp only
                refine ⟨by omega, by omega, ?_⟩
                simp only [keepIdx, show ¬ (3 * n + 12 * j.1 + o.1 < 3 * n) by omega, ↓reduceIte,
                  show (3 * n + 12 * j.1 + o.1 - 3 * n) / 12 = j.1 by omega,
                  show (3 * n + 12 * j.1 + o.1 - 3 * n) % 12 = o.1 by omega, j.2, ↓reduceDIte]
                exact (hgb_iff o).mp ho
              · rintro ⟨hge, hdiv, hk⟩
                have ho_lt : (idx.1 - 3 * n) % 12 < 12 := Nat.mod_lt _ (by omega)
                refine ⟨⟨(idx.1 - 3 * n) % 12, ho_lt⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                simp only [keepIdx, show ¬ (idx.1 < 3 * n) by omega, ↓reduceIte, hdiv, j.2,
                  ↓reduceDIte] at hk
                exact (hgb_iff ⟨(idx.1 - 3 * n) % 12, ho_lt⟩).mpr hk
            rw [← himg, Finset.card_image_of_injective _ fun a b h ↦
              Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega), hgoodOff_card]
          rw [hS_eq, Finset.card_union_of_disjoint hdisj_vc, Finset.card_biUnion hdisj_v,
            Finset.card_biUnion hdisj_c]
          simp [hvar_card, hcls_card, Nat.mul_comm]
        have hQ_gp : InGeneralPosition (Q : Set (ℚ × ℚ)) := by
          intro a ha b hb c hc hab hac hbc hcol_abc
          obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
          have hia_k : keepIdx ia.1 := (Finset.mem_filter.mp hia).2
          have hib_k : keepIdx ib.1 := (Finset.mem_filter.mp hib).2
          have hic_k : keepIdx ic.1 := (Finset.mem_filter.mp hic).2
          have hab' : ia.1 ≠ ib.1 := fun h ↦ hab (by simp only [h])
          have hac' : ia.1 ≠ ic.1 := fun h ↦ hac (by simp only [h])
          have hbc' : ib.1 ≠ ic.1 := fun h ↦ hbc (by simp only [h])
          have hcol_int : CollinearInt (pts[ia.1]'(by omega)) (pts[ib.1]'(by omega))
              (pts[ic.1]'(by omega)) := (collinearRat_intCast _ _ _).mp hcol_abc
          have hcontra : ∀ p q r (hp : p < 3 * n + 12 * m) (hq : q < 3 * n + 12 * m)
              (hr : r < 3 * n + 12 * m), p < q → q < r →
              keepIdx p → keepIdx q → keepIdx r →
              CollinearInt (pts[p]'(by omega)) (pts[q]'(by omega)) (pts[r]'(by omega)) →
              False := by
            intro p q r hp hq hr hpq hqr hkp hkq hkr hcol_pqr
            obtain ⟨hrt, hpq_eq⟩ := (hpts_col p q r hpq hqr (by omega)).mp hcol_pqr
            by_cases hr_var : r < 3 * n
            · have hm3 : r % 3 < 3 := Nat.mod_lt _ (by omega)
              have hr_ops := opsValid2_buildGPSSOps φ h3 r (by rw [← hops_len] at hr; exact hr) hrt
              have hrem2 : r % 3 = 2 := by
                by_contra hne2
                have hgetv : ops[r]'(by omega) = (false, (0, 0)) := by
                  let Lvar := (List.range n).flatMap fun i ↦
                    [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))]
                  let Lcls := (List.range m).flatMap fun j ↦
                    let base := 3 * n + 12 * j; let c := φ.getD j []
                    [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
                     (false, (0, 0)), (true, (base, base + 3)),
                     (true, (base + 3, litPointIdx vars c 0)),
                     (false, (0, 0)), (true, (base + 1, base + 6)),
                     (true, (base + 6, litPointIdx vars c 1)),
                     (false, (0, 0)), (true, (base + 2, base + 9)),
                     (true, (base + 9, litPointIdx vars c 2))]
                  have hlenv : Lvar.length = 3 * n := by
                    rw [length_flatMap_const _ _ 3 (fun _ _ ↦ rfl), List.length_range]; ring
                  have h1 : (Lvar ++ Lcls)[r]'(by rw [List.length_append, hlenv]; omega) =
                      Lvar[r]'(by rw [hlenv]; omega) :=
                    List.getElem_append_left (by rw [hlenv]; omega)
                  have h2 := getElem_flatMap_range n 3 (fun i ↦
                      [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))])
                    (by omega) (fun _ _ ↦ rfl) r (by rw [hlenv]; omega)
                  exact h1.trans (h2.trans (by
                    have hrem : r % 3 = 0 ∨ r % 3 = 1 := by omega
                    rcases hrem with hrem | hrem <;>
                      simp only [hrem, List.getElem_cons_zero, List.getElem_cons_succ]))
                simp [hgetv] at hrt
              have hreq : r = 3 * (r / 3) + 2 := by omega
              have hops_r : ops[r]'(by omega) = (true, (3 * (r / 3), 3 * (r / 3) + 1)) := by
                simpa [← hreq] using hget_var_ops (r / 3) (by omega)
              simp only [hops_r] at hpq_eq
              rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp only [keepIdx, show 3 * (r / 3) < 3 * n by omega,
                  show 3 * (r / 3) + 1 < 3 * n by omega, ↓reduceIte,
                  show 3 * (r / 3) % 3 = 0 by omega,
                  show (3 * (r / 3) + 1) % 3 = 1 by omega, Nat.reduceEqDiff,
                  show 3 * (r / 3) / 3 = r / 3 by omega,
                  show (3 * (r / 3) + 1) / 3 = r / 3 by omega] at hkp hkq
                rw [hkp] at hkq
                exact Bool.false_ne_true hkq
              · omega
            · let j := (r - 3 * n) / 12
              let o := (r - 3 * n) % 12
              have hj : j < m := Nat.div_lt_of_lt_mul (by omega)
              have ho : o < 12 := Nat.mod_lt _ (by omega)
              have hreq : r = 3 * n + 12 * j + o := by omega
              have hops_r := hget_cls_ops j hj o ho
              have hops_r' : ops[r]'(by omega) =
                  (let base := 3 * n + 12 * j; let c := φ.getD j []
                   [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
                    (false, (0, 0)), (true, (base, base + 3)),
                    (true, (base + 3, litPointIdx vars c 0)),
                    (false, (0, 0)), (true, (base + 1, base + 6)),
                    (true, (base + 6, litPointIdx vars c 1)),
                    (false, (0, 0)), (true, (base + 2, base + 9)),
                    (true, (base + 9, litPointIdx vars c 2))])[o]'ho := by
                simpa only [← hreq] using hops_r
              rw [hops_r'] at hrt hpq_eq
              have hbridge : ∀ (a : ℕ) (ha : a < 3), (pick ⟨j, hj⟩).1 = a →
                  keepIdx (litPointIdx vars (φ.getD j []) a) → False := by
                intro a ha heqa hklit
                have hlit_lt' := hlit_lt j hj a ha
                have hcl3 := h3 φ[j] (List.getElem_mem hj)
                have hlit_eval := hpick ⟨j, hj⟩
                have heval_a : (φ[j][a]'(by omega)).eval σ = true := by
                  simpa [heqa] using hlit_eval
                have hmem_v : (φ[j][a]'(by omega)).1 ∈ vars :=
                  CNF.mem_distinctVars.mpr
                    (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, (φ[j][a]'(by omega)).2,
                      List.getElem_mem _⟩)
                have hidx_lt : vars.idxOf (φ[j][a]'(by omega)).1 < n :=
                  List.idxOf_lt_length_of_mem hmem_v
                have hget_v : vars.getD (vars.idxOf (φ[j][a]'(by omega)).1) 0 =
                    (φ[j][a]'(by omega)).1 := by
                  rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_idxOf hidx_lt
                simp only [litPointIdx_eq, List.getD_eq_getElem _ _ hj,
                  List.getD_eq_getElem _ _ (show a < φ[j].length by omega)] at hklit
                cases hb : (φ[j][a]'(by omega)).2 with
                | true =>
                  simp only [hb, ↓reduceIte, Nat.add_zero, keepIdx,
                    show 3 * vars.idxOf (φ[j][a]'(by omega)).1 < 3 * n by omega,
                    show (3 * vars.idxOf (φ[j][a]'(by omega)).1) % 3 = 0 by omega,
                    show (3 * vars.idxOf (φ[j][a]'(by omega)).1) / 3 =
                      vars.idxOf (φ[j][a]'(by omega)).1 by omega, hget_v] at hklit
                  simp only [Literal.eval, hb, beq_iff_eq] at heval_a
                  rw [hklit] at heval_a
                  exact Bool.false_ne_true heval_a
                | false =>
                  simp only [hb, Bool.false_eq_true, ↓reduceIte, keepIdx,
                    show 3 * vars.idxOf (φ[j][a]'(by omega)).1 + 1 < 3 * n by omega,
                    show (3 * vars.idxOf (φ[j][a]'(by omega)).1 + 1) % 3 = 1 by omega,
                    Nat.reduceEqDiff,
                    show (3 * vars.idxOf (φ[j][a]'(by omega)).1 + 1) / 3 =
                      vars.idxOf (φ[j][a]'(by omega)).1 by omega, hget_v] at hklit
                  simp only [Literal.eval, hb, beq_iff_eq] at heval_a
                  rw [hklit] at heval_a
                  exact Bool.false_ne_true heval_a.symm
              have ho_cases : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨
                  o = 6 ∨ o = 7 ∨ o = 8 ∨ o = 9 ∨ o = 10 ∨ o = 11 := by omega
              rcases ho_cases with h | h | h | h | h | h | h | h | h | h | h | h <;>
                simp only [h, List.getElem_cons_zero, List.getElem_cons_succ,
                  Bool.false_eq_true] at hrt hpq_eq hreq
              · -- o = 2: {u0, u1, u2}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [keepIdx, hreq, show ¬ (3 * n + 12 * j < 3 * n) by omega,
                    show ¬ (3 * n + 12 * j + 1 < 3 * n) by omega,
                    show ¬ (3 * n + 12 * j + 2 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j - 3 * n) % 12 = 0 by omega,
                    show (3 * n + 12 * j + 1 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 1 - 3 * n) % 12 = 1 by omega,
                    show (3 * n + 12 * j + 2 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 2 - 3 * n) % 12 = 2 by omega, hj, ↓reduceDIte]
                    at hkp hkq hkr
                  have := (pick ⟨j, hj⟩).2; omega
                · omega
              · -- o = 4: {u0, v0, h0}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [keepIdx, show ¬ (3 * n + 12 * j < 3 * n) by omega,
                    show ¬ (3 * n + 12 * j + 3 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j - 3 * n) % 12 = 0 by omega,
                    show (3 * n + 12 * j + 3 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 3 - 3 * n) % 12 = 3 by omega, hj, ↓reduceDIte]
                    at hkp hkq
                  exact hkp hkq
                · omega
              · -- o = 5: {v0, lit0, w0}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have := hlit_lt j hj 0 (by omega); omega
                · simp only [keepIdx, show ¬ (3 * n + 12 * j + 3 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j + 3 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 3 - 3 * n) % 12 = 3 by omega, hj, ↓reduceDIte] at hkq
                  exact hbridge 0 (by omega) hkq hkp
              · -- o = 7: {u1, v1, h1}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [keepIdx, show ¬ (3 * n + 12 * j + 1 < 3 * n) by omega,
                    show ¬ (3 * n + 12 * j + 6 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j + 1 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 1 - 3 * n) % 12 = 1 by omega,
                    show (3 * n + 12 * j + 6 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 6 - 3 * n) % 12 = 6 by omega, hj, ↓reduceDIte]
                    at hkp hkq
                  exact hkp hkq
                · omega
              · -- o = 8: {v1, lit1, w1}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have := hlit_lt j hj 1 (by omega); omega
                · simp only [keepIdx, show ¬ (3 * n + 12 * j + 6 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j + 6 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 6 - 3 * n) % 12 = 6 by omega, hj, ↓reduceDIte] at hkq
                  exact hbridge 1 (by omega) hkq hkp
              · -- o = 10: {u2, v2, h2}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp only [keepIdx, show ¬ (3 * n + 12 * j + 2 < 3 * n) by omega,
                    show ¬ (3 * n + 12 * j + 9 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j + 2 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 2 - 3 * n) % 12 = 2 by omega,
                    show (3 * n + 12 * j + 9 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 9 - 3 * n) % 12 = 9 by omega, hj, ↓reduceDIte]
                    at hkp hkq
                  exact hkp hkq
                · omega
              · -- o = 11: {v2, lit2, w2}
                rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have := hlit_lt j hj 2 (by omega); omega
                · simp only [keepIdx, show ¬ (3 * n + 12 * j + 9 < 3 * n) by omega, ↓reduceIte,
                    show (3 * n + 12 * j + 9 - 3 * n) / 12 = j by omega,
                    show (3 * n + 12 * j + 9 - 3 * n) % 12 = 9 by omega, hj, ↓reduceDIte] at hkq
                  exact hbridge 2 (by omega) hkq hkp
          rcases Nat.lt_or_gt_of_ne hab' with h1 | h1
          · rcases Nat.lt_or_gt_of_ne hac' with h2 | h2
            · rcases Nat.lt_or_gt_of_ne hbc' with h3' | h3'
              · exact hcontra ia.1 ib.1 ic.1 ia.2 ib.2 ic.2 h1 h3' hia_k hib_k hic_k hcol_int
              · exact hcontra ia.1 ic.1 ib.1 ia.2 ic.2 ib.2 h2 h3' hia_k hic_k hib_k
                  (collinearInt_comm23.mp hcol_int)
            · exact hcontra ic.1 ia.1 ib.1 ic.2 ia.2 ib.2 h2 h1 hic_k hia_k hib_k
                (collinearInt_comm13.mp (collinearInt_comm12.mp hcol_int))
          · rcases Nat.lt_or_gt_of_ne hbc' with h2 | h2
            · rcases Nat.lt_or_gt_of_ne hac' with h3' | h3'
              · exact hcontra ib.1 ia.1 ic.1 ib.2 ia.2 ic.2 h1 h3' hib_k hia_k hic_k
                  (collinearInt_comm12.mp hcol_int)
              · exact hcontra ib.1 ic.1 ia.1 ib.2 ic.2 ia.2 h2 h3' hib_k hic_k hia_k
                  (collinearInt_comm23.mp (collinearInt_comm12.mp hcol_int))
            · exact hcontra ic.1 ib.1 ia.1 ic.2 ib.2 ia.2 h2 h1 hic_k hib_k hia_k
                (collinearInt_comm13.mp hcol_int)
        exact ⟨Q, hQ_sub, hQ_card.ge, hQ_gp⟩
      · -- Soundness (`←`): any general-position subset of size `≥ 2n + 9m` gives a satisfying `σ`
        rintro ⟨Q, hQ_sub, hQ_card, hQ_gp⟩
        let Sidx : Finset (Fin (3 * n + 12 * m)) :=
          Finset.univ.filter fun idx ↦ qpt idx.1 idx.2 ∈ Q
        have hS_card : 2 * n + 9 * m ≤ Sidx.card := by
          have himg : Sidx.image (fun idx ↦ qpt idx.1 idx.2) = Q := by
            ext q
            simp only [Finset.mem_image, Sidx, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, hq, rfl⟩; exact hq
            · intro hq
              obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp (hQ_sub q hq)
              change p ∈ pts at hp_mem
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp_mem
              exact ⟨⟨idx, by omega⟩, hq, rfl⟩
          rw [← himg, Finset.card_image_of_injective _ fun a b h ↦
            Fin.ext (hqpt_inj a.1 b.1 a.2 b.2 h)] at hQ_card
          exact hQ_card
        have hcol_forbid : ∀ i j r (hi : i < 3 * n + 12 * m) (hj : j < 3 * n + 12 * m)
            (hr : r < 3 * n + 12 * m), i < j → j < r →
            ops[r]'(by omega) = (true, (i, j)) ∨ ops[r]'(by omega) = (true, (j, i)) →
            ¬ (⟨i, hi⟩ ∈ Sidx ∧ ⟨j, hj⟩ ∈ Sidx ∧ ⟨r, hr⟩ ∈ Sidx) := by
          intro i j r hi hj hr hij hjr hop ⟨h1, h2, h3'⟩
          have hci : CollinearInt (pts[i]'(by omega)) (pts[j]'(by omega)) (pts[r]'(by omega)) :=
            (hpts_col i j r hij hjr (by omega)).mpr <| by
              rcases hop with h | h <;> rw [h]
              · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
          exact hQ_gp (qpt i hi) (Finset.mem_filter.mp h1).2 (qpt j hj)
            (Finset.mem_filter.mp h2).2 (qpt r hr) (Finset.mem_filter.mp h3').2
            (fun h ↦ by have := hqpt_inj i j hi hj h; omega)
            (fun h ↦ by have := hqpt_inj i r hi hr h; omega)
            (fun h ↦ by have := hqpt_inj j r hj hr h; omega)
            ((collinearRat_intCast _ _ _).mpr hci)
        let varBlk (i : Fin n) : Finset (Fin (3 * n + 12 * m)) :=
          {⟨3 * i.1, by omega⟩, ⟨3 * i.1 + 1, by omega⟩, ⟨3 * i.1 + 2, by omega⟩}
        let litBlk (j : Fin m) (a : Fin 3) : Finset (Fin (3 * n + 12 * m)) :=
          {⟨3 * n + 12 * j.1 + a.1, by omega⟩,
           ⟨3 * n + 12 * j.1 + 3 + 3 * a.1, by omega⟩,
           ⟨3 * n + 12 * j.1 + 4 + 3 * a.1, by omega⟩}
        let wPt (j : Fin m) (a : Fin 3) : Fin (3 * n + 12 * m) :=
          ⟨3 * n + 12 * j.1 + 5 + 3 * a.1, by omega⟩
        have hvarBlk_le : ∀ i : Fin n, (Sidx ∩ varBlk i).card ≤ 2 := by
          intro i
          by_contra hgt
          have hsub : varBlk i ⊆ Sidx := by
            have h3c : (varBlk i).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            have heq : Sidx ∩ varBlk i = varBlk i :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            rw [← heq]; exact Finset.inter_subset_left
          exact hcol_forbid (3 * i.1) (3 * i.1 + 1) (3 * i.1 + 2) (by omega) (by omega) (by omega)
            (by omega) (by omega) (Or.inl (hget_var_ops i.1 i.2))
            ⟨hsub (by simp [varBlk]), hsub (by simp [varBlk]), hsub (by simp [varBlk])⟩
        have hlitBlk_le : ∀ j : Fin m, ∀ a : Fin 3, (Sidx ∩ litBlk j a).card ≤ 2 := by
          intro j a
          by_contra hgt
          have hsub : litBlk j a ⊆ Sidx := by
            have h3c : (litBlk j a).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            have heq : Sidx ∩ litBlk j a = litBlk j a :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            rw [← heq]; exact Finset.inter_subset_left
          rcases a with ⟨a, ha⟩
          interval_cases a
          · exact hcol_forbid (3 * n + 12 * j.1) (3 * n + 12 * j.1 + 3) (3 * n + 12 * j.1 + 4)
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (Or.inl (hget_cls_ops j.1 j.2 4 (by omega)))
              ⟨hsub (by simp [litBlk]), hsub (by simp [litBlk]), hsub (by simp [litBlk])⟩
          · exact hcol_forbid (3 * n + 12 * j.1 + 1) (3 * n + 12 * j.1 + 6) (3 * n + 12 * j.1 + 7)
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (Or.inl (hget_cls_ops j.1 j.2 7 (by omega)))
              ⟨hsub (by simp [litBlk]), hsub (by simp [litBlk]), hsub (by simp [litBlk])⟩
          · exact hcol_forbid (3 * n + 12 * j.1 + 2) (3 * n + 12 * j.1 + 9) (3 * n + 12 * j.1 + 10)
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (Or.inl (hget_cls_ops j.1 j.2 10 (by omega)))
              ⟨hsub (by simp [litBlk]), hsub (by simp [litBlk]), hsub (by simp [litBlk])⟩
        have hcover : Sidx ⊆
            (Finset.univ.biUnion fun i : Fin n ↦ Sidx ∩ varBlk i) ∪
            (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ litBlk p.1 p.2) ∪
            (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ {wPt p.1 p.2}) := by
          intro idx hidx
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_inter, Finset.mem_singleton]
          by_cases hv : idx.1 < 3 * n
          · refine Or.inl (Or.inl ⟨⟨idx.1 / 3, by omega⟩, hidx, ?_⟩)
            have hm3 : idx.1 % 3 < 3 := Nat.mod_lt _ (by omega)
            have hd := Nat.div_add_mod idx.1 3
            simp only [varBlk, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            omega
          · let j := (idx.1 - 3 * n) / 12
            let o := (idx.1 - 3 * n) % 12
            have hj : j < m := Nat.div_lt_of_lt_mul (by omega)
            have ho : o < 12 := Nat.mod_lt _ (by omega)
            have hidx_eq : idx.1 = 3 * n + 12 * j + o := by omega
            interval_cases o
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨0, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨1, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨2, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨0, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨0, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inr ⟨(⟨j, hj⟩, ⟨0, by omega⟩), hidx, Fin.ext (by simp [wPt, hidx_eq])⟩
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨1, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨1, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inr ⟨(⟨j, hj⟩, ⟨1, by omega⟩), hidx, Fin.ext (by simp [wPt, hidx_eq])⟩
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨2, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inl (Or.inr ⟨(⟨j, hj⟩, ⟨2, by omega⟩), hidx, by
                simp [litBlk, Fin.ext_iff, hidx_eq]⟩)
            · exact Or.inr ⟨(⟨j, hj⟩, ⟨2, by omega⟩), hidx, Fin.ext (by simp [wPt, hidx_eq])⟩
        have hsum_le :
            (∑ i : Fin n, (Sidx ∩ varBlk i).card) +
            (∑ p : Fin m × Fin 3, (Sidx ∩ litBlk p.1 p.2).card) +
            (∑ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card) ≥ 2 * n + 9 * m := by
          have h1 := Finset.card_le_card hcover
          have h2 : ((Finset.univ.biUnion fun i : Fin n ↦ Sidx ∩ varBlk i) ∪
              (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ litBlk p.1 p.2) ∪
              (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ {wPt p.1 p.2})).card ≤
              (∑ i : Fin n, (Sidx ∩ varBlk i).card) +
              (∑ p : Fin m × Fin 3, (Sidx ∩ litBlk p.1 p.2).card) +
              (∑ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card) := by
            calc _ ≤ ((Finset.univ.biUnion fun i : Fin n ↦ Sidx ∩ varBlk i) ∪
                  (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ litBlk p.1 p.2)).card +
                  (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ {wPt p.1 p.2}).card :=
                Finset.card_union_le _ _
              _ ≤ (Finset.univ.biUnion fun i : Fin n ↦ Sidx ∩ varBlk i).card +
                  (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ litBlk p.1 p.2).card +
                  (Finset.univ.biUnion fun p : Fin m × Fin 3 ↦ Sidx ∩ {wPt p.1 p.2}).card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
              _ ≤ _ := Nat.add_le_add (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
                Finset.card_biUnion_le
          omega
        have hsum_var_le : ∑ i : Fin n, (Sidx ∩ varBlk i).card ≤ 2 * n :=
          (Finset.sum_le_sum fun i _ ↦ hvarBlk_le i).trans
            (by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              omega)
        have hsum_lit_le : ∑ p : Fin m × Fin 3, (Sidx ∩ litBlk p.1 p.2).card ≤ 6 * m :=
          (Finset.sum_le_sum fun p _ ↦ hlitBlk_le p.1 p.2).trans
            (by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                smul_eq_mul]
              omega)
        have hsum_w_le : ∑ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card ≤ 3 * m := by
          have h1 : ∀ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card ≤ 1 := fun p ↦
            (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_singleton])
          calc ∑ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card
              ≤ ∑ _p : Fin m × Fin 3, 1 := Finset.sum_le_sum fun p _ ↦ h1 p
            _ = 3 * m := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  smul_eq_mul]
                omega
        have hvar_eq : ∀ i : Fin n, (Sidx ∩ varBlk i).card = 2 := by
          intro i
          by_contra hne
          have hlt : (Sidx ∩ varBlk i).card ≤ 1 := by have := hvarBlk_le i; omega
          have hsum_lt : ∑ i' : Fin n, (Sidx ∩ varBlk i').card < 2 * n := by
            have := Finset.add_sum_erase Finset.univ (fun i' ↦ (Sidx ∩ varBlk i').card)
              (Finset.mem_univ i)
            have hrest : ∑ i' ∈ Finset.univ.erase i, (Sidx ∩ varBlk i').card ≤ 2 * (n - 1) :=
              (Finset.sum_le_sum fun i' _ ↦ hvarBlk_le i').trans
                (by simp [Finset.card_erase_of_mem, Nat.mul_comm])
            have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by have := i.2; omega)
            omega
          omega
        have hlit_eq : ∀ j : Fin m, ∀ a : Fin 3, (Sidx ∩ litBlk j a).card = 2 := by
          intro j a
          by_contra hne
          have hlt : (Sidx ∩ litBlk j a).card ≤ 1 := by have := hlitBlk_le j a; omega
          have hsum_lt : ∑ p : Fin m × Fin 3, (Sidx ∩ litBlk p.1 p.2).card < 6 * m := by
            have := Finset.add_sum_erase Finset.univ
              (fun p : Fin m × Fin 3 ↦ (Sidx ∩ litBlk p.1 p.2).card) (Finset.mem_univ (j, a))
            have hrest : ∑ p ∈ Finset.univ.erase (j, a), (Sidx ∩ litBlk p.1 p.2).card ≤
                2 * (3 * m - 1) :=
              (Finset.sum_le_sum fun p _ ↦ hlitBlk_le p.1 p.2).trans
                (by
                  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
                  omega)
            dsimp only at this
            omega
          omega
        have hw_in : ∀ j : Fin m, ∀ a : Fin 3, wPt j a ∈ Sidx := by
          intro j a
          by_contra hnot
          have h0 : (Sidx ∩ {wPt j a}).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [Finset.mem_inter, Finset.mem_singleton] at hx
            exact hnot (hx.2 ▸ hx.1)
          have hsum_lt : ∑ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card < 3 * m := by
            have := Finset.add_sum_erase Finset.univ
              (fun p : Fin m × Fin 3 ↦ (Sidx ∩ {wPt p.1 p.2}).card) (Finset.mem_univ (j, a))
            have hrest : ∑ p ∈ Finset.univ.erase (j, a), (Sidx ∩ {wPt p.1 p.2}).card ≤
                3 * m - 1 := by
              have h1 : ∀ p : Fin m × Fin 3, (Sidx ∩ {wPt p.1 p.2}).card ≤ 1 := fun p ↦
                (Finset.card_le_card Finset.inter_subset_right).trans
                  (by rw [Finset.card_singleton])
              calc ∑ p ∈ Finset.univ.erase (j, a), (Sidx ∩ {wPt p.1 p.2}).card
                  ≤ ∑ _p ∈ Finset.univ.erase (j, a), 1 := Finset.sum_le_sum fun p _ ↦ h1 p
                _ = 3 * m - 1 := by
                    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
                    omega
            dsimp only at this
            omega
          omega
        let σ : ℕ → Bool := fun x ↦
          if hx : x ∈ vars then
            decide ((⟨3 * vars.idxOf x, by
              have := List.idxOf_lt_length_of_mem hx; omega⟩ : Fin (3 * n + 12 * m)) ∉ Sidx)
          else false
        refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have hex_u_out : ∃ a : Fin 3,
            (⟨3 * n + 12 * j + a.1, by omega⟩ : Fin (3 * n + 12 * m)) ∉ Sidx := by
          by_contra hall
          push Not at hall
          exact hcol_forbid (3 * n + 12 * j) (3 * n + 12 * j + 1) (3 * n + 12 * j + 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (Or.inl (hget_cls_ops j hj 2 (by omega)))
            ⟨hall ⟨0, by omega⟩, hall ⟨1, by omega⟩, hall ⟨2, by omega⟩⟩
        obtain ⟨⟨a, ha⟩, hu_out⟩ := hex_u_out
        have hv_in : (⟨3 * n + 12 * j + 3 + 3 * a, by omega⟩ : Fin (3 * n + 12 * m)) ∈ Sidx := by
          by_contra hv_out
          have hsub : Sidx ∩ litBlk ⟨j, hj⟩ ⟨a, ha⟩ ⊆
              {⟨3 * n + 12 * j + 4 + 3 * a, by omega⟩} := by
            intro x hx
            obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
            simp only [litBlk, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
            rcases hxB with rfl | rfl | rfl
            · exact absurd hxS hu_out
            · exact absurd hxS hv_out
            · rfl
          have hle1 : (Sidx ∩ litBlk ⟨j, hj⟩ ⟨a, ha⟩).card ≤ 1 :=
            (Finset.card_le_card hsub).trans (by simp)
          have := hlit_eq ⟨j, hj⟩ ⟨a, ha⟩
          omega
        have hlit_out : (⟨litPointIdx vars (φ.getD j []) a,
            by have := hlit_lt j hj a ha; omega⟩ : Fin (3 * n + 12 * m)) ∉ Sidx := by
          intro hlit_in
          have hlt' := hlit_lt j hj a ha
          interval_cases a
          · exact hcol_forbid (litPointIdx vars (φ.getD j []) 0) (3 * n + 12 * j + 3)
              (3 * n + 12 * j + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
              (Or.inr (hget_cls_ops j hj 5 (by omega)))
              ⟨hlit_in, hv_in, hw_in ⟨j, hj⟩ ⟨0, by omega⟩⟩
          · exact hcol_forbid (litPointIdx vars (φ.getD j []) 1) (3 * n + 12 * j + 6)
              (3 * n + 12 * j + 8) (by omega) (by omega) (by omega) (by omega) (by omega)
              (Or.inr (hget_cls_ops j hj 8 (by omega)))
              ⟨hlit_in, hv_in, hw_in ⟨j, hj⟩ ⟨1, by omega⟩⟩
          · exact hcol_forbid (litPointIdx vars (φ.getD j []) 2) (3 * n + 12 * j + 9)
              (3 * n + 12 * j + 11) (by omega) (by omega) (by omega) (by omega) (by omega)
              (Or.inr (hget_cls_ops j hj 11 (by omega)))
              ⟨hlit_in, hv_in, hw_in ⟨j, hj⟩ ⟨2, by omega⟩⟩
        have hcl3 := h3 φ[j] (List.getElem_mem hj)
        let lit := φ[j][a]'(by omega)
        have hmem_v : lit.1 ∈ vars :=
          CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, lit.2,
            List.getElem_mem _⟩)
        have hidx_lt : vars.idxOf lit.1 < n := List.idxOf_lt_length_of_mem hmem_v
        rw [Clause.eval_eq_true_iff]
        refine ⟨lit, List.getElem_mem _, ?_⟩
        simp only [litPointIdx_eq, List.getD_eq_getElem _ _ hj,
          List.getD_eq_getElem _ _ (show a < φ[j].length by omega)] at hlit_out
        cases hb : lit.2 with
        | true =>
          have hb' : (φ[j][a]'(by omega)).2 = true := hb
          simp only [hb', ↓reduceIte, Nat.add_zero] at hlit_out
          simp only [σ, hmem_v, ↓reduceDIte]
          exact decide_eq_true hlit_out
        | false =>
          have hb' : (φ[j][a]'(by omega)).2 = false := hb
          simp only [hb', Bool.false_eq_true, ↓reduceIte] at hlit_out
          have ht_in : (⟨3 * vars.idxOf lit.1, by omega⟩ : Fin (3 * n + 12 * m)) ∈ Sidx := by
            by_contra ht_out
            have hsub : Sidx ∩ varBlk ⟨vars.idxOf lit.1, hidx_lt⟩ ⊆
                {⟨3 * vars.idxOf lit.1 + 2, by omega⟩} := by
              intro x hx
              obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
              simp only [varBlk, Finset.mem_insert, Finset.mem_singleton] at hxB ⊢
              rcases hxB with rfl | rfl | rfl
              · exact absurd hxS ht_out
              · exact absurd hxS hlit_out
              · rfl
            have hle1 : (Sidx ∩ varBlk ⟨vars.idxOf lit.1, hidx_lt⟩).card ≤ 1 :=
              (Finset.card_le_card hsub).trans (by simp)
            have := hvar_eq ⟨vars.idxOf lit.1, hidx_lt⟩
            omega
          simp only [σ, hmem_v, ↓reduceDIte]
          exact decide_eq_false (not_not.mpr ht_in)
    · simp only [h3b, Bool.not_false, ↓reduceIte, mem_GPSS_iff]
      have hnot3 : ¬ ∀ c ∈ φ, c.length = 3 := fun h ↦
        h3b (List.all_eq_true.mpr fun c hc ↦ by simp [h c hc])
      refine ⟨fun h ↦ absurd h.1 hnot3, ?_⟩
      rintro ⟨_, Q, hQsub, hQcard, _⟩
      have hempQ : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
        have := hQsub q hq; simp at this
      rw [hempQ] at hQcard
      simp at hQcard

/-! ### Polynomial-Time Computability of `gpssReduction` -/

attribute [local irreducible] ComputableInPolyTime

private abbrev encIntPt : (ℤ × ℤ) ↪ List Bool :=
  encPair encIntBin encIntBin

private abbrev encGPSSOp : (Bool × (ℕ × ℕ)) ↪ List Bool :=
  encPair encBool (encPair encUnary encUnary)

private theorem computableInPolyTime_collinearIntBool :
    ComputableInPolyTime
      (fun p : (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ collinearIntBool p.1 p.2.1 p.2.2)
      (encPair encIntPt (encPair encIntPt encIntPt)) encBool := by
  simp_rw [collinearIntBool_eq]
  fun_prop

private theorem computableInPolyTime_findFree :
    ComputableInPolyTime findFree (encList encIntPt) encIntPt := by
  have hcol := computableInPolyTime_collinearIntBool
  have hcand : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × (ℤ × ℤ) ↦ isFreeCand p.1 p.2)
      (encPair (encList encIntPt) encIntPt) encBool := by
    simp_rw [isFreeCand_eq]
    fun_prop
  have hlen : ComputableInPolyTime (fun pts : List (ℤ × ℤ) ↦ pts.length * pts.length + 1)
      (encList encIntPt) encUnary := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × ℕ ↦ isFreeCand p.1 ((p.2 : ℤ), (p.2 : ℤ) * (p.2 : ℤ)))
      (encPair (encList encIntPt) encUnary) encBool := by fun_prop
  have hfind : ComputableInPolyTime
      (fun pts : List (ℤ × ℤ) ↦ (List.range (pts.length * pts.length + 1)).find? fun (t : ℕ) ↦
        isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ)))
      (encList encIntPt) (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (ComputableInPolyTime.unary_range' hlen) htest
  have ht : ComputableInPolyTime
      (fun pts : List (ℤ × ℤ) ↦ ((List.range (pts.length * pts.length + 1)).find? fun (t : ℕ) ↦
        isFreeCand pts ((t : ℤ), (t : ℤ) * (t : ℤ))).getD 0)
      (encList encIntPt) encUnary :=
    (ComputableInPolyTime.optionGetD encUnary).comp (hfind.prod (ComputableInPolyTime.const 0))
  change ComputableInPolyTime (fun pts ↦ findFree pts) _ _
  simp_rw [findFree_eq]
  fun_prop

private theorem computableInPolyTime_findOnLine :
    ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ findOnLine p.1 p.2.1 p.2.2)
      (encPair (encList encIntPt) (encPair encIntPt encIntPt)) encIntPt := by
  have hcol := computableInPolyTime_collinearIntBool
  have hcand : ComputableInPolyTime
      (fun p : (List (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ))) × (ℤ × ℤ) ↦
        isOnLineCand p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList encIntPt) (encPair encIntPt encIntPt)) encIntPt) encBool := by
    simp_rw [isOnLineCand_eq]
    fun_prop
  have hlpt : ComputableInPolyTime
      (fun p : ((ℤ × ℤ) × (ℤ × ℤ)) × ℕ ↦ linePt p.1.1 p.1.2 p.2)
      (encPair (encPair encIntPt encIntPt) encUnary) encIntPt := by
    simp_rw [linePt_eq]
    fun_prop
  have hlen : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦ p.1.length * p.1.length + 1)
      (encPair (encList encIntPt) (encPair encIntPt encIntPt)) encUnary := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : (List (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ))) × ℕ ↦
        isOnLineCand p.1.1 p.1.2.1 p.1.2.2 (linePt p.1.2.1 p.1.2.2 p.2))
      (encPair (encPair (encList encIntPt) (encPair encIntPt encIntPt)) encUnary) encBool :=
    hcand.comp ((ComputableInPolyTime.fst
        (encPair (encList encIntPt) (encPair encIntPt encIntPt)) encUnary).prod
      (hlpt.comp (((ComputableInPolyTime.snd (encList encIntPt) (encPair encIntPt encIntPt)).comp
        (ComputableInPolyTime.fst (encPair (encList encIntPt) (encPair encIntPt encIntPt))
          encUnary)).prod
        (ComputableInPolyTime.snd (encPair (encList encIntPt) (encPair encIntPt encIntPt))
          encUnary))))
  have hfind : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦
        (List.range (p.1.length * p.1.length + 1)).find? fun t ↦
          isOnLineCand p.1 p.2.1 p.2.2 (linePt p.2.1 p.2.2 t))
      (encPair (encList encIntPt) (encPair encIntPt encIntPt)) (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (ComputableInPolyTime.unary_range' hlen) htest
  have ht : ComputableInPolyTime
      (fun p : List (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)) ↦
        ((List.range (p.1.length * p.1.length + 1)).find? fun t ↦
          isOnLineCand p.1 p.2.1 p.2.2 (linePt p.2.1 p.2.2 t)).getD 0)
      (encPair (encList encIntPt) (encPair encIntPt encIntPt)) encUnary :=
    (ComputableInPolyTime.optionGetD encUnary).comp (hfind.prod (ComputableInPolyTime.const 0))
  simp_rw [findOnLine_eq]
  exact hlpt.comp
    ((ComputableInPolyTime.snd (encList encIntPt) (encPair encIntPt encIntPt)).prod ht)

private theorem computableInPolyTime_litPointIdx :
    ComputableInPolyTime
      (fun p : (List ℕ × Clause ℕ) × ℕ ↦ litPointIdx p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encBool))) encUnary)
      encUnary := by
  simp_rw [litPointIdx_eq]
  fun_prop

private theorem computableInPolyTime_buildGPSSOps :
    ComputableInPolyTime buildGPSSOps encCNF (encList encGPSSOp) := by
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    Cslib.Complexity.SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp hvars
  have hvarOps : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.distinctVars.length).flatMap fun i ↦
        [(false, (0, 0)), (false, (0, 0)), (true, (3 * i, 3 * i + 1))])
      encCNF (encList encGPSSOp) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) (by fun_prop)
  have hlit := computableInPolyTime_litPointIdx
  have hclsBody : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦
        let vars := p.1.distinctVars
        let base := 3 * vars.length + 12 * p.2
        let c := p.1.getD p.2 []
        [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
         (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
         (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
         (false, (0, 0)), (true, (base + 2, base + 9)),
         (true, (base + 9, litPointIdx vars c 2))])
      (encPair encCNF encUnary) (encList encGPSSOp) := by
    have hbase : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ 3 * p.1.distinctVars.length + 12 * p.2)
        (encPair encCNF encUnary) encUnary := by fun_prop
    have hc : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ p.1.getD p.2 [])
        (encPair encCNF encUnary) (encList (encPair encNat encBool)) := by fun_prop
    have hvc : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ (p.1.distinctVars, p.1.getD p.2 []))
        (encPair encCNF encUnary)
        (encPair (encList encNat) (encList (encPair encNat encBool))) :=
      (hvars.comp (ComputableInPolyTime.fst encCNF encUnary)).prod hc
    have hl0 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ litPointIdx p.1.distinctVars (p.1.getD p.2 []) 0)
        (encPair encCNF encUnary) encUnary :=
      hlit.comp (hvc.prod (ComputableInPolyTime.const
        (encIn := encPair encCNF encUnary) (encOut := encUnary) (0 : ℕ)))
    have hl1 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ litPointIdx p.1.distinctVars (p.1.getD p.2 []) 1)
        (encPair encCNF encUnary) encUnary :=
      hlit.comp (hvc.prod (ComputableInPolyTime.const
        (encIn := encPair encCNF encUnary) (encOut := encUnary) (1 : ℕ)))
    have hl2 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ litPointIdx p.1.distinctVars (p.1.getD p.2 []) 2)
        (encPair encCNF encUnary) encUnary :=
      hlit.comp (hvc.prod (ComputableInPolyTime.const
        (encIn := encPair encCNF encUnary) (encOut := encUnary) (2 : ℕ)))
    dsimp only
    fun_prop
  have hclsOps : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (List.range φ.length).flatMap fun j ↦
        let vars := φ.distinctVars
        let base := 3 * vars.length + 12 * j
        let c := φ.getD j []
        [(false, (0, 0)), (false, (0, 0)), (true, (base, base + 1)),
         (false, (0, 0)), (true, (base, base + 3)), (true, (base + 3, litPointIdx vars c 0)),
         (false, (0, 0)), (true, (base + 1, base + 6)), (true, (base + 6, litPointIdx vars c 1)),
         (false, (0, 0)), (true, (base + 2, base + 9)),
         (true, (base + 9, litPointIdx vars c 2))])
      encCNF (encList encGPSSOp) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hm) hclsBody
  change ComputableInPolyTime (fun φ ↦ buildGPSSOps φ) _ _
  simp_rw [buildGPSSOps_eq]
  exact ComputableInPolyTime.listAppend' hvarOps hclsOps

/-- Polynomial-time computability of `gpssReduction`. -/
theorem computableInPolyTime_gpssReduction :
    ComputableInPolyTime gpssReduction encCNF encGPSSInstance := by
  have hops := computableInPolyTime_buildGPSSOps
  have hN : ComputableInPolyTime (fun φ : CNF ℕ ↦ (buildGPSSOps φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length encGPSSOp).comp hops
  have hB : ComputableInPolyTime (fun φ : CNF ℕ ↦ coordBound (buildGPSSOps φ).length)
      encCNF encNat := by
    have hcb : ComputableInPolyTime coordBound encUnary encNat := by
      change ComputableInPolyTime (fun N ↦ coordBound N) _ _
      simp_rw [coordBound_eq]
      have h1 : ComputableInPolyTime (fun N : ℕ ↦ 2 * N * N + 5) encUnary encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have h2 : ComputableInPolyTime (fun N : ℕ ↦ N + 1) encUnary encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      fun_prop
    exact hcb.comp hN
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List (ℤ × ℤ)) × (Bool × (ℕ × ℕ)) ↦ gpssStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encIntPt)) encGPSSOp) (encList encIntPt) := by
    have hff := computableInPolyTime_findFree
    have hfol := computableInPolyTime_findOnLine
    have hclamp : ComputableInPolyTime
        (fun p : ℕ × (ℤ × ℤ) ↦ clampPt p.1 p.2)
        (encPair encNat encIntPt) encIntPt := by
      simp_rw [clampPt_eq]
      fun_prop
    simp_rw [gpssStep_eq]
    fun_prop
  have hgrowth_poly : PolyBounded (fun φ : CNF ℕ ↦ (encCNF φ).length)
      (fun φ : CNF ℕ ↦ 6 * (coordBound (buildGPSSOps φ).length).size + 9) := by
    have hsz : PolyBounded (fun φ : CNF ℕ ↦ (encCNF φ).length)
        (fun φ : CNF ℕ ↦ (encNat (coordBound (buildGPSSOps φ).length)).length) :=
      hB.polyBounded_length
    have hsz2 : PolyBounded (fun φ : CNF ℕ ↦ (encCNF φ).length)
        (fun φ : CNF ℕ ↦ 6 * (encNat (coordBound (buildGPSSOps φ).length)).length + 9) :=
      ((PolyBounded.const 6).mul hsz).add (PolyBounded.const 9)
    refine hsz2.mono fun φ ↦ ?_
    rw [length_encNat_eq_size]
  have hgrowth_step : ∀ (φ : CNF ℕ) (state : List (ℤ × ℤ)) (op : Bool × (ℕ × ℕ)),
      op ∈ buildGPSSOps φ →
      (encList encIntPt (gpssStep (coordBound (buildGPSSOps φ).length) state op)).length ≤
        (encList encIntPt state).length + (6 * (coordBound (buildGPSSOps φ).length).size + 9) := by
    intro φ state op _
    let B := coordBound (buildGPSSOps φ).length
    let q := clampPt B (if !op.1 then findFree state
      else findOnLine state (state.getD op.2.1 (0, 0)) (state.getD op.2.2 (0, 0)))
    have hq_bound : q.1.natAbs ≤ B ∧ q.2.natAbs ≤ B := clampPt_natAbs_le B _
    have hq_len : (encIntPt q).length ≤ 3 * B.size + 4 := by
      simp only [encIntPt, length_encPair, length_encIntBin]
      have h1 := Nat.size_le_size hq_bound.1
      have h2 := Nat.size_le_size hq_bound.2
      omega
    have happ : (encList encIntPt (state ++ [q])).length =
        (encList encIntPt state).length + (frame (encIntPt q)).length := by
      simp [encList_append, encList_cons, encList_nil]
    have hfr : (frame (encIntPt q)).length = 2 * (encIntPt q).length + 1 :=
      length_frame (encIntPt q)
    change (encList encIntPt (state ++ [q])).length ≤ _
    rw [happ, hfr]
    dsimp only [B] at hq_len
    omega
  have hfold : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (buildGPSSOps φ).foldl (gpssStep (coordBound (buildGPSSOps φ).length)) [])
      encCNF (encList encIntPt) :=
    ComputableInPolyTime.foldlWith_of_bounded_growth hB hops
      (ComputableInPolyTime.const []) hstep hgrowth_poly hgrowth_step
  have hratPts : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        ((buildGPSSOps φ).foldl (gpssStep (coordBound (buildGPSSOps φ).length)) []).map
          fun p ↦ ((p.1 : ℚ), (p.2 : ℚ)))
      encCNF (encList (encPair encRat encRat)) :=
    ComputableInPolyTime.mapWithInput hfold (by fun_prop)
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars) encCNF (encList encNat) :=
    Cslib.Complexity.SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    Cslib.Complexity.SAT.computableInPolyTime_length ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length encNat).comp hvars
  have htgt : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 2 * φ.distinctVars.length + 9 * φ.length) encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hall3 : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.all fun c ↦ c.length == 3) encCNF encBool := by fun_prop
  change ComputableInPolyTime (fun φ ↦ gpssReduction φ) _ _
  simp_rw [gpssReduction_eq]
  fun_prop

/-- **NP-hardness of rational General Position Subset Selection (`GPSS`)** (Froese et al., 2017),
proved unconditionally under standard Lean axioms by reduction from `ExactThreeSAT`. -/
theorem gpss_npHard : NPHard encGPSSInstance GPSS :=
  ExactThreeSAT_npComplete.2.trans
    ⟨gpssReduction, computableInPolyTime_gpssReduction, gpssReduction_mem_iff⟩

end GPSSHardnessProof

end Papers.arxiv_2506_22010
