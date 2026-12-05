module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2505_20069.QRATSimSetup
public import Papers.arxiv_2505_20069.QRATTrue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollaries 3 and 7 (`mainlncs.tex:1459, 2107`): Full QRAT P-Simulation

This module completes the QRAT p-simulations for `IndExtFrege + ∀red`:
- **Corollary 3 (`indExtFrege_psim_qrat_false`, `mainlncs.tex:1459`)**: `IndExtFrege + ∀red`
  p-simulates refutational QRAT (`ATA`, `QRATA`, `QRATU`, `EUR`, `DEL`, prefix extension) on false
  QBFs via Lemma 4 (`lem_ATA`), Lemma 5 (`lem_QRATA`), Lemma 6 (`lem_mixedred_active`), and
  Lemma 7 (`lem_spcases_qratu` / `lem_spcases_eur`).
- **Corollary 7 (`indExtFrege_psim_qrat_both`, `mainlncs.tex:2107`)**: combining Corollary 3
  (false QBFs) and `indExtFrege_psim_qrat_true` (true QBFs, via Sequent Calculus `G` and
  Theorem 4), `IndExtFrege + ∀red` p-simulates QRAT for both true and false QBFs.

## Main results

- `Papers.arxiv_2505_20069.indExtFrege_psim_qrat_false`: **Corollary 3 (`mainlncs.tex:1459`)**.
- `Papers.arxiv_2505_20069.indExtFrege_psim_qrat_both`: **Corollary 7 (`mainlncs.tex:2107`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 3. Corollary 3 (`mainlncs.tex:1459`) and Corollary 7 (`mainlncs.tex:2107`) -/

/-- **Corollary 3 (`mainlncs.tex:1459`)**: `IndExtFrege + ∀red` p-simulates refutational QRAT on
false QBFs. For any bounded QRAT refutation `(P₀, φ₀) ⊢^s (P, φ)` with `[] ∈ φ` and intermediate
CNF + prefix size `≤ W`, there is an `IndExtFrege + ∀red` refutation of `P₀.toDQBFPrefix` and
`φ₀.map clauseToProp` of length `O((s + 1) * (W + 1)^4)` and max formula size `O((W + 1)^2)`. -/
theorem indExtFrege_psim_qrat_false :
    ∃ k B : ℕ, ∀ {P₀ P : PrenexPrefix ℕ} {φ₀ φ : CNF ℕ} {s W : ℕ},
      (∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ P₀.toDQBFPrefix.allVars) →
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      [] ∈ φ →
      ∃ pfx' L' s',
        s' ≤ k * (s + 1) * (W + 1) ^ 4 ∧
        IndExtFregeProof P₀.toDQBFPrefix (φ₀.map clauseToProp) pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ A ∈ L', propSize A ≤ B * (W + 1) ^ 2 := by
  obtain ⟨kATA, BATA, hATA⟩ := lem_ATA
  obtain ⟨kQA, BQA, hQA⟩ := lem_QRATA
  obtain ⟨kMR, BMR, hMR⟩ := lem_mixedred_active
  obtain ⟨kExt, BExt, hExt⟩ := qrat_sim_extendPrefix
  let kStep := 256 * (kATA + kQA + kMR + kExt + 16)
  let BStep := 64 * (BATA + BQA + BMR + BExt + 16)
  refine ⟨kStep, BStep, fun {P₀ P φ₀ φ s W} hφ₀V hproof hnil => ?_⟩
  set pfx0 := P₀.toDQBFPrefix
  set φ₀P := φ₀.map clauseToProp
  have hW1 : 1 ≤ W + 1 := Nat.succ_pos W
  have hW2 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
  have hW3 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
  have hW4 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
  have hW0 : cnfSize φ₀ + P₀.binders.length ≤ W := by
    clear hnil
    induction hproof with
    | init hW => exact hW
    | ata _ _ _ _ ih => exact ih
    | qrata _ _ _ _ _ _ ih => exact ih
    | qratu _ _ _ _ _ _ ih => exact ih
    | eur _ _ _ _ _ ih => exact ih
    | del _ _ ih => exact ih
    | extendPrefix _ _ _ _ ih => exact ih
  have hφ₀_vars : VarsInPrefix pfx0 φ₀P := fun A hA w hw => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
    exact hφ₀V C hC l hl
  -- First emit all axioms of `φ₀.map clauseToProp`.
  have hemit_init : ∀ (xs : CNF ℕ), (∀ C ∈ xs, C ∈ φ₀) →
      ∃ L₀, IndExtGrows pfx0 φ₀P pfx0 [] pfx0 L₀ xs.length (4 * (W + 1)) ∧
        ∀ C ∈ xs, clauseToProp C ∈ L₀ := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨[], IndExtGrows.refl.mono (by simp) (Nat.zero_le _),
        fun _ h => absurd h List.not_mem_nil⟩
    | cons C rest ih =>
      intro hxs
      obtain ⟨Lr, hgr, hmemr⟩ := ih fun D hD => hxs D (List.mem_cons_of_mem _ hD)
      have hCφ₀ : C ∈ φ₀ := hxs C List.mem_cons_self
      have hClen : C.length ≤ W := (clause_length_le_cnfSize hCφ₀).trans (by omega)
      have hszC : propSize (clauseToProp C) ≤ 4 * (W + 1) :=
        (propSize_clauseToProp_le C).trans (by omega)
      have hg1 := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ₀P) (pfx1 := pfx0) (L₁ := Lr)
        (List.mem_map.2 ⟨C, hCφ₀, rfl⟩) (hφ₀_vars _ (List.mem_map.2 ⟨C, hCφ₀, rfl⟩))
      refine ⟨clauseToProp C :: Lr, (hgr.trans hg1).mono (by simp) (max_le le_rfl hszC),
        fun D hD => ?_⟩
      rcases List.mem_cons.1 hD with rfl | hD'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmemr D hD')
  obtain ⟨L₀, hg₀, hφ₀L₀⟩ := hemit_init φ₀ (fun _ h => h)
  -- Main simulation invariant (no `pfx1.univVars = P.univVars.image ρ` needed).
  have hsim : ∀ {P' : PrenexPrefix ℕ} {φ' : CNF ℕ} {t : ℕ},
      QRATFalseProofBounded P₀ φ₀ W P' φ' t →
      ∃ (pfx1 : DQBFPrefix ℕ) (L₁ : List (Proposition ℕ)) (ρ : ℕ → ℕ),
        IndExtGrows pfx0 φ₀P pfx0 L₀ pfx1 L₁ (t * (kStep * (W + 1) ^ 4)) (BStep * (W + 1) ^ 2) ∧
        (∀ C ∈ φ', ∀ l ∈ C, l.1 ∈ P'.toDQBFPrefix.allVars) ∧
        (∀ u ∈ P'.toDQBFPrefix.univVars, ρ u ∈ pfx1.univVars) ∧
        (∀ x ∈ P'.toDQBFPrefix.existVars, ρ x ∈ pfx1.existVars ∧
          pfx1.deps (ρ x) = (P'.toDQBFPrefix.deps x).image ρ) ∧
        (∀ v ∈ P'.toDQBFPrefix.allVars, ∀ w ∈ P'.toDQBFPrefix.allVars, ρ v = ρ w → v = w) ∧
        (∀ C ∈ φ', clauseToProp (substClauseVars ρ C) ∈ L₁) := by
    intro P' φ' t hpr
    induction hpr with
    | init hW =>
      refine ⟨pfx0, L₀, id, IndExtGrows.refl.mono (by simp) (Nat.zero_le _), hφ₀V,
        fun _ h => h, fun x hx => ⟨hx, by simp [pfx0]⟩, fun _ _ _ _ h => h,
        fun C hC => by simpa [substClauseVars_eq_map] using hφ₀L₀ C hC⟩
    | @ata P φ t C _ hCV hUP hW ih =>
      obtain ⟨pfx1, L₁, ρ, hg, hφV, hρU, hρE, hρInj, hφL⟩ := ih
      have hM_le : cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length + 1 ≤
          2 * (W + 1) := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length]
        have hW' : C.length + 1 + cnfSize φ + P.binders.length ≤ W := hW
        omega
      have hρ_all : ∀ v ∈ P.toDQBFPrefix.allVars, ρ v ∈ pfx1.allVars := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · exact Finset.mem_union_left _ (hρU v hU)
        · exact Finset.mem_union_right _ (hρE v hE).1
      have hUP' : UPRefutes ((substClauseVars ρ C).map (fun l => [l.negate]) ++
          φ.map (substClauseVars ρ)) := by
        have h1 := upRefutes_substClauseVars (f := ρ) (φ := C.map (fun l => [l.negate]) ++ φ)
          (fun D hD l hl E hE r hr hEq => by
            have hlP : l.1 ∈ P.toDQBFPrefix.allVars := by
              rcases List.mem_append.1 hD with h1 | h2
              · obtain ⟨k, hkC, rfl⟩ := List.mem_map.1 h1
                rw [List.mem_singleton.1 hl]; simpa [Std.Sat.Literal.negate] using hCV k hkC
              · exact hφV D h2 l hl
            have hrP : r.1 ∈ P.toDQBFPrefix.allVars := by
              rcases List.mem_append.1 hE with h1 | h2
              · obtain ⟨k, hkC, rfl⟩ := List.mem_map.1 h1
                rw [List.mem_singleton.1 hr]; simpa [Std.Sat.Literal.negate] using hCV k hkC
              · exact hφV E h2 r hr
            exact hρInj l.1 hlP r.1 hrP hEq) hUP
        have hmap_eq : (C.map (fun l => [l.negate]) ++ φ).map (substClauseVars ρ) =
            (substClauseVars ρ C).map (fun l => [l.negate]) ++ φ.map (substClauseVars ρ) := by
          rw [List.map_append]; congr 1
          simp only [substClauseVars_eq_map, List.map_map, Function.comp_def]
          refine List.map_congr_left fun l _ => ?_
          rcases l with ⟨v, b⟩; cases b <;> rfl
        rwa [hmap_eq] at h1
      obtain ⟨L₂, hgA, hC_in⟩ := hATA (pfx0 := pfx0) (φ₀ := φ₀P) (pfx1 := pfx1) (L₁ := L₁)
        (φ := φ.map (substClauseVars ρ)) (C := substClauseVars ρ C)
        (fun D hD => by obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD; exact hφL E hE)
        (fun D hD r hr => by
          obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hD
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
          exact hρ_all l.1 (hφV E hE l hl))
        (fun r hr => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
          exact hρ_all l.1 (hCV l hl)) hUP'
      refine ⟨pfx1, L₂, ρ, (hg.trans hgA).mono ?_ ?_, fun D hD => ?_, hρU, hρE, hρInj,
        fun D hD => ?_⟩
      · have hpow : (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length + 1) ^ 3 ≤
            8 * (W + 1) ^ 4 := by
          calc _ ≤ (2 * (W + 1)) ^ 3 := Nat.pow_le_pow_left hM_le 3
            _ = 8 * (W + 1) ^ 3 := by ring
            _ ≤ 8 * (W + 1) ^ 4 := Nat.mul_le_mul_left 8 hW4
        have hst : kATA * (cnfSize (φ.map (substClauseVars ρ)) +
            (substClauseVars ρ C).length + 1) ^ 3 ≤ kStep * (W + 1) ^ 4 := by
          calc _ ≤ kATA * (8 * (W + 1) ^ 4) := Nat.mul_le_mul_left _ hpow
            _ = (8 * kATA) * (W + 1) ^ 4 := by ring
            _ ≤ kStep * (W + 1) ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hB1 : BATA * (cnfSize (φ.map (substClauseVars ρ)) +
            (substClauseVars ρ C).length + 1) ≤ BStep * (W + 1) ^ 2 := by
          calc _ ≤ BATA * (2 * (W + 1)) := Nat.mul_le_mul_left _ hM_le
            _ = (2 * BATA) * (W + 1) := by ring
            _ ≤ BStep * (W + 1) := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
            _ ≤ BStep * (W + 1) ^ 2 := Nat.mul_le_mul_left _ hW2
        exact max_le le_rfl hB1
      · rcases List.mem_cons.1 hD with rfl | hD'
        · exact hCV
        · exact hφV D hD'
      · rcases List.mem_cons.1 hD with rfl | hD'
        · exact hC_in
        · exact hgA.subset (hφL D hD')
    | @qrata P φ t C l _ hlC hlE hCV hUP hW ih =>
      obtain ⟨pfx1, L₁, ρ, hg, hφV, hρU, hρE, hρInj, hφL⟩ := ih
      have hlEP : l.1 ∈ P.toDQBFPrefix.existVars := (P.mem_existVars_iff l.1).2 hlE
      have hρ_all : ∀ v ∈ P.toDQBFPrefix.allVars, ρ v ∈ pfx1.allVars := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · exact Finset.mem_union_left _ (hρU v hU)
        · exact Finset.mem_union_right _ (hρE v hE).1
      have hO_sub : ∀ D ∈ φ,
          substClauseVars ρ (outerClauseQBF P l D) ⊆
            outerClauseDQBFExist pfx1 (ρ l.1, l.2) (substClauseVars ρ D) := fun D hD r hr => by
        obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 hr
        have hkE_sub := outerClauseQBF_subset_dqbfExist P l D hlE (hφV D hD) hkO
        obtain ⟨hkD, hcond⟩ := List.mem_filter.1 hkE_sub
        simp only [decide_eq_true_eq] at hcond
        refine List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hkD, rfl⟩, decide_eq_true ?_⟩
        rcases hcond with ⟨hkE, hsubD, hne⟩ | ⟨hkU, hmemD⟩
        · left
          refine ⟨(hρE k.1 hkE).1, ?_, fun hEq => hne (hρInj k.1 (Finset.mem_union_right _ hkE)
            l.1 (Finset.mem_union_right _ hlEP) hEq)⟩
          rw [(hρE k.1 hkE).2, (hρE l.1 hlEP).2]
          exact Finset.image_subset_image hsubD
        · right
          refine ⟨hρU k.1 hkU, ?_⟩
          rw [(hρE l.1 hlEP).2]
          exact Finset.mem_image_of_mem ρ hmemD
      have hUP' : ∀ D' ∈ φ.map (substClauseVars ρ), Std.Sat.Literal.negate (ρ l.1, l.2) ∈ D' →
          UPRefutes ((substClauseVars ρ C).map (fun k => [k.negate]) ++
            (outerClauseDQBFExist pfx1 (ρ l.1, l.2) D').map (fun k => [k.negate]) ++
            φ.map (substClauseVars ρ)) := by
        intro D' hD' hln'
        obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hD'
        obtain ⟨r, hrD, hEq⟩ := List.mem_map.1 hln'
        have hrl : r = l.negate := by
          rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
          simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq ⊢
          exact ⟨hρInj rv (hφV D hDφ (rv, rb) hrD) lv (Finset.mem_union_right _ hlEP) hEq.1, hEq.2⟩
        have hbase := upRefutes_substClauseVars (f := ρ)
          (φ := C.map (fun k => [k.negate]) ++
            (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ)
          (fun E hE a ha F hF b hb hEq => by
            have haP : a.1 ∈ P.toDQBFPrefix.allVars := by
              rcases List.mem_append.1 hE with h12 | h3
              · rcases List.mem_append.1 h12 with h1 | h2
                · obtain ⟨k, hkC, rfl⟩ := List.mem_map.1 h1
                  rw [List.mem_singleton.1 ha]; simpa [Std.Sat.Literal.negate] using hCV k hkC
                · obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 h2
                  rw [List.mem_singleton.1 ha]
                  have hkD : k ∈ D := outerClauseDQBFExist_subset P.toDQBFPrefix l D
                    (outerClauseQBF_subset_dqbfExist P l D hlE (hφV D hDφ) hkO)
                  simpa [Std.Sat.Literal.negate] using hφV D hDφ k hkD
              · exact hφV E h3 a ha
            have hbP : b.1 ∈ P.toDQBFPrefix.allVars := by
              rcases List.mem_append.1 hF with h12 | h3
              · rcases List.mem_append.1 h12 with h1 | h2
                · obtain ⟨k, hkC, rfl⟩ := List.mem_map.1 h1
                  rw [List.mem_singleton.1 hb]; simpa [Std.Sat.Literal.negate] using hCV k hkC
                · obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 h2
                  rw [List.mem_singleton.1 hb]
                  have hkD : k ∈ D := outerClauseDQBFExist_subset P.toDQBFPrefix l D
                    (outerClauseQBF_subset_dqbfExist P l D hlE (hφV D hDφ) hkO)
                  simpa [Std.Sat.Literal.negate] using hφV D hDφ k hkD
              · exact hφV F h3 b hb
            exact hρInj a.1 haP b.1 hbP hEq) (hUP D hDφ (hrl ▸ hrD))
        refine hbase.mono fun E hE => ?_
        obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.1 hE
        simp only [List.mem_append, List.mem_map] at hE₀ ⊢
        rcases hE₀ with (⟨k, hkC, rfl⟩ | ⟨k, hkO, rfl⟩) | hEφ
        · left; left
          refine ⟨(ρ k.1, k.2), List.mem_map.2 ⟨k, hkC, rfl⟩, ?_⟩
          rcases k with ⟨kv, kb⟩; cases kb <;> rfl
        · left; right
          refine ⟨(ρ k.1, k.2), hO_sub D hDφ (List.mem_map.2 ⟨k, hkO, rfl⟩), ?_⟩
          rcases k with ⟨kv, kb⟩; cases kb <;> rfl
        · exact Or.inr ⟨E₀, hEφ, rfl⟩
      have hL₁v := (hg₀.trans hg).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨pfx2, L₂, x', hx'_not1, hx'E, hx'D, hgQ, hφC_ren⟩ :=
        hQA (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀P) (L₁ := L₁)
          (φ := φ.map (substClauseVars ρ)) (C := substClauseVars ρ C) (l := (ρ l.1, l.2))
          hφ₀_vars hL₁v (hg₀.trans hg).1
          (fun D' hD' => by obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'; exact hφL D hD)
          (fun D' hD' r hr => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            exact hρ_all k.1 (hφV D hD k hk))
          (fun r hr => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            exact hρ_all k.1 (hCV k hk))
          (List.mem_map.2 ⟨l, hlC, rfl⟩) (hρE l.1 hlEP).1 hUP'
      let ρ' : ℕ → ℕ := Function.update ρ l.1 x'
      have hren_eq : ∀ D : Clause ℕ, (∀ k ∈ D, k.1 ∈ P.toDQBFPrefix.allVars) →
          renameVarClause (ρ l.1) x' (substClauseVars ρ D) = substClauseVars ρ' D := by
        intro D hDV
        simp only [renameVarClause_eq_map, substClauseVars_eq_map, List.map_map]
        refine List.map_congr_left fun k hk => ?_
        simp only [Function.comp_def, renameVarLit_eq_ite, ρ']
        by_cases hkl : k.1 = l.1
        · simp [hkl]
        · have hne : ρ k.1 ≠ ρ l.1 := fun hEq =>
            hkl (hρInj k.1 (hDV k hk) l.1 (Finset.mem_union_right _ hlEP) hEq)
          simp [hne, hkl]
      have hS_le : cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
          (pfx1.deps (ρ l.1)).card + 1 ≤ 2 * (W + 1) := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length, (hρE l.1 hlEP).2]
        have hc3 : ((P.toDQBFPrefix.deps l.1).image ρ).card ≤ P.binders.length :=
          (Finset.card_image_le).trans
            ((Finset.card_le_card (P.toDQBFPrefix.deps_subset l.1)).trans
              (prenex_univVars_card_le P))
        have hW' : C.length + 1 + cnfSize φ + P.binders.length ≤ W := hW
        omega
      refine ⟨pfx2, L₂, ρ', (hg.trans hgQ).mono ?_ ?_, fun D hD => ?_, fun u hu => ?_,
        fun x hx => ?_, fun v hv w hw hEq => ?_, fun D hD => ?_⟩
      · have hpow : (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 4 ≤ 16 * (W + 1) ^ 4 := by
          calc _ ≤ (2 * (W + 1)) ^ 4 := Nat.pow_le_pow_left hS_le 4
            _ = 16 * (W + 1) ^ 4 := by ring
        have hst : kQA * (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 4 ≤ kStep * (W + 1) ^ 4 := by
          calc _ ≤ kQA * (16 * (W + 1) ^ 4) := Nat.mul_le_mul_left _ hpow
            _ = (16 * kQA) * (W + 1) ^ 4 := by ring
            _ ≤ kStep * (W + 1) ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega
      · have hpow : (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 2 ≤ 4 * (W + 1) ^ 2 := by
          calc _ ≤ (2 * (W + 1)) ^ 2 := Nat.pow_le_pow_left hS_le 2
            _ = 4 * (W + 1) ^ 2 := by ring
        have hB1 : BQA * (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            (pfx1.deps (ρ l.1)).card + 1) ^ 2 ≤ BStep * (W + 1) ^ 2 := by
          calc _ ≤ BQA * (4 * (W + 1) ^ 2) := Nat.mul_le_mul_left _ hpow
            _ = (4 * BQA) * (W + 1) ^ 2 := by ring
            _ ≤ BStep * (W + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        dsimp only; exact max_le le_rfl hB1
      · rcases List.mem_cons.1 hD with rfl | hD'
        · exact hCV
        · exact hφV D hD'
      · have hne : u ≠ l.1 := fun h =>
          Finset.disjoint_left.1 P.toDQBFPrefix.disjoint hu (h ▸ hlEP)
        simp only [ρ', Function.update_of_ne hne]
        exact hgQ.1.1 (hρU u hu)
      · have himg : (P.toDQBFPrefix.deps x).image ρ' = (P.toDQBFPrefix.deps x).image ρ :=
          Finset.image_congr fun u hu => by
            have hne : u ≠ l.1 := fun h =>
              Finset.disjoint_left.1 P.toDQBFPrefix.disjoint (P.toDQBFPrefix.deps_subset x hu)
                (h ▸ hlEP)
            simp [ρ', Function.update_of_ne hne]
        by_cases hxl : x = l.1
        · subst hxl
          simp only [ρ', Function.update_self, himg]
          exact ⟨hx'E, hx'D.trans (hρE l.1 hlEP).2⟩
        · simp only [ρ', Function.update_of_ne hxl, himg]
          exact ⟨hgQ.1.2.1 (hρE x hx).1,
            (hgQ.1.2.2 (ρ x) (hρE x hx).1).trans (hρE x hx).2⟩
      · by_cases hvl : v = l.1 <;> by_cases hwl : w = l.1
        · exact hvl.trans hwl.symm
        · simp only [ρ', hvl, Function.update_self, Function.update_of_ne hwl] at hEq
          exact absurd (hEq ▸ hρ_all w hw) hx'_not1
        · simp only [ρ', hwl, Function.update_self, Function.update_of_ne hvl] at hEq
          exact absurd (hEq.symm ▸ hρ_all v hv) hx'_not1
        · simp only [ρ', Function.update_of_ne hvl, Function.update_of_ne hwl] at hEq
          exact hρInj v hv w hw hEq
      · rcases List.mem_cons.1 hD with rfl | hD'
        · rw [← hren_eq D hCV]; exact hφC_ren _ List.mem_cons_self
        · rw [← hren_eq D (hφV D hD')]
          exact hφC_ren _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨D, hD', rfl⟩))
    | @qratu P φ t C l _ hlC_in hlU hlnC hUP hW ih =>
      obtain ⟨pfx1, L₁, ρ, hg, hφV, hρU, hρE, hρInj, hφL⟩ := ih
      have hlUP : l.1 ∈ P.toDQBFPrefix.univVars := (P.mem_univVars_iff l.1).2 hlU
      have hρ_all : ∀ v ∈ P.toDQBFPrefix.allVars, ρ v ∈ pfx1.allVars := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · exact Finset.mem_union_left _ (hρU v hU)
        · exact Finset.mem_union_right _ (hρE v hE).1
      have hCV : ∀ r ∈ C, r.1 ∈ P.toDQBFPrefix.allVars := fun r hr =>
        hφV (l :: C) hlC_in r (List.mem_cons_of_mem _ hr)
      let Eact := P.toDQBFPrefix.existVars.image ρ
      have hEact_sub : Eact ⊆ pfx1.existVars := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact (hρE x hx).1
      have hUbound : ∀ y ∈ Eact, (pfx1.deps y).card ≤ W := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [(hρE x hx).2]
        exact (Finset.card_image_le).trans
          ((Finset.card_le_card (P.toDQBFPrefix.deps_subset x)).trans
            ((prenex_univVars_card_le P).trans (by omega)))
      have hS_eq :
          depExistVarsIn pfx1 Eact (ρ l.1) = (depExistVars P.toDQBFPrefix l.1).image ρ := by
        ext y
        simp only [depExistVarsIn_eq_filter, depExistVars_eq_filter, Eact, Finset.mem_filter,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxE, rfl⟩, hdep⟩
          rw [(hρE x hxE).2] at hdep
          obtain ⟨u, huD, huEq⟩ := Finset.mem_image.1 hdep
          have hul : u = l.1 := hρInj u (Finset.mem_union_left _ (P.toDQBFPrefix.deps_subset x huD))
            l.1 (Finset.mem_union_left _ hlUP) huEq
          exact ⟨x, ⟨hxE, hul ▸ huD⟩, rfl⟩
        · rintro ⟨x, ⟨hxE, hlD⟩, rfl⟩
          exact ⟨⟨x, hxE, rfl⟩, by rw [(hρE x hxE).2]; exact Finset.mem_image_of_mem ρ hlD⟩
      have hO_sub : ∀ D ∈ φ,
          substClauseVars ρ (outerClauseQBF P l D) ⊆
            outerClauseDQBFUnivIn pfx1 Eact (ρ l.1, l.2) (substClauseVars ρ D) :=
          fun D hD r hr => by
        obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 hr
        have hkD_sub := outerClauseQBF_subset_dqbfUniv P l D (hφV D hD) hkO
        obtain ⟨hkD, hcond⟩ := List.mem_filter.1 hkD_sub
        simp only [decide_eq_true_eq] at hcond
        have hT_img : ∀ v ∈ outerUnivSet P.toDQBFPrefix l.1,
            ρ v ∈ outerUnivSetIn pfx1 Eact (ρ l.1) := fun v hv => by
          obtain ⟨hvU, hvne, hvall⟩ := Finset.mem_filter.1 hv
          refine Finset.mem_filter.2 ⟨hρU v hvU, fun hEq => hvne
            (hρInj v (Finset.mem_union_left _ hvU) l.1 (Finset.mem_union_left _ hlUP) hEq),
            fun y hy => ?_⟩
          rw [hS_eq] at hy
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hy
          rw [(hρE x (Finset.mem_filter.1 hxS).1).2]
          exact Finset.mem_image_of_mem ρ (hvall x hxS)
        refine List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hkD, rfl⟩, decide_eq_true ?_⟩
        rcases hcond with ⟨hkE, hsubD⟩ | ⟨hkU, hmemT⟩
        · left
          refine ⟨Finset.mem_image_of_mem ρ hkE, ?_⟩
          rw [(hρE k.1 hkE).2]
          intro w hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
          exact hT_img v (hsubD hv)
        · right; exact ⟨hρU k.1 hkU, hT_img k.1 hmemT⟩
      have hUP' : ∀ D' ∈ rpathC (((ρ l.1, l.2) :: substClauseVars ρ C) :: φ.map (substClauseVars ρ))
          [(ρ l.1, l.2) :: substClauseVars ρ C] (depExistVarsIn pfx1 Eact (ρ l.1)),
          D' ∈ φ.map (substClauseVars ρ) → Std.Sat.Literal.negate (ρ l.1, l.2) ∈ D' →
          UPRefutes ((substClauseVars ρ C).map (fun r => [r.negate]) ++
            (outerClauseDQBFUnivIn pfx1 Eact (ρ l.1, l.2) D').map (fun r => [r.negate]) ++
            φ.map (substClauseVars ρ)) := by
        intro D' _ hD' hln'
        obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hD'
        obtain ⟨r, hrD, hEq⟩ := List.mem_map.1 hln'
        have hrl : r = l.negate := by
          rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
          simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq ⊢
          exact ⟨hρInj rv (hφV D hDφ (rv, rb) hrD) lv (Finset.mem_union_left _ hlUP) hEq.1, hEq.2⟩
        have hbase := upRefutes_substClauseVars (f := ρ)
          (φ := C.map (fun k => [k.negate]) ++
            (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ)
          (fun E hE a ha F hF b hb hEq => by
            have haP : a.1 ∈ P.toDQBFPrefix.allVars := by
              rcases List.mem_append.1 hE with h12 | h3
              · rcases List.mem_append.1 h12 with h1 | h2
                · obtain ⟨k, hkC, rfl⟩ := List.mem_map.1 h1
                  rw [List.mem_singleton.1 ha]; simpa [Std.Sat.Literal.negate] using hCV k hkC
                · obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 h2
                  rw [List.mem_singleton.1 ha]
                  have hkD : k ∈ D := outerClauseDQBFUniv_subset P.toDQBFPrefix l D
                    (outerClauseQBF_subset_dqbfUniv P l D (hφV D hDφ) hkO)
                  simpa [Std.Sat.Literal.negate] using hφV D hDφ k hkD
              · exact hφV E h3 a ha
            have hbP : b.1 ∈ P.toDQBFPrefix.allVars := by
              rcases List.mem_append.1 hF with h12 | h3
              · rcases List.mem_append.1 h12 with h1 | h2
                · obtain ⟨k, hkC, rfl⟩ := List.mem_map.1 h1
                  rw [List.mem_singleton.1 hb]; simpa [Std.Sat.Literal.negate] using hCV k hkC
                · obtain ⟨k, hkO, rfl⟩ := List.mem_map.1 h2
                  rw [List.mem_singleton.1 hb]
                  have hkD : k ∈ D := outerClauseDQBFUniv_subset P.toDQBFPrefix l D
                    (outerClauseQBF_subset_dqbfUniv P l D (hφV D hDφ) hkO)
                  simpa [Std.Sat.Literal.negate] using hφV D hDφ k hkD
              · exact hφV F h3 b hb
            exact hρInj a.1 haP b.1 hbP hEq) (hUP D hDφ (hrl ▸ hrD))
        refine hbase.mono fun E hE => ?_
        obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.1 hE
        simp only [List.mem_append, List.mem_map] at hE₀ ⊢
        rcases hE₀ with (⟨k, hkC, rfl⟩ | ⟨k, hkO, rfl⟩) | hEφ
        · left; left
          refine ⟨(ρ k.1, k.2), List.mem_map.2 ⟨k, hkC, rfl⟩, ?_⟩
          rcases k with ⟨kv, kb⟩; cases kb <;> rfl
        · left; right
          refine ⟨(ρ k.1, k.2), hO_sub D hDφ (List.mem_map.2 ⟨k, hkO, rfl⟩), ?_⟩
          rcases k with ⟨kv, kb⟩; cases kb <;> rfl
        · exact Or.inr ⟨E₀, hEφ, rfl⟩
      have hln_not_C' : Std.Sat.Literal.negate (ρ l.1, l.2) ∉ substClauseVars ρ C := fun hm => by
        obtain ⟨k, hkC, hEq⟩ := List.mem_map.1 hm
        rcases k with ⟨kv, kb⟩; rcases l with ⟨lv, lb⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq
        have hv : kv = lv := hρInj kv (hCV (kv, kb) hkC) lv (Finset.mem_union_left _ hlUP) hEq.1
        have h2 := hEq.2
        exact hlnC (by subst hv; subst h2; exact hkC)
      have hL₁v := (hg₀.trans hg).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨pfx3, L₃, primeVar, hgM, _, hprime_var, hprime_inj, hC_prime, hφ_prime⟩ :=
        hMR (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀P) (L₁ := L₁)
          (φ := φ.map (substClauseVars ρ)) (C := substClauseVars ρ C) (u := (ρ l.1, l.2))
          Eact W hφ₀_vars hL₁v (hg₀.trans hg).1 hEact_sub hUbound (hρU l.1 hlUP) hln_not_C'
          (fun D' hD' => by obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'; exact hφL D hD)
          (by simpa only [substClauseVars_cons] using hφL (l :: C) hlC_in)
          (fun D' hD' r hr => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            exact hρ_all k.1 (hφV D hD k hk))
          (fun r hr => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            exact hρ_all k.1 (hCV k hk))
          (fun D' hD' r hr hrE => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (hφV D hD k hk) with hU | hE
            · exact absurd (hρU k.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image_of_mem ρ hE)
          (fun r hr hrE => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (hCV k hk) with hU | hE
            · exact absurd (hρU k.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image_of_mem ρ hE) hUP'
      let S₁ := depExistVarsIn pfx1 Eact (ρ l.1)
      let fPrime := fun v => if v ∈ S₁ then primeVar v else v
      let ρ' := fun v => fPrime (ρ v)
      have hsubst_comp : ∀ K : Clause ℕ,
          substClauseVars fPrime (substClauseVars ρ K) = substClauseVars ρ' K := fun K => by
        simp [substClauseVars_eq_map, ρ']
      have hφ_cnf_le : cnfSize φ ≤ W + 1 := by
        have haux : ∀ xs : CNF ℕ, (l :: C) ∈ xs →
            cnfSize xs = (l :: C).length + 1 + cnfSize (xs.erase (l :: C)) := by
          intro xs; induction xs with
          | nil => intro h; simp at h
          | cons D rs ihr =>
            intro hmem
            simp only [List.erase_cons]
            by_cases hD : D = l :: C
            · subst hD; simp [cnfSize_eq_sum]
            · simp only [beq_iff_eq, hD, ↓reduceIte]
              have hmem' : (l :: C) ∈ rs := (List.mem_cons.1 hmem).resolve_left (Ne.symm hD)
              have h1 := ihr hmem'
              have hcs1 : cnfSize (D :: rs) = D.length + 1 + cnfSize rs := rfl
              have hcs2 : cnfSize (D :: rs.erase (l :: C)) =
                  D.length + 1 + cnfSize (rs.erase (l :: C)) := rfl
              omega
        have h1 := haux φ hlC_in
        have hW' : C.length + 1 + cnfSize (φ.erase (l :: C)) + P.binders.length ≤ W := hW
        simp only [List.length_cons] at h1; omega
      have hM_le : cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
          Eact.card + W + 1 ≤ 4 * (W + 1) := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length]
        have hEc : Eact.card ≤ W :=
          Finset.card_image_le.trans ((prenex_existVars_card_le P).trans (by omega))
        have hW' : C.length + 1 + cnfSize (φ.erase (l :: C)) + P.binders.length ≤ W := hW
        omega
      refine ⟨pfx3, L₃, ρ', (hg.trans hgM).mono ?_ ?_, fun D hD => ?_, fun u hu => ?_,
        fun x hx => ?_, fun v hv w hw hEq => ?_, fun D hD => ?_⟩
      · have hpow : (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 4 ≤ 256 * (W + 1) ^ 4 := by
          calc _ ≤ (4 * (W + 1)) ^ 4 := Nat.pow_le_pow_left hM_le 4
            _ = 256 * (W + 1) ^ 4 := by ring
        have hst : kMR * (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 4 ≤ kStep * (W + 1) ^ 4 := by
          calc _ ≤ kMR * (256 * (W + 1) ^ 4) := Nat.mul_le_mul_left _ hpow
            _ = (256 * kMR) * (W + 1) ^ 4 := by ring
            _ ≤ kStep * (W + 1) ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hpow : (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 2 ≤ 16 * (W + 1) ^ 2 := by
          calc _ ≤ (4 * (W + 1)) ^ 2 := Nat.pow_le_pow_left hM_le 2
            _ = 16 * (W + 1) ^ 2 := by ring
        have hB1 : BMR * (cnfSize (φ.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 2 ≤ BStep * (W + 1) ^ 2 := by
          calc _ ≤ BMR * (16 * (W + 1) ^ 2) := Nat.mul_le_mul_left _ hpow
            _ = (16 * BMR) * (W + 1) ^ 2 := by ring
            _ ≤ BStep * (W + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        exact max_le le_rfl hB1
      · rcases List.mem_cons.1 hD with rfl | hD'
        · exact hCV
        · exact hφV D (List.mem_of_mem_erase hD')
      · have hnotS : ρ u ∉ S₁ := fun h =>
          Finset.disjoint_left.1 pfx1.disjoint (hρU u hu) (hEact_sub (Finset.mem_filter.1 h).1)
        simp only [ρ', fPrime, hnotS, ↓reduceIte]
        exact hgM.1.1 (hρU u hu)
      · have himg : (P.toDQBFPrefix.deps x).image ρ' = (P.toDQBFPrefix.deps x).image ρ :=
          Finset.image_congr fun u hu => by
            have hnotS : ρ u ∉ S₁ := fun h =>
              Finset.disjoint_left.1 pfx1.disjoint (hρU u (P.toDQBFPrefix.deps_subset x hu))
                (hEact_sub (Finset.mem_filter.1 h).1)
            simp [ρ', fPrime, hnotS]
        by_cases hxS : ρ x ∈ S₁
        · simp only [ρ', fPrime, hxS, ↓reduceIte, himg]
          exact ⟨(hprime_var (ρ x) hxS).2.1, (hprime_var (ρ x) hxS).2.2.trans (hρE x hx).2⟩
        · simp only [ρ', fPrime, hxS, ↓reduceIte, himg]
          exact ⟨hgM.1.2.1 (hρE x hx).1, (hgM.1.2.2 _ (hρE x hx).1).trans (hρE x hx).2⟩
      · by_cases hvS : ρ v ∈ S₁ <;> by_cases hwS : ρ w ∈ S₁
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact hρInj v hv w hw (hprime_inj _ hvS _ hwS hEq)
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact absurd (hEq ▸ hρ_all w hw) (hprime_var _ hvS).1
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact absurd (hEq.symm ▸ hρ_all v hv) (hprime_var _ hwS).1
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact hρInj v hv w hw hEq
      · rcases List.mem_cons.1 hD with rfl | hD'
        · rw [← hsubst_comp]; exact hC_prime
        · rw [← hsubst_comp]
          exact hφ_prime _ (List.mem_map.2 ⟨D, List.mem_of_mem_erase hD', rfl⟩)
    | @eur P φ t C l _ hlC_in hlU hEUR hW ih =>
      obtain ⟨pfx1, L₁, ρ, hg, hφV, hρU, hρE, hρInj, hφL⟩ := ih
      have hlUP : l.1 ∈ P.toDQBFPrefix.univVars := (P.mem_univVars_iff l.1).2 hlU
      have hρ_all : ∀ v ∈ P.toDQBFPrefix.allVars, ρ v ∈ pfx1.allVars := fun v hv => by
        rcases Finset.mem_union.1 hv with hU | hE
        · exact Finset.mem_union_left _ (hρU v hU)
        · exact Finset.mem_union_right _ (hρE v hE).1
      have hCV : ∀ r ∈ C, r.1 ∈ P.toDQBFPrefix.allVars := fun r hr =>
        hφV (l :: C) hlC_in r (List.mem_cons_of_mem _ hr)
      have hlnC : l.negate ∉ C :=
        hEUR C ((rpath_fixpoint (C :: φ.erase (l :: C)) [C] _).1 C List.mem_cons_self)
      let φer := φ.erase (l :: C)
      have hφerV : ∀ D ∈ φer, ∀ r ∈ D, r.1 ∈ P.toDQBFPrefix.allVars := fun D hD =>
        hφV D (List.mem_of_mem_erase hD)
      let Eact := P.toDQBFPrefix.existVars.image ρ
      have hEact_sub : Eact ⊆ pfx1.existVars := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact (hρE x hx).1
      have hUbound : ∀ y ∈ Eact, (pfx1.deps y).card ≤ W := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rw [(hρE x hx).2]
        exact (Finset.card_image_le).trans
          ((Finset.card_le_card (P.toDQBFPrefix.deps_subset x)).trans
            ((prenex_univVars_card_le P).trans (by omega)))
      have hS_eq :
          depExistVarsIn pfx1 Eact (ρ l.1) = (depExistVars P.toDQBFPrefix l.1).image ρ := by
        ext y
        simp only [depExistVarsIn_eq_filter, depExistVars_eq_filter, Eact, Finset.mem_filter,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxE, rfl⟩, hdep⟩
          rw [(hρE x hxE).2] at hdep
          obtain ⟨u, huD, huEq⟩ := Finset.mem_image.1 hdep
          have hul : u = l.1 := hρInj u (Finset.mem_union_left _ (P.toDQBFPrefix.deps_subset x huD))
            l.1 (Finset.mem_union_left _ hlUP) huEq
          exact ⟨x, ⟨hxE, hul ▸ huD⟩, rfl⟩
        · rintro ⟨x, ⟨hxE, hlD⟩, rfl⟩
          exact ⟨⟨x, hxE, rfl⟩, by rw [(hρE x hxE).2]; exact Finset.mem_image_of_mem ρ hlD⟩
      have hUP' : ∀ D' ∈ rpathC (((ρ l.1, l.2) :: substClauseVars ρ C) ::
            φer.map (substClauseVars ρ))
          [(ρ l.1, l.2) :: substClauseVars ρ C] (depExistVarsIn pfx1 Eact (ρ l.1)),
          D' ∈ φer.map (substClauseVars ρ) → Std.Sat.Literal.negate (ρ l.1, l.2) ∈ D' →
          UPRefutes ((substClauseVars ρ C).map (fun r => [r.negate]) ++
            (outerClauseDQBFUnivIn pfx1 Eact (ρ l.1, l.2) D').map (fun r => [r.negate]) ++
            φer.map (substClauseVars ρ)) := by
        intro D' hD' hD'er hln'
        exfalso
        rw [hS_eq] at hD'
        have hmap1 : (((ρ l.1, l.2) :: substClauseVars ρ C) :: φer.map (substClauseVars ρ)) =
            ((l :: C) :: φer).map (substClauseVars ρ) := rfl
        have hmap2 : [(ρ l.1, l.2) :: substClauseVars ρ C] =
            [l :: C].map (substClauseVars ρ) := rfl
        rw [hmap1, hmap2] at hD'
        have hall_in : ∀ E ∈ ((l :: C) :: φer) ++ [l :: C], ∀ r ∈ E,
            r.1 ∈ P.toDQBFPrefix.allVars := by
          intro E hE r hr
          rcases List.mem_append.1 hE with h1 | h2
          · rcases List.mem_cons.1 h1 with rfl | h1'
            · exact hφV (l :: C) hlC_in r hr
            · exact hφerV E h1' r hr
          · rw [List.mem_singleton.1 h2] at hr; exact hφV (l :: C) hlC_in r hr
        obtain ⟨D, hD_rp, hD'eq⟩ := rpathC_substClauseVars_subset (ρ := ρ)
          (φ := (l :: C) :: φer) (χ := [l :: C]) (S := depExistVars P.toDQBFPrefix l.1)
          (fun E hE r hr => by
            by_cases hrS : r.1 ∈ depExistVars P.toDQBFPrefix l.1
            · exact Or.inl hrS
            · exact Or.inr fun y hy hEq => hrS (by
                have := hρInj r.1 (hall_in E hE r hr) y
                  (Finset.mem_union_right _ (Finset.mem_filter.1 hy).1) hEq
                exact this ▸ hy))
          (fun E hE a ha F hF b hb hEq =>
            hρInj a.1 (hall_in E hE a ha) b.1 (hall_in F hF b hb) hEq)
          D' hD'
        obtain ⟨D₀, hD₀er, hD₀eq⟩ := List.mem_map.1 hD'er
        have hDV : ∀ r ∈ D, r.1 ∈ P.toDQBFPrefix.allVars := by
          have hsub := (rpath_fixpoint ((l :: C) :: φer) [l :: C] _).2.2.2.2 D hD_rp
          rcases hsub with h | h
          · exact hall_in D (List.mem_append_right _ h)
          · exact hall_in D (List.mem_append_left _ h)
        have hlnD : l.negate ∈ D := by
          rw [hD'eq] at hln'
          obtain ⟨r, hrD, hEq⟩ := List.mem_map.1 hln'
          rcases r with ⟨rv, rb⟩; rcases l with ⟨lv, lb⟩
          simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq
          have hv := hρInj rv (hDV (rv, rb) hrD) lv (Finset.mem_union_left _ hlUP) hEq.1
          have h2 := hEq.2
          subst hv; subst h2; exact hrD
        have hcontra := lem_spcases_eur hlU hEUR D hD_rp
        -- Wait: `D` may be `l :: C` or in `φer`; in either case `l.negate ∈ D` contradicts `hEUR`!
        have hnotS : l.1 ∉ depExistVars P.toDQBFPrefix l.1 := fun h =>
          Finset.disjoint_left.1 P.toDQBFPrefix.disjoint hlUP (Finset.mem_filter.1 h).1
        -- Apply `lem_spcases_eur` via `D ∈ φer` or `D = l :: C`:
        rcases (rpath_fixpoint ((l :: C) :: φer) [l :: C] _).2.2.2.2 D hD_rp with h1 | h2
        · rw [List.mem_singleton.1 h1] at hlnD
          rcases List.mem_cons.1 hlnD with hEq | hC
          · rcases l with ⟨lv, lb⟩; cases lb <;> simp [Std.Sat.Literal.negate] at hEq
          · exact hlnC hC
        · rcases List.mem_cons.1 h2 with rfl | hDer
          · rcases List.mem_cons.1 hlnD with hEq | hC
            · rcases l with ⟨lv, lb⟩; cases lb <;> simp [Std.Sat.Literal.negate] at hEq
            · exact hlnC hC
          · -- `D ∈ φer` and `D ∈ rpathC ((l :: C) :: φer) [l :: C] S`: directly contradicts `hEUR`!
            have hD_in : D ∈ rpathC (C :: φer) [C] (depExistVars P.toDQBFPrefix l.1) := by
              have hfp2 := rpath_fixpoint (C :: φer) [C] (depExistVars P.toDQBFPrefix l.1)
              have hind := @rpath_induction ℕ _ ((l :: C) :: φer) [l :: C]
                (depExistVars P.toDQBFPrefix l.1)
                (fun p => p ∈ rpathL (C :: φer) [C] (depExistVars P.toDQBFPrefix l.1))
                (fun E => E = l :: C ∨ E ∈ rpathC (C :: φer) [C] (depExistVars P.toDQBFPrefix l.1))
                (fun E hE r hr hrS => by
                  rw [List.mem_singleton.1 hE] at hr
                  rcases List.mem_cons.1 hr with rfl | hrC
                  · exact absurd hrS hnotS
                  · exact hfp2.2.1 C List.mem_cons_self r hrC hrS)
                (fun E hE => Or.inl (List.mem_singleton.1 hE))
                (fun E hE p hp hpn q hq hne hqS => by
                  rcases List.mem_cons.1 hE with rfl | hE'
                  · have hpnC : p.negate ∈ C := by
                      rcases List.mem_cons.1 hpn with hEq | hC
                      · exact absurd (by
                          have hpS := hfp2.2.2.2.1 p hp
                          have : p.1 = l.1 := by
                            simpa [Std.Sat.Literal.negate] using congrArg Prod.fst hEq
                          exact this ▸ hpS) hnotS
                      · exact hC
                    rcases List.mem_cons.1 hq with rfl | hqC
                    · exact absurd hqS hnotS
                    · exact (hfp2.2.2.1 p hp C List.mem_cons_self hpnC).2 q hqC hne hqS
                  · exact (hfp2.2.2.1 p hp E (List.mem_cons_of_mem _ hE') hpn).2 q hq hne hqS)
                (fun E hE p hp hpn => by
                  rcases List.mem_cons.1 hE with rfl | hE'
                  · exact Or.inl rfl
                  · exact Or.inr (hfp2.2.2.1 p hp E (List.mem_cons_of_mem _ hE') hpn).1)
              rcases hind.2 D hD_rp with rfl | hok
              · exfalso
                rcases List.mem_cons.1 hlnD with hEq | hC
                · rcases l with ⟨lv, lb⟩; cases lb <;> simp [Std.Sat.Literal.negate] at hEq
                · exact hlnC hC
              · exact hok
            exact hEUR D hD_in hlnD
      have hln_not_C' : Std.Sat.Literal.negate (ρ l.1, l.2) ∉ substClauseVars ρ C := fun hm => by
        obtain ⟨k, hkC, hEq⟩ := List.mem_map.1 hm
        rcases k with ⟨kv, kb⟩; rcases l with ⟨lv, lb⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hEq
        have hv : kv = lv := hρInj kv (hCV (kv, kb) hkC) lv (Finset.mem_union_left _ hlUP) hEq.1
        have h2 := hEq.2
        exact hlnC (by subst hv; subst h2; exact hkC)
      have hL₁v := (hg₀.trans hg).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨pfx3, L₃, primeVar, hgM, _, hprime_var, hprime_inj, hC_prime, hφ_prime⟩ :=
        hMR (pfx0 := pfx0) (pfx1 := pfx1) (φ₀ := φ₀P) (L₁ := L₁)
          (φ := φer.map (substClauseVars ρ)) (C := substClauseVars ρ C) (u := (ρ l.1, l.2))
          Eact W hφ₀_vars hL₁v (hg₀.trans hg).1 hEact_sub hUbound (hρU l.1 hlUP) hln_not_C'
          (fun D' hD' => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'
            exact hφL D (List.mem_of_mem_erase hD))
          (by simpa only [substClauseVars_cons] using hφL (l :: C) hlC_in)
          (fun D' hD' r hr => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            exact hρ_all k.1 (hφerV D hD k hk))
          (fun r hr => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            exact hρ_all k.1 (hCV k hk))
          (fun D' hD' r hr hrE => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (hφerV D hD k hk) with hU | hE
            · exact absurd (hρU k.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image_of_mem ρ hE)
          (fun r hr hrE => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
            rcases Finset.mem_union.1 (hCV k hk) with hU | hE
            · exact absurd (hρU k.1 hU) (Finset.disjoint_right.1 pfx1.disjoint hrE)
            · exact Finset.mem_image_of_mem ρ hE) hUP'
      let S₁ := depExistVarsIn pfx1 Eact (ρ l.1)
      let fPrime := fun v => if v ∈ S₁ then primeVar v else v
      let ρ' := fun v => fPrime (ρ v)
      have hsubst_comp : ∀ K : Clause ℕ,
          substClauseVars fPrime (substClauseVars ρ K) = substClauseVars ρ' K := fun K => by
        simp [substClauseVars_eq_map, ρ']
      have hM_le : cnfSize (φer.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
          Eact.card + W + 1 ≤ 4 * (W + 1) := by
        rw [cnfSize_map_substClauseVars, substClauseVars_length]
        have hEc : Eact.card ≤ W :=
          Finset.card_image_le.trans ((prenex_existVars_card_le P).trans (by omega))
        have hW' : C.length + 1 + cnfSize φer + P.binders.length ≤ W := hW
        omega
      refine ⟨pfx3, L₃, ρ', (hg.trans hgM).mono ?_ ?_, fun D hD => ?_, fun u hu => ?_,
        fun x hx => ?_, fun v hv w hw hEq => ?_, fun D hD => ?_⟩
      · have hpow : (cnfSize (φer.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 4 ≤ 256 * (W + 1) ^ 4 := by
          calc _ ≤ (4 * (W + 1)) ^ 4 := Nat.pow_le_pow_left hM_le 4
            _ = 256 * (W + 1) ^ 4 := by ring
        have hst : kMR * (cnfSize (φer.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 4 ≤ kStep * (W + 1) ^ 4 := by
          calc _ ≤ kMR * (256 * (W + 1) ^ 4) := Nat.mul_le_mul_left _ hpow
            _ = (256 * kMR) * (W + 1) ^ 4 := by ring
            _ ≤ kStep * (W + 1) ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hpow : (cnfSize (φer.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 2 ≤ 16 * (W + 1) ^ 2 := by
          calc _ ≤ (4 * (W + 1)) ^ 2 := Nat.pow_le_pow_left hM_le 2
            _ = 16 * (W + 1) ^ 2 := by ring
        have hB1 : BMR * (cnfSize (φer.map (substClauseVars ρ)) + (substClauseVars ρ C).length +
            Eact.card + W + 1) ^ 2 ≤ BStep * (W + 1) ^ 2 := by
          calc _ ≤ BMR * (16 * (W + 1) ^ 2) := Nat.mul_le_mul_left _ hpow
            _ = (16 * BMR) * (W + 1) ^ 2 := by ring
            _ ≤ BStep * (W + 1) ^ 2 := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        exact max_le le_rfl hB1
      · rcases List.mem_cons.1 hD with rfl | hD'
        · exact hCV
        · exact hφerV D hD'
      · have hnotS : ρ u ∉ S₁ := fun h =>
          Finset.disjoint_left.1 pfx1.disjoint (hρU u hu) (hEact_sub (Finset.mem_filter.1 h).1)
        simp only [ρ', fPrime, hnotS, ↓reduceIte]
        exact hgM.1.1 (hρU u hu)
      · have himg : (P.toDQBFPrefix.deps x).image ρ' = (P.toDQBFPrefix.deps x).image ρ :=
          Finset.image_congr fun u hu => by
            have hnotS : ρ u ∉ S₁ := fun h =>
              Finset.disjoint_left.1 pfx1.disjoint (hρU u (P.toDQBFPrefix.deps_subset x hu))
                (hEact_sub (Finset.mem_filter.1 h).1)
            simp [ρ', fPrime, hnotS]
        by_cases hxS : ρ x ∈ S₁
        · simp only [ρ', fPrime, hxS, ↓reduceIte, himg]
          exact ⟨(hprime_var (ρ x) hxS).2.1, (hprime_var (ρ x) hxS).2.2.trans (hρE x hx).2⟩
        · simp only [ρ', fPrime, hxS, ↓reduceIte, himg]
          exact ⟨hgM.1.2.1 (hρE x hx).1, (hgM.1.2.2 _ (hρE x hx).1).trans (hρE x hx).2⟩
      · by_cases hvS : ρ v ∈ S₁ <;> by_cases hwS : ρ w ∈ S₁
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact hρInj v hv w hw (hprime_inj _ hvS _ hwS hEq)
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact absurd (hEq ▸ hρ_all w hw) (hprime_var _ hvS).1
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact absurd (hEq.symm ▸ hρ_all v hv) (hprime_var _ hwS).1
        · simp only [ρ', fPrime, hvS, hwS, ↓reduceIte] at hEq
          exact hρInj v hv w hw hEq
      · rcases List.mem_cons.1 hD with rfl | hD'
        · rw [← hsubst_comp]; exact hC_prime
        · rw [← hsubst_comp]
          exact hφ_prime _ (List.mem_map.2 ⟨D, hD', rfl⟩)
    | @del P φ t C _ hCφ ih =>
      obtain ⟨pfx1, L₁, ρ, hg, hφV, hρU, hρE, hρInj, hφL⟩ := ih
      refine ⟨pfx1, L₁, ρ, hg.mono (by rw [Nat.add_mul, Nat.one_mul]; omega) le_rfl,
        fun D hD => hφV D (List.mem_of_mem_erase hD), hρU, hρE, hρInj,
        fun D hD => hφL D (List.mem_of_mem_erase hD)⟩
    | @extendPrefix P P' φ t _ hsub _ hW ih =>
      obtain ⟨pfx1, L₁, ρ, hg, hφV, hρU, hρE, hρInj, hφL⟩ := ih
      have hL₁v := (hg₀.trans hg).varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      obtain ⟨pfx2, L₂, ρ', hgE, hφV', hρU', hρE', hρInj', hφL'⟩ :=
        hExt hφ₀_vars hL₁v (hg₀.trans hg).1 hsub hW hφV hρU hρE hρInj hφL
      refine ⟨pfx2, L₂, ρ', (hg.trans hgE).mono ?_ ?_, hφV', hρU', hρE', hρInj', hφL'⟩
      · have hst : kExt * (W + 1) ^ 2 ≤ kStep * (W + 1) ^ 4 := by
          calc _ ≤ kExt * (W + 1) ^ 4 := Nat.mul_le_mul_left _ (hW3.trans hW4)
            _ ≤ kStep * (W + 1) ^ 4 := Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · have hB1 : BExt * (W + 1) ≤ BStep * (W + 1) ^ 2 := by
          calc _ ≤ BStep * (W + 1) := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
            _ ≤ BStep * (W + 1) ^ 2 := Nat.mul_le_mul_left _ hW2
        exact max_le le_rfl hB1
  obtain ⟨pfx1, L₁, ρ, hg_sim, _, _, _, _, hφL₁⟩ := hsim hproof
  have hbot : .falsum ∈ L₁ := by
    have h1 := hφL₁ [] hnil
    simpa only [substClauseVars_nil, clauseToProp_nil] using h1
  have hφ₀_len : φ₀.length ≤ W := (length_le_cnfSize φ₀).trans (by omega)
  have hmono : IndExtGrows pfx0 φ₀P pfx0 [] pfx1 L₁
      (kStep * (s + 1) * (W + 1) ^ 4) (BStep * (W + 1) ^ 2) := by
    refine (hg₀.trans hg_sim).mono ?_ ?_
    · have h1 : φ₀.length ≤ kStep * (W + 1) ^ 4 := by
        calc φ₀.length ≤ W + 1 := by omega
          _ ≤ (W + 1) ^ 4 := hW2.trans (hW3.trans hW4)
          _ ≤ kStep * (W + 1) ^ 4 := Nat.le_mul_of_pos_left _ (by dsimp only [kStep]; omega)
      have hEq : kStep * (s + 1) * (W + 1) ^ 4 =
          s * (kStep * (W + 1) ^ 4) + kStep * (W + 1) ^ 4 := by ring
      omega
    · have h1 : 4 * (W + 1) ≤ BStep * (W + 1) ^ 2 := by
        calc 4 * (W + 1) ≤ BStep * (W + 1) := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
          _ ≤ BStep * (W + 1) ^ 2 := Nat.mul_le_mul_left _ hW2
      exact max_le h1 le_rfl
  obtain ⟨s', hs', hpr, hsz⟩ := hmono.toProof
  exact ⟨pfx1, L₁, s', hs', hpr, hbot, hsz⟩

/-- **Corollary 7 (`mainlncs.tex:2107`)**: `IndExtFrege + ∀red` p-simulates QRAT for **both**
false QBFs (Corollary 3) and true QBFs (`indExtFrege_psim_qrat_true`, via Sequent Calculus `G` and
Theorem 4). -/
theorem indExtFrege_psim_qrat_both :
    (∃ k B : ℕ, ∀ {P₀ P : PrenexPrefix ℕ} {φ₀ φ : CNF ℕ} {s W : ℕ},
      (∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ P₀.toDQBFPrefix.allVars) →
      QRATFalseProofBounded P₀ φ₀ W P φ s →
      [] ∈ φ →
      ∃ pfx' L' s',
        s' ≤ k * (s + 1) * (W + 1) ^ 4 ∧
        IndExtFregeProof P₀.toDQBFPrefix (φ₀.map clauseToProp) pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ A ∈ L', propSize A ≤ B * (W + 1) ^ 2) ∧
    (∃ k B : ℕ, ∀ {P₀ P : PrenexPrefix ℕ} {φ₀ φ : CNF ℕ} {s W : ℕ},
      (∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ P₀.toDQBFPrefix.allVars) →
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      φ = [] →
      ∃ pfx' L' s',
        s' ≤ k * ((s + 1) * (W + 1) ^ 6) ^ 6 ∧
        IndExtFregeProof (dualPrenex P₀).toDQBFPrefix
          [Proposition.neg (propConj (φ₀.map clauseToProp))] pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ A ∈ L', propSize A ≤ B * ((s + 1) * (W + 1) ^ 6) ^ 2) :=
  ⟨indExtFrege_psim_qrat_false, indExtFrege_psim_qrat_true⟩

end Papers.arxiv_2505_20069
