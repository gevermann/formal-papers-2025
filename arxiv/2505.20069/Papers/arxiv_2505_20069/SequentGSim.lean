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

public import Papers.arxiv_2505_20069.SequentGAIntro
public import Papers.arxiv_2505_20069.SequentGEIntro
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollary 6 (`cor:gsim`, `mainlncs.tex:2015`): DAG P-Simulation of Sequent Calculus `G`

This module combines Lemma 9 (`lem_LK`), Lemma 11 (`lem_Aintro_allR`, `lem_Aintro_exL`), and
Lemma 12 (`lem_Eintro_exR`, `lem_Eintro_allL`) to prove **Corollary 6** (`cor_gsim`,
`mainlncs.tex:2015`): any **G** derivation `π` is p-simulated into its Definition 8 clausal
encodings in `O((gProofSize π)^3)` steps and `O(gProofSize π)` max formula size.

## Main results

- `Papers.arxiv_2505_20069.cor_gsim`: **Corollary 6 (`mainlncs.tex:2015`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 5. Corollary 6 (`cor:gsim`, `mainlncs.tex:2015`): DAG Simulation of `G` -/

private theorem sequentClause_congr {enc enc' : QBF ℕ → ℕ} {s : GSequent ℕ}
    (h1 : ∀ F ∈ s.1, enc' F = enc F) (h2 : ∀ F ∈ s.2, enc' F = enc F) :
    sequentClause enc' s = sequentClause enc s := by
  simp only [sequentClause_eq_append]
  congr 1
  · exact List.map_congr_left fun F hF => by rw [h1 F hF]
  · exact List.map_congr_left fun F hF => by rw [h2 F hF]

/-- **Corollary 6 (`cor:gsim`, `mainlncs.tex:2015`)**: for any **G** derivation `π` all of whose
free and bound variables are universal in `pfx1`,
  `IndExtFrege + ∀red` builds a subformula-consistent
Definition 8 encoding `enc` and derives the clausal encoding `sequentClause enc s` of every sequent
`s ∈ π` in `O((gProofSize π)^3)` steps and `O(gProofSize π)` max formula size. -/
theorem cor_gsim :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {π : List (GSequent ℕ)},
      VarsInPrefix pfx0 φ → VarsInPrefix pfx1 L₁ → pfx0.Extends pfx1 →
      GProof π →
      (∀ s ∈ π, (∀ F ∈ s.1, F.freeVars ⊆ pfx1.univVars ∧ qbfBoundVars F ⊆ pfx1.univVars) ∧
        (∀ F ∈ s.2, F.freeVars ⊆ pfx1.univVars ∧ qbfBoundVars F ⊆ pfx1.univVars)) →
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (enc : QBF ℕ → ℕ) (S : Finset (QBF ℕ)),
        IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (k * (gProofSize π) ^ 3) (B * gProofSize π) ∧
        QBFEncTable pfx2 L₂ enc S ∧
        (∀ s ∈ π, (∀ F ∈ s.1, F ∈ S) ∧ (∀ F ∈ s.2, F ∈ S) ∧
          clauseToProp (sequentClause enc s) ∈ L₂) := by
  obtain ⟨kLK, BLK, hLK⟩ := lem_LK
  obtain ⟨kAR, BAR, hAR⟩ := lem_Aintro_allR
  obtain ⟨kEL, BEL, hEL⟩ := lem_Aintro_exL
  obtain ⟨kER, BER, hER⟩ := lem_Eintro_exR
  obtain ⟨kAL, BAL, hAL⟩ := lem_Eintro_allL
  let kStep := 32 * (kLK + kAR + kEL + kER + kAL + 16)
  let BStep := 32 * (BLK + BAR + BEL + BER + BAL + 48)
  refine ⟨kStep, BStep, fun {pfx0 pfx1 φ L₁ π} hφ hL₁ hext0 hproof hvars => ?_⟩
  set N := gProofSize π
  have hN1 : 1 ≤ N := by simp [N, gProofSize_eq_sum]
  have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have hN3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right (N ^ 2) hN1
  suffices ∀ {π' : List (GSequent ℕ)}, GProof π' →
      (∀ s ∈ π', gSequentSize s ≤ N) →
      (∀ s ∈ π', (∀ F ∈ s.1, F.freeVars ⊆ pfx1.univVars ∧ qbfBoundVars F ⊆ pfx1.univVars) ∧
        (∀ F ∈ s.2, F.freeVars ⊆ pfx1.univVars ∧ qbfBoundVars F ⊆ pfx1.univVars)) →
      ∃ (pfx2 : DQBFPrefix ℕ) (L₂ : List (Proposition ℕ)) (enc : QBF ℕ → ℕ) (S : Finset (QBF ℕ)),
        IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₂ (π'.length * (kStep * N ^ 2)) (BStep * N) ∧
        QBFEncTable pfx2 L₂ enc S ∧
        (∀ s ∈ π', (∀ F ∈ s.1, F ∈ S) ∧ (∀ F ∈ s.2, F ∈ S) ∧
          clauseToProp (sequentClause enc s) ∈ L₂) by
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ :=
      this hproof (fun s hs => gSequentSize_le_gProofSize hs) hvars
    have hlen : π.length ≤ N := by
      have : ∀ xs : List (GSequent ℕ), xs.length ≤ (xs.map gSequentSize).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons s rs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, gSequentSize_eq_sum]; omega
      exact (this π).trans (by simp [N, gProofSize_eq_sum])
    refine ⟨pfx2, L₂, enc, S, hg.mono ?_ le_rfl, ht, hmem⟩
    calc π.length * (kStep * N ^ 2)
        ≤ N * (kStep * N ^ 2) := Nat.mul_le_mul_right _ hlen
      _ = kStep * N ^ 3 := by ring
  intro π' hpr
  induction hpr with
  | nil =>
    intro _ _
    exact ⟨pfx1, L₁, fun _ => 0, ∅, IndExtGrows.refl.mono (by simp) (by omega),
      QBFEncTable.empty pfx1 L₁, fun _ h => absurd h List.not_mem_nil⟩
  | @id π' A _ ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    have hA_v := (hv ([A], [A]) List.mem_cons_self).1 A List.mem_cons_self
    have hA_sz : A.size ≤ N := by
      have := hsz ([A], [A]) List.mem_cons_self
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at this; omega
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAS', heqS, ht'⟩ :=
      encodeQBFMemo A hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hA_v.1.trans hg.1.1).trans Finset.subset_union_left) (hA_v.2.trans hg.1.1)
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ := L₃) enc').1 A
      (ht'.enc_ok A hAS').var_in_allVars
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 : 3 * A.size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hA_sz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK ≤ kLK * N ^ 2 := Nat.le_mul_of_pos_right _ (hN1.trans hN2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1)))
        ((by dsimp only [BStep]; omega : BLK ≤ BStep).trans (Nat.le_mul_of_pos_right _ hN1))
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rw [List.mem_singleton.1 hF]; exact hAS',
          fun F hF => by rw [List.mem_singleton.1 hF]; exact hAS', hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @botL π' _ ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hBS', heqS, ht'⟩ :=
      encodeQBFMemo .bot hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht (by simp)
        (by simp)
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ := L₃) enc').2.1
      (enc' .bot) (ht'.enc_ok .bot hBS') rfl
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, QBF.size, Nat.add_mul, Nat.one_mul]
      have : 3 + kLK ≤ kStep * N ^ 2 := (by dsimp only [kStep]; omega : _ ≤ kStep).trans
        (Nat.le_mul_of_pos_right _ (hN1.trans hN2))
      omega
    · exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1)))
        ((by dsimp only [BStep]; omega : BLK ≤ BStep).trans (Nat.le_mul_of_pos_right _ hN1))
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rw [List.mem_singleton.1 hF]; exact hBS',
          fun _ hF => absurd hF List.not_mem_nil, hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @topR π' _ ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hTS', heqS, ht'⟩ :=
      encodeQBFMemo .top hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht (by simp)
        (by simp)
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ := L₃) enc').2.2.1
      (enc' .top) (ht'.enc_ok .top hTS') rfl
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, QBF.size, Nat.add_mul, Nat.one_mul]
      have : 3 + kLK ≤ kStep * N ^ 2 := (by dsimp only [kStep]; omega : _ ≤ kStep).trans
        (Nat.le_mul_of_pos_right _ (hN1.trans hN2))
      omega
    · exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1)))
        ((by dsimp only [BStep]; omega : BLK ≤ BStep).trans (Nat.le_mul_of_pos_right _ hN1))
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun _ hF => absurd hF List.not_mem_nil,
          fun F hF => by rw [List.mem_singleton.1 hF]; exact hTS', hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @subL π' Γ Γ' Ψ _ hpm hsub ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, Ψ) hpm
    have hv_cur := hv (Γ', Ψ) List.mem_cons_self
    have hsz_cur := hsz (Γ', Ψ) List.mem_cons_self
    have hsz_p := hsz (Γ, Ψ) (List.mem_cons_of_mem _ hpm)
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hG'S', heqS, ht'⟩ :=
      encodeQBFMemoList Γ' hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        (fun F hF => ((hv_cur.1 F hF).1.trans hg.1.1).trans Finset.subset_union_left)
        (fun F hF => (hv_cur.1 F hF).2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (Γ, Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ := L₃) enc').2.2.2.1
      Γ Γ' Ψ Ψ hcl_p' hsub (fun _ h => h)
      (fun F hF => (ht'.enc_ok F (hG'S' F hF)).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F hF))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hG'sum : (Γ'.map QBF.size).sum ≤ N := by
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have hG'len : Γ'.length + Ψ.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ'; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have hGlen : Γ.length + Ψ.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum] at hsz_p; omega
      have h1 : 3 * (Γ'.map QBF.size).sum ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hG'sum).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ'.length + Ψ.length + Γ.length + Ψ.length + 1) ^ 2 ≤ 9 * kLK * N ^ 2 := by
        calc _ ≤ kLK * (3 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          _ = 9 * kLK * N ^ 2 := by ring
      have h3 : (3 + 9 * kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hG'len : Γ'.length + Ψ.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ'; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have hGlen : Γ.length + Ψ.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum] at hsz_p; omega
      have hBLK : BLK * (Γ'.length + Ψ.length + Γ.length + Ψ.length + 1) ≤ BStep * N := by
        calc _ ≤ BLK * (3 * N) := Nat.mul_le_mul_left _ (by omega)
          _ = (3 * BLK) * N := by ring
          _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨hG'S', fun F hF => hSS' (hP_S F hF), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @subR π' Γ Ψ Ψ' _ hpm hsub ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, Ψ) hpm
    have hv_cur := hv (Γ, Ψ') List.mem_cons_self
    have hsz_cur := hsz (Γ, Ψ') List.mem_cons_self
    have hsz_p := hsz (Γ, Ψ) (List.mem_cons_of_mem _ hpm)
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hP'S', heqS, ht'⟩ :=
      encodeQBFMemoList Ψ' hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        (fun F hF => ((hv_cur.2 F hF).1.trans hg.1.1).trans Finset.subset_union_left)
        (fun F hF => (hv_cur.2 F hF).2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (Γ, Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ := L₃) enc').2.2.2.1
      Γ Γ Ψ Ψ' hcl_p' (fun _ h => h) hsub
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F hF))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hP'S' F hF)).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hP'sum : (Ψ'.map QBF.size).sum ≤ N := by
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have hP'len : Γ.length + Ψ'.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ'
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have hGlen : Γ.length + Ψ.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum] at hsz_p; omega
      have h1 : 3 * (Ψ'.map QBF.size).sum ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hP'sum).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ'.length + Γ.length + Ψ.length + 1) ^ 2 ≤ 9 * kLK * N ^ 2 := by
        calc _ ≤ kLK * (3 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          _ = 9 * kLK * N ^ 2 := by ring
      have h3 : (3 + 9 * kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hP'len : Γ.length + Ψ'.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ'
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have hGlen : Γ.length + Ψ.length ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum] at hsz_p; omega
      have hBLK : BLK * (Γ.length + Ψ'.length + Γ.length + Ψ.length + 1) ≤ BStep * N := by
        calc _ ≤ BLK * (3 * N) := Nat.mul_le_mul_left _ (by omega)
          _ = (3 * BLK) * N := by ring
          _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => hSS' (hG_S F hF), hP'S', hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @negL π' Γ Ψ A _ hpm ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, A :: Ψ) hpm
    have hv_cur := (hv (.not A :: Γ, Ψ) List.mem_cons_self).1 (.not A) List.mem_cons_self
    have hsz_cur := hsz (.not A :: Γ, Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hNA_S', heqS, ht'⟩ :=
      encodeQBFMemo (.not A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (Γ, A :: Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨hA_S', hdef⟩ := ht'.not_ok A hNA_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.1
      Γ Ψ A (enc' (.not A)) (enc' A) hcl_p' (ht'.enc_ok (.not A) hNA_S') rfl rfl hdef
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F hF))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F (List.mem_cons_of_mem _ hF)))).var_in_allVars)
      (ht'.enc_ok A hA_S').var_in_allVars
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hNAsz : (QBF.not A).size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.not A).size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hNAsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Ψ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                              · exact hNA_S'
                              · exact hSS' (hG_S F hF'),
          fun F hF => hSS' (hP_S F (List.mem_cons_of_mem _ hF)), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @negR π' Γ Ψ A _ hpm ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (A :: Γ, Ψ) hpm
    have hv_cur := (hv (Γ, .not A :: Ψ) List.mem_cons_self).2 (.not A) List.mem_cons_self
    have hsz_cur := hsz (Γ, .not A :: Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hNA_S', heqS, ht'⟩ :=
      encodeQBFMemo (.not A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (A :: Γ, Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨hA_S', hdef⟩ := ht'.not_ok A hNA_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.1
      Γ Ψ A (enc' (.not A)) (enc' A) hcl_p' (ht'.enc_ok (.not A) hNA_S') rfl rfl hdef
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F (List.mem_cons_of_mem _ hF)))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F hF))).var_in_allVars)
      (ht'.enc_ok A hA_S').var_in_allVars
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hNAsz : (QBF.not A).size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.not A).size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hNAsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Ψ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => hSS' (hG_S F (List.mem_cons_of_mem _ hF)),
          fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                         · exact hNA_S'
                         · exact hSS' (hP_S F hF'), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @andL1 π' Γ Ψ A B' _ hpm ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (A :: Γ, Ψ) hpm
    have hv_cur := (hv (.and B' A :: Γ, Ψ) List.mem_cons_self).1 (.and B' A) List.mem_cons_self
    have hsz_cur := hsz (.and B' A :: Γ, Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAB_S', heqS, ht'⟩ :=
      encodeQBFMemo (.and B' A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (A :: Γ, Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨hB_S', hA_S', hdef⟩ := ht'.and_ok B' A hAB_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.2.1
      Γ Ψ A B' (enc' (.and B' A)) (enc' A) (enc' B') hcl_p' rfl rfl rfl hdef
      (ht'.enc_ok _ hAB_S').var_in_allVars (ht'.enc_ok _ hB_S').var_in_allVars
      (ht'.enc_ok _ hA_S').var_in_allVars
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F (List.mem_cons_of_mem _ hF)))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F hF))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hABsz : (QBF.and B' A).size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.and B' A).size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hABsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Ψ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                              · exact hAB_S'
                              · exact hSS' (hG_S F (List.mem_cons_of_mem _ hF')),
          fun F hF => hSS' (hP_S F hF), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @andL2 π' Γ Ψ A B' _ hpm ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (A :: Γ, Ψ) hpm
    have hv_cur := (hv (.and A B' :: Γ, Ψ) List.mem_cons_self).1 (.and A B') List.mem_cons_self
    have hsz_cur := hsz (.and A B' :: Γ, Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAB_S', heqS, ht'⟩ :=
      encodeQBFMemo (.and A B') hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (A :: Γ, Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨hA_S', hB_S', hdef⟩ := ht'.and_ok A B' hAB_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.2.2.1
      Γ Ψ A B' (enc' (.and A B')) (enc' A) (enc' B') hcl_p' rfl rfl rfl hdef
      (ht'.enc_ok _ hAB_S').var_in_allVars (ht'.enc_ok _ hA_S').var_in_allVars
      (ht'.enc_ok _ hB_S').var_in_allVars
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F (List.mem_cons_of_mem _ hF)))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F hF))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hABsz : (QBF.and A B').size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.and A B').size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hABsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Ψ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                              · exact hAB_S'
                              · exact hSS' (hG_S F (List.mem_cons_of_mem _ hF')),
          fun F hF => hSS' (hP_S F hF), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @andR π' Γ Λ Ψ Δ A B' _ hpm1 hpm2 ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl1⟩ := hmem (Γ, A :: Ψ) hpm1
    obtain ⟨hL_S, hD_S, hcl2⟩ := hmem (Λ, B' :: Δ) hpm2
    have hv_cur := (hv (Γ ++ Λ,
      .and A B' :: (Ψ ++ Δ)) List.mem_cons_self).2 (.and A B') List.mem_cons_self
    have hsz_cur := hsz (Γ ++ Λ, .and A B' :: (Ψ ++ Δ)) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAB_S', heqS, ht'⟩ :=
      encodeQBFMemo (.and A B') hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl1' : clauseToProp (sequentClause enc' (Γ, A :: Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl1
    have hcl2' : clauseToProp (sequentClause enc' (Λ, B' :: Δ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hL_S F hF)) (fun F hF => heqS F (hD_S F hF))]
      exact hgE.subset hcl2
    obtain ⟨hA_S', hB_S', hdef⟩ := ht'.and_ok A B' hAB_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.2.2.2.1
      Γ Λ Ψ Δ A B' (enc' (.and A B')) (enc' A) (enc' B') hcl1' hcl2' rfl rfl rfl hdef
      (ht'.enc_ok _ hAB_S').var_in_allVars (ht'.enc_ok _ hA_S').var_in_allVars
      (ht'.enc_ok _ hB_S').var_in_allVars
      (fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                      · exact (ht'.enc_ok F (hSS' (hG_S F h1))).var_in_allVars
                      · exact (ht'.enc_ok F (hSS' (hL_S F h2))).var_in_allVars)
      (fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                      · exact
                        (ht'.enc_ok F (hSS' (hP_S F (List.mem_cons_of_mem _ h1)))).var_in_allVars
                      · exact
                        (ht'.enc_ok F (hSS' (hD_S F (List.mem_cons_of_mem _ h2)))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hABsz : (QBF.and A B').size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Λ.length + Ψ.length + Δ.length + 1 ≤ N := by
        have h1 := list_length_le_qbfSize_sum (Γ ++ Λ); have h2 :=
          list_length_le_qbfSize_sum (Ψ ++ Δ)
        simp only [List.length_append] at h1 h2
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.and A B').size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hABsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Λ.length + Ψ.length + Δ.length + 1 ≤ N := by
        have h1 := list_length_le_qbfSize_sum (Γ ++ Λ); have h2 :=
          list_length_le_qbfSize_sum (Ψ ++ Δ)
        simp only [List.length_append] at h1 h2
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                              · exact hSS' (hG_S F h1)
                              · exact hSS' (hL_S F h2),
          fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                         · exact hAB_S'
                         · rcases List.mem_append.1 hF' with h1 | h2
                           · exact hSS' (hP_S F (List.mem_cons_of_mem _ h1))
                           · exact hSS' (hD_S F (List.mem_cons_of_mem _ h2)), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @orR1 π' Γ Ψ A B' _ hpm ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, A :: Ψ) hpm
    have hv_cur := (hv (Γ, .or B' A :: Ψ) List.mem_cons_self).2 (.or B' A) List.mem_cons_self
    have hsz_cur := hsz (Γ, .or B' A :: Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAB_S', heqS, ht'⟩ :=
      encodeQBFMemo (.or B' A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (Γ, A :: Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨hB_S', hA_S', hdef⟩ := ht'.or_ok B' A hAB_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.2.2.2.2.1
      Γ Ψ A B' (enc' (.or B' A)) (enc' A) (enc' B') hcl_p' rfl rfl rfl hdef
      (ht'.enc_ok _ hAB_S').var_in_allVars (ht'.enc_ok _ hB_S').var_in_allVars
      (ht'.enc_ok _ hA_S').var_in_allVars
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F hF))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F (List.mem_cons_of_mem _ hF)))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hABsz : (QBF.or B' A).size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.or B' A).size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hABsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Ψ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => hSS' (hG_S F hF),
          fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                         · exact hAB_S'
                         · exact hSS' (hP_S F (List.mem_cons_of_mem _ hF')), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @orR2 π' Γ Ψ A B' _ hpm ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, A :: Ψ) hpm
    have hv_cur := (hv (Γ, .or A B' :: Ψ) List.mem_cons_self).2 (.or A B') List.mem_cons_self
    have hsz_cur := hsz (Γ, .or A B' :: Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAB_S', heqS, ht'⟩ :=
      encodeQBFMemo (.or A B') hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl_p' : clauseToProp (sequentClause enc' (Γ, A :: Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl_p
    obtain ⟨hA_S', hB_S', hdef⟩ := ht'.or_ok A B' hAB_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.2.2.2.2.2.1
      Γ Ψ A B' (enc' (.or A B')) (enc' A) (enc' B') hcl_p' rfl rfl rfl hdef
      (ht'.enc_ok _ hAB_S').var_in_allVars (ht'.enc_ok _ hA_S').var_in_allVars
      (ht'.enc_ok _ hB_S').var_in_allVars
      (fun F hF => (ht'.enc_ok F (hSS' (hG_S F hF))).var_in_allVars)
      (fun F hF => (ht'.enc_ok F (hSS' (hP_S F (List.mem_cons_of_mem _ hF)))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hABsz : (QBF.or A B').size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.or A B').size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hABsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Ψ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Ψ.length + 1 ≤ N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Ψ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => hSS' (hG_S F hF),
          fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                         · exact hAB_S'
                         · exact hSS' (hP_S F (List.mem_cons_of_mem _ hF')), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @orL π' Γ Λ Ψ Δ A B' _ hpm1 hpm2 ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl1⟩ := hmem (A :: Γ, Ψ) hpm1
    obtain ⟨hL_S, hD_S, hcl2⟩ := hmem (B' :: Λ, Δ) hpm2
    have hv_cur := (hv (.or A B' :: (Γ ++ Λ),
      Ψ ++ Δ) List.mem_cons_self).1 (.or A B') List.mem_cons_self
    have hsz_cur := hsz (.or A B' :: (Γ ++ Λ), Ψ ++ Δ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hAB_S', heqS, ht'⟩ :=
      encodeQBFMemo (.or A B') hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    have hcl1' : clauseToProp (sequentClause enc' (A :: Γ, Ψ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
      exact hgE.subset hcl1
    have hcl2' : clauseToProp (sequentClause enc' (B' :: Λ, Δ)) ∈ L₃ := by
      rw [sequentClause_congr (fun F hF => heqS F (hL_S F hF)) (fun F hF => heqS F (hD_S F hF))]
      exact hgE.subset hcl2
    obtain ⟨hA_S', hB_S', hdef⟩ := ht'.or_ok A B' hAB_S'
    obtain ⟨L₄, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx3) (L₁ :=
      L₃) enc').2.2.2.2.2.2.2.2.2.2.2.1
      Γ Λ Ψ Δ A B' (enc' (.or A B')) (enc' A) (enc' B') hcl1' hcl2' rfl rfl rfl hdef
      (ht'.enc_ok _ hAB_S').var_in_allVars (ht'.enc_ok _ hA_S').var_in_allVars
      (ht'.enc_ok _ hB_S').var_in_allVars
      (fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                      · exact
                        (ht'.enc_ok F (hSS' (hG_S F (List.mem_cons_of_mem _ h1)))).var_in_allVars
                      · exact
                        (ht'.enc_ok F (hSS' (hL_S F (List.mem_cons_of_mem _ h2)))).var_in_allVars)
      (fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                      · exact (ht'.enc_ok F (hSS' (hP_S F h1))).var_in_allVars
                      · exact (ht'.enc_ok F (hSS' (hD_S F h2))).var_in_allVars)
    refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
      ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hABsz : (QBF.or A B').size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Λ.length + Ψ.length + Δ.length + 1 ≤ N := by
        have h1 := list_length_le_qbfSize_sum (Γ ++ Λ); have h2 :=
          list_length_le_qbfSize_sum (Ψ ++ Δ)
        simp only [List.length_append] at h1 h2
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have h1 : 3 * (QBF.or A B').size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hABsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : kLK * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2 ≤ kLK * N ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
      have h3 : (3 + kLK) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      rw [Nat.add_mul] at h3; omega
    · have hlen : Γ.length + Λ.length + Ψ.length + Δ.length + 1 ≤ N := by
        have h1 := list_length_le_qbfSize_sum (Γ ++ Λ); have h2 :=
          list_length_le_qbfSize_sum (Ψ ++ Δ)
        simp only [List.length_append] at h1 h2
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hBLK : BLK * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ≤ BStep * N :=
        (Nat.mul_le_mul_left _ hlen).trans (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega))
      exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1))) hBLK
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                              · exact hAB_S'
                              · rcases List.mem_append.1 hF' with h1 | h2
                                · exact hSS' (hG_S F (List.mem_cons_of_mem _ h1))
                                · exact hSS' (hL_S F (List.mem_cons_of_mem _ h2)),
          fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                         · exact hSS' (hP_S F h1)
                         · exact hSS' (hD_S F h2), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
        rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
        exact (hgE.trans hgStep).subset h3
  | @cut π' Γ Λ Ψ Δ A _ hpm1 hpm2 ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl1⟩ := hmem (Γ, A :: Ψ) hpm1
    obtain ⟨hL_S, hD_S, hcl2⟩ := hmem (A :: Λ, Δ) hpm2
    have hsz_cur := hsz (Γ ++ Λ, Ψ ++ Δ) List.mem_cons_self
    obtain ⟨L₃, hgStep, hcl⟩ := (hLK (pfx0 := pfx0) (φ := φ) (pfx1 := pfx2) (L₁ :=
      L₂) enc).2.2.2.2.2.2.2.2.2.2.2.2
      Γ Λ Ψ Δ A hcl1 hcl2 (ht.enc_ok A (hP_S A List.mem_cons_self)).var_in_allVars
      (fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                      · exact (ht.enc_ok F (hG_S F h1)).var_in_allVars
                      · exact (ht.enc_ok F (hL_S F (List.mem_cons_of_mem _ h2))).var_in_allVars)
      (fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                      · exact (ht.enc_ok F (hP_S F (List.mem_cons_of_mem _ h1))).var_in_allVars
                      · exact (ht.enc_ok F (hD_S F h2)).var_in_allVars)
    refine ⟨pfx2, L₃, enc, S, (hg.trans hgStep).mono ?_ ?_,
      ht.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hlen : Γ.length + Λ.length + Ψ.length + Δ.length + 1 ≤ N := by
        have h1 := list_length_le_qbfSize_sum (Γ ++ Λ); have h2 :=
          list_length_le_qbfSize_sum (Ψ ++ Δ)
        simp only [List.length_append] at h1 h2
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      have h2 : kLK * (Γ.length + Λ.length + Ψ.length + Δ.length + 1) ^ 2 ≤ kStep * N ^ 2 :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)).trans
          (Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega))
      omega
    · have hlen : Γ.length + Λ.length + Ψ.length + Δ.length + 1 ≤ N := by
        have h1 := list_length_le_qbfSize_sum (Γ ++ Λ); have h2 :=
          list_length_le_qbfSize_sum (Ψ ++ Δ)
        simp only [List.length_append] at h1 h2
        simp only [gSequentSize_eq_sum] at hsz_cur; omega
      exact max_le le_rfl ((Nat.mul_le_mul_left _ hlen).trans
        (Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)))
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                              · exact hG_S F h1
                              · exact hL_S F (List.mem_cons_of_mem _ h2),
          fun F hF => by rcases List.mem_append.1 hF with h1 | h2
                         · exact hP_S F (List.mem_cons_of_mem _ h1)
                         · exact hD_S F h2, hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        exact ⟨h1, h2, hgStep.subset h3⟩
  | @allL π' Γ Ψ x B_f A _ hpm hdisj hxB ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (qbfSubst x B_f A :: Γ, Ψ) hpm
    have hv_cur := (hv (.all x A :: Γ, Ψ) List.mem_cons_self).1 (.all x A) List.mem_cons_self
    have hv_p := (hv (qbfSubst x B_f A :: Γ, Ψ) (List.mem_cons_of_mem _ hpm)).1 _ List.mem_cons_self
    have hsz_cur := hsz (.all x A :: Γ, Ψ) List.mem_cons_self
    have hsz_p := hsz (qbfSubst x B_f A :: Γ, Ψ) (List.mem_cons_of_mem _ hpm)
    -- Replace `B_f` with `.bot` when `x ∉ A.freeVars` so `B'.size ≤ N` and `B'.freeVars ⊆
    -- pfx1.univVars`.
    let B' : QBF ℕ := if x ∈ A.freeVars then B_f else .bot
    have hsubst_eq : qbfSubst x B' A = qbfSubst x B_f A := by
      dsimp only [B']; split_ifs with h
      · rfl
      · rw [qbfSubst_of_notMem_freeVars h, qbfSubst_of_notMem_freeVars h]
    have hB'disj : Disjoint B'.freeVars (qbfBoundVars A) := by
      dsimp only [B']; split_ifs
      · exact hdisj
      · simp
    have hB'U : B'.freeVars ⊆ pfx1.univVars := by
      dsimp only [B']; split_ifs with h
      · exact (qbfFreeVars_le_subst_of_mem_freeVars h hdisj).trans hv_p.1
      · simp
    have hB'B : qbfBoundVars B' ⊆ pfx1.univVars := by
      dsimp only [B']; split_ifs with h
      · intro w hw
        have hsub : ∀ A' : QBF ℕ, x ∈ A'.freeVars →
            qbfBoundVars B_f ⊆ qbfBoundVars (qbfSubst x B_f A') := by
          intro A'
          induction A' with
          | var v =>
            intro h'
            have : v = x := (Finset.mem_singleton.1 (by simpa [QBF.freeVars_var] using h')).symm
            subst this; simp
          | top | bot => intro h'; simp at h'
          | not A' ihA => intro h'; simpa using ihA (by simpa using h')
          | and A₁ A₂ ih1 ih2 =>
            intro h'
            simp only [QBF.freeVars_and, Finset.mem_union] at h'
            simp only [qbfSubst_and, qbfBoundVars_and]
            rcases h' with h1 | h2
            · exact (ih1 h1).trans Finset.subset_union_left
            · exact (ih2 h2).trans Finset.subset_union_right
          | or A₁ A₂ ih1 ih2 =>
            intro h'
            simp only [QBF.freeVars_or, Finset.mem_union] at h'
            simp only [qbfSubst_or, qbfBoundVars_or]
            rcases h' with h1 | h2
            · exact (ih1 h1).trans Finset.subset_union_left
            · exact (ih2 h2).trans Finset.subset_union_right
          | ex y A' ihA =>
            intro h'
            simp only [QBF.freeVars_ex, Finset.mem_erase] at h'
            have hyx : y ≠ x := Ne.symm h'.1
            simp only [qbfSubst_ex, hyx, ↓reduceIte, qbfBoundVars_ex]
            exact (ihA h'.2).trans (Finset.subset_insert _ _)
          | all y A' ihA =>
            intro h'
            simp only [QBF.freeVars_all, Finset.mem_erase] at h'
            have hyx : y ≠ x := Ne.symm h'.1
            simp only [qbfSubst_all, hyx, ↓reduceIte, qbfBoundVars_all]
            exact (ihA h'.2).trans (Finset.subset_insert _ _)
        exact hv_p.2 (hsub A h hw)
      · simp
    have hB'sz : B'.size ≤ N := by
      dsimp only [B']; split_ifs with h
      · have h1 := qbfSize_le_subst_of_mem_freeVars (B := B_f) h
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_p; omega
      · simpa [QBF.size] using hN1
    obtain ⟨pfx3, L₃, enc', S', hgE1, _, hSS', hAllS', heqS1, ht'⟩ :=
      encodeQBFMemo (.all x A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    obtain ⟨pfx4, L₄, enc'', S'', hgE2, _, hS'S'', hB'S'', heqS2, ht''⟩ :=
      encodeQBFMemo B' hφ ((hg.trans hgE1).varsInPrefix hL₁) (hext0.trans (hg.trans hgE1).1) ht'
        ((hB'U.trans (hg.trans hgE1).1.1).trans Finset.subset_union_left)
        (hB'B.trans (hg.trans hgE1).1.1)
    have heqTot : ∀ G ∈ S, enc'' G = enc G := fun G hG => (heqS2 G (hSS' hG)).trans (heqS1 G hG)
    have hcl_p' : clauseToProp (sequentClause enc'' (qbfSubst x B' A :: Γ, Ψ)) ∈ L₄ := by
      rw [hsubst_eq, sequentClause_congr (fun F hF => heqTot F (hG_S F hF))
        (fun F hF => heqTot F (hP_S F hF))]
      exact (hgE1.trans hgE2).subset hcl_p
    obtain ⟨hAS'', hxU4, ax, anx, haxE, hanxE, hcE, dax, danx, dc, f1, f2, f3⟩ :=
      ht''.all_ok x A (hS'S'' hAllS')
    have hAU4 : A.freeVars ⊆ pfx4.univVars := fun w hw => by
      by_cases hwx : w = x
      · exact hwx ▸ hxU4
      · exact (hg.trans (hgE1.trans hgE2)).1.1
          (hv_cur.1 (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hwx, hw⟩))
    obtain ⟨pfx5, L₅, hgStep, hcl⟩ := hAL hφ ((hg.trans (hgE1.trans hgE2)).varsInPrefix hL₁)
      (hext0.trans (hg.trans (hgE1.trans hgE2)).1) hcl_p' hxU4 hB'disj hxB
      (hB'U.trans (hg.trans (hgE1.trans hgE2)).1.1) hAU4
      (ht''.enc_ok B' hB'S'') (ht''.enc_ok A hAS'')
      (hsubst_eq.symm ▸ ht''.enc_ok _ (hS'S'' (hSS' (hG_S _ List.mem_cons_self)))) rfl
      haxE hanxE hcE rfl dax danx dc f1 f2 f3
      (fun F hF =>
        (ht''.enc_ok F (hS'S'' (hSS' (hG_S F (List.mem_cons_of_mem _ hF))))).var_in_allVars)
      (fun F hF => (ht''.enc_ok F (hS'S'' (hSS' (hP_S F hF)))).var_in_allVars)
    refine ⟨pfx5, L₅, enc'', S'', (((hg.trans hgE1).trans hgE2).trans hgStep).mono ?_ ?_,
      ht''.mono hgStep.1 hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hAllsz : (QBF.all x A).size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + A.size + B'.size + 1 ≤ 3 * N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
      have h1 : 3 * (QBF.all x A).size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hAllsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : 3 * B'.size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hB'sz).trans (Nat.mul_le_mul_left 3 hN2)
      have h3 : kAL * (Γ.length + Ψ.length + A.size + B'.size + 1) ^ 2 ≤ 9 * kAL * N ^ 2 := by
        calc _ ≤ kAL * (3 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
          _ = 9 * kAL * N ^ 2 := by ring
      have h4 : (3 + 3 + 9 * kAL) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      simp only [Nat.add_mul] at h4; omega
    · have hlen : Γ.length + Ψ.length + A.size + B'.size + 1 ≤ 3 * N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
      have hBStep : BAL * (Γ.length + Ψ.length + A.size + B'.size + 1) ≤ BStep * N := by
        calc _ ≤ BAL * (3 * N) := Nat.mul_le_mul_left _ hlen
          _ = (3 * BAL) * N := by ring
          _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
      have h40 : 40 ≤ BStep * N := (by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1)
      exact max_le (max_le (max_le le_rfl h40) h40) hBStep
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                              · exact hS'S'' hAllS'
                              · exact hS'S'' (hSS' (hG_S F (List.mem_cons_of_mem _ hF'))),
          fun F hF => hS'S'' (hSS' (hP_S F hF)), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hS'S'' (hSS' (h1 F hF)), fun F hF => hS'S'' (hSS' (h2 F hF)), ?_⟩
        rw [sequentClause_congr (fun F hF => heqTot F (h1 F hF)) (fun F hF => heqTot F (h2 F hF))]
        exact ((hgE1.trans hgE2).trans hgStep).subset h3
  | @allR π' Γ Ψ x p A _ hpm hpB hxB hΓp hΨp hpAll ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, qbfSubst x (.var p) A :: Ψ) hpm
    have hv_cur := hv (Γ, .all x A :: Ψ) List.mem_cons_self
    have hv_p := hv (Γ, qbfSubst x (.var p) A :: Ψ) (List.mem_cons_of_mem _ hpm)
    have hsz_cur := hsz (Γ, .all x A :: Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, hU3, hSS', hAllS', heqS, ht'⟩ :=
      encodeQBFMemo (.all x A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        (((hv_cur.2 _ List.mem_cons_self).1.trans hg.1.1).trans Finset.subset_union_left)
        ((hv_cur.2 _ List.mem_cons_self).2.trans hg.1.1)
    -- Handle both `p ∈ pfx3.univVars` and `x ∉ A.freeVars` (where `qbfSubst x (.var p) A = A` so
    -- `p` can be replaced by `x`!).
    by_cases hpU3 : p ∈ pfx3.univVars
    · have hcl_p' : clauseToProp (sequentClause enc' (Γ, qbfSubst x (.var p) A :: Ψ)) ∈ L₃ := by
        rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
        exact hgE.subset hcl_p
      obtain ⟨hAS', hxU3, ax, anx, haxE, hanxE, hcE, dax, danx, dc, f1, f2, f3⟩ :=
        ht'.all_ok x A hAllS'
      have hAU3 : A.freeVars ⊆ pfx3.univVars := fun w hw => by
        by_cases hwx : w = x
        · exact hwx ▸ hxU3
        · exact (hg.trans hgE).1.1
            ((hv_cur.2 _ List.mem_cons_self).1
              (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hwx, hw⟩))
      obtain ⟨L₄, hgStep, hcl⟩ := hAR hcl_p' hxU3 hpU3 hpB hxB
        (fun F hF => ⟨hΓp F hF, (hv_cur.1 F hF).1.trans (hg.trans hgE).1.1,
          ht'.enc_ok F (hSS' (hG_S F hF))⟩)
        (fun F hF => ⟨hΨp F hF, (hv_cur.2 F (List.mem_cons_of_mem _ hF)).1.trans (hg.trans hgE).1.1,
          ht'.enc_ok F (hSS' (hP_S F (List.mem_cons_of_mem _ hF)))⟩)
        hpAll hAU3 (ht'.enc_ok A hAS') (ht'.enc_ok _ (hSS' (hP_S _ List.mem_cons_self))) rfl
        haxE hanxE hcE rfl dax danx dc f1 f2 f3
      refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
        ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hAllsz : (QBF.all x A).size ≤ N := by
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
        have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have h1 : 3 * (QBF.all x A).size ≤ 3 * N ^ 2 :=
          (Nat.mul_le_mul_left 3 hAllsz).trans (Nat.mul_le_mul_left 3 hN2)
        have h2 : kAR * (Γ.length + Ψ.length + A.size + 1) ^ 2 ≤ 4 * kAR * N ^ 2 := by
          calc _ ≤ kAR * (2 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
            _ = 4 * kAR * N ^ 2 := by ring
        have h3 : (3 + 4 * kAR) * N ^ 2 ≤ kStep * N ^ 2 :=
          Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul] at h3; omega
      · have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have hBStep : BAR * (Γ.length + Ψ.length + A.size + 1) ≤ BStep * N := by
          calc _ ≤ BAR * (2 * N) := Nat.mul_le_mul_left _ hlen
            _ = (2 * BAR) * N := by ring
            _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
          (Nat.le_mul_of_pos_right _ hN1))) hBStep
      · rcases List.mem_cons.1 hs with rfl | hs'
        · exact ⟨fun F hF => hSS' (hG_S F hF),
            fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                           · exact hAllS'
                           · exact hSS' (hP_S F (List.mem_cons_of_mem _ hF')), hcl⟩
        · obtain ⟨h1, h2, h3⟩ := hmem s hs'
          refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
          rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
          exact (hgE.trans hgStep).subset h3
    · -- `p ∉ pfx3.univVars`: then `x ∉ A.freeVars` (else `p ∈ (qbfSubst x (.var p) A).freeVars ⊆
      -- pfx1.univVars`),
      -- so `qbfSubst x (.var p) A = A = qbfSubst x (.var q) A` for fresh universal `q :=
      -- pfx3.freshVar`!
      have hx_not_A : x ∉ A.freeVars := by
        intro hxA
        have hp_in : p ∈ (qbfSubst x (.var p) A).freeVars :=
          qbfFreeVars_le_subst_of_mem_freeVars hxA (by simp [hpB]) (Finset.mem_singleton_self p)
        exact hpU3 ((hg.trans hgE).1.1 ((hv_p.2 _ List.mem_cons_self).1 hp_in))
      let q := pfx3.freshVar
      have hq_fresh : q ∉ pfx3.allVars := pfx3.freshVar_not_mem
      have hq_not_E : q ∉ pfx3.existVars := fun h => hq_fresh (Finset.mem_union_right _ h)
      let pfx4 := pfx3.addUniv q hq_not_E
      have hgQ : IndExtGrows pfx0 φ pfx3 L₃ pfx4 L₃ 1 0 :=
        IndExtGrows.addWeakenUniv hφ ((hg.trans hgE).varsInPrefix hL₁)
          (hext0.trans (hg.trans hgE).1) hq_fresh
      have hqU4 : q ∈ pfx4.univVars := Finset.mem_insert_self q _
      have hsubst_eq : qbfSubst x (.var q) A = qbfSubst x (.var p) A := by
        rw [qbfSubst_of_notMem_freeVars hx_not_A, qbfSubst_of_notMem_freeVars hx_not_A]
      have hcl_p' : clauseToProp (sequentClause enc' (Γ, qbfSubst x (.var q) A :: Ψ)) ∈ L₃ := by
        rw [hsubst_eq, sequentClause_congr (fun F hF => heqS F (hG_S F hF))
          (fun F hF => heqS F (hP_S F hF))]
        exact hgE.subset hcl_p
      have ht4 := ht'.mono hgQ.1 (fun _ h => h)
      obtain ⟨hAS', hxU4, ax, anx, haxE, hanxE, hcE, dax, danx, dc, f1, f2, f3⟩ :=
        ht4.all_ok x A hAllS'
      have hAU4 : A.freeVars ⊆ pfx4.univVars := fun w hw => by
        by_cases hwx : w = x
        · exact hwx ▸ hxU4
        · exact ((hg.trans hgE).trans hgQ).1.1
            ((hv_cur.2 _ List.mem_cons_self).1
              (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hwx, hw⟩))
      have hqB : q ∉ qbfBoundVars A := fun h =>
        hq_fresh (Finset.mem_union_left _ ((ht'.enc_ok A
          (ht'.all_ok x A hAllS').1).boundVars_subset h))
      have hqAll : q ∉ (QBF.all x A).freeVars := fun h =>
        hq_fresh
          (Finset.mem_union_left _ ((hg.trans hgE).1.1 ((hv_cur.2 _ List.mem_cons_self).1 h)))
      obtain ⟨L₄, hgStep, hcl⟩ := hAR hcl_p' hxU4 hqU4 hqB hxB
        (fun F hF => ⟨fun h => hq_fresh
          (Finset.mem_union_left _ ((hg.trans hgE).1.1 ((hv_cur.1 F hF).1 h))),
          (hv_cur.1 F hF).1.trans ((hg.trans hgE).trans hgQ).1.1,
          ht4.enc_ok F (hSS' (hG_S F hF))⟩)
        (fun F hF => ⟨fun h => hq_fresh (Finset.mem_union_left _ ((hg.trans hgE).1.1
            ((hv_cur.2 F (List.mem_cons_of_mem _ hF)).1 h))),
          (hv_cur.2 F (List.mem_cons_of_mem _ hF)).1.trans ((hg.trans hgE).trans hgQ).1.1,
          ht4.enc_ok F (hSS' (hP_S F (List.mem_cons_of_mem _ hF)))⟩)
        hqAll hAU4 (ht4.enc_ok A hAS')
        (hsubst_eq.symm ▸ ht4.enc_ok _ (hSS' (hP_S _ List.mem_cons_self))) rfl
        haxE hanxE hcE rfl dax danx dc f1 f2 f3
      refine ⟨pfx4, L₄, enc', S', (((hg.trans hgE).trans hgQ).trans hgStep).mono ?_ ?_,
        ht4.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hAllsz : (QBF.all x A).size ≤ N := by
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
        have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have h1 : 3 * (QBF.all x A).size + 1 ≤ 4 * N ^ 2 := by
          have := (Nat.mul_le_mul_left 3 hAllsz).trans (Nat.mul_le_mul_left 3 hN2)
          have := hN1.trans hN2; omega
        have h2 : kAR * (Γ.length + Ψ.length + A.size + 1) ^ 2 ≤ 4 * kAR * N ^ 2 := by
          calc _ ≤ kAR * (2 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
            _ = 4 * kAR * N ^ 2 := by ring
        have h3 : (4 + 4 * kAR) * N ^ 2 ≤ kStep * N ^ 2 :=
          Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul] at h3; omega
      · have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have hBStep : BAR * (Γ.length + Ψ.length + A.size + 1) ≤ BStep * N := by
          calc _ ≤ BAR * (2 * N) := Nat.mul_le_mul_left _ hlen
            _ = (2 * BAR) * N := by ring
            _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        have h40 : 40 ≤ BStep * N := (by dsimp only [BStep]; omega : 40 ≤ BStep).trans
          (Nat.le_mul_of_pos_right _ hN1)
        exact max_le (max_le (max_le le_rfl h40) (by omega)) hBStep
      · rcases List.mem_cons.1 hs with rfl | hs'
        · exact ⟨fun F hF => hSS' (hG_S F hF),
            fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                           · exact hAllS'
                           · exact hSS' (hP_S F (List.mem_cons_of_mem _ hF')), hcl⟩
        · obtain ⟨h1, h2, h3⟩ := hmem s hs'
          refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
          rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
          exact ((hgE.trans hgQ).trans hgStep).subset h3
  | @exL π' Γ Ψ x p A _ hpm hpB hxB hΓp hΨp hpEx ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (qbfSubst x (.var p) A :: Γ, Ψ) hpm
    have hv_cur := hv (.ex x A :: Γ, Ψ) List.mem_cons_self
    have hv_p := hv (qbfSubst x (.var p) A :: Γ, Ψ) (List.mem_cons_of_mem _ hpm)
    have hsz_cur := hsz (.ex x A :: Γ, Ψ) List.mem_cons_self
    obtain ⟨pfx3, L₃, enc', S', hgE, _, hSS', hExS', heqS, ht'⟩ :=
      encodeQBFMemo (.ex x A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        (((hv_cur.1 _ List.mem_cons_self).1.trans hg.1.1).trans Finset.subset_union_left)
        ((hv_cur.1 _ List.mem_cons_self).2.trans hg.1.1)
    by_cases hpU3 : p ∈ pfx3.univVars
    · have hcl_p' : clauseToProp (sequentClause enc' (qbfSubst x (.var p) A :: Γ, Ψ)) ∈ L₃ := by
        rw [sequentClause_congr (fun F hF => heqS F (hG_S F hF)) (fun F hF => heqS F (hP_S F hF))]
        exact hgE.subset hcl_p
      obtain ⟨hAS', hxU3, ax, anx, haxE, hanxE, hcE, dax, danx, dc, f1, f2, f3⟩ :=
        ht'.ex_ok x A hExS'
      have hAU3 : A.freeVars ⊆ pfx3.univVars := fun w hw => by
        by_cases hwx : w = x
        · exact hwx ▸ hxU3
        · exact (hg.trans hgE).1.1
            ((hv_cur.1 _ List.mem_cons_self).1
              (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hwx, hw⟩))
      obtain ⟨L₄, hgStep, hcl⟩ := hEL hcl_p' hxU3 hpU3 hpB hxB
        (fun F hF => ⟨hΓp F hF, (hv_cur.1 F (List.mem_cons_of_mem _ hF)).1.trans (hg.trans hgE).1.1,
          ht'.enc_ok F (hSS' (hG_S F (List.mem_cons_of_mem _ hF)))⟩)
        (fun F hF => ⟨hΨp F hF, (hv_cur.2 F hF).1.trans (hg.trans hgE).1.1,
          ht'.enc_ok F (hSS' (hP_S F hF))⟩)
        hpEx hAU3 (ht'.enc_ok A hAS') (ht'.enc_ok _ (hSS' (hG_S _ List.mem_cons_self))) rfl
        haxE hanxE hcE rfl dax danx dc f1 f2 f3
      refine ⟨pfx3, L₄, enc', S', ((hg.trans hgE).trans hgStep).mono ?_ ?_,
        ht'.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hExsz : (QBF.ex x A).size ≤ N := by
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
        have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have h1 : 3 * (QBF.ex x A).size ≤ 3 * N ^ 2 :=
          (Nat.mul_le_mul_left 3 hExsz).trans (Nat.mul_le_mul_left 3 hN2)
        have h2 : kEL * (Γ.length + Ψ.length + A.size + 1) ^ 2 ≤ 4 * kEL * N ^ 2 := by
          calc _ ≤ kEL * (2 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
            _ = 4 * kEL * N ^ 2 := by ring
        have h3 : (3 + 4 * kEL) * N ^ 2 ≤ kStep * N ^ 2 :=
          Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul] at h3; omega
      · have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have hBStep : BEL * (Γ.length + Ψ.length + A.size + 1) ≤ BStep * N := by
          calc _ ≤ BEL * (2 * N) := Nat.mul_le_mul_left _ hlen
            _ = (2 * BEL) * N := by ring
            _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        exact max_le (max_le le_rfl ((by dsimp only [BStep]; omega : 40 ≤ BStep).trans
          (Nat.le_mul_of_pos_right _ hN1))) hBStep
      · rcases List.mem_cons.1 hs with rfl | hs'
        · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                                · exact hExS'
                                · exact hSS' (hG_S F (List.mem_cons_of_mem _ hF')),
            fun F hF => hSS' (hP_S F hF), hcl⟩
        · obtain ⟨h1, h2, h3⟩ := hmem s hs'
          refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
          rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
          exact (hgE.trans hgStep).subset h3
    · have hx_not_A : x ∉ A.freeVars := by
        intro hxA
        have hp_in : p ∈ (qbfSubst x (.var p) A).freeVars :=
          qbfFreeVars_le_subst_of_mem_freeVars hxA (by simp [hpB]) (Finset.mem_singleton_self p)
        exact hpU3 ((hg.trans hgE).1.1 ((hv_p.1 _ List.mem_cons_self).1 hp_in))
      let q := pfx3.freshVar
      have hq_fresh : q ∉ pfx3.allVars := pfx3.freshVar_not_mem
      have hq_not_E : q ∉ pfx3.existVars := fun h => hq_fresh (Finset.mem_union_right _ h)
      let pfx4 := pfx3.addUniv q hq_not_E
      have hgQ : IndExtGrows pfx0 φ pfx3 L₃ pfx4 L₃ 1 0 :=
        IndExtGrows.addWeakenUniv hφ ((hg.trans hgE).varsInPrefix hL₁)
          (hext0.trans (hg.trans hgE).1) hq_fresh
      have hqU4 : q ∈ pfx4.univVars := Finset.mem_insert_self q _
      have hsubst_eq : qbfSubst x (.var q) A = qbfSubst x (.var p) A := by
        rw [qbfSubst_of_notMem_freeVars hx_not_A, qbfSubst_of_notMem_freeVars hx_not_A]
      have hcl_p' : clauseToProp (sequentClause enc' (qbfSubst x (.var q) A :: Γ, Ψ)) ∈ L₃ := by
        rw [hsubst_eq, sequentClause_congr (fun F hF => heqS F (hG_S F hF))
          (fun F hF => heqS F (hP_S F hF))]
        exact hgE.subset hcl_p
      have ht4 := ht'.mono hgQ.1 (fun _ h => h)
      obtain ⟨hAS', hxU4, ax, anx, haxE, hanxE, hcE, dax, danx, dc, f1, f2, f3⟩ :=
        ht4.ex_ok x A hExS'
      have hAU4 : A.freeVars ⊆ pfx4.univVars := fun w hw => by
        by_cases hwx : w = x
        · exact hwx ▸ hxU4
        · exact ((hg.trans hgE).trans hgQ).1.1
            ((hv_cur.1 _ List.mem_cons_self).1
              (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hwx, hw⟩))
      have hqB : q ∉ qbfBoundVars A := fun h =>
        hq_fresh (Finset.mem_union_left _ ((ht'.enc_ok A
          (ht'.ex_ok x A hExS').1).boundVars_subset h))
      have hqEx : q ∉ (QBF.ex x A).freeVars := fun h =>
        hq_fresh
          (Finset.mem_union_left _ ((hg.trans hgE).1.1 ((hv_cur.1 _ List.mem_cons_self).1 h)))
      obtain ⟨L₄, hgStep, hcl⟩ := hEL hcl_p' hxU4 hqU4 hqB hxB
        (fun F hF => ⟨fun h => hq_fresh (Finset.mem_union_left _ ((hg.trans hgE).1.1
            ((hv_cur.1 F (List.mem_cons_of_mem _ hF)).1 h))),
          (hv_cur.1 F (List.mem_cons_of_mem _ hF)).1.trans ((hg.trans hgE).trans hgQ).1.1,
          ht4.enc_ok F (hSS' (hG_S F (List.mem_cons_of_mem _ hF)))⟩)
        (fun F hF => ⟨fun h => hq_fresh
          (Finset.mem_union_left _ ((hg.trans hgE).1.1 ((hv_cur.2 F hF).1 h))),
          (hv_cur.2 F hF).1.trans ((hg.trans hgE).trans hgQ).1.1,
          ht4.enc_ok F (hSS' (hP_S F hF))⟩)
        hqEx hAU4 (ht4.enc_ok A hAS')
        (hsubst_eq.symm ▸ ht4.enc_ok _ (hSS' (hG_S _ List.mem_cons_self))) rfl
        haxE hanxE hcE rfl dax danx dc f1 f2 f3
      refine ⟨pfx4, L₄, enc', S', (((hg.trans hgE).trans hgQ).trans hgStep).mono ?_ ?_,
        ht4.mono (DQBFPrefix.Extends.refl _) hgStep.subset, fun s hs => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        have hExsz : (QBF.ex x A).size ≤ N := by
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
        have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have h1 : 3 * (QBF.ex x A).size + 1 ≤ 4 * N ^ 2 := by
          have := (Nat.mul_le_mul_left 3 hExsz).trans (Nat.mul_le_mul_left 3 hN2)
          have := hN1.trans hN2; omega
        have h2 : kEL * (Γ.length + Ψ.length + A.size + 1) ^ 2 ≤ 4 * kEL * N ^ 2 := by
          calc _ ≤ kEL * (2 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
            _ = 4 * kEL * N ^ 2 := by ring
        have h3 : (4 + 4 * kEL) * N ^ 2 ≤ kStep * N ^ 2 :=
          Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
        rw [Nat.add_mul] at h3; omega
      · have hlen : Γ.length + Ψ.length + A.size + 1 ≤ 2 * N := by
          have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
          simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
        have hBStep : BEL * (Γ.length + Ψ.length + A.size + 1) ≤ BStep * N := by
          calc _ ≤ BEL * (2 * N) := Nat.mul_le_mul_left _ hlen
            _ = (2 * BEL) * N := by ring
            _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
        have h40 : 40 ≤ BStep * N := (by dsimp only [BStep]; omega : 40 ≤ BStep).trans
          (Nat.le_mul_of_pos_right _ hN1)
        exact max_le (max_le (max_le le_rfl h40) (by omega)) hBStep
      · rcases List.mem_cons.1 hs with rfl | hs'
        · exact ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                                · exact hExS'
                                · exact hSS' (hG_S F (List.mem_cons_of_mem _ hF')),
            fun F hF => hSS' (hP_S F hF), hcl⟩
        · obtain ⟨h1, h2, h3⟩ := hmem s hs'
          refine ⟨fun F hF => hSS' (h1 F hF), fun F hF => hSS' (h2 F hF), ?_⟩
          rw [sequentClause_congr (fun F hF => heqS F (h1 F hF)) (fun F hF => heqS F (h2 F hF))]
          exact ((hgE.trans hgQ).trans hgStep).subset h3
  | @exR π' Γ Ψ x B_f A _ hpm hdisj hxB ih =>
    intro hsz hv
    obtain ⟨pfx2, L₂, enc, S, hg, ht, hmem⟩ := ih (fun s hs => hsz s (List.mem_cons_of_mem _ hs))
      (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    obtain ⟨hG_S, hP_S, hcl_p⟩ := hmem (Γ, qbfSubst x B_f A :: Ψ) hpm
    have hv_cur := (hv (Γ, .ex x A :: Ψ) List.mem_cons_self).2 (.ex x A) List.mem_cons_self
    have hv_p := (hv (Γ, qbfSubst x B_f A :: Ψ) (List.mem_cons_of_mem _ hpm)).2 _ List.mem_cons_self
    have hsz_cur := hsz (Γ, .ex x A :: Ψ) List.mem_cons_self
    have hsz_p := hsz (Γ, qbfSubst x B_f A :: Ψ) (List.mem_cons_of_mem _ hpm)
    let B' : QBF ℕ := if x ∈ A.freeVars then B_f else .bot
    have hsubst_eq : qbfSubst x B' A = qbfSubst x B_f A := by
      dsimp only [B']; split_ifs with h
      · rfl
      · rw [qbfSubst_of_notMem_freeVars h, qbfSubst_of_notMem_freeVars h]
    have hB'disj : Disjoint B'.freeVars (qbfBoundVars A) := by
      dsimp only [B']; split_ifs
      · exact hdisj
      · simp
    have hB'U : B'.freeVars ⊆ pfx1.univVars := by
      dsimp only [B']; split_ifs with h
      · exact (qbfFreeVars_le_subst_of_mem_freeVars h hdisj).trans hv_p.1
      · simp
    have hB'B : qbfBoundVars B' ⊆ pfx1.univVars := by
      dsimp only [B']; split_ifs with h
      · intro w hw
        have hsub : ∀ A' : QBF ℕ, x ∈ A'.freeVars →
            qbfBoundVars B_f ⊆ qbfBoundVars (qbfSubst x B_f A') := by
          intro A'
          induction A' with
          | var v =>
            intro h'
            have : v = x := (Finset.mem_singleton.1 (by simpa [QBF.freeVars_var] using h')).symm
            subst this; simp
          | top | bot => intro h'; simp at h'
          | not A' ihA => intro h'; simpa using ihA (by simpa using h')
          | and A₁ A₂ ih1 ih2 =>
            intro h'
            simp only [QBF.freeVars_and, Finset.mem_union] at h'
            simp only [qbfSubst_and, qbfBoundVars_and]
            rcases h' with h1 | h2
            · exact (ih1 h1).trans Finset.subset_union_left
            · exact (ih2 h2).trans Finset.subset_union_right
          | or A₁ A₂ ih1 ih2 =>
            intro h'
            simp only [QBF.freeVars_or, Finset.mem_union] at h'
            simp only [qbfSubst_or, qbfBoundVars_or]
            rcases h' with h1 | h2
            · exact (ih1 h1).trans Finset.subset_union_left
            · exact (ih2 h2).trans Finset.subset_union_right
          | ex y A' ihA =>
            intro h'
            simp only [QBF.freeVars_ex, Finset.mem_erase] at h'
            have hyx : y ≠ x := Ne.symm h'.1
            simp only [qbfSubst_ex, hyx, ↓reduceIte, qbfBoundVars_ex]
            exact (ihA h'.2).trans (Finset.subset_insert _ _)
          | all y A' ihA =>
            intro h'
            simp only [QBF.freeVars_all, Finset.mem_erase] at h'
            have hyx : y ≠ x := Ne.symm h'.1
            simp only [qbfSubst_all, hyx, ↓reduceIte, qbfBoundVars_all]
            exact (ihA h'.2).trans (Finset.subset_insert _ _)
        exact hv_p.2 (hsub A h hw)
      · simp
    have hB'sz : B'.size ≤ N := by
      dsimp only [B']; split_ifs with h
      · have h1 := qbfSize_le_subst_of_mem_freeVars (B := B_f) h
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_p; omega
      · simpa [QBF.size] using hN1
    obtain ⟨pfx3, L₃, enc', S', hgE1, _, hSS', hExS', heqS1, ht'⟩ :=
      encodeQBFMemo (.ex x A) hφ (hg.varsInPrefix hL₁) (hext0.trans hg.1) ht
        ((hv_cur.1.trans hg.1.1).trans Finset.subset_union_left) (hv_cur.2.trans hg.1.1)
    obtain ⟨pfx4, L₄, enc'', S'', hgE2, _, hS'S'', hB'S'', heqS2, ht''⟩ :=
      encodeQBFMemo B' hφ ((hg.trans hgE1).varsInPrefix hL₁) (hext0.trans (hg.trans hgE1).1) ht'
        ((hB'U.trans (hg.trans hgE1).1.1).trans Finset.subset_union_left)
        (hB'B.trans (hg.trans hgE1).1.1)
    have heqTot : ∀ G ∈ S, enc'' G = enc G := fun G hG => (heqS2 G (hSS' hG)).trans (heqS1 G hG)
    have hcl_p' : clauseToProp (sequentClause enc'' (Γ, qbfSubst x B' A :: Ψ)) ∈ L₄ := by
      rw [hsubst_eq, sequentClause_congr (fun F hF => heqTot F (hG_S F hF))
        (fun F hF => heqTot F (hP_S F hF))]
      exact (hgE1.trans hgE2).subset hcl_p
    obtain ⟨hAS'', hxU4, ax, anx, haxE, hanxE, hcE, dax, danx, dc, f1, f2, f3⟩ :=
      ht''.ex_ok x A (hS'S'' hExS')
    have hAU4 : A.freeVars ⊆ pfx4.univVars := fun w hw => by
      by_cases hwx : w = x
      · exact hwx ▸ hxU4
      · exact (hg.trans (hgE1.trans hgE2)).1.1
          (hv_cur.1 (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hwx, hw⟩))
    obtain ⟨pfx5, L₅, hgStep, hcl⟩ := hER hφ ((hg.trans (hgE1.trans hgE2)).varsInPrefix hL₁)
      (hext0.trans (hg.trans (hgE1.trans hgE2)).1) hcl_p' hxU4 hB'disj hxB
      (hB'U.trans (hg.trans (hgE1.trans hgE2)).1.1) hAU4
      (ht''.enc_ok B' hB'S'') (ht''.enc_ok A hAS'')
      (hsubst_eq.symm ▸ ht''.enc_ok _ (hS'S'' (hSS' (hP_S _ List.mem_cons_self)))) rfl
      haxE hanxE hcE rfl dax danx dc f1 f2 f3
      (fun F hF => (ht''.enc_ok F (hS'S'' (hSS' (hG_S F hF)))).var_in_allVars)
      (fun F hF =>
        (ht''.enc_ok F (hS'S'' (hSS' (hP_S F (List.mem_cons_of_mem _ hF))))).var_in_allVars)
    refine ⟨pfx5, L₅, enc'', S'', (((hg.trans hgE1).trans hgE2).trans hgStep).mono ?_ ?_,
      ht''.mono hgStep.1 hgStep.subset, fun s hs => ?_⟩
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hExsz : (QBF.ex x A).size ≤ N := by
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons] at hsz_cur; omega
      have hlen : Γ.length + Ψ.length + A.size + B'.size + 1 ≤ 3 * N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
      have h1 : 3 * (QBF.ex x A).size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hExsz).trans (Nat.mul_le_mul_left 3 hN2)
      have h2 : 3 * B'.size ≤ 3 * N ^ 2 :=
        (Nat.mul_le_mul_left 3 hB'sz).trans (Nat.mul_le_mul_left 3 hN2)
      have h3 : kER * (Γ.length + Ψ.length + A.size + B'.size + 1) ^ 2 ≤ 9 * kER * N ^ 2 := by
        calc _ ≤ kER * (3 * N) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen 2)
          _ = 9 * kER * N ^ 2 := by ring
      have h4 : (3 + 3 + 9 * kER) * N ^ 2 ≤ kStep * N ^ 2 :=
        Nat.mul_le_mul_right _ (by dsimp only [kStep]; omega)
      simp only [Nat.add_mul] at h4; omega
    · have hlen : Γ.length + Ψ.length + A.size + B'.size + 1 ≤ 3 * N := by
        have := list_length_le_qbfSize_sum Γ; have := list_length_le_qbfSize_sum Ψ
        simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size] at hsz_cur; omega
      have hBStep : BER * (Γ.length + Ψ.length + A.size + B'.size + 1) ≤ BStep * N := by
        calc _ ≤ BER * (3 * N) := Nat.mul_le_mul_left _ hlen
          _ = (3 * BER) * N := by ring
          _ ≤ BStep * N := Nat.mul_le_mul_right _ (by dsimp only [BStep]; omega)
      have h40 : 40 ≤ BStep * N := (by dsimp only [BStep]; omega : 40 ≤ BStep).trans
        (Nat.le_mul_of_pos_right _ hN1)
      exact max_le (max_le (max_le le_rfl h40) h40) hBStep
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact ⟨fun F hF => hS'S'' (hSS' (hG_S F hF)),
          fun F hF => by rcases List.mem_cons.1 hF with rfl | hF'
                         · exact hS'S'' hExS'
                         · exact hS'S'' (hSS' (hP_S F (List.mem_cons_of_mem _ hF'))), hcl⟩
      · obtain ⟨h1, h2, h3⟩ := hmem s hs'
        refine ⟨fun F hF => hS'S'' (hSS' (h1 F hF)), fun F hF => hS'S'' (hSS' (h2 F hF)), ?_⟩
        rw [sequentClause_congr (fun F hF => heqTot F (h1 F hF)) (fun F hF => heqTot F (h2 F hF))]
        exact ((hgE1.trans hgE2).trans hgStep).subset h3


end Papers.arxiv_2505_20069
