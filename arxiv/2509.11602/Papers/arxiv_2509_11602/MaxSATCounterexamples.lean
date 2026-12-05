module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.Factorization
public import Papers.arxiv_2509_11602.MaxSATDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Counterexamples to the Literal Section 4 MAX-SAT Constraints

This module constructs two mutually independent concrete counterexamples (both of length `6`)
showing that the literal Section 4 Partial MAX-SAT formulation `literalICSMaxSAT`
(`main.tex:486-612`) strictly underestimates `ĉ(T)` unless both missing constraints are added:

1. **`T₁ = "aaabaa"` (`literalMaxSAT_counterexample_endBoundary`)**:
   We prove `ĉ("aaabaa") = 6`, while an explicit assignment satisfies all literal constraints
   **and** the repaired depth bound `¬depth_{i,1,n}` with objective `4 + 2 - 1 = 5 < 6`.
   This witnesses the necessity of `q_{i',ℓ'} → p_{i'+ℓ'}` in Eq. (7) (`main.tex:551-558`).
2. **`T₂ = "abcabc"` (`literalMaxSAT_counterexample_depthBound`)**:
   We prove `ĉ("abcabc") = 6`, while an explicit assignment satisfies all literal constraints
   **and** the repaired end-boundary constraint `q_{i',ℓ'} → p_{i'+ℓ'}` with objective
   `3 + 3 - 1 = 5 < 6` (via a cyclic reference with all `depth_{i,ℓ,d} = true`).
   This witnesses the necessity of `¬depth_{i,1,n}` in Eqs. (10)–(14) (`main.tex:581-612`).

## Main results

* `Papers.arxiv_2509_11602.smallestICSSize_aaabaa`: `ĉ("aaabaa") = 6`.
* `Papers.arxiv_2509_11602.literalMaxSAT_counterexample_endBoundary`: counterexample for the
  missing end-boundary implication in Eq. (7).
* `Papers.arxiv_2509_11602.smallestICSSize_abcabc`: `ĉ("abcabc") = 6`.
* `Papers.arxiv_2509_11602.literalMaxSAT_counterexample_depthBound`: counterexample for the
  missing depth upper bound in Eqs. (10)–(14).
-/

public section

namespace Papers.arxiv_2509_11602

open Cslib.Logic.PL

section Helpers

private theorem buildICSMaxSAT_eval_drop_depthBound {α : Type*} [DecidableEq α]
    (pred : List α → ℕ → ℕ → ℕ → ℕ → Bool) (eb : Bool) (T : List α) (σ : ICSVar → Bool)
    (h : (buildICSMaxSAT ⟨pred, eb, true⟩ T).hard.eval σ = true) :
    (buildICSMaxSAT ⟨pred, eb, false⟩ T).hard.eval σ = true := by
  simp only [buildICSMaxSAT_hard, CNF.eval_append, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
    eval_clausesEq10_mono T.length σ h10⟩, h11⟩, h12⟩, h13⟩, h14⟩

private theorem buildICSMaxSAT_eval_drop_endBoundary {α : Type*} [DecidableEq α]
    (pred : List α → ℕ → ℕ → ℕ → ℕ → Bool) (db : Bool) (T : List α) (σ : ICSVar → Bool)
    (h : (buildICSMaxSAT ⟨pred, true, db⟩ T).hard.eval σ = true) :
    (buildICSMaxSAT ⟨pred, false, db⟩ T).hard.eval σ = true := by
  simp only [buildICSMaxSAT_hard, CNF.eval_append, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩,
    eval_clausesEq7_mono pred db T σ h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩

end Helpers

/-! ### Counterexample 1: `T₁ = "aaabaa"` (Missing End-Boundary Implication in Eq. (7)) -/

section CounterexampleEndBoundary

/-- Counterexample string `T₁ = "aaabaa"` demonstrating the missing `q_{i',ℓ'} → p_{i'+ℓ'}`
constraint in Eq. (7) (`main.tex:551-558`). -/
def counterexampleEndBoundaryString : List Char :=
  ['a', 'a', 'a', 'b', 'a', 'a']

private theorem aaabaa_lower {F : List (List Char)}
    (S : ValidReferenceStructure counterexampleEndBoundaryString F) :
    5 ≤ F.length + S.numTypeC := by
  have hfac := (isFactorization_iff counterexampleEndBoundaryString F).mp S.isFac
  have hTlen : counterexampleEndBoundaryString.length = 6 := rfl
  obtain ⟨kb, hkb⟩ :=
    exists_len_one_factor_of_mem S (show 'b' ∈ counterexampleEndBoundaryString by decide)
  have hkb_start : factorStarts F kb.1 = 3 := by
    have hsl := slice_factorStarts_single S.isFac kb.2
    rw [hkb] at hsl
    have hlt : factorStarts F kb.1 < 6 := by
      have h1 := factorStarts_strictMono S.isFac (Nat.lt_succ_self kb.1) (Nat.succ_le_of_lt kb.2)
      have h2 := factorStarts_le_of_le (F := F) (Nat.succ_le_of_lt kb.2)
      rw [factorStarts_eq_length S.isFac le_rfl] at h2
      omega
    have hget : counterexampleEndBoundaryString[factorStarts F kb.1]'(by omega) = 'b' := by
      have h0 : (slice counterexampleEndBoundaryString (factorStarts F kb.1)
          (factorStarts F (kb.1 + 1)))[0]'(by rw [hsl]; decide) = 'b' := by
        simp [hsl]
      rw [getElem_slice] at h0
      simpa using h0
    have huniq : ∀ p (hp : p < 6), counterexampleEndBoundaryString[p]'hp = 'b' → p = 3 := by
      intro p hp h
      interval_cases p <;> simp [counterexampleEndBoundaryString] at h
      rfl
    exact huniq _ hlt hget
  have hkb_end : factorStarts F (kb.1 + 1) = 4 := by
    rw [factorStarts_succ kb.2, hkb_start, hkb]; rfl
  have hkb_ge2 : 2 ≤ kb.1 := by
    by_contra hlt; push Not at hlt
    have hne0 : kb.1 ≠ 0 := by
      intro h0; rw [h0, factorStarts_zero] at hkb_start; omega
    have hkb1 : kb.1 = 1 := by omega
    have hF0_len : F[0]'(by omega) = ['a', 'a', 'a'] := by
      have hsl := slice_factorStarts_single S.isFac (show 0 < F.length by omega)
      rw [factorStarts_zero, show (0 + 1 : ℕ) = kb.1 by omega, hkb_start] at hsl
      rw [← hsl]; rfl
    have hv := S.ref_valid ⟨0, by omega⟩ (by rw [hF0_len]; decide)
    cases hr : S.ref ⟨0, by omega⟩ with
    | typeA i j => rw [hr] at hv; dsimp only at hv; omega
    | typeB i r => rw [hr] at hv; dsimp only at hv; omega
    | typeC i j off =>
      rw [hr] at hv; dsimp only at hv
      have hi1 : 1 ≤ i := by omega
      have hsi : 3 ≤ factorStarts F i := by
        rw [← hkb_start, hkb1]; exact factorStarts_le_of_le hi1
      have hsj : factorStarts F (j + 1) ≤ 6 := by
        rw [← hTlen, ← factorStarts_eq_length S.isFac le_rfl]
        exact factorStarts_le_of_le (Nat.succ_le_of_lt hv.2.1)
      have hsub := hv.2.2.2.2
      rw [slice_slice hv.2.2.2.1, hF0_len] at hsub
      have hoff : factorStarts F i + off + 3 ≤ 6 := by
        have h1 := hv.2.2.2.1
        rw [hF0_len] at h1
        have hle := factorStarts_le_of_le (F := F) (show i ≤ j + 1 by omega)
        dsimp only [List.length] at h1; omega
      have hp : factorStarts F i + off = 3 := by omega
      have h3 : slice counterexampleEndBoundaryString 3 6 = ['a', 'a', 'a'] := by
        have h' : slice counterexampleEndBoundaryString (factorStarts F i + off)
            (factorStarts F i + (off + 3)) = ['a', 'a', 'a'] := by
          simpa using hsub.symm
        rw [show factorStarts F i + (off + 3) = factorStarts F i + off + 3 by omega, hp] at h'
        exact h'
      have hbad : slice counterexampleEndBoundaryString 3 6 ≠ ['a', 'a', 'a'] := by decide
      exact hbad h3
  have hkb_lt : kb.1 + 1 < F.length := by
    by_contra hge; push Not at hge
    have heq : kb.1 + 1 = F.length := by omega
    rw [heq, factorStarts_eq_length S.isFac le_rfl] at hkb_end
    omega
  by_contra hlt5; push Not at hlt5
  have hFlen : F.length = 4 := by omega
  have hkb2 : kb.1 = 2 := by omega
  have hnumC : S.numTypeC = 0 := by omega
  have hnotC : ∀ k : Fin F.length, 1 < F[k.1].length → (S.ref k).isTypeC = false := by
    intro k hk
    by_contra hne
    have hct : (S.ref k).isTypeC = true := by cases h : (S.ref k).isTypeC <;> simp_all
    have hmem : k ∈ Finset.univ.filter (fun t : Fin F.length =>
        decide (1 < F[t.1].length) && (S.ref t).isTypeC) := by
      simp [hk, hct]
    have hpos : 0 < S.numTypeC := by
      rw [ValidReferenceStructure.numTypeC_eq_card]; exact Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  have hfs2 : factorStarts F 2 = 3 := by rw [← hkb2]; exact hkb_start
  have hfs3 : factorStarts F 3 = 4 := by rw [show (3 : ℕ) = kb.1 + 1 by omega]; exact hkb_end
  have hfs4 : factorStarts F 4 = 6 := by
    rw [← hFlen, factorStarts_eq_length S.isFac le_rfl]; exact hTlen
  have hF3 : F[3]'(by omega) = ['a', 'a'] := by
    have hsl := slice_factorStarts_single S.isFac (show 3 < F.length by omega)
    rw [hfs3, show (3 + 1 : ℕ) = 4 by rfl, hfs4] at hsl
    rw [← hsl]; rfl
  have hfs1_pos : 0 < factorStarts F 1 := by
    rw [← factorStarts_zero F]
    exact factorStarts_strictMono S.isFac (by omega) (by omega)
  have hfs1_lt : factorStarts F 1 < 3 := by
    rw [← hfs2]
    exact factorStarts_strictMono S.isFac (by omega) (by omega)
  have hcases : factorStarts F 1 = 1 ∨ factorStarts F 1 = 2 := by omega
  rcases hcases with hfs1 | hfs1
  · -- `factorStarts F 1 = 1`, so `F[0] = "a"`, `F[1] = "aa"`, `F[2] = "b"`, `F[3] = "aa"`.
    have hF1 : F[1]'(by omega) = ['a', 'a'] := by
      have hsl := slice_factorStarts_single S.isFac (show 1 < F.length by omega)
      rw [hfs1, show (1 + 1 : ℕ) = 2 by rfl, hfs2] at hsl
      rw [← hsl]; rfl
    have hv1 := S.ref_valid ⟨1, by omega⟩ (by rw [hF1]; decide)
    have hnc1 := hnotC ⟨1, by omega⟩ (by rw [hF1]; decide)
    have href1_B : ∃ r, S.ref ⟨1, by omega⟩ = .typeB 0 r := by
      cases hr : S.ref ⟨1, by omega⟩ with
      | typeA i j =>
        rw [hr] at hv1; dsimp only at hv1
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0 hj0
        have hlen := congrArg List.length hv1.2.2
        rw [hF1, factorStarts_zero, show (0 + 1 : ℕ) = 1 by rfl, hfs1,
          length_slice (by omega)] at hlen
        simp at hlen
      | typeB i r =>
        rw [hr] at hv1; dsimp only at hv1
        have hi0 : i = 0 := by omega
        subst hi0; exact ⟨r, rfl⟩
      | typeC i j off => rw [hr] at hnc1; simp at hnc1
    obtain ⟨r1, href1⟩ := href1_B
    have hv3 := S.ref_valid ⟨3, by omega⟩ (by rw [hF3]; decide)
    have hnc3 := hnotC ⟨3, by omega⟩ (by rw [hF3]; decide)
    cases hr3 : S.ref ⟨3, by omega⟩ with
    | typeA i j =>
      rw [hr3] at hv3; dsimp only at hv3
      have hlen := congrArg List.length hv3.2.2
      have hsj : factorStarts F (j + 1) ≤ 6 := by
        rw [← hTlen, ← factorStarts_eq_length S.isFac le_rfl]
        exact factorStarts_le_of_le (by omega)
      rw [hF3, length_slice hsj] at hlen
      dsimp only [List.length] at hlen
      have hfs0 : factorStarts F 0 = 0 := factorStarts_zero F
      have hij : i = 1 ∧ j = 1 := by
        have hi3 : i < 3 := by omega
        have hj3 : j < 3 := by omega
        interval_cases i <;> interval_cases j <;>
          simp only [hfs0, hfs1, hfs2, hfs3] at hlen <;> omega
      have hmem : refCharIntervals F S.ref (factorStarts F 1) (factorStarts F 2) := by
        rw [refCharIntervals_iff]
        refine ⟨1, 2, ?_, rfl, rfl⟩
        rw [refLeafIntervals_iff]
        exact ⟨⟨3, by omega⟩, by rw [hF3]; decide, by simp [hr3, hij.1, hij.2]⟩
      exact S.typeB_not_mem ⟨1, by omega⟩ (by rw [hF1]; decide)
        (by rw [href1]; rfl) hmem
    | typeB i r =>
      rw [hr3] at hv3; dsimp only at hv3
      have hu := hv3.2.2.2
      have hfs_i_le : factorStarts F i ≤ 3 := by
        have : factorStarts F i ≤ factorStarts F 2 := factorStarts_le_of_le (by omega)
        omega
      have hb_mem : 'b' ∈ slice counterexampleEndBoundaryString (factorStarts F i)
          (factorStarts F 3) := by
        have hpos : 3 - factorStarts F i <
            (slice counterexampleEndBoundaryString
              (factorStarts F i) (factorStarts F 3)).length := by
          rw [length_slice (by omega)]; omega
        have hget : (slice counterexampleEndBoundaryString (factorStarts F i)
            (factorStarts F 3))[3 - factorStarts F i]'hpos = 'b' := by
          rw [getElem_slice]
          have heq : factorStarts F i + (3 - factorStarts F i) = 3 := by omega
          simp [heq, counterexampleEndBoundaryString]
        rw [← hget]; exact List.getElem_mem hpos
      have hb_rep : 'b' ∈ repeatStr
          (slice counterexampleEndBoundaryString
            (factorStarts F i) (factorStarts F 3)) (r - 1) := by
        have h1 : r - 1 = (r - 2) + 1 := by omega
        rw [h1, repeatStr_succ_left]; exact List.mem_append_left _ hb_mem
      rw [← hu, hF3] at hb_rep
      simp at hb_rep
    | typeC i j off => rw [hr3] at hnc3; simp at hnc3
  · -- `factorStarts F 1 = 2`, so `F[0] = "aa"`, impossible since `S.numTypeC = 0`.
    have hF0 : F[0]'(by omega) = ['a', 'a'] := by
      have hsl := slice_factorStarts_single S.isFac (show 0 < F.length by omega)
      rw [factorStarts_zero, show (0 + 1 : ℕ) = 1 by rfl, hfs1] at hsl
      rw [← hsl]; rfl
    have hv0 := S.ref_valid ⟨0, by omega⟩ (by rw [hF0]; decide)
    have hnc0 := hnotC ⟨0, by omega⟩ (by rw [hF0]; decide)
    cases hr0 : S.ref ⟨0, by omega⟩ with
    | typeA i j => rw [hr0] at hv0; dsimp only at hv0; omega
    | typeB i r => rw [hr0] at hv0; dsimp only at hv0; omega
    | typeC i j off => rw [hr0] at hnc0; simp at hnc0

/-- Exact ICS size of `"aaabaa"`: `ĉ("aaabaa") = 6`. -/
theorem smallestICSSize_aaabaa :
    smallestICSSize counterexampleEndBoundaryString = 6 := by
  have hne : counterexampleEndBoundaryString ≠ [] := by decide
  rw [smallestICSSize_eq_min_factorization_cost hne]
  have hcard : counterexampleEndBoundaryString.toFinset.card = 2 := by decide
  let F : List (List Char) := [['a'], ['a'], ['a'], ['b'], ['a', 'a']]
  have hfs0 : factorStarts F 0 = 0 := factorStarts_zero F
  have hfs1 : factorStarts F 1 = 1 := by rw [factorStarts_succ (by decide), hfs0]; rfl
  have hfs2 : factorStarts F 2 = 2 := by rw [factorStarts_succ (by decide), hfs1]; rfl
  let S : ValidReferenceStructure counterexampleEndBoundaryString F :=
    { isFac := by rw [isFactorization_iff]; decide
      ref := fun k => if k.1 = 4 then .typeA 0 1 else .typeA 0 0
      depth := fun k => if k.1 = 4 then 1 else 0
      ref_valid := by
        intro k hk
        fin_cases k <;> simp [F] at hk
        simp only [↓reduceIte]
        rw [hfs0, show (1 + 1 : ℕ) = 2 by rfl, hfs2]
        exact ⟨by omega, by omega, rfl⟩
      laminar := by
        intro u₁ v₁ u₂ v₂ h1 h2
        have hEq : ∀ u v, refCharIntervals F
            (fun k => if k.1 = 4 then FactorRef.typeA 0 1 else .typeA 0 0) u v →
            u = 0 ∧ v = 2 := by
          intro u v hr
          rw [refCharIntervals_iff] at hr
          rcases hr with ⟨a, b, hleaf, rfl, rfl⟩
          rw [refLeafIntervals_iff] at hleaf
          rcases hleaf with ⟨k, hk, hmatch⟩
          fin_cases k <;> simp [F] at hk
          dsimp only at hmatch
          rcases hmatch with ⟨rfl, rfl⟩
          exact ⟨hfs0, hfs2⟩
        obtain ⟨rfl, rfl⟩ := hEq u₁ v₁ h1
        obtain ⟨rfl, rfl⟩ := hEq u₂ v₂ h2
        rw [ParseTree.nonCrossing_iff]; omega
      typeB_not_mem := by
        intro k hk hB
        fin_cases k <;> simp [F] at hk
        simp at hB
      depth_one := by
        intro k hk
        fin_cases k <;> simp [F] at hk ⊢
      depth_gt := by
        intro k hk t ht1 ht2
        fin_cases k <;> simp [F] at hk
        fin_cases t <;> simp_all }
  have hS_C : S.numTypeC = 0 := by
    rw [ValidReferenceStructure.numTypeC_eq_card]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ => by
      fin_cases k <;> simp [S, F])
  apply le_antisymm
  · refine le_trans (Nat.sInf_le ⟨F, S, rfl⟩) ?_
    rw [hS_C, hcard]; decide
  · refine le_csInf ⟨_, F, S, rfl⟩ ?_
    rintro m ⟨F', S', rfl⟩
    have hlow := aaabaa_lower S'
    rw [hcard]; omega

/-- Explicit truth assignment witnessing the Eq. (7) counterexample on `"aaabaa"`. -/
def counterexampleEndBoundaryAssign : ICSVar → Bool
  | .p i => decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6)
  | .f i ℓ => decide ((i = 0 ∧ ℓ = 1) ∨ (i = 1 ∧ ℓ = 2) ∨ (i = 3 ∧ ℓ = 1) ∨ (i = 4 ∧ ℓ = 2))
  | .refA i' i ℓ => decide (i' = 0 ∧ i = 4 ∧ ℓ = 2)
  | .refB i' i ℓ => decide (i' = 0 ∧ i = 1 ∧ ℓ = 2)
  | .refC _ _ _ _ => false
  | .dref i' ℓ' i => decide ((i' = 0 ∧ ℓ' = 1 ∧ i = 1) ∨ (i' = 0 ∧ ℓ' = 2 ∧ i = 4))
  | .q i' ℓ' => decide ((i' = 0 ∧ ℓ' = 1) ∨ (i' = 0 ∧ ℓ' = 3) ∨ (i' = 0 ∧ ℓ' = 2))
  | .depth i ℓ d =>
      let cd : ℕ → ℕ := fun t => if t = 1 ∨ t = 2 then 1 else if t = 4 ∨ t = 5 then 2 else 0
      (List.range ℓ).any fun off => decide (d ≤ cd (i + off))
  | .sinz i ℓ _ => decide ((i = 1 ∧ ℓ = 2) ∨ (i = 4 ∧ ℓ = 2))

/-- **Counterexample 1 (missing `q_{i',ℓ'} → p_{i'+ℓ'}` in Eq. (7), `main.tex:551-558`)**:
On `T₁ = "aaabaa"`, `counterexampleEndBoundaryAssign` satisfies every literal Section 4 constraint
**even with** `¬depth_{i,1,n}` enabled, with soft cost `4`, giving `opt + σ - 1 ≤ 5 < 6 = ĉ(T₁)`.
-/
theorem literalMaxSAT_counterexample_endBoundary :
    let T := counterexampleEndBoundaryString
    let cfg : MaxSATConfig Char := { literalMaxSATConfig with includeDepthBound := true }
    (buildICSMaxSAT cfg T).hard.eval counterexampleEndBoundaryAssign = true ∧
    (literalICSMaxSAT T).hard.eval counterexampleEndBoundaryAssign = true ∧
    (literalICSMaxSAT T).soft.countUnsat counterexampleEndBoundaryAssign = 4 ∧
    (buildICSMaxSAT cfg T).opt + T.toFinset.card - 1 < smallestICSSize T ∧
    (literalICSMaxSAT T).opt + T.toFinset.card - 1 < smallestICSSize T := by
  dsimp only
  set T := counterexampleEndBoundaryString
  set cfg : MaxSATConfig Char := { literalMaxSATConfig with includeDepthBound := true }
  set σ := counterexampleEndBoundaryAssign
  have h13 : (clausesEq13 T.length).eval σ = true := by
    rw [eval_clausesEq13_iff]
    rintro ⟨i, ℓ⟩ _ d _
    simp only [σ, counterexampleEndBoundaryAssign, List.any_eq_true, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨off, hoff, hle⟩
      exact ⟨off, hoff, 0, Nat.zero_lt_one, by simpa using hle⟩
    · rintro ⟨off, hoff, o, ho, hle⟩
      have ho0 : o = 0 := by omega
      subst ho0; exact ⟨off, hoff, by simpa using hle⟩
  have hcfg : (buildICSMaxSAT cfg T).hard.eval σ = true := by
    simp only [buildICSMaxSAT_hard, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
      by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, h13⟩,
      by decide⟩
  have hlit : (literalICSMaxSAT T).hard.eval σ = true :=
    buildICSMaxSAT_eval_drop_depthBound isLiteralRefC false T σ hcfg
  have hsoft : (literalICSMaxSAT T).soft.countUnsat σ = 4 := by decide
  have hsoft_cfg : (buildICSMaxSAT cfg T).soft.countUnsat σ = 4 := hsoft
  have hopt_cfg : (buildICSMaxSAT cfg T).opt ≤ 4 := by
    rw [← hsoft_cfg]; exact PartialMaxSAT.opt_le _ hcfg
  have hopt_lit : (literalICSMaxSAT T).opt ≤ 4 := by
    rw [← hsoft]; exact PartialMaxSAT.opt_le _ hlit
  have hcard : T.toFinset.card = 2 := by decide
  refine ⟨hcfg, hlit, hsoft, ?_, ?_⟩
  · rw [smallestICSSize_aaabaa, hcard]; omega
  · rw [smallestICSSize_aaabaa, hcard]; omega

end CounterexampleEndBoundary

/-! ### Counterexample 2: `T₂ = "abcabc"` (Missing Depth Upper Bound in Eqs. (10)–(14)) -/

section CounterexampleDepthBound

/-- Counterexample string `T₂ = "abcabc"` demonstrating the missing `¬depth_{i,1,n}` constraint
in Eqs. (10)–(14) (`main.tex:581-612`). -/
def counterexampleDepthBoundString : List Char :=
  ['a', 'b', 'c', 'a', 'b', 'c']

private theorem abcabc_lower {F : List (List Char)}
    (S : ValidReferenceStructure counterexampleDepthBoundString F) :
    4 ≤ F.length := by
  set T := counterexampleDepthBoundString
  have hfac := (isFactorization_iff T F).mp S.isFac
  obtain ⟨ka, hka⟩ := exists_len_one_factor_of_mem S (show 'a' ∈ T by decide)
  obtain ⟨kb, hkb⟩ := exists_len_one_factor_of_mem S (show 'b' ∈ T by decide)
  obtain ⟨kc, hkc⟩ := exists_len_one_factor_of_mem S (show 'c' ∈ T by decide)
  have hab : ka ≠ kb := by intro h; rw [h, hkb] at hka; cases hka
  have hac : ka ≠ kc := by intro h; rw [h, hkc] at hka; cases hka
  have hbc : kb ≠ kc := by intro h; rw [h, hkc] at hkb; cases hkb
  have hcard3 : ({ka, kb, kc} : Finset (Fin F.length)).card = 3 := by
    simp [hab, hac, hbc]
  have hge3 : 3 ≤ F.length := by
    have := Finset.card_le_univ ({ka, kb, kc} : Finset (Fin F.length))
    simp only [Fintype.card_fin] at this
    omega
  by_contra hlt4; push Not at hlt4
  have hFlen : F.length = 3 := by omega
  have hall1 : ∀ k : Fin F.length, F[k.1].length = 1 := by
    intro k
    have huniv : ({ka, kb, kc} : Finset (Fin F.length)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard3, hFlen])
    have hk : k ∈ ({ka, kb, kc} : Finset (Fin F.length)) := by rw [huniv]; exact Finset.mem_univ k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [hka]; rfl
    · rw [hkb]; rfl
    · rw [hkc]; rfl
  have hsum : (F.map List.length).sum = 3 := by
    have h1 : F.map List.length = List.replicate F.length 1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact hall1 ⟨i, by simp only [List.length_map] at hi1; exact hi1⟩
    rw [h1, List.sum_replicate, smul_eq_mul, hFlen, mul_one]
  have hlen : F.flatten.length = 3 := by rw [List.length_flatten, hsum]
  rw [hfac.1] at hlen
  exact absurd hlen (by decide)

/-- Exact ICS size of `"abcabc"`: `ĉ("abcabc") = 6`. -/
theorem smallestICSSize_abcabc :
    smallestICSSize counterexampleDepthBoundString = 6 := by
  have hne : counterexampleDepthBoundString ≠ [] := by decide
  rw [smallestICSSize_eq_min_factorization_cost hne]
  have hcard : counterexampleDepthBoundString.toFinset.card = 3 := by decide
  let F : List (List Char) := [['a'], ['b'], ['c'], ['a', 'b', 'c']]
  have hfs0 : factorStarts F 0 = 0 := factorStarts_zero F
  have hfs1 : factorStarts F 1 = 1 := by rw [factorStarts_succ (by decide), hfs0]; rfl
  have hfs2 : factorStarts F 2 = 2 := by rw [factorStarts_succ (by decide), hfs1]; rfl
  have hfs3 : factorStarts F 3 = 3 := by rw [factorStarts_succ (by decide), hfs2]; rfl
  let S : ValidReferenceStructure counterexampleDepthBoundString F :=
    { isFac := by rw [isFactorization_iff]; decide
      ref := fun k => if k.1 = 3 then .typeA 0 2 else .typeA 0 0
      depth := fun k => if k.1 = 3 then 1 else 0
      ref_valid := by
        intro k hk
        fin_cases k <;> simp [F] at hk
        simp only [↓reduceIte]
        rw [hfs0, show (2 + 1 : ℕ) = 3 by rfl, hfs3]
        exact ⟨by omega, by omega, rfl⟩
      laminar := by
        intro u₁ v₁ u₂ v₂ h1 h2
        have hEq : ∀ u v, refCharIntervals F
            (fun k => if k.1 = 3 then FactorRef.typeA 0 2 else .typeA 0 0) u v →
            u = 0 ∧ v = 3 := by
          intro u v hr
          rw [refCharIntervals_iff] at hr
          rcases hr with ⟨a, b, hleaf, rfl, rfl⟩
          rw [refLeafIntervals_iff] at hleaf
          rcases hleaf with ⟨k, hk, hmatch⟩
          fin_cases k <;> simp [F] at hk
          dsimp only at hmatch
          rcases hmatch with ⟨rfl, rfl⟩
          exact ⟨hfs0, hfs3⟩
        obtain ⟨rfl, rfl⟩ := hEq u₁ v₁ h1
        obtain ⟨rfl, rfl⟩ := hEq u₂ v₂ h2
        rw [ParseTree.nonCrossing_iff]; omega
      typeB_not_mem := by
        intro k hk hB
        fin_cases k <;> simp [F] at hk
        simp at hB
      depth_one := by
        intro k hk
        fin_cases k <;> simp [F] at hk ⊢
      depth_gt := by
        intro k hk t ht1 ht2
        fin_cases k <;> simp [F] at hk
        fin_cases t <;> simp_all }
  have hS_C : S.numTypeC = 0 := by
    rw [ValidReferenceStructure.numTypeC_eq_card]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ => by
      fin_cases k <;> simp [S, F])
  apply le_antisymm
  · refine le_trans (Nat.sInf_le ⟨F, S, rfl⟩) ?_
    rw [hS_C, hcard]; decide
  · refine le_csInf ⟨_, F, S, rfl⟩ ?_
    rintro m ⟨F', S', rfl⟩
    have hlow := abcabc_lower S'
    rw [hcard]; omega

/-- Explicit truth assignment witnessing the Eqs. (10)–(14) cyclic-depth counterexample on
`"abcabc"`. -/
def counterexampleDepthBoundAssign : ICSVar → Bool
  | .p i => decide (i = 0 ∨ i = 3 ∨ i = 6)
  | .f i ℓ => decide ((i = 0 ∧ ℓ = 3) ∨ (i = 3 ∧ ℓ = 3))
  | .refA i' i ℓ => decide (i' = 0 ∧ i = 3 ∧ ℓ = 3)
  | .refB _ _ _ => false
  | .refC i' ℓ' i ℓ => decide (i' = 3 ∧ ℓ' = 3 ∧ i = 0 ∧ ℓ = 3)
  | .dref i' ℓ' i => decide ((i' = 3 ∧ ℓ' = 3 ∧ i = 0) ∨ (i' = 0 ∧ ℓ' = 3 ∧ i = 3))
  | .q i' ℓ' => decide ((i' = 3 ∧ ℓ' = 3) ∨ (i' = 0 ∧ ℓ' = 3))
  | .depth _ _ _ => true
  | .sinz i ℓ _ => decide ((i = 0 ∧ ℓ = 3) ∨ (i = 3 ∧ ℓ = 3))

/-- **Counterexample 2 (missing `¬depth_{i,1,n}` in Eqs. (10)–(14), `main.tex:581-612`)**:
On `T₂ = "abcabc"`, `counterexampleDepthBoundAssign` satisfies every literal Section 4 constraint
**even with** `q_{i',ℓ'} → p_{i'+ℓ'}` enabled, using a mutual reference cycle with all depth
indicators `true` and soft cost `3`, giving `opt + σ - 1 ≤ 5 < 6 = ĉ(T₂)`. -/
theorem literalMaxSAT_counterexample_depthBound :
    let T := counterexampleDepthBoundString
    let cfg : MaxSATConfig Char := { literalMaxSATConfig with includeEndBoundary := true }
    (buildICSMaxSAT cfg T).hard.eval counterexampleDepthBoundAssign = true ∧
    (literalICSMaxSAT T).hard.eval counterexampleDepthBoundAssign = true ∧
    (literalICSMaxSAT T).soft.countUnsat counterexampleDepthBoundAssign = 3 ∧
    (buildICSMaxSAT cfg T).opt + T.toFinset.card - 1 < smallestICSSize T ∧
    (literalICSMaxSAT T).opt + T.toFinset.card - 1 < smallestICSSize T := by
  dsimp only
  set T := counterexampleDepthBoundString
  set cfg : MaxSATConfig Char := { literalMaxSATConfig with includeEndBoundary := true }
  set σ := counterexampleDepthBoundAssign
  have h13 : (clausesEq13 T.length).eval σ = true := by
    rw [eval_clausesEq13_iff]
    rintro ⟨i, ℓ⟩ hp d _
    have hpair := mem_allFPairs_iff.mp hp
    simp only [σ, counterexampleDepthBoundAssign, true_iff]
    exact ⟨0, by omega, trivial⟩
  have hcfg : (buildICSMaxSAT cfg T).hard.eval σ = true := by
    simp only [buildICSMaxSAT_hard, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩,
      by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, h13⟩,
      by decide⟩
  have hlit : (literalICSMaxSAT T).hard.eval σ = true :=
    buildICSMaxSAT_eval_drop_endBoundary isLiteralRefC false T σ hcfg
  have hsoft : (literalICSMaxSAT T).soft.countUnsat σ = 3 := by decide
  have hsoft_cfg : (buildICSMaxSAT cfg T).soft.countUnsat σ = 3 := hsoft
  have hopt_cfg : (buildICSMaxSAT cfg T).opt ≤ 3 := by
    rw [← hsoft_cfg]; exact PartialMaxSAT.opt_le _ hcfg
  have hopt_lit : (literalICSMaxSAT T).opt ≤ 3 := by
    rw [← hsoft]; exact PartialMaxSAT.opt_le _ hlit
  have hcard : T.toFinset.card = 3 := by decide
  refine ⟨hcfg, hlit, hsoft, ?_, ?_⟩
  · rw [smallestICSSize_abcabc, hcard]; omega
  · rw [smallestICSSize_abcabc, hcard]; omega

end CounterexampleDepthBound

end Papers.arxiv_2509_11602
