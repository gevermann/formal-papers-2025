module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18156.KInvK
import PaperLib.Combinatorics.Enumerative.GarsiaMilne
import Mathlib.Tactic.FinCases

/-!
# Sign-Reversing Involution $\psi$ and Combinatorial Proof of $\tilde{K}^{-1}\tilde{K} = I$

Formalizes the active step `psiStep`, the pair and composition involutions `psiPair` and `psi`,
well-definedness on $C_{\alpha,\beta}$ (`psi_mem_pairSetKInvK`), the Section 4 sign-reversing
involution theorem (`psi_self`, `psi_sgn`, `psi_involutive`), the combinatorial proof of
$\tilde{K}^{-1}\tilde{K} = I$ (`sum_sgn_pairSetKInvK_eq_ite`, `combinatorial_th_two`), and worked
witnesses (`exKInvK_spec`, `exKInvK2_spec`) from Section 4 of `arXiv:2511.18156v1` (where the prose
of `\label{ex:kinvk}` and `\label{ex:kinvk2}` swaps $\alpha = \mathrm{content}(T)$ and
$\beta = \mathrm{content}(S)$ relative to `\label{Eq:KinvK}`).
-/

public section
namespace Papers.arxiv_2511_18156
open Finset

/-! ### Active Involution Step `psiStep` and Branch Involutivity -/
section PsiStep
private lemma target_lt_m {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ)
    (hk : 0 < tailSplitK T S) : m - γ.length + (tailSplitK T S - 1) < m := by
  have := length_le_of_boundedIT S; have := tailSplitK_le T S; omega
private lemma symm_lt_tailSplitK {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ)
    {c : ℕ} (hc : c < tailSplitK T S) :
    (T.perm.symm ⟨c, hc.trans_le (tailSplitK_le T S)⟩).1 < tailSplitK T S := by
  by_contra hge
  have h := (isTailFixed_tailSplitK T S _ (not_lt.mp hge)).1; simp at h; omega
private lemma getElem_val_eq_of_eq {γ₁ γ₂ : List ℕ+} (h : γ₁ = γ₂) {i : ℕ} (hi₁ : i < γ₁.length) :
    (γ₁[i]'hi₁).val = (γ₂[i]'(h ▸ hi₁)).val := by subst h; rfl
private lemma step5aTHC_perm_ite {γ : List ℕ+} (T : THC γ) (r p : Fin γ.length)
    (hr2 : 2 ≤ γ[r].val) (q : ℕ) (hq : q + 1 < γ.length)
    (hpermr : (T.perm r : ℕ) = q) (hpermp : (T.perm p : ℕ) = q + 1)
    (i : Fin (step5aShape γ r p hr2).length) :
    ((step5aTHC T r p hr2 q hq).perm i : ℕ) =
      if i.1 = r.1 then q + 1 else if i.1 = p.1 then q
      else (T.perm ⟨i.1, (length_step5aShape γ r p hr2) ▸ i.2⟩ : ℕ) := by
  rw [step5aTHC_perm_eq, Equiv.Perm.mul_apply]
  set i₀ : Fin γ.length := ⟨i.1, (length_step5aShape γ r p hr2) ▸ i.2⟩
  by_cases hir : i.1 = r.1
  · rw [ite_eq_left hir, show i₀ = r from Fin.ext hir,
      show T.perm r = ⟨q, by omega⟩ from Fin.ext hpermr, Equiv.swap_apply_left]
  · rw [ite_eq_right hir]; by_cases hip : i.1 = p.1
    · rw [ite_eq_left hip, show i₀ = p from Fin.ext hip,
        show T.perm p = ⟨q + 1, hq⟩ from Fin.ext hpermp, Equiv.swap_apply_right]
    · rw [ite_eq_right hip, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hir (congrArg Fin.val (T.perm.injective (h.trans (Fin.ext hpermr.symm)))))
        (fun h ↦ hip (congrArg Fin.val (T.perm.injective (h.trans (Fin.ext hpermp.symm)))))]
private noncomputable def mkBranch4Pair {n m : ℕ} (γ : List ℕ+) (hγ : γ ∈ NSym.compsOfWeight n)
    (T : THC γ) (S : BoundedIT m γ) (hδ : ∀ i, 0 ≤ T.delta i)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 1) :
    WeightedTHCITPair n m :=
  have hrk := row_lt_of_mem_rowsContaining hk (minPermRow_mem T S hSpos hk)
  have h4 := step4_row_ge_two_and_col0_lt hSpos hk hq
  have hnext (hkl : tailSplitK T S < γ.length) :
      m - γ.length + (tailSplitK T S - 1) < S.1 (tailSplitK T S) 0 := by
    have := (isTailFixed_tailSplitK T S ⟨_, hkl⟩ le_rfl).2.1 ⟨0, γ[tailSplitK T S].pos⟩
    dsimp at this; omega
  have hfix (i : Fin γ.length) (hi : tailSplitK T S ≤ i.1) := (isTailFixed_tailSplitK T S i hi).1
  have hV := step4THC_delta_and_sgn T (tailSplitK T S) (tailSplitK_le T S)
    (minPermRow T S hSpos hk) hrk h4.1 hk hfix hq hδ
  ⟨⟨_, NSym.mem_compsOfWeight_iff.mpr ((compWeight_eq_of_thc_content_eq hV.1 hδ hV.2.1).trans
    (NSym.mem_compsOfWeight_iff.mp hγ))⟩,
    step4THC T (tailSplitK T S) (tailSplitK_le T S) (minPermRow T S hSpos hk) h4.1 hk,
    step4Tab S (tailSplitK T S) (tailSplitK_le T S) (minPermRow T S hSpos hk) hrk h4.1 _
      (target_lt_m T S hk) hk h4.2 hnext⟩
private noncomputable def mkBranch5aPair {n m : ℕ} (γ : List ℕ+) (hγ : γ ∈ NSym.compsOfWeight n)
    (T : THC γ) (S : BoundedIT m γ) (hδ : ∀ i, 0 ≤ T.delta i)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) ≠ tailSplitK T S - 1)
    (hr2 : 2 ≤ γ[minPermRow T S hSpos hk].val) : WeightedTHCITPair n m :=
  have hq1k : (T.perm (minPermRow T S hSpos hk) : ℕ) + 1 < tailSplitK T S := by
    have := perm_lt_of_mem_rowsContaining hk (minPermRow_mem T S hSpos hk); omega
  let p_row : Fin γ.length := T.perm.symm ⟨_, hq1k.trans_le (tailSplitK_le T S)⟩
  have hpermp : (T.perm p_row : ℕ) = (T.perm (minPermRow T S hSpos hk) : ℕ) + 1 := by simp [p_row]
  have hpr : p_row ≠ minPermRow T S hSpos hk := fun h ↦ by
    have := congrArg (fun x ↦ (T.perm x : ℕ)) h; omega
  have hp_le (j : ℕ) (hj : j < γ[p_row].val) := entry_le_target_of_lt_tailSplitK
    (symm_lt_tailSplitK T S hq1k) (mem_compDiagramList.mpr ⟨p_row.2, hj⟩)
  have hV := step5aTHC_delta_and_sgn T (minPermRow T S hSpos hk) p_row hr2 _
    (hq1k.trans_le (tailSplitK_le T S)) rfl hpermp
  ⟨⟨_, NSym.mem_compsOfWeight_iff.mpr
    ((compWeight_eq_of_thc_content_eq (fun i ↦ (hV.1 i) ▸ hδ _) hδ hV.2.1).trans
      (NSym.mem_compsOfWeight_iff.mp hγ))⟩,
    step5aTHC T (minPermRow T S hSpos hk) p_row hr2 _ (hq1k.trans_le (tailSplitK_le T S)),
    step5aTab S (minPermRow T S hSpos hk) p_row hpr hr2 _ (target_lt_m T S hk) hp_le⟩
private noncomputable def mkBranch5bPair {n m : ℕ} (γ : List ℕ+) (hγ : γ ∈ NSym.compsOfWeight n)
    (T : THC γ) (S : BoundedIT m γ) (hδ : ∀ i, 0 ≤ T.delta i)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) ≠ tailSplitK T S - 1)
    (hlen1 : γ[minPermRow T S hSpos hk].val = 1) : WeightedTHCITPair n m :=
  have h5b := step5b_row_eq_and_perm_eq hδ hSpos hk hq hlen1
  have hk1_lt : tailSplitK T S - 1 < tailSplitK T S := Nat.sub_lt hk Nat.one_pos
  have hk1_pos : 0 < tailSplitK T S - 1 := by omega
  have hk₁ : tailSplitK T S - 1 < γ.length := hk1_lt.trans_le (tailSplitK_le T S)
  have hrk₁ : (⟨tailSplitK T S - 1, hk₁⟩ : Fin γ.length) = minPermRow T S hSpos hk :=
    Fin.ext h5b.1.symm
  have hpermr : (T.perm ⟨tailSplitK T S - 1, hk₁⟩ : ℕ) = (tailSplitK T S - 1) - 1 := by
    rw [hrk₁, h5b.2.1]; omega
  have hγ1 : γ[tailSplitK T S - 1].val = 1 :=
    (congrArg (fun x : Fin γ.length ↦ γ[x].val) hrk₁).trans hlen1
  let p_row : Fin γ.length := T.perm.symm ⟨tailSplitK T S - 1, hk₁⟩
  have hpermp : (T.perm p_row : ℕ) = tailSplitK T S - 1 := by simp [p_row]
  have hp_lt : p_row.1 < tailSplitK T S - 1 := Nat.lt_of_le_of_ne
    (Nat.le_pred_of_lt (symm_lt_tailSplitK T S hk1_lt)) fun h ↦ by
      have := congrArg (fun x ↦ (T.perm x : ℕ)) (show p_row = ⟨_, hk₁⟩ from Fin.ext h); omega
  have hp_le (j : ℕ) (hj : j < γ[p_row].val) := entry_le_target_of_lt_tailSplitK
    (symm_lt_tailSplitK T S hk1_lt) (mem_compDiagramList.mpr ⟨p_row.2, hj⟩)
  have hfix (i : Fin γ.length) (hi : tailSplitK T S - 1 < i.1) :=
    (isTailFixed_tailSplitK T S i (by omega)).1
  have hV := step5bTHC_delta_and_sgn T (tailSplitK T S - 1) hk₁ p_row hp_lt hfix hpermr hpermp
    hk1_pos hγ1 hδ
  ⟨⟨_, NSym.mem_compsOfWeight_iff.mpr ((compWeight_eq_of_thc_content_eq hV.1 hδ hV.2.1).trans
    (NSym.mem_compsOfWeight_iff.mp hγ))⟩,
    step5bTHC T (tailSplitK T S - 1) hk₁ p_row hfix hpermr hk1_pos,
    step5bTab S (tailSplitK T S - 1) hk₁ p_row hp_lt _ (target_lt_m T S hk) hp_le⟩

/-- Active sign-reversing transition on a pair `p` with `0 < tailSplitK p.2.1 p.2.2`. -/
noncomputable def psiStep {n m : ℕ} (p : WeightedTHCITPair n m)
    (hδ : ∀ i, 0 ≤ p.2.1.delta i) (hSpos : ∀ c : Fin m, 0 < p.2.2.1.content c)
    (hk : 0 < tailSplitK p.2.1 p.2.2) : WeightedTHCITPair n m :=
  if hq : (p.2.1.perm (minPermRow p.2.1 p.2.2 hSpos hk) : ℕ) = tailSplitK p.2.1 p.2.2 - 1 then
    mkBranch4Pair p.1.1 p.1.2 p.2.1 p.2.2 hδ hSpos hk hq
  else if hr2 : 2 ≤ p.1.1[minPermRow p.2.1 p.2.2 hSpos hk].val then
    mkBranch5aPair p.1.1 p.1.2 p.2.1 p.2.2 hδ hSpos hk hq hr2
  else
    mkBranch5bPair p.1.1 p.1.2 p.2.1 p.2.2 hδ hSpos hk hq
      (by have := p.1.1[minPermRow p.2.1 p.2.2 hSpos hk].pos; omega)
private lemma branch4_inv {n m : ℕ} (γ : List ℕ+) (hγ : γ ∈ NSym.compsOfWeight n)
    (T : THC γ) (S : BoundedIT m γ) (hδ : ∀ i, 0 ≤ T.delta i)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 1) :
    let q := mkBranch4Pair γ hγ T S hδ hSpos hk hq
    (∀ i, 0 ≤ q.2.1.delta i) ∧ q.2.1.content = T.content ∧ q.2.1.sgn = -T.sgn ∧
      q.2.2.1.content = S.1.content ∧ tailSplitK q.2.1 q.2.2 = tailSplitK T S + 1 ∧
      ∀ hδ' hS' hk', psiStep q hδ' hS' hk' = ⟨⟨γ, hγ⟩, T, S⟩ := by
  dsimp only [mkBranch4Pair]
  let k := tailSplitK T S; have hk_eq : tailSplitK T S = k := rfl
  have hk_le : k ≤ γ.length := tailSplitK_le T S; let v := m - γ.length + (k - 1)
  have hvm : v < m := target_lt_m T S hk; let r := minPermRow T S hSpos hk
  have hr_eq : minPermRow T S hSpos hk = r := rfl
  have hr_mem := minPermRow_mem T S hSpos hk
  have hrk : r.1 < k := row_lt_of_mem_rowsContaining hk hr_mem
  have hlast : S.1 r.1 (γ[r].val - 1) = v := last_entry_eq_of_mem_rowsContaining hk hr_mem
  have h4 := step4_row_ge_two_and_col0_lt hSpos hk hq
  have hnext (hkl : k < γ.length) : v < S.1 k 0 := by
    have htk := (isTailFixed_tailSplitK T S ⟨k, hkl⟩ le_rfl).2.1 ⟨0, γ[k].pos⟩; dsimp at htk; omega
  have hfix (i : Fin γ.length) (hi : k ≤ i.1) := (isTailFixed_tailSplitK T S i hi).1
  let γ' := step4Shape γ k hk_le r h4.1; set V := step4THC T k hk_le r h4.1 hk
  set U := step4Tab S k hk_le r hrk h4.1 v hvm hk h4.2 hnext
  have hlenS : (step4Shape γ k hk_le r h4.1).length = γ.length + 1 := length_step4Shape ..
  have hlenU : γ'.length = γ.length + 1 := hlenS
  have hmU : γ.length + 1 ≤ m := hlenU ▸ length_le_of_boundedIT U
  have hV := step4THC_delta_and_sgn T k hk_le r hrk h4.1 hk hfix hq hδ
  have htail : tailSplitK V U = k + 1 := by
    refine tailSplitK_eq_of_spec V U (fun i hi ↦ ?_) (fun _ hfk ↦ ?_)
    · have htf := isTailFixed_tailSplitK T S ⟨i.1 - 1, by have := i.2; omega⟩ (by dsimp; omega)
      refine ⟨by rw [step4THC_perm_eq T k hk_le r h4.1 hk hfix hq i,
          dite_eq_right (by omega), ite_eq_right (by omega)], fun j ↦ ?_, fun i' hi' j hv' ↦ ?_⟩
      · have hjγ : j.1 < γ[i.1 - 1].val := by
          have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step4Shape] at hj0
          rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hj0; exact hj0
        rw [step4Tab_entry S k hk_le r hrk h4.1 v hvm hk h4.2 hnext i.2 j.2,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        have := htf.2.1 ⟨j.1, hjγ⟩; dsimp at this; omega
      · rw [step4Tab_entry S k hk_le r hrk h4.1 v hvm hk h4.2 hnext i'.2 j.2] at hv'
        have := i'.2; by_cases hik' : i'.1 < k
        · rw [ite_eq_left hik'] at hv'
          have hjγ : j.1 < γ[i'.1].val := by
            have hj0 := j.2
            simp only [Fin.getElem_fin, val_getElem_step4Shape, dite_eq_left hik'] at hj0
            by_cases h1 : i'.1 = r.1 <;> simp_all only [Fin.getElem_fin, ↓reduceIte]; omega
          have hle := entry_le_target_of_lt_tailSplitK (T := T) (S := S) (hk_eq ▸ hik')
            (mem_compDiagramList.mpr ⟨hik'.trans_le hk_le, hjγ⟩)
          simp only [length_step4Shape] at hv'
          change S.1 i'.1 j.1 ≤ m - γ.length + (k - 1) at hle; omega
        · rw [ite_eq_right hik'] at hv'; by_cases heqk' : i'.1 = k
          · rw [ite_eq_left heqk'] at hv'; omega
          · rw [ite_eq_right heqk'] at hv'
            have hjγ : j.1 < γ[i'.1 - 1].val := by
              have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step4Shape] at hj0
              rw [dite_eq_right hik', dite_eq_right heqk'] at hj0; exact hj0
            exact htf.2.2 ⟨i'.1 - 1, by omega⟩
              (Fin.ne_of_val_ne (by have := Fin.val_ne_of_ne hi'; dsimp; omega))
              ⟨j.1, hjγ⟩ (by dsimp only; rw [hv']; omega)
    · have hpV := (hfk ⟨k, by omega⟩ le_rfl).1
      rw [step4THC_perm_eq T k hk_le r h4.1 hk hfix hq ⟨k, by omega⟩,
        dite_eq_right (lt_irrefl k), ite_eq_left rfl] at hpV; dsimp at hpV; omega
  refine ⟨hV.1, hV.2.1, hV.2.2, content_step4Tab _ _ _ _ _ _ _ _ _ _ _ hlast, htail,
    fun hδ' hS' hk' ↦ ?_⟩
  let rU : Fin γ'.length := ⟨k, by omega⟩
  have hvU_eq : m - γ'.length + (tailSplitK V U - 1) = v := by omega
  have hrU_perm : (V.perm rU : ℕ) = k - 1 := by
    rw [step4THC_perm_eq T k hk_le r h4.1 hk hfix hq rU, dite_eq_right (lt_irrefl k),
      ite_eq_left rfl]
  have hrU_mem : rU ∈ rowsContaining U (m - γ'.length + (tailSplitK V U - 1)) := by
    rw [hvU_eq, mem_rowsContaining]; refine ⟨⟨0, γ'[rU].pos⟩, ?_⟩
    rw [step4Tab_entry S k hk_le r hrk h4.1 v hvm hk h4.2 hnext rU.2 γ'[rU].pos,
      ite_eq_right (lt_irrefl k), ite_eq_left rfl]
  have hrU_min : minPermRow V U hS' hk' = rU := minPermRow_eq_of_mem hrU_mem fun i hi ↦ by
    rw [Fin.le_def, hrU_perm]
    have hi_lt : i.1 < k + 1 := by rw [← htail]; exact row_lt_of_mem_rowsContaining hk' hi
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi_lt) with hik | hik
    · rw [show i = rU from Fin.ext hik, hrU_perm]
    · rw [hvU_eq, mem_rowsContaining] at hi; rcases hi with ⟨j, hjv⟩
      rw [step4Tab_entry S k hk_le r hrk h4.1 v hvm hk h4.2 hnext i.2 j.2, ite_eq_left hik] at hjv
      have hjγ : j.1 < γ[i.1].val := by
        have hj0 := j.2
        simp only [Fin.getElem_fin, val_getElem_step4Shape, dite_eq_left hik] at hj0
        by_cases h1 : i.1 = r.1 <;> simp_all only [Fin.getElem_fin, ↓reduceIte]; omega
      have hir : (⟨i.1, hik.trans_le hk_le⟩ : Fin γ.length) = r :=
        unique_of_perm_minPermRow_eq hq (mem_rowsContaining.mpr ⟨⟨j.1, hjγ⟩, hjv⟩)
      rw [step4THC_perm_eq T k hk_le r h4.1 hk hfix hq i, dite_eq_left hik,
        ite_eq_left (congrArg Fin.val hir)]; omega
  have hnq' : (V.perm (minPermRow V U hS' hk') : ℕ) ≠ tailSplitK V U - 1 := by
    rw [hrU_min, hrU_perm, htail]; omega
  have hnr2' : ¬ 2 ≤ γ'[minPermRow V U hS' hk'].val := by
    rw [congrArg (fun x : Fin γ'.length ↦ γ'[x].val) hrU_min]
    simp [γ', rU, val_getElem_step4Shape]
  dsimp only [psiStep]; rw [dite_eq_right hnq', dite_eq_right hnr2']; dsimp only [mkBranch5bPair]
  let r_cast : Fin γ'.length := ⟨r.1, by omega⟩
  have hV_rcast : (V.perm r_cast : ℕ) = tailSplitK V U - 1 := by
    rw [step4THC_perm_eq T k hk_le r h4.1 hk hfix hq r_cast, dite_eq_left hrk, ite_eq_left rfl,
      htail]; omega
  have hp'_eq : V.perm.symm ⟨tailSplitK V U - 1, by omega⟩ = r_cast :=
    V.perm.injective (Fin.ext (by rw [Equiv.apply_symm_apply]; exact hV_rcast.symm))
  have hsh : step5bShape γ' (tailSplitK V U - 1) (V.perm.symm ⟨tailSplitK V U - 1, by omega⟩) =
      γ := by
    refine List.ext_getElem (by simp [hlenU]) fun a ha1 ha2 ↦ PNat.eq ?_
    rw [val_getElem_step5bShape]; simp only [hp'_eq]; simp only [htail, Nat.add_sub_cancel, r_cast]
    by_cases hak : a < k
    · rw [ite_eq_left hak]; simp only [γ', val_getElem_step4Shape, dite_eq_left hak]
      by_cases har : a = r.1
      · rw [ite_eq_left har]; subst har
        simp only [Fin.getElem_fin, val_getElem_step4Shape, dite_eq_left hrk, ite_true]
        have := h4.1; simp only [Fin.getElem_fin, hr_eq] at *; omega
      · rw [ite_eq_right har, ite_eq_right har]
    · rw [ite_eq_right hak]; simp only [γ', val_getElem_step4Shape,
        dite_eq_right (show ¬ a + 1 < k by omega), dite_eq_right (show a + 1 ≠ k by omega)]; rfl
  refine (weightedPair_ext hsh.symm (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)).symm
  · dsimp only at i₁; rw [step5bTHC_perm_eq _ _ _ _ _ _ _ (by rw [Equiv.apply_symm_apply])]
    simp only [← hi12]; simp only [hp'_eq]; simp only [htail, Nat.add_sub_cancel, r_cast]
    by_cases hir : i₁.1 = r.1; · rw [ite_eq_left hir, show i₁ = r from Fin.ext hir, hq]
    · rw [ite_eq_right hir]; by_cases hik : i₁.1 < k
      · rw [ite_eq_left hik, step4THC_perm_eq T k hk_le r h4.1 hk hfix hq ⟨i₁.1, _⟩,
          dite_eq_left hik, ite_eq_right hir]
      · rw [ite_eq_right hik, hfix i₁ (not_lt.mp hik)]
  · dsimp only at i₁ j; rw [step5bTab_entry _ _ _ _ _ _ _ _ (hsh.symm ▸ i₁.2)
      (getElem_val_eq_of_eq hsh.symm i₁.2 ▸ j.2)]
    simp only [hp'_eq]; simp only [htail, Nat.add_sub_cancel, r_cast]
    by_cases hik : i₁.1 < k
    · rw [ite_eq_left hik]
      have hrc_val : γ'[r_cast].val = γ[r].val - 1 := by
        simp [γ', r_cast, val_getElem_step4Shape, hrk]
      by_cases hcond : i₁.1 = r.1 ∧ j.1 = γ'[r_cast].val
      · rw [ite_eq_left hcond, hcond.1, hcond.2, hrc_val, hlast]
        simp only [length_step4Shape]; omega
      · rw [ite_eq_right hcond]
        have hjU : j.1 < (γ'[i₁.1]'(by omega)).val := by
          simp only [γ', val_getElem_step4Shape, dite_eq_left hik]; by_cases har : i₁.1 = r.1
          · rw [ite_eq_left har]; have : j.1 ≠ γ[r].val - 1 := fun h ↦ hcond ⟨har, hrc_val ▸ h⟩
            have : i₁ = r := Fin.ext har; subst this; have := j.2; omega
          · rw [ite_eq_right har]; exact j.2
        rw [step4Tab_entry S k hk_le r hrk h4.1 v hvm hk h4.2 hnext (by omega) hjU, ite_eq_left hik]
    · rw [ite_eq_right hik]
      have hjU : j.1 < (γ'[i₁.1 + 1]'(by omega)).val := by
        simp only [γ', val_getElem_step4Shape, dite_eq_right (show ¬ i₁.1 + 1 < k by omega),
          dite_eq_right (show i₁.1 + 1 ≠ k by omega)]; exact j.2
      rw [step4Tab_entry S k hk_le r hrk h4.1 v hvm hk h4.2 hnext (by omega) hjU,
        ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
private lemma branch5a_inv {n m : ℕ} (γ : List ℕ+) (hγ : γ ∈ NSym.compsOfWeight n)
    (T : THC γ) (S : BoundedIT m γ) (hδ : ∀ i, 0 ≤ T.delta i)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) ≠ tailSplitK T S - 1)
    (hr2 : 2 ≤ γ[minPermRow T S hSpos hk].val) :
    let q := mkBranch5aPair γ hγ T S hδ hSpos hk hq hr2
    (∀ i, 0 ≤ q.2.1.delta i) ∧ q.2.1.content = T.content ∧ q.2.1.sgn = -T.sgn ∧
      q.2.2.1.content = S.1.content ∧ tailSplitK q.2.1 q.2.2 = tailSplitK T S ∧
      ∀ hδ' hS' hk', psiStep q hδ' hS' hk' = ⟨⟨γ, hγ⟩, T, S⟩ := by
  dsimp only [mkBranch5aPair]
  let k := tailSplitK T S; have hk_eq : tailSplitK T S = k := rfl
  have hk_le : k ≤ γ.length := tailSplitK_le T S; have hm : γ.length ≤ m := length_le_of_boundedIT S
  let v := m - γ.length + (k - 1); have hv_eq : v = m - γ.length + (k - 1) := rfl
  have hvm : v < m := target_lt_m T S hk; let r := minPermRow T S hSpos hk
  have hr_eq : minPermRow T S hSpos hk = r := rfl
  have hr_get : (γ[r.1]'r.2).val = γ[r].val := rfl
  have hr_mem := minPermRow_mem T S hSpos hk
  have hrk : r.1 < k := row_lt_of_mem_rowsContaining hk hr_mem
  have hlast : S.1 r.1 (γ[r].val - 1) = v := last_entry_eq_of_mem_rowsContaining hk hr_mem
  let q₀ := (T.perm r : ℕ); have hq₀_eq : (T.perm r : ℕ) = q₀ := rfl
  have hq_lt : q₀ < k := perm_lt_of_mem_rowsContaining hk hr_mem
  have hq_ne : q₀ ≠ k - 1 := hq; have hq1k : q₀ + 1 < k := by omega
  have hq1 : q₀ + 1 < γ.length := hq1k.trans_le hk_le
  let p_row : Fin γ.length := T.perm.symm ⟨q₀ + 1, hq1⟩
  have hp_get : (γ[p_row.1]'p_row.2).val = γ[p_row].val := rfl
  have hpermp : (T.perm p_row : ℕ) = q₀ + 1 := by simp [p_row]
  have hpr : p_row ≠ r := fun h ↦ by have := congrArg (fun x ↦ (T.perm x : ℕ)) h; omega
  have hp_lt : p_row.1 < k := symm_lt_tailSplitK T S hq1k
  have hp_le (j : ℕ) (hj : j < γ[p_row].val) : S.1 p_row.1 j ≤ v :=
    entry_le_target_of_lt_tailSplitK hp_lt (mem_compDiagramList.mpr ⟨p_row.2, hj⟩)
  let γ' := step5aShape γ r p_row hr2; set V := step5aTHC T r p_row hr2 q₀ hq1
  set U := step5aTab S r p_row hpr hr2 v hvm hp_le
  have hlenS : (step5aShape γ r p_row hr2).length = γ.length := length_step5aShape ..
  have hlenU : γ'.length = γ.length := hlenS
  have hV := step5aTHC_delta_and_sgn T r p_row hr2 q₀ hq1 rfl hpermp
  let p' : Fin γ'.length := ⟨p_row.1, hlenU.symm ▸ p_row.2⟩
  let r' : Fin γ'.length := ⟨r.1, hlenU.symm ▸ r.2⟩
  have hp'_val : ((step5aShape γ r p_row hr2)[p'.1]'p'.2).val = γ[p_row].val + 1 := by
    simp [p', val_getElem_step5aShape, Fin.val_ne_of_ne hpr]
  have hp'_perm : (V.perm p' : ℕ) = q₀ := by
    rw [step5aTHC_perm_ite T r p_row hr2 q₀ hq1 rfl hpermp p',
      ite_eq_right (Fin.val_ne_of_ne hpr), ite_eq_left rfl]
  have hr'_perm : (V.perm r' : ℕ) = q₀ + 1 :=
    (step5aTHC_perm_ite T r p_row hr2 q₀ hq1 rfl hpermp r').trans (ite_eq_left rfl)
  have hp'_last : U.1 p'.1 γ[p_row].val = v :=
    (step5aTab_entry S r p_row hpr hr2 v hvm hp_le p'.2 (by omega)).trans (ite_eq_left ⟨rfl, rfl⟩)
  have htail : tailSplitK V U = k := by
    refine tailSplitK_eq_of_spec V U (fun i hi ↦ ?_) (fun _ hfk ↦ ?_)
    · let i₀ : Fin γ.length := ⟨i.1, hlenU ▸ i.2⟩
      have htf := isTailFixed_tailSplitK T S i₀ hi
      have hir : i.1 ≠ r.1 := by omega
      have hip : i.1 ≠ p_row.1 := by omega
      refine ⟨by rw [step5aTHC_perm_ite T r p_row hr2 q₀ hq1 rfl hpermp i, ite_eq_right hir,
          ite_eq_right hip]; exact htf.1, fun j ↦ ?_, fun i' hi' j hv' ↦ ?_⟩
      · have hjγ : j.1 < γ[i₀].val := by
          have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step5aShape] at hj0
          rw [ite_eq_right hir, ite_eq_right hip] at hj0; exact hj0
        rw [step5aTab_entry S r p_row hpr hr2 v hvm hp_le i.2 j.2, ite_eq_right (fun h ↦ hip h.1)]
        have := htf.2.1 ⟨j.1, hjγ⟩; dsimp [i₀] at this; omega
      · rw [step5aTab_entry S r p_row hpr hr2 v hvm hp_le i'.2 j.2] at hv'
        by_cases hc : i'.1 = p_row.1 ∧ j.1 = γ[p_row].val
        · rw [ite_eq_left hc] at hv'; omega
        · rw [ite_eq_right hc] at hv'
          let i'₀ : Fin γ.length := ⟨i'.1, hlenU ▸ i'.2⟩
          have hjγ : j.1 < γ[i'₀].val := by
            have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step5aShape] at hj0
            by_cases h1 : i'.1 = r.1
            · simp only [Fin.getElem_fin, i'₀, h1, ↓reduceIte] at hj0 ⊢; omega
            · by_cases h2 : i'.1 = p_row.1 <;> simp_all only [Fin.getElem_fin, i'₀, ↓reduceIte]
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj0) fun h ↦ hc ⟨trivial, h⟩
          exact htf.2.2 i'₀ (Fin.ne_of_val_ne (by dsimp [i'₀, i₀]; exact Fin.val_ne_of_ne hi'))
            ⟨j.1, hjγ⟩ (by dsimp only [i₀, i'₀]; rw [hv']; omega)
    · let ik : Fin γ'.length := ⟨k - 1, by omega⟩; have htf := hfk ik le_rfl
      by_cases hpik : p' = ik
      · have hp1 := htf.1; rw [← hpik, hp'_perm, hpik] at hp1; exact hq hp1
      · exact htf.2.2 p' hpik ⟨γ[p_row].val, by simp only [Fin.getElem_fin, γ']; omega⟩
          (hp'_last.trans (by dsimp [ik]; omega))
  refine ⟨fun i ↦ (hV.1 i) ▸ hδ _, hV.2.1, hV.2.2, content_step5aTab _ _ _ _ _ _ _ _ hlast,
    htail, fun hδ' hS' hk' ↦ ?_⟩
  have hvU_eq : m - γ'.length + (tailSplitK V U - 1) = v := by omega
  have hp'_mem : p' ∈ rowsContaining U (m - γ'.length + (tailSplitK V U - 1)) := by
    rw [hvU_eq, mem_rowsContaining]; exact ⟨⟨γ[p_row].val, by
      change γ[p_row].val < γ'[p'.1].val; rw [hp'_val]; omega⟩, hp'_last⟩
  have hp'_min : minPermRow V U hS' hk' = p' := minPermRow_eq_of_mem hp'_mem fun i hi ↦ by
    rw [Fin.le_def, hp'_perm]; by_cases hip : i = p'; · rw [hip, hp'_perm]
    · rw [hvU_eq, mem_rowsContaining] at hi; rcases hi with ⟨j, hjv⟩
      have hip_val : i.1 ≠ p_row.1 := Fin.val_ne_of_ne hip
      rw [step5aTab_entry S r p_row hpr hr2 v hvm hp_le i.2 j.2,
        ite_eq_right (fun h ↦ hip_val h.1)] at hjv
      let i₀ : Fin γ.length := ⟨i.1, hlenU ▸ i.2⟩
      have hjγ : j.1 < γ[i₀].val := by
        have hj0 := j.2
        simp only [Fin.getElem_fin, val_getElem_step5aShape, ite_eq_right hip_val] at hj0
        by_cases h1 : i.1 = r.1 <;> simp_all only [Fin.getElem_fin, i₀, ↓reduceIte]; omega
      have hge := Fin.le_def.mp (perm_minPermRow_le (hSpos := hSpos) (hk := hk)
        (mem_rowsContaining.mpr ⟨⟨j.1, hjγ⟩, hv_eq ▸ hjv⟩))
      rw [step5aTHC_perm_ite T r p_row hr2 q₀ hq1 rfl hpermp i, ite_eq_right hip_val]
      rw [hr_eq] at hge; split_ifs <;> omega
  have hnq' : (V.perm (minPermRow V U hS' hk') : ℕ) ≠ tailSplitK V U - 1 := by
    rw [hp'_min, hp'_perm, htail]; exact hq
  have hr2' : 2 ≤ γ'[minPermRow V U hS' hk'].val := by
    rw [congrArg (fun x : Fin γ'.length ↦ γ'[x].val) hp'_min]
    simp only [Fin.getElem_fin, γ', hp'_val]; have := γ[p_row].pos; omega
  dsimp only [psiStep]; rw [dite_eq_right hnq', dite_eq_left hr2']; dsimp only [mkBranch5aPair]
  have hq1' : (V.perm (minPermRow V U hS' hk') : ℕ) + 1 < γ'.length := by
    rw [hp'_min, hp'_perm, hlenU]; exact hq1
  have hp''_eq : V.perm.symm ⟨(V.perm (minPermRow V U hS' hk') : ℕ) + 1, hq1'⟩ = r' :=
    V.perm.injective (Fin.ext (by
      rw [Equiv.apply_symm_apply]; dsimp only; rw [hp'_min, hp'_perm, hr'_perm]))
  have hsh : step5aShape γ' (minPermRow V U hS' hk')
      (V.perm.symm ⟨(V.perm (minPermRow V U hS' hk') : ℕ) + 1, hq1'⟩) hr2' = γ := by
    refine List.ext_getElem (by simp [hlenU]) fun a ha1 ha2 ↦ PNat.eq ?_
    rw [val_getElem_step5aShape]; simp only [hp''_eq]; simp only [hp'_min, p', r']
    by_cases hap : a = p_row.1
    · rw [ite_eq_left hap]; subst hap; simp [γ', val_getElem_step5aShape, Fin.val_ne_of_ne hpr]
    · rw [ite_eq_right hap]; by_cases har : a = r.1
      · rw [ite_eq_left har]; subst har
        simp only [Fin.getElem_fin, γ', val_getElem_step5aShape, ite_true]
        have := hr2; simp only [hr_eq, Fin.getElem_fin] at this; omega
      · rw [ite_eq_right har]
        simp only [γ', val_getElem_step5aShape, ite_eq_right har, ite_eq_right hap]
  refine (weightedPair_ext hsh.symm (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)).symm
  · dsimp only at i₁
    rw [step5aTHC_perm_ite V _ _ hr2' _ _ rfl (by rw [Equiv.apply_symm_apply]) i₂]
    simp only [← hi12]; simp only [hp''_eq]; simp only [hp'_min, hp'_perm, p', r']
    by_cases hip : i₁.1 = p_row.1
    · rw [ite_eq_left hip, show i₁ = p_row from Fin.ext hip, hpermp]
    · rw [ite_eq_right hip]; by_cases hir : i₁.1 = r.1
      · rw [ite_eq_left hir, show i₁ = r from Fin.ext hir, hq₀_eq]
      · rw [ite_eq_right hir, step5aTHC_perm_ite T r p_row hr2 q₀ hq1 rfl hpermp ⟨i₁.1, _⟩,
          ite_eq_right hir, ite_eq_right hip]
  · dsimp only at i₁ j; rw [step5aTab_entry _ _ _ _ _ _ _ _ (hsh.symm ▸ i₁.2)
      (getElem_val_eq_of_eq hsh.symm i₁.2 ▸ j.2)]
    simp only [hp''_eq]; simp only [Fin.getElem_fin, val_getElem_step5aShape, r', hr_eq,
      ite_true]; rw [hr_get]; split_ifs with hcond
    · rw [congrArg₂ S.1 hcond.1 hcond.2, hlast]; simp only [length_step5aShape]; omega
    · have hjU : j.1 < ((step5aShape γ r p_row hr2)[i₁.1]'(hlenU.symm ▸ i₁.2)).val := by
        rw [val_getElem_step5aShape]; by_cases har : i₁.1 = r.1
        · rw [ite_eq_left har]; have hj2 := j.2; simp only [Fin.getElem_fin, har, hr_get] at hj2
          exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hj2) fun h ↦ hcond ⟨har, h⟩
        · rw [ite_eq_right har]; split_ifs with hap
          · have hj2 := j.2; simp only [Fin.getElem_fin, hap, hp_get] at hj2
            exact Nat.lt_succ_of_lt hj2
          · exact j.2
      rw [step5aTab_entry S r p_row hpr hr2 v hvm hp_le (hlenU.symm ▸ i₁.2) hjU,
        ite_eq_right fun h ↦ by
          have hj2 := j.2; simp only [Fin.getElem_fin, h.1, hp_get, h.2] at hj2
          exact lt_irrefl _ hj2]
private lemma branch5b_inv {n m : ℕ} (γ : List ℕ+) (hγ : γ ∈ NSym.compsOfWeight n)
    (T : THC γ) (S : BoundedIT m γ) (hδ : ∀ i, 0 ≤ T.delta i)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) ≠ tailSplitK T S - 1)
    (hlen1 : γ[minPermRow T S hSpos hk].val = 1) :
    let q := mkBranch5bPair γ hγ T S hδ hSpos hk hq hlen1
    (∀ i, 0 ≤ q.2.1.delta i) ∧ q.2.1.content = T.content ∧ q.2.1.sgn = -T.sgn ∧
      q.2.2.1.content = S.1.content ∧ tailSplitK q.2.1 q.2.2 = tailSplitK T S - 1 ∧
      ∀ hδ' hS' hk', psiStep q hδ' hS' hk' = ⟨⟨γ, hγ⟩, T, S⟩ := by
  dsimp only [mkBranch5bPair]
  let k := tailSplitK T S; have hk_eq : tailSplitK T S = k := rfl
  have hk_le : k ≤ γ.length := tailSplitK_le T S; let k₁ := k - 1
  have hk1_lt : k₁ < k := Nat.sub_lt hk Nat.one_pos; let v := m - γ.length + k₁
  have hv_eq : v = m - γ.length + k₁ := rfl; have hvm : v < m := target_lt_m T S hk
  have hm : γ.length ≤ m := length_le_of_boundedIT S
  have hlast := last_entry_eq_of_mem_rowsContaining hk (minPermRow_mem T S hSpos hk)
  have h5b := step5b_row_eq_and_perm_eq hδ hSpos hk hq hlen1
  have hk1_pos : 0 < k₁ := by omega
  have hk₁ : k₁ < γ.length := hk1_lt.trans_le hk_le
  have hrk₁ : (⟨k₁, hk₁⟩ : Fin γ.length) = minPermRow T S hSpos hk := Fin.ext h5b.1.symm
  have hpermr : (T.perm ⟨k₁, hk₁⟩ : ℕ) = k₁ - 1 := by rw [hrk₁, h5b.2.1]; omega
  have hγ1 : γ[k₁].val = 1 := (congrArg (fun x : Fin γ.length ↦ γ[x].val) hrk₁).trans hlen1
  have hvk1 : S.1 k₁ 0 = v := by rw [h5b.1, hlen1, Nat.sub_self] at hlast; exact hlast
  let p_row : Fin γ.length := T.perm.symm ⟨k₁, hk₁⟩
  have hpermp : (T.perm p_row : ℕ) = k₁ := by simp [p_row]
  have hp_lt : p_row.1 < k₁ := Nat.lt_of_le_of_ne
    (Nat.le_pred_of_lt (symm_lt_tailSplitK T S hk1_lt)) fun h ↦ by
      have := congrArg (fun x ↦ (T.perm x : ℕ)) (show p_row = ⟨k₁, hk₁⟩ from Fin.ext h); omega
  have hp_le (j : ℕ) (hj : j < γ[p_row].val) : S.1 p_row.1 j ≤ v := entry_le_target_of_lt_tailSplitK
    (symm_lt_tailSplitK T S hk1_lt) (mem_compDiagramList.mpr ⟨p_row.2, hj⟩)
  have hfix (i : Fin γ.length) (hi : k₁ < i.1) := (isTailFixed_tailSplitK T S i (by omega)).1
  let γ' := step5bShape γ k₁ p_row; set V := step5bTHC T k₁ hk₁ p_row hfix hpermr hk1_pos
  set U := step5bTab S k₁ hk₁ p_row hp_lt v hvm hp_le
  have hlenS : (step5bShape γ k₁ p_row).length = γ.length - 1 := length_step5bShape ..
  have hlenU : γ'.length = γ.length - 1 := hlenS
  have hV := step5bTHC_delta_and_sgn T k₁ hk₁ p_row hp_lt hfix hpermr hpermp hk1_pos hγ1 hδ
  let p' : Fin γ'.length := ⟨p_row.1, by omega⟩
  have hp'_val : ((step5bShape γ k₁ p_row)[p'.1]'p'.2).val = γ[p_row].val + 1 := by
    simp [p', val_getElem_step5bShape, hp_lt]
  have hp'_perm : (V.perm p' : ℕ) = k₁ - 1 :=
    (step5bTHC_perm_eq T k₁ hk₁ p_row hfix hpermr hk1_pos hpermp p').trans (ite_eq_left rfl)
  have hp'_last : U.1 p'.1 γ[p_row].val = v := by
    rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le p'.2 (by omega),
      ite_eq_left hp_lt, ite_eq_left ⟨rfl, rfl⟩]
  have htail : tailSplitK V U = k₁ := by
    refine tailSplitK_eq_of_spec V U (fun i hi ↦ ?_) (fun _ hfk ↦ ?_)
    · have hi1 : i.1 + 1 < γ.length := by have := i.2; omega
      have htf := isTailFixed_tailSplitK T S ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
      refine ⟨by rw [step5bTHC_perm_eq T k₁ hk₁ p_row hfix hpermr hk1_pos hpermp i,
          ite_eq_right (by omega), ite_eq_right (not_lt.mpr hi)], fun j ↦ ?_, fun i' hi' j hv' ↦ ?_⟩
      · have hjγ : j.1 < γ[i.1 + 1].val := by
          have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step5bShape] at hj0
          rw [ite_eq_right (not_lt.mpr hi)] at hj0; exact hj0
        rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le i.2 j.2, ite_eq_right (not_lt.mpr hi)]
        have := htf.2.1 ⟨j.1, hjγ⟩; dsimp at this; omega
      · rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le i'.2 j.2] at hv'
        have := i'.2; by_cases hik' : i'.1 < k₁
        · rw [ite_eq_left hik'] at hv'; by_cases hc : i'.1 = p_row.1 ∧ j.1 = γ[p_row].val
          · rw [ite_eq_left hc] at hv'; omega
          · rw [ite_eq_right hc] at hv'
            have hjγ : j.1 < γ[i'.1].val := by
              have hj0 := j.2
              simp only [Fin.getElem_fin, val_getElem_step5bShape, ite_eq_left hik'] at hj0
              by_cases h2 : i'.1 = p_row.1 <;> simp_all only [Fin.getElem_fin, ↓reduceIte]
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj0) fun h ↦ hc ⟨trivial, h⟩
            have hle := entry_le_target_of_lt_tailSplitK (T := T) (S := S)
              (hk_eq ▸ hik'.trans hk1_lt) (mem_compDiagramList.mpr ⟨hik'.trans hk₁, hjγ⟩)
            simp only [length_step5bShape] at hv'
            change S.1 i'.1 j.1 ≤ m - γ.length + (k - 1) at hle; omega
        · rw [ite_eq_right hik'] at hv'
          have hjγ : j.1 < γ[i'.1 + 1].val := by
            have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step5bShape] at hj0
            rw [ite_eq_right hik'] at hj0; exact hj0
          exact htf.2.2 ⟨i'.1 + 1, by omega⟩
            (Fin.ne_of_val_ne (by have := Fin.val_ne_of_ne hi'; dsimp; omega))
            ⟨j.1, hjγ⟩ (by dsimp only; rw [hv']; omega)
    · let ik : Fin γ'.length := ⟨k₁ - 1, by omega⟩; have htf := hfk ik le_rfl
      have hvU_ik : m - γ'.length + ik.1 = v := by dsimp [ik]; omega
      by_cases hpik : p' = ik
      · have h0 := htf.2.1 ⟨0, γ'[ik].pos⟩
        have hp0 : U.1 p'.1 0 = S.1 p_row.1 0 := by
          rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le p'.2 γ'[p'].pos, ite_eq_left hp_lt,
            ite_eq_right fun h ↦ ne_of_gt γ[p_row].pos h.2.symm]
        have heq0 : U.1 p'.1 0 = U.1 ik.1 0 := congrArg (U.1 · 0) (congrArg Fin.val hpik)
        have hfc := S.1.firstCol_strict hp_lt (firstCol_mem_compDiagramList hk₁)
        dsimp [ik] at h0 heq0; omega
      · exact htf.2.2 p' hpik ⟨γ[p_row].val, by
          change γ[p_row].val < γ'[p'.1].val; rw [hp'_val]; omega⟩
          (hp'_last.trans hvU_ik.symm)
  refine ⟨hV.1, hV.2.1, hV.2.2, content_step5bTab _ _ _ _ _ _ _ _ hγ1 hvk1, htail,
    fun hδ' hS' hk' ↦ ?_⟩
  have hvU_eq : m - γ'.length + (tailSplitK V U - 1) = v := by omega
  have hp'_mem : p' ∈ rowsContaining U (m - γ'.length + (tailSplitK V U - 1)) := by
    rw [hvU_eq, mem_rowsContaining]; exact ⟨⟨γ[p_row].val, by
      change γ[p_row].val < γ'[p'.1].val; rw [hp'_val]; omega⟩, hp'_last⟩
  have hp'_min : minPermRow V U hS' hk' = p' := minPermRow_eq_of_mem hp'_mem fun i hi ↦ by
    by_cases hip : i = p'; · rw [hip]
    · exfalso
      have hi_lt : i.1 < k₁ := Nat.lt_of_lt_of_eq (row_lt_of_mem_rowsContaining hk' hi) htail
      have hip_val : i.1 ≠ p_row.1 := Fin.val_ne_of_ne hip
      rw [hvU_eq, mem_rowsContaining] at hi; rcases hi with ⟨j, hjv⟩
      rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le i.2 j.2, ite_eq_left hi_lt,
        ite_eq_right (fun h ↦ hip_val h.1)] at hjv
      have hjγ : j.1 < γ[i.1].val := by
        have hj0 := j.2; simp only [Fin.getElem_fin, val_getElem_step5bShape] at hj0
        rw [ite_eq_left hi_lt, ite_eq_right hip_val] at hj0; exact hj0
      let i₀ : Fin γ.length := ⟨i.1, hi_lt.trans hk₁⟩
      have hi₀_mem : i₀ ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1)) :=
        mem_rowsContaining.mpr ⟨⟨j.1, hjγ⟩, by omega⟩
      have hge := Fin.le_def.mp (perm_minPermRow_le (hSpos := hSpos) (hk := hk) hi₀_mem)
      have hlt := perm_lt_of_mem_rowsContaining hk hi₀_mem
      have hner : (T.perm i₀ : ℕ) ≠ k₁ - 1 := fun h ↦
        (ne_of_lt hi_lt) (congrArg Fin.val (T.perm.injective (Fin.ext (h.trans hpermr.symm))))
      have hnep : (T.perm i₀ : ℕ) ≠ k₁ := fun h ↦
        hip_val (congrArg Fin.val (T.perm.injective (Fin.ext (h.trans hpermp.symm))))
      rw [← hrk₁, hpermr] at hge; omega
  have hq' : (V.perm (minPermRow V U hS' hk') : ℕ) = tailSplitK V U - 1 := by
    rw [hp'_min, hp'_perm, htail]
  dsimp only [psiStep]; rw [dite_eq_left hq']; dsimp only [mkBranch4Pair]
  have hr2' : 2 ≤ γ'[minPermRow V U hS' hk'].val := (step4_row_ge_two_and_col0_lt hS' hk' hq').1
  have hsh : step4Shape γ' (tailSplitK V U) (tailSplitK_le V U) (minPermRow V U hS' hk') hr2' =
      γ := by
    refine List.ext_getElem (by simp [hlenU]; omega) fun a ha1 ha2 ↦ PNat.eq ?_
    rw [val_getElem_step4Shape]; simp only [htail, hp'_min, p']; by_cases hak : a < k₁
    · rw [dite_eq_left hak]; by_cases hap : a = p_row.1
      · rw [ite_eq_left hap]; subst hap; simp [γ', p', hp'_val]
      · rw [ite_eq_right hap]; simp only [γ', val_getElem_step5bShape, ite_eq_left hak,
          ite_eq_right hap]
    · rw [dite_eq_right hak]; by_cases heqk : a = k₁
      · rw [dite_eq_left heqk]; subst heqk; exact hγ1.symm
      · rw [dite_eq_right heqk]; simp only [γ', val_getElem_step5bShape,
          ite_eq_right (show ¬ a - 1 < k₁ by omega)]
        simp only [Nat.sub_add_cancel (show 1 ≤ a by omega)]
  refine (weightedPair_ext hsh.symm (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)).symm
  · dsimp only at i₁
    have hfixV : ∀ i : Fin γ'.length, tailSplitK V U ≤ i.1 → (V.perm i : ℕ) = i.1 :=
      fun i hi ↦ (isTailFixed_tailSplitK V U i hi).1
    rw [step4THC_perm_eq _ _ _ _ _ _ hfixV hq' i₂]; simp only [htail, hp'_min, p', ← hi12]
    by_cases hik : i₁.1 < k₁
    · rw [dite_eq_left hik]; by_cases hip : i₁.1 = p_row.1
      · rw [ite_eq_left hip, show i₁ = p_row from Fin.ext hip, hpermp]
      · rw [ite_eq_right hip, step5bTHC_perm_eq T k₁ hk₁ p_row hfix hpermr hk1_pos hpermp ⟨i₁.1, _⟩,
          ite_eq_right hip, ite_eq_left hik]
    · rw [dite_eq_right hik]; by_cases heqk : i₁.1 = k₁
      · rw [ite_eq_left heqk, show i₁ = ⟨k₁, hk₁⟩ from Fin.ext heqk, hpermr]
      · rw [ite_eq_right heqk, hfix i₁ (by omega)]
  · dsimp only at i₁ j; rw [step4Tab_entry _ _ _ _ _ _ _ _ _ _ _ (hsh.symm ▸ i₁.2)
      (getElem_val_eq_of_eq hsh.symm i₁.2 ▸ j.2)]; simp only [htail]; by_cases hik : i₁.1 < k₁
    · rw [ite_eq_left hik]; have hjU : j.1 < ((step5bShape γ k₁ p_row)[i₁.1]'(by omega)).val := by
        rw [val_getElem_step5bShape, ite_eq_left hik]; split_ifs with hap
        · have : i₁ = p_row := Fin.ext hap; subst this; have := j.2; omega
        · exact j.2
      rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le (by omega) hjU, ite_eq_left hik,
        ite_eq_right fun h ↦ by
          have : i₁ = p_row := Fin.ext h.1; subst this; exact (ne_of_lt j.2) h.2]
    · rw [ite_eq_right hik]; by_cases heqk : i₁.1 = k₁
      · rw [ite_eq_left heqk]; obtain rfl : i₁ = ⟨k₁, hk₁⟩ := Fin.ext heqk
        have hj0 : j.1 = 0 := by have := j.2; simp only [Fin.getElem_fin] at this; omega
        rw [hj0, hvk1]; simp only [length_step5bShape]; omega
      · rw [ite_eq_right heqk]
        have hjU : j.1 < ((step5bShape γ k₁ p_row)[i₁.1 - 1]'(by omega)).val := by
          rw [val_getElem_step5bShape, ite_eq_right (show ¬ i₁.1 - 1 < k₁ by omega)]
          simpa only [Fin.getElem_fin, Nat.sub_add_cancel (show 1 ≤ i₁.1 by omega)] using j.2
        rw [step5bTab_entry S k₁ hk₁ p_row hp_lt v hvm hp_le (by omega) hjU,
          ite_eq_right (by omega)]; exact congrArg (S.1 · j.1) (by omega)
theorem psiStep_spec {n m : ℕ} (p : WeightedTHCITPair n m) (hδ : ∀ i, 0 ≤ p.2.1.delta i)
    (hSpos : ∀ c : Fin m, 0 < p.2.2.1.content c) (hk : 0 < tailSplitK p.2.1 p.2.2) :
    let q := psiStep p hδ hSpos hk
    (∀ i, 0 ≤ q.2.1.delta i) ∧ q.2.1.content = p.2.1.content ∧ q.2.1.sgn = -p.2.1.sgn ∧
      q.2.2.1.content = p.2.2.1.content ∧ 0 < tailSplitK q.2.1 q.2.2 := by
  rcases p with ⟨⟨γ, hγ⟩, T, S⟩; dsimp only at hδ hSpos hk; dsimp only [psiStep]
  by_cases hq : (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 1
  · rw [dite_eq_left hq]; obtain ⟨h1, h2, h3, h4, h5, _⟩ := branch4_inv γ hγ T S hδ hSpos hk hq
    exact ⟨h1, h2, h3, h4, by omega⟩
  · rw [dite_eq_right hq]; by_cases hr2 : 2 ≤ γ[minPermRow T S hSpos hk].val
    · rw [dite_eq_left hr2]
      rcases branch5a_inv γ hγ T S hδ hSpos hk hq hr2 with ⟨h1, h2, h3, h4, h5, _⟩
      exact ⟨h1, h2, h3, h4, h5 ▸ hk⟩
    · rw [dite_eq_right hr2]; have hpos := γ[minPermRow T S hSpos hk].pos
      have h5b := step5b_row_eq_and_perm_eq hδ hSpos hk hq (by omega)
      rcases branch5b_inv γ hγ T S hδ hSpos hk hq (by omega) with ⟨h1, h2, h3, h4, h5, _⟩
      exact ⟨h1, h2, h3, h4, by omega⟩
theorem psiStep_involutive {n m : ℕ} (p : WeightedTHCITPair n m) (hδ : ∀ i, 0 ≤ p.2.1.delta i)
    (hSpos : ∀ c : Fin m, 0 < p.2.2.1.content c) (hk : 0 < tailSplitK p.2.1 p.2.2) {hδ' hS' hk'} :
    psiStep (psiStep p hδ hSpos hk) hδ' hS' hk' = p := by
  rcases p with ⟨⟨γ, hγ⟩, T, S⟩; dsimp only at hδ hSpos hk
  by_cases hq : (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 1
  · revert hδ' hS' hk'; rw [show psiStep ⟨⟨γ, hγ⟩, T, S⟩ hδ hSpos hk = _ from dite_eq_left hq]
    exact (branch4_inv γ hγ T S hδ hSpos hk hq).2.2.2.2.2 _ _ _
  · by_cases hr2 : 2 ≤ γ[minPermRow T S hSpos hk].val
    · revert hδ' hS' hk'
      rw [show psiStep ⟨⟨γ, hγ⟩, T, S⟩ hδ hSpos hk = _ from
        (dite_eq_right hq).trans (dite_eq_left hr2)]
      exact (branch5a_inv γ hγ T S hδ hSpos hk hq hr2).2.2.2.2.2 _ _ _
    · have h1 : γ[minPermRow T S hSpos hk].val = 1 := by
        have := γ[minPermRow T S hSpos hk].pos; omega
      revert hδ' hS' hk'; rw [show psiStep ⟨⟨γ, hγ⟩, T, S⟩ hδ hSpos hk = _ from
        (dite_eq_right hq).trans (dite_eq_right hr2)]
      exact (branch5b_inv γ hγ T S hδ hSpos hk hq h1).2.2.2.2.2 _ _ _
end PsiStep

/-! ### Involution `psiPair`, `psi`, and Combinatorial $\tilde{K}^{-1}\tilde{K} = I$ -/
section InvolutionPsi
/-- Pair-level sign-reversing involution fixing pairs with `tailSplitK = 0` or invalid
invariants. -/
noncomputable def psiPair {n m : ℕ} (p : WeightedTHCITPair n m) : WeightedTHCITPair n m :=
  if h : (∀ i, 0 ≤ p.2.1.delta i) ∧ (∀ c : Fin m, 0 < p.2.2.1.content c) ∧
      0 < tailSplitK p.2.1 p.2.2 then psiStep p h.1 h.2.1 h.2.2 else p
theorem psiPair_of_tailSplitK_eq_zero {n m : ℕ} {p : WeightedTHCITPair n m}
    (hk0 : tailSplitK p.2.1 p.2.2 = 0) : psiPair p = p :=
  dite_eq_right fun h ↦ by have := h.2.2; omega
theorem psiPair_of_pos {n m : ℕ} {p : WeightedTHCITPair n m} (hδ : ∀ i, 0 ≤ p.2.1.delta i)
    (hSpos : ∀ c : Fin m, 0 < p.2.2.1.content c) (hk : 0 < tailSplitK p.2.1 p.2.2) :
    psiPair p = psiStep p hδ hSpos hk ∧ (psiPair p).2.1.content = p.2.1.content ∧
      (psiPair p).2.1.sgn = -p.2.1.sgn ∧ (psiPair p).2.2.1.content = p.2.2.1.content ∧
      (∀ i, 0 ≤ (psiPair p).2.1.delta i) ∧ 0 < tailSplitK (psiPair p).2.1 (psiPair p).2.2 := by
  have hp : psiPair p = psiStep p hδ hSpos hk := dite_eq_left ⟨hδ, hSpos, hk⟩
  rcases psiStep_spec p hδ hSpos hk with ⟨h1, h2, h3, h4, h5⟩
  rw [hp]; exact ⟨rfl, h2, h3, h4, h1, h5⟩
theorem psiPair_involutive {n m : ℕ} : Function.Involutive (psiPair (n := n) (m := m)) := fun p ↦ by
  by_cases h : (∀ i, 0 ≤ p.2.1.delta i) ∧ (∀ c : Fin m, 0 < p.2.2.1.content c) ∧
      0 < tailSplitK p.2.1 p.2.2
  · have hp1 : psiPair p = psiStep p h.1 h.2.1 h.2.2 := dite_eq_left h
    rcases psiStep_spec p h.1 h.2.1 h.2.2 with ⟨hδ', _, _, hUc, hk'⟩
    rw [hp1, (psiPair_of_pos hδ' (fun c ↦ by rw [hUc]; exact h.2.1 c) hk').1]
    exact psiStep_involutive p h.1 h.2.1 h.2.2
  · have hp0 : psiPair p = p := dite_eq_right h; rw [hp0, hp0]
theorem psiPair_mem_pairSetKInvK {α β : List ℕ+}
    {p : WeightedTHCITPair (NSym.compWeight α) β.length} (hp : p ∈ pairSetKInvK α β) :
    psiPair p ∈ pairSetKInvK α β := by
  rcases Nat.eq_zero_or_pos (tailSplitK p.2.1 p.2.2) with hk0 | hk
  · rwa [psiPair_of_tailSplitK_eq_zero hk0]
  · rcases mem_pairSetKInvK.mp hp with ⟨hT, hS⟩; rcases (mem_thcSet_iff α _ _).mp hT with ⟨hδ, hTc⟩
    rcases psiPair_of_pos hδ (fun c ↦ (mem_itFinset.mp hS c) ▸ β[c].pos) hk with
      ⟨_, hVc, _, hUc, hVδ, _⟩
    exact mem_pairSetKInvK.mpr ⟨(mem_thcSet_iff α _ _).mpr ⟨hVδ, hVc.trans hTc⟩,
      mem_itFinset.mpr fun c ↦ by rw [hUc]; exact mem_itFinset.mp hS c⟩
/-- Composition-indexed sign-reversing involution $\psi_{\alpha,\beta}$ on $C_{\alpha,\beta}$. -/
noncomputable def psi (α β : List ℕ+) (p : WeightedTHCITPair (NSym.compWeight α) β.length) :
    WeightedTHCITPair (NSym.compWeight α) β.length := by
  classical exact if p ∈ pairSetKInvK α β then psiPair p else p
theorem psi_of_mem_pairSetKInvK {α β : List ℕ+}
    {p : WeightedTHCITPair (NSym.compWeight α) β.length} (hp : p ∈ pairSetKInvK α β) :
    psi α β p = psiPair p := by classical exact ite_eq_left hp
theorem psi_of_notMem_pairSetKInvK {α β : List ℕ+}
    {p : WeightedTHCITPair (NSym.compWeight α) β.length} (hp : p ∉ pairSetKInvK α β) :
    psi α β p = p := by classical exact ite_eq_right hp
theorem psi_mem_pairSetKInvK {α β : List ℕ+}
    {p : WeightedTHCITPair (NSym.compWeight α) β.length} (hp : p ∈ pairSetKInvK α β) :
    psi α β p ∈ pairSetKInvK α β := by
  rw [psi_of_mem_pairSetKInvK hp]; exact psiPair_mem_pairSetKInvK hp
theorem psi_self {α : List ℕ+} {p : WeightedTHCITPair (NSym.compWeight α) α.length}
    (hp : p ∈ pairSetKInvK α α) : psi α α p = p := by
  rw [psi_of_mem_pairSetKInvK hp,
    psiPair_of_tailSplitK_eq_zero ((tailSplitK_eq_zero_iff_mem hp).mpr rfl)]
theorem psi_sgn {α β : List ℕ+} {p : WeightedTHCITPair (NSym.compWeight α) β.length}
    (hp : p ∈ pairSetKInvK α β) (hne : α ≠ β) : (psi α β p).2.1.sgn = -p.2.1.sgn := by
  rw [psi_of_mem_pairSetKInvK hp]; rcases mem_pairSetKInvK.mp hp with ⟨hT, hS⟩
  exact (psiPair_of_pos ((mem_thcSet_iff α _ _).mp hT).1 (fun c ↦ (mem_itFinset.mp hS c) ▸ β[c].pos)
    (Nat.pos_of_ne_zero fun h ↦ hne ((tailSplitK_eq_zero_iff_mem hp).mp h))).2.2.1
theorem psi_involutive (α β : List ℕ+) : Function.Involutive (psi α β) := fun p ↦ by
  by_cases hp : p ∈ pairSetKInvK α β
  · rw [psi_of_mem_pairSetKInvK (psi_mem_pairSetKInvK hp), psi_of_mem_pairSetKInvK hp,
      psiPair_involutive p]
  · rw [psi_of_notMem_pairSetKInvK hp, psi_of_notMem_pairSetKInvK hp]
theorem sum_sgn_pairSetKInvK_eq_ite (α β : List ℕ+) :
    ∑ p ∈ pairSetKInvK α β, (p.2.1.sgn : ℤ) = if α = β then 1 else 0 := by
  by_cases hab : α = β; · subst hab; rw [ite_eq_left rfl, sum_sgn_pairSetKInvK_self]
  · rw [ite_eq_right hab]; simpa using Combinatorics.sum_sign_eq_zero_of_involutive (R := ℤ)
      (s := pairSetKInvK α β) (sgn := fun p ↦ p.2.1.sgn) (psi α β)
      (fun _ ↦ psi_mem_pairSetKInvK) (fun _ _ ↦ psi_involutive α β _) (fun _ hx ↦ psi_sgn hx hab)
theorem combinatorial_th_two {n : ℕ} {α β : List ℕ+} (hβ : NSym.compWeight β = n) :
    ∑ γ ∈ NSym.compsOfWeight n, (∑ T ∈ thcSet β γ, (T.sgn : ℤ)) * (itCard γ α : ℤ) =
      if β = α then 1 else 0 := by
  subst hβ; exact (sum_sgn_pairSetKInvK_eq β α).symm.trans (sum_sgn_pairSetKInvK_eq_ite β α)
end InvolutionPsi

/-! ### Concrete Witnesses -/
section Witnesses
private lemma mkBoundedITFromRows_val {m : ℕ} {γ : List ℕ+} {rows : Fin γ.length → List ℕ}
    {hlen hsort hcol0 hbd} (i j : ℕ) : (mkBoundedITFromRows m γ rows hlen hsort hcol0 hbd).1 i j =
      if h : i < γ.length then if j < (γ[i]'h).val then (rows ⟨i, h⟩).getD j 0 else 0 else 0 := by
  by_cases hi : i < γ.length
  · rw [dite_eq_left hi]; by_cases hj : j < (γ[i]'hi).val
    · rw [ite_eq_left hj]; exact mkBoundedITFromRows_getD ⟨i, hi⟩ ⟨j, hj⟩
    · rw [ite_eq_right hj, ImmaculateTableau.zeros _ fun hm ↦ hj (mem_compDiagramList.mp hm).2]
  · rw [dite_eq_right hi, ImmaculateTableau.zeros _ fun hm ↦ hi (mem_compDiagramList.mp hm).1]
/-- Input bounded immaculate tableau `S` of shape `[4, 3, 4]` for the first worked example. -/
def exKInvKTab : BoundedIT 6 [(4 : ℕ+), 3, 4] :=
  mkBoundedITFromRows 6 [(4 : ℕ+), 3, 4] ![[0, 0, 1, 5], [1, 2, 4], [3, 3, 5, 5]] (by decide)
    (by decide) (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide) (by decide)
/-- Output bounded immaculate tableau `U` of shape `[4, 4, 3]` for the first worked example. -/
def exKInvKOutTab : BoundedIT 6 [(4 : ℕ+), 4, 3] :=
  mkBoundedITFromRows 6 [(4 : ℕ+), 4, 3] ![[0, 0, 1, 5], [1, 2, 4, 5], [3, 3, 5]] (by decide)
    (by decide) (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide) (by decide)
theorem exKInvK_spec :
    let α : List ℕ+ := [(6 : ℕ+), 3, 2]; let β : List ℕ+ := [(2 : ℕ+), 2, 1, 2, 1, 3]
    let γ : List ℕ+ := [(4 : ℕ+), 3, 4]; let γ' : List ℕ+ := [(4 : ℕ+), 4, 3]
    let T : THC γ := permToTHC _ (Equiv.swap (0 : Fin 3) 2)
    let V : THC γ' := permToTHC _ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2)
    let p₀ : WeightedTHCITPair (NSym.compWeight α) β.length :=
      ⟨⟨γ, NSym.mem_compsOfWeight_iff.mpr rfl⟩, T, exKInvKTab⟩
    let p₁ : WeightedTHCITPair (NSym.compWeight α) β.length :=
      ⟨⟨γ', NSym.mem_compsOfWeight_iff.mpr rfl⟩, V, exKInvKOutTab⟩
    p₀ ∈ pairSetKInvK α β ∧ psi α β p₀ = p₁ ∧ V.sgn = -T.sgn := by
  intro α β γ γ' T V p₀ p₁
  have hTp (i : Fin 3) : (T.perm i : ℕ) = [2, 1, 0].getD i.1 0 := by
    dsimp [T]; rw [perm_permToTHC]; fin_cases i <;> decide
  have hTmem : T ∈ thcSet α γ := (mem_thcSet_iff α γ T).mpr
    ⟨fun i ↦ by rw [T.delta_eq, hTp i]; fin_cases i <;> decide,
     by rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
          show List.ofFn T.delta = [T.delta 0, T.delta 1, T.delta 2] from rfl]
        simp only [T.delta_eq, hTp]; decide⟩
  have hSmem : exKInvKTab ∈ itFinset γ β := mem_itFinset.mpr fun c ↦ by
    rw [content_eq_sum_count_tabRowList, show (∑ i : Fin γ.length, _) =
      ∑ i : Fin 3, (tabRowList exKInvKTab.1 i).count c.1 from rfl, Fin.sum_univ_three]
    simp only [exKInvKTab, tabRowList_mkBoundedITFromRows]; fin_cases c <;> decide
  have hp₀ : p₀ ∈ pairSetKInvK α β := mem_pairSetKInvK.mpr ⟨hTmem, hSmem⟩
  have hk_eq : tailSplitK T exKInvKTab = 3 := tailSplitK_eq_of_spec T exKInvKTab
    (fun i hi ↦ absurd hi (not_le_of_gt i.2)) fun _ hfk ↦ by
      have := (hfk (2 : Fin 3) le_rfl).1; rw [hTp 2] at this; exact absurd this (by decide)
  have hk : 0 < tailSplitK T exKInvKTab := by rw [hk_eq]; decide
  have hSpos (c : Fin β.length) : 0 < exKInvKTab.1.content c :=
    (mem_itFinset.mp hSmem c) ▸ β[c].pos
  have hr_eq : minPermRow T exKInvKTab hSpos hk = 2 := minPermRow_eq_of_mem (by
      rw [hk_eq, mem_rowsContaining]; exact ⟨⟨2, by decide⟩, by
        rw [exKInvKTab, mkBoundedITFromRows_val]; decide⟩)
    fun i _ ↦ by rw [Fin.le_def, hTp 2, hTp i]; fin_cases i <;> decide
  have hnq : (T.perm (minPermRow T exKInvKTab hSpos hk) : ℕ) ≠ tailSplitK T exKInvKTab - 1 := by
    rw [hr_eq, hTp 2, hk_eq]; decide
  have hr2 : 2 ≤ γ[minPermRow T exKInvKTab hSpos hk].val := by
    simp only [hr_eq]; exact show 2 ≤ ([(4 : ℕ+), 3, 4][(2 : Fin 3)]).val from by decide
  have hpsi : psi α β p₀ = p₁ := by
    rw [psi_of_mem_pairSetKInvK hp₀,
      (psiPair_of_pos (p := p₀) ((mem_thcSet_iff α γ T).mp hTmem).1 hSpos hk).1]
    change psiStep ⟨⟨γ, _⟩, T, exKInvKTab⟩ _ _ _ = ⟨⟨γ', _⟩, V, exKInvKOutTab⟩
    dsimp only [psiStep]; rw [dite_eq_right hnq, dite_eq_left hr2]; dsimp only [mkBranch5aPair]
    have hq1_ex : (T.perm (minPermRow T exKInvKTab hSpos hk) : ℕ) + 1 < γ.length := by
      rw [hr_eq, hTp 2]; decide
    have hp_row : T.perm.symm ⟨(T.perm (minPermRow T exKInvKTab hSpos hk) : ℕ) + 1, hq1_ex⟩ = 1 :=
      T.perm.injective (Fin.ext (by
        rw [Equiv.apply_symm_apply]; dsimp; rw [hr_eq, hTp 2, hTp 1]; decide))
    have hsh : step5aShape γ (minPermRow T exKInvKTab hSpos hk) (T.perm.symm ⟨(T.perm
        (minPermRow T exKInvKTab hSpos hk) : ℕ) + 1, hq1_ex⟩) hr2 = γ' := List.ext_getElem
        (by simp [γ, γ']) fun a ha1 ha2 ↦ PNat.eq <| by
      rw [val_getElem_step5aShape]; simp only [hp_row]; simp only [hr_eq]
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by dsimp [γ'] at ha2; omega) with rfl | rfl | rfl <;> rfl
    refine (weightedPair_ext hsh.symm (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)).symm
    · rw [step5aTHC_perm_ite _ _ _ _ _ _ rfl (by rw [Equiv.apply_symm_apply]) i₂]
      dsimp [V]; rw [perm_permToTHC]; simp only [hp_row]; simp only [← hi12, hr_eq, hTp]
      fin_cases i₁ <;> decide
    · dsimp only at i₁ j; rw [step5aTab_entry _ _ _ _ _ _ _ _ (hsh.symm ▸ i₁.2)
        (getElem_val_eq_of_eq hsh.symm i₁.2 ▸ j.2), hk_eq]; simp only [hp_row]
      rw [show γ[(1 : Fin γ.length)].val = 3 from rfl, show ((1 : Fin γ.length) : ℕ) = 1 from rfl]
      simp only [exKInvKOutTab, exKInvKTab, mkBoundedITFromRows_val]
      fin_cases i₁ <;> fin_cases j <;> decide
  exact ⟨hp₀, hpsi, (congrArg (fun q ↦ q.2.1.sgn) hpsi).symm.trans (psi_sgn hp₀ (by decide))⟩
/-- Input bounded immaculate tableau `S` of shape `[4, 3, 3, 2, 3]` for the second example. -/
def exKInvK2Tab : BoundedIT 8 [(4 : ℕ+), 3, 3, 2, 3] :=
  mkBoundedITFromRows 8 [(4 : ℕ+), 3, 3, 2, 3]
    ![[0, 0, 1, 1], [1, 2, 4], [3, 5, 5], [6, 6], [7, 7, 7]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide) (by decide)
/-- Output bounded immaculate tableau `U` of shape `[4, 3, 2, 1, 2, 3]` for the second example. -/
def exKInvK2OutTab : BoundedIT 8 [(4 : ℕ+), 3, 2, 1, 2, 3] :=
  mkBoundedITFromRows 8 [(4 : ℕ+), 3, 2, 1, 2, 3]
    ![[0, 0, 1, 1], [1, 2, 4], [3, 5], [5], [6, 6], [7, 7, 7]] (by decide) (by decide)
    (fun i₁ i₂ h ↦ by revert h; fin_cases i₁ <;> fin_cases i₂ <;> decide) (by decide)
theorem exKInvK2_spec :
    let α : List ℕ+ := [(5 : ℕ+), 2, 3, 2, 3]; let β : List ℕ+ := [(2 : ℕ+), 3, 1, 1, 1, 2, 2, 3]
    let γ : List ℕ+ := [(4 : ℕ+), 3, 3, 2, 3]; let γ' : List ℕ+ := [(4 : ℕ+), 3, 2, 1, 2, 3]
    let T : THC γ := permToTHC _ (Equiv.swap (0 : Fin 5) 1)
    let V : THC γ' := permToTHC _ (Equiv.swap (2 : Fin 6) 3 * Equiv.swap (0 : Fin 6) 1)
    let p₀ : WeightedTHCITPair (NSym.compWeight α) β.length :=
      ⟨⟨γ, NSym.mem_compsOfWeight_iff.mpr rfl⟩, T, exKInvK2Tab⟩
    let p₁ : WeightedTHCITPair (NSym.compWeight α) β.length :=
      ⟨⟨γ', NSym.mem_compsOfWeight_iff.mpr rfl⟩, V, exKInvK2OutTab⟩
    p₀ ∈ pairSetKInvK α β ∧ psi α β p₀ = p₁ ∧ V.sgn = -T.sgn := by
  intro α β γ γ' T V p₀ p₁
  have hTp (i : Fin 5) : (T.perm i : ℕ) = [1, 0, 2, 3, 4].getD i.1 0 := by
    dsimp [T]; rw [perm_permToTHC]; fin_cases i <;> decide
  have hTmem : T ∈ thcSet α γ := (mem_thcSet_iff α γ T).mpr
    ⟨fun i ↦ by rw [T.delta_eq, hTp i]; fin_cases i <;> decide,
     by rw [TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
          show List.ofFn T.delta = [T.delta 0, T.delta 1, T.delta 2, T.delta 3, T.delta 4] from rfl]
        simp only [T.delta_eq, hTp]; decide⟩
  have hSmem : exKInvK2Tab ∈ itFinset γ β := mem_itFinset.mpr fun c ↦ by
    rw [content_eq_sum_count_tabRowList, show (∑ i : Fin γ.length, _) =
      ∑ i : Fin 5, (tabRowList exKInvK2Tab.1 i).count c.1 from rfl, Fin.sum_univ_five]
    simp only [exKInvK2Tab, tabRowList_mkBoundedITFromRows]; fin_cases c <;> decide
  have hp₀ : p₀ ∈ pairSetKInvK α β := mem_pairSetKInvK.mpr ⟨hTmem, hSmem⟩
  have hk_eq : tailSplitK T exKInvK2Tab = 3 := tailSplitK_eq_of_spec T exKInvK2Tab
    (fun i hi ↦ by
      fin_cases i <;> try exact absurd hi (by decide)
      all_goals refine ⟨by rw [hTp]; decide,
        fun j ↦ by rw [exKInvK2Tab, mkBoundedITFromRows_val]; dsimp [γ]; fin_cases j <;> decide,
        fun i' hi' j ↦ by
          rw [exKInvK2Tab, mkBoundedITFromRows_val]; dsimp [γ]; revert hi'
          fin_cases i' <;> intro hi' <;> first | exact absurd rfl hi' | (fin_cases j <;> decide)⟩)
    fun _ hfk ↦ by
      have h20 := (hfk (2 : Fin 5) le_rfl).2.1 ⟨0, by decide⟩
      rw [exKInvK2Tab, mkBoundedITFromRows_val] at h20; exact absurd h20 (by decide)
  have hk : 0 < tailSplitK T exKInvK2Tab := by rw [hk_eq]; decide
  have hSpos (c : Fin β.length) : 0 < exKInvK2Tab.1.content c :=
    (mem_itFinset.mp hSmem c) ▸ β[c].pos
  have hr_eq : minPermRow T exKInvK2Tab hSpos hk = 2 := minPermRow_eq_of_mem (by
      rw [hk_eq, mem_rowsContaining]; exact ⟨⟨1, by decide⟩, by
        rw [exKInvK2Tab, mkBoundedITFromRows_val]; decide⟩)
    fun i hi ↦ by
      rw [hk_eq, mem_rowsContaining] at hi; rcases hi with ⟨j, hj⟩
      rw [exKInvK2Tab, mkBoundedITFromRows_val] at hj; rw [Fin.le_def, hTp 2, hTp i]
      dsimp [γ] at j hj ⊢; revert j hj; fin_cases i <;> intro j <;> fin_cases j <;> decide
  have hq : (T.perm (minPermRow T exKInvK2Tab hSpos hk) : ℕ) = tailSplitK T exKInvK2Tab - 1 := by
    rw [hr_eq, hTp 2, hk_eq]; decide
  have hpsi : psi α β p₀ = p₁ := by
    rw [psi_of_mem_pairSetKInvK hp₀,
      (psiPair_of_pos (p := p₀) ((mem_thcSet_iff α γ T).mp hTmem).1 hSpos hk).1]
    change psiStep ⟨⟨γ, _⟩, T, exKInvK2Tab⟩ _ _ _ = ⟨⟨γ', _⟩, V, exKInvK2OutTab⟩
    dsimp only [psiStep]; rw [dite_eq_left hq]; dsimp only [mkBranch4Pair]
    have hr2' : 2 ≤ γ[minPermRow T exKInvK2Tab hSpos hk].val :=
      (step4_row_ge_two_and_col0_lt hSpos hk hq).1
    have hsh : step4Shape γ (tailSplitK T exKInvK2Tab) (tailSplitK_le T exKInvK2Tab)
        (minPermRow T exKInvK2Tab hSpos hk) hr2' = γ' := List.ext_getElem (by simp [γ, γ']) fun
        a ha1 ha2 ↦ PNat.eq <| by
      rw [val_getElem_step4Shape]; simp only [hk_eq, hr_eq]
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 by dsimp [γ'] at ha2; omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine (weightedPair_ext hsh.symm (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)).symm
    · have hfix (i : Fin γ.length) (hi : tailSplitK T exKInvK2Tab ≤ i.1) : (T.perm i : ℕ) = i.1 :=
        (isTailFixed_tailSplitK T exKInvK2Tab i hi).1
      have hi2 : i₂ = ⟨i₁.1, by dsimp [γ, γ'] at i₁ ⊢; simp⟩ := Fin.ext hi12.symm
      subst hi2; rw [step4THC_perm_eq _ _ _ _ _ _ hfix hq]; dsimp [V]; rw [perm_permToTHC]
      simp only [hk_eq, hr_eq]; (fin_cases i₁ <;> simp only [hTp]) <;> decide
    · dsimp only at i₁ j; rw [step4Tab_entry _ _ _ _ _ _ _ _ _ _ _ (hsh.symm ▸ i₁.2)
        (getElem_val_eq_of_eq hsh.symm i₁.2 ▸ j.2), hk_eq]
      simp only [exKInvK2OutTab, exKInvK2Tab, mkBoundedITFromRows_val]
      dsimp [β, γ, γ']; fin_cases i₁ <;> fin_cases j <;> decide
  exact ⟨hp₀, hpsi, (congrArg (fun q ↦ q.2.1.sgn) hpsi).symm.trans (psi_sgn hp₀ (by decide))⟩
end Witnesses
end Papers.arxiv_2511_18156
