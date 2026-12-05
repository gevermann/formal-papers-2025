module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_17227.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Read-Once Formulas: Exact Degree and Weighted Span Program

Formalization of the algebraic structure of read-once Boolean formulas over `{AND, OR, NOT}` for
**Corollary 5.3 (`coro:for_readonce`)** in Section 5 (`contents/hybrid.tex:62-78`) of
arXiv:2511.17227:
- `ReadOnceTree` and `ReadOnceFormula n`;
- `readOnce_degree_eq` (`[ABKRT21, Lemma 27]`): every `n`-variable read-once formula has full
  Fourier degree `realDegree F.evalSign = n`;
- `exists_readOnce_span_program`: recursive series-parallel weighted span program with canonical
  target vector `e₀` and both positive and negative witness sizes at most `√n`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix

/-! ### Read-once Boolean formulas -/

/-- A Boolean formula tree over `AND`, `OR`, and `NOT` gates with leaves labeled in `α`. -/
inductive ReadOnceTree (α : Type*) where
  /-- Variable leaf. -/
  | var (i : α)
  /-- Logical negation gate. -/
  | not (t : ReadOnceTree α)
  /-- Binary conjunction gate. -/
  | and (l r : ReadOnceTree α)
  /-- Binary disjunction gate. -/
  | or (l r : ReadOnceTree α)

namespace ReadOnceTree

/-- List of variable occurrences in a formula tree. -/
@[expose] def vars {α : Type*} : ReadOnceTree α → List α
  | .var i => [i]
  | .not t => t.vars
  | .and l r => l.vars ++ r.vars
  | .or l r => l.vars ++ r.vars

/-- Boolean evaluation of a formula tree on an input bit string `x : BitString n`. -/
@[expose] def eval {n : ℕ} : ReadOnceTree (Fin n) → BitString n → Bool
  | .var i, x => x i
  | .not t, x => !(t.eval x)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

theorem vars_ne_nil {α : Type*} : ∀ t : ReadOnceTree α, t.vars ≠ []
  | .var _ => by simp [vars]
  | .not t => vars_ne_nil t
  | .and l _ => by simp [vars, vars_ne_nil l]
  | .or l _ => by simp [vars, vars_ne_nil l]

theorem eval_congr {n : ℕ} :
    ∀ (t : ReadOnceTree (Fin n)) {x y : BitString n},
      (∀ i ∈ t.vars, x i = y i) → t.eval x = t.eval y
  | .var i, _, _, h => h i (by simp [vars])
  | .not t, _, _, h => by simp only [eval, eval_congr t h]
  | .and l r, _, _, h => by
    simp only [eval]
    rw [eval_congr l (fun i hi => h i (by simp [vars, hi])),
      eval_congr r (fun i hi => h i (by simp [vars, hi]))]
  | .or l r, _, _, h => by
    simp only [eval]
    rw [eval_congr l (fun i hi => h i (by simp [vars, hi])),
      eval_congr r (fun i hi => h i (by simp [vars, hi]))]

end ReadOnceTree

/-- A read-once Boolean formula on `n` variables (`contents/hybrid.tex:63-64`): a formula over
`AND`, `OR`, and `NOT` gates in which each variable `i : Fin n` appears exactly once. -/
structure ReadOnceFormula (n : ℕ) where
  /-- Underlying gate tree. -/
  tree : ReadOnceTree (Fin n)
  /-- No variable occurs more than once. -/
  nodup : tree.vars.Nodup
  /-- Every variable `i : Fin n` occurs in the formula. -/
  mem_all : ∀ i : Fin n, i ∈ tree.vars

namespace ReadOnceFormula

/-- Boolean evaluation `F(x) ∈ {false, true}` of a read-once formula. -/
@[expose] def evalBool {n : ℕ} (F : ReadOnceFormula n) (x : BitString n) : Bool :=
  F.tree.eval x

/-- `{±1}`-valued representation of a read-once formula (`+1` when the formula outputs `false`,
`-1` when it outputs `true`, matching `contents/hybrid.tex:64`). -/
@[expose] def evalSign {n : ℕ} (F : ReadOnceFormula n) (x : BitString n) : ℝ :=
  signVal (F.evalBool x)

theorem evalSign_eq {n : ℕ} (F : ReadOnceFormula n) (x : BitString n) :
    F.evalSign x = signVal (F.evalBool x) := rfl

theorem evalSign_isSignValued {n : ℕ} (F : ReadOnceFormula n) : IsSignValued F.evalSign := by
  intro x
  unfold evalSign
  cases F.evalBool x <;> simp

theorem pos {n : ℕ} (F : ReadOnceFormula n) : 0 < n := by
  have hne := F.tree.vars_ne_nil
  obtain ⟨i, -⟩ := List.exists_mem_of_ne_nil F.tree.vars hne
  exact i.pos

end ReadOnceFormula

/-! ### Exact Fourier degree of read-once formulas (`[ABKRT21, Lemma 27]`) -/

private theorem fourierCoeff_eq_zero_of_dependsOn {n : ℕ} {f : BitString n → ℝ}
    {S A : Finset (Fin n)} (hdep : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) (hAS : ¬A ⊆ S) :
    fourierCoeff f A = 0 := by
  obtain ⟨j, hjA, hjS⟩ := Finset.not_subset.mp hAS
  rw [fourierCoeff_eq_sum]
  have hsum_neg : (∑ x : BitString n, f x * chi ℝ A x) =
      -(∑ x : BitString n, f x * chi ℝ A x) := by
    let flip : Equiv.Perm (BitString n) :=
      { toFun := fun x => Function.update x j (!x j)
        invFun := fun x => Function.update x j (!x j)
        left_inv := fun x => by simp [Function.update_idem]
        right_inv := fun x => by simp [Function.update_idem] }
    conv_lhs =>
      rw [← Fintype.sum_equiv flip (fun x => f (flip x) * chi ℝ A (flip x)) _ (fun _ => rfl)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hf : f (flip x) = f x := hdep _ _ fun i hi => by
      have hij : i ≠ j := fun h => hjS (h ▸ hi)
      simp [flip, hij]
    have hchi : chi ℝ A (flip x) = -chi ℝ A x := by
      have hnot (b : Bool) : (-1 : ℝ) ^ (!b).toNat = -((-1 : ℝ) ^ b.toNat) := by
        cases b <;> norm_num
      change chi ℝ A (Function.update x j (!x j)) = _
      rw [chi_update_of_mem hjA, hnot]
      have hxe : chi ℝ A x = (-1 : ℝ) ^ (x j).toNat * chi ℝ (A.erase j) x := by
        rw [chi, ← Finset.mul_prod_erase A _ hjA, ← chi]
      rw [hxe]; ring
    rw [hf, hchi]; ring
  have h0 : ∑ x : BitString n, f x * chi ℝ A x = 0 := by linarith
  rw [h0, zero_div]

private theorem fourierCoeff_mul_of_disjoint_support {n : ℕ} {f g : BitString n → ℝ}
    {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ T, x i = y i) → g x = g y) :
    fourierCoeff (fun x => f x * g x) (S ∪ T) = fourierCoeff f S * fourierCoeff g T := by
  have hexp (x : BitString n) : f x * g x =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        (fourierCoeff f A * fourierCoeff g B) * chi ℝ (symmDiff A B) x := by
    rw [← sum_fourierCoeff_mul_chi f x, ← sum_fourierCoeff_mul_chi g x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← chi_mul_chi]; ring
  rw [fourierCoeff_eq_sum]
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  have houter : (∑ A : Finset (Fin n), ∑ x : BitString n,
        ∑ B : Finset (Fin n), (fourierCoeff f A * fourierCoeff g B) *
          chi ℝ (symmDiff A B) x * chi ℝ (S ∪ T) x) =
      (2 : ℝ) ^ n * (fourierCoeff f S * fourierCoeff g T) := by
    rw [Finset.sum_eq_single S]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single T]
      · simp_rw [mul_assoc, ← Finset.mul_sum]
        have hsd : symmDiff S T = S ∪ T := hdisj.symmDiff_eq_sup
        rw [hsd]
        have hsq : ∑ x : BitString n, chi ℝ (S ∪ T) x * chi ℝ (S ∪ T) x = (2 : ℝ) ^ n := by
          simp_rw [chi_mul_chi, symmDiff_self]
          simp [chi]
        rw [hsq]; ring
      · intro B _ hBT
        by_cases hBsub : B ⊆ T
        · have hne : symmDiff S B ≠ S ∪ T := by
            intro heq
            have hdisjSB : Disjoint S B := Disjoint.mono_right hBsub hdisj
            rw [hdisjSB.symmDiff_eq_sup] at heq
            apply hBT
            ext i
            constructor
            · exact fun hi => hBsub hi
            · intro hiT
              have hiU : i ∈ S ∪ B := heq ▸ Finset.mem_union_right S hiT
              rcases Finset.mem_union.mp hiU with hiS | hiB
              · exact (Finset.disjoint_left.mp hdisj hiS hiT).elim
              · exact hiB
          simp_rw [mul_assoc, ← Finset.mul_sum]
          have horth : ∑ x : BitString n, chi ℝ (symmDiff S B) x * chi ℝ (S ∪ T) x = 0 := by
            simp_rw [chi_mul_chi]
            rw [BitString.sum_chi]
            simp [hne]
          rw [horth, mul_zero, mul_zero]
        · have hg0 : fourierCoeff g B = 0 := fourierCoeff_eq_zero_of_dependsOn hg hBsub
          simp [hg0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro A _ hAS
      by_cases hAsub : A ⊆ S
      · rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun B _ => ?_
        by_cases hBsub : B ⊆ T
        · have hne : symmDiff A B ≠ S ∪ T := by
            intro heq
            have hdisjAB : Disjoint A B := Disjoint.mono hAsub hBsub hdisj
            rw [hdisjAB.symmDiff_eq_sup] at heq
            apply hAS
            ext i
            constructor
            · exact fun hi => hAsub hi
            · intro hiS
              have hiU : i ∈ A ∪ B := heq ▸ Finset.mem_union_left T hiS
              rcases Finset.mem_union.mp hiU with hiA | hiB
              · exact hiA
              · exact (Finset.disjoint_left.mp hdisj hiS (hBsub hiB)).elim
          simp_rw [mul_assoc, ← Finset.mul_sum]
          have horth : ∑ x : BitString n, chi ℝ (symmDiff A B) x * chi ℝ (S ∪ T) x = 0 := by
            simp_rw [chi_mul_chi]
            rw [BitString.sum_chi]
            simp [hne]
          rw [horth, mul_zero, mul_zero]
        · have hg0 : fourierCoeff g B = 0 := fourierCoeff_eq_zero_of_dependsOn hg hBsub
          simp [hg0]
      · have hf0 : fourierCoeff f A = 0 := fourierCoeff_eq_zero_of_dependsOn hf hAsub
        simp [hf0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [houter, Fintype.card_fin]
  field_simp

private theorem fourierCoeff_readOnceTree_top_ne_zero {n : ℕ} :
    ∀ (t : ReadOnceTree (Fin n)), t.vars.Nodup →
      fourierCoeff (fun x => signVal (t.eval x)) t.vars.toFinset ≠ 0
  | .var i, _ => by
    have hfun : (fun x : BitString n => signVal ((ReadOnceTree.var i).eval x)) = chi ℝ {i} := by
      funext x
      cases hx : x i <;> simp [ReadOnceTree.eval, chi, signVal, hx]
    have hset : (ReadOnceTree.var i).vars.toFinset = {i} := by simp [ReadOnceTree.vars]
    rw [hfun, hset, fourierCoeff_chi]
    simp
  | .not u, hnd => by
    have ih := fourierCoeff_readOnceTree_top_ne_zero u hnd
    have hfun : (fun x : BitString n => signVal ((ReadOnceTree.not u).eval x)) =
        fun x => -signVal (u.eval x) := by
      funext x; simp [ReadOnceTree.eval]
    rw [hfun]
    have hneg : fourierCoeff (fun x => -signVal (u.eval x)) u.vars.toFinset =
        -fourierCoeff (fun x => signVal (u.eval x)) u.vars.toFinset := by
      simp [fourierCoeff_eq_sum, neg_div]
    change fourierCoeff (fun x => -signVal (u.eval x)) u.vars.toFinset ≠ 0
    rw [hneg]
    exact neg_ne_zero.mpr ih
  | .and l r, hnd => by
    rw [ReadOnceTree.vars, List.nodup_append] at hnd
    rcases hnd with ⟨hndl, hndr, hdisj_list⟩
    have ihl := fourierCoeff_readOnceTree_top_ne_zero l hndl
    have ihr := fourierCoeff_readOnceTree_top_ne_zero r hndr
    have hdisj : Disjoint l.vars.toFinset r.vars.toFinset := by
      rw [Finset.disjoint_left]
      intro i hil hir
      exact hdisj_list i (List.mem_toFinset.mp hil) i (List.mem_toFinset.mp hir) rfl
    have hset : (ReadOnceTree.and l r).vars.toFinset = l.vars.toFinset ∪ r.vars.toFinset := by
      simp [ReadOnceTree.vars]
    rw [hset]
    have hfun : (fun x : BitString n => signVal ((ReadOnceTree.and l r).eval x)) =
        fun x => (1 / 2 : ℝ) * (1 + signVal (l.eval x) + signVal (r.eval x) -
          signVal (l.eval x) * signVal (r.eval x)) := by
      funext x
      simp only [ReadOnceTree.eval]
      cases l.eval x <;> cases r.eval x <;> norm_num
    rw [hfun]
    have hdep_l : ∀ x y, (∀ i ∈ l.vars.toFinset, x i = y i) →
        signVal (l.eval x) = signVal (l.eval y) := fun x y h =>
      congrArg signVal (l.eval_congr fun i hi => h i (List.mem_toFinset.mpr hi))
    have hdep_r : ∀ x y, (∀ i ∈ r.vars.toFinset, x i = y i) →
        signVal (r.eval x) = signVal (r.eval y) := fun x y h =>
      congrArg signVal (r.eval_congr fun i hi => h i (List.mem_toFinset.mpr hi))
    have hl_ne : l.vars.toFinset.Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ l.vars_ne_nil
      exact ⟨i, List.mem_toFinset.mpr hi⟩
    have hr_ne : r.vars.toFinset.Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ r.vars_ne_nil
      exact ⟨i, List.mem_toFinset.mpr hi⟩
    have h1 :
        fourierCoeff (fun _ : BitString n => (1 : ℝ)) (l.vars.toFinset ∪ r.vars.toFinset) = 0 := by
      have hne : l.vars.toFinset ∪ r.vars.toFinset ≠ ∅ :=
        Finset.Nonempty.ne_empty (hl_ne.mono Finset.subset_union_left)
      have hfun1 : (fun _ : BitString n => (1 : ℝ)) = chi ℝ (∅ : Finset (Fin n)) := by
        funext x; simp [chi]
      rw [hfun1, fourierCoeff_chi]; simp [hne.symm]
    have h2 :
        fourierCoeff (fun x => signVal (l.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) = 0 := by
      apply fourierCoeff_eq_zero_of_dependsOn hdep_l
      intro hsub
      obtain ⟨i, hi⟩ := hr_ne
      exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_union_right _ hi)) hi
    have h3 :
        fourierCoeff (fun x => signVal (r.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) = 0 := by
      apply fourierCoeff_eq_zero_of_dependsOn hdep_r
      intro hsub
      obtain ⟨i, hi⟩ := hl_ne
      exact Finset.disjoint_left.mp hdisj hi (hsub (Finset.mem_union_left _ hi))
    have h4 := fourierCoeff_mul_of_disjoint_support hdisj hdep_l hdep_r
    have hlin : fourierCoeff (fun x => (1 / 2 : ℝ) * (1 + signVal (l.eval x) +
          signVal (r.eval x) - signVal (l.eval x) * signVal (r.eval x)))
          (l.vars.toFinset ∪ r.vars.toFinset) =
        (1 / 2 : ℝ) * (fourierCoeff (fun _ => (1 : ℝ)) (l.vars.toFinset ∪ r.vars.toFinset) +
          fourierCoeff (fun x => signVal (l.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) +
          fourierCoeff (fun x => signVal (r.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) -
          fourierCoeff (fun x => signVal (l.eval x) * signVal (r.eval x))
            (l.vars.toFinset ∪ r.vars.toFinset)) := by
      simp only [fourierCoeff_eq_sum]
      have hnum : (∑ x : BitString n,
          (1 / 2 : ℝ) * (1 + signVal (l.eval x) + signVal (r.eval x) -
            signVal (l.eval x) * signVal (r.eval x)) *
            chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) =
          (1 / 2 : ℝ) * ((∑ x : BitString n, (1 : ℝ) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) +
            (∑ x : BitString n, signVal (l.eval x) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) +
            (∑ x : BitString n, signVal (r.eval x) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) -
            (∑ x : BitString n, signVal (l.eval x) * signVal (r.eval x) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hnum]; ring
    rw [hlin, h1, h2, h3, h4]
    have hmul : fourierCoeff (fun x => signVal (l.eval x)) l.vars.toFinset *
        fourierCoeff (fun x => signVal (r.eval x)) r.vars.toFinset ≠ 0 := mul_ne_zero ihl ihr
    intro h0
    apply hmul
    linarith
  | .or l r, hnd => by
    rw [ReadOnceTree.vars, List.nodup_append] at hnd
    rcases hnd with ⟨hndl, hndr, hdisj_list⟩
    have ihl := fourierCoeff_readOnceTree_top_ne_zero l hndl
    have ihr := fourierCoeff_readOnceTree_top_ne_zero r hndr
    have hdisj : Disjoint l.vars.toFinset r.vars.toFinset := by
      rw [Finset.disjoint_left]
      intro i hil hir
      exact hdisj_list i (List.mem_toFinset.mp hil) i (List.mem_toFinset.mp hir) rfl
    have hset : (ReadOnceTree.or l r).vars.toFinset = l.vars.toFinset ∪ r.vars.toFinset := by
      simp [ReadOnceTree.vars]
    rw [hset]
    have hfun : (fun x : BitString n => signVal ((ReadOnceTree.or l r).eval x)) =
        fun x => (1 / 2 : ℝ) * (-1 + signVal (l.eval x) + signVal (r.eval x) +
          signVal (l.eval x) * signVal (r.eval x)) := by
      funext x
      simp only [ReadOnceTree.eval]
      cases l.eval x <;> cases r.eval x <;> norm_num
    rw [hfun]
    have hdep_l : ∀ x y, (∀ i ∈ l.vars.toFinset, x i = y i) →
        signVal (l.eval x) = signVal (l.eval y) := fun x y h =>
      congrArg signVal (l.eval_congr fun i hi => h i (List.mem_toFinset.mpr hi))
    have hdep_r : ∀ x y, (∀ i ∈ r.vars.toFinset, x i = y i) →
        signVal (r.eval x) = signVal (r.eval y) := fun x y h =>
      congrArg signVal (r.eval_congr fun i hi => h i (List.mem_toFinset.mpr hi))
    have hl_ne : l.vars.toFinset.Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ l.vars_ne_nil
      exact ⟨i, List.mem_toFinset.mpr hi⟩
    have hr_ne : r.vars.toFinset.Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ r.vars_ne_nil
      exact ⟨i, List.mem_toFinset.mpr hi⟩
    have h1 :
        fourierCoeff (fun _ : BitString n => (1 : ℝ)) (l.vars.toFinset ∪ r.vars.toFinset) = 0 := by
      have hne : l.vars.toFinset ∪ r.vars.toFinset ≠ ∅ :=
        Finset.Nonempty.ne_empty (hl_ne.mono Finset.subset_union_left)
      have hfun1 : (fun _ : BitString n => (1 : ℝ)) = chi ℝ (∅ : Finset (Fin n)) := by
        funext x; simp [chi]
      rw [hfun1, fourierCoeff_chi]; simp [hne.symm]
    have h2 :
        fourierCoeff (fun x => signVal (l.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) = 0 := by
      apply fourierCoeff_eq_zero_of_dependsOn hdep_l
      intro hsub
      obtain ⟨i, hi⟩ := hr_ne
      exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_union_right _ hi)) hi
    have h3 :
        fourierCoeff (fun x => signVal (r.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) = 0 := by
      apply fourierCoeff_eq_zero_of_dependsOn hdep_r
      intro hsub
      obtain ⟨i, hi⟩ := hl_ne
      exact Finset.disjoint_left.mp hdisj hi (hsub (Finset.mem_union_left _ hi))
    have h4 := fourierCoeff_mul_of_disjoint_support hdisj hdep_l hdep_r
    have hlin : fourierCoeff (fun x => (1 / 2 : ℝ) * (-1 + signVal (l.eval x) +
          signVal (r.eval x) + signVal (l.eval x) * signVal (r.eval x)))
          (l.vars.toFinset ∪ r.vars.toFinset) =
        (1 / 2 : ℝ) * (-fourierCoeff (fun _ => (1 : ℝ)) (l.vars.toFinset ∪ r.vars.toFinset) +
          fourierCoeff (fun x => signVal (l.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) +
          fourierCoeff (fun x => signVal (r.eval x)) (l.vars.toFinset ∪ r.vars.toFinset) +
          fourierCoeff (fun x => signVal (l.eval x) * signVal (r.eval x))
            (l.vars.toFinset ∪ r.vars.toFinset)) := by
      simp only [fourierCoeff_eq_sum]
      have hnum : (∑ x : BitString n,
          (1 / 2 : ℝ) * (-1 + signVal (l.eval x) + signVal (r.eval x) +
            signVal (l.eval x) * signVal (r.eval x)) *
            chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) =
          (1 / 2 : ℝ) * (-(∑ x : BitString n, (1 : ℝ) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) +
            (∑ x : BitString n, signVal (l.eval x) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) +
            (∑ x : BitString n, signVal (r.eval x) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x) +
            (∑ x : BitString n, signVal (l.eval x) * signVal (r.eval x) *
              chi ℝ (l.vars.toFinset ∪ r.vars.toFinset) x)) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hnum]; ring
    rw [hlin, h1, h2, h3, h4]
    have hmul : fourierCoeff (fun x => signVal (l.eval x)) l.vars.toFinset *
        fourierCoeff (fun x => signVal (r.eval x)) r.vars.toFinset ≠ 0 := mul_ne_zero ihl ihr
    intro h0
    apply hmul
    linarith

/-- **`[ABKRT21, Lemma 27]`**: Every read-once formula on `n` bits has full polynomial degree
`realDegree F.evalSign = n`. -/
theorem readOnce_degree_eq {n : ℕ} (F : ReadOnceFormula n) :
    realDegree F.evalSign = n := by
  have huniv : F.tree.vars.toFinset = Finset.univ := by
    ext i; simp [F.mem_all i]
  have htop : fourierCoeff F.evalSign Finset.univ ≠ 0 := by
    rw [← huniv]
    exact fourierCoeff_readOnceTree_top_ne_zero F.tree F.nodup
  have hle : realDegree F.evalSign ≤ n := by
    simpa using realDegree_le_card F.evalSign
  have hge : n ≤ realDegree F.evalSign := by
    by_contra hlt
    push Not at hlt
    have h0 := (realDegree_le_iff_fourierCoeff_eq_zero.mp (le_refl (realDegree F.evalSign)))
      Finset.univ (by simpa using hlt)
    exact htop h0
  omega

/-! ### Negation normal form and weighted span program for read-once formulas -/

private inductive NNFReadOnce (α : Type*) where
  | lit (i : α) (neg : Bool)
  | and (l r : NNFReadOnce α)
  | or (l r : NNFReadOnce α)

private def NNFReadOnce.toNNF {α : Type*} : Bool → ReadOnceTree α → NNFReadOnce α
  | neg, .var i => .lit i neg
  | neg, .not t => toNNF (!neg) t
  | false, .and l r => .and (toNNF false l) (toNNF false r)
  | true, .and l r => .or (toNNF true l) (toNNF true r)
  | false, .or l r => .or (toNNF false l) (toNNF false r)
  | true, .or l r => .and (toNNF true l) (toNNF true r)

private def NNFReadOnce.vars {α : Type*} : NNFReadOnce α → List α
  | .lit i _ => [i]
  | .and l r => l.vars ++ r.vars
  | .or l r => l.vars ++ r.vars

private def NNFReadOnce.eval {n : ℕ} : NNFReadOnce (Fin n) → BitString n → Bool
  | .lit i neg, x => xor (x i) neg
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

private theorem NNFReadOnce.vars_toNNF {α : Type*} :
    ∀ (neg : Bool) (t : ReadOnceTree α), (NNFReadOnce.toNNF neg t).vars = t.vars
  | _, .var _ => rfl
  | neg, .not t => vars_toNNF (!neg) t
  | false, .and l r => by simp [toNNF, vars, ReadOnceTree.vars, vars_toNNF]
  | true, .and l r => by simp [toNNF, vars, ReadOnceTree.vars, vars_toNNF]
  | false, .or l r => by simp [toNNF, vars, ReadOnceTree.vars, vars_toNNF]
  | true, .or l r => by simp [toNNF, vars, ReadOnceTree.vars, vars_toNNF]

private theorem NNFReadOnce.eval_toNNF {n : ℕ} :
    ∀ (neg : Bool) (t : ReadOnceTree (Fin n)) (x : BitString n),
      (NNFReadOnce.toNNF neg t).eval x = xor (t.eval x) neg
  | neg, .var i, x => by simp [toNNF, eval, ReadOnceTree.eval]
  | neg, .not t, x => by
    rw [toNNF, eval_toNNF (!neg) t x, ReadOnceTree.eval]
    cases t.eval x <;> cases neg <;> rfl
  | false, .and l r, x => by
    simp [toNNF, eval, ReadOnceTree.eval, eval_toNNF]
  | true, .and l r, x => by
    simp only [toNNF, eval, ReadOnceTree.eval, eval_toNNF]
    cases l.eval x <;> cases r.eval x <;> rfl
  | false, .or l r, x => by
    simp [toNNF, eval, ReadOnceTree.eval, eval_toNNF]
  | true, .or l r, x => by
    simp only [toNNF, eval, ReadOnceTree.eval, eval_toNNF]
    cases l.eval x <;> cases r.eval x <;> rfl

private theorem NNFReadOnce.vars_length_pos {α : Type*} :
    ∀ T : NNFReadOnce α, 0 < T.vars.length
  | .lit _ _ => by simp [vars]
  | .and l _ => by
      simp only [vars, List.length_append]
      exact Nat.add_pos_left (vars_length_pos l) _
  | .or l _ => by
      simp only [vars, List.length_append]
      exact Nat.add_pos_left (vars_length_pos l) _

private theorem zero_lt_one_add (d : ℕ) : 0 < 1 + d := by omega

/-- Weighted span program witness bundle for a read-once NNF subtree `T` with witness size
`≤ √|T.vars|` and canonical target vector `e₀ ∈ ℝ^{1 + auxDim}`. -/
private structure SubSpanProgram {n : ℕ} (T : NNFReadOnce (Fin n)) where
  auxDim : ℕ
  pol : Fin n → Bool
  mat : Matrix (Fin (1 + auxDim)) (Fin n) ℝ
  col_zero : ∀ i, i ∉ T.vars → ∀ r, mat r i = 0
  pos_witness : ∀ x : BitString n, T.eval x = true →
    ∃ w : Fin n → ℝ,
      (∀ i, w i ≠ 0 → i ∈ T.vars ∧ xor (x i) (pol i) = true) ∧
      (∀ r : Fin (1 + auxDim), (mat *ᵥ w) r = if r.1 = 0 then 1 else 0) ∧
      ∑ i : Fin n, w i ^ 2 ≤ √(T.vars.length : ℝ)
  neg_witness : ∀ x : BitString n, T.eval x = false →
    ∃ u : Fin (1 + auxDim) → ℝ,
      u ⟨0, zero_lt_one_add auxDim⟩ = 1 ∧
      (∀ i ∈ T.vars, xor (x i) (pol i) = true → (matᵀ *ᵥ u) i = 0) ∧
      ∑ i : Fin n, (matᵀ *ᵥ u) i ^ 2 ≤ √(T.vars.length : ℝ)

private noncomputable def subSpanLit {n : ℕ} (i₀ : Fin n) (neg : Bool) :
    SubSpanProgram (.lit i₀ neg) where
  auxDim := 0
  pol := fun _ => neg
  mat := Matrix.of fun _ j => if j = i₀ then 1 else 0
  col_zero := fun j hj _ => by
    have hne : j ≠ i₀ := by simpa [NNFReadOnce.vars] using hj
    simp [hne]
  pos_witness := fun x hx => by
    refine ⟨fun j => if j = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro j hj
      have hji : j = i₀ := by by_contra h; exact hj (by simp [h])
      subst hji
      exact ⟨by simp [NNFReadOnce.vars], hx⟩
    · intro r
      have hr0 : r.1 = 0 := by omega
      simp only [hr0, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single i₀]
      · simp [NNFReadOnce.vars]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  neg_witness := fun x hx => by
    refine ⟨fun _ => 1, rfl, ?_, ?_⟩
    · intro j hj htrue
      have hji : j = i₀ := by simpa [NNFReadOnce.vars] using hj
      subst hji
      exact absurd htrue (by simpa [NNFReadOnce.eval] using hx)
    · have hrow (j : Fin n) :
          ((Matrix.of fun (_ : Fin 1) j => if j = i₀ then (1 : ℝ) else 0)ᵀ *ᵥ
            fun _ => (1 : ℝ)) j = if j = i₀ then 1 else 0 := by
        simp [Matrix.mulVec, dotProduct]
      simp_rw [hrow]
      rw [Finset.sum_eq_single i₀]
      · simp [NNFReadOnce.vars]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def subSpanOr {n : ℕ} (L R : NNFReadOnce (Fin n))
    (spL : SubSpanProgram L) (spR : SubSpanProgram R)
    (hdisj : ∀ a ∈ L.vars, ∀ b ∈ R.vars, a ≠ b) : SubSpanProgram (.or L R) := by
  classical
  let sL : ℝ := (L.vars.length : ℝ)
  let sR : ℝ := (R.vars.length : ℝ)
  let s : ℝ := sL + sR
  have hsL : 0 < sL := Nat.cast_pos.mpr L.vars_length_pos
  have hsR : 0 < sR := Nat.cast_pos.mpr R.vars_length_pos
  have hs : 0 < s := add_pos hsL hsR
  let βL : ℝ := √(s / sL)
  let βR : ℝ := √(s / sR)
  have hβL : 0 < βL := Real.sqrt_pos.mpr (div_pos hs hsL)
  have hβR : 0 < βR := Real.sqrt_pos.mpr (div_pos hs hsR)
  let cL : ℝ := 1 / √βL
  let cR : ℝ := 1 / √βR
  have hcL_sq : cL ^ 2 = 1 / βL := by simp [cL, Real.sq_sqrt hβL.le]
  have hcR_sq : cR ^ 2 = 1 / βR := by simp [cR, Real.sq_sqrt hβR.le]
  have hdisj_notR : ∀ i, i ∈ L.vars → i ∉ R.vars := fun i hiL hiR => hdisj i hiL i hiR rfl
  have hdisj_notL : ∀ i, i ∈ R.vars → i ∉ L.vars := fun i hiR hiL => hdisj i hiL i hiR rfl
  let mat : Matrix (Fin (1 + (spL.auxDim + spR.auxDim))) (Fin n) ℝ :=
    Matrix.of fun r j =>
      if h0 : r.1 = 0 then
        if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j
        else if j ∈ R.vars then cR * spR.mat ⟨0, zero_lt_one_add _⟩ j
        else 0
      else if hL : r.1 < 1 + spL.auxDim then
        if j ∈ L.vars then cL * spL.mat ⟨r.1, hL⟩ j else 0
      else
        if j ∈ R.vars then cR * spR.mat ⟨r.1 - spL.auxDim, by omega⟩ j else 0
  refine
    { auxDim := spL.auxDim + spR.auxDim
      pol := fun j => if j ∈ L.vars then spL.pol j else spR.pol j
      mat := mat
      col_zero := fun j hj r => by
        have hjL : j ∉ L.vars := fun h => hj (by simp [NNFReadOnce.vars, h])
        have hjR : j ∉ R.vars := fun h => hj (by simp [NNFReadOnce.vars, h])
        simp only [mat, Matrix.of_apply, hjL, hjR, ↓reduceIte]
        split_ifs <;> rfl
      pos_witness := fun x hx => by
        have hLR : L.eval x = true ∨ R.eval x = true := by
          simpa [NNFReadOnce.eval, Bool.or_eq_true] using hx
        rcases hLR with hLx | hRx
        · obtain ⟨wL, hwL_supp, hwL_mv, hwL_norm⟩ := spL.pos_witness x hLx
          refine ⟨fun j => √βL * wL j, ?_, ?_, ?_⟩
          · intro j hj
            have hwj : wL j ≠ 0 := fun h => hj (by simp [h])
            obtain ⟨hjL, hpol⟩ := hwL_supp j hwj
            exact ⟨by simp [NNFReadOnce.vars, hjL], by simpa [hjL] using hpol⟩
          · intro r
            simp only [Matrix.mulVec, dotProduct, mat, Matrix.of_apply]
            split_ifs with h0 hL
            · calc ∑ j : Fin n,
                    (if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j
                      else if j ∈ R.vars then cR * spR.mat ⟨0, zero_lt_one_add _⟩ j
                      else 0) * (√βL * wL j)
                  = ∑ j : Fin n, spL.mat ⟨0, zero_lt_one_add _⟩ j * wL j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hjL : j ∈ L.vars
                    · simp only [hjL, ↓reduceIte, cL]
                      have hsqne : √βL ≠ 0 := (Real.sqrt_pos.mpr hβL).ne'
                      field_simp [hsqne]
                    · have hw0 : wL j = 0 := by
                        by_contra hne; exact hjL (hwL_supp j hne).1
                      simp [hw0]
                _ = 1 := by
                    simpa [Matrix.mulVec, dotProduct] using hwL_mv ⟨0, zero_lt_one_add _⟩
            · calc ∑ j : Fin n,
                    (if j ∈ L.vars then cL * spL.mat ⟨r.1, hL⟩ j else 0) * (√βL * wL j)
                  = ∑ j : Fin n, spL.mat ⟨r.1, hL⟩ j * wL j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hjL : j ∈ L.vars
                    · simp only [hjL, ↓reduceIte, cL]
                      have hsqne : √βL ≠ 0 := (Real.sqrt_pos.mpr hβL).ne'
                      field_simp [hsqne]
                    · have hw0 : wL j = 0 := by
                        by_contra hne; exact hjL (hwL_supp j hne).1
                      simp [hw0]
                _ = 0 := by simpa [Matrix.mulVec, dotProduct, h0] using hwL_mv ⟨r.1, hL⟩
            · refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hjR : j ∈ R.vars
              · have hw0 : wL j = 0 := by
                  by_contra hne; exact hdisj_notL j hjR (hwL_supp j hne).1
                simp [hw0]
              · simp [hjR]
          · calc ∑ j : Fin n, (√βL * wL j) ^ 2
                = βL * ∑ j : Fin n, wL j ^ 2 := by
                  simp only [mul_pow, Real.sq_sqrt hβL.le, ← Finset.mul_sum]
              _ ≤ βL * √sL := mul_le_mul_of_nonneg_left hwL_norm hβL.le
              _ = √((L.or R).vars.length : ℝ) := by
                  rw [← Real.sqrt_mul (div_nonneg hs.le hsL.le), div_mul_cancel₀ _ hsL.ne']
                  simp [s, sL, sR, NNFReadOnce.vars]
        · obtain ⟨wR, hwR_supp, hwR_mv, hwR_norm⟩ := spR.pos_witness x hRx
          refine ⟨fun j => √βR * wR j, ?_, ?_, ?_⟩
          · intro j hj
            have hwj : wR j ≠ 0 := fun h => hj (by simp [h])
            obtain ⟨hjR, hpol⟩ := hwR_supp j hwj
            exact ⟨by simp [NNFReadOnce.vars, hjR],
              by simpa [hdisj_notL j hjR] using hpol⟩
          · intro r
            simp only [Matrix.mulVec, dotProduct, mat, Matrix.of_apply]
            split_ifs with h0 hL
            · calc ∑ j : Fin n,
                    (if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j
                      else if j ∈ R.vars then cR * spR.mat ⟨0, zero_lt_one_add _⟩ j
                      else 0) * (√βR * wR j)
                  = ∑ j : Fin n, spR.mat ⟨0, zero_lt_one_add _⟩ j * wR j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hjR : j ∈ R.vars
                    · simp only [hjR, hdisj_notL j hjR, ↓reduceIte, cR]
                      have hsqne : √βR ≠ 0 := (Real.sqrt_pos.mpr hβR).ne'
                      field_simp [hsqne]
                    · have hw0 : wR j = 0 := by
                        by_contra hne; exact hjR (hwR_supp j hne).1
                      simp [hw0]
                _ = 1 := by
                    simpa [Matrix.mulVec, dotProduct] using hwR_mv ⟨0, zero_lt_one_add _⟩
            · refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hjL : j ∈ L.vars
              · have hw0 : wR j = 0 := by
                  by_contra hne; exact hdisj_notR j hjL (hwR_supp j hne).1
                simp [hw0]
              · simp [hjL]
            · calc ∑ j : Fin n,
                    (if j ∈ R.vars then cR * spR.mat ⟨r.1 - spL.auxDim, by omega⟩ j else 0) *
                      (√βR * wR j)
                  = ∑ j : Fin n, spR.mat ⟨r.1 - spL.auxDim, by omega⟩ j * wR j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hjR : j ∈ R.vars
                    · simp only [hjR, ↓reduceIte, cR]
                      have hsqne : √βR ≠ 0 := (Real.sqrt_pos.mpr hβR).ne'
                      field_simp [hsqne]
                    · have hw0 : wR j = 0 := by
                        by_contra hne; exact hjR (hwR_supp j hne).1
                      simp [hw0]
                _ = 0 := by
                    have hne0 : r.1 - spL.auxDim ≠ 0 := by omega
                    simpa [Matrix.mulVec, dotProduct, hne0] using
                      hwR_mv ⟨r.1 - spL.auxDim, by omega⟩
          · calc ∑ j : Fin n, (√βR * wR j) ^ 2
                = βR * ∑ j : Fin n, wR j ^ 2 := by
                  simp only [mul_pow, Real.sq_sqrt hβR.le, ← Finset.mul_sum]
              _ ≤ βR * √sR := mul_le_mul_of_nonneg_left hwR_norm hβR.le
              _ = √((L.or R).vars.length : ℝ) := by
                  rw [← Real.sqrt_mul (div_nonneg hs.le hsR.le), div_mul_cancel₀ _ hsR.ne']
                  simp [s, sL, sR, NNFReadOnce.vars]
      neg_witness := fun x hx => by
        have ⟨hLx, hRx⟩ : L.eval x = false ∧ R.eval x = false := by
          simpa [NNFReadOnce.eval, Bool.or_eq_false_iff] using hx
        obtain ⟨uL, huL0, huL_zero, huL_norm⟩ := spL.neg_witness x hLx
        obtain ⟨uR, huR0, huR_zero, huR_norm⟩ := spR.neg_witness x hRx
        let u : Fin (1 + (spL.auxDim + spR.auxDim)) → ℝ := fun r =>
          if h0 : r.1 = 0 then 1
          else if hL : r.1 < 1 + spL.auxDim then uL ⟨r.1, hL⟩
          else uR ⟨r.1 - spL.auxDim, by omega⟩
        have hmtu (j : Fin n) : (matᵀ *ᵥ u) j =
            if j ∈ L.vars then cL * (spL.matᵀ *ᵥ uL) j
            else if j ∈ R.vars then cR * (spR.matᵀ *ᵥ uR) j
            else 0 := by
          by_cases hjL : j ∈ L.vars
          · simp only [hjL, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Finset.mul_sum]
            let fEmb : Fin (1 + spL.auxDim) ↪ Fin (1 + (spL.auxDim + spR.auxDim)) :=
              ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            have hfEmb (r : Fin (1 + spL.auxDim)) : fEmb r = ⟨r.1, by omega⟩ := rfl
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map fEmb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hfEmb r]
              simp only [mat, u, Matrix.of_apply, hjL, ↓reduceIte]
              by_cases hr0 : r.1 = 0
              · have hr : r = ⟨0, zero_lt_one_add _⟩ := Fin.ext hr0
                subst hr
                simp only [↓reduceDIte, huL0]; ring
              · simp only [hr0, ↓reduceDIte, r.2]; ring
            · intro r _ hrnot
              have hrge : 1 + spL.auxDim ≤ r.1 := by
                by_contra hlt; push Not at hlt
                exact hrnot (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              have hr0 : r.1 ≠ 0 := by omega
              have hnotL : ¬ r.1 < 1 + spL.auxDim := by omega
              simp only [mat, Matrix.of_apply, hr0, hnotL, ↓reduceDIte, hdisj_notR j hjL,
                ↓reduceIte, zero_mul]
          · by_cases hjR : j ∈ R.vars
            · simp only [hjL, hjR, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Finset.mul_sum]
              let fEmb : Fin (1 + spR.auxDim) ↪ Fin (1 + (spL.auxDim + spR.auxDim)) :=
                ⟨fun r => if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 + spL.auxDim, by omega⟩,
                  fun a b h => by
                    dsimp only at h
                    split_ifs at h with ha hb hb <;>
                      (have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))⟩
              have hfEmb (r : Fin (1 + spR.auxDim)) :
                  fEmb r = if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 + spL.auxDim, by omega⟩ := rfl
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map fEmb))]
              · rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [hfEmb r]
                by_cases hr0 : r.1 = 0
                · have hr : r = ⟨0, zero_lt_one_add _⟩ := Fin.ext hr0
                  subst hr
                  simp only [↓reduceIte, mat, u, Matrix.of_apply, ↓reduceDIte, hjL, hjR, huR0]; ring
                · have h1 : ¬ r.1 + spL.auxDim = 0 := by omega
                  have h2 : ¬ r.1 + spL.auxDim < 1 + spL.auxDim := by omega
                  have hsub : r.1 + spL.auxDim - spL.auxDim = r.1 := by omega
                  simp only [hr0, ↓reduceIte, mat, u, Matrix.of_apply, h1, h2, ↓reduceDIte, hjR]
                  have hfin : (⟨r.1 + spL.auxDim - spL.auxDim, by omega⟩ : Fin (1 + spR.auxDim)) =
                      r := Fin.ext hsub
                  rw [hfin]; ring
              · intro r _ hrnot
                by_cases hr0 : r.1 = 0
                · exact (hrnot (Finset.mem_map.mpr
                    ⟨⟨0, zero_lt_one_add _⟩, Finset.mem_univ _,
                      by rw [hfEmb]; exact Fin.ext (by simp [hr0])⟩)).elim
                · by_cases hrL : r.1 < 1 + spL.auxDim
                  · simp only [mat, Matrix.of_apply, hr0, hrL, hjL, ↓reduceDIte, ↓reduceIte,
                      zero_mul]
                  · exact (hrnot (Finset.mem_map.mpr
                      ⟨⟨r.1 - spL.auxDim, by omega⟩, Finset.mem_univ _,
                        by
                          rw [hfEmb]
                          have hne : r.1 - spL.auxDim ≠ 0 := by omega
                          simp only [hne, ↓reduceIte]
                          exact Fin.ext (by dsimp only; omega)⟩)).elim
            · simp only [hjL, hjR, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              refine Finset.sum_eq_zero fun r _ => ?_
              simp only [mat, Matrix.of_apply, hjL, hjR, ↓reduceIte]
              split_ifs <;> simp
        refine ⟨u, by simp [u], ?_, ?_⟩
        · intro j hj htrue
          rw [hmtu j]
          by_cases hjL : j ∈ L.vars
          · simp only [hjL, ↓reduceIte] at htrue ⊢
            rw [huL_zero j hjL htrue, mul_zero]
          · have hjR : j ∈ R.vars := by
              rcases List.mem_append.mp hj with h | h
              · exact (hjL h).elim
              · exact h
            simp only [hjL, hjR, ↓reduceIte] at htrue ⊢
            rw [huR_zero j hjR htrue, mul_zero]
        · calc ∑ j : Fin n, (matᵀ *ᵥ u) j ^ 2
              ≤ ∑ j : Fin n, (cL ^ 2 * (spL.matᵀ *ᵥ uL) j ^ 2 +
                  cR ^ 2 * (spR.matᵀ *ᵥ uR) j ^ 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [hmtu j]
                split_ifs
                · rw [mul_pow]; linarith [sq_nonneg (cR * (spR.matᵀ *ᵥ uR) j)]
                · rw [mul_pow]; linarith [sq_nonneg (cL * (spL.matᵀ *ᵥ uL) j)]
                · rw [zero_pow two_ne_zero]; positivity
            _ = (1 / βL) * (∑ j : Fin n, (spL.matᵀ *ᵥ uL) j ^ 2) +
                (1 / βR) * (∑ j : Fin n, (spR.matᵀ *ᵥ uR) j ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcL_sq, hcR_sq]
            _ ≤ (1 / βL) * √sL + (1 / βR) * √sR :=
                add_le_add (mul_le_mul_of_nonneg_left huL_norm (by positivity))
                  (mul_le_mul_of_nonneg_left huR_norm (by positivity))
            _ = √((L.or R).vars.length : ℝ) := by
                have h1 : (1 / βL) * √sL = sL / √s := by
                  simp only [βL, Real.sqrt_div hs.le]
                  field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr hsL).ne']
                  rw [Real.sq_sqrt hsL.le]
                have h2 : (1 / βR) * √sR = sR / √s := by
                  simp only [βR, Real.sqrt_div hs.le]
                  field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr hsR).ne']
                  rw [Real.sq_sqrt hsR.le]
                rw [h1, h2, ← add_div]
                have hsqrt : s / √s = √s := by
                  field_simp [(Real.sqrt_pos.mpr hs).ne']
                  rw [Real.sq_sqrt hs.le]
                rw [hsqrt]
                simp [s, sL, sR, NNFReadOnce.vars] }

private noncomputable def subSpanAnd {n : ℕ} (L R : NNFReadOnce (Fin n))
    (spL : SubSpanProgram L) (spR : SubSpanProgram R)
    (hdisj : ∀ a ∈ L.vars, ∀ b ∈ R.vars, a ≠ b) : SubSpanProgram (.and L R) := by
  classical
  let sL : ℝ := (L.vars.length : ℝ)
  let sR : ℝ := (R.vars.length : ℝ)
  let s : ℝ := sL + sR
  have hsL : 0 < sL := Nat.cast_pos.mpr L.vars_length_pos
  have hsR : 0 < sR := Nat.cast_pos.mpr R.vars_length_pos
  have hs : 0 < s := add_pos hsL hsR
  let αL : ℝ := √(sL / s)
  let αR : ℝ := √(sR / s)
  have hαL : 0 < αL := Real.sqrt_pos.mpr (div_pos hsL hs)
  have hαR : 0 < αR := Real.sqrt_pos.mpr (div_pos hsR hs)
  let cL : ℝ := 1 / √αL
  let cR : ℝ := 1 / √αR
  have hcL_sq : cL ^ 2 = 1 / αL := by simp [cL, Real.sq_sqrt hαL.le]
  have hcR_sq : cR ^ 2 = 1 / αR := by simp [cR, Real.sq_sqrt hαR.le]
  have hdisj_notR : ∀ i, i ∈ L.vars → i ∉ R.vars := fun i hiL hiR => hdisj i hiL i hiR rfl
  have hdisj_notL : ∀ i, i ∈ R.vars → i ∉ L.vars := fun i hiR hiL => hdisj i hiL i hiR rfl
  let mat : Matrix (Fin (1 + (1 + spL.auxDim + spR.auxDim))) (Fin n) ℝ :=
    Matrix.of fun r j =>
      if h0 : r.1 = 0 then
        if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j else 0
      else if h1 : r.1 = 1 then
        if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j
        else if j ∈ R.vars then -(cR * spR.mat ⟨0, zero_lt_one_add _⟩ j)
        else 0
      else if hL : r.1 < 2 + spL.auxDim then
        if j ∈ L.vars then cL * spL.mat ⟨r.1 - 1, by omega⟩ j else 0
      else
        if j ∈ R.vars then cR * spR.mat ⟨r.1 - 1 - spL.auxDim, by omega⟩ j else 0
  refine
    { auxDim := 1 + spL.auxDim + spR.auxDim
      pol := fun j => if j ∈ L.vars then spL.pol j else spR.pol j
      mat := mat
      col_zero := fun j hj r => by
        have hjL : j ∉ L.vars := fun h => hj (by simp [NNFReadOnce.vars, h])
        have hjR : j ∉ R.vars := fun h => hj (by simp [NNFReadOnce.vars, h])
        simp only [mat, Matrix.of_apply, hjL, hjR, ↓reduceIte]
        split_ifs <;> rfl
      pos_witness := fun x hx => by
        have ⟨hLx, hRx⟩ : L.eval x = true ∧ R.eval x = true := by
          simpa [NNFReadOnce.eval, Bool.and_eq_true] using hx
        obtain ⟨wL, hwL_supp, hwL_mv, hwL_norm⟩ := spL.pos_witness x hLx
        obtain ⟨wR, hwR_supp, hwR_mv, hwR_norm⟩ := spR.pos_witness x hRx
        let w : Fin n → ℝ := fun j =>
          if j ∈ L.vars then √αL * wL j else if j ∈ R.vars then √αR * wR j else 0
        refine ⟨w, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjL : j ∈ L.vars
          · simp only [w, hjL, ↓reduceIte] at hj
            have hwj : wL j ≠ 0 := fun h => hj (by simp [h])
            exact ⟨by simp [NNFReadOnce.vars, hjL], by simpa [hjL] using (hwL_supp j hwj).2⟩
          · by_cases hjR : j ∈ R.vars
            · simp only [w, hjL, hjR, ↓reduceIte] at hj
              have hwj : wR j ≠ 0 := fun h => hj (by simp [h])
              exact ⟨by simp [NNFReadOnce.vars, hjR], by simpa [hjL] using (hwR_supp j hwj).2⟩
            · simp [w, hjL, hjR] at hj
        · intro r
          simp only [Matrix.mulVec, dotProduct, mat, Matrix.of_apply]
          have hsqLne : √αL ≠ 0 := (Real.sqrt_pos.mpr hαL).ne'
          have hsqRne : √αR ≠ 0 := (Real.sqrt_pos.mpr hαR).ne'
          by_cases h0 : r.1 = 0
          · simp only [h0, ↓reduceDIte, ↓reduceIte]
            calc ∑ j : Fin n,
                  (if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j else 0) * w j
                = ∑ j : Fin n, spL.mat ⟨0, zero_lt_one_add _⟩ j * wL j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hjL : j ∈ L.vars
                  · simp only [hjL, w, ↓reduceIte, cL]; field_simp [hsqLne]
                  · have hw0 : wL j = 0 := by by_contra hne; exact hjL (hwL_supp j hne).1
                    simp [hjL, hw0]
              _ = 1 := by simpa [Matrix.mulVec, dotProduct] using hwL_mv ⟨0, zero_lt_one_add _⟩
          · simp only [h0, ↓reduceDIte, ↓reduceIte]
            by_cases h1 : r.1 = 1
            · simp only [h1, ↓reduceDIte]
              calc ∑ j : Fin n,
                    (if j ∈ L.vars then cL * spL.mat ⟨0, zero_lt_one_add _⟩ j
                      else if j ∈ R.vars then -(cR * spR.mat ⟨0, zero_lt_one_add _⟩ j)
                      else 0) * w j
                  = ∑ j : Fin n, (spL.mat ⟨0, zero_lt_one_add _⟩ j * wL j -
                      spR.mat ⟨0, zero_lt_one_add _⟩ j * wR j) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hjL : j ∈ L.vars
                    · have hwR0 : wR j = 0 := by
                        by_contra hne; exact hdisj_notR j hjL (hwR_supp j hne).1
                      simp only [hjL, w, hwR0, ↓reduceIte, cL, mul_zero, sub_zero]
                      field_simp [hsqLne]
                    · by_cases hjR : j ∈ R.vars
                      · have hwL0 : wL j = 0 := by
                          by_contra hne; exact hjL (hwL_supp j hne).1
                        simp only [hjL, hjR, w, hwL0, ↓reduceIte, cR, mul_zero, zero_sub]
                        field_simp [hsqRne]
                      · have hwL0 : wL j = 0 := by
                          by_contra hne; exact hjL (hwL_supp j hne).1
                        have hwR0 : wR j = 0 := by
                          by_contra hne; exact hjR (hwR_supp j hne).1
                        simp [hjL, hjR, hwL0, hwR0]
                _ = (∑ j : Fin n, spL.mat ⟨0, zero_lt_one_add _⟩ j * wL j) -
                    (∑ j : Fin n, spR.mat ⟨0, zero_lt_one_add _⟩ j * wR j) :=
                    Finset.sum_sub_distrib _ _
                _ = 1 - 1 := by
                    have hL1 := hwL_mv ⟨0, zero_lt_one_add _⟩
                    have hR1 := hwR_mv ⟨0, zero_lt_one_add _⟩
                    simp only [Matrix.mulVec, dotProduct, ↓reduceIte] at hL1 hR1
                    rw [hL1, hR1]
                _ = 0 := sub_self 1
            · simp only [h1, ↓reduceDIte]
              by_cases hL : r.1 < 2 + spL.auxDim
              · simp only [hL, ↓reduceDIte]
                calc ∑ j : Fin n,
                      (if j ∈ L.vars then cL * spL.mat ⟨r.1 - 1, by omega⟩ j else 0) * w j
                    = ∑ j : Fin n, spL.mat ⟨r.1 - 1, by omega⟩ j * wL j := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      by_cases hjL : j ∈ L.vars
                      · simp only [hjL, w, ↓reduceIte, cL]; field_simp [hsqLne]
                      · have hw0 : wL j = 0 := by
                          by_contra hne; exact hjL (hwL_supp j hne).1
                        simp [hjL, hw0]
                  _ = 0 := by
                      have hne : r.1 - 1 ≠ 0 := by omega
                      simpa [Matrix.mulVec, dotProduct, hne] using
                        hwL_mv ⟨r.1 - 1, by omega⟩
              · simp only [hL, ↓reduceDIte]
                calc ∑ j : Fin n,
                      (if j ∈ R.vars then cR * spR.mat ⟨r.1 - 1 - spL.auxDim, by omega⟩ j
                        else 0) * w j
                    = ∑ j : Fin n, spR.mat ⟨r.1 - 1 - spL.auxDim, by omega⟩ j * wR j := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      by_cases hjR : j ∈ R.vars
                      · simp only [hjR, hdisj_notL j hjR, w, ↓reduceIte, cR]
                        field_simp [hsqRne]
                      · have hw0 : wR j = 0 := by
                          by_contra hne; exact hjR (hwR_supp j hne).1
                        simp [hjR, hw0]
                  _ = 0 := by
                      have hne : r.1 - 1 - spL.auxDim ≠ 0 := by omega
                      simpa [Matrix.mulVec, dotProduct, hne] using
                        hwR_mv ⟨r.1 - 1 - spL.auxDim, by omega⟩
        · calc ∑ j : Fin n, w j ^ 2
              ≤ ∑ j : Fin n, (αL * wL j ^ 2 + αR * wR j ^ 2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                simp only [w]
                split_ifs
                · rw [mul_pow, Real.sq_sqrt hαL.le]
                  linarith [mul_nonneg hαR.le (sq_nonneg (wR j))]
                · rw [mul_pow, Real.sq_sqrt hαR.le]
                  linarith [mul_nonneg hαL.le (sq_nonneg (wL j))]
                · rw [zero_pow two_ne_zero]; positivity
            _ = αL * (∑ j : Fin n, wL j ^ 2) + αR * (∑ j : Fin n, wR j ^ 2) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ αL * √sL + αR * √sR :=
                add_le_add (mul_le_mul_of_nonneg_left hwL_norm hαL.le)
                  (mul_le_mul_of_nonneg_left hwR_norm hαR.le)
            _ = √((L.and R).vars.length : ℝ) := by
                have h1 : αL * √sL = sL / √s := by
                  simp only [αL, Real.sqrt_div hsL.le]
                  field_simp [(Real.sqrt_pos.mpr hs).ne']
                  rw [Real.sq_sqrt hsL.le]
                have h2 : αR * √sR = sR / √s := by
                  simp only [αR, Real.sqrt_div hsR.le]
                  field_simp [(Real.sqrt_pos.mpr hs).ne']
                  rw [Real.sq_sqrt hsR.le]
                rw [h1, h2, ← add_div]
                have hsqrt : s / √s = √s := by
                  field_simp [(Real.sqrt_pos.mpr hs).ne']
                  rw [Real.sq_sqrt hs.le]
                rw [hsqrt]
                simp [s, sL, sR, NNFReadOnce.vars]
      neg_witness := fun x hx => by
        have hLR : L.eval x = false ∨ R.eval x = false := by
          cases hL : L.eval x <;> cases hR : R.eval x <;> simp_all [NNFReadOnce.eval]
        rcases hLR with hLx | hRx
        · obtain ⟨uL, huL0, huL_zero, huL_norm⟩ := spL.neg_witness x hLx
          let u : Fin (1 + (1 + spL.auxDim + spR.auxDim)) → ℝ := fun r =>
            if h0 : r.1 = 0 then 1
            else if h1 : r.1 = 1 then 0
            else if hL : r.1 < 2 + spL.auxDim then uL ⟨r.1 - 1, by omega⟩
            else 0
          have hmtu (j : Fin n) : (matᵀ *ᵥ u) j =
              if j ∈ L.vars then cL * (spL.matᵀ *ᵥ uL) j else 0 := by
            by_cases hjL : j ∈ L.vars
            · simp only [hjL, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Finset.mul_sum]
              let fEmb : Fin (1 + spL.auxDim) ↪ Fin (1 + (1 + spL.auxDim + spR.auxDim)) :=
                ⟨fun r => if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 + 1, by omega⟩,
                  fun a b h => by
                    dsimp only at h
                    split_ifs at h with ha hb hb <;>
                      (have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))⟩
              have hfEmb (r : Fin (1 + spL.auxDim)) :
                  fEmb r = if r.1 = 0 then ⟨0, by omega⟩ else ⟨r.1 + 1, by omega⟩ := rfl
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map fEmb))]
              · rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [hfEmb r]
                by_cases hr0 : r.1 = 0
                · have hr : r = ⟨0, zero_lt_one_add _⟩ := Fin.ext hr0
                  subst hr
                  simp only [↓reduceIte, mat, u, Matrix.of_apply, ↓reduceDIte, hjL, huL0]; ring
                · have h1 : ¬ r.1 + 1 = 0 := by omega
                  have h2 : ¬ r.1 + 1 = 1 := by omega
                  have h3 : r.1 + 1 < 2 + spL.auxDim := by omega
                  simp only [hr0, ↓reduceIte, mat, u, Matrix.of_apply, h1, h2, h3, ↓reduceDIte, hjL]
                  have hfin : (⟨r.1 + 1 - 1, by omega⟩ : Fin (1 + spL.auxDim)) = r :=
                    Fin.ext (by dsimp only; omega)
                  rw [hfin]; ring
              · intro r _ hrnot
                by_cases hr0 : r.1 = 0
                · exact (hrnot (Finset.mem_map.mpr
                    ⟨⟨0, zero_lt_one_add _⟩, Finset.mem_univ _,
                      by rw [hfEmb]; exact Fin.ext (by simp [hr0])⟩)).elim
                · by_cases hr1 : r.1 = 1
                  · simp only [u, hr1, one_ne_zero, ↓reduceDIte, mul_zero]
                  · by_cases hrL : r.1 < 2 + spL.auxDim
                    · exact (hrnot (Finset.mem_map.mpr
                        ⟨⟨r.1 - 1, by omega⟩, Finset.mem_univ _,
                          by
                            rw [hfEmb]
                            have hne : r.1 - 1 ≠ 0 := by omega
                            simp only [hne, ↓reduceIte]
                            exact Fin.ext (by dsimp only; omega)⟩)).elim
                    · simp only [u, hr0, hr1, hrL, ↓reduceDIte, mul_zero]
            · simp only [hjL, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              refine Finset.sum_eq_zero fun r _ => ?_
              simp only [mat, u, Matrix.of_apply, hjL, ↓reduceIte]
              split_ifs <;> simp
          refine ⟨u, by simp [u], ?_, ?_⟩
          · intro j _ htrue
            rw [hmtu j]
            by_cases hjL : j ∈ L.vars
            · simp only [hjL, ↓reduceIte] at htrue ⊢
              rw [huL_zero j hjL htrue, mul_zero]
            · simp [hjL]
          · calc ∑ j : Fin n, (matᵀ *ᵥ u) j ^ 2
                ≤ ∑ j : Fin n, cL ^ 2 * (spL.matᵀ *ᵥ uL) j ^ 2 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [hmtu j]; split_ifs
                  · rw [mul_pow]
                  · rw [zero_pow two_ne_zero]; positivity
              _ = (1 / αL) * ∑ j : Fin n, (spL.matᵀ *ᵥ uL) j ^ 2 := by
                  rw [← Finset.mul_sum, hcL_sq]
              _ ≤ (1 / αL) * √sL := mul_le_mul_of_nonneg_left huL_norm (by positivity)
              _ = √((L.and R).vars.length : ℝ) := by
                  simp only [αL, Real.sqrt_div hsL.le]
                  field_simp [(Real.sqrt_pos.mpr hsL).ne', (Real.sqrt_pos.mpr hs).ne']
                  simp [s, sL, sR, NNFReadOnce.vars]
        · obtain ⟨uR, huR0, huR_zero, huR_norm⟩ := spR.neg_witness x hRx
          let u : Fin (1 + (1 + spL.auxDim + spR.auxDim)) → ℝ := fun r =>
            if h0 : r.1 = 0 then 1
            else if h1 : r.1 = 1 then -1
            else if hL : r.1 < 2 + spL.auxDim then 0
            else uR ⟨r.1 - 1 - spL.auxDim, by omega⟩
          have hmtu (j : Fin n) : (matᵀ *ᵥ u) j =
              if j ∈ R.vars then cR * (spR.matᵀ *ᵥ uR) j else 0 := by
            by_cases hjR : j ∈ R.vars
            · have hjL : j ∉ L.vars := hdisj_notL j hjR
              simp only [hjR, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                Finset.mul_sum]
              let fEmb : Fin (1 + spR.auxDim) ↪ Fin (1 + (1 + spL.auxDim + spR.auxDim)) :=
                ⟨fun r => if r.1 = 0 then ⟨1, by omega⟩ else ⟨r.1 + 1 + spL.auxDim, by omega⟩,
                  fun a b h => by
                    dsimp only at h
                    split_ifs at h with ha hb hb <;>
                      (have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))⟩
              have hfEmb (r : Fin (1 + spR.auxDim)) :
                  fEmb r = if r.1 = 0 then ⟨1, by omega⟩ else ⟨r.1 + 1 + spL.auxDim, by omega⟩ :=
                rfl
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map fEmb))]
              · rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [hfEmb r]
                by_cases hr0 : r.1 = 0
                · have hr : r = ⟨0, zero_lt_one_add _⟩ := Fin.ext hr0
                  subst hr
                  simp only [↓reduceIte, mat, u, Matrix.of_apply, ↓reduceDIte, one_ne_zero, hjL,
                    hjR, huR0]; ring
                · have h1 : ¬ r.1 + 1 + spL.auxDim = 0 := by omega
                  have h2 : ¬ r.1 + 1 + spL.auxDim = 1 := by omega
                  have h3 : ¬ r.1 + 1 + spL.auxDim < 2 + spL.auxDim := by omega
                  simp only [hr0, ↓reduceIte, mat, u, Matrix.of_apply, h1, h2, h3, ↓reduceDIte, hjR]
                  have hfin : (⟨r.1 + 1 + spL.auxDim - 1 - spL.auxDim, by omega⟩ :
                      Fin (1 + spR.auxDim)) = r := Fin.ext (by dsimp only; omega)
                  rw [hfin]; ring
              · intro r _ hrnot
                by_cases hr0 : r.1 = 0
                · simp only [mat, Matrix.of_apply, hr0, hjL, ↓reduceDIte, ↓reduceIte, zero_mul]
                · by_cases hr1 : r.1 = 1
                  · exact (hrnot (Finset.mem_map.mpr
                      ⟨⟨0, zero_lt_one_add _⟩, Finset.mem_univ _,
                        by rw [hfEmb]; exact Fin.ext (by simp [hr1])⟩)).elim
                  · by_cases hrL : r.1 < 2 + spL.auxDim
                    · simp only [u, hr0, hr1, hrL, ↓reduceDIte, mul_zero]
                    · exact (hrnot (Finset.mem_map.mpr
                        ⟨⟨r.1 - 1 - spL.auxDim, by omega⟩, Finset.mem_univ _,
                          by
                            rw [hfEmb]
                            have hne : r.1 - 1 - spL.auxDim ≠ 0 := by omega
                            simp only [hne, ↓reduceIte]
                            exact Fin.ext (by dsimp only; omega)⟩)).elim
            · simp only [hjR, ↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              have h01 : ∑ r : Fin (1 + (1 + spL.auxDim + spR.auxDim)), mat r j * u r =
                  mat ⟨0, by omega⟩ j * u ⟨0, by omega⟩ +
                    mat ⟨1, by omega⟩ j * u ⟨1, by omega⟩ := by
                have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} :
                    Finset (Fin (1 + (1 + spL.auxDim + spR.auxDim)))) ⊆ Finset.univ :=
                  Finset.subset_univ _
                rw [← Finset.sum_subset hsub]
                · rw [Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h)]
                · intro r _ hrnot
                  have hr0 : r.1 ≠ 0 := fun h =>
                    hrnot (by simp [show r = ⟨0, by omega⟩ from Fin.ext h])
                  have hr1 : r.1 ≠ 1 := fun h =>
                    hrnot (by simp [show r = ⟨1, by omega⟩ from Fin.ext h])
                  by_cases hrL : r.1 < 2 + spL.auxDim
                  · simp only [u, hr0, hr1, hrL, ↓reduceDIte, mul_zero]
                  · simp only [mat, Matrix.of_apply, hr0, hr1, hrL, ↓reduceDIte, hjR, ↓reduceIte,
                      zero_mul]
              rw [h01]
              simp only [mat, u, Matrix.of_apply, one_ne_zero, ↓reduceDIte, hjR, ↓reduceIte]
              split_ifs <;> ring
          refine ⟨u, by simp [u], ?_, ?_⟩
          · intro j _ htrue
            rw [hmtu j]
            by_cases hjR : j ∈ R.vars
            · have hjL : j ∉ L.vars := hdisj_notL j hjR
              simp only [hjL, ↓reduceIte] at htrue
              simp only [hjR, ↓reduceIte]
              rw [huR_zero j hjR htrue, mul_zero]
            · simp [hjR]
          · calc ∑ j : Fin n, (matᵀ *ᵥ u) j ^ 2
                ≤ ∑ j : Fin n, cR ^ 2 * (spR.matᵀ *ᵥ uR) j ^ 2 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [hmtu j]; split_ifs
                  · rw [mul_pow]
                  · rw [zero_pow two_ne_zero]; positivity
              _ = (1 / αR) * ∑ j : Fin n, (spR.matᵀ *ᵥ uR) j ^ 2 := by
                  rw [← Finset.mul_sum, hcR_sq]
              _ ≤ (1 / αR) * √sR := mul_le_mul_of_nonneg_left huR_norm (by positivity)
              _ = √((L.and R).vars.length : ℝ) := by
                  simp only [αR, Real.sqrt_div hsR.le]
                  field_simp [(Real.sqrt_pos.mpr hsR).ne', (Real.sqrt_pos.mpr hs).ne']
                  simp [s, sL, sR, NNFReadOnce.vars] }

private noncomputable def buildSubSpanProgram {n : ℕ} :
    ∀ (T : NNFReadOnce (Fin n)), T.vars.Nodup → SubSpanProgram T
  | .lit i₀ neg, _ => subSpanLit i₀ neg
  | .or L R, hnd =>
    let ⟨hndL, hndR, hdisj⟩ := List.nodup_append.mp hnd
    subSpanOr L R (buildSubSpanProgram L hndL) (buildSubSpanProgram R hndR) hdisj
  | .and L R, hnd =>
    let ⟨hndL, hndR, hdisj⟩ := List.nodup_append.mp hnd
    subSpanAnd L R (buildSubSpanProgram L hndL) (buildSubSpanProgram R hndR) hdisj

/-- **Weighted span program for read-once formulas**: every `n`-variable read-once formula `F`
admits a span program `(auxDim, pol, mat)` with target vector `e₀ ∈ ℝ^{1 + auxDim}` and both
positive and negative witness sizes at most `√n`. -/
theorem exists_readOnce_span_program {n : ℕ} (F : ReadOnceFormula n) :
    ∃ (auxDim : ℕ) (pol : Fin n → Bool) (mat : Matrix (Fin (1 + auxDim)) (Fin n) ℝ),
      (∀ x : BitString n, F.evalBool x = true →
        ∃ w : Fin n → ℝ,
          (∀ i, w i ≠ 0 → xor (x i) (pol i) = true) ∧
          (∀ r : Fin (1 + auxDim), (mat *ᵥ w) r = if r.1 = 0 then 1 else 0) ∧
          ∑ i : Fin n, w i ^ 2 ≤ √(n : ℝ)) ∧
      (∀ x : BitString n, F.evalBool x = false →
        ∃ u : Fin (1 + auxDim) → ℝ,
          u ⟨0, Nat.add_pos_left Nat.one_pos auxDim⟩ = 1 ∧
          (∀ i : Fin n, xor (x i) (pol i) = true → (matᵀ *ᵥ u) i = 0) ∧
          ∑ i : Fin n, (matᵀ *ᵥ u) i ^ 2 ≤ √(n : ℝ)) := by
  let N := NNFReadOnce.toNNF false F.tree
  have hN_vars : N.vars = F.tree.vars := NNFReadOnce.vars_toNNF false F.tree
  have hN_nd : N.vars.Nodup := hN_vars ▸ F.nodup
  have hN_all : ∀ i : Fin n, i ∈ N.vars := fun i => hN_vars ▸ F.mem_all i
  have hN_len : N.vars.length = n := by
    have h1 : N.vars.toFinset = Finset.univ := by ext i; simp [hN_all i]
    have h2 := List.toFinset_card_of_nodup hN_nd
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  let sp := buildSubSpanProgram N hN_nd
  refine ⟨sp.auxDim, sp.pol, sp.mat, fun x hx => ?_, fun x hx => ?_⟩
  · have hNe : N.eval x = true := by
      rw [show N.eval x = xor (F.tree.eval x) false from NNFReadOnce.eval_toNNF false F.tree x]
      simpa [ReadOnceFormula.evalBool] using hx
    obtain ⟨w, hw1, hw2, hw3⟩ := sp.pos_witness x hNe
    exact ⟨w, fun i hi => (hw1 i hi).2, hw2, hw3.trans_eq (by rw [hN_len])⟩
  · have hNe : N.eval x = false := by
      rw [show N.eval x = xor (F.tree.eval x) false from NNFReadOnce.eval_toNNF false F.tree x]
      simpa [ReadOnceFormula.evalBool] using hx
    obtain ⟨u, hu1, hu2, hu3⟩ := sp.neg_witness x hNe
    exact ⟨u, hu1, fun i hi => hu2 i (hN_all i) hi, hu3.trans_eq (by rw [hN_len])⟩

end Papers.arxiv_2511_17227
