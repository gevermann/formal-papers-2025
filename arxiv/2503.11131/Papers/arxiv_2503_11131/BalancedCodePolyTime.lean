module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2503_11131.BalancedCode

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of `balancedCodeMatrix` (`arXiv:2503.11131`, §3)

This module proves that the explicit Reed–Solomon + Hadamard `ε`-balanced generator matrix
`balancedCodeMatrix F R` (defined in `Papers.arxiv_2503_11131.BalancedCode`) is computable in
deterministic polynomial time (`computableInPolyTime_balancedCodeMatrix`) for every fixed finite
field `F` and fixed reciprocal error parameter `R : ℕ`.
-/

public section

namespace Papers.arxiv_2503_11131

open Turing.MultiTapeTM ComputableInPolyTime

private theorem length_encList_F_le {F : Type} [Finite F] (l : List F) :
    (encList (encFinite F) l).length ≤ l.length * (2 * Nat.card F + 2) := by
  have h1 := length_encList_le (encFinite F) l (b := Nat.card F)
    (fun a _ => (length_encFinite_lt a).le)
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

private theorem computableInPolyTime_add_F (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : F × F => p.1 + p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_sub_F (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : F × F => p.1 - p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_mul_F (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : F × F => p.1 * p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_eqZero_F (F : Type) [Field F] [Finite F] [DecidableEq F] :
    ComputableInPolyTime (fun a : F => decide (a = 0)) (encFinite F) encBool :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_polyShiftAdd (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun q : (List F × List F) × F => polyShiftAdd q.1.1 q.2 q.1.2)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
      (encList (encFinite F)) := by
  have hsub := computableInPolyTime_sub_F F
  have hmul := computableInPolyTime_mul_F F
  have hg : ComputableInPolyTime (fun q : (List F × List F) × F => q.1.1)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
      (encList (encFinite F)) := (fst _ _).fst'
  have hsh : ComputableInPolyTime (fun q : (List F × List F) × F => q.2 :: q.1.2)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
      (encList (encFinite F)) := (snd _ _).cons' (fst _ _).snd'
  have hd : ComputableInPolyTime (fun q : (List F × List F) × F => q.1.1.length - 1)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
      encUnary := by fun_prop
  have htop : ComputableInPolyTime
      (fun q : (List F × List F) × F => (q.2 :: q.1.2).getD (q.1.1.length - 1) 0)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
      (encFinite F) := listGetDWithInput hsh hd 0
  have hres : ComputableInPolyTime
      (fun q : (List F × List F) × F =>
        (List.range (q.1.1.length - 1)).map fun i =>
          (q.2 :: q.1.2).getD i 0 - (q.2 :: q.1.2).getD (q.1.1.length - 1) 0 * q.1.1.getD i 0)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
      (encList (encFinite F)) := by
    refine mapWithInput (range.comp hd) ?_
    have h1 : ComputableInPolyTime
        (fun p : ((List F × List F) × F) × ℕ => (p.1.2 :: p.1.1.2).getD p.2 0)
        (encPair (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
          encUnary) (encFinite F) :=
      listGetDWithInput (hsh.comp (fst _ _)) (snd _ _) 0
    have h2 : ComputableInPolyTime
        (fun p : ((List F × List F) × F) × ℕ => p.1.1.1.getD p.2 0)
        (encPair (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F))
          encUnary) (encFinite F) :=
      listGetDWithInput (hg.comp (fst _ _)) (snd _ _) 0
    exact hsub.comp (h1.prod (hmul.comp ((htop.comp (fst _ _)).prod h2)))
  exact hres

private theorem computableInPolyTime_polyModMonic (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : List F × List F => polyModMonic p.1 p.2)
      (encPair (encList (encFinite F)) (encList (encFinite F))) (encList (encFinite F)) := by
  have hstep := computableInPolyTime_polyShiftAdd F
  have hinit : ComputableInPolyTime
      (fun p : List F × List F => List.replicate (p.2.length - 1) (0 : F))
      (encPair (encList (encFinite F)) (encList (encFinite F))) (encList (encFinite F)) := by
    fun_prop
  have hlist : ComputableInPolyTime (fun p : List F × List F => p.1.reverse)
      (encPair (encList (encFinite F)) (encList (encFinite F))) (encList (encFinite F)) := by
    fun_prop
  let CF := 2 * Nat.card F + 2
  have h := (foldlWith_spec (encA := encFinite F) (encL := encList (encFinite F))
    (encB := encList (encFinite F)) (par := Prod.snd) (list := fun p => p.1.reverse)
    (step := fun g rem a => polyShiftAdd g a rem)
    (snd _ _) hlist hinit hstep
    (fun p _ rem => rem.length = p.2.length - 1)
    (fun p => by simp)
    (fun p _ rem a _ _ => length_polyShiftAdd p.2 a rem)
    (size := fun p => p.2.length * CF)
    (by
      refine PolyBounded.of_forall_le CF 1 fun p => ?_
      have hlen : p.2.length ≤
          (encPair (encList (encFinite F)) (encList (encFinite F)) p).length :=
        (length_le_length_encList (encFinite F) p.2).trans (length_le_encPair_right _ _ p)
      nlinarith)
    (fun p _ rem _ hrem => by
      exact (length_encList_F_le rem).trans (Nat.mul_le_mul_right CF (by omega)))).1
  exact h

private theorem computableInPolyTime_polyMulMod (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : List F × List F × List F => polyMulMod p.1 p.2.1 p.2.2)
      (encPair (encList (encFinite F)) (encPair (encList (encFinite F)) (encList (encFinite F))))
      (encList (encFinite F)) := by
  have hadd := computableInPolyTime_add_F F
  have hmul := computableInPolyTime_mul_F F
  have hsh := computableInPolyTime_polyShiftAdd F
  let encP := encPair (encList (encFinite F)) (encList (encFinite F))
  let encS := encList (encFinite F)
  have hstep : ComputableInPolyTime
      (fun q : ((List F × List F) × List F) × F =>
        let shifted := polyShiftAdd q.1.1.1 0 q.1.2
        (List.range (q.1.1.1.length - 1)).map fun i =>
          shifted.getD i 0 + q.2 * q.1.1.2.getD i 0)
      (encPair (encPair encP encS) (encFinite F)) encS := by
    have hshift : ComputableInPolyTime
        (fun q : ((List F × List F) × List F) × F => polyShiftAdd q.1.1.1 0 q.1.2)
        (encPair (encPair encP encS) (encFinite F)) encS :=
      hsh.comp ((((fst _ _).fst'.fst').prod (fst _ _).snd').prod (const 0))
    have hd : ComputableInPolyTime
        (fun q : ((List F × List F) × List F) × F => q.1.1.1.length - 1)
        (encPair (encPair encP encS) (encFinite F)) encUnary := by fun_prop
    have hb : ComputableInPolyTime
        (fun q : ((List F × List F) × List F) × F => q.1.1.2)
        (encPair (encPair encP encS) (encFinite F)) encS :=
      (fst encP encS).snd'.comp (fst (encPair encP encS) (encFinite F))
    have hc : ComputableInPolyTime
        (fun q : ((List F × List F) × List F) × F => q.2)
        (encPair (encPair encP encS) (encFinite F)) (encFinite F) :=
      snd (encPair encP encS) (encFinite F)
    refine mapWithInput (range.comp hd) ?_
    have h1 := listGetDWithInput (hshift.comp (fst _ encUnary)) (snd _ encUnary) 0
    have h2 := listGetDWithInput (hb.comp (fst _ encUnary)) (snd _ encUnary) 0
    exact hadd.comp (h1.prod (hmul.comp ((hc.comp (fst _ encUnary)).prod h2)))
  let encIn := encPair (encList (encFinite F))
    (encPair (encList (encFinite F)) (encList (encFinite F)))
  have hpar : ComputableInPolyTime (fun p : List F × List F × List F => (p.1, p.2.2)) encIn encP :=
    (fst _ _).prod (snd _ _).snd'
  have hlist : ComputableInPolyTime (fun p : List F × List F × List F => p.2.1.reverse)
      encIn encS := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : List F × List F × List F => List.replicate (p.1.length - 1) (0 : F)) encIn encS := by
    fun_prop
  let CF := 2 * Nat.card F + 2
  have h := (foldlWith_spec (encA := encFinite F) (encL := encS) (encB := encS)
    (par := fun p : List F × List F × List F => (p.1, p.2.2))
    (list := fun p => p.2.1.reverse)
    (step := fun gb acc c =>
      let shifted := polyShiftAdd gb.1 0 acc
      (List.range (gb.1.length - 1)).map fun i => shifted.getD i 0 + c * gb.2.getD i 0)
    hpar hlist hinit hstep
    (fun p _ acc => acc.length = p.1.length - 1)
    (fun p => by simp)
    (fun p _ acc c _ _ => by simp)
    (size := fun p => p.1.length * CF)
    (by
      refine PolyBounded.of_forall_le CF 1 fun p => ?_
      have hlen : p.1.length ≤ (encIn p).length :=
        (length_le_length_encList (encFinite F) p.1).trans (length_le_encPair_left _ _ p)
      nlinarith)
    (fun p _ acc _ hacc =>
      (length_encList_F_le acc).trans (Nat.mul_le_mul_right CF (by omega)))).1
  exact h

/-- `listDot` is computable in deterministic polynomial time over any finite field `F`. -/
theorem computableInPolyTime_listDot (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : List F × List F => listDot p.1 p.2)
      (encPair (encList (encFinite F)) (encList (encFinite F))) (encFinite F) := by
  have hstep : ComputableInPolyTime
      (fun q : (Unit × F) × (F × F) => q.1.2 + q.2.1 * q.2.2)
      (encPair (encPair (encFinite Unit) (encFinite F)) (encPair (encFinite F) (encFinite F)))
      (encFinite F) :=
    ComputableInPolyTime.of_finite _
  have hzip : ComputableInPolyTime (fun p : List F × List F => p.1.zip p.2)
      (encPair (encList (encFinite F)) (encList (encFinite F)))
      (encList (encPair (encFinite F) (encFinite F))) :=
    ComputableInPolyTime.zip (encFinite F) (encFinite F)
  exact foldlWith (encA := encPair (encFinite F) (encFinite F))
    (encL := encList (encPair (encFinite F) (encFinite F)))
    (encB := encFinite F)
    (par := fun _ : List F × List F => ())
    (list := fun p : List F × List F => p.1.zip p.2)
    (step := fun (_ : Unit) (acc : F) (pair : F × F) => acc + pair.1 * pair.2)
    (const ()) hzip (const 0) hstep (B := fun _ => Nat.card F) (.const _)
    (fun _ _ _ => (length_encFinite_lt _).le)

private theorem computableInPolyTime_polyPowers_step (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) =>
        (polyMulMod q.1.1 q.2.1 q.1.2, q.2.2 ++ [q.2.1]))
      (encPair
        (encPair (encList (encFinite F)) (encList (encFinite F)))
        (encPair (encList (encFinite F)) (encList (encList (encFinite F)))))
      (encPair (encList (encFinite F)) (encList (encList (encFinite F)))) := by
  have hmul := computableInPolyTime_polyMulMod F
  let encVec := encList (encFinite F)
  let encP := encPair encVec encVec
  let encS := encPair encVec (encList encVec)
  let encQ := encPair encP encS
  have hg : ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) => q.1.1)
      encQ encVec := (fst encVec encVec).comp (fst encP encS)
  have ha : ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) => q.1.2)
      encQ encVec := (snd encVec encVec).comp (fst encP encS)
  have hcur : ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) => q.2.1)
      encQ encVec := (fst encVec (encList encVec)).comp (snd encP encS)
  have hacc : ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) => q.2.2)
      encQ (encList encVec) := (snd encVec (encList encVec)).comp (snd encP encS)
  have h1 : ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) =>
        polyMulMod q.1.1 q.2.1 q.1.2)
      encQ encVec :=
    (hmul.comp (hg.prod (hcur.prod ha))).of_enc_eq fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun q : (List F × List F) × (List F × List (List F)) => q.2.2 ++ [q.2.1])
      encQ (encList encVec) :=
    listAppend' hacc (hcur.cons' (const []))
  exact h1.prod h2

private theorem polyPowers_size_bound (F : Type) [Finite F] :
    PolyBounded
      (fun p : (List F × List F) × ℕ =>
        (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) encUnary p).length)
      (fun p : (List F × List F) × ℕ =>
        let CF := 2 * Nat.card F + 2
        2 * ((p.1.1.length + 1) * CF) + 1 + p.2 * (2 * ((p.1.1.length + 1) * CF) + 2)) := by
  let encVec := encList (encFinite F)
  let encP := encPair encVec encVec
  let encIn := encPair encP encUnary
  let CF := 2 * Nat.card F + 2
  have hlen1 (p : (List F × List F) × ℕ) : p.1.1.length ≤ (encIn p).length :=
    (length_le_length_encList (encFinite F) p.1.1).trans
      ((length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p))
  have hlen2 (p : (List F × List F) × ℕ) : p.2 ≤ (encIn p).length := by
    have h := length_le_encPair_right encP encUnary p
    rw [encUnary_apply, List.length_replicate] at h
    exact h
  refine PolyBounded.of_forall_le (4 * CF + 4) 2 fun p => ?_
  have h1 := hlen1 p
  have h2 := hlen2 p
  dsimp only [encIn, encP, encVec] at h1 h2
  set L := (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) encUnary p).length
  have hprod : (p.1.1.length + 1) * p.2 ≤ (L + 1) * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlin1 : p.1.1.length + 1 ≤ (L + 1) * (L + 1) :=
    le_trans (by omega) (Nat.le_mul_self (L + 1))
  have hlin2 : p.2 ≤ (L + 1) * (L + 1) :=
    le_trans (by omega) (Nat.le_mul_self (L + 1))
  have hCF_prod : (p.1.1.length + 1) * p.2 * CF ≤ (L + 1) * (L + 1) * CF :=
    Nat.mul_le_mul_right CF hprod
  have hCF_lin : (p.1.1.length + 1) * CF ≤ (L + 1) * (L + 1) * CF :=
    Nat.mul_le_mul_right CF hlin1
  dsimp only
  change 2 * ((p.1.1.length + 1) * CF) + 1 + p.2 * (2 * ((p.1.1.length + 1) * CF) + 2) ≤
    (4 * CF + 4) * (L + 1) ^ 2
  nlinarith

private theorem computableInPolyTime_polyPowers (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : (List F × List F) × ℕ => polyPowers p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encFinite F)) (encList (encFinite F))) encUnary)
      (encList (encList (encFinite F))) := by
  let encVec := encList (encFinite F)
  let encP := encPair encVec encVec
  let encS := encPair encVec (encList encVec)
  let encIn := encPair encP encUnary
  have hstep := computableInPolyTime_polyPowers_step F
  have hinit : ComputableInPolyTime
      (fun p : (List F × List F) × ℕ =>
        ((1 : F) :: List.replicate (p.1.1.length - 1 - 1) 0, ([] : List (List F))))
      encIn encS := by
    have hlen : ComputableInPolyTime (fun p : (List F × List F) × ℕ => p.1.1.length)
        encIn encUnary :=
      (length (enc := encFinite F)).comp ((fst encVec encVec).comp (fst encP encUnary))
    have hcnt : ComputableInPolyTime (fun p : (List F × List F) × ℕ => p.1.1.length - 1 - 1)
        encIn encUnary :=
      unary_sub.comp ((unary_sub.comp (hlen.prod (const 1))).prod (const 1))
    have h1 : ComputableInPolyTime
        (fun p : (List F × List F) × ℕ => (1 : F) :: List.replicate (p.1.1.length - 1 - 1) 0)
        encIn encVec :=
      (const (1 : F)).cons' (replicate hcnt (const (0 : F)))
    exact h1.prod (const [])
  let CF := 2 * Nat.card F + 2
  have h : ComputableInPolyTime
      (fun p : (List F × List F) × ℕ =>
        (fun st : List F × List (List F) =>
          (polyMulMod p.1.1 st.1 p.1.2, st.2 ++ [st.1]))^[p.2]
          ((1 : F) :: List.replicate (p.1.1.length - 1 - 1) 0, ([] : List (List F))))
      encIn encS :=
    (iterateWith_spec (encPar := encP) (encState := encS)
      (par := Prod.fst) (count := Prod.snd)
      (step := fun ga st => (polyMulMod ga.1 st.1 ga.2, st.2 ++ [st.1]))
      (fst encP encUnary) (snd encP encUnary) hinit hstep
      (fun p i st =>
        st.1.length ≤ p.1.1.length + 1 ∧ st.2.length = i ∧
        ∀ v ∈ st.2, v.length ≤ p.1.1.length + 1)
      (fun p => by
        simp only [List.length_cons, List.length_replicate, List.length_nil,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        omega)
      (fun p i st _ hinv => by
        refine ⟨by rw [length_polyMulMod]; omega, by simp [hinv.2.1], fun v hv => ?_⟩
        rcases List.mem_append.1 hv with hv' | hv'
        · exact hinv.2.2 v hv'
        · rw [List.mem_singleton.1 hv']; exact hinv.1)
      (size := fun p =>
        2 * ((p.1.1.length + 1) * CF) + 1 + p.2 * (2 * ((p.1.1.length + 1) * CF) + 2))
      (polyPowers_size_bound F)
      (fun p i st hi hinv => by
        have hst1 : (encList (encFinite F) st.1).length ≤ (p.1.1.length + 1) * CF :=
          (length_encList_F_le st.1).trans (Nat.mul_le_mul_right CF hinv.1)
        have hst2 : (encList (encList (encFinite F)) st.2).length ≤
            p.2 * (2 * ((p.1.1.length + 1) * CF) + 2) := by
          have h := length_encList_le (encList (encFinite F)) st.2 (b := (p.1.1.length + 1) * CF)
            (fun v hv => (length_encList_F_le v).trans (Nat.mul_le_mul_right CF (hinv.2.2 v hv)))
          exact h.trans (Nat.mul_le_mul (hinv.2.1 ▸ hi) (by omega))
        simp only [encS, encVec, length_encPair]
        omega)).1
  have hiter_eq : ∀ p : (List F × List F) × ℕ,
      ((fun st : List F × List (List F) =>
        (polyMulMod p.1.1 st.1 p.1.2, st.2 ++ [st.1]))^[p.2]
        ((1 : F) :: List.replicate (p.1.1.length - 1 - 1) 0, ([] : List (List F)))).2 =
      polyPowers p.1.1 p.1.2 p.2 :=
    fun p => (polyPowers_eq_iterate p.1.1 p.1.2 p.2).symm
  exact ((snd encVec (encList encVec)).comp h).of_enc_eq fun p =>
    congrArg (encList (encList (encFinite F))) (hiter_eq p).symm

private theorem computableInPolyTime_enumVecs_bounded (F : Type) [Field F] [Fintype F]
    (R : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        enumVecs (Finset.univ.toList : List F)
          (min p.2 (balancedDegParam (Fintype.card F) R p.1)))
      (encPair encUnary encUnary) (encList (encList (encFinite F))) := by
  let q := Fintype.card F
  let elems : List F := Finset.univ.toList
  have helems_len : elems.length = q := Finset.length_toList _
  have hstep : ComputableInPolyTime
      (fun acc : List (List F) => acc.flatMap fun v => elems.map fun a => a :: v)
      (encList (encList (encFinite F))) (encList (encList (encFinite F))) := by
    refine flatMapWithInput id' ?_
    exact mapConst elems fun a _ => (const a).cons' (snd _ _)
  have hiter_eq : ∀ k : ℕ,
      (fun acc : List (List F) => acc.flatMap fun v => elems.map fun a => a :: v)^[k] [[]] =
      enumVecs elems k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  let CF := 2 * Nat.card F + 2
  have hcount : ComputableInPolyTime
      (fun p : ℕ × ℕ => min p.2 (balancedDegParam q R p.1))
      (encPair encUnary encUnary) encUnary := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => R * p.1)
        (encPair encUnary encUnary) encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.clog q (R * p.1))
        (encPair encUnary encUnary) encUnary := (unary_clog_const q).comp h1
    have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => max 1 (Nat.clog q (R * p.1)))
        (encPair encUnary encUnary) encUnary :=
      unary_max.comp ((const 1).prod h2)
    exact unary_min.comp ((snd encUnary encUnary).prod h3)
  have h := (iterate_spec (count := fun p : ℕ × ℕ => min p.2 (balancedDegParam q R p.1))
    (init := fun _ : ℕ × ℕ => ([[]] : List (List F)))
    (step := fun acc : List (List F) => acc.flatMap fun v => elems.map fun a => a :: v)
    hcount (const [[]]) hstep
    (fun p i acc => acc = enumVecs elems i)
    (fun _ => rfl)
    (fun _ i acc _ hacc => by rw [hacc]; rfl)
    (size := fun p => q * (R * p.1 + 1) * (2 * ((R * p.1 + 1) * CF) + 2))
    (by
      have hlen1 (p : ℕ × ℕ) : p.1 ≤ (encPair encUnary encUnary p).length := by
        simpa [encUnary_apply] using length_le_encPair_left encUnary encUnary p
      refine PolyBounded.of_forall_le (q * (R + 1) * (2 * (R + 1) * CF + 2)) 2 fun p => ?_
      set L := (encPair encUnary encUnary p).length
      have h1 : p.1 ≤ L := hlen1 p
      have h2 : R * p.1 + 1 ≤ (R + 1) * (L + 1) := by nlinarith
      have h3 : 2 * ((R * p.1 + 1) * CF) + 2 ≤ (2 * (R + 1) * CF + 2) * (L + 1) := by nlinarith
      calc q * (R * p.1 + 1) * (2 * ((R * p.1 + 1) * CF) + 2)
          ≤ q * ((R + 1) * (L + 1)) * ((2 * (R + 1) * CF + 2) * (L + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left q h2) h3
        _ = q * (R + 1) * (2 * (R + 1) * CF + 2) * (L + 1) ^ 2 := by ring)
    (fun p i acc hi hacc => by
      subst hacc
      have hi_le : i ≤ balancedDegParam q R p.1 := hi.trans (min_le_right _ _)
      have hq2 : 2 ≤ q := Fintype.one_lt_card
      have hm_le : balancedDegParam q R p.1 ≤ R * p.1 + 1 := balancedDegParam_le hq2
      have hqi_le : q ^ i ≤ q * (R * p.1 + 1) := by
        have hpow_le : q ^ i ≤ q ^ balancedDegParam q R p.1 :=
          Nat.pow_le_pow_right (by omega) hi_le
        refine hpow_le.trans ?_
        by_cases hclog : Nat.clog q (R * p.1) ≤ 1
        · have hm1 : balancedDegParam q R p.1 = 1 :=
            le_antisymm (max_le le_rfl hclog) (le_max_left _ _)
          rw [hm1, pow_one]
          exact Nat.le_mul_of_pos_right q (Nat.succ_pos _)
        · have hmeq : balancedDegParam q R p.1 = Nat.clog q (R * p.1) := max_eq_right (by omega)
          have hlt : q ^ (balancedDegParam q R p.1 - 1) < R * p.1 := by
            rw [hmeq]
            exact (Nat.lt_clog_iff_pow_lt (by omega : 1 < q)).1 (by omega)
          have h1 : 1 ≤ balancedDegParam q R p.1 := le_max_left 1 _
          rw [show q ^ balancedDegParam q R p.1 = q * q ^ (balancedDegParam q R p.1 - 1) by
            rw [← pow_succ', Nat.sub_add_cancel h1]]
          exact Nat.mul_le_mul_left q (by omega)
      have hlen_enc := length_encList_le (encList (encFinite F)) (enumVecs elems i)
        (b := (R * p.1 + 1) * CF) fun v hv =>
          (length_encList_F_le v).trans (Nat.mul_le_mul_right CF
            (by rw [length_mem_enumVecs elems i v hv]; omega))
      rw [length_enumVecs, helems_len] at hlen_enc
      exact hlen_enc.trans (Nat.mul_le_mul hqi_le (by omega)))).1
  simpa only [hiter_eq] using h

/-- **Polynomial-time construction of the `ε`-balanced generator matrix**: for any fixed finite
field `F` and fixed reciprocal error `R : ℕ`, `n ↦ balancedCodeMatrix F R n` (with `n` in unary)
is computable in deterministic polynomial time. -/
theorem computableInPolyTime_balancedCodeMatrix (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (R : ℕ) :
    ComputableInPolyTime (balancedCodeMatrix F R) encUnary
      (encList (encList (encFinite F))) := by
  let q := Fintype.card F
  let elems : List F := Finset.univ.toList
  let encVec := encList (encFinite F)
  let encMat := encList encVec
  have hm : ComputableInPolyTime (fun n : ℕ => balancedDegParam q R n) encUnary encUnary := by
    have h2 : ComputableInPolyTime (fun n : ℕ => Nat.clog q (R * n)) encUnary encUnary :=
      (unary_clog_const q).comp (by fun_prop)
    exact unary_max.comp ((const 1).prod h2)
  have henum : ComputableInPolyTime
      (fun p : ℕ × ℕ => enumVecs elems (min p.2 (balancedDegParam q R p.1)))
      (encPair encUnary encUnary) encMat :=
    computableInPolyTime_enumVecs_bounded F R
  have hvecs : ComputableInPolyTime (fun n : ℕ => enumVecs elems (balancedDegParam q R n))
      encUnary encMat :=
    (henum.comp (id'.prod hm)).of_enc_eq fun n => by simp
  have hallMonic : ComputableInPolyTime (fun n : ℕ => allMonicLT elems (balancedDegParam q R n))
      encUnary encMat := by
    have hr : ComputableInPolyTime (fun n : ℕ => List.range (balancedDegParam q R n - 1))
        encUnary (encList encUnary) := range.comp (unary_sub.comp (hm.prod (const 1)))
    have hev : ComputableInPolyTime
        (fun p : ℕ × ℕ => enumVecs elems (min (p.2 + 1) (balancedDegParam q R p.1)))
        (encPair encUnary encUnary) encMat :=
      henum.comp ((fst encUnary encUnary).prod
        (unary_add.comp ((snd encUnary encUnary).prod (const 1))))
    have hmap : ComputableInPolyTime
        (fun p : ℕ × ℕ => (enumVecs elems (min (p.2 + 1) (balancedDegParam q R p.1))).map
          fun v => v ++ [(1 : F)])
        (encPair encUnary encUnary) encMat :=
      mapWithInput hev (listAppend' (snd (encPair encUnary encUnary) encVec) (const [(1 : F)]))
    have hfm : ComputableInPolyTime
        (fun n : ℕ => (List.range (balancedDegParam q R n - 1)).flatMap fun j =>
          (enumVecs elems (min (j + 1) (balancedDegParam q R n))).map fun v => v ++ [(1 : F)])
        encUnary encMat :=
      flatMapWithInput hr hmap
    have hmin_eq : ∀ n : ℕ,
        ((List.range (balancedDegParam q R n - 1)).flatMap fun j =>
          (enumVecs elems (j + 1)).map fun v => v ++ [(1 : F)]) =
        (List.range (balancedDegParam q R n - 1)).flatMap fun j =>
          (enumVecs elems (min (j + 1) (balancedDegParam q R n))).map fun v => v ++ [(1 : F)] := by
      intro n
      refine List.flatMap_congr fun j hj => ?_
      have hj' : j < balancedDegParam q R n - 1 := List.mem_range.1 hj
      rw [Nat.min_eq_left (by omega)]
    exact hfm.of_enc_eq fun n => congrArg encMat (hmin_eq n)
  have hmod := computableInPolyTime_polyModMonic F
  have heq0 := computableInPolyTime_eqZero_F F
  have htest : ComputableInPolyTime
      (fun p : ℕ × List F => isIrreducibleMonic elems (balancedDegParam q R p.1) p.2)
      (encPair encUnary encVec) encBool := by
    have hres : ComputableInPolyTime
        (fun p : ℕ × List F =>
          (allMonicLT elems (balancedDegParam q R p.1)).all fun g =>
            !(polyModMonic p.2 g).all fun c => decide (c = 0))
        (encPair encUnary encVec) encBool := by
      refine allWithInput (hallMonic.comp (fst encUnary encVec)) ?_
      let encT := encPair (encPair encUnary encVec) encVec
      have hf_t : ComputableInPolyTime (fun t : (ℕ × List F) × List F => t.1.2) encT encVec :=
        (snd encUnary encVec).comp (fst (encPair encUnary encVec) encVec)
      have hg_t : ComputableInPolyTime (fun t : (ℕ × List F) × List F => t.2) encT encVec :=
        snd (encPair encUnary encVec) encVec
      have hrem : ComputableInPolyTime
          (fun t : (ℕ × List F) × List F => polyModMonic t.1.2 t.2) encT encVec :=
        (hmod.comp (hf_t.prod hg_t)).of_enc_eq fun _ => rfl
      have hall0 : ComputableInPolyTime
          (fun t : (ℕ × List F) × List F => (polyModMonic t.1.2 t.2).all fun c => decide (c = 0))
          encT encBool :=
        allWithInput hrem (heq0.comp (snd encT (encFinite F)))
      exact (bool_not.comp hall0).of_enc_eq fun _ => rfl
    exact hres
  have hfind : ComputableInPolyTime (fun n : ℕ => findIrreducible elems (balancedDegParam q R n))
      encUnary encVec := by
    have hcands : ComputableInPolyTime
        (fun n : ℕ => (enumVecs elems (balancedDegParam q R n)).map fun v => v ++ [(1 : F)])
        encUnary encMat :=
      mapWithInput hvecs (listAppend' (snd encUnary encVec) (const [(1 : F)]))
    have hdef : ComputableInPolyTime
        (fun n : ℕ => List.replicate (balancedDegParam q R n) (0 : F) ++ [(1 : F)])
        encUnary encVec :=
      listAppend' (replicate hm (const (0 : F))) (const [(1 : F)])
    exact optionGetDWithInput (findWithInput hcands htest) hdef
  have hpows := computableInPolyTime_polyPowers F
  have hdot := computableInPolyTime_listDot F
  have hres : ComputableInPolyTime
      (fun n : ℕ =>
        (enumVecs elems (balancedDegParam q R n)).flatMap fun a =>
          let pows := polyPowers (findIrreducible elems (balancedDegParam q R n)) a n
          (enumVecs elems (balancedDegParam q R n)).map fun w =>
            pows.map fun ak => listDot ak w)
      encUnary encMat := by
    refine flatMapWithInput hvecs ?_
    have hpows_na : ComputableInPolyTime
        (fun p : ℕ × List F =>
          polyPowers (findIrreducible elems (balancedDegParam q R p.1)) p.2 p.1)
        (encPair encUnary encVec) encMat :=
      (hpows.comp (((hfind.comp (fst encUnary encVec)).prod (snd encUnary encVec)).prod
        (fst encUnary encVec))).of_enc_eq fun _ => rfl
    refine mapWithInput (hvecs.comp (fst encUnary encVec)) ?_
    refine mapWithInput (hpows_na.comp (fst (encPair encUnary encVec) encVec)) ?_
    have hak : ComputableInPolyTime
        (fun t : ((ℕ × List F) × List F) × List F => t.2)
        (encPair (encPair (encPair encUnary encVec) encVec) encVec) encVec :=
      snd (encPair (encPair encUnary encVec) encVec) encVec
    have hw : ComputableInPolyTime
        (fun t : ((ℕ × List F) × List F) × List F => t.1.2)
        (encPair (encPair (encPair encUnary encVec) encVec) encVec) encVec :=
      (snd (encPair encUnary encVec) encVec).comp
        (fst (encPair (encPair encUnary encVec) encVec) encVec)
    exact (hdot.comp (hak.prod hw)).of_enc_eq fun _ => rfl
  exact hres

end Papers.arxiv_2503_11131
