module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Manuel Kauers, "Flip Graphs
   for Polynomial Multiplication", arXiv:2502.06264, https://arxiv.org/abs/2502.06264. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2502_06264.LemmasBC

import Mathlib.Tactic.IntervalCases

/-!
# Kernel-Verified Flip-Graph Certificates Over `ZMod 2` and `ZMod 3`

Sound flip-graph interpreters and kernel-verified (`decide`) flip-graph paths over `ZMod 2` and
`ZMod 3` supporting Theorems 3 and 4 (`main.tex:757-851`) of Shaoshi Chen and Manuel Kauers,
*Flip Graphs for Polynomial Multiplication* (`arXiv:2502.06264`).

## Main results

- `Papers.arxiv_2502_06264.zmod2_path_32`, `zmod2_path_42`, `zmod2_path_52`, `zmod2_path_62`,
  `zmod2_path_72`: verified flip-graph paths over `ZMod 2` reaching ranks `8, 10, 11, 13, 15`.
- `Papers.arxiv_2502_06264.zmod3_path_12`, `zmod3_path_32`: verified flip-graph paths over
  `ZMod 3` reaching ranks `4, 7`.
-/

public section

namespace Papers.arxiv_2502_06264

open scoped TensorProduct

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### 1. Shared List/Multiset Extraction Primitives -/

section ListHelpers

private theorem perm_cons_eraseIdx {α : Type*} :
    ∀ (L : List α) (k : ℕ) (hk : k < L.length), L.Perm (L[k] :: L.eraseIdx k)
  | [], _, hk => absurd hk (by simp)
  | _ :: _, 0, _ => List.Perm.refl _
  | x :: xs, k + 1, hk => by
    have hk' : k < xs.length := by simpa using hk
    have ih := perm_cons_eraseIdx xs k hk'
    simpa [List.eraseIdx_cons_succ] using (List.Perm.cons x ih).trans (List.Perm.swap _ _ _)

private theorem getElem_eraseIdx_lt {α : Type*} :
    ∀ (L : List α) (i j : ℕ) (hij : i < j) (hj : j < L.length),
      (L.eraseIdx j)[i]'(by rw [List.length_eraseIdx_of_lt hj]; omega) = L[i]'(by omega)
  | [], _, _, _, hj => absurd hj (by simp)
  | _ :: _, _, 0, hij, _ => absurd hij (by omega)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: xs, i + 1, j + 1, hij, hj => by
    simpa [List.eraseIdx_cons_succ] using getElem_eraseIdx_lt xs i j (by omega) (by simpa using hj)

private def extractPair {α : Type*} (L : List α) (i j : ℕ) : Option (α × α × List α) :=
  if h : i < j ∧ j < L.length then
    some (L[i]'(by omega), L[j]'(h.2), (L.eraseIdx j).eraseIdx i)
  else
    none

private theorem extractPair_multiset {α : Type*} {L : List α} {i j : ℕ}
    {a b : α} {rest : List α} (h : extractPair L i j = some (a, b, rest)) :
    (L : Multiset α) = a ::ₘ b ::ₘ (rest : Multiset α) := by
  unfold extractPair at h
  split_ifs at h with hlt
  rcases hlt with ⟨hij, hj⟩
  have ha : a = L[i]'(by omega) := (Prod.mk.inj (Option.some.inj h)).1.symm
  have hb : b = L[j]'hj := (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1.symm
  have hr : rest = (L.eraseIdx j).eraseIdx i :=
    (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2.symm
  subst ha; subst hb; subst hr
  have hi' : i < (L.eraseIdx j).length := by rw [List.length_eraseIdx_of_lt hj]; omega
  have hp1 : L.Perm (L[j]'hj :: L.eraseIdx j) := perm_cons_eraseIdx L j hj
  have hp2 : (L.eraseIdx j).Perm ((L.eraseIdx j)[i]'hi' :: (L.eraseIdx j).eraseIdx i) :=
    perm_cons_eraseIdx (L.eraseIdx j) i hi'
  rw [getElem_eraseIdx_lt L i j hij hj] at hp2
  have hp3 : L.Perm (L[i]'(by omega) :: L[j]'hj :: (L.eraseIdx j).eraseIdx i) :=
    (hp1.trans (List.Perm.cons _ hp2)).trans (List.Perm.swap _ _ _)
  exact Multiset.coe_eq_coe.mpr hp3

private theorem range_coe_eq_fin_univ (k : ℕ) :
    ((List.range k : List ℕ) : Multiset ℕ) = (Finset.univ : Finset (Fin k)).val.map Fin.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, ← Multiset.coe_add, ih]
    have hu : (Finset.univ : Finset (Fin (k + 1))).val =
        Fin.last k ::ₘ (Finset.univ : Finset (Fin k)).val.map Fin.castSucc := by
      have h1 : (Finset.univ : Finset (Fin (k + 1))) =
          Finset.cons (Fin.last k) (Finset.univ.map Fin.castSuccEmb)
            (by intro h; rcases Finset.mem_map.mp h with ⟨a, _, ha⟩
                exact Fin.castSucc_ne_last a ha) := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, Fin.castSuccEmb_apply,
          true_and, true_iff]
        by_cases ha : a = Fin.last k
        · exact Or.inl ha
        · exact Or.inr ⟨a.castPred ha, Fin.castSucc_castPred a ha⟩
      rw [h1, Finset.cons_val, Finset.map_val]; rfl
    rw [hu, Multiset.map_cons, Multiset.map_map]
    simp only [Fin.val_last, Function.comp_def, Fin.val_castSucc, Multiset.coe_singleton,
      add_comm, Multiset.singleton_add]

private theorem flatMap_coe_eq_bind {α β : Type*} (xs : List α) (f : α → List β) :
    ((xs.flatMap f : List β) : Multiset β) = (xs : Multiset α).bind fun i ↦ (f i : Multiset β) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    rfl

end ListHelpers

/-! ### 2. Verified `ZMod 2` Bitmask Flip-Graph Interpreter and Certificates -/

section ZMod2Interpreter

private abbrev F2Term := ℕ × ℕ × ℕ

private structure F2Step where
  kind : ℕ
  mode : ℕ
  dir : ℕ
  i : ℕ
  j : ℕ

private noncomputable def evalF2Vec (d : ℕ) (mask : ℕ) : PolySpace (ZMod 2) d :=
  ∑ k : Fin (d + 1), if Nat.testBit mask k.val then mono (ZMod 2) d k else 0

private theorem evalF2Vec_xor (d a b : ℕ) :
    evalF2Vec d (a ^^^ b) = evalF2Vec d a + evalF2Vec d b := by
  unfold evalF2Vec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.testBit_xor]
  cases Nat.testBit a k.val <;> cases Nat.testBit b k.val
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [← two_smul (ZMod 2), h2, zero_smul]

private theorem evalF2Vec_pow2 (d i : ℕ) (hi : i < d + 1) :
    evalF2Vec d (1 <<< i) = mono (ZMod 2) d ⟨i, hi⟩ := by
  unfold evalF2Vec
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (d + 1))]
  · simp [Nat.testBit_shiftLeft]
  · intro k _ hki
    have hne : k.val ≠ i := fun h ↦ hki (Fin.ext h)
    have htb : Nat.testBit (1 <<< i) k.val = false := by
      rw [Nat.testBit_shiftLeft]
      by_cases hle : i ≤ k.val
      · have hpos : k.val - i ≠ 0 := by omega
        rcases Nat.exists_eq_succ_of_ne_zero hpos with ⟨m, hm⟩
        simp only [hle, decide_true, Bool.true_and, hm]
        simp [Nat.testBit_succ]
      · simp [hle]
    simp [htb]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def evalF2Term (n m : ℕ) (t : F2Term) : PolyMulSpace (ZMod 2) n m :=
  evalF2Vec n t.1 ⊗ₜ[ZMod 2] evalF2Vec m t.2.1 ⊗ₜ[ZMod 2] evalF2Vec (n + m) t.2.2

private noncomputable def evalF2State (n m : ℕ) (L : List F2Term) :
    Multiset (PolyMulSpace (ZMod 2) n m) :=
  (L : Multiset F2Term).map (evalF2Term n m)

private def stepF2 (L : List F2Term) (st : F2Step) : Option (List F2Term) :=
  match extractPair L st.i st.j with
  | none => none
  | some ((u1, v1, w1), (u2, v2, w2), rest) =>
    if st.kind == 0 then
      if st.mode == 0 then
        if u1 == u2 then
          if st.dir == 0 then some (rest ++ [(u1, v1 ^^^ v2, w1), (u2, v2, w2 ^^^ w1)])
          else some (rest ++ [(u1, v1, w1 ^^^ w2), (u2, v2 ^^^ v1, w2)])
        else none
      else if st.mode == 1 then
        if v1 == v2 then
          if st.dir == 0 then some (rest ++ [(u1 ^^^ u2, v1, w1), (u2, v2, w2 ^^^ w1)])
          else some (rest ++ [(u1, v1, w1 ^^^ w2), (u2 ^^^ u1, v2, w2)])
        else none
      else
        if w1 == w2 then
          if st.dir == 0 then some (rest ++ [(u1 ^^^ u2, v1, w1), (u2, v2 ^^^ v1, w2)])
          else some (rest ++ [(u1, v1 ^^^ v2, w1), (u2 ^^^ u1, v2, w2)])
        else none
    else if st.kind == 1 then
      if st.mode == 0 then
        if v1 == v2 && w1 == w2 then some (rest ++ [(u1 ^^^ u2, v1, w1)]) else none
      else if st.mode == 1 then
        if u1 == u2 && w1 == w2 then some (rest ++ [(u1, v1 ^^^ v2, w1)]) else none
      else
        if u1 == u2 && v1 == v2 then some (rest ++ [(u1, v1, w1 ^^^ w2)]) else none
    else none

private def runF2 (L : List F2Term) : List F2Step → Option (List F2Term)
  | [] => some L
  | st :: rest =>
    match stepF2 L st with
    | none => none
    | some L' => runF2 L' rest

private theorem zmod2_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg]
  congr 1
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [← neg_one_smul (ZMod 2) y, hneg, one_smul]

private theorem evalF2State_append_two (n m : ℕ) (rest : List F2Term) (t1 t2 : F2Term) :
    evalF2State n m (rest ++ [t1, t2]) =
      evalF2Term n m t1 ::ₘ evalF2Term n m t2 ::ₘ evalF2State n m rest := by
  unfold evalF2State
  rw [← Multiset.coe_add, Multiset.map_add]
  change (rest : Multiset F2Term).map (evalF2Term n m) +
    (evalF2Term n m t1 ::ₘ evalF2Term n m t2 ::ₘ 0) = _
  simp only [Multiset.add_cons, Multiset.add_zero]

private theorem evalF2State_append_one (n m : ℕ) (rest : List F2Term) (t : F2Term) :
    evalF2State n m (rest ++ [t]) = evalF2Term n m t ::ₘ evalF2State n m rest := by
  unfold evalF2State
  rw [← Multiset.coe_add, Multiset.map_add]
  change (rest : Multiset F2Term).map (evalF2Term n m) + (evalF2Term n m t ::ₘ 0) = _
  simp only [Multiset.add_cons, Multiset.add_zero]

private theorem stepF2_sound (n m : ℕ) {L L' : List F2Term} {st : F2Step}
    (h : stepF2 L st = some L') :
    ∃ f r, FlipPathMultiset (ZMod 2) (evalF2State n m L) (evalF2State n m L') f r := by
  unfold stepF2 at h
  cases hx : extractPair L st.i st.j with
  | none => rw [hx] at h; cases h
  | some val =>
    rcases val with ⟨⟨u1, v1, w1⟩, ⟨u2, v2, w2⟩, rest⟩
    rw [hx] at h
    have hL : evalF2State n m L =
        evalF2Term n m (u1, v1, w1) ::ₘ evalF2Term n m (u2, v2, w2) ::ₘ evalF2State n m rest := by
      unfold evalF2State
      rw [extractPair_multiset hx, Multiset.map_cons, Multiset.map_cons]
    have hLswap : evalF2State n m L =
        evalF2Term n m (u2, v2, w2) ::ₘ evalF2Term n m (u1, v1, w1) ::ₘ evalF2State n m rest := by
      rw [hL, Multiset.cons_swap]
    by_cases hk0 : (st.kind == 0) = true
    · simp only [hk0, ↓reduceIte] at h
      by_cases hm0 : (st.mode == 0) = true
      · simp only [hm0, ↓reduceIte] at h
        by_cases hu : (u1 == u2) = true
        · simp only [hu, ↓reduceIte] at h
          have hu' : u1 = u2 := beq_iff_eq.mp hu
          subst hu'
          by_cases hd0 : (st.dir == 0) = true
          · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
            subst h
            refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 2) ?_⟩
            rw [hL, evalF2State_append_two]
            have hf := IsFlipMultiset.mode1 (K := ZMod 2) (evalF2State n m rest)
              (evalF2Vec n u1) (evalF2Vec m v1) (evalF2Vec m v2)
              (evalF2Vec (n + m) w1) (evalF2Vec (n + m) w2) 1
            simpa [evalF2Term, evalF2Vec_xor, zmod2_sub_eq_add, one_smul] using hf
          · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 2) ?_⟩
            rw [hLswap, evalF2State_append_two,
              Multiset.cons_swap (evalF2Term n m (u1, v1, w1 ^^^ w2))]
            have hf := IsFlipMultiset.mode1 (K := ZMod 2) (evalF2State n m rest)
              (evalF2Vec n u1) (evalF2Vec m v2) (evalF2Vec m v1)
              (evalF2Vec (n + m) w2) (evalF2Vec (n + m) w1) 1
            simpa [evalF2Term, evalF2Vec_xor, zmod2_sub_eq_add, one_smul] using hf
        · simp [hu] at h
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hm1 : (st.mode == 1) = true
        · simp only [hm1, ↓reduceIte] at h
          by_cases hv : (v1 == v2) = true
          · simp only [hv, ↓reduceIte] at h
            have hv' : v1 = v2 := beq_iff_eq.mp hv
            subst hv'
            by_cases hd0 : (st.dir == 0) = true
            · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 2) ?_⟩
              rw [hL, evalF2State_append_two]
              have hf := IsFlipMultiset.mode2 (K := ZMod 2) (evalF2State n m rest)
                (evalF2Vec n u1) (evalF2Vec n u2) (evalF2Vec m v1)
                (evalF2Vec (n + m) w1) (evalF2Vec (n + m) w2) 1
              simpa [evalF2Term, evalF2Vec_xor, zmod2_sub_eq_add, one_smul] using hf
            · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 2) ?_⟩
              rw [hLswap, evalF2State_append_two,
                Multiset.cons_swap (evalF2Term n m (u1, v1, w1 ^^^ w2))]
              have hf := IsFlipMultiset.mode2 (K := ZMod 2) (evalF2State n m rest)
                (evalF2Vec n u2) (evalF2Vec n u1) (evalF2Vec m v1)
                (evalF2Vec (n + m) w2) (evalF2Vec (n + m) w1) 1
              simpa [evalF2Term, evalF2Vec_xor, zmod2_sub_eq_add, one_smul] using hf
          · simp [hv] at h
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hw : (w1 == w2) = true
          · simp only [hw, ↓reduceIte] at h
            have hw' : w1 = w2 := beq_iff_eq.mp hw
            subst hw'
            by_cases hd0 : (st.dir == 0) = true
            · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 2) ?_⟩
              rw [hL, evalF2State_append_two]
              have hf := IsFlipMultiset.mode3 (K := ZMod 2) (evalF2State n m rest)
                (evalF2Vec n u1) (evalF2Vec n u2) (evalF2Vec m v1) (evalF2Vec m v2)
                (evalF2Vec (n + m) w1) 1
              simpa [evalF2Term, evalF2Vec_xor, zmod2_sub_eq_add, one_smul] using hf
            · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 2) ?_⟩
              rw [hLswap, evalF2State_append_two,
                Multiset.cons_swap (evalF2Term n m (u1, v1 ^^^ v2, w1))]
              have hf := IsFlipMultiset.mode3 (K := ZMod 2) (evalF2State n m rest)
                (evalF2Vec n u2) (evalF2Vec n u1) (evalF2Vec m v2) (evalF2Vec m v1)
                (evalF2Vec (n + m) w1) 1
              simpa [evalF2Term, evalF2Vec_xor, zmod2_sub_eq_add, one_smul] using hf
          · simp [hw] at h
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk1 : (st.kind == 1) = true
      · simp only [hk1, ↓reduceIte] at h
        by_cases hm0 : (st.mode == 0) = true
        · simp only [hm0, ↓reduceIte] at h
          by_cases hvw : (v1 == v2 && w1 == w2) = true
          · simp only [hvw, ↓reduceIte, Option.some.injEq] at h
            subst h
            have ⟨hv', hw'⟩ := Bool.and_eq_true _ _ |>.mp hvw
            have hv := beq_iff_eq.mp hv'
            have hw := beq_iff_eq.mp hw'
            subst hv; subst hw
            refine ⟨0, 1, FlipPathMultiset.single_red (ZMod 2) ?_⟩
            rw [hL, evalF2State_append_one]
            have hr := IsReductionMultiset.mode1 (K := ZMod 2) (evalF2State n m rest)
              (evalF2Vec n u1) (evalF2Vec n u2) (evalF2Vec m v1) (evalF2Vec (n + m) w1)
            simpa [evalF2Term, evalF2Vec_xor] using hr
          · simp [hvw] at h
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hm1 : (st.mode == 1) = true
          · simp only [hm1, ↓reduceIte] at h
            by_cases huw : (u1 == u2 && w1 == w2) = true
            · simp only [huw, ↓reduceIte, Option.some.injEq] at h
              subst h
              have ⟨hu', hw'⟩ := Bool.and_eq_true _ _ |>.mp huw
              have hu := beq_iff_eq.mp hu'
              have hw := beq_iff_eq.mp hw'
              subst hu; subst hw
              refine ⟨0, 1, FlipPathMultiset.single_red (ZMod 2) ?_⟩
              rw [hL, evalF2State_append_one]
              have hr := IsReductionMultiset.mode2 (K := ZMod 2) (evalF2State n m rest)
                (evalF2Vec n u1) (evalF2Vec m v1) (evalF2Vec m v2) (evalF2Vec (n + m) w1)
              simpa [evalF2Term, evalF2Vec_xor] using hr
            · simp [huw] at h
          · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
            by_cases huv : (u1 == u2 && v1 == v2) = true
            · simp only [huv, ↓reduceIte, Option.some.injEq] at h
              subst h
              have ⟨hu', hv'⟩ := Bool.and_eq_true _ _ |>.mp huv
              have hu := beq_iff_eq.mp hu'
              have hv := beq_iff_eq.mp hv'
              subst hu; subst hv
              refine ⟨0, 1, FlipPathMultiset.single_red (ZMod 2) ?_⟩
              rw [hL, evalF2State_append_one]
              have hr := IsReductionMultiset.mode3 (K := ZMod 2) (evalF2State n m rest)
                (evalF2Vec n u1) (evalF2Vec m v1) (evalF2Vec (n + m) w1) (evalF2Vec (n + m) w2)
              simpa [evalF2Term, evalF2Vec_xor] using hr
            · simp [huv] at h
      · simp [hk1] at h

private theorem runF2_sound (n m : ℕ) :
    ∀ (steps : List F2Step) {L L' : List F2Term}, runF2 L steps = some L' →
      ∃ f r, FlipPathMultiset (ZMod 2) (evalF2State n m L) (evalF2State n m L') f r
  | [], _, _, h => by
    have hEq := Option.some.inj h
    subst hEq
    exact ⟨0, 0, FlipPathMultiset.refl _⟩
  | st :: rest, L, L', h => by
    unfold runF2 at h
    cases hs : stepF2 L st with
    | none => rw [hs] at h; cases h
    | some Lmid =>
      rw [hs] at h
      obtain ⟨f1, r1, hp1⟩ := stepF2_sound n m hs
      obtain ⟨f2, r2, hp2⟩ := runF2_sound n m rest h
      exact ⟨f1 + f2, r1 + r2, hp1.trans (ZMod 2) hp2⟩

private def f2Col (i m : ℕ) : List F2Term :=
  (List.range (m + 1)).map fun j ↦ (1 <<< i, 1 <<< j, 1 <<< (i + j))

private def initF2 (n m : ℕ) : List F2Term :=
  (List.range (n + 1)).flatMap fun i ↦ f2Col i m

private theorem initF2_succ (n m : ℕ) : initF2 (n + 1) m = initF2 n m ++ f2Col (n + 1) m := by
  simp [initF2, List.range_succ, List.flatMap_append]

private theorem evalF2State_initF2 (n m : ℕ) :
    evalF2State n m (initF2 n m) = stdPolyMulTerms (ZMod 2) n m := by
  unfold evalF2State initF2 f2Col
  rw [stdPolyMulTerms_eq, ← Finset.univ_product_univ, Finset.product_val,
    flatMap_coe_eq_bind, range_coe_eq_fin_univ (n + 1), Multiset.bind_map, Multiset.map_bind]
  change _ = ((Finset.univ : Finset (Fin (n + 1))).val.bind
    (fun i ↦ (Finset.univ : Finset (Fin (m + 1))).val.map (fun j ↦ (i, j)))).map _
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun i _ ↦ ?_
  rw [← Multiset.map_coe, range_coe_eq_fin_univ (m + 1), Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_def, evalF2Term]
  rw [evalF2Vec_pow2 n i.val i.isLt, evalF2Vec_pow2 m j.val j.isLt,
    evalF2Vec_pow2 (n + m) (i.val + j.val) (by omega)]
  have hij : (⟨i.val + j.val, by omega⟩ : Fin (n + m + 1)) = addFin i j := by
    ext; simp [addFin_val]
  rw [hij]

private def f2Steps32 : List F2Step := [
  ⟨0,0,1,6,8⟩, ⟨0,0,0,0,2⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,7,9⟩, ⟨0,0,0,7,8⟩, ⟨0,2,1,3,5⟩, ⟨0,1,1,6,7⟩,
  ⟨0,0,0,1,2⟩, ⟨0,2,1,0,10⟩, ⟨0,1,0,7,8⟩, ⟨0,1,1,2,4⟩, ⟨1,1,0,8,11⟩, ⟨1,2,0,6,10⟩, ⟨0,0,0,1,7⟩,
  ⟨0,1,0,3,7⟩, ⟨0,2,1,0,2⟩, ⟨0,1,1,3,9⟩, ⟨0,2,1,5,7⟩, ⟨0,0,1,2,7⟩, ⟨1,0,0,6,9⟩, ⟨1,2,0,2,8⟩
]

private def f2Steps42 : List F2Step := [
  ⟨0,1,1,5,11⟩, ⟨0,0,1,3,4⟩, ⟨0,0,0,3,4⟩, ⟨1,0,0,12,13⟩, ⟨0,0,1,6,7⟩, ⟨0,1,1,4,9⟩, ⟨0,0,0,5,10⟩,
  ⟨0,1,1,4,7⟩, ⟨0,1,1,12,13⟩, ⟨0,0,0,10,11⟩, ⟨0,0,0,7,12⟩, ⟨0,1,1,5,13⟩, ⟨0,1,0,2,3⟩,
  ⟨0,1,1,0,5⟩, ⟨0,1,0,3,12⟩, ⟨0,1,1,7,10⟩, ⟨0,1,0,8,12⟩, ⟨0,1,1,8,9⟩, ⟨0,2,0,2,10⟩, ⟨0,1,1,0,3⟩,
  ⟨0,1,1,8,9⟩, ⟨0,1,1,1,10⟩, ⟨1,1,0,11,13⟩, ⟨1,2,0,7,12⟩, ⟨0,0,0,1,2⟩, ⟨0,1,1,0,4⟩, ⟨0,0,0,8,9⟩,
  ⟨0,1,0,3,11⟩, ⟨0,1,0,0,7⟩, ⟨0,0,1,7,9⟩, ⟨0,1,0,3,10⟩, ⟨0,1,1,10,11⟩, ⟨0,1,0,1,7⟩, ⟨0,1,1,1,2⟩,
  ⟨0,1,1,4,8⟩, ⟨0,2,1,5,11⟩, ⟨0,1,0,7,8⟩, ⟨0,1,0,7,9⟩, ⟨1,1,0,9,10⟩, ⟨0,2,1,5,8⟩, ⟨0,1,1,2,5⟩,
  ⟨0,2,1,7,8⟩, ⟨0,2,0,3,7⟩, ⟨1,2,0,8,10⟩
]

private def f2Steps52 : List F2Step := [
  ⟨0,1,1,3,12⟩, ⟨0,1,0,5,17⟩, ⟨0,1,0,7,16⟩, ⟨0,1,1,0,16⟩, ⟨0,1,0,1,9⟩, ⟨0,0,0,5,6⟩, ⟨0,0,1,3,4⟩,
  ⟨1,0,0,14,17⟩, ⟨0,0,1,3,13⟩, ⟨0,0,0,1,6⟩, ⟨0,1,0,12,14⟩, ⟨0,0,1,1,13⟩, ⟨0,1,0,3,15⟩,
  ⟨0,1,0,0,2⟩, ⟨0,1,0,0,3⟩, ⟨0,0,1,7,10⟩, ⟨0,1,1,2,14⟩, ⟨0,1,0,4,5⟩, ⟨0,0,1,8,10⟩, ⟨0,1,0,8,13⟩,
  ⟨0,1,0,13,15⟩, ⟨0,1,0,14,15⟩, ⟨0,2,1,2,9⟩, ⟨0,1,0,10,13⟩, ⟨1,2,0,13,15⟩, ⟨1,0,0,12,15⟩,
  ⟨0,1,1,7,9⟩, ⟨0,1,0,9,11⟩, ⟨0,1,1,5,6⟩, ⟨0,1,1,2,13⟩, ⟨0,1,1,3,6⟩, ⟨0,1,0,0,3⟩, ⟨0,1,0,4,13⟩,
  ⟨0,1,0,0,13⟩, ⟨0,1,0,13,14⟩, ⟨0,1,0,3,11⟩, ⟨0,1,1,12,13⟩, ⟨0,2,1,7,11⟩, ⟨0,1,0,11,12⟩,
  ⟨0,1,0,12,13⟩, ⟨0,1,0,2,4⟩, ⟨0,1,0,8,12⟩, ⟨0,0,0,0,13⟩, ⟨1,0,0,9,14⟩, ⟨0,1,0,6,8⟩, ⟨0,0,0,5,9⟩,
  ⟨0,1,1,2,3⟩, ⟨0,1,0,1,4⟩, ⟨0,0,1,3,6⟩, ⟨0,1,0,5,7⟩, ⟨0,1,1,4,13⟩, ⟨0,1,0,8,9⟩, ⟨0,1,1,7,12⟩,
  ⟨0,1,1,0,7⟩, ⟨0,0,0,4,13⟩, ⟨0,1,0,11,13⟩, ⟨0,1,1,5,7⟩, ⟨0,1,1,12,13⟩, ⟨0,1,1,12,13⟩,
  ⟨0,0,0,6,10⟩, ⟨0,1,1,2,8⟩, ⟨0,1,1,4,8⟩, ⟨0,2,0,5,12⟩, ⟨0,1,1,5,13⟩, ⟨0,1,1,12,13⟩, ⟨0,1,1,2,9⟩,
  ⟨0,1,1,7,12⟩, ⟨0,2,1,6,7⟩, ⟨0,1,1,6,12⟩, ⟨0,1,0,6,7⟩, ⟨0,1,1,12,13⟩, ⟨0,1,1,4,9⟩, ⟨0,1,0,3,8⟩,
  ⟨0,1,0,5,6⟩, ⟨0,1,0,5,11⟩, ⟨0,0,0,5,10⟩, ⟨0,1,1,9,13⟩, ⟨0,1,1,2,11⟩, ⟨0,1,0,2,5⟩, ⟨0,1,1,6,7⟩,
  ⟨0,2,0,1,7⟩, ⟨0,1,0,3,9⟩, ⟨0,1,0,8,11⟩, ⟨0,1,1,8,12⟩, ⟨0,2,0,9,12⟩, ⟨0,1,1,3,11⟩,
  ⟨0,1,0,12,13⟩, ⟨0,1,0,12,13⟩, ⟨0,2,1,10,11⟩, ⟨0,1,0,9,10⟩, ⟨1,2,0,10,12⟩, ⟨0,1,0,1,3⟩,
  ⟨0,1,1,9,10⟩, ⟨0,1,0,7,12⟩, ⟨0,2,0,3,10⟩, ⟨0,1,0,3,5⟩, ⟨0,2,1,9,10⟩, ⟨0,1,1,7,8⟩, ⟨0,1,0,7,8⟩,
  ⟨0,1,1,0,8⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,9,10⟩, ⟨0,1,1,6,7⟩, ⟨0,1,1,11,12⟩, ⟨0,1,1,6,11⟩, ⟨0,0,1,0,4⟩,
  ⟨0,0,1,11,12⟩, ⟨0,0,1,11,12⟩, ⟨0,1,1,9,10⟩, ⟨0,0,0,9,10⟩, ⟨0,1,0,8,10⟩, ⟨0,1,1,0,10⟩,
  ⟨0,1,1,9,10⟩, ⟨0,1,0,2,8⟩, ⟨0,1,1,6,9⟩, ⟨0,1,0,6,7⟩, ⟨0,1,1,2,3⟩, ⟨0,1,0,2,3⟩, ⟨0,2,0,4,8⟩,
  ⟨0,0,1,5,9⟩, ⟨0,1,0,2,4⟩, ⟨0,1,1,2,7⟩, ⟨0,1,0,2,8⟩, ⟨0,2,1,5,10⟩, ⟨0,1,0,9,11⟩, ⟨0,1,1,5,7⟩,
  ⟨0,1,1,7,10⟩, ⟨0,1,0,5,9⟩, ⟨0,1,1,8,11⟩, ⟨0,1,1,2,3⟩, ⟨0,1,0,3,4⟩, ⟨0,2,1,7,9⟩, ⟨0,1,1,4,5⟩,
  ⟨0,2,0,9,10⟩, ⟨0,0,0,4,9⟩, ⟨0,1,0,3,8⟩, ⟨0,1,1,2,9⟩, ⟨0,0,0,2,9⟩, ⟨0,1,1,8,12⟩, ⟨0,1,0,8,9⟩,
  ⟨0,1,1,7,9⟩, ⟨1,1,0,9,11⟩, ⟨0,1,0,6,11⟩, ⟨0,1,1,3,4⟩, ⟨0,1,0,5,7⟩, ⟨0,0,0,8,10⟩, ⟨0,1,0,9,11⟩,
  ⟨0,2,0,9,10⟩, ⟨0,1,1,3,10⟩, ⟨0,1,0,5,6⟩, ⟨0,1,1,1,9⟩, ⟨0,1,1,10,11⟩, ⟨0,0,0,0,11⟩, ⟨0,1,0,6,9⟩,
  ⟨0,1,1,10,11⟩, ⟨0,1,1,1,8⟩, ⟨0,1,0,1,11⟩, ⟨0,1,0,9,11⟩, ⟨0,1,1,9,11⟩, ⟨0,1,1,4,5⟩, ⟨0,1,1,5,6⟩,
  ⟨0,1,0,8,9⟩, ⟨0,1,1,5,6⟩, ⟨0,1,1,5,11⟩, ⟨0,1,0,4,6⟩, ⟨0,2,0,8,11⟩, ⟨0,1,0,7,8⟩, ⟨1,2,0,8,10⟩
]

private def f2Steps62Delta : List F2Step := [
  ⟨0,1,1,9,10⟩, ⟨0,1,0,1,3⟩, ⟨0,0,1,8,9⟩, ⟨0,0,1,7,12⟩, ⟨0,0,1,11,13⟩, ⟨0,1,0,9,10⟩, ⟨0,1,1,3,4⟩,
  ⟨0,0,1,7,8⟩, ⟨0,1,0,9,13⟩, ⟨0,1,1,5,6⟩, ⟨0,1,1,2,3⟩, ⟨0,1,1,4,8⟩, ⟨0,1,0,7,12⟩, ⟨0,1,0,11,13⟩,
  ⟨0,1,1,7,8⟩, ⟨0,1,1,7,8⟩, ⟨0,1,0,7,9⟩, ⟨0,0,1,3,6⟩, ⟨0,1,1,5,11⟩, ⟨0,1,1,7,8⟩, ⟨0,1,1,2,8⟩,
  ⟨0,1,0,12,13⟩, ⟨0,1,1,4,5⟩, ⟨0,1,0,4,6⟩, ⟨0,1,0,12,13⟩, ⟨0,1,1,2,3⟩, ⟨0,1,1,4,5⟩, ⟨0,2,0,1,4⟩,
  ⟨0,1,1,10,11⟩, ⟨0,1,0,6,7⟩, ⟨0,1,1,12,13⟩, ⟨0,1,1,2,13⟩, ⟨0,1,1,3,4⟩, ⟨0,1,1,10,11⟩,
  ⟨0,1,0,10,11⟩, ⟨0,0,0,6,11⟩, ⟨0,1,1,3,4⟩, ⟨0,1,1,4,5⟩, ⟨0,1,1,1,3⟩, ⟨0,2,0,6,13⟩, ⟨0,1,1,3,6⟩,
  ⟨0,1,0,5,6⟩, ⟨0,1,0,9,12⟩, ⟨0,1,1,11,12⟩, ⟨0,1,0,11,13⟩, ⟨0,1,0,11,12⟩, ⟨0,1,0,12,13⟩,
  ⟨0,1,1,3,8⟩, ⟨0,1,1,7,8⟩, ⟨0,1,1,3,11⟩, ⟨0,1,1,7,8⟩, ⟨0,1,0,6,12⟩, ⟨0,0,1,5,8⟩, ⟨0,1,0,10,11⟩,
  ⟨0,1,1,4,11⟩, ⟨0,1,0,4,7⟩, ⟨0,1,0,2,4⟩, ⟨0,1,1,10,11⟩, ⟨0,1,1,12,13⟩, ⟨0,1,1,3,12⟩,
  ⟨0,1,1,11,13⟩, ⟨0,1,0,12,13⟩, ⟨0,1,1,9,10⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,2,7⟩, ⟨0,0,1,4,7⟩,
  ⟨0,1,1,2,4⟩, ⟨0,1,0,8,9⟩, ⟨0,1,0,8,10⟩, ⟨0,1,0,3,11⟩, ⟨0,1,0,5,6⟩, ⟨0,1,1,10,11⟩, ⟨0,1,0,3,4⟩,
  ⟨0,1,0,10,11⟩, ⟨0,1,1,10,11⟩, ⟨0,1,0,6,7⟩, ⟨0,1,0,2,3⟩, ⟨0,1,1,8,9⟩, ⟨0,1,0,10,11⟩,
  ⟨0,1,0,12,13⟩, ⟨0,1,0,3,6⟩, ⟨0,1,0,10,11⟩, ⟨0,0,0,6,13⟩, ⟨0,1,0,11,13⟩, ⟨0,2,0,9,11⟩,
  ⟨0,1,1,10,11⟩, ⟨0,1,0,3,4⟩, ⟨0,2,0,8,9⟩, ⟨0,1,1,7,12⟩, ⟨0,1,1,7,8⟩, ⟨0,1,1,3,11⟩, ⟨0,1,1,6,7⟩,
  ⟨0,0,0,6,9⟩, ⟨0,1,0,3,12⟩, ⟨0,1,0,12,13⟩, ⟨0,1,1,6,11⟩, ⟨0,1,0,2,10⟩, ⟨0,1,1,9,12⟩,
  ⟨0,1,1,5,6⟩, ⟨0,2,1,4,7⟩, ⟨0,1,1,10,11⟩, ⟨0,1,0,8,9⟩, ⟨0,1,0,2,3⟩, ⟨0,1,0,4,7⟩, ⟨0,1,1,12,13⟩,
  ⟨0,2,0,8,11⟩, ⟨0,1,1,4,12⟩, ⟨0,1,0,12,13⟩, ⟨0,2,0,4,9⟩, ⟨0,1,0,4,5⟩, ⟨0,1,1,1,7⟩,
  ⟨0,1,0,10,11⟩, ⟨0,1,1,9,13⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,3,7⟩, ⟨0,1,1,7,9⟩, ⟨1,1,0,10,13⟩
]

private def f2Steps72Delta : List F2Step := [
  ⟨0,1,0,5,10⟩, ⟨0,1,0,4,13⟩, ⟨0,1,0,9,10⟩, ⟨0,1,0,0,14⟩, ⟨0,1,1,14,15⟩, ⟨0,1,0,5,6⟩,
  ⟨0,0,1,6,11⟩, ⟨0,1,1,4,15⟩, ⟨0,1,0,5,13⟩, ⟨0,1,1,4,13⟩, ⟨0,1,0,4,12⟩, ⟨0,1,1,11,14⟩,
  ⟨0,1,0,14,15⟩, ⟨0,1,0,2,3⟩, ⟨0,1,1,6,7⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,4,5⟩, ⟨0,1,1,2,3⟩, ⟨0,1,1,10,11⟩,
  ⟨0,1,1,8,9⟩, ⟨0,1,0,6,7⟩, ⟨0,1,1,3,4⟩, ⟨0,1,1,2,15⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,11,12⟩,
  ⟨0,1,0,11,15⟩, ⟨0,1,0,11,12⟩, ⟨0,1,0,7,8⟩, ⟨0,1,0,14,15⟩, ⟨0,1,1,7,8⟩, ⟨0,1,0,2,13⟩,
  ⟨0,1,0,14,15⟩, ⟨0,1,1,7,8⟩, ⟨0,1,1,4,5⟩, ⟨0,1,1,0,1⟩, ⟨0,1,1,6,7⟩, ⟨0,1,0,10,11⟩,
  ⟨0,1,0,14,15⟩, ⟨0,1,0,10,11⟩, ⟨0,1,0,0,1⟩, ⟨0,1,1,3,5⟩, ⟨0,1,0,8,9⟩, ⟨0,0,0,5,15⟩,
  ⟨0,1,1,3,11⟩, ⟨0,1,0,8,9⟩, ⟨0,1,1,5,10⟩, ⟨0,1,0,1,2⟩, ⟨0,1,1,12,13⟩, ⟨0,1,1,12,13⟩,
  ⟨0,1,0,0,1⟩, ⟨0,1,1,8,9⟩, ⟨0,1,1,14,15⟩, ⟨0,1,0,0,8⟩, ⟨0,1,0,2,6⟩, ⟨0,1,0,5,12⟩, ⟨0,1,0,9,10⟩,
  ⟨0,1,1,0,1⟩, ⟨0,1,1,2,9⟩, ⟨0,1,0,14,15⟩, ⟨0,1,1,7,14⟩, ⟨0,1,1,4,5⟩, ⟨0,1,1,11,13⟩, ⟨0,1,0,4,6⟩,
  ⟨0,1,0,7,8⟩, ⟨0,1,0,8,9⟩, ⟨0,1,1,2,3⟩, ⟨0,1,0,8,9⟩, ⟨0,1,1,8,9⟩, ⟨0,0,1,1,5⟩, ⟨0,1,0,12,15⟩,
  ⟨0,1,1,12,15⟩, ⟨0,1,0,0,12⟩, ⟨0,1,0,11,13⟩, ⟨0,1,0,11,15⟩, ⟨0,1,0,13,14⟩, ⟨0,1,0,11,12⟩,
  ⟨0,1,0,7,8⟩, ⟨0,2,0,11,12⟩, ⟨0,2,1,3,8⟩, ⟨0,1,1,1,2⟩, ⟨0,1,0,4,13⟩, ⟨0,1,0,4,5⟩, ⟨0,1,1,6,9⟩,
  ⟨0,1,0,5,15⟩, ⟨0,1,1,9,10⟩, ⟨0,1,0,0,14⟩, ⟨0,1,1,14,15⟩, ⟨0,1,0,10,11⟩, ⟨0,1,1,11,13⟩,
  ⟨0,1,0,1,2⟩, ⟨0,1,1,4,5⟩, ⟨0,1,0,6,9⟩, ⟨0,1,0,8,9⟩, ⟨0,2,1,2,3⟩, ⟨0,2,1,14,15⟩, ⟨0,1,1,4,13⟩,
  ⟨0,1,1,5,6⟩, ⟨0,1,0,7,8⟩, ⟨0,1,0,4,14⟩, ⟨0,2,0,2,6⟩, ⟨0,1,1,3,15⟩, ⟨0,1,1,8,9⟩, ⟨0,1,0,14,15⟩,
  ⟨0,1,1,4,11⟩, ⟨0,1,1,3,10⟩, ⟨0,1,1,9,14⟩, ⟨0,1,0,9,10⟩, ⟨0,1,0,6,7⟩, ⟨0,1,0,9,11⟩,
  ⟨0,1,1,9,15⟩, ⟨0,1,1,2,8⟩, ⟨0,1,0,11,12⟩, ⟨0,0,1,4,13⟩, ⟨1,0,0,13,15⟩
]

private theorem zmod2_path_of_cert (n m k : ℕ) (steps : List F2Step)
    (hcert : (runF2 (initF2 n m) steps).map List.length = some k) :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) n m)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) n m) R f r ∧ R.terms.card = k := by
  cases hr : runF2 (initF2 n m) steps with
  | none => rw [hr] at hcert; cases hcert
  | some L' =>
    rw [hr] at hcert
    have hlen : L'.length = k := Option.some.inj hcert
    obtain ⟨f, r, hp⟩ := runF2_sound n m steps hr
    rw [evalF2State_initF2] at hp
    let R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) n m) :=
      { terms := evalF2State n m L'
        all_pure := hp.all_pure (ZMod 2)
          (stdPolyMulRep_terms (ZMod 2) n m ▸ (stdPolyMulRep (ZMod 2) n m).all_pure)
        sum_eq := (hp.sum_eq (ZMod 2)).symm.trans
          (stdPolyMulRep_terms (ZMod 2) n m ▸ (stdPolyMulRep (ZMod 2) n m).sum_eq) }
    refine ⟨R, f, r,
      FlipPathMultiset.toFlipPath (ZMod 2) (by simpa [R, stdPolyMulRep_terms] using hp), ?_⟩
    simpa [R, evalF2State] using hlen

/-- Verified flip-graph path over `ZMod 2` for `(3, 2)` reaching rank `8`. -/
theorem zmod2_path_32 :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 3 2)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) 3 2) R f r ∧ R.terms.card = 8 :=
  zmod2_path_of_cert 3 2 8 f2Steps32 (by decide)

/-- Verified flip-graph path over `ZMod 2` for `(4, 2)` reaching rank `10`. -/
theorem zmod2_path_42 :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 4 2)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) 4 2) R f r ∧ R.terms.card = 10 :=
  zmod2_path_of_cert 4 2 10 f2Steps42 (by decide)

/-- Verified flip-graph path over `ZMod 2` for `(5, 2)` reaching rank `11`. -/
theorem zmod2_path_52 :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 5 2)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) 5 2) R f r ∧ R.terms.card = 11 :=
  zmod2_path_of_cert 5 2 11 f2Steps52 (by decide)

private def runF2_62 : Option (List F2Term) :=
  match runF2 (initF2 5 2) f2Steps52 with
  | none => none
  | some s52 => runF2 (s52 ++ f2Col 6 2) f2Steps62Delta

private def runF2_72 : Option (List F2Term) :=
  match runF2_62 with
  | none => none
  | some s62 => runF2 (s62 ++ f2Col 7 2) f2Steps72Delta

private theorem evalF2State_append (n m : ℕ) (L₁ L₂ : List F2Term) :
    evalF2State n m (L₁ ++ L₂) = evalF2State n m L₁ + evalF2State n m L₂ := by
  unfold evalF2State
  rw [← Multiset.coe_add, Multiset.map_add]

/-- Verified flip-graph path over `ZMod 2` for `(6, 2)` reaching rank `13`. -/
theorem zmod2_path_62 :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 6 2)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) 6 2) R f r ∧ R.terms.card = 13 := by
  have hcert : runF2_62.map List.length = some 13 := by decide
  unfold runF2_62 at hcert
  cases h5 : runF2 (initF2 5 2) f2Steps52 with
  | none => rw [h5] at hcert; cases hcert
  | some s52 =>
    rw [h5] at hcert
    dsimp only at hcert
    cases h6 : runF2 (s52 ++ f2Col 6 2) f2Steps62Delta with
    | none => rw [h6] at hcert; cases hcert
    | some s62 =>
      rw [h6] at hcert
      have hlen : s62.length = 13 := Option.some.inj hcert
      obtain ⟨f1, r1, hp1⟩ := runF2_sound 6 2 f2Steps52 h5
      obtain ⟨f2, r2, hp2⟩ := runF2_sound 6 2 f2Steps62Delta h6
      have hstep1 := hp1.add_right (ZMod 2) (evalF2State 6 2 (f2Col 6 2))
      rw [← evalF2State_append, ← evalF2State_append, ← initF2_succ 5 2,
        evalF2State_initF2] at hstep1
      have htot := hstep1.trans (ZMod 2) hp2
      let R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 6 2) :=
        { terms := evalF2State 6 2 s62
          all_pure := htot.all_pure (ZMod 2)
            (stdPolyMulRep_terms (ZMod 2) 6 2 ▸ (stdPolyMulRep (ZMod 2) 6 2).all_pure)
          sum_eq := (htot.sum_eq (ZMod 2)).symm.trans
            (stdPolyMulRep_terms (ZMod 2) 6 2 ▸ (stdPolyMulRep (ZMod 2) 6 2).sum_eq) }
      refine ⟨R, f1 + f2, r1 + r2,
        FlipPathMultiset.toFlipPath (ZMod 2) (by simpa [R, stdPolyMulRep_terms] using htot), ?_⟩
      simpa [R, evalF2State] using hlen

/-- Verified flip-graph path over `ZMod 2` for `(7, 2)` reaching rank `15`. -/
theorem zmod2_path_72 :
    ∃ (R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 7 2)) (f r : ℕ),
      FlipPath (ZMod 2) (stdPolyMulRep (ZMod 2) 7 2) R f r ∧ R.terms.card = 15 := by
  have hcert : runF2_72.map List.length = some 15 := by decide
  unfold runF2_72 runF2_62 at hcert
  cases h5 : runF2 (initF2 5 2) f2Steps52 with
  | none => rw [h5] at hcert; cases hcert
  | some s52 =>
    rw [h5] at hcert
    dsimp only at hcert
    cases h6 : runF2 (s52 ++ f2Col 6 2) f2Steps62Delta with
    | none => rw [h6] at hcert; cases hcert
    | some s62 =>
      rw [h6] at hcert
      dsimp only at hcert
      cases h7 : runF2 (s62 ++ f2Col 7 2) f2Steps72Delta with
      | none => rw [h7] at hcert; cases hcert
      | some s72 =>
        rw [h7] at hcert
        have hlen : s72.length = 15 := Option.some.inj hcert
        obtain ⟨f1, r1, hp1⟩ := runF2_sound 7 2 f2Steps52 h5
        obtain ⟨f2, r2, hp2⟩ := runF2_sound 7 2 f2Steps62Delta h6
        obtain ⟨f3, r3, hp3⟩ := runF2_sound 7 2 f2Steps72Delta h7
        have hs1 := hp1.add_right (ZMod 2) (evalF2State 7 2 (f2Col 6 2))
        rw [← evalF2State_append, ← evalF2State_append, ← initF2_succ 5 2] at hs1
        have hs12 := (hs1.trans (ZMod 2) hp2).add_right (ZMod 2) (evalF2State 7 2 (f2Col 7 2))
        rw [← evalF2State_append, ← evalF2State_append, ← initF2_succ 6 2,
          evalF2State_initF2] at hs12
        have htot := hs12.trans (ZMod 2) hp3
        let R : TensorRep (ZMod 2) (polyMulTensor (ZMod 2) 7 2) :=
          { terms := evalF2State 7 2 s72
            all_pure := htot.all_pure (ZMod 2)
              (stdPolyMulRep_terms (ZMod 2) 7 2 ▸ (stdPolyMulRep (ZMod 2) 7 2).all_pure)
            sum_eq := (htot.sum_eq (ZMod 2)).symm.trans
              (stdPolyMulRep_terms (ZMod 2) 7 2 ▸ (stdPolyMulRep (ZMod 2) 7 2).sum_eq) }
        refine ⟨R, f1 + f2 + f3, r1 + r2 + r3,
          FlipPathMultiset.toFlipPath (ZMod 2) (by simpa [R, stdPolyMulRep_terms] using htot), ?_⟩
        simpa [R, evalF2State] using hlen

end ZMod2Interpreter

/-! ### 3. Verified `ZMod 3` Flip-Graph Interpreter and Certificates -/

section ZMod3Interpreter

private abbrev F3Vec := List ℕ
private abbrev F3Term := F3Vec × F3Vec × F3Vec

private structure F3Step where
  kind : ℕ
  mode : ℕ
  dir : ℕ
  i : ℕ
  j : ℕ
  lam : ℕ

private def negF3Vec (xs : F3Vec) : F3Vec :=
  xs.map fun x ↦ (3 - x % 3) % 3

private def addF3Vec (xs ys : F3Vec) (lam : ℕ) : F3Vec :=
  List.zipWith (fun x y ↦ (x + lam * y) % 3) xs ys

private def firstNonzeroF3 : F3Vec → ℕ
  | [] => 0
  | x :: xs => if x % 3 == 0 then firstNonzeroF3 xs else x % 3

private def normF3Vec (xs : F3Vec) : F3Vec × Bool :=
  if firstNonzeroF3 xs == 2 then (negF3Vec xs, true) else (xs, false)

private def normF3Term (t : F3Term) : F3Term :=
  let (u', su) := normF3Vec t.1
  let (v', sv) := normF3Vec t.2.1
  let w' := if su != sv then negF3Vec t.2.2 else t.2.2
  (u', v', w')

private def isNegF3Vec (xs ys : F3Vec) : Bool :=
  xs.length == ys.length && (List.zipWith (fun x y ↦ (x + y) % 3 == 0) xs ys).all id

private noncomputable def evalF3Vec (d : ℕ) (xs : F3Vec) : PolySpace (ZMod 3) d :=
  ∑ k : Fin (d + 1), ((xs.getD k.val 0 : ℕ) : ZMod 3) • mono (ZMod 3) d k

private theorem zmod3_neg_cast (a : ℕ) :
    ((3 - a % 3 : ℕ) : ZMod 3) = -((a : ℕ) : ZMod 3) := by
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hmod : ((a : ℕ) : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_mod]
  rw [hmod]
  interval_cases (a % 3) <;> decide

private theorem evalF3Vec_neg (d : ℕ) (xs : F3Vec) :
    evalF3Vec d (negF3Vec xs) = -evalF3Vec d xs := by
  unfold evalF3Vec negF3Vec
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul]
  congr 1
  by_cases hk : k.val < xs.length
  · simp [List.getD_eq_getElem?_getD, hk, zmod3_neg_cast]
  · simp [List.getD_eq_getElem?_getD, hk]

private theorem getD_zipWith_eq {f : ℕ → ℕ → ℕ} (hf0 : f 0 0 = 0) :
    ∀ (xs ys : List ℕ) (_ : xs.length = ys.length) (k : ℕ),
      (List.zipWith f xs ys).getD k 0 = f (xs.getD k 0) (ys.getD k 0)
  | [], [], _, k => by simp [hf0]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | _ :: _, _ :: _, _, 0 => rfl
  | _ :: xs, _ :: ys, h, k + 1 => by
    simpa using getD_zipWith_eq hf0 xs ys (by simpa using h) k

private theorem evalF3Vec_add (d : ℕ) (xs ys : F3Vec) (hlen : xs.length = ys.length) (lam : ℕ) :
    evalF3Vec d (addF3Vec xs ys lam) = evalF3Vec d xs + ((lam : ℕ) : ZMod 3) • evalF3Vec d ys := by
  unfold evalF3Vec addF3Vec
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [getD_zipWith_eq (by simp) xs ys hlen k.val, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    add_smul, smul_smul]

private theorem evalF3Vec_eq_neg_of_isNeg (d : ℕ) {xs ys : F3Vec}
    (h : isNegF3Vec xs ys = true) : evalF3Vec d ys = -evalF3Vec d xs := by
  unfold isNegF3Vec at h
  have ⟨hlen', hall⟩ := Bool.and_eq_true _ _ |>.mp h
  have hlen : xs.length = ys.length := beq_iff_eq.mp hlen'
  have hpt : ∀ (a b : List ℕ), a.length = b.length →
      (List.zipWith (fun x y ↦ (x + y) % 3 == 0) a b).all id = true →
      ∀ k : ℕ, ((a.getD k 0 + b.getD k 0) % 3) = 0 := by
    intro a
    induction a with
    | nil =>
      intro b hb _ k
      cases b with
      | nil => simp
      | cons _ _ => simp at hb
    | cons x xs ih =>
      intro b hb ha k
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at ha
        cases k with
        | zero => exact beq_iff_eq.mp ha.1
        | succ k' => exact ih ys (by simpa using hb) ha.2 k'
  unfold evalF3Vec
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul]
  congr 1
  have hsum0 : (((xs.getD k.val 0 + ys.getD k.val 0) : ℕ) : ZMod 3) = 0 := by
    rw [← ZMod.natCast_mod, hpt xs ys hlen hall k.val]
    rfl
  rw [Nat.cast_add] at hsum0
  exact eq_neg_of_add_eq_zero_right hsum0

private noncomputable def evalF3Term (n m : ℕ) (t : F3Term) : PolyMulSpace (ZMod 3) n m :=
  evalF3Vec n t.1 ⊗ₜ[ZMod 3] evalF3Vec m t.2.1 ⊗ₜ[ZMod 3] evalF3Vec (n + m) t.2.2

private theorem evalF3Vec_norm (d : ℕ) (xs : F3Vec) :
    evalF3Vec d (normF3Vec xs).1 =
      if (normF3Vec xs).2 then -evalF3Vec d xs else evalF3Vec d xs := by
  by_cases h : (firstNonzeroF3 xs == 2) = true <;> simp [normF3Vec, h, evalF3Vec_neg]

private theorem evalF3Term_norm (n m : ℕ) (t : F3Term) :
    evalF3Term n m (normF3Term t) = evalF3Term n m t := by
  rcases t with ⟨u, v, w⟩
  unfold normF3Term evalF3Term
  dsimp only
  rw [evalF3Vec_norm n u, evalF3Vec_norm m v]
  cases (normF3Vec u).2 <;> cases (normF3Vec v).2 <;>
    simp [evalF3Vec_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

private noncomputable def evalF3State (n m : ℕ) (L : List F3Term) :
    Multiset (PolyMulSpace (ZMod 3) n m) :=
  (L : Multiset F3Term).map (evalF3Term n m)

private def stepF3 (L : List F3Term) (st : F3Step) : Option (List F3Term) :=
  match extractPair L st.i st.j with
  | none => none
  | some ((u1, v1, w1), (u2, v2, w2), rest) =>
    if !(u1.length == u2.length && v1.length == v2.length && w1.length == w2.length) then none
    else if st.kind == 0 then
      if st.mode == 0 then
        if u1 == u2 then
          let l' := (3 - st.lam % 3) % 3
          if st.dir == 0 then
            some (rest ++ [normF3Term (u1, addF3Vec v1 v2 l', w1),
              normF3Term (u2, v2, addF3Vec w2 w1 st.lam)])
          else
            some (rest ++ [normF3Term (u1, v1, addF3Vec w1 w2 st.lam),
              normF3Term (u2, addF3Vec v2 v1 l', w2)])
        else none
      else if st.mode == 1 then
        if v1 == v2 then
          let l' := (3 - st.lam % 3) % 3
          if st.dir == 0 then
            some (rest ++ [normF3Term (addF3Vec u1 u2 l', v1, w1),
              normF3Term (u2, v2, addF3Vec w2 w1 st.lam)])
          else
            some (rest ++ [normF3Term (u1, v1, addF3Vec w1 w2 st.lam),
              normF3Term (addF3Vec u2 u1 l', v2, w2)])
        else none
      else
        let sgn := if w1 == w2 then 1 else if isNegF3Vec w1 w2 then 2 else 0
        if sgn == 0 then none
        else
          let lam0 := (st.lam * sgn) % 3
          let l' := (3 - lam0 % 3) % 3
          let v2s := if sgn == 1 then v2 else negF3Vec v2
          if st.dir == 0 then
            some (rest ++ [normF3Term (addF3Vec u1 u2 l', v1, w1),
              normF3Term (u2, addF3Vec v2s v1 lam0, w1)])
          else
            some (rest ++ [normF3Term (u1, addF3Vec v1 v2s lam0, w1),
              normF3Term (addF3Vec u2 u1 l', v2s, w1)])
    else if st.kind == 1 then
      if st.mode == 0 then
        if v1 == v2 && ((st.dir == 1 && w1 == w2) || (st.dir == 2 && isNegF3Vec w1 w2)) then
          some (rest ++ [normF3Term (addF3Vec u1 u2 st.dir, v1, w1)])
        else none
      else if st.mode == 1 then
        if u1 == u2 && ((st.dir == 1 && w1 == w2) || (st.dir == 2 && isNegF3Vec w1 w2)) then
          some (rest ++ [normF3Term (u1, addF3Vec v1 v2 st.dir, w1)])
        else none
      else
        if u1 == u2 && v1 == v2 then
          some (rest ++ [normF3Term (u1, v1, addF3Vec w1 w2 1)])
        else none
    else none

private def runF3 (L : List F3Term) : List F3Step → Option (List F3Term)
  | [] => some L
  | st :: rest =>
    match stepF3 L st with
    | none => none
    | some L' => runF3 L' rest

private theorem evalF3State_append_two (n m : ℕ) (rest : List F3Term) (t1 t2 : F3Term) :
    evalF3State n m (rest ++ [t1, t2]) =
      evalF3Term n m t1 ::ₘ evalF3Term n m t2 ::ₘ evalF3State n m rest := by
  unfold evalF3State
  rw [← Multiset.coe_add, Multiset.map_add]
  change (rest : Multiset F3Term).map (evalF3Term n m) +
    (evalF3Term n m t1 ::ₘ evalF3Term n m t2 ::ₘ 0) = _
  simp only [Multiset.add_cons, Multiset.add_zero]

private theorem evalF3State_append_one (n m : ℕ) (rest : List F3Term) (t : F3Term) :
    evalF3State n m (rest ++ [t]) = evalF3Term n m t ::ₘ evalF3State n m rest := by
  unfold evalF3State
  rw [← Multiset.coe_add, Multiset.map_add]
  change (rest : Multiset F3Term).map (evalF3Term n m) + (evalF3Term n m t ::ₘ 0) = _
  simp only [Multiset.add_cons, Multiset.add_zero]

private theorem stepF3_sound (n m : ℕ) {L L' : List F3Term} {st : F3Step}
    (h : stepF3 L st = some L') :
    ∃ f r, FlipPathMultiset (ZMod 3) (evalF3State n m L) (evalF3State n m L') f r := by
  unfold stepF3 at h
  cases hx : extractPair L st.i st.j with
  | none => rw [hx] at h; cases h
  | some val =>
    rcases val with ⟨⟨u1, v1, w1⟩, ⟨u2, v2, w2⟩, rest⟩
    rw [hx] at h
    have hL : evalF3State n m L =
        evalF3Term n m (u1, v1, w1) ::ₘ evalF3Term n m (u2, v2, w2) ::ₘ evalF3State n m rest := by
      unfold evalF3State
      rw [extractPair_multiset hx, Multiset.map_cons, Multiset.map_cons]
    have hLswap : evalF3State n m L =
        evalF3Term n m (u2, v2, w2) ::ₘ evalF3Term n m (u1, v1, w1) ::ₘ evalF3State n m rest := by
      rw [hL, Multiset.cons_swap]
    by_cases hlen : (u1.length == u2.length && v1.length == v2.length &&
        w1.length == w2.length) = true
    · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hlen12 := Bool.and_eq_true _ _ |>.mp hlen
      have hlen1 := Bool.and_eq_true _ _ |>.mp hlen12.1
      have hlu : u1.length = u2.length := beq_iff_eq.mp hlen1.1
      have hlv : v1.length = v2.length := beq_iff_eq.mp hlen1.2
      have hlw : w1.length = w2.length := beq_iff_eq.mp hlen12.2
      have h10 : (1 == 0) = false := rfl
      have h20 : (2 == 0) = false := rfl
      have h21 : (2 == 1) = false := rfl
      by_cases hk0 : (st.kind == 0) = true
      · simp only [hk0, ↓reduceIte] at h
        by_cases hm0 : (st.mode == 0) = true
        · simp only [hm0, ↓reduceIte] at h
          by_cases hu : (u1 == u2) = true
          · simp only [hu, ↓reduceIte] at h
            have hu' : u1 = u2 := beq_iff_eq.mp hu
            subst hu'
            by_cases hd0 : (st.dir == 0) = true
            · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
              rw [hL, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm]
              have hf := IsFlipMultiset.mode1 (K := ZMod 3) (evalF3State n m rest)
                (evalF3Vec n u1) (evalF3Vec m v1) (evalF3Vec m v2)
                (evalF3Vec (n + m) w1) (evalF3Vec (n + m) w2) (st.lam : ZMod 3)
              simpa [evalF3Term, evalF3Vec_add, hlv, hlw.symm, zmod3_neg_cast, sub_eq_add_neg,
                neg_smul] using hf
            · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
              rw [hLswap, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm,
                Multiset.cons_swap (evalF3Term n m (u1, v1, addF3Vec w1 w2 st.lam))]
              have hf := IsFlipMultiset.mode1 (K := ZMod 3) (evalF3State n m rest)
                (evalF3Vec n u1) (evalF3Vec m v2) (evalF3Vec m v1)
                (evalF3Vec (n + m) w2) (evalF3Vec (n + m) w1) (st.lam : ZMod 3)
              simpa [evalF3Term, evalF3Vec_add, hlv.symm, hlw, zmod3_neg_cast, sub_eq_add_neg,
                neg_smul] using hf
          · simp [hu] at h
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hm1 : (st.mode == 1) = true
          · simp only [hm1, ↓reduceIte] at h
            by_cases hv : (v1 == v2) = true
            · simp only [hv, ↓reduceIte] at h
              have hv' : v1 = v2 := beq_iff_eq.mp hv
              subst hv'
              by_cases hd0 : (st.dir == 0) = true
              · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
                subst h
                refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
                rw [hL, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm]
                have hf := IsFlipMultiset.mode2 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u1) (evalF3Vec n u2) (evalF3Vec m v1)
                  (evalF3Vec (n + m) w1) (evalF3Vec (n + m) w2) (st.lam : ZMod 3)
                simpa [evalF3Term, evalF3Vec_add, hlu, hlw.symm, zmod3_neg_cast, sub_eq_add_neg,
                  neg_smul] using hf
              · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
                rw [hLswap, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm,
                  Multiset.cons_swap (evalF3Term n m (u1, v1, addF3Vec w1 w2 st.lam))]
                have hf := IsFlipMultiset.mode2 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u2) (evalF3Vec n u1) (evalF3Vec m v1)
                  (evalF3Vec (n + m) w2) (evalF3Vec (n + m) w1) (st.lam : ZMod 3)
                simpa [evalF3Term, evalF3Vec_add, hlu.symm, hlw, zmod3_neg_cast, sub_eq_add_neg,
                  neg_smul] using hf
            · simp [hv] at h
          · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hw1 : (w1 == w2) = true
            · have hw' : w1 = w2 := beq_iff_eq.mp hw1
              subst hw'
              simp only [beq_self_eq_true, ↓reduceIte, h10, Bool.false_eq_true] at h
              by_cases hd0 : (st.dir == 0) = true
              · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
                subst h
                refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
                rw [hL, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm]
                have hf := IsFlipMultiset.mode3 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u1) (evalF3Vec n u2) (evalF3Vec m v1) (evalF3Vec m v2)
                  (evalF3Vec (n + m) w1) (((st.lam * 1) % 3 : ℕ) : ZMod 3)
                simpa [evalF3Term, evalF3Vec_add, hlu, hlv.symm, zmod3_neg_cast, sub_eq_add_neg,
                  neg_smul] using hf
              · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
                rw [hLswap, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm,
                  Multiset.cons_swap
                    (evalF3Term n m (u1, addF3Vec v1 v2 (st.lam * 1 % 3), w1))]
                have hf := IsFlipMultiset.mode3 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u2) (evalF3Vec n u1) (evalF3Vec m v2) (evalF3Vec m v1)
                  (evalF3Vec (n + m) w1) (((st.lam * 1) % 3 : ℕ) : ZMod 3)
                simpa [evalF3Term, evalF3Vec_add, hlu.symm, hlv, zmod3_neg_cast, sub_eq_add_neg,
                  neg_smul] using hf
            · simp only [hw1, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hwn : isNegF3Vec w1 w2 = true
              · simp only [hwn, ↓reduceIte, h20, h21, Bool.false_eq_true] at h
                have hw2 : evalF3Vec (n + m) w2 = -evalF3Vec (n + m) w1 :=
                  evalF3Vec_eq_neg_of_isNeg (n + m) hwn
                have hneg_t2 : evalF3Term n m (u2, v2, w2) =
                    evalF3Vec n u2 ⊗ₜ[ZMod 3] evalF3Vec m (negF3Vec v2) ⊗ₜ[ZMod 3]
                      evalF3Vec (n + m) w1 := by
                  simp [evalF3Term, hw2, evalF3Vec_neg, TensorProduct.tmul_neg,
                    TensorProduct.neg_tmul]
                have hln : (negF3Vec v2).length = v1.length := by
                  simp [negF3Vec, hlv]
                by_cases hd0 : (st.dir == 0) = true
                · simp only [hd0, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
                  rw [hL, hneg_t2, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm]
                  have hf := IsFlipMultiset.mode3 (K := ZMod 3) (evalF3State n m rest)
                    (evalF3Vec n u1) (evalF3Vec n u2) (evalF3Vec m v1) (evalF3Vec m (negF3Vec v2))
                    (evalF3Vec (n + m) w1) (((st.lam * 2) % 3 : ℕ) : ZMod 3)
                  simpa [evalF3Term, evalF3Vec_add, hlu, hln, zmod3_neg_cast, sub_eq_add_neg,
                    neg_smul] using hf
                · simp only [hd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  refine ⟨1, 0, FlipPathMultiset.single_flip (ZMod 3) ?_⟩
                  rw [hLswap, hneg_t2, evalF3State_append_two, evalF3Term_norm, evalF3Term_norm,
                    Multiset.cons_swap
                      (evalF3Term n m (u1, addF3Vec v1 (negF3Vec v2) (st.lam * 2 % 3), w1))]
                  have hf := IsFlipMultiset.mode3 (K := ZMod 3) (evalF3State n m rest)
                    (evalF3Vec n u2) (evalF3Vec n u1) (evalF3Vec m (negF3Vec v2)) (evalF3Vec m v1)
                    (evalF3Vec (n + m) w1) (((st.lam * 2) % 3 : ℕ) : ZMod 3)
                  simpa [evalF3Term, evalF3Vec_add, hlu.symm, hln.symm, zmod3_neg_cast,
                    sub_eq_add_neg, neg_smul] using hf
              · simp [hwn] at h
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hk1 : (st.kind == 1) = true
        · simp only [hk1, ↓reduceIte] at h
          by_cases hm0 : (st.mode == 0) = true
          · simp only [hm0, ↓reduceIte] at h
            by_cases hcond : (v1 == v2 &&
                ((st.dir == 1 && w1 == w2) || (st.dir == 2 && isNegF3Vec w1 w2))) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
              subst h
              have ⟨hv', hwcase⟩ := Bool.and_eq_true _ _ |>.mp hcond
              have hv := beq_iff_eq.mp hv'
              subst hv
              refine ⟨0, 1, FlipPathMultiset.single_red (ZMod 3) ?_⟩
              rw [hL, evalF3State_append_one, evalF3Term_norm]
              rcases Bool.or_eq_true _ _ |>.mp hwcase with h1 | h2
              · have ⟨hd1, hw'⟩ := Bool.and_eq_true _ _ |>.mp h1
                have hd : st.dir = 1 := beq_iff_eq.mp hd1
                have hw : w1 = w2 := beq_iff_eq.mp hw'
                subst hw
                rw [hd]
                have hr := IsReductionMultiset.mode1 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u1) (evalF3Vec n u2) (evalF3Vec m v1) (evalF3Vec (n + m) w1)
                simpa [evalF3Term, evalF3Vec_add, hlu] using hr
              · have ⟨hd2, hwn⟩ := Bool.and_eq_true _ _ |>.mp h2
                have hd : st.dir = 2 := beq_iff_eq.mp hd2
                rw [hd]
                have hw2 := evalF3Vec_eq_neg_of_isNeg (n + m) hwn
                have hneg : evalF3Term n m (u2, v1, w2) =
                    ((2 : ZMod 3) • evalF3Vec n u2) ⊗ₜ[ZMod 3] evalF3Vec m v1 ⊗ₜ[ZMod 3]
                      evalF3Vec (n + m) w1 := by
                  have h2eq : (2 : ZMod 3) = -1 := by decide
                  simp [evalF3Term, hw2, h2eq, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
                rw [hneg]
                have hr := IsReductionMultiset.mode1 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u1) ((2 : ZMod 3) • evalF3Vec n u2)
                  (evalF3Vec m v1) (evalF3Vec (n + m) w1)
                simpa [evalF3Term, evalF3Vec_add, hlu] using hr
            · simp [hcond] at h
          · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hm1 : (st.mode == 1) = true
            · simp only [hm1, ↓reduceIte] at h
              by_cases hcond : (u1 == u2 &&
                  ((st.dir == 1 && w1 == w2) || (st.dir == 2 && isNegF3Vec w1 w2))) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
                subst h
                have ⟨hu', hwcase⟩ := Bool.and_eq_true _ _ |>.mp hcond
                have hu := beq_iff_eq.mp hu'
                subst hu
                refine ⟨0, 1, FlipPathMultiset.single_red (ZMod 3) ?_⟩
                rw [hL, evalF3State_append_one, evalF3Term_norm]
                rcases Bool.or_eq_true _ _ |>.mp hwcase with h1 | h2
                · have ⟨hd1, hw'⟩ := Bool.and_eq_true _ _ |>.mp h1
                  have hd : st.dir = 1 := beq_iff_eq.mp hd1
                  have hw : w1 = w2 := beq_iff_eq.mp hw'
                  subst hw
                  rw [hd]
                  have hr := IsReductionMultiset.mode2 (K := ZMod 3) (evalF3State n m rest)
                    (evalF3Vec n u1) (evalF3Vec m v1) (evalF3Vec m v2) (evalF3Vec (n + m) w1)
                  simpa [evalF3Term, evalF3Vec_add, hlv] using hr
                · have ⟨hd2, hwn⟩ := Bool.and_eq_true _ _ |>.mp h2
                  have hd : st.dir = 2 := beq_iff_eq.mp hd2
                  rw [hd]
                  have hw2 := evalF3Vec_eq_neg_of_isNeg (n + m) hwn
                  have hneg : evalF3Term n m (u1, v2, w2) =
                      evalF3Vec n u1 ⊗ₜ[ZMod 3] ((2 : ZMod 3) • evalF3Vec m v2) ⊗ₜ[ZMod 3]
                        evalF3Vec (n + m) w1 := by
                    have h2eq : (2 : ZMod 3) = -1 := by decide
                    simp [evalF3Term, hw2, h2eq, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
                  rw [hneg]
                  have hr := IsReductionMultiset.mode2 (K := ZMod 3) (evalF3State n m rest)
                    (evalF3Vec n u1) (evalF3Vec m v1) ((2 : ZMod 3) • evalF3Vec m v2)
                    (evalF3Vec (n + m) w1)
                  simpa [evalF3Term, evalF3Vec_add, hlv] using hr
              · simp [hcond] at h
            · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
              by_cases huv : (u1 == u2 && v1 == v2) = true
              · simp only [huv, ↓reduceIte, Option.some.injEq] at h
                subst h
                have ⟨hu', hv'⟩ := Bool.and_eq_true _ _ |>.mp huv
                have hu := beq_iff_eq.mp hu'
                have hv := beq_iff_eq.mp hv'
                subst hu; subst hv
                refine ⟨0, 1, FlipPathMultiset.single_red (ZMod 3) ?_⟩
                rw [hL, evalF3State_append_one, evalF3Term_norm]
                have hr := IsReductionMultiset.mode3 (K := ZMod 3) (evalF3State n m rest)
                  (evalF3Vec n u1) (evalF3Vec m v1) (evalF3Vec (n + m) w1) (evalF3Vec (n + m) w2)
                simpa [evalF3Term, evalF3Vec_add, hlw] using hr
              · simp [huv] at h
        · simp [hk1] at h
    · simp [hlen] at h

private theorem runF3_sound (n m : ℕ) :
    ∀ (steps : List F3Step) {L L' : List F3Term}, runF3 L steps = some L' →
      ∃ f r, FlipPathMultiset (ZMod 3) (evalF3State n m L) (evalF3State n m L') f r
  | [], _, _, h => by
    have hEq := Option.some.inj h
    subst hEq
    exact ⟨0, 0, FlipPathMultiset.refl _⟩
  | st :: rest, L, L', h => by
    unfold runF3 at h
    cases hs : stepF3 L st with
    | none => rw [hs] at h; cases h
    | some Lmid =>
      rw [hs] at h
      obtain ⟨f1, r1, hp1⟩ := stepF3_sound n m hs
      obtain ⟨f2, r2, hp2⟩ := runF3_sound n m rest h
      exact ⟨f1 + f2, r1 + r2, hp1.trans (ZMod 3) hp2⟩

private def f3UnitVec (len idx : ℕ) : F3Vec :=
  (List.range len).map fun k ↦ if k == idx then 1 else 0

private def initF3 (n m : ℕ) : List F3Term :=
  (List.range (n + 1)).flatMap fun i ↦
    (List.range (m + 1)).map fun j ↦
      (f3UnitVec (n + 1) i, f3UnitVec (m + 1) j, f3UnitVec (n + m + 1) (i + j))

private theorem evalF3Vec_unit (d idx : ℕ) (hidx : idx < d + 1) :
    evalF3Vec d (f3UnitVec (d + 1) idx) = mono (ZMod 3) d ⟨idx, hidx⟩ := by
  unfold evalF3Vec f3UnitVec
  rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin (d + 1))]
  · simp [List.getD_eq_getElem?_getD, hidx]
  · intro k _ hne
    have hneq : k.val ≠ idx := fun h ↦ hne (Fin.ext h)
    simp [List.getD_eq_getElem?_getD, k.isLt, hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem evalF3State_initF3 (n m : ℕ) :
    evalF3State n m (initF3 n m) = stdPolyMulTerms (ZMod 3) n m := by
  unfold evalF3State initF3
  rw [stdPolyMulTerms_eq, ← Finset.univ_product_univ, Finset.product_val,
    flatMap_coe_eq_bind, range_coe_eq_fin_univ (n + 1), Multiset.bind_map, Multiset.map_bind]
  change _ = ((Finset.univ : Finset (Fin (n + 1))).val.bind
    (fun i ↦ (Finset.univ : Finset (Fin (m + 1))).val.map (fun j ↦ (i, j)))).map _
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun i _ ↦ ?_
  rw [← Multiset.map_coe, range_coe_eq_fin_univ (m + 1), Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_def, evalF3Term]
  rw [evalF3Vec_unit n i.val i.isLt, evalF3Vec_unit m j.val j.isLt,
    evalF3Vec_unit (n + m) (i.val + j.val) (by omega)]
  have hij : (⟨i.val + j.val, by omega⟩ : Fin (n + m + 1)) = addFin i j := by
    ext; simp [addFin_val]
  rw [hij]

private def f3Steps12 : List F3Step := [
  ⟨0,0,0,3,5,1⟩, ⟨0,1,0,1,3,2⟩, ⟨0,0,1,0,1,2⟩, ⟨0,2,0,0,2,2⟩, ⟨0,0,0,0,1,1⟩, ⟨0,2,1,2,3,2⟩,
  ⟨0,0,1,2,3,1⟩, ⟨0,0,0,3,4,2⟩, ⟨0,1,0,1,4,1⟩, ⟨1,1,1,3,5,0⟩, ⟨0,0,1,1,3,1⟩, ⟨0,0,0,1,2,1⟩,
  ⟨0,0,0,1,2,2⟩, ⟨0,0,1,1,2,2⟩, ⟨0,0,0,3,4,2⟩, ⟨0,0,0,3,4,2⟩, ⟨0,0,1,3,4,1⟩, ⟨0,0,1,1,2,1⟩,
  ⟨0,0,1,3,4,1⟩, ⟨0,0,0,1,2,2⟩, ⟨0,0,0,1,2,2⟩, ⟨0,0,0,1,2,2⟩, ⟨1,0,2,1,3,0⟩
]

private def f3Steps32 : List F3Step := [
  ⟨0,0,1,6,8,2⟩, ⟨0,2,0,6,7,2⟩, ⟨0,2,0,6,9,2⟩, ⟨1,2,1,8,10,0⟩, ⟨0,0,1,7,9,2⟩, ⟨0,2,0,1,3,2⟩,
  ⟨0,2,1,1,2,2⟩, ⟨1,2,1,7,10,0⟩, ⟨0,1,0,0,5,2⟩, ⟨0,2,0,0,2,1⟩, ⟨0,0,0,0,9,2⟩, ⟨0,0,0,1,6,1⟩,
  ⟨0,1,1,2,8,2⟩, ⟨0,0,1,5,6,2⟩, ⟨0,1,0,1,9,1⟩, ⟨0,0,1,3,8,2⟩, ⟨0,0,0,8,9,2⟩, ⟨0,0,0,2,5,2⟩,
  ⟨0,1,1,0,1,2⟩, ⟨0,0,1,6,7,2⟩, ⟨0,1,0,5,9,1⟩, ⟨0,0,1,2,3,1⟩, ⟨0,2,0,6,8,2⟩, ⟨1,2,1,7,9,0⟩,
  ⟨0,0,1,5,6,2⟩, ⟨0,0,0,7,8,1⟩, ⟨0,1,0,1,7,1⟩, ⟨0,1,0,0,6,1⟩, ⟨1,1,2,6,8,0⟩, ⟨0,1,0,3,7,1⟩,
  ⟨0,1,0,6,7,2⟩, ⟨0,0,0,2,6,1⟩, ⟨0,0,0,6,7,1⟩, ⟨0,1,0,5,7,1⟩, ⟨0,0,0,5,7,1⟩, ⟨0,0,0,6,7,1⟩,
  ⟨0,1,1,1,6,1⟩, ⟨0,1,1,6,7,1⟩, ⟨0,1,0,4,5,2⟩, ⟨0,1,1,6,7,2⟩, ⟨0,1,0,4,5,1⟩, ⟨0,1,0,4,5,2⟩,
  ⟨0,1,1,4,5,1⟩, ⟨0,1,1,6,7,2⟩, ⟨0,0,0,4,6,1⟩, ⟨0,0,1,6,7,2⟩, ⟨0,1,1,4,7,1⟩, ⟨0,1,1,6,7,2⟩,
  ⟨0,1,1,6,7,2⟩, ⟨0,2,1,2,6,1⟩, ⟨0,1,1,2,6,1⟩, ⟨1,1,1,5,7,0⟩
]

private theorem zmod3_path_of_cert (n m k : ℕ) (steps : List F3Step)
    (hcert : (runF3 (initF3 n m) steps).map List.length = some k) :
    ∃ (R : TensorRep (ZMod 3) (polyMulTensor (ZMod 3) n m)) (f r : ℕ),
      FlipPath (ZMod 3) (stdPolyMulRep (ZMod 3) n m) R f r ∧ R.terms.card = k := by
  cases hr : runF3 (initF3 n m) steps with
  | none => rw [hr] at hcert; cases hcert
  | some L' =>
    rw [hr] at hcert
    have hlen : L'.length = k := Option.some.inj hcert
    obtain ⟨f, r, hp⟩ := runF3_sound n m steps hr
    rw [evalF3State_initF3] at hp
    let R : TensorRep (ZMod 3) (polyMulTensor (ZMod 3) n m) :=
      { terms := evalF3State n m L'
        all_pure := hp.all_pure (ZMod 3)
          (stdPolyMulRep_terms (ZMod 3) n m ▸ (stdPolyMulRep (ZMod 3) n m).all_pure)
        sum_eq := (hp.sum_eq (ZMod 3)).symm.trans
          (stdPolyMulRep_terms (ZMod 3) n m ▸ (stdPolyMulRep (ZMod 3) n m).sum_eq) }
    refine ⟨R, f, r,
      FlipPathMultiset.toFlipPath (ZMod 3) (by simpa [R, stdPolyMulRep_terms] using hp), ?_⟩
    simpa [R, evalF3State] using hlen

/-- Verified flip-graph path over `ZMod 3` for `(1, 2)` reaching rank `4`. -/
theorem zmod3_path_12 :
    ∃ (R : TensorRep (ZMod 3) (polyMulTensor (ZMod 3) 1 2)) (f r : ℕ),
      FlipPath (ZMod 3) (stdPolyMulRep (ZMod 3) 1 2) R f r ∧ R.terms.card = 4 :=
  zmod3_path_of_cert 1 2 4 f3Steps12 (by decide)

/-- Verified flip-graph path over `ZMod 3` for `(3, 2)` reaching rank `7`. -/
theorem zmod3_path_32 :
    ∃ (R : TensorRep (ZMod 3) (polyMulTensor (ZMod 3) 3 2)) (f r : ℕ),
      FlipPath (ZMod 3) (stdPolyMulRep (ZMod 3) 3 2) R f r ∧ R.terms.card = 7 :=
  zmod3_path_of_cert 3 2 7 f3Steps32 (by decide)

end ZMod3Interpreter

end Papers.arxiv_2502_06264

end
