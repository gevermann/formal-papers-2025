module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.Greedy
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Section 3: Relations Between LZSE, Context-Free Grammars, and SLPs

This module formalizes the structural grammar theorems of Section 2 and Section 3 of
`arXiv:2506.20107`:

* `LZSEFactorization.toSingleStringCFG` (`main.tex:214-218`): every LZSE factorization of size `z`
  yields an equivalent single-string CFG of size at most `z^2 + z`.
* Theorem 1 (`cfgToLZSE`, `minLZSESize_le_minCFGSize`, `main.tex:238-248`): Rytter grammar
  decomposition converts any single-string CFG of size `g'` into an equivalent LZSE factorization
  with at most `g'` factors, proving `z_se^OPT(T) ≤ g(T)`.
* `cfgToSLP` (`main.tex:178`): every single-string CFG of size `g'` generating a nonempty string
  converts into an equivalent straight-line program (SLP) with `O(g')` nonterminals and `O(g')`
  size.
* Remarks on LZ-End (`main.tex:346`) and unary strings `a^n` (`main.tex:352-355`): every valid
  LZSE factorization is a valid LZ-End factorization, and `z_se^OPT(a^n) = Θ(log n)`.
-/

namespace Papers.arxiv_2506_20107

open ContextFreeGrammar

public section

variable {α : Type*}

/-! ## LZSE to Single-String CFG (`main.tex:214-218`) -/

namespace LZSEFactorization

/-- Convert an LZSE factorization `F` into an equivalent single-string CFG (`main.tex:214-218`):
nonterminal `i < F.size` derives `F_i`, and start symbol `F.size` derives `F_0 ⋯ F_{z-1}`. -/
abbrev toSingleStringCFG (F : LZSEFactorization α) : SingleStringCFG α where
  NT := Fin (F.size + 1)
  fintypeNT := inferInstance
  decEqNT := inferInstance
  start := ⟨F.size, Nat.lt_succ_self _⟩
  rule := fun X ↦
    if h : X.1 < F.size then
      match hc : F.factors[X.1]'h with
      | .char c => [Symbol.terminal c]
      | .copy l r =>
        (List.range' l (r - l + 1)).attach.map fun (y : { j // j ∈ List.range' l (r - l + 1) }) ↦
          have hlr : l ≤ r ∧ r < X.1 := by
            have := F.valid X.1 h
            rwa [hc] at this
          have hy : y.1 < F.size + 1 := by
            have hmem := y.2
            rw [List.mem_range'] at hmem
            omega
          Symbol.nonterminal ⟨y.1, hy⟩
    else
      (List.range F.size).attach.map fun (y : { j // j ∈ List.range F.size }) ↦
        have hy : y.1 < F.size + 1 := by
          have hmem := y.2
          rw [List.mem_range] at hmem
          omega
        Symbol.nonterminal ⟨y.1, hy⟩
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) Fin.val) ?_ (InvImage.wf Fin.val wellFounded_lt)
    intro Y X hmem
    change Y.1 < X.1
    dsimp only at hmem
    split_ifs at hmem with h
    · split at hmem
      · simp only [List.mem_singleton, reduceCtorEq] at hmem
      · rename_i l r hc
        have hlr : l ≤ r ∧ r < X.1 := by
          have := F.valid X.1 h
          rwa [hc] at this
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists,
          Symbol.nonterminal.injEq] at hmem
        rcases hmem with ⟨j, hj, hEq⟩
        rw [List.mem_range'] at hj
        have : j = Y.1 := congrArg Fin.val hEq
        omega
    · simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists,
        Symbol.nonterminal.injEq] at hmem
      rcases hmem with ⟨j, hj, hEq⟩
      rw [List.mem_range] at hj
      have : j = Y.1 := congrArg Fin.val hEq
      omega

private theorem expandSymbols_map_nonterminal {G : SingleStringCFG α} {β : Type*}
    (l : List β) (f : β → G.NT) :
    G.expandSymbols (l.map (fun x ↦ Symbol.nonterminal (f x))) =
      (l.map (fun x ↦ G.expand (f x))).flatten := by
  induction l with
  | nil => simp [SingleStringCFG.expandSymbols_nil]
  | cons a as ih =>
    rw [List.map_cons, SingleStringCFG.expandSymbols_cons_nonterminal, ih, List.map_cons,
      List.flatten_cons]

private theorem concatRange_eq_flatten (F : LZSEFactorization α) {l r : ℕ} (hlr : l ≤ r) :
    F.concatRange l r = ((List.range' l (r - l + 1)).map F.factorStr).flatten := by
  induction hlen : r - l generalizing r with
  | zero =>
    have hrl : r = l := by omega
    subst hrl
    simp [F.concatRange_self]
  | succ d ihd =>
    have hr1 : r = (r - 1) + 1 := by omega
    have hlr1 : l ≤ r - 1 := by omega
    rw [hr1, F.concatRange_succ hlr1, ihd hlr1 (by omega)]
    have hrange : List.range' l (d + 1 + 1) = List.range' l (d + 1) ++ [l + (d + 1)] := by
      have := (List.range'_append (s := l) (m := d + 1) (n := 1) (step := 1)).symm
      simpa only [Nat.one_mul, List.range'_one] using this
    have hlast : l + (d + 1) = r - 1 + 1 := by omega
    rw [hrange, hlast, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]

private theorem toSingleStringCFG_expand_lt (F : LZSEFactorization α) {i : ℕ} (hi : i < F.size) :
    F.toSingleStringCFG.expand (⟨i, Nat.lt_succ_of_lt hi⟩ : F.toSingleStringCFG.NT) =
      F.factorStr i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [SingleStringCFG.expand_eq F.toSingleStringCFG]
    have hrule : F.toSingleStringCFG.rule (⟨i, Nat.lt_succ_of_lt hi⟩ : F.toSingleStringCFG.NT) =
        match hc : F.factors[i]'hi with
        | .char c => [Symbol.terminal c]
        | .copy l r =>
          (List.range' l (r - l + 1)).attach.map fun (y : { j // j ∈ List.range' l (r - l + 1) }) ↦
            have hlr : l ≤ r ∧ r < i := by have := F.valid i hi; rwa [hc] at this
            Symbol.nonterminal (⟨y.1, by have := y.2; rw [List.mem_range'] at this; omega⟩ :
              F.toSingleStringCFG.NT) := by
      simp only [toSingleStringCFG, hi, ↓reduceDIte]
    rw [hrule]
    split
    · rename_i c hc
      rw [F.factorStr_char hi hc, SingleStringCFG.expandSymbols_cons_terminal,
        SingleStringCFG.expandSymbols_nil]
    · rename_i l r hc
      have hlr : l ≤ r ∧ r < i := by have := F.valid i hi; rwa [hc] at this
      rw [F.factorStr_copy hi hc, concatRange_eq_flatten F hlr.1]
      rw [expandSymbols_map_nonterminal (G := F.toSingleStringCFG)
        (f := fun (y : { j // j ∈ List.range' l (r - l + 1) }) ↦
          (⟨y.1, by have := y.2; rw [List.mem_range'] at this; omega⟩ : F.toSingleStringCFG.NT))]
      have hattach : ∀ (xs : List ℕ) (hxs : ∀ j ∈ xs, j < i),
          (xs.attach.map fun (y : { j // j ∈ xs }) ↦
            F.toSingleStringCFG.expand
              (⟨y.1, by have := hxs y.1 y.2; omega⟩ : F.toSingleStringCFG.NT)) =
          xs.map F.factorStr := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons a as ihas =>
          intro hxs
          simp only [List.attach_cons, List.map_cons, List.map_map]
          congr 1
          · exact ih a (hxs a List.mem_cons_self) (lt_trans (hxs a List.mem_cons_self) hi)
          · exact ihas fun j hj ↦ hxs j (List.mem_cons_of_mem _ hj)
      rw [hattach (List.range' l (r - l + 1)) fun j hj ↦ by rw [List.mem_range'] at hj; omega]

theorem toSingleStringCFG_expand (F : LZSEFactorization α) :
    F.toSingleStringCFG.expand F.toSingleStringCFG.start = F.expand := by
  rw [SingleStringCFG.expand_eq F.toSingleStringCFG]
  have hrule : F.toSingleStringCFG.rule F.toSingleStringCFG.start =
      (List.range F.size).attach.map fun (y : { j // j ∈ List.range F.size }) ↦
        Symbol.nonterminal (⟨y.1, Nat.lt_succ_of_lt (List.mem_range.mp y.2)⟩ :
          F.toSingleStringCFG.NT) := by
    simp only [toSingleStringCFG, lt_irrefl, ↓reduceDIte]
  rw [hrule, expandSymbols_map_nonterminal (G := F.toSingleStringCFG)
    (f := fun (y : { j // j ∈ List.range F.size }) ↦
      (⟨y.1, Nat.lt_succ_of_lt (List.mem_range.mp y.2)⟩ : F.toSingleStringCFG.NT))]
  have hattach : ∀ (xs : List ℕ) (hxs : ∀ j ∈ xs, j < F.size),
      (xs.attach.map fun (y : { j // j ∈ xs }) ↦
        F.toSingleStringCFG.expand
          (⟨y.1, Nat.lt_succ_of_lt (hxs y.1 y.2)⟩ : F.toSingleStringCFG.NT)) =
      xs.map F.factorStr := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a as ihas =>
      intro hxs
      simp only [List.attach_cons, List.map_cons, List.map_map]
      congr 1
      · exact F.toSingleStringCFG_expand_lt (hxs a List.mem_cons_self)
      · exact ihas fun j hj ↦ hxs j (List.mem_cons_of_mem _ hj)
  rw [hattach (List.range F.size) (fun _ hj ↦ List.mem_range.mp hj)]
  by_cases h0 : F.size = 0
  · have hlen : F.expand.length = 0 := by rw [← F.posL_size, h0, F.posL_zero]
    rw [h0, List.range_zero, List.map_nil, List.flatten_nil, List.eq_nil_of_length_eq_zero hlen]
  · have hrange : List.range F.size = List.range' 0 (F.size - 1 - 0 + 1) := by
      rw [List.range_eq_range', show F.size - 1 - 0 + 1 = F.size by omega]
    rw [hrange, ← concatRange_eq_flatten F (Nat.zero_le (F.size - 1)),
      F.concatRange_eq_extract (Nat.zero_le (F.size - 1)) (by omega),
      F.posL_zero, List.drop_zero, Nat.sub_zero, ← F.posL_succ,
      show F.size - 1 + 1 = F.size by omega, F.posL_size, List.take_length]

theorem toSingleStringCFG_size_le (F : LZSEFactorization α) :
    F.toSingleStringCFG.size ≤ F.size * F.size + F.size := by
  rw [SingleStringCFG.size_eq_sum]
  calc ∑ X : Fin (F.size + 1), (F.toSingleStringCFG.rule X).length
      ≤ ∑ _X : Fin (F.size + 1), F.size := by
        refine Finset.sum_le_sum fun X _ ↦ ?_
        dsimp only [toSingleStringCFG]
        split_ifs with h
        · split
          · simp; omega
          · rename_i l r hc
            have hlr : l ≤ r ∧ r < X.1 := by have := F.valid X.1 h; rwa [hc] at this
            simp only [List.length_map, List.length_attach, List.length_range']
            omega
        · simp only [List.length_map, List.length_attach, List.length_range, le_refl]
    _ = F.size * F.size + F.size := by
        simp [Finset.card_univ, Fintype.card_fin, Nat.add_mul]

end LZSEFactorization

/-- Corollary of `main.tex:214-218`: `g(T) ≤ (z_se^OPT(T))^2 + z_se^OPT(T)`. -/
theorem minCFGSize_le_sq_add_minLZSESize (T : List α) :
    minCFGSize T ≤ minLZSESize T * minLZSESize T + minLZSESize T := by
  rcases exists_minLZSESize T with ⟨F, hexp, hsz⟩
  calc minCFGSize T
      ≤ F.toSingleStringCFG.size :=
        minCFGSize_le F.toSingleStringCFG (F.toSingleStringCFG_expand.trans hexp)
    _ ≤ F.size * F.size + F.size := F.toSingleStringCFG_size_le
    _ = minLZSESize T * minLZSESize T + minLZSESize T := by rw [hsz]

/-! ## Theorem 1: Grammar Decomposition CFG → LZSE (`main.tex:238-248`) -/

section GrammarDecomposition

/-- State of the left-to-right Rytter grammar decomposition DFS (`main.tex:241-247`):
`F` is the LZSE factorization built so far, `visited` tracks nonterminals whose leftmost
occurrence has already been expanded, and `span X = some (l, r)` records the contiguous factor
range `[l, r]` expanding to `G.expand X` whenever `X ∈ visited` and `G.expand X ≠ []`. -/
private structure DecompState (G : SingleStringCFG α) where
  F : LZSEFactorization α
  visited : Finset G.NT
  span : G.NT → Option (ℕ × ℕ)

private def DecompState.Valid {G : SingleStringCFG α} (st : DecompState G) : Prop :=
  ∀ X ∈ st.visited,
    G.expand X ≠ [] →
    ∃ l r, st.span X = some (l, r) ∧ l ≤ r ∧ r < st.F.size ∧ st.F.concatRange l r = G.expand X

private def DecompState.Extends {G : SingleStringCFG α} (st₁ st₂ : DecompState G) : Prop :=
  st₁.F.size ≤ st₂.F.size ∧
  (∀ i < st₁.F.size, st₂.F.factorStr i = st₁.F.factorStr i) ∧
  st₁.visited ⊆ st₂.visited ∧
  (∀ X ∈ st₁.visited, st₂.span X = st₁.span X)

private theorem DecompState.Extends.refl {G : SingleStringCFG α} (st : DecompState G) :
    st.Extends st :=
  ⟨le_rfl, fun _ _ ↦ rfl, Finset.Subset.refl _, fun _ _ ↦ rfl⟩

private theorem DecompState.Extends.trans {G : SingleStringCFG α} {s₁ s₂ s₃ : DecompState G}
    (h12 : s₁.Extends s₂) (h23 : s₂.Extends s₃) : s₁.Extends s₃ :=
  ⟨le_trans h12.1 h23.1,
   fun i hi ↦ (h23.2.1 i (lt_of_lt_of_le hi h12.1)).trans (h12.2.1 i hi),
   Finset.Subset.trans h12.2.2.1 h23.2.2.1,
   fun X hX ↦ (h23.2.2.2 X (h12.2.2.1 hX)).trans (h12.2.2.2 X hX)⟩

private theorem DecompState.Valid.push {G : SingleStringCFG α} {st : DecompState G}
    (hv : st.Valid) (f : LZSEFactor α) (hf) :
    ({ F := st.F.push f hf, visited := st.visited, span := st.span } : DecompState G).Valid ∧
    st.Extends { F := st.F.push f hf, visited := st.visited, span := st.span } := by
  refine ⟨?_, ?_⟩
  · intro X hX hne
    rcases hv X hX hne with ⟨l, r, hsp, hlr, hr, hcr⟩
    refine ⟨l, r, hsp, hlr, by simp; omega, ?_⟩
    rw [st.F.concatRange_push_of_lt f hf hlr hr, hcr]
  · exact ⟨by simp, fun i hi ↦ st.F.factorStr_push_lt f hf hi, Finset.Subset.refl _,
      fun _ _ ↦ rfl⟩

/-- Left-to-right DFS expanding a nonterminal `X` (pruning non-leftmost occurrences into copy
factors, `main.tex:241-247`). -/
private noncomputable def decompNT (G : SingleStringCFG α) (X : G.NT) (st : DecompState G) :
    DecompState G :=
  G.acyclic.fix
    (fun A rec st ↦
      @ite _ (G.expand A = []) (Classical.propDecidable _)
        st
        (if A ∈ st.visited then
          match st.span A with
          | some (l, r) =>
            if hlr : l ≤ r ∧ r < st.F.size then
              { F := st.F.push (.copy l r) hlr, visited := st.visited, span := st.span }
            else st
          | none => st
        else
          let startIdx := st.F.size
          let stAfter := (G.rule A).attach.foldl
            (fun acc (s : { sym // sym ∈ G.rule A }) ↦
              match s with
              | ⟨.terminal c, _⟩ =>
                { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
              | ⟨.nonterminal Y, hrel⟩ =>
                rec Y hrel acc)
            st
          { F := stAfter.F
            visited := insert A stAfter.visited
            span := Function.update stAfter.span A (some (startIdx, stAfter.F.size - 1)) }))
    X st

private theorem decompNT_eq (G : SingleStringCFG α) (A : G.NT) (st : DecompState G) :
    decompNT G A st =
      @ite _ (G.expand A = []) (Classical.propDecidable _)
        st
        (if A ∈ st.visited then
          match st.span A with
          | some (l, r) =>
            if hlr : l ≤ r ∧ r < st.F.size then
              { F := st.F.push (.copy l r) hlr, visited := st.visited, span := st.span }
            else st
          | none => st
        else
          let startIdx := st.F.size
          let stAfter := (G.rule A).attach.foldl
            (fun acc (s : { sym // sym ∈ G.rule A }) ↦
              match s.1 with
              | .terminal c =>
                { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
              | .nonterminal Y => decompNT G Y acc)
            st
          { F := stAfter.F
            visited := insert A stAfter.visited
            span := Function.update stAfter.span A (some (startIdx, stAfter.F.size - 1)) }) := by
  classical
  conv_lhs => unfold decompNT; rw [WellFounded.fix_eq]
  dsimp only
  split_ifs
  · rfl
  · rfl
  · have hfold : (G.rule A).attach.foldl
        (fun acc (s : { sym // sym ∈ G.rule A }) ↦
          match s with
          | ⟨.terminal c, _⟩ =>
            { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
          | ⟨.nonterminal Y, _⟩ => decompNT G Y acc) st =
        (G.rule A).attach.foldl
        (fun acc (s : { sym // sym ∈ G.rule A }) ↦
          match s.1 with
          | .terminal c =>
            { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
          | .nonterminal Y => decompNT G Y acc) st := by
      congr 1
      funext acc ⟨sym, _⟩
      cases sym <;> rfl
    exact congrArg (fun sA : DecompState G ↦
      ({ F := sA.F, visited := insert A sA.visited,
         span := Function.update sA.span A (some (st.F.size, sA.F.size - 1)) } : DecompState G))
      hfold

private theorem decompNT_spec (G : SingleStringCFG α) (X : G.NT) :
    ∀ st : DecompState G, st.Valid →
      let st' := decompNT G X st
      st'.Valid ∧ st.Extends st' ∧
      st'.F.expand = st.F.expand ++ G.expand X ∧
      st'.F.size - st.F.size ≤
        (if X ∈ st.visited then 1 else 0) +
          ∑ Y ∈ st'.visited \ st.visited, (G.rule Y).length := by
  refine WellFounded.induction
    (C := fun A : G.NT ↦ ∀ st : DecompState G, st.Valid →
      let st' := decompNT G A st
      st'.Valid ∧ st.Extends st' ∧
      st'.F.expand = st.F.expand ++ G.expand A ∧
      st'.F.size - st.F.size ≤
        (if A ∈ st.visited then 1 else 0) +
          ∑ Y ∈ st'.visited \ st.visited, (G.rule Y).length)
    G.acyclic X ?_
  intro A ih st hv
  classical
  dsimp only
  rw [decompNT_eq]
  by_cases hne : G.expand A = []
  · simp only [hne, ↓reduceIte]
    refine ⟨hv, DecompState.Extends.refl st, by rw [List.append_nil], by simp⟩
  · simp only [hne, ↓reduceIte]
    by_cases hvis : A ∈ st.visited
    · simp only [hvis, ↓reduceIte]
      rcases hv A hvis hne with ⟨l, r, hsp, hlr, hr, hcr⟩
      rw [hsp]
      dsimp only
      have hvalid : l ≤ r ∧ r < st.F.size := ⟨hlr, hr⟩
      split_ifs
      have hpush := hv.push (.copy l r) hvalid
      refine ⟨hpush.1, hpush.2, ?_, ?_⟩
      · rw [st.F.expand_push (.copy l r) hvalid, st.F.factorStr_push_last_copy hvalid, hcr]
      · simp
    · simp only [hvis, ↓reduceIte]
      -- Prove the foldl invariant over any sublist of G.rule A
      have hfold : ∀ (syms : List (Symbol α G.NT)) (hsub : ∀ s ∈ syms, s ∈ G.rule A)
          (s0 : DecompState G), s0.Valid →
          let s1 := syms.attach.foldl
            (fun acc (s : { sym // sym ∈ syms }) ↦
              match s.1 with
              | .terminal c =>
                { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
              | .nonterminal Y => decompNT G Y acc)
            s0
          s1.Valid ∧ s0.Extends s1 ∧
          s1.F.expand = s0.F.expand ++ G.expandSymbols syms ∧
          s1.F.size - s0.F.size ≤
            syms.length + ∑ Y ∈ s1.visited \ s0.visited, (G.rule Y).length := by
        intro syms
        induction syms with
        | nil =>
          intro _ s0 hv0
          refine ⟨hv0, DecompState.Extends.refl s0,
            by simp [SingleStringCFG.expandSymbols_nil], by simp⟩
        | cons sym rest ihrest =>
          intro hsub s0 hv0
          have hsym_mem : sym ∈ G.rule A := hsub sym List.mem_cons_self
          have hrest_sub : ∀ s ∈ rest, s ∈ G.rule A :=
            fun s hs ↦ hsub s (List.mem_cons_of_mem _ hs)
          -- Split off the head step of attach.foldl
          set stepFn : DecompState G → Symbol α G.NT → DecompState G := fun acc s ↦
            match s with
            | .terminal c =>
              { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
            | .nonterminal Y => decompNT G Y acc
          have hfold_eq : ∀ (l : List (Symbol α G.NT)) (acc : DecompState G),
              l.attach.foldl (fun a (s : { sym // sym ∈ l }) ↦ stepFn a s.1) acc =
                l.foldl stepFn acc := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons x xs ihxs =>
              intro acc
              simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
              exact ihxs (stepFn acc x)
          dsimp only
          rw [show (sym :: rest).attach.foldl
              (fun acc (s : { sym_1 // sym_1 ∈ sym :: rest }) ↦
                match s.1 with
                | .terminal c =>
                  { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
                | .nonterminal Y => decompNT G Y acc) s0 =
              (sym :: rest).foldl stepFn s0 from hfold_eq (sym :: rest) s0,
            List.foldl_cons]
          set sMid := stepFn s0 sym
          have hmid : sMid.Valid ∧ s0.Extends sMid ∧
              sMid.F.expand = s0.F.expand ++ G.expandSymbols [sym] ∧
              sMid.F.size - s0.F.size ≤
                1 + ∑ Y ∈ sMid.visited \ s0.visited, (G.rule Y).length := by
            cases sym with
            | terminal c =>
              have hp := hv0.push (.char c) trivial
              refine ⟨hp.1, hp.2, ?_, ?_⟩
              · rw [SingleStringCFG.expandSymbols_cons_terminal, SingleStringCFG.expandSymbols_nil]
                simp [sMid, stepFn, LZSEFactorization.expand_push,
                  LZSEFactorization.factorStr_push_last_char]
              · simp [sMid, stepFn]
            | nonterminal Y =>
              have hY := ih Y hsym_mem s0 hv0
              refine ⟨hY.1, hY.2.1, ?_, ?_⟩
              · rw [SingleStringCFG.expandSymbols_cons_nonterminal,
                  SingleStringCFG.expandSymbols_nil, List.append_nil]
                exact hY.2.2.1
              · have h4 := hY.2.2.2
                dsimp only [sMid, stepFn]
                split_ifs at h4 <;> omega
          have htail := ihrest hrest_sub sMid hmid.1
          rw [hfold_eq rest sMid] at htail
          set s1 := rest.foldl stepFn sMid
          have hex : s0.Extends s1 := hmid.2.1.trans htail.2.1
          have hexp : s1.F.expand = s0.F.expand ++ G.expandSymbols (sym :: rest) := by
            rw [htail.2.2.1, hmid.2.2.1, List.append_assoc]
            congr 1
            cases sym with
            | terminal c =>
              rw [SingleStringCFG.expandSymbols_cons_terminal,
                SingleStringCFG.expandSymbols_cons_terminal, SingleStringCFG.expandSymbols_nil,
                List.singleton_append]
            | nonterminal Y =>
              rw [SingleStringCFG.expandSymbols_cons_nonterminal,
                SingleStringCFG.expandSymbols_cons_nonterminal, SingleStringCFG.expandSymbols_nil,
                List.append_nil]
          have hdisj : Disjoint (sMid.visited \ s0.visited) (s1.visited \ sMid.visited) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            simp only [Finset.mem_sdiff] at hy1 hy2
            exact hy2.2 hy1.1
          have hunion : (sMid.visited \ s0.visited) ∪ (s1.visited \ sMid.visited) =
              s1.visited \ s0.visited := by
            ext y
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
              · exact ⟨htail.2.1.2.2.1 h1, h2⟩
              · exact ⟨h1, fun h0 ↦ by have := hmid.2.1.2.2.1 h0; exact ‹y ∉ sMid.visited› this⟩
            · rintro ⟨h1, h0⟩
              by_cases hm : y ∈ sMid.visited
              · exact Or.inl ⟨hm, h0⟩
              · exact Or.inr ⟨h1, hm⟩
          have hsum_eq : ∑ Y ∈ s1.visited \ s0.visited, (G.rule Y).length =
              (∑ Y ∈ sMid.visited \ s0.visited, (G.rule Y).length) +
              (∑ Y ∈ s1.visited \ sMid.visited, (G.rule Y).length) := by
            rw [← hunion, Finset.sum_union hdisj]
          have hsz1 : s0.F.size ≤ sMid.F.size := hmid.2.1.1
          have hsz2 : sMid.F.size ≤ s1.F.size := htail.2.1.1
          have hb1 := hmid.2.2.2
          have hb2 := htail.2.2.2
          refine ⟨htail.1, hex, hexp, ?_⟩
          rw [List.length_cons, hsum_eq]
          omega
      have hres := hfold (G.rule A) (fun _ h ↦ h) st hv
      -- Note: the inner foldl matches hres
      set stAfter := (G.rule A).attach.foldl
        (fun acc (s : { sym // sym ∈ G.rule A }) ↦
          match s.1 with
          | .terminal c =>
            { F := acc.F.push (.char c) trivial, visited := acc.visited, span := acc.span }
          | .nonterminal Y => decompNT G Y acc)
        st
      have hA_not_in_after : A ∉ stAfter.visited := by
        -- Prove no step inside G.rule A can ever insert A (since A is strictly above every desc)
        have hno : ∀ (B : G.NT), Relation.TransGen
            (fun Y X : G.NT ↦ Symbol.nonterminal Y ∈ G.rule X) B A →
            ∀ s0 : DecompState G, A ∉ s0.visited → A ∉ (decompNT G B s0).visited := by
          intro B
          refine WellFounded.induction
            (C := fun B : G.NT ↦
              Relation.TransGen (fun Y X : G.NT ↦ Symbol.nonterminal Y ∈ G.rule X) B A →
              ∀ s0 : DecompState G, A ∉ s0.visited → A ∉ (decompNT G B s0).visited)
            G.acyclic B ?_
          intro B ihB hBA s0 hnot
          have hneBA : B ≠ A := by
            intro hEq; subst hEq
            exact (WellFounded.irrefl G.acyclic.transGen).irrefl B hBA
          rw [decompNT_eq]
          split_ifs with h1 h2
          · exact hnot
          · cases s0.span B with
            | none => exact hnot
            | some p => dsimp only; split_ifs <;> exact hnot
          · dsimp only
            rw [Finset.mem_insert, not_or]
            refine ⟨hneBA.symm, ?_⟩
            have hfl : ∀ (l : List (Symbol α G.NT)) (hl : ∀ s ∈ l, s ∈ G.rule B)
                (acc : DecompState G), A ∉ acc.visited →
                A ∉ (l.attach.foldl (fun a (s : { sym // sym ∈ l }) ↦
                  match s.1 with
                  | .terminal c =>
                    { F := a.F.push (.char c) trivial, visited := a.visited, span := a.span }
                  | .nonterminal Y => decompNT G Y a) acc).visited := by
              intro l
              induction l with
              | nil => intro _ _ ha; exact ha
              | cons x xs ihxs =>
                intro hl acc ha
                simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
                apply ihxs (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
                cases x with
                | terminal c => exact ha
                | nonterminal Y =>
                  have hYB : Symbol.nonterminal Y ∈ G.rule B := hl _ List.mem_cons_self
                  exact ihB Y hYB (Relation.TransGen.head hYB hBA) acc ha
            exact hfl (G.rule B) (fun _ h ↦ h) s0 hnot
        have hflA : ∀ (l : List (Symbol α G.NT)) (hl : ∀ s ∈ l, s ∈ G.rule A)
            (acc : DecompState G), A ∉ acc.visited →
            A ∉ (l.attach.foldl (fun a (s : { sym // sym ∈ l }) ↦
              match s.1 with
              | .terminal c =>
                { F := a.F.push (.char c) trivial, visited := a.visited, span := a.span }
              | .nonterminal Y => decompNT G Y a) acc).visited := by
          intro l
          induction l with
          | nil => intro _ _ ha; exact ha
          | cons x xs ihxs =>
            intro hl acc ha
            simp only [List.attach_cons, List.foldl_cons, List.foldl_map]
            apply ihxs (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
            cases x with
            | terminal c => exact ha
            | nonterminal Y =>
              have hYA : Symbol.nonterminal Y ∈ G.rule A := hl _ List.mem_cons_self
              exact hno Y (Relation.TransGen.single hYA) acc ha
        exact hflA (G.rule A) (fun _ h ↦ h) st hvis
      -- Expand of stAfter equals st.F.expand ++ G.expand A
      have hexp_after : stAfter.F.expand = st.F.expand ++ G.expand A := by
        rw [SingleStringCFG.expand_eq]
        exact hres.2.2.1
      have hsz_lt : st.F.size < stAfter.F.size := by
        have hlen := congrArg List.length hexp_after
        rw [List.length_append] at hlen
        have hpos : 0 < (G.expand A).length := List.length_pos_of_ne_nil hne
        by_contra hle
        push Not at hle
        have heq_sz : stAfter.F.size = st.F.size := le_antisymm hle hres.2.1.1
        have heq_exp : stAfter.F.expand.length = st.F.expand.length := by
          rw [← stAfter.F.posL_size, ← st.F.posL_size, heq_sz]
          exact LZSEFactorization.posL_congr fun j hj ↦ hres.2.1.2.1 j (heq_sz ▸ hj)
        omega
      have hcr_A : stAfter.F.concatRange st.F.size (stAfter.F.size - 1) = G.expand A := by
        have hlr : st.F.size ≤ stAfter.F.size - 1 := by omega
        have hr : stAfter.F.size - 1 < stAfter.F.size := by omega
        rw [stAfter.F.concatRange_eq_extract hlr hr]
        have hposL : stAfter.F.posL st.F.size = st.F.expand.length := by
          rw [← st.F.posL_size]
          exact LZSEFactorization.posL_congr fun j hj ↦ hres.2.1.2.1 j hj
        have hposR : stAfter.F.posR (stAfter.F.size - 1) = stAfter.F.expand.length := by
          rw [← stAfter.F.posL_succ, show stAfter.F.size - 1 + 1 = stAfter.F.size by omega,
            stAfter.F.posL_size]
        rw [hposL, hposR, hexp_after, List.drop_left, List.length_append, Nat.add_sub_cancel_left,
          List.take_length]
      refine ⟨?_, ?_, hexp_after, ?_⟩
      · intro X hX hXne
        rw [Finset.mem_insert] at hX
        rcases hX with rfl | hXold
        · exact ⟨st.F.size, stAfter.F.size - 1, Function.update_self _ _ _,
            by omega, by dsimp only; omega, hcr_A⟩
        · have hneXA : X ≠ A := fun hEq ↦ hA_not_in_after (hEq ▸ hXold)
          rcases hres.1 X hXold hXne with ⟨l, r, hsp, hlr, hr, hcr⟩
          exact ⟨l, r, by dsimp only; rw [Function.update_of_ne hneXA, hsp], hlr, hr, hcr⟩
      · refine ⟨hres.2.1.1, hres.2.1.2.1,
          Finset.Subset.trans hres.2.1.2.2.1 (Finset.subset_insert _ _), ?_⟩
        intro X hX
        have hneXA : X ≠ A := fun hEq ↦ hvis (hEq ▸ hX)
        dsimp only
        rw [Function.update_of_ne hneXA]
        exact hres.2.1.2.2.2 X hX
      · have hsdiff : insert A stAfter.visited \ st.visited =
            insert A (stAfter.visited \ st.visited) := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inl rfl, hvis⟩
            · exact ⟨Or.inr h1, h2⟩
        have hA_notin_diff : A ∉ stAfter.visited \ st.visited := by
          simp only [Finset.mem_sdiff, not_and]
          intro h; exact (hA_not_in_after h).elim
        rw [hsdiff, Finset.sum_insert hA_notin_diff, Nat.zero_add]
        exact hres.2.2.2

/-- Theorem 1 (`main.tex:238-247`): Rytter grammar decomposition constructs an LZSE factorization
from any single-string CFG `G` with at most `G.size` factors. -/
noncomputable def cfgToLZSE (G : SingleStringCFG α) : LZSEFactorization α :=
  (decompNT G G.start ⟨LZSEFactorization.empty, ∅, fun _ ↦ none⟩).F

theorem cfgToLZSE_expand (G : SingleStringCFG α) :
    (cfgToLZSE G).expand = G.expand G.start := by
  have h := decompNT_spec G G.start ⟨LZSEFactorization.empty, ∅, fun _ ↦ none⟩
    (fun _ hX ↦ (Finset.notMem_empty _ hX).elim)
  simpa only [cfgToLZSE, LZSEFactorization.expand_empty, List.nil_append] using h.2.2.1

theorem cfgToLZSE_size_le (G : SingleStringCFG α) :
    (cfgToLZSE G).size ≤ G.size := by
  have h := decompNT_spec G G.start ⟨LZSEFactorization.empty, ∅, fun _ ↦ none⟩
    (fun _ hX ↦ (Finset.notMem_empty _ hX).elim)
  have h1 := h.2.2.2
  simp only [LZSEFactorization.size_empty, Nat.sub_zero, Finset.notMem_empty,
    ↓reduceIte, Nat.zero_add, Finset.sdiff_empty] at h1
  rw [cfgToLZSE, SingleStringCFG.size_eq_sum]
  exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

/-- Corollary (`main.tex:248`): for every string `T`, `z_se^OPT(T) ≤ g(T)`. -/
theorem minLZSESize_le_minCFGSize (T : List α) : minLZSESize T ≤ minCFGSize T := by
  rcases exists_minCFGSize T with ⟨G, hexp, hsz⟩
  calc minLZSESize T
      ≤ (cfgToLZSE G).size := minLZSESize_le (cfgToLZSE G) ((cfgToLZSE_expand G).trans hexp)
    _ ≤ G.size := cfgToLZSE_size_le G
    _ = minCFGSize T := hsz

end GrammarDecomposition

/-! ## Conversion of Single-String CFGs to SLPs (`main.tex:178`) -/

section CFGToSLP

/-- Non-empty-filtered right-hand side of a nonterminal `X` in `G`: removes nonterminals expanding
to the empty string `[]`. -/
private noncomputable def cleanRhs (G : SingleStringCFG α) (X : G.NT) : List (Symbol α G.NT) :=
  (G.rule X).filter fun s ↦
    match s with
    | .terminal _ => true
    | .nonterminal Y => @decide (G.expand Y ≠ []) (Classical.propDecidable _)

private theorem cleanRhs_length_le (G : SingleStringCFG α) (X : G.NT) :
    (cleanRhs G X).length ≤ (G.rule X).length := by
  unfold cleanRhs
  exact List.length_filter_le _ _

private theorem cleanRhs_mem_rule {G : SingleStringCFG α} {X : G.NT} {s : Symbol α G.NT}
    (hs : s ∈ cleanRhs G X) : s ∈ G.rule X := by
  unfold cleanRhs at hs
  exact (List.mem_filter.mp hs).1

private theorem cleanRhs_expand_ne_nil {G : SingleStringCFG α} {X Y : G.NT}
    (hs : Symbol.nonterminal Y ∈ cleanRhs G X) : G.expand Y ≠ [] := by
  unfold cleanRhs at hs
  have h := (List.mem_filter.mp hs).2
  simpa only [decide_eq_true_eq] using h

private theorem expandSymbols_cleanRhs (G : SingleStringCFG α) (X : G.NT) :
    G.expandSymbols (cleanRhs G X) = G.expand X := by
  classical
  rw [SingleStringCFG.expand_eq]
  unfold cleanRhs
  induction G.rule X with
  | nil => simp [SingleStringCFG.expandSymbols_nil]
  | cons s ss ih =>
    cases s with
    | terminal c =>
      simp only [List.filter_cons, ↓reduceIte, SingleStringCFG.expandSymbols_cons_terminal, ih]
    | nonterminal Y =>
      by_cases hY : G.expand Y = []
      · simp only [List.filter_cons, hY, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, SingleStringCFG.expandSymbols_cons_nonterminal,
          List.nil_append, ih]
      · simp only [List.filter_cons, hY, ne_eq, not_false_eq_true, decide_true,
          ↓reduceIte, SingleStringCFG.expandSymbols_cons_nonterminal, ih]

private theorem cleanRhs_ne_nil_of_expand_ne_nil {G : SingleStringCFG α} {X : G.NT}
    (h : G.expand X ≠ []) : cleanRhs G X ≠ [] := by
  intro heq
  apply h
  rw [← expandSymbols_cleanRhs G X, heq, SingleStringCFG.expandSymbols_nil]

/-- Follow unit rules `X → Y` in `cleanRhs` until reaching a nonterminal whose cleaned RHS is
either a single terminal `[.terminal c]` or has length `≥ 2` (or is empty if `G.expand X = []`). -/
private noncomputable def resolveUnit (G : SingleStringCFG α) (X : G.NT) : G.NT :=
  G.acyclic.fix
    (fun A rec ↦
      match h : cleanRhs G A with
      | [Symbol.nonterminal Y] =>
        have hmem : Symbol.nonterminal Y ∈ G.rule A :=
          cleanRhs_mem_rule (by rw [h]; exact List.mem_singleton_self _)
        rec Y hmem
      | _ => A)
    X

private theorem resolveUnit_spec (G : SingleStringCFG α) (X : G.NT) :
    G.expand (resolveUnit G X) = G.expand X ∧
    (G.expand X ≠ [] →
      (∃ c, cleanRhs G (resolveUnit G X) = [Symbol.terminal c]) ∨
      2 ≤ (cleanRhs G (resolveUnit G X)).length) ∧
    (resolveUnit G X = X ∨
      Relation.TransGen
        (fun Y Z : G.NT ↦ Symbol.nonterminal Y ∈ G.rule Z) (resolveUnit G X) X) := by
  refine WellFounded.induction
    (C := fun A : G.NT ↦
      G.expand (resolveUnit G A) = G.expand A ∧
      (G.expand A ≠ [] →
        (∃ c, cleanRhs G (resolveUnit G A) = [Symbol.terminal c]) ∨
        2 ≤ (cleanRhs G (resolveUnit G A)).length) ∧
      (resolveUnit G A = A ∨
        Relation.TransGen
          (fun Y Z : G.NT ↦ Symbol.nonterminal Y ∈ G.rule Z) (resolveUnit G A) A))
    G.acyclic X ?_
  intro A ih
  cases h : cleanRhs G A with
  | nil =>
    have hres : resolveUnit G A = A := by
      unfold resolveUnit; rw [WellFounded.fix_eq]; dsimp only; simp [h]
    rw [hres]
    refine ⟨rfl, fun hne ↦ (cleanRhs_ne_nil_of_expand_ne_nil hne h).elim, Or.inl rfl⟩
  | cons s ss =>
    cases ss with
    | nil =>
      cases s with
      | terminal c =>
        have hres : resolveUnit G A = A := by
          unfold resolveUnit; rw [WellFounded.fix_eq]; dsimp only; simp [h]
        rw [hres]
        exact ⟨rfl, fun _ ↦ Or.inl ⟨c, h⟩, Or.inl rfl⟩
      | nonterminal Y =>
        have hres : resolveUnit G A = resolveUnit G Y := by
          conv_lhs => unfold resolveUnit; rw [WellFounded.fix_eq]
          dsimp only
          split
          · rename_i Y' h'
            rw [h] at h'
            injection h' with h1
            injection h1 with hYeq
            subst hYeq
            rfl
          · rename_i hne
            exact (hne Y h).elim
        rw [hres]
        have hmem : Symbol.nonterminal Y ∈ G.rule A :=
          cleanRhs_mem_rule (by rw [h]; exact List.mem_singleton_self _)
        have hY := ih Y hmem
        have hexp : G.expand A = G.expand Y := by
          rw [← expandSymbols_cleanRhs G A, h, SingleStringCFG.expandSymbols_cons_nonterminal,
            SingleStringCFG.expandSymbols_nil, List.append_nil]
        refine ⟨hY.1.trans hexp.symm, fun hne ↦ hY.2.1 (hexp ▸ hne), Or.inr ?_⟩
        rcases hY.2.2 with heq | htg
        · rw [heq]; exact Relation.TransGen.single hmem
        · exact Relation.TransGen.tail htg hmem
    | cons s₂ ss₂ =>
      have hres : resolveUnit G A = A := by
        unfold resolveUnit; rw [WellFounded.fix_eq]; dsimp only; simp [h]
      rw [hres]
      refine ⟨rfl, fun _ ↦ Or.inr (by rw [h]; simp), Or.inl rfl⟩

/-- Nonterminal type for the binarized SLP constructed from a single-string CFG `G`
(`main.tex:178`): either a suffix node `(X, k)` representing `(cleanRhs G X).drop k`, or a
dedicated leaf terminal node `(X, k)` for a terminal occurring inside a multi-symbol rule. -/
private abbrev BinarizedNT (G : SingleStringCFG α) :=
  Sum (Σ X : G.NT, Fin (cleanRhs G X).length) (Σ X : G.NT, Fin (cleanRhs G X).length)

/-- Map symbol `s = (cleanRhs G X)[k]` to its SLP nonterminal (resolving unit chains). -/
private noncomputable def symToBinarizedNT (G : SingleStringCFG α) (fallback : BinarizedNT G)
    (X : G.NT) (k : Fin (cleanRhs G X).length) : BinarizedNT G :=
  match (cleanRhs G X)[k.1]'k.2 with
  | .terminal _ => Sum.inr ⟨X, k⟩
  | .nonterminal Y =>
    let Z := resolveUnit G Y
    if hz : 0 < (cleanRhs G Z).length then Sum.inl ⟨Z, ⟨0, hz⟩⟩ else fallback

/-- Convert any single-string CFG `G` generating a nonempty string `T` into an equivalent SLP
(`main.tex:178`) with at most `2 * G.size` nonterminals and SLP size at most `4 * G.size`. -/
noncomputable def cfgToSLP (G : SingleStringCFG α) (hne : G.expand G.start ≠ []) : SLP α :=
  let Z0 := resolveUnit G G.start
  have hZ0_ne : G.expand Z0 ≠ [] := by
    rw [(resolveUnit_spec G G.start).1]; exact hne
  have hZ0_pos : 0 < (cleanRhs G Z0).length :=
    List.length_pos_of_ne_nil (cleanRhs_ne_nil_of_expand_ne_nil hZ0_ne)
  let c0 : α := (G.expand G.start).head hne
  let startNT : BinarizedNT G := Sum.inl ⟨Z0, ⟨0, hZ0_pos⟩⟩
  { NT := BinarizedNT G
    fintypeNT := inferInstance
    decEqNT := Classical.decEq _
    start := startNT
    rule := fun N ↦
      match N with
      | Sum.inr ⟨X, k⟩ =>
        match (cleanRhs G X)[k.1]'k.2 with
        | .terminal c => .term c
        | .nonterminal _ => .term c0
      | Sum.inl ⟨X, k⟩ =>
        if hk : k.1 + 1 < (cleanRhs G X).length then
          let leftNT := symToBinarizedNT G startNT X k
          let rightNT :=
            if hk2 : k.1 + 2 < (cleanRhs G X).length then
              Sum.inl ⟨X, ⟨k.1 + 1, hk⟩⟩
            else
              symToBinarizedNT G startNT X ⟨k.1 + 1, hk⟩
          .bin leftNT rightNT
        else
          match (cleanRhs G X)[k.1]'k.2 with
          | .terminal c => .term c
          | .nonterminal _ => .term c0
    acyclic := by
      -- Well-founded measure: (G.NT under TransGen, Bool false < true for inr < inl, suffix len)
      let rNT : G.NT → G.NT → Prop :=
        Relation.TransGen (fun Y X : G.NT ↦ Symbol.nonterminal Y ∈ G.rule X)
      have wfNT : WellFounded rNT := G.acyclic.transGen
      let rLex : (G.NT × ℕ) → (G.NT × ℕ) → Prop := Prod.Lex rNT (· < ·)
      have wfLex : WellFounded rLex := WellFounded.prod_lex wfNT wellFounded_lt
      let meas : BinarizedNT G → G.NT × ℕ := fun N ↦
        match N with
        | Sum.inr ⟨X, _⟩ => (X, 0)
        | Sum.inl ⟨X, k⟩ => (X, (cleanRhs G X).length - k.1)
      refine Subrelation.wf (r := InvImage rLex meas) ?_ (InvImage.wf meas wfLex)
      intro N₁ N₂ hdep
      change rLex (meas N₁) (meas N₂)
      cases N₂ with
      | inr p =>
        rcases p with ⟨X, k⟩
        dsimp only at hdep
        cases hsym : (cleanRhs G X)[k.1]'k.2 <;> simp only [hsym] at hdep
      | inl p =>
        rcases p with ⟨X, k⟩
        dsimp only at hdep
        by_cases hk : k.1 + 1 < (cleanRhs G X).length
        · simp only [hk, ↓reduceDIte] at hdep
          have hsym_lt : ∀ (idx : Fin (cleanRhs G X).length),
              rLex (meas (symToBinarizedNT G startNT X idx)) (X, (cleanRhs G X).length - k.1) := by
            intro idx
            unfold symToBinarizedNT
            cases hsym : (cleanRhs G X)[idx.1]'idx.2 with
            | terminal c =>
              dsimp only [meas]
              exact Prod.Lex.right _ (by omega)
            | nonterminal Y =>
              have hYmem_clean : Symbol.nonterminal Y ∈ cleanRhs G X := by
                rw [← hsym]; exact List.getElem_mem idx.2
              have hYmem : Symbol.nonterminal Y ∈ G.rule X := cleanRhs_mem_rule hYmem_clean
              have hYne : G.expand Y ≠ [] := cleanRhs_expand_ne_nil hYmem_clean
              have hZspec := resolveUnit_spec G Y
              have hZpos : 0 < (cleanRhs G (resolveUnit G Y)).length :=
                List.length_pos_of_ne_nil (cleanRhs_ne_nil_of_expand_ne_nil (hZspec.1.symm ▸ hYne))
              simp only [hZpos, ↓reduceDIte, meas]
              apply Prod.Lex.left
              rcases hZspec.2.2 with heq | htg
              · rw [heq]; exact Relation.TransGen.single hYmem
              · exact Relation.TransGen.tail htg hYmem
          rcases hdep with rfl | rfl
          · exact hsym_lt k
          · split_ifs with hk2
            · dsimp only [meas]
              exact Prod.Lex.right _ (by omega)
            · exact hsym_lt ⟨k.1 + 1, hk⟩
        · simp only [hk, ↓reduceDIte] at hdep
          cases hsym : (cleanRhs G X)[k.1]'k.2 <;> simp only [hsym] at hdep }

theorem cfgToSLP_expand (G : SingleStringCFG α) (hne : G.expand G.start ≠ []) :
    (cfgToSLP G hne).expand (cfgToSLP G hne).start = G.expand G.start := by
  classical
  set S := cfgToSLP G hne
  let Z0 := resolveUnit G G.start
  have hZ0_spec := resolveUnit_spec G G.start
  have hZ0_ne : G.expand Z0 ≠ [] := by rw [hZ0_spec.1]; exact hne
  have hZ0_pos : 0 < (cleanRhs G Z0).length :=
    List.length_pos_of_ne_nil (cleanRhs_ne_nil_of_expand_ne_nil hZ0_ne)
  -- Prove by well-founded induction on `G.acyclic.transGen` that for every non-unit `X` with
  -- `G.expand X ≠ []`, `S.expand (inl ⟨X, k⟩) = G.expandSymbols ((cleanRhs G X).drop k)`.
  have hmain : ∀ X : G.NT,
      (G.expand X ≠ [] →
        ((∃ c, cleanRhs G X = [Symbol.terminal c]) ∨ 2 ≤ (cleanRhs G X).length) →
        ∀ (k : Fin (cleanRhs G X).length),
          (k.1 = 0 ∨ k.1 + 1 < (cleanRhs G X).length) →
          S.expand (Sum.inl ⟨X, k⟩) = G.expandSymbols ((cleanRhs G X).drop k.1)) := by
    intro X
    refine WellFounded.induction
      (C := fun X : G.NT ↦
        G.expand X ≠ [] →
        ((∃ c, cleanRhs G X = [Symbol.terminal c]) ∨ 2 ≤ (cleanRhs G X).length) →
        ∀ (k : Fin (cleanRhs G X).length),
          (k.1 = 0 ∨ k.1 + 1 < (cleanRhs G X).length) →
          S.expand (Sum.inl ⟨X, k⟩) = G.expandSymbols ((cleanRhs G X).drop k.1))
      G.acyclic.transGen X ?_
    intro X ihX hXne hXform
    have hsym_exp : ∀ (idx : Fin (cleanRhs G X).length),
        S.expand (symToBinarizedNT G S.start X idx) =
          G.expandSymbols [(cleanRhs G X)[idx.1]'idx.2] := by
      intro idx
      unfold symToBinarizedNT
      cases hsym : (cleanRhs G X)[idx.1]'idx.2 with
      | terminal c =>
        have hrule : S.rule (Sum.inr ⟨X, idx⟩) = .term c := by
          simp only [S, cfgToSLP, hsym]
        rw [SLP.expand_term S hrule, SingleStringCFG.expandSymbols_cons_terminal,
          SingleStringCFG.expandSymbols_nil]
      | nonterminal Y =>
        have hYmem_clean : Symbol.nonterminal Y ∈ cleanRhs G X := by
          rw [← hsym]; exact List.getElem_mem idx.2
        have hYmem : Symbol.nonterminal Y ∈ G.rule X := cleanRhs_mem_rule hYmem_clean
        have hYne : G.expand Y ≠ [] := cleanRhs_expand_ne_nil hYmem_clean
        have hZspec := resolveUnit_spec G Y
        have hZne : G.expand (resolveUnit G Y) ≠ [] := by rw [hZspec.1]; exact hYne
        have hZpos : 0 < (cleanRhs G (resolveUnit G Y)).length :=
          List.length_pos_of_ne_nil (cleanRhs_ne_nil_of_expand_ne_nil hZne)
        have hZlt : Relation.TransGen (fun A B : G.NT ↦ Symbol.nonterminal A ∈ G.rule B)
            (resolveUnit G Y) X := by
          rcases hZspec.2.2 with heq | htg
          · rw [heq]; exact Relation.TransGen.single hYmem
          · exact Relation.TransGen.tail htg hYmem
        simp only [hZpos, ↓reduceDIte]
        rw [ihX (resolveUnit G Y) hZlt hZne (hZspec.2.1 hYne) ⟨0, hZpos⟩ (Or.inl rfl)]
        rw [List.drop_zero, expandSymbols_cleanRhs, hZspec.1,
          SingleStringCFG.expandSymbols_cons_nonterminal, SingleStringCFG.expandSymbols_nil,
          List.append_nil]
    -- Backward induction on (cleanRhs G X).length - k
    intro k hk_ok
    induction hrem : (cleanRhs G X).length - k.1 generalizing k with
    | zero => omega
    | succ d ihd =>
      by_cases hk : k.1 + 1 < (cleanRhs G X).length
      · have hrule : S.rule (Sum.inl ⟨X, k⟩) = .bin (symToBinarizedNT G S.start X k)
            (if hk2 : k.1 + 2 < (cleanRhs G X).length then Sum.inl ⟨X, ⟨k.1 + 1, hk⟩⟩
             else symToBinarizedNT G S.start X ⟨k.1 + 1, hk⟩) := by
          simp only [S, cfgToSLP, hk, ↓reduceDIte]
        rw [SLP.expand_bin S hrule, hsym_exp k]
        have hdrop_cons : (cleanRhs G X).drop k.1 =
            (cleanRhs G X)[k.1]'k.2 :: (cleanRhs G X).drop (k.1 + 1) :=
          List.drop_eq_getElem_cons k.2
        have hsplit_exp : G.expandSymbols ((cleanRhs G X).drop k.1) =
            G.expandSymbols [(cleanRhs G X)[k.1]'k.2] ++
              G.expandSymbols ((cleanRhs G X).drop (k.1 + 1)) := by
          rw [hdrop_cons]
          cases (cleanRhs G X)[k.1]'k.2 with
          | terminal c =>
            simp only [SingleStringCFG.expandSymbols_cons_terminal,
              SingleStringCFG.expandSymbols_nil, List.singleton_append]
          | nonterminal Y =>
            simp only [SingleStringCFG.expandSymbols_cons_nonterminal,
              SingleStringCFG.expandSymbols_nil, List.append_nil]
        rw [hsplit_exp]
        congr 1
        by_cases hk2 : k.1 + 2 < (cleanRhs G X).length
        · simp only [hk2, ↓reduceDIte]
          exact ihd ⟨k.1 + 1, hk⟩ (Or.inr hk2) (by dsimp only; omega)
        · simp only [hk2, ↓reduceDIte]
          rw [hsym_exp ⟨k.1 + 1, hk⟩]
          have hlast : (cleanRhs G X).drop (k.1 + 1) = [(cleanRhs G X)[k.1 + 1]'hk] := by
            rw [List.drop_eq_getElem_cons hk]
            have hnil : (cleanRhs G X).drop (k.1 + 1 + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hnil]
          rw [hlast]
      · -- k.1 + 1 = length, so k.1 = 0 and cleanRhs G X = [.terminal c]
        have hk0 : k.1 = 0 := by
          rcases hk_ok with h0 | hlt
          · exact h0
          · omega
        rcases hXform with ⟨c, hc⟩ | hge2
        · have hget : (cleanRhs G X)[k.1]'k.2 = .terminal c := by
            simp only [hk0, hc, List.getElem_cons_zero]
          have hrule : S.rule (Sum.inl ⟨X, k⟩) = .term c := by
            simp only [S, cfgToSLP, hk, ↓reduceDIte, hget]
          rw [SLP.expand_term S hrule, hk0, List.drop_zero, hc,
            SingleStringCFG.expandSymbols_cons_terminal, SingleStringCFG.expandSymbols_nil]
        · omega
  have h0 := hmain Z0 hZ0_ne (hZ0_spec.2.1 hne) ⟨0, hZ0_pos⟩ (Or.inl rfl)
  rw [List.drop_zero, expandSymbols_cleanRhs, hZ0_spec.1] at h0
  exact h0

theorem cfgToSLP_card_nt_le (G : SingleStringCFG α) (hne : G.expand G.start ≠ []) :
    Fintype.card (cfgToSLP G hne).NT ≤ 2 * G.size := by
  change Fintype.card (BinarizedNT G) ≤ 2 * G.size
  simp only [BinarizedNT, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [SingleStringCFG.size_eq_sum]
  have hsum : ∑ X : G.NT, (cleanRhs G X).length ≤ ∑ X : G.NT, (G.rule X).length :=
    Finset.sum_le_sum fun X _ ↦ cleanRhs_length_le G X
  omega

theorem cfgToSLP_size_le (G : SingleStringCFG α) (hne : G.expand G.start ≠ []) :
    (cfgToSLP G hne).size ≤ 4 * G.size := by
  have hcard := cfgToSLP_card_nt_le G hne
  exact le_trans (cfgToSLP G hne).size_le_two_mul_card (by omega)

end CFGToSLP

/-! ## Remarks: LZ-End Embedding and Unary String Bounds (`main.tex:346-355`) -/

/-- An LZ-End factorization (`main.tex:346`): each factor is either a single character or a suffix
of `F_0 ⋯ F_r` for some `r < i`. Every LZSE factorization is trivially an LZ-End factorization. -/
structure LZEndFactor (α : Type*) where
  /-- Either a single character or a copy ending at factor `r` of length `len`. -/
  data : Sum α (ℕ × ℕ)

/-- Every LZSE factorization `F` satisfies the LZ-End factor-end alignment property:
for every copy factor `F_i = F_l ⋯ F_r`, its source substring `F_l ⋯ F_r` ends at the exact
right boundary `posR(F_r)` of preceding factor `F_r` (`r < i`, `main.tex:346`). -/
theorem lzse_source_ends_at_factor_boundary (F : LZSEFactorization α) {i l r : ℕ}
    (hi : i < F.size) (hc : F.factors[i] = .copy l r) :
    r < i ∧ F.srcR i = F.posR r := by
  have hlr : l ≤ r ∧ r < i := by have := F.valid i hi; rwa [hc] at this
  exact ⟨hlr.2, F.srcR_copy hi hc⟩

/-- Upper bound on the length of any string generated by an LZSE factorization of size `z`:
`|F.expand| ≤ 2^(F.size - 1)` for `F.size ≥ 1` (`main.tex:353`). -/
theorem expand_length_le_two_pow (F : LZSEFactorization α) (hpos : 0 < F.size) :
    F.expand.length ≤ 2 ^ (F.size - 1) := by
  have hind : ∀ k, 1 ≤ k → k ≤ F.size → F.posL k ≤ 2 ^ (k - 1) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk_le
      cases k with
      | zero =>
        rw [F.posL_succ, F.posR_eq_posL_add, F.posL_zero, Nat.zero_add]
        have h0 : 0 < F.size := by omega
        cases hc : F.factors[0]'h0 with
        | char c => rw [F.factorLen_char h0 hc]; simp
        | copy l r =>
          have hlr : l ≤ r ∧ r < 0 := by have := F.valid 0 h0; rwa [hc] at this
          omega
      | succ k' =>
        have hprev := ih (by omega) (by omega)
        have hlt : k' + 1 < F.size := by omega
        have hfl_le : F.factorLen (k' + 1) ≤ F.posL (k' + 1) := by
          cases hc : F.factors[k' + 1]'hlt with
          | char c =>
            rw [F.factorLen_char hlt hc]
            have h1 : 0 < F.posL 1 := by
              rw [F.posL_succ, F.posR_eq_posL_add, F.posL_zero, Nat.zero_add]
              exact F.factorLen_pos (by omega)
            have h2 := F.posL_mono (show 1 ≤ k' + 1 by omega)
            omega
          | copy l r =>
            have hsrc := F.srcR_sub_srcL hlt hc
            omega
        rw [F.posL_succ, F.posR_eq_posL_add, show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega,
          Nat.pow_succ]
        omega
  rw [← F.posL_size]
  exact hind F.size hpos le_rfl

/-- Lower bound for unary strings (`main.tex:353-354`):
for `n ≥ 1`, `Nat.log 2 n + 1 ≤ minLZSESize (List.replicate n a)`. -/
theorem log_add_one_le_minLZSESize_replicate (a : α) {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n + 1 ≤ minLZSESize (List.replicate n a) := by
  rcases exists_minLZSESize (List.replicate n a) with ⟨F, hexp, hsz⟩
  have hFpos : 0 < F.size := by
    by_contra h0
    have hze : F.size = 0 := by omega
    have hlen : F.expand.length = 0 := by rw [← F.posL_size, hze, F.posL_zero]
    rw [hexp, List.length_replicate] at hlen
    omega
  have hle : n ≤ 2 ^ (F.size - 1) := by
    have := expand_length_le_two_pow F hFpos
    rwa [hexp, List.length_replicate] at this
  have hlog : Nat.log 2 n ≤ F.size - 1 := by
    by_contra hgt
    push Not at hgt
    have hpow := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have hlt : 2 ^ (F.size - 1) < 2 ^ Nat.log 2 n :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  omega

/-- Auxiliary doubling factorization of `a^(2^k)` using `k + 1` factors:
`F_0 = a`, `F_i = F_0 ⋯ F_{i-1}` for `1 ≤ i ≤ k` (`|F_i| = 2^(i-1)` so `|expand| = 2^k`). -/
private def doublingLZSEAux (a : α) : (k : ℕ) → { F : LZSEFactorization α // F.size = k + 1 }
  | 0 => ⟨LZSEFactorization.empty.push (.char a) trivial, by simp⟩
  | k + 1 =>
    let p := doublingLZSEAux a k
    ⟨p.1.push (.copy 0 k) ⟨Nat.zero_le k, by rw [p.2]; exact Nat.lt_succ_self k⟩, by
      simp [p.2]⟩

private def doublingLZSE (a : α) (k : ℕ) : LZSEFactorization α :=
  (doublingLZSEAux a k).1

private theorem doublingLZSE_size (a : α) (k : ℕ) : (doublingLZSE a k).size = k + 1 :=
  (doublingLZSEAux a k).2

private theorem doublingLZSE_expand (a : α) (k : ℕ) :
    (doublingLZSE a k).expand = List.replicate (2 ^ k) a := by
  induction k with
  | zero =>
    change (LZSEFactorization.empty.push (.char a) trivial).expand = [a]
    rw [LZSEFactorization.expand_push, LZSEFactorization.factorStr_push_last_char]
    simp
  | succ k ih =>
    have hvalid : 0 ≤ k ∧ k < (doublingLZSE a k).size := by
      rw [doublingLZSE_size]; omega
    have hstep : doublingLZSE a (k + 1) = (doublingLZSE a k).push (.copy 0 k) hvalid := rfl
    rw [hstep, LZSEFactorization.expand_push _ _ hvalid,
      LZSEFactorization.factorStr_push_last_copy _ hvalid]
    have hcr : (doublingLZSE a k).concatRange 0 k = (doublingLZSE a k).expand := by
      have hr : k < (doublingLZSE a k).size := by rw [doublingLZSE_size]; omega
      rw [(doublingLZSE a k).concatRange_eq_extract (Nat.zero_le k) hr,
        LZSEFactorization.posL_zero, List.drop_zero, Nat.sub_zero,
        ← LZSEFactorization.posL_succ, show k + 1 = (doublingLZSE a k).size from
          (doublingLZSE_size a k).symm,
        LZSEFactorization.posL_size, List.take_length]
    rw [hcr, ih, ← List.replicate_add, Nat.pow_succ, Nat.mul_two]

private theorem doublingLZSE_factorStr (a : α) (k : ℕ) :
    (doublingLZSE a k).factorStr 0 = [a] ∧
    ∀ j, 1 ≤ j → j ≤ k → (doublingLZSE a k).factorStr j = List.replicate (2 ^ (j - 1)) a := by
  induction k with
  | zero =>
    refine ⟨?_, fun j hj1 hj0 ↦ by omega⟩
    change (LZSEFactorization.empty.push (.char a) trivial).factorStr 0 = [a]
    simpa only [LZSEFactorization.size_empty] using
      LZSEFactorization.factorStr_push_last_char LZSEFactorization.empty a
  | succ k ih =>
    have hvalid : 0 ≤ k ∧ k < (doublingLZSE a k).size := by rw [doublingLZSE_size]; omega
    have hstep : doublingLZSE a (k + 1) = (doublingLZSE a k).push (.copy 0 k) hvalid := rfl
    refine ⟨?_, ?_⟩
    · rw [hstep, LZSEFactorization.factorStr_push_lt _ _ hvalid (by rw [doublingLZSE_size]; omega)]
      exact ih.1
    · intro j hj1 hjk
      rw [hstep]
      by_cases hlt : j ≤ k
      · rw [LZSEFactorization.factorStr_push_lt _ _ hvalid (by rw [doublingLZSE_size]; omega)]
        exact ih.2 j hj1 hlt
      · have heq : j = k + 1 := by omega
        subst heq
        have hsz : (doublingLZSE a k).size = k + 1 := doublingLZSE_size a k
        rw [← hsz, LZSEFactorization.factorStr_push_last_copy _ hvalid]
        have hcr : (doublingLZSE a k).concatRange 0 k = (doublingLZSE a k).expand := by
          rw [(doublingLZSE a k).concatRange_eq_extract (Nat.zero_le k) (by omega),
            LZSEFactorization.posL_zero, List.drop_zero, Nat.sub_zero,
            ← LZSEFactorization.posL_succ, ← hsz, LZSEFactorization.posL_size, List.take_length]
        rw [hcr, doublingLZSE_expand, hsz, Nat.add_sub_cancel]

/-- Append binary-decomposition copy factors from `doublingLZSE a k` to build any `a^n`
(`n ≥ 1`, `main.tex:353`): proves `minLZSESize (List.replicate n a) ≤ 2 * Nat.log 2 n + 2`. -/
theorem minLZSESize_replicate_le (a : α) {n : ℕ} (hn : 1 ≤ n) :
    minLZSESize (List.replicate n a) ≤ 2 * Nat.log 2 n + 2 := by
  let k := Nat.log 2 n
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
  set r := n - 2 ^ k
  have hr_lt : r < 2 ^ k := by rw [Nat.pow_succ] at hk_lt; omega
  -- Helper: append ≤ j copy factors from {0, ..., j} of doublingLZSE a k to produce a^m for m < 2^j
  have hbuild : ∀ j ≤ k, ∀ m < 2 ^ j, ∀ F : LZSEFactorization α,
      k + 1 ≤ F.size →
      F.factorStr 0 = [a] →
      (∀ i, 1 ≤ i → i ≤ k → F.factorStr i = List.replicate (2 ^ (i - 1)) a) →
      ∃ F' : LZSEFactorization α,
        F'.expand = F.expand ++ List.replicate m a ∧ F'.size ≤ F.size + j := by
    intro j
    induction j with
    | zero =>
      intro _ m hm F _ _ _
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0
      exact ⟨F, by simp, le_rfl⟩
    | succ j ihj =>
      intro hjk m hm F hFsz hF0 hFi
      by_cases hlt : m < 2 ^ j
      · rcases ihj (by omega) m hlt F hFsz hF0 hFi with ⟨F', hexp', hsz'⟩
        exact ⟨F', hexp', by omega⟩
      · have hm_sub : m - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at hm; omega
        have hvalid : j + 1 ≤ j + 1 ∧ j + 1 < F.size := ⟨le_rfl, by omega⟩
        --Wait: F.factorStr (j + 1) has length 2^j! (for j + 1 ≤ k)
        set F1 := F.push (.copy (j + 1) (j + 1)) hvalid
        have hF1_exp : F1.expand = F.expand ++ List.replicate (2 ^ j) a := by
          rw [F.expand_push _ hvalid, F.factorStr_push_last_copy hvalid, F.concatRange_self,
            hFi (j + 1) (by omega) hjk, Nat.add_sub_cancel]
        have hF1_0 : F1.factorStr 0 = [a] := by
          rw [F.factorStr_push_lt _ hvalid (by omega)]; exact hF0
        have hF1_i : ∀ i, 1 ≤ i → i ≤ k → F1.factorStr i = List.replicate (2 ^ (i - 1)) a := by
          intro i hi1 hik
          rw [F.factorStr_push_lt _ hvalid (by omega)]
          exact hFi i hi1 hik
        rcases ihj (by omega) (m - 2 ^ j) hm_sub F1 (by simp [F1]; omega) hF1_0 hF1_i with
          ⟨F', hexp', hsz'⟩
        refine ⟨F', ?_, ?_⟩
        · rw [hexp', hF1_exp, List.append_assoc, ← List.replicate_add,
            show 2 ^ j + (m - 2 ^ j) = m by omega]
        · simp only [F1, LZSEFactorization.size_push] at hsz'
          omega
  rcases hbuild k le_rfl r hr_lt (doublingLZSE a k) (by rw [doublingLZSE_size])
      (doublingLZSE_factorStr a k).1 (doublingLZSE_factorStr a k).2 with ⟨F', hexp', hsz'⟩
  have hexp_n : F'.expand = List.replicate n a := by
    rw [hexp', doublingLZSE_expand, ← List.replicate_add, show 2 ^ k + r = n by omega]
  calc minLZSESize (List.replicate n a)
      ≤ F'.size := minLZSESize_le F' hexp_n
    _ ≤ (doublingLZSE a k).size + k := hsz'
    _ = 2 * k + 1 := by rw [doublingLZSE_size]; omega
    _ ≤ 2 * k + 2 := by omega

end

end Papers.arxiv_2506_20107
