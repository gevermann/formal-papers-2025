module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.SymReconstruct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Equivalence of Range Queries and Non-Commutative Co-Sparse Operators (Theorem 4.9)

This module proves both directions of **Theorem 4.9** of Kulikov–Mikhailin–Mokhov–Podolskii
(*Complexity of Linear Operators*, Theory of Computing, Vol. 21, Article 9, 2025,
`doi:10.4086/toc.2025.v021a009`):

- **Direction 1** (`unshiftSymCircuit`, `theorem_4_9_range_of_matrix`): any binary circuit of size
  `s` computing the packed `m × (n + 2)` matrix `packRangesMatrix qs` (with exact two zeroes per
  row) modulo an idempotent strongly non-commutative congruence `c` yields a binary circuit of size
  `≤ s` computing `qs` modulo `symCon n` (`X_sym`).
- **Direction 2** (`allRowRangesList`, `theorem_4_9_matrix_of_range`): any binary circuit of size
  `s` computing the `≤ z + m` maximal row ranges of a `0/1`-matrix `A` modulo `symCon n` yields a
  binary circuit of size `≤ s + z` computing `A x` modulo any idempotent congruence `c`.
- **Theorem 4.9** (`theorem_4_9`): combines both directions cleanly.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

private def unshiftIdx {n : ℕ} (hn : 0 < n) (j : Fin (n + 2)) : Fin n :=
  if h : 1 ≤ j.val ∧ j.val ≤ n then ⟨j.val - 1, by omega⟩ else ⟨0, hn⟩

private def unshiftWire {n k : ℕ} (hn : 0 < n) : Wire (n + 2) k → Wire n k
  | .input j => .input (unshiftIdx hn j)
  | .gate g => .gate g

private def unshiftProg {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ}, Program semigroupBinarySig (n + 2) k → Program semigroupBinarySig n k
  | _, .empty => .empty
  | _, .gate p ⟨.mul, wires⟩ => .gate (unshiftProg hn p) ⟨.mul, fun a ↦ unshiftWire hn (wires a)⟩

private theorem unshiftProg_wordVars {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ} (p : Program semigroupBinarySig (n + 2) k) (w : Wire (n + 2) k),
      wordVars (progWireWord (unshiftProg hn p) (unshiftWire hn w)) =
        (wordVars (progWireWord p w)).image (unshiftIdx hn)
  | _, .empty, .input j => by simp [unshiftProg, unshiftWire, progWireWord_input, wordVars_of]
  | _, .empty, .gate g => g.elim0
  | s + 1, .gate p ⟨.mul, wires⟩, .input j => by
    simp [unshiftProg, unshiftWire, progWireWord_input, wordVars_of]
  | s + 1, .gate p ⟨.mul, wires⟩, .gate g => by
    refine Fin.lastCases ?_ ?_ g
    · dsimp only [unshiftProg]
      change wordVars (progWireWord ((unshiftProg hn p).gate _) (.gate (Fin.last s))) = _
      rw [progWireWord_gate_last, progWireWord_gate_last, wordVars_mul, wordVars_mul,
        Finset.image_union, unshiftProg_wordVars hn p (wires 0),
        unshiftProg_wordVars hn p (wires 1)]
    · intro g'
      dsimp only [unshiftProg, unshiftWire]
      change wordVars (progWireWord ((unshiftProg hn p).gate _) (Wire.gate g').castSucc) =
        (wordVars (progWireWord (p.gate _) (Wire.gate g').castSucc)).image (unshiftIdx hn)
      rw [progWireWord_gate_castSucc, progWireWord_gate_castSucc]
      exact unshiftProg_wordVars hn p (.gate g')

/-- Drop the two dummy boundary columns `0` and `n + 1` from any binary circuit computing shifted
ranges `shiftRange ∘ qs` modulo `symCon (n + 2)` to obtain a circuit of the same size computing
`qs` directly on `Fin n` modulo `symCon n`. -/
theorem unshiftSymCircuit {m n : ℕ} (qs : Fin m → Range n)
    (circ : BinSemigroupCircuit (n + 2) m)
    (hcirc : ComputesRangesMod circ (symCon (n + 2)) (fun i ↦ shiftRange (qs i))) :
    ∃ circ' : BinSemigroupCircuit n m,
      circ'.size ≤ circ.size ∧
      ComputesRangesMod circ' (symCon n) qs := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{ size := 0, program := .empty, outputs := fun i ↦ ((qs i).left).elim0 },
      Nat.zero_le _, fun i ↦ ((qs i).left).elim0⟩
  · refine ⟨{ size := circ.size, program := unshiftProg hn circ.program,
              outputs := fun i ↦ unshiftWire hn (circ.outputs i) }, le_refl _, fun i ↦ ?_⟩
    rw [eval_eq_progWireWord, symCon_iff, unshiftProg_wordVars hn circ.program (circ.outputs i)]
    have hi : wordVars (progWireWord circ.program (circ.outputs i)) =
        rangeSet (shiftRange (qs i)) := by
      have h1 := hcirc i
      rw [eval_eq_progWireWord, symCon_iff, wordVars_range_word] at h1
      exact h1
    rw [hi, wordVars_range_word]
    have hL : (shiftRange (qs i)).left.val = (qs i).left.val + 1 := shiftRange_left_val (qs i)
    have hR : (shiftRange (qs i)).right.val = (qs i).right.val + 1 := shiftRange_right_val (qs i)
    ext j
    simp only [Finset.mem_image, mem_rangeSet]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have h1 : (qs i).left.val + 1 ≤ x.val := hL ▸ hx1
      have h2 : x.val ≤ (qs i).right.val + 1 := hR ▸ hx2
      have h3 : (qs i).right.val < n := (qs i).right.isLt
      have hcond : 1 ≤ x.val ∧ x.val ≤ n := by omega
      have hu : (unshiftIdx hn x).val = x.val - 1 := by
        simp only [unshiftIdx, hcond, and_self, ↓reduceDIte]
      change (qs i).left.val ≤ (unshiftIdx hn x).val ∧ (unshiftIdx hn x).val ≤ (qs i).right.val
      omega
    · rintro ⟨hj1, hj2⟩
      refine ⟨⟨j.val + 1, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · change (shiftRange (qs i)).left.val ≤ j.val + 1
        have : (qs i).left.val ≤ j.val := hj1; omega
      · change j.val + 1 ≤ (shiftRange (qs i)).right.val
        have : j.val ≤ (qs i).right.val := hj2; omega
      · have hcond : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n := by omega
        apply Fin.ext
        have hu : (unshiftIdx hn ⟨j.val + 1, by omega⟩).val = j.val + 1 - 1 := by
          simp only [unshiftIdx, hcond, and_self, ↓reduceDIte]
        omega

/-- **Theorem 4.9 (Direction 1 — Co-sparse linear operator over `X` → Range queries over `X_sym`)**:
Any binary circuit of size `s` computing `packRangesMatrix qs` (which has exact two zeroes per row)
modulo an idempotent strongly non-commutative `c` on `Fin (n + 2)` yields a binary circuit of size
`≤ s` computing `qs` modulo `symCon n`. -/
theorem theorem_4_9_range_of_matrix {m n : ℕ} {c : Con (FreeSemigroup (Fin (n + 2)))}
    (hc : IsStronglyNonCommutative c) (hidem : IsIdempotentCon c)
    (qs : Fin m → Range n) (circ : BinSemigroupCircuit (n + 2) m)
    (hcirc : ComputesMatrixMod circ c (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs)) :
    ∃ rc : BinSemigroupCircuit n m,
      rc.size ≤ circ.size ∧
      ComputesRangesMod rc (symCon n) qs := by
  obtain ⟨rc1, hsz1, _, hcomp1⟩ := lemma_4_11 hc hidem qs circ hcirc
  have hcomp_sym : ComputesRangesMod rc1 (symCon (n + 2)) (fun i ↦ shiftRange (qs i)) :=
    fun i ↦ le_symCon_of_stronglyNonCommutative hc (hcomp1 i)
  obtain ⟨rc2, hsz2, hcomp2⟩ := unshiftSymCircuit qs rc1 hcomp_sym
  exact ⟨rc2, hsz2.trans hsz1, hcomp2⟩

/-- Combine a nonempty list of wires in a binary program `p` from left to right using `l.length - 1`
binary gates. -/
private theorem foldWiresProg_exists {n : ℕ} :
    ∀ (ws_len : ℕ) {s : ℕ} (p : Program semigroupBinarySig n s) (ws : List (Wire n s)),
      ws.length = ws_len → (hne : ws ≠ []) →
      ∃ (s' : ℕ) (p' : Program semigroupBinarySig n s') (wOut : Wire n s')
        (emb : Wire n s → Wire n s'),
        s' = s + (ws.length - 1) ∧
        (∀ u : Wire n s, progWireWord p' (emb u) = progWireWord p u) ∧
        progWireWord p' wOut = listProd (ws.map (progWireWord p)) (by simpa using hne) := by
  intro ws_len
  induction ws_len with
  | zero =>
    intro s p ws hlen hne
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro s p ws hlen hne
    cases ws with
    | nil => exact absurd rfl hne
    | cons w₁ t =>
      cases t with
      | nil =>
        refine ⟨s, p, w₁, id, by simp, fun _ ↦ rfl, ?_⟩
        simp [listProd_singleton]
      | cons w₂ t' =>
        let newWires : Fin 2 → Wire n s := fun i ↦ if i.val = 0 then w₁ else w₂
        let newLine : Line semigroupBinarySig n s := ⟨.mul, newWires⟩
        let p₁ := p.gate newLine
        let ws₁ : List (Wire n (s + 1)) := (.gate (Fin.last s)) :: t'.map Wire.castSucc
        have hlen₁ : ws₁.length = k := by simp [ws₁] at hlen ⊢; omega
        obtain ⟨s', p', wOut, emb, hsz, hemb, hprod⟩ := ih p₁ ws₁ hlen₁ (List.cons_ne_nil _ _)
        refine ⟨s', p', wOut, fun u ↦ emb u.castSucc, ?_, fun u ↦ ?_, ?_⟩
        · simp [ws₁] at hsz ⊢; omega
        · rw [hemb u.castSucc, progWireWord_gate_castSucc]
        · rw [hprod]
          have hlast : progWireWord p₁ (.gate (Fin.last s)) =
              progWireWord p w₁ * progWireWord p w₂ :=
            progWireWord_gate_last p newWires
          have hmap : (t'.map Wire.castSucc).map (progWireWord p₁) = t'.map (progWireWord p) := by
            rw [List.map_map]
            refine List.map_congr_left fun u _ ↦ progWireWord_gate_castSucc p newLine u
          cases t' with
          | nil =>
            simp [ws₁, listProd_singleton, listProd_cons_cons, hlast]
          | cons w₃ t'' =>
            dsimp only [ws₁]
            simp only [List.map_cons] at hmap ⊢
            rw [listProd_cons_cons, listProd_cons_cons, listProd_cons_cons, hlast, mul_assoc]
            congr 1
            have hcons_eq :
                progWireWord p₁ w₃.castSucc :: (t''.map Wire.castSucc).map (progWireWord p₁) =
                progWireWord p w₃ :: t''.map (progWireWord p) := by
              simpa [List.map_cons] using hmap
            have : ∀ (l₁ l₂ : List (FreeSemigroup (Fin n))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
                l₁ = l₂ → listProd l₁ h₁ = listProd l₂ h₂ := by
              rintro _ _ _ _ rfl; rfl
            exact congrArg (progWireWord p w₂ * ·) (this _ _ _ _ hcons_eq)

/-- List of all maximal contiguous ranges across all rows of `A`. -/
def allRowRangesList {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : List (Range n) :=
  (List.finRange m).flatMap (rowRanges A)

theorem length_allRowRangesList_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    (allRowRangesList A).length ≤ zeroCount A + m := by
  rw [allRowRangesList, List.length_flatMap, zeroCount_eq_sum_rowZeroCount]
  have hsum : ((List.finRange m).map fun i ↦ (rowRanges A i).length).sum =
      ∑ i : Fin m, (rowRanges A i).length := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  calc
    ∑ i : Fin m, (rowRanges A i).length ≤ ∑ i : Fin m, (rowZeroCount A i + 1) :=
      Finset.sum_le_sum fun i _ ↦ length_rowRanges_le A i
    _ = (∑ i : Fin m, rowZeroCount A i) + m := by simp [Finset.sum_add_distrib]

/-- **Theorem 4.9 (Direction 2 — Range queries over `X_sym` → Co-sparse linear operator over `X`)**:
Given any `m × n` `0/1`-matrix `A` with nonempty rows, let `qs` enumerate its
`r ≤ zeroCount A + m` maximal row ranges (`allRowRangesList A`). Any binary circuit of size `s`
computing `qs` modulo `symCon n` yields a binary circuit of size `≤ s + zeroCount A` computing
`A x` modulo any idempotent congruence `c`. -/
theorem theorem_4_9_matrix_of_range {m n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hidem : IsIdempotentCon c) (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n (allRowRangesList A).length)
    (hcirc : ComputesRangesMod circ (symCon n) fun k ↦ (allRowRangesList A)[k.val]'k.isLt) :
    ∃ circ' : BinSemigroupCircuit n m,
      circ'.size ≤ circ.size + zeroCount A ∧
      ComputesMatrixMod circ' c A hA := by
  obtain ⟨rc, hsz_rc, _, hcomp_rc⟩ := lemma_4_17 hidem _ circ hcirc
  have hwire_of_mem : ∀ (i : Fin m) (q : Range n), q ∈ rowRanges A i →
      ∃ u : Wire n rc.size, c (progWireWord rc.program u) q.word := by
    intro i q hq
    have hmem : q ∈ allRowRangesList A :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hq⟩
    obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hmem
    refine ⟨rc.outputs ⟨idx, hlt⟩, ?_⟩
    have h1 := hcomp_rc ⟨idx, hlt⟩
    rw [eval_eq_progWireWord] at h1
    dsimp only at h1
    rwa [hget] at h1
  have hrow_wires : ∀ i : Fin m, ∃ (ws : List (Wire n rc.size)) (hws : ws ≠ []),
      ws.length = (rowRanges A i).length ∧
      c (listProd (ws.map (progWireWord rc.program)) (by simpa using hws))
        (rowWord A i (hA i)) := by
    intro i
    have hne_rr : rowRanges A i ≠ [] := by
      intro h0
      have hflat := rowRanges_flatMap_toList A i
      rw [h0, List.flatMap_nil] at hflat
      exact rowTrueList_ne_nil (hA i) hflat.symm
    have haux : ∀ (l : List (Range n)) (hl : l ≠ []), (∀ q ∈ l, q ∈ rowRanges A i) →
        ∃ (ws : List (Wire n rc.size)) (hws : ws ≠ []),
          ws.length = l.length ∧
          c (listProd (ws.map (progWireWord rc.program)) (by simpa using hws))
            (listProd (l.map Range.word) (by simpa using hl)) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons q t ih =>
        intro _ hmem
        obtain ⟨u, hu⟩ := hwire_of_mem i q (hmem q List.mem_cons_self)
        cases t with
        | nil =>
          exact ⟨[u], List.cons_ne_nil _ _, rfl, by simpa [listProd_singleton] using hu⟩
        | cons q₂ t' =>
          obtain ⟨ws, hws, hlen, hcon⟩ := ih (List.cons_ne_nil _ _)
            (fun r hr ↦ hmem r (List.mem_cons_of_mem q hr))
          refine ⟨u :: ws, List.cons_ne_nil _ _, by simp [hlen], ?_⟩
          cases hws_eq : ws with
          | nil => exact absurd hws_eq hws
          | cons u₂ ws' =>
            have hcon' :
                c (listProd (progWireWord rc.program u₂ :: ws'.map (progWireWord rc.program))
                    (List.cons_ne_nil _ _))
                  (listProd (q₂.word :: t'.map Range.word) (List.cons_ne_nil _ _)) := by
              subst hws_eq; exact hcon
            simp only [List.map_cons, listProd_cons_cons]
            exact c.mul hu hcon'
    obtain ⟨ws, hws, hlen, hcon⟩ := haux (rowRanges A i) hne_rr (fun _ h ↦ h)
    refine ⟨ws, hws, hlen, ?_⟩
    have hprod_eq : listProd ((rowRanges A i).map Range.word) (by simpa using hne_rr) =
        rowWord A i (hA i) := by
      apply wordList_injective
      rw [rowWord_eq, wordList_freeSemigroupOfList, ← rowRanges_flatMap_toList A i]
      have hwl : ∀ (l : List (Range n)) (hl : l ≠ []),
          wordList (listProd (l.map Range.word) (by simpa using hl)) = l.flatMap Range.toList := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons q t ih =>
          intro _
          cases t with
          | nil =>
            simp [listProd_singleton, Range.word_eq, wordList_freeSemigroupOfList]
          | cons q₂ t' =>
            simp only [List.map_cons, listProd_cons_cons, wordList_mul, List.flatMap_cons]
            have hih := ih (List.cons_ne_nil _ _)
            simp only [List.map_cons, List.flatMap_cons] at hih
            rw [Range.word_eq, wordList_freeSemigroupOfList, hih]
      exact hwl (rowRanges A i) hne_rr
    rwa [← hprod_eq]
  have hbuild : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (s' : ℕ) (p' : Program semigroupBinarySig n s') (outs : Fin k → Wire n s')
        (emb : Wire n rc.size → Wire n s'),
        s' ≤ rc.size + ∑ i : Fin k, ((rowRanges A ⟨i.val, by omega⟩).length - 1) ∧
        (∀ u : Wire n rc.size, progWireWord p' (emb u) = progWireWord rc.program u) ∧
        ∀ i : Fin k, c (progWireWord p' (outs i)) (rowWord A ⟨i.val, by omega⟩ (hA _)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨rc.size, rc.program, Fin.elim0, id, by simp, fun _ ↦ rfl, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨s', p', outs, emb, hsz', hemb', hout'⟩ := ih (by omega)
      let rowIdx : Fin m := ⟨k, hk⟩
      obtain ⟨ws, hws_ne, hws_len, hws_con⟩ := hrow_wires rowIdx
      let ws' := ws.map emb
      have hws'_ne : ws' ≠ [] := by simpa [ws'] using hws_ne
      obtain ⟨sF, pF, wOutF, embF, hf_sz, hf_emb, hf_prod⟩ :=
        foldWiresProg_exists ws'.length p' ws' rfl hws'_ne
      refine ⟨sF, pF, Fin.snoc (fun i : Fin k ↦ embF (outs i)) wOutF,
        fun u ↦ embF (emb u), ?_, fun u ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [ws', rowIdx] at hf_sz hws_len
        rw [hf_sz, List.length_map, hws_len, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        omega
      · rw [hf_emb (emb u), hemb' u]
      · refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last, Fin.val_last]
          rw [hf_prod]
          have hmap : ws'.map (progWireWord p') = ws.map (progWireWord rc.program) := by
            dsimp only [ws']
            rw [List.map_map]
            exact List.map_congr_left fun u _ ↦ hemb' u
          have heq_p : listProd (ws'.map (progWireWord p')) (by simpa using hws'_ne) =
              listProd (ws.map (progWireWord rc.program)) (by simpa using hws_ne) := by
            have : ∀ (l₁ l₂ : List (FreeSemigroup (Fin n))) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
                l₁ = l₂ → listProd l₁ h₁ = listProd l₂ h₂ := by
              rintro _ _ _ _ rfl; rfl
            exact this _ _ _ _ hmap
          rw [heq_p]
          exact hws_con
        · intro i'
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          rw [hf_emb (outs i')]
          exact hout' i'
  obtain ⟨s', p', outs, _, hsz', _, hout'⟩ := hbuild m (le_refl m)
  refine ⟨{ size := s', program := p', outputs := outs }, ?_, fun i ↦ hout' i⟩
  have hsum_le : ∑ i : Fin m, ((rowRanges A i).length - 1) ≤ zeroCount A := by
    rw [zeroCount_eq_sum_rowZeroCount]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := length_rowRanges_le A i
    omega
  calc
    s' ≤ rc.size + ∑ i : Fin m, ((rowRanges A i).length - 1) := hsz'
    _ ≤ circ.size + zeroCount A := Nat.add_le_add hsz_rc hsum_le

/-- **Theorem 4.9**: Complete bidirectional equivalence between commutative range queries over
`X_sym` (`symCon`) and non-commutative co-sparse linear operators over any idempotent strongly
non-commutative semigroup `X` (presented by `c`):
1. Every family of `m` range queries on `Fin n` reduces (preserving exact circuit size) to the
   packed `m × (n + 2)` matrix `packRangesMatrix qs` with exact two zeroes per row modulo `c`.
2. Every `m × n` `0/1`-matrix `A` with nonempty rows and `z = zeroCount A` zeroes reduces (with at
   most `z` extra binary gates) to computing its `r ≤ z + m` maximal row ranges modulo
   `symCon n`. -/
theorem theorem_4_9 :
    (∀ {m n : ℕ} {c : Con (FreeSemigroup (Fin (n + 2)))},
      IsStronglyNonCommutative c → IsIdempotentCon c →
      ∀ (qs : Fin m → Range n) (circ : BinSemigroupCircuit (n + 2) m),
        ComputesMatrixMod circ c (packRangesMatrix qs) (packRangesMatrix_hasNonemptyRows qs) →
        ∃ rc : BinSemigroupCircuit n m,
          rc.size ≤ circ.size ∧ ComputesRangesMod rc (symCon n) qs) ∧
    (∀ {m n : ℕ} {c : Con (FreeSemigroup (Fin n))},
      IsIdempotentCon c →
      ∀ (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
        (circ : BinSemigroupCircuit n (allRowRangesList A).length),
        ComputesRangesMod circ (symCon n) (fun k ↦ (allRowRangesList A)[k.val]'k.isLt) →
        ∃ circ' : BinSemigroupCircuit n m,
          circ'.size ≤ circ.size + zeroCount A ∧ ComputesMatrixMod circ' c A hA) :=
  ⟨fun hc hidem qs circ hcirc ↦ theorem_4_9_range_of_matrix hc hidem qs circ hcirc,
   fun hidem A hA circ hcirc ↦ theorem_4_9_matrix_of_range hidem A hA circ hcirc⟩

end Papers.toc_v021a009
