module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe A. Louza, Arnaud Lefebvre, "In-Place
   BWT and Lyndon Array Construction in Constant Space", arXiv:2512.20869,
   https://arxiv.org/abs/2512.20869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2512_20869.InPlaceBWTLa

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Word-RAM Constant-Extra-Space Realization of In-Place BWT and Lyndon Array Construction

Implements the Appendix A algorithm (`bwt_lyndon_inplace`, `main.tex:554-597`) of Felipe A. Louza
and Arnaud Lefebvre, *"In-Place BWT and Lyndon Array Construction in Constant Space"*
(`arXiv:2512.20869`), as a uniform 16-register `Basis.standard` Word-RAM program
(`Cslib.WordRAM.Code .standard 16`) over arbitrary word-sized symbols (with `0` representing the
smallest end marker `$`, and positive integers representing symbols in `Σ`, with no alphabet-size
parameter `σ`).

## Memory layout and complexity bounds

* **Input (`State.init T`):** `T.length = n` at address `0`, and `T[0 .. n - 1]` at addresses
  `1 .. n`.
* **In-place BWT and output LA:** `bwtLyndonCode` overwrites `[1 .. n]` **in place** with
  `bwtLast T` (so `outputList y.mem 0 = bwtLast T`), writes the output header `n` at address
  `n + 1`, and writes `lyndonArray T` to `[n + 2 .. 2 * n + 1]` (so
  `outputList y.mem (n + 1) = lyndonArray T`), returning `Reg.out = n + 1`.
* **Constant extra space (`O(1)` words):** every memory cell outside `[0 .. 2 * n + 1]` is
  untouched (`∀ a, 2 * n + 1 < a → y.mem a = (Data.init T).mem a`), using zero auxiliary heap
  words beyond the input text `T` and output array `LA` and only `16` machine registers.
* **Quadratic time (`O(n²)`):** `bwtLyndonCode` executes within `80 * n ^ 2` instructions
  (`80 * n ^ 2 + 1` including the final halt in `bwtLyndonProgram`) whenever `Fits w (2 * n + 2)`
  and `InputFits w T`.

## Main definitions

* `Papers.arxiv_2512_20869.natToWithBot`: order isomorphism `ℕ ≃o WithBot ℕ` (`0 ↔ ⊥`,
  `k + 1 ↔ some k`).
* `Papers.arxiv_2512_20869.IsNatSentineled`: sentineled word over `ℕ` (`0` at last index, `> 0`
  earlier, length `≥ 2`).
* `Papers.arxiv_2512_20869.bwtLyndonCode`, `bwtLyndonProgram`: 16-register `Basis.standard`
  Word-RAM realization of `bwt_lyndon_inplace`.

## Main results

* `Papers.arxiv_2512_20869.bwtLyndonCode_exec`: proves in-place BWT overwrite, Lyndon array
  output, zero extra memory beyond `[0 .. 2 * n + 1]`, and `≤ 80 * n ^ 2` Word-RAM instructions.
* `Papers.arxiv_2512_20869.bwtLyndonProgram_computesListInTime`: end-to-end halting execution
  certificate (`Cslib.WordRAM.ExecutesList`) returning `lyndonArray T` while overwriting the input
  buffer in place with `bwtLast T`.
-/

public section

namespace Papers.arxiv_2512_20869

open Cslib.WordRAM

/-! ## Order isomorphism `ℕ ≃o WithBot ℕ` and sentineled `ℕ`-words -/

/-- Order isomorphism `ℕ ≃o WithBot ℕ` identifying `0` with the sentinel `⊥` (`$`) and `k + 1`
with the alphabet symbol `WithBot.some k`. -/
@[expose] def natToWithBot : ℕ ≃o WithBot ℕ where
  toFun
    | 0 => ⊥
    | k + 1 => WithBot.some k
  invFun
    | ⊥ => 0
    | (k : ℕ) => k + 1
  left_inv n := by cases n <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp

/-- A word `T : List ℕ` is sentineled (`IsNatSentineled T`) when `0` is its unique smallest end
marker at the final position and `T.length ≥ 2`, i.e. `T.map natToWithBot` satisfies
`IsSentineled`. -/
def IsNatSentineled (T : List ℕ) : Prop :=
  IsSentineled (T.map natToWithBot)

/-- Characterization of `IsNatSentineled T` in terms of length `≥ 2`, positive non-final entries,
and a `0` sentinel at index `T.length - 1`. -/
theorem isNatSentineled_iff {T : List ℕ} :
    IsNatSentineled T ↔
      2 ≤ T.length ∧ (∀ i (hi : i < T.length - 1), 0 < T[i]) ∧
        ∀ hpos : 0 < T.length, T[T.length - 1] = 0 := by
  constructor
  · intro h
    have h2 : 2 ≤ T.length := by simpa using h.two_le_length
    refine ⟨h2, fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · have hne := h.ne_bot_of_lt i (by simpa using hi)
      simp only [List.getElem_map] at hne
      cases hx : T[i] with
      | zero => exact absurd (by simp [hx, natToWithBot]) hne
      | succ _ => exact Nat.zero_lt_succ _
    · have hlast := h.getLast_eq_bot
      simp only [List.length_map, List.getElem_map] at hlast
      cases hx : T[T.length - 1] with
      | zero => rfl
      | succ k =>
        rw [hx] at hlast
        exact absurd hlast (by simp [natToWithBot])
  · rintro ⟨h2, hpos, hlast⟩
    refine ⟨⟨by simp; omega, fun i hi ↦ ?_, ?_⟩, by simpa using h2⟩
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hgt := hpos i hi
      cases hx : T[i] with
      | zero => omega
      | succ k => simp [natToWithBot]
    · simp only [List.length_map, List.getElem_map, hlast (by omega)]
      rfl

private theorem list_map_orderIso_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (u v : List α) : u.map e < v.map e ↔ u < v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ =>
      simp only [List.map_nil, List.map_cons]
      exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.nil⟩
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      exact ⟨nofun, nofun⟩
    | cons b v =>
      simp only [List.map_cons]
      change List.Lex (· < ·) (e a :: u.map e) (e b :: v.map e) ↔ List.Lex (· < ·) (a :: u) (b :: v)
      rw [List.cons_lex_cons_iff, List.cons_lex_cons_iff, e.lt_iff_lt, e.injective.eq_iff]
      exact or_congr_right (and_congr_right fun _ ↦ ih v)

private theorem suffixArray_map_natToWithBot (T : List ℕ) :
    suffixArray (T.map natToWithBot) = suffixArray T := by
  symm
  rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
  have hsa : IsSuffixArray T (suffixArray T) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T
  refine ⟨by simpa using hsa.perm, ?_⟩
  refine hsa.sorted.imp fun {i j} hij ↦ ?_
  rw [← List.map_drop, ← List.map_drop, list_map_orderIso_lt_iff]
  exact hij

private theorem inverseSuffixArray_map_natToWithBot (T : List ℕ) :
    inverseSuffixArray (T.map natToWithBot) = inverseSuffixArray T := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_inverseSuffixArray, getElem_inverseSuffixArray, suffixArray_map_natToWithBot]

private theorem lyndonArray_map_natToWithBot (T : List ℕ) :
    lyndonArray (T.map natToWithBot) = lyndonArray T := by
  rw [lyndonArray_eq_laFromIsa, lyndonArray_eq_laFromIsa, inverseSuffixArray_map_natToWithBot]

private theorem bwt_map_natToWithBot_eq_map_bwtLast {T : List ℕ} (hT : IsNatSentineled T) :
    bwt (T.map natToWithBot) = (bwtLast T).map natToWithBot := by
  have hbwt := bwt_eq_bwtLast hT.toHasUniqueEndMarker
  have hmat : Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix (T.map natToWithBot) =
      (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix T).map (List.map natToWithBot) := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact Cslib.Algorithms.Lean.BurrowsWheeler.pairwise_bwtMatrix _
    · refine List.Pairwise.map _ ?_ (Cslib.Algorithms.Lean.BurrowsWheeler.pairwise_bwtMatrix T)
      intro u v huv
      rcases huv.lt_or_eq with hlt | rfl
      · exact le_of_lt ((list_map_orderIso_lt_iff natToWithBot u v).mpr hlt)
      · exact le_rfl
    · refine (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_perm _).trans ?_
      have hcyc : (T.map natToWithBot).cyclicPermutations =
          T.cyclicPermutations.map (List.map natToWithBot) := by
        have hne : T ≠ [] := by
          have := hT.two_le_length
          simp only [List.length_map] at this
          exact List.ne_nil_of_length_pos (by omega)
        have hne' : T.map natToWithBot ≠ [] := by simpa using hne
        refine List.ext_getElem
          (by simp [List.length_cyclicPermutations_of_ne_nil _ hne,
            List.length_cyclicPermutations_of_ne_nil _ hne']) fun i hi₁ hi₂ ↦ ?_
        simp [List.getElem_cyclicPermutations, List.map_rotate]
      rw [hcyc]
      exact (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_perm T).symm.map _
  rw [hbwt]
  refine List.ext_getElem (by simp [Cslib.Algorithms.Lean.BurrowsWheeler.length_bwtLast])
    fun r hr₁ hr₂ ↦ ?_
  have hrT : r < (bwtLast T).length := by simpa using hr₂
  have h1 := Cslib.Algorithms.Lean.BurrowsWheeler.getElem?_bwtLast (T.map natToWithBot) r
  have h2 := Cslib.Algorithms.Lean.BurrowsWheeler.getElem?_bwtLast T r
  rw [hmat, List.getElem?_map, Option.bind_map] at h1
  dsimp only [Function.comp_def] at h1
  have hgetLast : ∀ l : List ℕ, (l.map natToWithBot).getLast? = l.getLast?.map natToWithBot := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons b tl' => simpa only [List.map_cons, List.getLast?_cons_cons] using ih
  have hbind : ((Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix T)[r]?.bind
      (fun x ↦ (x.map natToWithBot).getLast?)) =
      ((Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix T)[r]?.bind List.getLast?).map
        natToWithBot := by
    cases (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix T)[r]? with
    | none => rfl
    | some x => simp [hgetLast]
  rw [hbind, ← h2, List.getElem?_eq_getElem hr₁, List.getElem?_eq_getElem hrT,
    Option.map_some] at h1
  simpa only [List.getElem_map] using Option.some.inj h1

/-! ## 16-register layout (`Basis.standard`) -/

namespace WramReg

/-- Base address of `T[0 .. n - 1]` (`= 1`). -/
abbrev tBase : Fin 16 := 0
/-- Base address of `LA[0 .. n - 1]` (`= n + 2`). -/
abbrev laBase : Fin 16 := 1
/-- Length `n = T.length`. -/
abbrev len : Fin 16 := 2
/-- Output header address `n + 1` for `LA`. -/
abbrev out : Fin 16 := 3
/-- Constant `0` (also sentinel `$`). -/
abbrev zero : Fin 16 := 4
/-- Constant `1`. -/
abbrev one : Fin 16 := 5
/-- Outer loop cursor `s`. -/
private abbrev regS : Fin 16 := 6
/-- Primary inner cursor `i`. -/
private abbrev regI : Fin 16 := 7
/-- Secondary inner cursor `j` (for NSV scan). -/
private abbrev regJ : Fin 16 := 8
/-- Sentinel index `p`. -/
private abbrev regP : Fin 16 := 9
/-- Global target rank `r`. -/
private abbrev regR : Fin 16 := 10
/-- Saved symbol `c = T[s]`. -/
private abbrev regC : Fin 16 := 11
/-- Loaded symbol / rank value. -/
private abbrev val : Fin 16 := 12
/-- Scratch memory address. -/
private abbrev addr : Fin 16 := 13
/-- Scratch scalar temporary. -/
private abbrev tmp : Fin 16 := 14
/-- Loop continuation flag (`0` / `1`). -/
private abbrev go : Fin 16 := 15

end WramReg

open WramReg

/-! ## Structured Word-RAM program (`bwtLyndonCode`, `bwtLyndonProgram`) -/

/-- Step 1 and first half of Step 2 (`main.tex:567-569`): scan `regI` from `s + 1` until `T[regI]
= 0`, incrementing `regR` whenever `T[regI] ≤ regC` (tested as `¬ (regC < val)` to avoid
overflow), and store the sentinel index in `regP`. -/
private def scanBeforeBotCode : Code .standard 16 :=
  .seq (ram[ addr ← tBase + regI; val ← *addr ])
    (.seq
      (.loop (.lt zero val)
        (.seq
          (.branch (.lt regC val) (ram[ tmp ← tmp ]) (ram[ regR ← regR + one ]))
          (ram[ regI ← regI + one; addr ← tBase + regI; val ← *addr ])))
      (ram[ regP ← regI ]))

/-- Second half of Step 2 and Step 3 (`main.tex:570-574`): scan `regI` from `p` to `n`, incrementing
`regR` whenever `T[regI] < regC`, then write `T[p] := regC`. -/
private def scanFromBotCode : Code .standard 16 :=
  .seq
    (.loop (.lt regI len)
      (.seq (ram[ addr ← tBase + regI; val ← *addr ])
        (.seq
          (.branch (.lt val regC) (ram[ regR ← regR + one ]) (ram[ tmp ← tmp ]))
          (ram[ regI ← regI + one ]))))
    (ram[ addr ← tBase + regP; *addr ← regC ])

/-- Step 4 (`main.tex:577-581`): shift `T[s + 1 .. r]` left to `T[s .. r - 1]` and write `T[r] :=
0`. -/
private def shiftLeftCode : Code .standard 16 :=
  .seq (ram[ regI ← regS ])
    (.seq
      (.loop (.lt regI regR)
        (ram[
          tmp ← regI + one;
          addr ← tBase + tmp;
          val ← *addr;
          addr ← tBase + regI;
          *addr ← val;
          regI ← regI + one ]))
      (ram[ addr ← tBase + regR; *addr ← zero ]))

/-- Step 5 (`main.tex:584-587`): decrement `LA[i]` for `s + 1 ≤ i < n` whenever `LA[i] ≤ r`
(tested as `¬ (r < val)`), then write `LA[s] := r`. -/
private def updateLaCode : Code .standard 16 :=
  .seq (ram[ regI ← regS + one ])
    (.seq
      (.loop (.lt regI len)
        (.seq (ram[ addr ← laBase + regI; val ← *addr ])
          (.seq
            (.branch (.lt regR val)
              (ram[ tmp ← tmp ])
              (ram[ val ← val - one; *addr ← val ]))
            (ram[ regI ← regI + one ]))))
      (ram[ addr ← laBase + regS; *addr ← regR ]))

/-- One full outer iteration `s` of `bwt_lyndon_inplace` (`main.tex:563-587`). -/
private def iterBodyCode : Code .standard 16 :=
  .seq (ram[ addr ← tBase + regS; regC ← *addr; regR ← regS; regI ← regS + one ])
    (.seq scanBeforeBotCode
      (.seq scanFromBotCode
        (.seq shiftLeftCode updateLaCode)))

/-- Outer loop running `s = n - 3, n - 4, …, 0` when `2 < n` (`main.tex:562-588`). -/
private def outerLoopCode : Code .standard 16 :=
  .seq (ram[ tmp ← #2 ])
    (.branch (.lt tmp len)
      (.seq (ram[ regS ← len - one; regS ← regS - tmp; go ← #1 ])
        (.loop (.lt zero go)
          (.seq iterBodyCode
            (.branch (.eq regS zero) (ram[ go ← #0 ]) (ram[ regS ← regS - one ])))))
      (ram[ tmp ← tmp ]))

/-- Inner NSV scan for a fixed index `i`: advances `regJ` from `i + 1` until `regJ = n` or
`LA[regJ] < tmp`, where `tmp = LA[i]` (`main.tex:591-594`). -/
private def nsvInnerCode : Code .standard 16 :=
  .loop (.lt zero go)
    (.branch (.lt regJ len)
      (.seq (ram[ addr ← laBase + regJ; val ← *addr ])
        (.branch (.lt val tmp) (ram[ go ← #0 ]) (ram[ regJ ← regJ + one ])))
      (ram[ go ← #0 ]))

/-- Full in-place ISA-to-LA overwrite pass (`main.tex:590-596`). -/
private def nsvPassCode : Code .standard 16 :=
  .seq (ram[ regI ← #0 ])
    (.loop (.lt regI len)
      (.seq (ram[ addr ← laBase + regI; tmp ← *addr; regJ ← regI + one; go ← #1 ])
        (.seq nsvInnerCode
          (ram[ val ← regJ - regI; addr ← laBase + regI; *addr ← val; regI ← regI + one ]))))

/-- Complete constant-extra-space Word-RAM code for `bwt_lyndon_inplace` (`main.tex:554-597`):
reads `n = mem[0]`, sets up `LA` at `[n + 2 .. 2 * n + 1]` with header `n` at `n + 1`, initializes
`LA[n - 2] := n - 1` and `LA[n - 1] := n - 2`, runs the right-to-left BWT+ISA loop, and overwrites
`LA` in place with the Lyndon array. -/
def bwtLyndonCode : Code .standard 16 :=
  .seq
    (ram[
      zero ← #0;
      one ← #1;
      len ← *zero;
      tBase ← #1;
      out ← len + one;
      *out ← len;
      laBase ← out + one;
      tmp ← len - one;
      regS ← tmp - one;
      addr ← laBase + regS;
      *addr ← tmp;
      addr ← laBase + tmp;
      *addr ← regS ])
    (.seq outerLoopCode nsvPassCode)

/-- Flat 16-register `Basis.standard` Word-RAM program implementing `bwt_lyndon_inplace`, returning
the header address `n + 1` of the Lyndon array while leaving `bwtLast T` in place at header `0`. -/
def bwtLyndonProgram : Program .standard 16 :=
  bwtLyndonCode.program out

/-! ## Memory and register invariants -/

/-- Persistent register invariant holding across all subroutines after setup. -/
private def BaseRegs (n : ℕ) (x : Data 16) : Prop :=
  x.regs tBase = 1 ∧ x.regs laBase = n + 2 ∧ x.regs len = n ∧
    x.regs out = n + 1 ∧ x.regs zero = 0 ∧ x.regs one = 1

/-- Memory invariant: header `n` at `0`, `A` at `[1 .. n]`, header `n` at `n + 1`, `la` at
`[n + 2 .. 2 * n + 1]`, and all addresses strictly above `2 * n + 1` unchanged from `m₀`. -/
private structure HoldsBwtLa (m₀ : ℕ → ℕ) (n : ℕ) (A la : List ℕ) (mem : ℕ → ℕ) : Prop where
  lenA : A.length = n
  lenLa : la.length = n
  hdrT : mem 0 = n
  hdrLa : mem (n + 1) = n
  readT : ∀ k (hk : k < n), mem (1 + k) = A[k]'(by omega)
  readLa : ∀ k (hk : k < n), mem (n + 2 + k) = la[k]'(by omega)
  frame : ∀ a, 2 * n + 1 < a → mem a = m₀ a

private theorem HoldsBwtLa.setText {m₀ mem : ℕ → ℕ} {n : ℕ} {A la : List ℕ}
    (h : HoldsBwtLa m₀ n A la mem) {k : ℕ} (hk : k < n) (v : ℕ) :
    HoldsBwtLa m₀ n (A.set k v) la (Function.update mem (1 + k) v) := by
  obtain ⟨hAlen, hLlen, h0, h1, hA, hL, hout⟩ := h
  refine ⟨by simp [hAlen], hLlen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rw [Function.update_of_ne (by omega)]; exact h1
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, List.getElem_set_self]
    · rw [Function.update_of_ne (by omega), List.getElem_set_of_ne (Ne.symm hjk)]
      exact hA j hj
  · intro j hj
    rw [Function.update_of_ne (by omega)]
    exact hL j hj
  · intro a ha
    rw [Function.update_of_ne (by omega)]
    exact hout a ha

private theorem HoldsBwtLa.setLa {m₀ mem : ℕ → ℕ} {n : ℕ} {A la : List ℕ}
    (h : HoldsBwtLa m₀ n A la mem) {k : ℕ} (hk : k < n) (v : ℕ) :
    HoldsBwtLa m₀ n A (la.set k v) (Function.update mem (n + 2 + k) v) := by
  obtain ⟨hAlen, hLlen, h0, h1, hA, hL, hout⟩ := h
  refine ⟨hAlen, by simp [hLlen], ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rw [Function.update_of_ne (by omega)]; exact h1
  · intro j hj
    rw [Function.update_of_ne (by omega)]
    exact hA j hj
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, List.getElem_set_self]
    · rw [Function.update_of_ne (by omega), List.getElem_set_of_ne (Ne.symm hjk)]
      exact hL j hj
  · intro a ha
    rw [Function.update_of_ne (by omega)]
    exact hout a ha

private theorem HoldsBwtLa.outputList_text {m₀ mem : ℕ → ℕ} {n : ℕ} {A la : List ℕ}
    (h : HoldsBwtLa m₀ n A la mem) : outputList mem 0 = A := by
  obtain ⟨hAlen, _, h0, _, hA, _, _⟩ := h
  refine List.ext_getElem (by simp [h0, hAlen]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_outputList]
  have hin : i < n := by omega
  simpa only [Nat.zero_add] using hA i hin

private theorem HoldsBwtLa.outputList_la {m₀ mem : ℕ → ℕ} {n : ℕ} {A la : List ℕ}
    (h : HoldsBwtLa m₀ n A la mem) : outputList mem (n + 1) = la := by
  obtain ⟨_, hLlen, _, h1, _, hL, _⟩ := h
  refine List.ext_getElem (by simp [h1, hLlen]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_outputList]
  have hin : i < n := by omega
  have hadd : n + 1 + 1 + i = n + 2 + i := by omega
  rw [hadd]
  exact hL i hin

/-! ## Execution proofs of subroutines -/

private theorem exec_scanBeforeBot {w n s p : ℕ} {m₀ : ℕ → ℕ} {A la : List ℕ} {x : Data 16}
    (hw : Fits w (2 * n + 2))
    (hbase : BaseRegs n x) (hmem : HoldsBwtLa m₀ n A la x.mem)
    (hs : s + 1 ≤ p) (hp : p < n)
    (hS : x.regs regS = s) (hI : x.regs regI = s + 1) (hR : x.regs regR = s)
    (hno : ∀ k (hk : k < n), s + 1 ≤ k → k < p → 0 < A[k]'(by have := hmem.lenA; omega))
    (hbot : A[p]'(by have := hmem.lenA; omega) = 0) :
    ∃ y, ExecWithin w scanBeforeBotCode x y (9 * (p - (s + 1)) + 5) ∧
      BaseRegs n y ∧ y.mem = x.mem ∧
      y.regs regS = s ∧ y.regs regC = x.regs regC ∧
      y.regs regP = p ∧ y.regs regI = p ∧
      y.regs regR =
        s + ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ x.regs regC) := by
  have hAlen : A.length = n := hmem.lenA
  let c := x.regs regC
  let Inv (y : Data 16) : Prop :=
    BaseRegs n y ∧ y.mem = x.mem ∧
      y.regs regS = s ∧ y.regs regC = c ∧
      s + 1 ≤ y.regs regI ∧ y.regs regI ≤ p ∧
      y.regs val = A[y.regs regI]?.getD 0 ∧
      y.regs regR =
        s + ((A.drop (s + 1)).take (y.regs regI - (s + 1))).countP (· ≤ c)
  have hloop_body : ∀ y, Inv y → Cond.Holds (.lt zero val) y →
      ∃ z, ExecWithin w
        (.seq (.branch (.lt regC val) (ram[ tmp ← tmp ]) (ram[ regR ← regR + one ]))
          (ram[ regI ← regI + one; addr ← tBase + regI; val ← *addr ])) y z 7 ∧
        Inv z ∧ p - z.regs regI < p - y.regs regI := by
    intro y hy hcond
    obtain ⟨hby, hmy, hSy, hCy, hI1, hI2, hvy, hRy⟩ := hy
    obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hby
    have hvy' : y.regs val = A[y.regs regI]'(by omega) := by
      simpa only [List.getElem?_eq_getElem (by omega : y.regs regI < A.length),
        Option.getD_some] using hvy
    have hval_pos : 0 < y.regs val := by
      simpa only [Cond.holds_lt, hz] using hcond
    have hlt_p : y.regs regI < p := by
      by_contra hge
      have heq : y.regs regI = p := by omega
      rw [hvy'] at hval_pos
      simp only [heq] at hval_pos
      omega
    have hR_le : y.regs regR ≤ y.regs regI := by
      have hle : ((A.drop (s + 1)).take (y.regs regI - (s + 1))).countP (· ≤ c) ≤
          y.regs regI - (s + 1) :=
        le_trans List.countP_le_length (List.length_take_le _ _)
      omega
    have hf_R1 : Fits w (y.regs regR + 1) := hw.of_le (by omega)
    have hf_I1 : Fits w (y.regs regI + 1) := hw.of_le (by omega)
    have hf_addr : Fits w (1 + (y.regs regI + 1)) := hw.of_le (by omega)
    have hread_next : y.mem (1 + (y.regs regI + 1)) = A[y.regs regI + 1]'(by omega) := by
      rw [hmy]
      exact hmem.readT (y.regs regI + 1) (by omega)
    have htake_succ :
        (A.drop (s + 1)).take (y.regs regI + 1 - (s + 1)) =
          (A.drop (s + 1)).take (y.regs regI - (s + 1)) ++ [A[y.regs regI]'(by omega)] := by
      have hsub : y.regs regI + 1 - (s + 1) = (y.regs regI - (s + 1)) + 1 := by omega
      rw [hsub, List.take_add_one,
        List.getElem?_eq_getElem (by simp only [List.length_drop]; omega),
        List.getElem_drop, Option.toList_some]
      have hadd : s + 1 + (y.regs regI - (s + 1)) = y.regs regI := by omega
      simp only [hadd]
    refine WP.exists_execWithin ?_
    wram_exec [htb, hlb, hlen, hout, hz, ho, hSy, hCy, hvy', hf_R1, hf_I1, hf_addr, hread_next]
    · have hnot_le : ¬ (A[y.regs regI]'(by omega) ≤ c) := not_le.mpr hc
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hSy],
        by wram_simp [hCy], by wram_simp; omega, by wram_simp; omega, ?_, ?_⟩, by wram_simp; omega⟩
      · wram_simp [hread_next, List.getElem?_eq_getElem (by omega : y.regs regI + 1 < A.length),
          Option.getD_some]
      · wram_simp [hRy, htake_succ, List.countP_append]
        simp [hnot_le]
    · have hle_c : A[y.regs regI]'(by omega) ≤ c := not_lt.mp hc
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hSy],
        by wram_simp [hCy], by wram_simp; omega, by wram_simp; omega, ?_, ?_⟩, by wram_simp; omega⟩
      · wram_simp [hread_next, List.getElem?_eq_getElem (by omega : y.regs regI + 1 < A.length),
          Option.getD_some]
      · wram_simp [hRy, htake_succ, List.countP_append]
        simp only [List.countP_cons, List.countP_nil, decide_eq_true hle_c, ↓reduceIte]
        omega
  obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hbase
  have hf_init : Fits w (1 + (s + 1)) := hw.of_le (by omega)
  have hread0 : x.mem (1 + (s + 1)) = A[s + 1]'(by omega) := hmem.readT (s + 1) (by omega)
  refine WP.exists_execWithin ?_
  unfold scanBeforeBotCode
  wram_exec [htb, hlb, hlen, hout, hz, ho, hS, hI, hR, hf_init, hread0]
  wram_call (ExecWithin.loop_invariant Inv (fun y ↦ p - y.regs regI) hloop_body
    ⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
      by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp, by wram_simp [hS], rfl,
      by wram_simp [hI]; omega, by wram_simp [hI]; omega,
      by wram_simp [hread0, hI, List.getElem?_eq_getElem (by omega : s + 1 < A.length),
        Option.getD_some],
      by wram_simp [hR, hI]; simp⟩) with y ⟨hy, hstop⟩
  obtain ⟨hby, hmy, hSy, hCy, hI1, hI2, hvy, hRy⟩ := hy
  have hval0 : y.regs val = 0 := by
    have hz0 : y.regs zero = 0 := hby.2.2.2.2.1
    simp only [Cond.holds_lt, hz0, not_lt, Nat.le_zero] at hstop
    exact hstop
  have hvy' : y.regs val = A[y.regs regI]'(by omega) := by
    simpa only [List.getElem?_eq_getElem (by omega : y.regs regI < A.length),
      Option.getD_some] using hvy
  have hIp : y.regs regI = p := by
    by_contra hne
    have hpos := hno (y.regs regI) (by omega) hI1 (by omega)
    omega
  wram_exec [hI]
  refine ⟨⟨by wram_simp [hby.1], by wram_simp [hby.2.1], by wram_simp [hby.2.2.1],
      by wram_simp [hby.2.2.2.1], by wram_simp [hby.2.2.2.2.1], by wram_simp [hby.2.2.2.2.2]⟩,
    by wram_simp [hmy], by wram_simp [hSy], by wram_simp [hCy]; rfl,
    by wram_simp [hIp], by wram_simp [hIp], by wram_simp [hRy, hIp]; rfl⟩

private theorem exec_scanFromBot {w n s p : ℕ} {m₀ : ℕ → ℕ} {A la : List ℕ} {x : Data 16}
    (hw : Fits w (2 * n + 2))
    (hbase : BaseRegs n x) (hmem : HoldsBwtLa m₀ n A la x.mem)
    (hp : p < n) (hS : x.regs regS = s) (hP : x.regs regP = p) (hI : x.regs regI = p)
    (hRle : x.regs regR ≤ p) :
    ∃ y, ExecWithin w scanFromBotCode x y (10 * (n - p) + 4) ∧
      BaseRegs n y ∧
      HoldsBwtLa m₀ n (A.set p (x.regs regC)) la y.mem ∧
      y.regs regS = s ∧
      y.regs regR = x.regs regR + (A.drop p).countP (· < x.regs regC) := by
  have hAlen : A.length = n := hmem.lenA
  let c := x.regs regC
  let r₀ := x.regs regR
  let P (k : ℕ) (y : Data 16) : Prop :=
    BaseRegs n y ∧ y.mem = x.mem ∧
      y.regs regS = s ∧ y.regs regP = p ∧ y.regs regC = c ∧
      p ≤ k ∧
      y.regs regR = r₀ + ((A.drop p).take (k - p)).countP (· < c)
  have hbody : ∀ y, P (y.regs regI) y → y.regs regI < n →
      ∃ z, ExecWithin w
        (.seq (ram[ addr ← tBase + regI; val ← *addr ])
          (.seq (.branch (.lt val regC) (ram[ regR ← regR + one ]) (ram[ tmp ← tmp ]))
            (ram[ regI ← regI + one ]))) y z 8 ∧
        P (y.regs regI + 1) z ∧ z.regs regI = y.regs regI + 1 := by
    intro y hy hlt_n
    obtain ⟨hby, hmy, hSy, hPy, hCy, hpk, hRy⟩ := hy
    obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hby
    have hR_le : y.regs regR ≤ y.regs regI := by
      have hle : ((A.drop p).take (y.regs regI - p)).countP (· < c) ≤ y.regs regI - p :=
        le_trans List.countP_le_length (List.length_take_le _ _)
      omega
    have hf_addr : Fits w (1 + y.regs regI) := hw.of_le (by omega)
    have hf_R1 : Fits w (y.regs regR + 1) := hw.of_le (by omega)
    have hf_I1 : Fits w (y.regs regI + 1) := hw.of_le (by omega)
    have hread : y.mem (1 + y.regs regI) = A[y.regs regI]'(by omega) := by
      rw [hmy]
      exact hmem.readT (y.regs regI) hlt_n
    have htake_succ :
        (A.drop p).take (y.regs regI + 1 - p) =
          (A.drop p).take (y.regs regI - p) ++ [A[y.regs regI]'(by omega)] := by
      have hsub : y.regs regI + 1 - p = (y.regs regI - p) + 1 := by omega
      rw [hsub, List.take_add_one,
        List.getElem?_eq_getElem (by simp only [List.length_drop]; omega),
        List.getElem_drop, Option.toList_some]
      have hadd : p + (y.regs regI - p) = y.regs regI := by omega
      simp only [hadd]
    refine WP.exists_execWithin ?_
    wram_exec [htb, hlb, hlen, hout, hz, ho, hSy, hPy, hCy, hf_addr, hf_R1, hf_I1, hread]
    · refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hSy],
        by wram_simp [hPy], by wram_simp [hCy], by omega, ?_⟩, by wram_simp⟩
      wram_simp [hRy, htake_succ, List.countP_append]
      simp only [List.countP_cons, List.countP_nil, decide_eq_true hc, ↓reduceIte]
      omega
    · refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hSy],
        by wram_simp [hPy], by wram_simp [hCy], by omega, ?_⟩, by wram_simp⟩
      wram_simp [hRy, htake_succ, List.countP_append]
      simp [hc]
  refine WP.exists_execWithin ?_
  unfold scanFromBotCode
  wram_call (ExecWithin.loop_count P (fun y hy ↦ hy.1.2.2.1) hbody (by omega)
    ⟨hbase, rfl, hS, hP, rfl, by omega, by simp [hI, r₀]⟩) with y ⟨hy, hIn⟩
  obtain ⟨hby, hmy, hSy, hPy, hCy, _, hRy⟩ := hy
  have hf_p : Fits w (1 + p) := hw.of_le (by omega)
  wram_exec [hby.1, hPy, hCy, hf_p, hI]
  have htake_all : (A.drop p).take (n - p) = A.drop p :=
    List.take_of_length_le (by simp only [List.length_drop, hAlen]; omega)
  refine ⟨⟨by wram_simp [hby.1], by wram_simp [hby.2.1], by wram_simp [hby.2.2.1],
      by wram_simp [hby.2.2.2.1], by wram_simp [hby.2.2.2.2.1], by wram_simp [hby.2.2.2.2.2]⟩,
    ?_, by wram_simp [hSy], ?_⟩
  · wram_simp [hmy]
    exact hmem.setText hp c
  · wram_simp [hRy, htake_all]
    rfl

private def natShiftLoop (A : List ℕ) (i rGlob : ℕ) : List ℕ :=
  if h : i < rGlob then
    natShiftLoop (A.set i (A[i + 1]?.getD 0)) (i + 1) rGlob
  else
    A.set rGlob 0
termination_by rGlob - i

private def natShiftIter (A : List ℕ) (s : ℕ) : ℕ → List ℕ
  | 0 => A
  | k + 1 =>
    let prev := natShiftIter A s k
    prev.set (s + k) (prev[s + k + 1]?.getD 0)

private theorem map_natShiftLoop (A : List ℕ) (i rGlob : ℕ) (hr : rGlob < A.length) :
    (natShiftLoop A i rGlob).map natToWithBot =
      shiftLeftLoop (A.map natToWithBot) i rGlob := by
  by_cases hlt : i < rGlob
  · rw [natShiftLoop, shiftLeftLoop_of_lt _ hlt]
    simp only [hlt, ↓reduceDIte]
    have hset : (A.set i (A[i + 1]?.getD 0)).map natToWithBot =
        (A.map natToWithBot).set i ((A.map natToWithBot)[i + 1]?.getD ⊥) := by
      rw [List.map_set, List.getElem?_eq_getElem (by omega : i + 1 < A.length),
        List.getElem?_eq_getElem (by simp; omega : i + 1 < (A.map natToWithBot).length),
        List.getElem_map, Option.getD_some, Option.getD_some]
    rw [map_natShiftLoop (A.set i (A[i + 1]?.getD 0)) (i + 1) rGlob (by simpa using hr), hset]
  · rw [natShiftLoop, shiftLeftLoop_of_ge _ (not_lt.mp hlt)]
    simp only [hlt, ↓reduceDIte, List.map_set]
    rfl
termination_by rGlob - i

private theorem exec_shiftLeft {w n s r : ℕ} {m₀ : ℕ → ℕ} {A la : List ℕ} {x : Data 16}
    (hw : Fits w (2 * n + 2))
    (hbase : BaseRegs n x) (hmem : HoldsBwtLa m₀ n A la x.mem)
    (hsr : s ≤ r) (hr : r < n) (hS : x.regs regS = s) (hR : x.regs regR = r) :
    ∃ y, ExecWithin w shiftLeftCode x y (8 * (r - s) + 5) ∧
      BaseRegs n y ∧
      HoldsBwtLa m₀ n (natShiftLoop A s r) la y.mem ∧
      y.regs regS = s ∧ y.regs regR = r := by
  have hAlen : A.length = n := hmem.lenA
  have hstate_len : ∀ k, (natShiftIter A s k).length = n := by
    intro k
    induction k with
    | zero => exact hAlen
    | succ k ih => simp [natShiftIter, ih]
  have hstate_eq : ∀ k, k ≤ r - s →
      natShiftLoop (natShiftIter A s k) (s + k) r = natShiftLoop A s r := by
    intro k hk
    induction k with
    | zero => simp [natShiftIter]
    | succ k ih =>
      have hlt : s + k < r := by omega
      rw [← ih (by omega)]
      conv_rhs => rw [natShiftLoop]
      simp only [hlt, ↓reduceDIte, natShiftIter]
      have hadd : s + (k + 1) = s + k + 1 := by omega
      rw [hadd]
  let P (k : ℕ) (y : Data 16) : Prop :=
    BaseRegs n y ∧
      y.regs regS = s ∧ y.regs regR = r ∧ s ≤ k ∧
      HoldsBwtLa m₀ n (natShiftIter A s (k - s)) la y.mem
  have hbody : ∀ y, P (y.regs regI) y → y.regs regI < r →
      ∃ z, ExecWithin w
        (ram[
          tmp ← regI + one;
          addr ← tBase + tmp;
          val ← *addr;
          addr ← tBase + regI;
          *addr ← val;
          regI ← regI + one ]) y z 6 ∧
        P (y.regs regI + 1) z ∧ z.regs regI = y.regs regI + 1 := by
    intro y hy hlt_r
    obtain ⟨hby, hSy, hRy, hsk, hmy⟩ := hy
    obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hby
    have hf_I1 : Fits w (y.regs regI + 1) := hw.of_le (by omega)
    have hf_a1 : Fits w (1 + (y.regs regI + 1)) := hw.of_le (by omega)
    have hf_a0 : Fits w (1 + y.regs regI) := hw.of_le (by omega)
    have hread : y.mem (1 + (y.regs regI + 1)) =
        (natShiftIter A s (y.regs regI - s))[y.regs regI + 1]'(by rw [hstate_len]; omega) :=
      hmy.readT (y.regs regI + 1) (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [htb, hlb, hlen, hout, hz, ho, hSy, hRy, hf_I1, hf_a1, hf_a0, hread]
    refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
      by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hSy], by wram_simp [hRy],
      by omega, ?_⟩, by wram_simp⟩
    wram_simp
    have hsub : y.regs regI + 1 - s = (y.regs regI - s) + 1 := by omega
    rw [hsub]
    have hadd : s + (y.regs regI - s) = y.regs regI := by omega
    have hnext : natShiftIter A s ((y.regs regI - s) + 1) =
        (natShiftIter A s (y.regs regI - s)).set (y.regs regI)
          ((natShiftIter A s (y.regs regI - s))[y.regs regI + 1]'(by rw [hstate_len]; omega)) := by
      simp only [natShiftIter, hadd,
        List.getElem?_eq_getElem (by rw [hstate_len]; omega :
          y.regs regI + 1 < (natShiftIter A s (y.regs regI - s)).length),
        Option.getD_some]
    rw [hnext]
    exact hmy.setText (by omega) _
  refine WP.exists_execWithin ?_
  unfold shiftLeftCode
  wram_exec [hS]
  wram_call (ExecWithin.loop_count P (fun y hy ↦ hy.2.2.1) hbody (by wram_simp [hS]; omega)
    ⟨⟨by wram_simp [hbase.1], by wram_simp [hbase.2.1], by wram_simp [hbase.2.2.1],
      by wram_simp [hbase.2.2.2.1], by wram_simp [hbase.2.2.2.2.1], by wram_simp [hbase.2.2.2.2.2]⟩,
      by wram_simp [hS], by wram_simp [hR], by wram_simp [hS]; omega,
      by wram_simp [hS]; exact hmem⟩) with y ⟨hy, hIr⟩
  obtain ⟨hby, hSy, hRy, _, hmy⟩ := hy
  have hf_r : Fits w (1 + r) := hw.of_le (by omega)
  wram_exec [hby.1, hby.2.2.2.2.1, hRy, hf_r, hS]
  refine ⟨⟨by wram_simp [hby.1], by wram_simp [hby.2.1], by wram_simp [hby.2.2.1],
      by wram_simp [hby.2.2.2.1], by wram_simp [hby.2.2.2.2.1], by wram_simp [hby.2.2.2.2.2]⟩,
    ?_, by wram_simp [hSy], by wram_simp [hRy]⟩
  wram_simp
  have hfin : (natShiftIter A s (r - s)).set r 0 = natShiftLoop A s r := by
    rw [← hstate_eq (r - s) le_rfl]
    have hadd : s + (r - s) = r := by omega
    rw [hadd, natShiftLoop]
    simp only [lt_irrefl, ↓reduceDIte]
  rw [← hfin]
  exact hmy.setText hr 0

private theorem exec_updateLa {w n s r : ℕ} {m₀ : ℕ → ℕ} {A la : List ℕ} {x : Data 16}
    (hw : Fits w (2 * n + 2))
    (hbase : BaseRegs n x) (hmem : HoldsBwtLa m₀ n A la x.mem)
    (hs : s + 1 < n) (hr : r < n) (hS : x.regs regS = s) (hR : x.regs regR = r) :
    ∃ y, ExecWithin w updateLaCode x y (11 * (n - (s + 1)) + 5) ∧
      BaseRegs n y ∧
      HoldsBwtLa m₀ n A (appendixStep5 la s r) y.mem ∧
      y.regs regS = s := by
  have hLlen : la.length = n := hmem.lenLa
  let partLa (k : ℕ) : List ℕ :=
    (List.range n).map fun j ↦
      if s + 1 ≤ j ∧ j < k then
        let v := la[j]?.getD 0
        if v ≤ r then v - 1 else v
      else la[j]?.getD 0
  have hpart_len : ∀ k, (partLa k).length = n := fun k ↦ by simp [partLa]
  have hpart_init : partLa (s + 1) = la := by
    refine List.ext_getElem (by simp [hpart_len, hLlen]) fun j hj₁ hj₂ ↦ ?_
    have hjn : j < n := by simpa [hpart_len] using hj₁
    simp only [partLa, List.getElem_map, List.getElem_range,
      show ¬ (s + 1 ≤ j ∧ j < s + 1) by omega, ↓reduceIte,
      List.getElem?_eq_getElem (by omega : j < la.length), Option.getD_some]
  have hpart_set : ∀ k (hk : k < n), s + 1 ≤ k →
      (partLa k).set k (if la[k]'(by omega) ≤ r then la[k]'(by omega) - 1 else la[k]'(by omega)) =
        partLa (k + 1) := by
    intro k hk hsk
    refine List.ext_getElem (by simp [hpart_len]) fun j hj₁ hj₂ ↦ ?_
    have hjn : j < n := by simpa [hpart_len] using hj₂
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem_set_self]
      simp only [partLa, List.getElem_map, List.getElem_range, hsk, Nat.lt_succ_self, and_self,
        ↓reduceIte, List.getElem?_eq_getElem (by omega : j < la.length), Option.getD_some]
    · rw [List.getElem_set_of_ne (Ne.symm hjk)]
      simp only [partLa, List.getElem_map, List.getElem_range]
      have heqv : (s + 1 ≤ j ∧ j < k) ↔ (s + 1 ≤ j ∧ j < k + 1) := by omega
      simp only [heqv]
  have hpart_fin : (partLa n).set s r = appendixStep5 la s r := by
    refine List.ext_getElem (by simp [hpart_len, hLlen]) fun j hj₁ hj₂ ↦ ?_
    have hjn : j < n := by simpa [hpart_len] using hj₁
    rw [getElem_appendixStep5 la s r (by omega)]
    by_cases hjs : j = s
    · subst hjs
      simp [List.getElem_set_self]
    · rw [List.getElem_set_of_ne (Ne.symm hjs)]
      simp only [partLa, List.getElem_map, List.getElem_range, hjs, ↓reduceIte, hjn, and_true,
        List.getElem?_eq_getElem (by omega : j < la.length), Option.getD_some]
  let P (k : ℕ) (y : Data 16) : Prop :=
    BaseRegs n y ∧ y.regs regS = s ∧ y.regs regR = r ∧ s + 1 ≤ k ∧
      HoldsBwtLa m₀ n A (partLa k) y.mem
  have hbody : ∀ y, P (y.regs regI) y → y.regs regI < n →
      ∃ z, ExecWithin w
        (.seq (ram[ addr ← laBase + regI; val ← *addr ])
          (.seq (.branch (.lt regR val) (ram[ tmp ← tmp ])
              (ram[ val ← val - one; *addr ← val ]))
            (ram[ regI ← regI + one ]))) y z 9 ∧
        P (y.regs regI + 1) z ∧ z.regs regI = y.regs regI + 1 := by
    intro y hy hlt_n
    obtain ⟨hby, hSy, hRy, hsk, hmy⟩ := hy
    obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hby
    have hf_addr : Fits w (n + 2 + y.regs regI) := hw.of_le (by omega)
    have hf_I1 : Fits w (y.regs regI + 1) := hw.of_le (by omega)
    have hread : y.mem (n + 2 + y.regs regI) = la[y.regs regI]'(by omega) := by
      rw [hmy.readLa (y.regs regI) hlt_n]
      simp only [partLa, List.getElem_map, List.getElem_range,
        show ¬ (s + 1 ≤ y.regs regI ∧ y.regs regI < y.regs regI) by omega, ↓reduceIte,
        List.getElem?_eq_getElem (by omega : y.regs regI < la.length), Option.getD_some]
    refine WP.exists_execWithin ?_
    wram_exec [htb, hlb, hlen, hout, hz, ho, hSy, hRy, hf_addr, hf_I1, hread]
    · have hnot_le : ¬ (la[y.regs regI]'(by omega) ≤ r) := not_le.mpr hc
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hSy], by wram_simp [hRy],
        by omega, ?_⟩, by wram_simp⟩
      wram_simp
      have heq_part : partLa (y.regs regI + 1) = partLa (y.regs regI) := by
        rw [← hpart_set (y.regs regI) hlt_n hsk]
        simp only [hnot_le, ↓reduceIte]
        have hself : (partLa (y.regs regI))[y.regs regI]'(by rw [hpart_len]; exact hlt_n) =
            la[y.regs regI]'(by omega) := by
          simp only [partLa, List.getElem_map, List.getElem_range,
            show ¬ (s + 1 ≤ y.regs regI ∧ y.regs regI < y.regs regI) by omega, ↓reduceIte,
            List.getElem?_eq_getElem (by omega : y.regs regI < la.length), Option.getD_some]
        rw [← hself, List.set_getElem_self]
      rw [heq_part]
      exact hmy
    · have hle' : la[y.regs regI]'(by omega) ≤ r := not_lt.mp hc
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hSy], by wram_simp [hRy],
        by omega, ?_⟩, by wram_simp⟩
      wram_simp
      have hnext : partLa (y.regs regI + 1) =
          (partLa (y.regs regI)).set (y.regs regI) (la[y.regs regI]'(by omega) - 1) := by
        rw [← hpart_set (y.regs regI) hlt_n hsk]
        simp only [hle', ↓reduceIte]
      rw [hnext]
      exact hmy.setLa hlt_n _
  have hf_s1 : Fits w (s + 1) := hw.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold updateLaCode
  wram_exec [hbase.2.2.2.2.2, hS, hf_s1]
  wram_call (ExecWithin.loop_count P (fun y hy ↦ hy.1.2.2.1) hbody (by wram_simp [hS]; omega)
    ⟨⟨by wram_simp [hbase.1], by wram_simp [hbase.2.1], by wram_simp [hbase.2.2.1],
      by wram_simp [hbase.2.2.2.1], by wram_simp [hbase.2.2.2.2.1], by wram_simp [hbase.2.2.2.2.2]⟩,
      by wram_simp [hS], by wram_simp [hR], by wram_simp [hS]; omega,
      by wram_simp [hS, hpart_init]; exact hmem⟩) with y ⟨hy, hIn⟩
  obtain ⟨hby, hSy, hRy, _, hmy⟩ := hy
  have hf_s : Fits w (n + 2 + s) := hw.of_le (by omega)
  wram_exec [hby.2.1, hSy, hRy, hf_s, hS]
  refine ⟨⟨by wram_simp [hby.1], by wram_simp [hby.2.1], by wram_simp [hby.2.2.1],
      by wram_simp [hby.2.2.2.1], by wram_simp [hby.2.2.2.2.1], by wram_simp [hby.2.2.2.2.2]⟩,
    ?_, by wram_simp [hSy]⟩
  wram_simp
  rw [← hpart_fin]
  exact hmy.setLa (by omega) r

private theorem exec_iterBody {w s : ℕ} {m₀ : ℕ → ℕ} {T A la : List ℕ} {x : Data 16}
    (hT : IsNatSentineled T) (hw : Fits w (2 * T.length + 2))
    (hbase : BaseRegs T.length x) (hmem : HoldsBwtLa m₀ T.length A la x.mem)
    (hs : s + 1 < T.length) (hS : x.regs regS = s)
    (hsuf : (A.map natToWithBot).drop (s + 1) = bwt ((T.map natToWithBot).drop (s + 1))) :
    ∃ y, ExecWithin w iterBodyCode x y (38 * T.length + 25) ∧
      BaseRegs T.length y ∧ y.regs regS = s ∧
      ∃ A', HoldsBwtLa m₀ T.length A' (appendixStep (A.map natToWithBot) la s).2 y.mem ∧
        A'.map natToWithBot = (appendixStep (A.map natToWithBot) la s).1 := by
  set n := T.length
  have hAlen : A.length = n := hmem.lenA
  have hW : HasUniqueEndMarker ((T.map natToWithBot).drop (s + 1)) :=
    hT.toHasUniqueEndMarker.drop (by simpa using hs)
  set p₀ := (inverseSuffixArray ((T.map natToWithBot).drop (s + 1)))[0]'(by simp; omega)
  have hp₀_lt : p₀ < ((T.map natToWithBot).drop (s + 1)).length :=
    getElem_inverseSuffixArray_lt ((T.map natToWithBot).drop (s + 1)) (by simp; omega)
  set p := s + 1 + p₀
  have hp_lt : p < n := by
    simp only [List.length_drop, List.length_map] at hp₀_lt
    omega
  have hp_find : findEndMarker (A.map natToWithBot) s = p := findEndMarker_of_drop_bwt hW hsuf
  have hno : ∀ k (hk : k < n), s + 1 ≤ k → k < p → 0 < A[k]'(by omega) := by
    intro k hk hk1 hk2
    by_contra h0
    have hAk0 : A[k]'(by omega) = 0 := by omega
    have hidx : k - (s + 1) < (bwt ((T.map natToWithBot).drop (s + 1))).length := by
      rw [length_bwt, List.length_drop, List.length_map]; omega
    have hget : (bwt ((T.map natToWithBot).drop (s + 1)))[k - (s + 1)]'hidx = ⊥ := by
      have h1 := congrArg (fun l ↦ l[k - (s + 1)]?) hsuf
      rw [List.getElem?_drop,
        List.getElem?_eq_getElem (by simp [hAlen]; omega :
          s + 1 + (k - (s + 1)) < (A.map natToWithBot).length),
        List.getElem?_eq_getElem hidx, List.getElem_map] at h1
      have hadd : s + 1 + (k - (s + 1)) = k := by omega
      simp only [hadd, hAk0, natToWithBot] at h1
      exact (Option.some.inj h1).symm
    have heq := (getElem_bwt_eq_bot_iff hW hidx).mp hget
    omega
  have hbot : A[p]'(by omega) = 0 := by
    have hidx : p₀ < (bwt ((T.map natToWithBot).drop (s + 1))).length := by rwa [length_bwt]
    have h1 := congrArg (fun l ↦ l[p₀]?) hsuf
    rw [List.getElem?_drop,
      List.getElem?_eq_getElem (by simp [hAlen]; omega : p < (A.map natToWithBot).length),
      List.getElem?_eq_getElem hidx, List.getElem_map,
      (getElem_bwt_eq_bot_iff hW hidx).mpr rfl] at h1
    have hval := Option.some.inj h1
    cases hx : A[p]'(by omega) with
    | zero => rfl
    | succ k =>
      rw [hx] at hval
      exact absurd hval (by simp [natToWithBot])
  have hf_s : Fits w (1 + s) := hw.of_le (by omega)
  have hf_s1 : Fits w (s + 1) := hw.of_le (by omega)
  have hread_s : x.mem (1 + s) = A[s]'(by omega) := hmem.readT s (by omega)
  have hcount_le : ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ A[s]'(by omega)) =
      (((A.map natToWithBot).drop (s + 1)).take (p - (s + 1))).countP
        (· ≤ natToWithBot (A[s]'(by omega))) := by
    rw [← List.map_drop, ← List.map_take, List.countP_map]
    congr 1
    funext a
    simp [natToWithBot.le_iff_le]
  have hcount_lt : (A.drop p).countP (· < A[s]'(by omega)) =
      ((A.map natToWithBot).drop p).countP (· < natToWithBot (A[s]'(by omega))) := by
    rw [← List.map_drop, List.countP_map]
    congr 1
    funext a
    simp [natToWithBot.lt_iff_lt]
  set r₁ := s + ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ A[s]'(by omega))
  set rGlob := r₁ + (A.drop p).countP (· < A[s]'(by omega))
  have hr₁_le : r₁ ≤ p := by
    have hle : ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ A[s]'(by omega)) ≤
        p - (s + 1) :=
      le_trans List.countP_le_length (List.length_take_le _ _)
    omega
  have hrGlob_lt : rGlob < n := by
    have hle2 : (A.drop p).countP (· < A[s]'(by omega)) ≤ n - p := by
      have := List.countP_le_length (l := A.drop p) (p := fun a ↦ decide (a < A[s]'(by omega)))
      simp only [List.length_drop, hAlen] at this
      exact this
    have hcount_le_lt : ((A.drop (s + 1)).take (p - (s + 1))).countP (· ≤ A[s]'(by omega)) ≤
        p - (s + 1) :=
      le_trans List.countP_le_length (List.length_take_le _ _)
    omega
  have hAs_getD : (A.map natToWithBot)[s]?.getD ⊥ = natToWithBot (A[s]'(by omega)) := by
    rw [List.getElem?_eq_getElem (by simp [hAlen]; omega), List.getElem_map, Option.getD_some]
  refine WP.exists_execWithin ?_
  unfold iterBodyCode
  wram_exec [hbase.1, hbase.2.2.2.2.2, hS, hf_s, hf_s1, hread_s]
  wram_call (exec_scanBeforeBot hw
    ⟨by wram_simp [hbase.1], by wram_simp [hbase.2.1], by wram_simp [hbase.2.2.1],
      by wram_simp [hbase.2.2.2.1], by wram_simp [hbase.2.2.2.2.1], by wram_simp [hbase.2.2.2.2.2]⟩
    (by wram_simp; exact hmem) (by omega) hp_lt (by wram_simp [hS]) (by wram_simp [hS])
    (by wram_simp [hS]) hno hbot) with y₁ ⟨hb₁, hm₁, hS₁, hC₁, hP₁, hI₁, hR₁⟩
  have hC₁' : y₁.regs regC = A[s]'(by omega) := by
    wram_simp [hread_s] at hC₁
    exact hC₁
  have hR₁' : y₁.regs regR = r₁ := by
    wram_simp [hread_s] at hR₁
    exact hR₁
  wram_call (exec_scanFromBot hw hb₁ (hm₁.symm ▸ hmem) hp_lt hS₁ hP₁ hI₁ (by omega))
    with y₂ ⟨hb₂, hm₂, hS₂, hR₂⟩
  have hm₂' : HoldsBwtLa m₀ n (A.set p (A[s]'(by omega))) la y₂.mem := by
    simpa only [hC₁'] using hm₂
  have hR₂' : y₂.regs regR = rGlob := by
    simpa only [hR₁', hC₁', rGlob] using hR₂
  wram_call (exec_shiftLeft hw hb₂ hm₂' (by omega) hrGlob_lt hS₂ hR₂')
    with y₃ ⟨hb₃, hm₃, hS₃, hR₃⟩
  wram_call (exec_updateLa hw hb₃ hm₃ hs hrGlob_lt hS₃ hR₃)
    with y₄ ⟨hb₄, hm₄, hS₄⟩
  refine ⟨by omega, hb₄, hS₄, natShiftLoop (A.set p (A[s]'(by omega))) s rGlob, ?_, ?_⟩
  · rw [appendixStep_snd_of_findEndMarker hp_find]
    simp only [hAs_getD, ← hcount_le, ← hcount_lt]
    exact hm₄
  · rw [appendixStep_fst_of_findEndMarker hp_find]
    simp only [hAs_getD, ← hcount_le, ← hcount_lt]
    rw [map_natShiftLoop _ s rGlob (by simpa [hAlen] using hrGlob_lt), List.map_set]

private theorem exec_outerLoop {w : ℕ} {m₀ : ℕ → ℕ} {T la₀ : List ℕ} {x : Data 16}
    (hT : IsNatSentineled T) (hw : Fits w (2 * T.length + 2))
    (hbase : BaseRegs T.length x) (hmem : HoldsBwtLa m₀ T.length T la₀ x.mem)
    (hinit : ∀ i (hi : i < T.length), T.length - 2 ≤ i →
      la₀[i]'(by have := hmem.lenLa; omega) =
        (T.length - 2) + (inverseSuffixArray (T.drop (T.length - 2)))[i - (T.length - 2)]'(by
          simp; omega)) :
    ∃ y, ExecWithin w outerLoopCode x y (38 * T.length ^ 2 + 30 * T.length + 12) ∧
      BaseRegs T.length y ∧
      HoldsBwtLa m₀ T.length (bwtLast T) (inverseSuffixArray T) y.mem := by
  set n := T.length
  have h2 : 2 ≤ n := by simpa using hT.two_le_length
  have hT_map_len : (T.map natToWithBot).length = n := by simp [n]
  have hdrop2 : (T.map natToWithBot).drop (n - 2) =
      [(T.map natToWithBot)[n - 2]'(by simp; omega), ⊥] := by
    simpa only [hT_map_len] using hT.toHasUniqueEndMarker.drop_pair (by simpa using h2)
  have hne : (T.map natToWithBot)[n - 2]'(by simp; omega) ≠ ⊥ :=
    hT.ne_bot_of_lt (n - 2) (by simp; omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (T.map natToWithBot)[n - 2]'(by simp; omega) = (c : WithBot ℕ) := by
    cases h : (T.map natToWithBot)[n - 2]'(by simp; omega) with
    | bot => exact absurd h hne
    | coe c => exact ⟨c, rfl⟩
  have hbwt2 : bwt ((T.map natToWithBot).drop (n - 2)) = (T.map natToWithBot).drop (n - 2) := by
    rw [hdrop2, hc]
    exact bwt_pair_bot c
  refine WP.exists_execWithin ?_
  unfold outerLoopCode
  wram_exec [hbase.2.2.1, hbase.2.2.2.2.2, hw.of_le (by omega : 2 ≤ 2 * n + 2),
    hw.of_le (by omega : 1 ≤ 2 * n + 2)]
  · have h3 : 3 ≤ n := by omega
    let Inv (y : Data 16) : Prop :=
      BaseRegs n y ∧
        (y.regs go = 0 ∨ y.regs go = 1) ∧
        (y.regs go = 1 →
          y.regs regS + 2 < n ∧
          ∃ A la, HoldsBwtLa m₀ n A la y.mem ∧
            (A.map natToWithBot).take (y.regs regS + 1) =
              (T.map natToWithBot).take (y.regs regS + 1) ∧
            (A.map natToWithBot).drop (y.regs regS + 1) =
              bwt ((T.map natToWithBot).drop (y.regs regS + 1)) ∧
            ∀ i, i < n → y.regs regS + 1 ≤ i →
              la[i]?.getD 0 =
                (y.regs regS + 1) +
                  (inverseSuffixArray (T.drop (y.regs regS + 1)))[i - (y.regs regS + 1)]?.getD 0) ∧
        (y.regs go = 0 → HoldsBwtLa m₀ n (bwtLast T) (inverseSuffixArray T) y.mem)
    let μ (y : Data 16) : ℕ := if y.regs go = 0 then 0 else y.regs regS + 1
    have hloop_body : ∀ y, Inv y → Cond.Holds (.lt zero go) y →
        ∃ z, ExecWithin w
          (.seq iterBodyCode
            (.branch (.eq regS zero) (ram[ go ← #0 ]) (ram[ regS ← regS - one ]))) y z
          (38 * n + 28) ∧ Inv z ∧ μ z < μ y := by
      intro y hy hcond
      obtain ⟨hby, hgo01, hgo1, _⟩ := hy
      have hgo_eq : y.regs go = 1 := by
        have hz0 : y.regs zero = 0 := hby.2.2.2.2.1
        have hpos : 0 < y.regs go := by simpa only [Cond.holds_lt, hz0] using hcond
        omega
      obtain ⟨hS_lt, A, la, hmA, hpref, hsuf, hinv_la⟩ := hgo1 hgo_eq
      set s := y.regs regS
      refine WP.exists_execWithin ?_
      wram_call (exec_iterBody hT hw hby hmA (by omega) rfl hsuf)
        with y₁ ⟨hb₁, hS₁, A', hm₁, hA'map⟩
      have hgo₁ : y₁.regs go = 1 := by regs_frame
      have hstep_eq := appendixStep_eq hT.toHasUniqueEndMarker (A := A.map natToWithBot)
        (la := la) (s := s) (by simp; omega) (by simp [hmA.lenA, n]) hpref hsuf
      have ⟨hlen_bwt, hr_bwt, hpref', hsuf'⟩ := bwtStep_correct hT.toHasUniqueEndMarker
        (A := A.map natToWithBot) (s := s) (by simp; omega) (by simp [hmA.lenA, n]) hpref hsuf
      have hA'eq : A'.map natToWithBot = (bwtStep (A.map natToWithBot) s).1 := by
        rw [hA'map, hstep_eq]
      have hinv_map : ∀ i (hi : i < (T.map natToWithBot).length), s + 1 ≤ i →
          la[i]'(by rw [hmA.lenLa]; simpa using hi) =
            (s + 1) +
              (inverseSuffixArray ((T.map natToWithBot).drop (s + 1)))[i - (s + 1)]'(by
                simp; omega) := by
        intro i hi hsi
        have hi' : i < n := by simpa using hi
        have h := hinv_la i hi' hsi
        rw [List.getElem?_eq_getElem (by rw [hmA.lenLa]; exact hi'),
          List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some] at h
        simp only [← List.map_drop, inverseSuffixArray_map_natToWithBot]
        exact h
      have ⟨hlen_la', hinv_la'⟩ := appendixStep5_maintains_shifted_isa
        (T := T.map natToWithBot) (la := la) (s := s)
        (rGlob := s + (bwtStep (A.map natToWithBot) s).2) (by simp; omega)
        (by rw [hmA.lenLa, hT_map_len]) hinv_map (by omega)
      have hla'_eq : (appendixStep (A.map natToWithBot) la s).2 =
          appendixStep5 la s (s + (bwtStep (A.map natToWithBot) s).2) := by
        rw [hstep_eq]
      wram_exec [hb₁.2.2.2.2.1, hb₁.2.2.2.2.2, hS₁, hw.of_le (by omega : 0 ≤ 2 * n + 2)]
      · have hs_zero : s = 0 := hc
        have hA'_bwt : A' = bwtLast T := by
          have h1 : A'.map natToWithBot = (bwtLast T).map natToWithBot := by
            rw [hA'eq, ← bwt_map_natToWithBot_eq_map_bwtLast hT]
            simpa only [hs_zero, List.drop_zero] using hsuf'
          exact List.map_injective_iff.mpr natToWithBot.injective h1
        have hla'_isa : (appendixStep (A.map natToWithBot) la s).2 = inverseSuffixArray T := by
          rw [hla'_eq]
          refine List.ext_getElem (by simp [hmA.lenLa, n]) fun i hi₁ hi₂ ↦ ?_
          have hin : i < n := by simpa [hmA.lenLa] using hi₁
          have h := hinv_la' i (by simpa using hin) (by omega)
          simp only [hs_zero, Nat.zero_add, Nat.sub_zero, List.drop_zero,
            inverseSuffixArray_map_natToWithBot] at h ⊢
          exact h
        refine ⟨⟨⟨by wram_simp [hb₁.1], by wram_simp [hb₁.2.1, n],
          by wram_simp [hb₁.2.2.1, n], by wram_simp [hb₁.2.2.2.1, n],
          by wram_simp [hb₁.2.2.2.2.1], by wram_simp [hb₁.2.2.2.2.2]⟩, Or.inl (by wram_simp),
          fun h ↦ by wram_simp at h, fun _ ↦ ?_⟩, by wram_simp [μ, hgo_eq]⟩
        wram_simp
        rw [← hA'_bwt, ← hla'_isa]
        exact hm₁
      · have hs_pos : 0 < s := by omega
        have hsub : y.regs regS - 1 + 1 = s := by omega
        refine ⟨⟨⟨by wram_simp [hb₁.1], by wram_simp [hb₁.2.1, n],
          by wram_simp [hb₁.2.2.1, n], by wram_simp [hb₁.2.2.2.1, n],
          by wram_simp [hb₁.2.2.2.2.1], by wram_simp [hb₁.2.2.2.2.2]⟩,
          Or.inr (by wram_simp [hgo₁]),
          fun _ ↦ ⟨by wram_simp [hS₁]; omega, A', (appendixStep (A.map natToWithBot) la s).2,
            by wram_simp; exact hm₁,
            by wram_simp [hS₁, hsub, hA'eq, hpref'],
            by wram_simp [hS₁, hsub, hA'eq, hsuf'],
            fun i hi hsi ↦ by
              wram_simp [hS₁, hsub] at hsi ⊢
              rw [hla'_eq,
                List.getElem?_eq_getElem (by rw [hlen_la', hT_map_len]; exact hi),
                List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some]
              have h := hinv_la' i (by simpa using hi) hsi
              simp only [← List.map_drop, inverseSuffixArray_map_natToWithBot] at h
              exact h⟩,
          fun h ↦ by wram_simp [hgo₁] at h⟩, ?_⟩
        wram_simp [μ, hgo_eq, hgo₁, hS₁]
        omega
    wram_call (ExecWithin.loop_invariant Inv μ hloop_body
      ⟨⟨by wram_simp [hbase.1], by wram_simp [hbase.2.1], by wram_simp [hbase.2.2.1],
        by wram_simp [hbase.2.2.2.1], by wram_simp [hbase.2.2.2.2.1],
        by wram_simp [hbase.2.2.2.2.2]⟩,
        Or.inr (by wram_simp),
        fun _ ↦ ⟨by wram_simp [hbase.2.2.1]; omega, T, la₀, by wram_simp; exact hmem, rfl,
          by
            have hidx : n - 1 - 2 + 1 = n - 2 := by omega
            wram_simp [hbase.2.2.1, hidx, hbwt2],
          fun i hi hge ↦ by
            have hidx : n - 1 - 2 + 1 = n - 2 := by omega
            wram_simp [hbase.2.2.1, hidx] at hge ⊢
            rw [List.getElem?_eq_getElem (by rw [hmem.lenLa]; exact hi),
              List.getElem?_eq_getElem (by simp [n]; omega), Option.getD_some, Option.getD_some]
            exact hinit i hi hge⟩,
        fun h ↦ by wram_simp at h⟩) with y ⟨hy, hstop⟩
    have hgo0 : y.regs go = 0 := by
      have hz0 : y.regs zero = 0 := hy.1.2.2.2.2.1
      simp only [Cond.holds_lt, hz0, not_lt, Nat.le_zero] at hstop
      exact hstop
    refine ⟨?_, hy.1, hy.2.2.2 hgo0⟩
    have hμ : μ (Data.set (Data.set (Data.set (Data.set x tmp 2) regS (n - 1)) regS (n - 1 - 2))
        go 1) = n - 2 := by
      wram_simp [μ]
      omega
    rw [hμ]
    have hquad : (n - 2) * (38 * n + 28 + 2) + 2 + 6 ≤ 38 * n ^ 2 + 30 * n + 12 := by
      have : n - 2 ≤ n := Nat.sub_le n 2
      nlinarith
    omega
  · have hn2 : n = 2 := by omega
    have hT_bwt : T = bwtLast T := by
      have h1 : T.map natToWithBot = (bwtLast T).map natToWithBot := by
        rw [← bwt_map_natToWithBot_eq_map_bwtLast hT]
        have hsub : n - 2 = 0 := by omega
        simpa only [hsub, List.drop_zero] using hbwt2.symm
      exact List.map_injective_iff.mpr natToWithBot.injective h1
    have hla_isa : la₀ = inverseSuffixArray T := by
      refine List.ext_getElem (by simp [hmem.lenLa, n]) fun i hi₁ hi₂ ↦ ?_
      have hin : i < n := by simpa [hmem.lenLa] using hi₁
      have h := hinit i hin (by omega)
      have hT2 : T.length = 2 := hn2
      simp only [hT2, Nat.sub_self, Nat.zero_add, Nat.sub_zero, List.drop_zero] at h
      exact h
    refine ⟨⟨by wram_simp [hbase.1], by wram_simp [hbase.2.1], by wram_simp [hbase.2.2.1],
        by wram_simp [hbase.2.2.2.1], by wram_simp [hbase.2.2.2.2.1],
        by wram_simp [hbase.2.2.2.2.2]⟩, ?_⟩
    wram_simp
    rw [← hT_bwt, ← hla_isa]
    exact hmem

private theorem exec_nsvInner {w n i : ℕ} {m₀ : ℕ → ℕ} {A la : List ℕ} {x : Data 16}
    (hw : Fits w (2 * n + 2))
    (hbase : BaseRegs n x) (hmem : HoldsBwtLa m₀ n A la x.mem)
    (hi : i < n) (hI : x.regs regI = i) (hJ : x.regs regJ = i + 1)
    (htmp : x.regs tmp = la[i]'(by have := hmem.lenLa; omega)) (hgo : x.regs go = 1) :
    ∃ y, ExecWithin w nsvInnerCode x y (11 * (n - i) + 2) ∧
      BaseRegs n y ∧ y.mem = x.mem ∧
      y.regs regI = i ∧ y.regs regJ = nsv la i := by
  have hLlen : la.length = n := hmem.lenLa
  let v := la[i]'(by omega)
  let Inv (y : Data 16) : Prop :=
    BaseRegs n y ∧ y.mem = x.mem ∧
      y.regs regI = i ∧ y.regs tmp = v ∧
      (y.regs go = 0 ∨ y.regs go = 1) ∧
      y.regs regJ ≤ n ∧
      (y.regs go = 1 → nsvScan la v (y.regs regJ) = nsv la i) ∧
      (y.regs go = 0 → y.regs regJ = nsv la i)
  let μ (y : Data 16) : ℕ := if y.regs go = 0 then 0 else n - y.regs regJ + 1
  have hbody : ∀ y, Inv y → Cond.Holds (.lt zero go) y →
      ∃ z, ExecWithin w
        (.branch (.lt regJ len)
          (.seq (ram[ addr ← laBase + regJ; val ← *addr ])
            (.branch (.lt val tmp) (ram[ go ← #0 ]) (ram[ regJ ← regJ + one ])))
          (ram[ go ← #0 ])) y z 9 ∧ Inv z ∧ μ z < μ y := by
    intro y hy hcond
    obtain ⟨hby, hmy, hIy, hty, hgo01, hJn, hgo1, hgo0⟩ := hy
    obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hby
    have hgo_eq : y.regs go = 1 := by
      have hpos : 0 < y.regs go := by simpa only [Cond.holds_lt, hz] using hcond
      omega
    have hscan := hgo1 hgo_eq
    refine WP.exists_execWithin ?_
    wram_exec [htb, hlb, hlen, hout, hz, ho, hIy, hty, hw.of_le (by omega : 0 ≤ 2 * n + 2)]
    · rename_i hj_lt
      have hread : y.mem (n + 2 + y.regs regJ) = la[y.regs regJ]'(by omega) := by
        rw [hmy]
        exact hmem.readLa (y.regs regJ) hj_lt
      have hlt_v : la[y.regs regJ]'(by omega) < v := by rwa [← hread]
      have hnsv_eq : y.regs regJ = nsv la i := by
        rw [← hscan, nsvScan_of_lt_of_lt (hLlen.symm ▸ hj_lt) hlt_v]
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hIy],
        by wram_simp [hty], Or.inl (by wram_simp), by wram_simp; omega,
        fun h ↦ by wram_simp at h, fun _ ↦ by wram_simp [hnsv_eq]⟩,
        by wram_simp [μ, hgo_eq]⟩
    · rename_i hj_lt
      have hread : y.mem (n + 2 + y.regs regJ) = la[y.regs regJ]'(by omega) := by
        rw [hmy]
        exact hmem.readLa (y.regs regJ) hj_lt
      have hge_v : ¬ (la[y.regs regJ]'(by omega) < v) := by rwa [← hread]
      have hscan_next : nsvScan la v (y.regs regJ + 1) = nsv la i := by
        rw [← hscan, nsvScan_of_lt_of_le (hLlen.symm ▸ hj_lt) (not_lt.mp hge_v)]
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hIy],
        by wram_simp [hty], Or.inr (by wram_simp [hgo_eq]), by wram_simp; omega,
        fun _ ↦ by wram_simp [hscan_next], fun h ↦ by wram_simp [hgo_eq] at h⟩,
        by wram_simp [μ, hgo_eq]; omega⟩
    · have hj_eq : y.regs regJ = n := by omega
      have hnsv_eq : y.regs regJ = nsv la i := by
        rw [← hscan, nsvScan_of_ge (by omega), hLlen, hj_eq]
      refine ⟨⟨⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩, by wram_simp [hmy], by wram_simp [hIy],
        by wram_simp [hty], Or.inl (by wram_simp), by wram_simp; omega,
        fun h ↦ by wram_simp at h, fun _ ↦ by wram_simp [hnsv_eq]⟩,
        by wram_simp [μ, hgo_eq]⟩
  have hinit_scan : nsvScan la v (i + 1) = nsv la i :=
    (nsv_eq_nsvScan (hLlen.symm ▸ hi)).symm
  obtain ⟨y, hy_exec, hy_inv, hstop⟩ := ExecWithin.loop_invariant Inv μ hbody
    ⟨hbase, rfl, hI, htmp, Or.inr hgo, by omega, fun _ ↦ by simpa [hJ] using hinit_scan,
      fun h ↦ by omega⟩
  have hgo0 : y.regs go = 0 := by
    have hz0 : y.regs zero = 0 := hy_inv.1.2.2.2.2.1
    simp only [Cond.holds_lt, hz0, not_lt, Nat.le_zero] at hstop
    exact hstop
  have hμx : μ x = n - i := by
    simp only [μ, hgo, show ¬ (1 = 0) by decide, ↓reduceIte, hJ]
    omega
  refine ⟨y, hy_exec.mono (by rw [hμx]; omega), hy_inv.1, hy_inv.2.1, hy_inv.2.2.1,
    hy_inv.2.2.2.2.2.2.2 hgo0⟩

private theorem exec_nsvPass {w n : ℕ} {m₀ : ℕ → ℕ} {A isa : List ℕ} {x : Data 16}
    (hw : Fits w (2 * n + 2))
    (hbase : BaseRegs n x) (hmem : HoldsBwtLa m₀ n A isa x.mem) :
    ∃ y, ExecWithin w nsvPassCode x y (11 * n ^ 2 + 12 * n + 3) ∧
      BaseRegs n y ∧
      HoldsBwtLa m₀ n A (laFromIsa isa) y.mem := by
  have hLlen : isa.length = n := hmem.lenLa
  let partArr (k : ℕ) : List ℕ :=
    (List.range n).map fun j ↦
      if j < k then nsv isa j - j else isa[j]?.getD 0
  have hpart_len : ∀ k, (partArr k).length = n := fun k ↦ by simp [partArr]
  have hpart_zero : partArr 0 = isa := by
    refine List.ext_getElem (by simp [hpart_len, hLlen]) fun j hj₁ hj₂ ↦ ?_
    have hjn : j < n := by simpa [hpart_len] using hj₁
    simp [partArr, List.getElem?_eq_getElem (by omega : j < isa.length)]
  have hpart_fin : partArr n = laFromIsa isa := by
    refine List.ext_getElem (by simp [hpart_len, hLlen]) fun j hj₁ hj₂ ↦ ?_
    have hjn : j < n := by simpa [hpart_len] using hj₁
    simp [partArr, getElem_laFromIsa, hjn]
  have hnsv_eq : ∀ k (hk : k < n), nsv (partArr k) k = nsv isa k := by
    intro k hk
    refine nsv_congr_from (by rw [hpart_len, hLlen]) fun j hj hkj ↦ ?_
    have hjn : j < n := by simpa [hpart_len] using hj
    simp only [partArr, List.getElem_map, List.getElem_range, show ¬ (j < k) by omega, ↓reduceIte,
      List.getElem?_eq_getElem (by omega : j < isa.length), Option.getD_some]
  let P (k : ℕ) (y : Data 16) : Prop :=
    BaseRegs n y ∧ HoldsBwtLa m₀ n A (partArr k) y.mem
  have hbody : ∀ y, P (y.regs regI) y → y.regs regI < n →
      ∃ z, ExecWithin w
        (.seq (ram[ addr ← laBase + regI; tmp ← *addr; regJ ← regI + one; go ← #1 ])
          (.seq nsvInnerCode
            (ram[ val ← regJ - regI; addr ← laBase + regI; *addr ← val; regI ← regI + one ])))
        y z (11 * n + 10) ∧ P (y.regs regI + 1) z ∧ z.regs regI = y.regs regI + 1 := by
    intro y hy hlt_n
    obtain ⟨hby, hmy⟩ := hy
    obtain ⟨htb, hlb, hlen, hout, hz, ho⟩ := hby
    have hf_addr : Fits w (n + 2 + y.regs regI) := hw.of_le (by omega)
    have hf_I1 : Fits w (y.regs regI + 1) := hw.of_le (by omega)
    have hread : y.mem (n + 2 + y.regs regI) =
        (partArr (y.regs regI))[y.regs regI]'(by rw [hpart_len]; exact hlt_n) :=
      hmy.readLa (y.regs regI) hlt_n
    refine WP.exists_execWithin ?_
    wram_exec [htb, hlb, hlen, hout, hz, ho, hf_addr, hf_I1, hread,
      hw.of_le (by omega : 1 ≤ 2 * n + 2)]
    wram_call (exec_nsvInner hw
      ⟨by wram_simp [htb], by wram_simp [hlb], by wram_simp [hlen], by wram_simp [hout],
        by wram_simp [hz], by wram_simp [ho]⟩
      (by wram_simp; exact hmy) hlt_n (by wram_simp) (by wram_simp) (by wram_simp [hread])
      (by wram_simp)) with y₁ ⟨hb₁, hm₁, hI₁, hJ₁⟩
    have hf_diff : Fits w (nsv (partArr (y.regs regI)) (y.regs regI) - y.regs regI) := by
      have hle := nsv_le_length (partArr (y.regs regI)) (y.regs regI)
      rw [hpart_len] at hle
      exact hw.of_le (by omega)
    wram_exec [hb₁.2.1, hb₁.2.2.2.2.2, hI₁, hJ₁, hf_addr, hf_I1, hf_diff]
    refine ⟨⟨⟨by wram_simp [hb₁.1], by wram_simp [hb₁.2.1], by wram_simp [hb₁.2.2.1],
      by wram_simp [hb₁.2.2.2.1], by wram_simp [hb₁.2.2.2.2.1], by wram_simp [hb₁.2.2.2.2.2]⟩,
      ?_⟩, by wram_simp [hI₁]⟩
    wram_simp [hm₁]
    have hnext : (partArr (y.regs regI)).set (y.regs regI)
        (nsv (partArr (y.regs regI)) (y.regs regI) - y.regs regI) =
        partArr (y.regs regI + 1) := by
      rw [hnsv_eq (y.regs regI) hlt_n]
      refine List.ext_getElem (by simp [hpart_len]) fun j hj₁ hj₂ ↦ ?_
      have hjn : j < n := by simpa [hpart_len] using hj₂
      by_cases hji : j = y.regs regI
      · subst hji
        simp [partArr, List.getElem_set_self]
      · rw [List.getElem_set_of_ne (Ne.symm hji)]
        simp only [partArr, List.getElem_map, List.getElem_range]
        have heqv : j < y.regs regI ↔ j < y.regs regI + 1 := by omega
        simp only [heqv]
    rw [← hnext]
    exact hmy.setLa hlt_n _
  refine WP.exists_execWithin ?_
  unfold nsvPassCode
  wram_exec [hw.of_le (by omega : 0 ≤ 2 * n + 2)]
  wram_call (ExecWithin.loop_count P (fun y hy ↦ hy.1.2.2.1) hbody (by wram_simp; omega)
    ⟨⟨by wram_simp [hbase.1], by wram_simp [hbase.2.1], by wram_simp [hbase.2.2.1],
      by wram_simp [hbase.2.2.2.1], by wram_simp [hbase.2.2.2.2.1], by wram_simp [hbase.2.2.2.2.2]⟩,
      by wram_simp [hpart_zero]; exact hmem⟩) with y ⟨hy, _⟩
  refine ⟨?_, hy.1, by simpa only [hpart_fin] using hy.2⟩
  wram_simp
  nlinarith

/-! ## End-to-end Word-RAM correctness, quadratic time, and constant extra space -/

/-- **Main Word-RAM execution theorem (`main.tex:501-515`, `main.tex:554-597`)**: for any sentineled
word `T : List ℕ` (with `0` as unique end marker `$` and no alphabet-size parameter `σ`) and any
word width `w` with `Fits w (2 * T.length + 2)`:
1. `bwtLyndonCode` executes from `Data.init T` within `80 * T.length ^ 2` Word-RAM instructions.
2. Input buffer `[0 .. n]` is overwritten **in place** with `bwtLast T`
   (`outputList y.mem 0 = bwtLast T`).
3. Output buffer `[n + 1 .. 2 * n + 1]` holds `lyndonArray T`
   (`outputList y.mem (y.regs WramReg.out) = lyndonArray T`, with `y.regs WramReg.out = n + 1`).
4. **Zero extra memory words** outside `[0 .. 2 * n + 1]` are modified
   (`∀ a, 2 * T.length + 1 < a → y.mem a = (Data.init T : Data 16).mem a`). -/
theorem bwtLyndonCode_exec {w : ℕ} {T : List ℕ} (hT : IsNatSentineled T)
    (hw : Fits w (2 * T.length + 2)) :
    ∃ y, ExecWithin w bwtLyndonCode (.init T) y (80 * T.length ^ 2) ∧
      y.regs WramReg.out = T.length + 1 ∧
      outputList y.mem 0 = bwtLast T ∧
      outputList y.mem (y.regs WramReg.out) = lyndonArray T ∧
      ∀ a, 2 * T.length + 1 < a → y.mem a = (Data.init T : Data 16).mem a := by
  set n := T.length
  have h2 : 2 ≤ n := by simpa using hT.two_le_length
  have hmem0 : (Data.init T : Data 16).mem 0 = n := rfl
  let la₀ := appendixInitLa n
  have hla₀_len : la₀.length = n := length_appendixInitLa n
  have hinit_holds : HoldsBwtLa (Data.init T : Data 16).mem n T la₀
      (Function.update
        (Function.update
          (Function.update (Data.init T : Data 16).mem (n + 1) n)
          (n + 2 + (n - 2)) (n - 1))
        (n + 2 + (n - 1)) (n - 2)) := by
    refine ⟨rfl, hla₀_len, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · intro k hk
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      simp only [Data.init, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
        Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hk : k < T.length), Option.getD_some]
    · intro k hk
      by_cases hk1 : k = n - 1
      · subst hk1
        rw [Function.update_self, getElem_appendixInitLa_last h2]
      · rw [Function.update_of_ne (by omega)]
        by_cases hk2 : k = n - 2
        · subst hk2
          rw [Function.update_self, getElem_appendixInitLa_penult h2]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hzero : (Data.init T : Data 16).mem (n + 2 + k) = 0 := by
            simp only [Data.init, show n + 2 + k ≠ 0 by omega, ↓reduceIte,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by omega : T.length ≤ n + 2 + k - 1), Option.getD_none]
          rw [hzero, getElem_appendixInitLa_of_lt (by omega)]
    · intro a ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  have hinit_inv : ∀ i (hi : i < n), n - 2 ≤ i →
      la₀[i]'(by omega) =
        (n - 2) + (inverseSuffixArray (T.drop (n - 2)))[i - (n - 2)]'(by simp; omega) := by
    have hinv_map := (appendixInitLa_inv hT).2
    intro i hi hge
    have h := hinv_map i (by simpa using hi) (by simpa using hge)
    simpa only [List.length_map, ← List.map_drop, inverseSuffixArray_map_natToWithBot] using h
  refine WP.exists_execWithin ?_
  unfold bwtLyndonCode
  wram_exec [hmem0, hw.of_le (by omega : 0 ≤ 2 * n + 2), hw.of_le (by omega : 1 ≤ 2 * n + 2),
    hw.of_le (by omega : n + 1 ≤ 2 * n + 2), hw.of_le (by omega : n + 2 ≤ 2 * n + 2),
    hw.of_le (by omega : n + 2 + (n - 2) ≤ 2 * n + 2),
    hw.of_le (by omega : n + 2 + (n - 1) ≤ 2 * n + 2)]
  wram_call (exec_outerLoop hT hw
    ⟨by wram_simp [n], by wram_simp [n], by wram_simp [n], by wram_simp [n],
      by wram_simp [n], by wram_simp [n]⟩
    (by wram_simp; exact hinit_holds) hinit_inv) with y₁ ⟨hb₁, hm₁⟩
  wram_call (exec_nsvPass hw hb₁ hm₁) with y₂ ⟨hb₂, hm₂⟩
  refine ⟨by nlinarith, hb₂.2.2.2.1, hm₂.outputList_text, ?_, hm₂.frame⟩
  rw [hb₂.2.2.2.1, hm₂.outputList_la, ← lyndonArray_eq_laFromIsa]

/-- **Halting Word-RAM program certificate (`ExecutesList`)**: for every sentineled word `T : List
ℕ` (`IsNatSentineled T`) and every fitting word width `w` with `Fits w (2 * T.length + 2)`, the
flat 16-register program `bwtLyndonProgram` halts in `≤ 80 * T.length ^ 2 + 1` instructions,
returning `lyndonArray T` at address `T.length + 1` while overwriting `T` in place at address `0`
with `bwtLast T` and leaving all memory outside `[0 .. 2 * T.length + 1]` unchanged. -/
theorem bwtLyndonProgram_computesListInTime :
    bwtLyndonProgram.ComputesListInTime (fun _ T ↦ T)
      (fun T _ ↦ 80 * T.length ^ 2 + 1)
      (fun T w ↦ IsNatSentineled T ∧ Fits w (2 * T.length + 2))
      lyndonArray := by
  refine Code.computesListInTime_program bwtLyndonCode WramReg.out fun T w ⟨hT, hw⟩ _ ↦ ?_
  obtain ⟨y, hy_exec, hout, _, hla, _⟩ := bwtLyndonCode_exec hT hw
  refine ⟨y, hy_exec, hla, ?_⟩
  rw [hout, length_lyndonArray]
  exact hw.of_le (by omega)

/-- Non-degenerate concrete Word-RAM execution witness on `BANANA$` encoded over `ℕ` as
`[2, 1, 3, 1, 3, 1, 0]` (`$ = 0, A = 1, B = 2, N = 3`) at word size `w = 8`. -/
theorem bwtLyndonCode_exec_banana :
    ∃ y, ExecWithin 8 bwtLyndonCode (.init [2, 1, 3, 1, 3, 1, 0]) y (80 * 7 ^ 2) ∧
      y.regs WramReg.out = 8 ∧
      outputList y.mem 0 = bwtLast [2, 1, 3, 1, 3, 1, 0] ∧
      outputList y.mem 8 = lyndonArray [2, 1, 3, 1, 3, 1, 0] ∧
      ∀ a, 15 < a → y.mem a = (Data.init [2, 1, 3, 1, 3, 1, 0] : Data 16).mem a := by
  have hT : IsNatSentineled [2, 1, 3, 1, 3, 1, 0] := by
    rw [isNatSentineled_iff]
    refine ⟨by decide, fun i hi ↦ ?_, fun _ ↦ rfl⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp
  have hw : Fits 8 (2 * ([2, 1, 3, 1, 3, 1, 0] : List ℕ).length + 2) := by
    norm_num [Fits]
  obtain ⟨y, hexec, hout, hbwt, hla, hframe⟩ := bwtLyndonCode_exec hT hw
  rw [hout] at hla
  exact ⟨y, hexec, hout, hbwt, hla, hframe⟩

end Papers.arxiv_2512_20869
