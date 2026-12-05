module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Cavalar, Mika Göös, Artur Riazanov,
   Anastasia Sofronova, Dmitry Sokolov, "Monotone Circuit Complexity of Matching",
   arXiv:2507.16105, https://arxiv.org/abs/2507.16105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.DepthReduction
public import Papers.arxiv_2507_16105.Approximation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorems 2 and 3: Monotone Separations for $\mathsf{L}$ and $\mathsf{AC}^0$

Formalizes Section 3.3 (`s:grigni-sipser`), Theorem 2 (`thm:l`), and Theorem 3 (`thm:ac0`) of
Cavalar, Göös, Riazanov, Sofronova, and Sokolov, *Monotone Circuit Complexity of Matching*
(`arXiv:2507.16105`) under standard Lean axioms.

## Main declarations

- `zeroPadCircuit`, `size_zeroPadCircuit`, `zeroPadCircuit_computes_paddedLanguage`: restricting a
  monotone circuit on $N$ inputs to an $m$-bit prefix ($m \le N$) by wiring trailing coordinates to
  a single `false` constant gate.
- `thm_l_bipartite`: Theorem 2 on square input lengths $M = n^2$ for
  `PaperLib.Complexity.bipartiteOddFactorLanguage`, giving monotone circuit lower bound
  $2^{n^{1/3 - \varepsilon}}$.
- `oddFactorPaddedLanguage`, `oddFactorPaddedLanguage_mem_L`, `thm_l`: Theorem 2 across *all*
  input lengths $N \to \infty$, exhibiting a monotone language in
  `Cslib.Complexity.L Turing.MultiTapeTM.encBits` requiring monotone circuits of size
  $2^{N^{\Omega(1)}}$.
- `ac0OddFactor`, `thm_ac0`, `thm_ac0_witness`: Theorem 3 exhibiting for every $k \in \mathbb{N}$ a
  monotone language in `Cslib.Circuits.Boolean.AC0` requiring monotone circuits of size
  $N^{\Omega(\log^k N)}$.
-/

namespace Papers.arxiv_2507_16105

public section

open PaperLib Cslib Cslib.Circuits

/-! ### 1. Zero-Pad Prefix Restriction of Monotone Circuits -/

private def constFalseCircuit (m : ℕ) : Circuit Monotone.signature m 1 :=
  ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ ↦ .gate 0⟩

private lemma eval_constFalseCircuit (m : ℕ) (z : BitString m) :
    (constFalseCircuit m).eval Monotone.interpretation z = fun _ ↦ false :=
  funext fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rfl

private def padSelect {m N : ℕ} (_hm : m ≤ N) (j : Fin N) : Fin (m + 1) :=
  if hj : j.val < m then Fin.castAdd 1 ⟨j.val, hj⟩ else Fin.last m

/-- Zero-extending an $m$-bit string to $N$ bits (`m ≤ N`). -/
def zeroExtend {m N : ℕ} (_hm : m ≤ N) (z : BitString m) : BitString N :=
  fun j ↦ if hj : j.val < m then z ⟨j.val, hj⟩ else false

/-- Given `m ≤ N` and a monotone circuit `C` on `N` inputs, `zeroPadCircuit hm C` feeds `m` inputs
and a single `.const false` gate into `C`, evaluating `C` on `zeroExtend hm z` with size
`1 + C.size`. -/
def zeroPadCircuit {m N : ℕ} (hm : m ≤ N) (C : Circuit Monotone.signature N 1) :
    Circuit Monotone.signature m 1 :=
  (C.mapInputs (padSelect hm)).comp ((Circuit.id Monotone.signature m).append (constFalseCircuit m))

/-- Gate count of `zeroPadCircuit`. -/
@[simp]
theorem size_zeroPadCircuit {m N : ℕ} (hm : m ≤ N) (C : Circuit Monotone.signature N 1) :
    (zeroPadCircuit hm C).size = 1 + C.size := by
  rfl

/-- Evaluation of `zeroPadCircuit` equals evaluation of `C` on `zeroExtend hm z`. -/
theorem eval_zeroPadCircuit {m N : ℕ} (hm : m ≤ N) (C : Circuit Monotone.signature N 1)
    (z : BitString m) :
    (zeroPadCircuit hm C).eval Monotone.interpretation z =
      C.eval Monotone.interpretation (zeroExtend hm z) := by
  rw [zeroPadCircuit, Circuit.eval_comp, Circuit.eval_mapInputs, Circuit.eval_append,
    Circuit.eval_wiring, eval_constFalseCircuit]
  congr 1
  funext j
  simp only [Function.comp_apply, padSelect, zeroExtend]
  by_cases hj : j.val < m
  · simp only [hj, ↓reduceDIte, Fin.append_left]; rfl
  · have hLast : (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := by ext; simp
    simp [hj, hLast, Fin.append_right]

/-- Restricting a circuit that computes `(paddedLanguage A m hm).slice N` yields a circuit of size
`1 + C.size` computing `A.slice (m N)`. -/
theorem zeroPadCircuit_computes_paddedLanguage {A : Language Bool} {m : ℕ → ℕ}
    (hm : ∀ N, m N ≤ N) {N : ℕ} {C : Circuit Monotone.signature N 1}
    (hC : C.Computes Monotone.interpretation
      (single ((PaperLib.Circuit.paddedLanguage A m hm).slice N))) :
    (zeroPadCircuit (hm N) C).Computes Monotone.interpretation (single (A.slice (m N))) := by
  intro z
  rw [eval_zeroPadCircuit, hC (zeroExtend (hm N) z)]
  funext i
  simp only [single_apply, PaperLib.Circuit.slice_paddedLanguage]
  congr 1
  funext j
  simp [zeroExtend, j.isLt]

/-! ### 2. Theorem 2 (`thm:l`): Monotone Function in $\mathsf{L}$ Requiring $2^{n^{\Omega(1)}}$
Monotone Size -/

/-- **Theorem 2 at square lengths (`thm:l`, `main.tex:82-84, 503-506`)**: the bipartite odd-factor
language belongs to `Cslib.Complexity.L Turing.MultiTapeTM.encBits`, has monotone slices at every
length, and requires monotone circuits of size at least $2^{n^{1/3 - \varepsilon}}$ on $n \times n$
bipartite graphs for every $\varepsilon > 0$. -/
theorem thm_l_bipartite :
    PaperLib.Complexity.bipartiteOddFactorLanguage ∈
      Cslib.Complexity.L Turing.MultiTapeTM.encBits ∧
    (∀ M : ℕ, Monotone (PaperLib.Complexity.bipartiteOddFactorLanguage.slice M)) ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ C : Circuit Monotone.signature (n * n) 1,
        C.Computes Monotone.interpretation
          (single (PaperLib.Complexity.bipartiteOddFactorLanguage.slice (n * n))) →
        (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) ≤ (C.size : ℝ) := by
  refine ⟨PaperLib.Complexity.bipartiteOddFactorLanguage_mem_L,
    fun M ↦ by
      rw [PaperLib.Complexity.slice_bipartiteOddFactorLanguage]
      exact PaperLib.Complexity.monotone_bipartiteOddFactorSlice M,
    fun {ε} hε ↦ ?_⟩
  filter_upwards [thm_main_on_suppD hε] with n hn C hC
  refine hn C fun z hz ↦ ?_
  rw [hC z]
  funext i
  simp only [single_apply, PaperLib.Complexity.slice_bipartiteOddFactorLanguage]
  exact bipartiteOddFactorSlice_eq_bipartitePerfectMatching_on_suppD hz

/-- Square-prefix padded bipartite odd-factor language defined uniformly across all input lengths
$N$ by reading the leading $\lfloor \sqrt{N} \rfloor^2$ bits. -/
noncomputable def oddFactorPaddedLanguage : Language Bool :=
  PaperLib.Circuit.paddedLanguage PaperLib.Complexity.bipartiteOddFactorLanguage
    (fun N ↦ Nat.sqrt N * Nat.sqrt N) (fun N ↦ Nat.sqrt_le N)

section PaddedLogSpace

open Turing Turing.MultiTapeTM

private def bitsLenT' : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [true])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private def flattenBitsT' : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [])
    | true, b => (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma flattenBitsT'_frame (w rest : List Bool) :
    flattenBitsT'.run false (frame w ++ rest) = w ++ flattenBitsT'.run false rest := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simpa [frame_cons, Transducer.run_cons, flattenBitsT'] using ih

private def countTrueT' : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), if b then [true] else [])
  final _ := []
  length_step_le _ b := by cases b <;> simp
  length_final_le _ := by simp

private lemma computableInLogSpace_unaryMul' :
    ComputableInLogSpace (fun p : ℕ × ℕ ↦ p.1 * p.2) (encPair encUnary encUnary) encUnary := by
  have hFlat : ComputableInLogSpace List.flatten (encList encBits) encBits :=
    flattenBitsT'.computableInLogSpace fun xss ↦ by
      induction xss with
      | nil => rfl
      | cons xs xss ih =>
        change xs ++ xss.flatten = flattenBitsT'.run false (frame xs ++ encList encBits xss)
        rw [flattenBitsT'_frame]
        exact congrArg (xs ++ ·) ih
  have hList := PaperLib.Complexity.computableInLogSpace_map_range'
    (ComputableInLogSpace.fst encUnary encUnary)
    (((ComputableInLogSpace.of_eq (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl).comp
      (ComputableInLogSpace.snd encUnary encUnary)).comp
      (ComputableInLogSpace.fst (encPair encUnary encUnary) encUnary))
  refine (hFlat.comp hList).congr fun ⟨a, b⟩ ↦ ?_
  change List.replicate (a * b) true = ((List.range a).map fun _ ↦ List.replicate b true).flatten
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ← ih, List.map_singleton,
      List.flatten_singleton, Nat.succ_mul, List.replicate_add]

private lemma countTrueT'_run_id (bs : List Bool) :
    countTrueT'.run () bs = List.replicate (bs.filter (· == true)).length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [Transducer.run_cons, List.filter_cons]
    cases b
    · change countTrueT'.run () bs = _; simp [ih]
    · change true :: countTrueT'.run () bs = _; simp [ih, List.replicate_succ]

private lemma computableInLogSpace_sqrtSqPrefix :
    ComputableInLogSpace (fun w : List Bool ↦ w.take (Nat.sqrt w.length * Nat.sqrt w.length))
      encBits encBits := by
  have hLen : ComputableInLogSpace List.length encBits encUnary :=
    bitsLenT'.computableInLogSpace fun w ↦ by
      induction w with
      | nil => rfl
      | cons _ w ih => exact congrArg (true :: ·) ih
  have hSub : ComputableInLogSpace (fun p : ℕ × ℕ ↦ p.1 - p.2)
      (encPair encUnary encUnary) encUnary :=
    (ComputableInLogSpace.bitsDrop.comp (ComputableInLogSpace.pair
      ((ComputableInLogSpace.of_eq (encIn := encUnary) (encMid := encBits) fun _ ↦ rfl).comp
        (ComputableInLogSpace.fst encUnary encUnary))
      (ComputableInLogSpace.snd encUnary encUnary))).congr fun ⟨a,
        b⟩ ↦ by simp [List.drop_replicate]
  have hLt : ComputableInLogSpace (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encUnary encUnary) encBool :=
    ((ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) fun b : Bool ↦ !b).comp
      ((ComputableInLogSpace.of_isEmpty (encIn := encUnary)
        (f := fun n ↦ (encUnary n).isEmpty) fun _ ↦ rfl).comp
        (hSub.comp (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encUnary)
          (ComputableInLogSpace.fst encUnary encUnary))))).congr_fun
      fun ⟨a, b⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [show (encUnary (b - a)).isEmpty = decide (b ≤ a) by simp [Nat.sub_eq_zero_iff_le]]
        by_cases h : a < b
        · simp [h, show ¬ b ≤ a by omega]
        · simp [h, show b ≤ a by omega]
  have hk1 := ComputableInLogSpace.unaryAdd (ComputableInLogSpace.snd encUnary encUnary)
    (ComputableInLogSpace.const 1)
  have hSq := computableInLogSpace_unaryMul'.comp (ComputableInLogSpace.pair hk1 hk1)
  have hLe : ComputableInLogSpace (fun p : ℕ × ℕ ↦ decide ((p.2 + 1) * (p.2 + 1) ≤ p.1))
      (encPair encUnary encUnary) encBool :=
    ((ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) fun b : Bool ↦ !b).comp
      (hLt.comp (ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encUnary)
        hSq))).congr_fun fun ⟨M, k⟩ ↦ by
      dsimp only [Function.comp_apply]
      by_cases h : (k + 1) * (k + 1) ≤ M
      · simp [h, show ¬ M < (k + 1) * (k + 1) by omega]
      · simp [h, show M < (k + 1) * (k + 1) by omega]
  have hCount : ComputableInLogSpace (fun bs : List Bool ↦ (bs.filter (· == true)).length)
      encBits encUnary :=
    countTrueT'.computableInLogSpace fun bs ↦ (countTrueT'_run_id bs).symm
  have hSqrt : ComputableInLogSpace Nat.sqrt encUnary encUnary :=
    (hCount.comp (PaperLib.Complexity.computableInLogSpace_mapToBits_range .id hLe)).congr_fun
      fun M ↦ by
        dsimp only [Function.comp_apply]
        rw [List.filter_map, List.length_map]
        have hPred : ((· == true) ∘ fun k ↦ decide ((k + 1) * (k + 1) ≤ M)) =
            fun k ↦ decide (k < Nat.sqrt M) := by
          funext k; simp only [Function.comp_apply, beq_true, decide_eq_decide]
          exact Nat.le_sqrt.symm
        rw [hPred]
        have hRange : ∀ a b : ℕ, b ≤ a →
            ((List.range a).filter fun k ↦ decide (k < b)).length = b := by
          intro a; induction a with
          | zero =>
            intro b hb
            obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb
            rfl
          | succ a ih =>
            intro b hb; rw [List.range_succ, List.filter_append]
            rcases lt_or_eq_of_le hb with hlt | rfl
            · simp [show ¬ a < b by omega, ih b (Nat.lt_succ_iff.mp hlt)]
            · have hAll : ((List.range a).filter fun k ↦ decide (k < a + 1)) = List.range a :=
                List.filter_eq_self.mpr fun k hk ↦ by have := List.mem_range.mp hk; simp; omega
              rw [hAll]; simp
        exact (hRange M (Nat.sqrt M) (Nat.sqrt_le_self M)).symm
  have hn := hSqrt.comp hLen
  have hnSq := computableInLogSpace_unaryMul'.comp (ComputableInLogSpace.pair hn hn)
  exact ComputableInLogSpace.bitsTake' .id hnSq

/-- `oddFactorPaddedLanguage` belongs to deterministic logarithmic space. -/
theorem oddFactorPaddedLanguage_mem_L :
    oddFactorPaddedLanguage ∈ Cslib.Complexity.L Turing.MultiTapeTM.encBits := by
  have hRed : Cslib.Complexity.LogSpaceReducible encBits encBits
      oddFactorPaddedLanguage PaperLib.Complexity.bipartiteOddFactorLanguage := by
    refine ⟨fun w ↦ w.take (Nat.sqrt w.length * Nat.sqrt w.length),
      computableInLogSpace_sqrtSqPrefix, fun w ↦ ?_⟩
    let N := w.length
    let m := Nat.sqrt N * Nat.sqrt N
    have hm : m ≤ N := Nat.sqrt_le N
    have hTakeLen : (w.take m).length = m := List.length_take_of_le hm
    change (w ∈ (oddFactorPaddedLanguage : Language Bool)) ↔
      (w.take m ∈ (PaperLib.Complexity.bipartiteOddFactorLanguage : Language Bool))
    rw [oddFactorPaddedLanguage, PaperLib.Circuit.mem_paddedLanguage,
      PaperLib.Complexity.mem_bipartiteOddFactorLanguage,
      PaperLib.Complexity.slice_bipartiteOddFactorLanguage]
    suffices hEq :
        PaperLib.Complexity.bipartiteOddFactorSlice m
          (fun i ↦ w[Fin.castLE hm i]) =
        PaperLib.Complexity.bipartiteOddFactorSlice (w.take m).length
          (fun x : Fin (w.take m).length ↦ (w.take m)[x]) by
      exact iff_of_eq (congrArg (· = true) hEq)
    have hCast : ∀ (k : ℕ) (l : List Bool) (hk : l.length = k) (f : Fin k → Bool),
        (∀ i : Fin k, f i = l[i.val]'(hk ▸ i.isLt)) →
        PaperLib.Complexity.bipartiteOddFactorSlice k f =
          PaperLib.Complexity.bipartiteOddFactorSlice l.length (fun x : Fin l.length ↦ l[x]) := by
      rintro _ l rfl f hf
      congr 1
      funext i
      simpa using hf i
    refine hCast m (w.take m) hTakeLen _ fun i ↦ ?_
    simp [List.getElem_take]
  exact hRed.mem_L PaperLib.Complexity.bipartiteOddFactorLanguage_mem_L

end PaddedLogSpace

/-- **Theorem 2 (`thm:l`, `main.tex:82-84`)**: there exists a monotone language in
`Cslib.Complexity.L Turing.MultiTapeTM.encBits` requiring monotone circuits of size at least
$2^{N^c}$ ($c > 0$) for all sufficiently large input lengths $N$. -/
theorem thm_l :
    ∃ A : Language Bool,
      A ∈ Cslib.Complexity.L Turing.MultiTapeTM.encBits ∧
      (∀ N : ℕ, Monotone (A.slice N)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
        ∀ C : Circuit Monotone.signature N 1,
          C.Computes Monotone.interpretation (single (A.slice N)) →
          (2 : ℝ) ^ ((N : ℝ) ^ c) ≤ (C.size : ℝ) := by
  refine ⟨oddFactorPaddedLanguage, oddFactorPaddedLanguage_mem_L,
    fun N ↦ PaperLib.Circuit.monotone_slice_paddedLanguage (fun N ↦ Nat.sqrt_le N)
      (thm_l_bipartite.2.1 _),
    1 / 12, by norm_num, ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (thm_l_bipartite.2.2 (show (0 : ℝ) < 1 / 12 by norm_num))
  have hSub : (1 : ℝ) / 3 - 1 / 12 = 1 / 4 := by norm_num
  filter_upwards [Filter.eventually_ge_atTop (max ((N₀ + 1) * (N₀ + 1)) (64 * 4096 ^ 2))]
    with N hN C hC
  set n := Nat.sqrt N
  have hNBig : 64 * 4096 ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hnGeN0 : N₀ ≤ n := by
    have hSqLe : N₀ * N₀ ≤ N :=
      le_trans (Nat.mul_le_mul (Nat.le_succ N₀) (Nat.le_succ N₀)) (le_trans (le_max_left _ _) hN)
    exact Nat.le_sqrt.mpr hSqLe
  have hn1 : 1 ≤ n := Nat.le_sqrt.mpr (by omega)
  have h4nSq : N ≤ 4 * n * n :=
    calc N ≤ (n + 1) * (n + 1) := (Nat.lt_succ_sqrt N).le
      _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * n * n := by ring
  have hPowIneq : 2 ^ 12 * N ≤ n ^ 3 := by
    have hCube : N ^ 3 ≤ 64 * (n ^ 3) ^ 2 :=
      calc N ^ 3 ≤ (4 * n * n) ^ 3 := Nat.pow_le_pow_left h4nSq 3
        _ = 64 * (n ^ 3) ^ 2 := by ring
    have hLower : 64 * (4096 * N) ^ 2 ≤ N ^ 3 :=
      calc 64 * (4096 * N) ^ 2 = (64 * 4096 ^ 2) * N ^ 2 := by ring
        _ ≤ N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hNBig
        _ = N ^ 3 := by ring
    have hSq : (4096 * N) ^ 2 ≤ (n ^ 3) ^ 2 :=
      Nat.le_of_mul_le_mul_left (hLower.trans hCube) (by decide : 0 < 64)
    have hRoot := le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.zero_le _) hSq
    simpa [show (2 ^ 12 : ℕ) = 4096 by norm_num] using hRoot
  have hRealPow12 : (2 * (N : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) ≤
      ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (12 : ℕ) := by
    have hLHS : (2 * (N : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = (2 : ℝ) ^ 12 * (N : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 12 : ℝ)) 12,
        ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    have hRHS : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (12 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 12,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [hLHS, hRHS]
    exact_mod_cast hPowIneq
  have hExpGe : (N : ℝ) ^ (1 / 12 : ℝ) + 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h2Le := le_of_pow_le_pow_left₀ (by omega : 12 ≠ 0) (by positivity) hRealPow12
    have h1Le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
    linarith
  have hPadComputes := zeroPadCircuit_computes_paddedLanguage (fun N ↦ Nat.sqrt_le N) hC
  have hLB := hN₀ n hnGeN0 (zeroPadCircuit (Nat.sqrt_le N) C) hPadComputes
  rw [hSub, size_zeroPadCircuit, Nat.cast_add, Nat.cast_one] at hLB
  have hPow2Ge : 2 * (2 : ℝ) ^ ((N : ℝ) ^ (1 / 12 : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / 4 : ℝ)) :=
    calc 2 * (2 : ℝ) ^ ((N : ℝ) ^ (1 / 12 : ℝ))
        = (2 : ℝ) ^ ((N : ℝ) ^ (1 / 12 : ℝ) + 1) := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hExpGe
  have hPow2Ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) ^ (1 / 12 : ℝ)) :=
    Real.one_le_rpow one_le_two (by positivity)
  linarith

/-! ### 3. Theorem 3 (`thm:ac0`): Monotone Functions in $\mathsf{AC}^0$ Requiring
$N^{\Omega(\log^k N)}$ Monotone Size -/

/-- Polylogarithmic vertex-count parameter $n_k(N) = \min(\lfloor \log_2 N \rfloor^{4(k+1)},
\lfloor \sqrt{N} \rfloor)$ for Theorem 3 (`main.tex:511-515`). -/
def ac0VertexCount (k N : ℕ) : ℕ :=
  min ((Nat.log2 N) ^ (4 * (k + 1))) (Nat.sqrt N)

/-- Edge-count prefix length $m_k(N) = n_k(N)^2 \le N$ for Theorem 3. -/
abbrev ac0PrefixLen (k N : ℕ) : ℕ :=
  ac0VertexCount k N * ac0VertexCount k N

/-- Proof that `ac0PrefixLen k N ≤ N`. -/
theorem ac0PrefixLen_le (k N : ℕ) : ac0PrefixLen k N ≤ N :=
  (Nat.mul_le_mul (Nat.min_le_right _ _) (Nat.min_le_right _ _)).trans (Nat.sqrt_le N)

/-- Polylogarithmically padded bipartite odd-factor language $f_k \in \mathsf{AC}^0$ (`thm:ac0`,
`main.tex:511-515`). -/
noncomputable def ac0OddFactor (k : ℕ) : Language Bool :=
  PaperLib.Circuit.paddedLanguage PaperLib.Complexity.bipartiteOddFactorLanguage
    (ac0PrefixLen k) (ac0PrefixLen_le k)

/-- **Theorem 3 (`thm:ac0`, `main.tex:93-95, 508-516`)**: for every $k \in \mathbb{N}$,
`ac0OddFactor k` is a monotone language in `Cslib.Circuits.Boolean.AC0` requiring monotone circuits
of size at least $N^{c (\log N)^k}$ ($c > 0$) for all sufficiently large $N$. -/
theorem thm_ac0 (k : ℕ) :
    ac0OddFactor k ∈ Cslib.Circuits.Boolean.AC0 ∧
    (∀ N : ℕ, Monotone ((ac0OddFactor k).slice N)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ C : Circuit Monotone.signature N 1,
        C.Computes Monotone.interpretation (single ((ac0OddFactor k).slice N)) →
        (N : ℝ) ^ (c * (Real.log (N : ℝ)) ^ k) ≤ (C.size : ℝ) := by
  have hMemAC0 : ac0OddFactor k ∈ Cslib.Circuits.Boolean.AC0 := by
    refine PaperLib.Circuit.mem_AC0_of_mem_L_padded
      PaperLib.Complexity.bipartiteOddFactorLanguage_mem_L (ac0PrefixLen_le k)
      (c := 1) (d := 8 * (k + 1)) fun N ↦ ?_
    have h1 : ac0VertexCount k N ≤ (Nat.log2 N + 1) ^ (4 * (k + 1)) :=
      (Nat.min_le_left _ _).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    calc ac0PrefixLen k N
        ≤ (Nat.log2 N + 1) ^ (4 * (k + 1)) * (Nat.log2 N + 1) ^ (4 * (k + 1)) :=
          Nat.mul_le_mul h1 h1
      _ = 1 * (Nat.log2 N + 1) ^ (8 * (k + 1)) := by rw [one_mul, ← pow_add]; ring_nf
  have hMono : ∀ N : ℕ, Monotone ((ac0OddFactor k).slice N) := fun N ↦
    PaperLib.Circuit.monotone_slice_paddedLanguage (ac0PrefixLen_le k) (thm_l_bipartite.2.1 _)
  let c : ℝ := 1 / ((2 : ℝ) ^ (k + 2) * (Real.log 2) ^ k)
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcPos : 0 < c := by positivity
  refine ⟨hMemAC0, hMono, c, hcPos, ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (thm_l_bipartite.2.2 (show (0 : ℝ) < 1 / 12 by norm_num))
  have hSub : (1 : ℝ) / 3 - 1 / 12 = 1 / 4 := by norm_num
  let d : ℕ := 4 * (k + 1)
  have hdPos : 1 ≤ d := by dsimp [d]; omega
  let Kd : ℝ := (4 * (d : ℝ) / Real.log 2) ^ d
  let M_thresh : ℕ := max (2 ^ (max N₀ 4)) (Nat.ceil (Kd ^ 4) + 16)
  filter_upwards [Filter.eventually_ge_atTop M_thresh] with N hN C hC
  have hN16 : 16 ≤ N := le_trans (Nat.le_add_left 16 _) (le_trans (le_max_right _ _) hN)
  have hNNe0 : N ≠ 0 := by omega
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLog2GeMax : max N₀ 4 ≤ Nat.log2 N :=
    (Nat.le_log2 hNNe0).mpr (le_trans (le_max_left _ _) hN)
  have hLog2Ge4 : 4 ≤ Nat.log2 N := le_trans (le_max_right _ _) hLog2GeMax
  have hLog2GeN0 : N₀ ≤ Nat.log2 N := le_trans (le_max_left _ _) hLog2GeMax
  have hPowLeSqrt : (Nat.log2 N) ^ d ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.mpr
    have h2PowLe : (2 : ℝ) ^ (Nat.log2 N) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.le_log2 hNNe0).mp le_rfl
    have hLog2RLe : (Nat.log2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) h2PowLe
      rwa [Real.log_pow] at h
    have hδPos : (0 : ℝ) < 1 / (4 * (d : ℝ)) := by positivity
    have hExp := Real.add_one_le_exp (Real.log ((N : ℝ) ^ (1 / (4 * (d : ℝ)))))
    rw [Real.exp_log (Real.rpow_pos_of_pos hNPos _), Real.log_rpow hNPos] at hExp
    have hLogNLe : Real.log (N : ℝ) ≤ 4 * (d : ℝ) * (N : ℝ) ^ (1 / (4 * (d : ℝ))) := by
      have hd4Pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
      have h1 : Real.log (N : ℝ) / (4 * (d : ℝ)) ≤ (N : ℝ) ^ (1 / (4 * (d : ℝ))) := by
        rw [div_eq_inv_mul, ← one_div]; linarith
      exact (div_le_iff₀ hd4Pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hBaseLe : (Nat.log2 N : ℝ) ≤
        (4 * (d : ℝ) / Real.log 2) * (N : ℝ) ^ (1 / (4 * (d : ℝ))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLog2Pos]
      exact hLog2RLe.trans hLogNLe
    have hPow4 : (((Nat.log2 N) ^ d : ℕ) : ℝ) ^ (4 : ℕ) ≤ Kd ^ 4 * (N : ℝ) := by
      push_cast
      calc ((Nat.log2 N : ℝ) ^ d) ^ 4
          ≤ (((4 * (d : ℝ) / Real.log 2) * (N : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ d) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hBaseLe d) 4
        _ = Kd ^ 4 * (((N : ℝ) ^ (1 / (4 * (d : ℝ)))) ^ (4 * d)) := by
            dsimp [Kd]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 4]
        _ = Kd ^ 4 * (N : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _) (4 * d), ← Real.rpow_mul hNPos.le]
            push_cast
            have hne : (4 * (d : ℝ)) ≠ 0 := by positivity
            rw [one_div_mul_cancel hne, Real.rpow_one]
    have hKd4LeN : Kd ^ 4 ≤ (N : ℝ) :=
      (Nat.le_ceil (Kd ^ 4)).trans
        (by exact_mod_cast (Nat.le_add_right _ 16).trans ((le_max_right _ _).trans hN))
    have hSqReal : ((((Nat.log2 N) ^ d * (Nat.log2 N) ^ d : ℕ) : ℝ)) ^ 2 ≤ ((N : ℝ)) ^ 2 := by
      have hLHS : ((((Nat.log2 N) ^ d * (Nat.log2 N) ^ d : ℕ) : ℝ)) ^ 2 =
          (((Nat.log2 N) ^ d : ℕ) : ℝ) ^ (4 : ℕ) := by push_cast; ring
      rw [hLHS]
      exact hPow4.trans (mul_le_mul_of_nonneg_right hKd4LeN hNPos.le) |>.trans_eq (sq (N : ℝ)).symm
    have hLeReal := le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) hNPos.le hSqReal
    exact_mod_cast hLeReal
  have hnEq : ac0VertexCount k N = (Nat.log2 N) ^ d := Nat.min_eq_left hPowLeSqrt
  have hnGeN0 : N₀ ≤ ac0VertexCount k N := by
    rw [hnEq]
    exact hLog2GeN0.trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  have hPadComputes := zeroPadCircuit_computes_paddedLanguage (ac0PrefixLen_le k) hC
  have hLB := hN₀ (ac0VertexCount k N) hnGeN0 (zeroPadCircuit (ac0PrefixLen_le k N) C) hPadComputes
  rw [hSub, size_zeroPadCircuit, Nat.cast_add, Nat.cast_one] at hLB
  have hRpowQuarter : ((ac0VertexCount k N : ℝ) ^ (1 / 4 : ℝ)) =
      (Nat.log2 N : ℝ) ^ (k + 1) := by
    rw [hnEq, Nat.cast_pow, ← Real.rpow_natCast (Nat.log2 N : ℝ) d,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hExpEq : (d : ℝ) * (1 / 4 : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      dsimp [d]; push_cast; ring
    rw [hExpEq, Real.rpow_natCast]
  rw [hRpowQuarter] at hLB
  have hNLtPow : N < 2 ^ (Nat.log2 N + 1) :=
    not_le.mp ((Nat.le_log2 hNNe0).not.mp (Nat.not_le.mpr (Nat.lt_succ_self _)))
  have hNLePow2Log : (N : ℝ) ≤ (2 : ℝ) ^ (2 * Nat.log2 N) := by
    have hNat : N ≤ 2 ^ (2 * Nat.log2 N) :=
      hNLtPow.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast hNat
  have hLogNUpper : Real.log (N : ℝ) ≤ 2 * (Nat.log2 N : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hNPos hNLePow2Log
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hLogNLower : 4 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN16
    have h := Real.log_le_log (by positivity) h16
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hDivLeLog2 : Real.log (N : ℝ) / (2 * Real.log 2) ≤ (Nat.log2 N : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hPowK1 : (Real.log (N : ℝ)) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) * (Real.log 2) ^ (k + 1)) ≤
      (Nat.log2 N : ℝ) ^ (k + 1) := by
    have h := pow_le_pow_left₀ (by positivity) hDivLeLog2 (k + 1)
    rwa [div_pow, mul_pow] at h
  have h2cLe : 2 * c * (Real.log (N : ℝ)) ^ (k + 1) ≤
      (Nat.log2 N : ℝ) ^ (k + 1) * Real.log 2 := by
    have hMul := mul_le_mul_of_nonneg_right hPowK1 hLog2Pos.le
    have hEq : 2 * c * (Real.log (N : ℝ)) ^ (k + 1) =
        (Real.log (N : ℝ)) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) * (Real.log 2) ^ (k + 1)) *
          Real.log 2 := by
      dsimp [c]
      have hne : Real.log 2 ≠ 0 := hLog2Pos.ne'
      rw [pow_succ (Real.log 2) k, pow_succ (2 : ℝ) (k + 1)]
      field_simp
    exact hEq.trans_le hMul
  have hcGeLog2 : Real.log 2 ≤ c * (Real.log (N : ℝ)) ^ (k + 1) := by
    have hPowLower : (4 * Real.log 2) ^ (k + 1) ≤ (Real.log (N : ℝ)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) hLogNLower (k + 1)
    have hMul := mul_le_mul_of_nonneg_left hPowLower hcPos.le
    refine le_trans ?_ hMul
    dsimp [c]
    have hne : Real.log 2 ≠ 0 := hLog2Pos.ne'
    have h4Pow : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1; omega
    have h2kGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    rw [mul_pow, h4Pow, pow_succ (Real.log 2) k]
    have hEq : 1 / ((2 : ℝ) ^ (k + 2) * (Real.log 2) ^ k) *
        ((2 : ℝ) ^ k * (2 : ℝ) ^ (k + 2) * ((Real.log 2) ^ k * Real.log 2)) =
        (2 : ℝ) ^ k * Real.log 2 := by field_simp
    rw [hEq]
    nlinarith
  have hLogIneq : Real.log (2 * (N : ℝ) ^ (c * (Real.log (N : ℝ)) ^ k)) ≤
      Real.log ((2 : ℝ) ^ ((Nat.log2 N : ℝ) ^ (k + 1))) := by
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hNPos _).ne',
      Real.log_rpow hNPos, Real.log_rpow zero_lt_two,
      show c * (Real.log (N : ℝ)) ^ k * Real.log (N : ℝ) =
        c * (Real.log (N : ℝ)) ^ (k + 1) by rw [pow_succ]; ring]
    linarith
  have hTwoMulLe : 2 * (N : ℝ) ^ (c * (Real.log (N : ℝ)) ^ k) ≤
      (2 : ℝ) ^ ((Nat.log2 N : ℝ) ^ (k + 1)) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hLogIneq
  have hRpowGe1 : (1 : ℝ) ≤ (N : ℝ) ^ (c * (Real.log (N : ℝ)) ^ k) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega))
      (mul_nonneg hcPos.le (pow_nonneg (by linarith) k))
  linarith

/-- Non-vacuity witness for `ac0OddFactor k`: at input length $N = 16$ and $k = 0$,
`ac0VertexCount 0 16 = 4`, `[true, ...]` (all-ones) is accepted while all-zeros is rejected. -/
theorem thm_ac0_witness :
    (ac0OddFactor 0).slice 16 (fun _ ↦ true) = true ∧
    (ac0OddFactor 0).slice 16 (fun _ ↦ false) = false := by
  have hLog16 : Nat.log2 16 = 4 := by decide
  have hSqrt16 : Nat.sqrt 16 = 4 := Nat.sqrt_eq 4
  have hv : ac0VertexCount 0 16 = 4 := by
    simp [ac0VertexCount, hLog16, hSqrt16]
  have hp : ac0PrefixLen 0 16 = 4 * 4 := by simp [ac0PrefixLen, hv]
  simp only [ac0OddFactor, PaperLib.Circuit.slice_paddedLanguage,
    PaperLib.Complexity.slice_bipartiteOddFactorLanguage]
  have hTrue : PaperLib.Complexity.bipartiteOddFactorSlice (ac0PrefixLen 0 16)
      (fun _ ↦ true) = true := by
    rw [hp, ← oddBipartiteBool_graph_eq_bipartiteOddFactorSlice]
    refine oddBipartiteBool_eq_true_of_matchBool ((matchBool_eq_true_iff 4 _).mpr ⟨1, fun _ ↦ rfl⟩)
  have hFalse : PaperLib.Complexity.bipartiteOddFactorSlice (ac0PrefixLen 0 16)
      (fun _ ↦ false) = false := by
    rw [hp, ← oddBipartiteBool_graph_eq_bipartiteOddFactorSlice]
    by_contra hT
    have hOdd := (oddBipartiteBool_eq_true_iff 4 _).mp (Bool.eq_true_of_not_eq_false hT)
    rw [PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card] at hOdd
    let G := PaperLib.Complexity.bipartiteMatrixGraph
      (BipartiteMatching.graph (fun _ : Fin (4 * 4) ↦ false))
    have hSupp : (G.connectedComponentMk (.inl 0)).supp = {.inl 0} := by
      ext v
      simp only [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff,
        _root_.SimpleGraph.ConnectedComponent.eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨w⟩ ↦ ?_, fun hv ↦ hv ▸ .refl _⟩
      cases w with
      | nil => rfl
      | @cons _ b _ hadj _ =>
        rcases v with _ | _ <;> rcases b with _ | _ <;>
          simp [G, BipartiteMatching.graph] at hadj
    have hEv := hOdd (G.connectedComponentMk (.inl 0))
    rw [hSupp, Nat.card_coe_set_eq, Set.ncard_singleton] at hEv
    exact absurd hEv (by decide)
  exact ⟨hTrue, hFalse⟩

end

end Papers.arxiv_2507_16105
