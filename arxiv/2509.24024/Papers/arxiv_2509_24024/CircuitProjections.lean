module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ModGates

import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FunProp

/-!
# Constant-Depth Circuit Projections and Modular Lower Bounds

This module provides two circuit-complexity tools used for Corollary 1 (`Straubing`) and Corollary 4
(`BarringtonBridge`):

## Main definitions

- `ProjLit`: projection literals (constant `true`/`false`, positive input, negated input).
- `modPredSlice`: modular Hamming-weight predicates `weight(x) % q ∈ S`.

## Main results

- `constDepth_of_projection`: closure of `ConstDepth I` (over any basis containing `Unbounded`,
  including `AC⁰` and `TC⁰`) under polynomial-length literal projections.
- `modPredSlice_notMem_AC0`, `modGate_notMem_AC0`: non-trivial modular predicates and `MOD_q`
  (`q ≥ 2`) lie outside `AC⁰`.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString

/-! ### Literal projections in `ConstDepth` -/

/-- A projection literal on `n` Boolean inputs: a constant, an input bit, or a negated input bit. -/
inductive ProjLit (n : ℕ) : Type
  /-- Constant Boolean value `b`. -/
  | const (b : Bool) : ProjLit n
  /-- Positive input variable `x i`. -/
  | pos (i : Fin n) : ProjLit n
  /-- Negated input variable `!x i`. -/
  | neg (i : Fin n) : ProjLit n

/-- Evaluate a projection literal on `x : BitString n`. -/
@[expose]
def ProjLit.eval {n : ℕ} : ProjLit n → BitString n → Bool
  | .const b, _ => b
  | .pos i, x => x i
  | .neg i, x => !x i

/-- Realize a projection literal as a 1-output circuit of size `≤ 1` and depth `≤ 1` over any basis
containing `Unbounded`. -/
def ProjLit.toCircuit {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ} :
    ProjLit n → Circuit σ n 1
  | .const b => Unbounded.constCircuit φ b
  | .pos i => Circuit.wiring σ (fun _ : Fin 1 => i)
  | .neg i => Unbounded.notCircuit φ (Circuit.wiring σ (fun _ : Fin 1 => i))

private theorem ProjLit.eval_toCircuit {σ : Signature} {I : Interpretation σ Bool}
    (φ : Unbounded.signature.Hom σ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    (l : ProjLit n) (x : BitString n) :
    (l.toCircuit φ).eval I x 0 = l.eval x := by
  cases l with
  | const b => exact Unbounded.eval_constCircuit b x 0
  | pos i => simp [toCircuit, eval, Circuit.eval_wiring]
  | neg i => simp [toCircuit, eval, Unbounded.eval_notCircuit, Circuit.eval_wiring]

private theorem ProjLit.size_toCircuit_le {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ}
    (l : ProjLit n) : (l.toCircuit φ).size ≤ 1 := by
  cases l with
  | const b => simp [toCircuit, Unbounded.size_constCircuit]
  | pos i => simp [toCircuit, Circuit.size_wiring]
  | neg i => simp [toCircuit, Unbounded.size_notCircuit, Circuit.size_wiring]

private theorem ProjLit.depth_toCircuit_le {σ : Signature} (φ : Unbounded.signature.Hom σ) {n : ℕ}
    (l : ProjLit n) : (l.toCircuit φ).depth ≤ 1 := by
  cases l with
  | const b => exact Unbounded.depth_constCircuit_le (φ := φ) b
  | pos i => simp [toCircuit, Circuit.depth_wiring]
  | neg i =>
    exact (Unbounded.depth_notCircuit_le (φ := φ) _).trans (by simp [Circuit.depth_wiring])

/-- Closure of `ConstDepth I` (over any basis containing `Unbounded`, including `AC⁰` and `TC⁰`)
under polynomial-length literal projections. -/
theorem constDepth_of_projection {σ : Signature} {I : Interpretation σ Bool}
    (φ : Unbounded.signature.Hom σ) [φ.Preserves Unbounded.interpretation I]
    {L L' : Language Bool} (hL : L ∈ ConstDepth I)
    {m : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (f : (n : ℕ) → Fin (m n) → ProjLit n)
    (hslice : ∀ n x, L'.slice n x = L.slice (m n) (fun j => (f n j).eval x)) :
    L' ∈ ConstDepth I := by
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.mp hL
  refine ConstDepth.mem_iff.mpr ⟨d + 1, fun n => s (m n) + m n, ?_, fun n => ?_⟩
  · exact (hs.comp hm).add hm
  · obtain ⟨C, hCc, hCd, hCs⟩ := hC (m n)
    let P : Circuit σ n (m n) := Circuit.pi fun j => (f n j).toCircuit φ
    refine ⟨C.comp P, ?_, ?_, ?_⟩
    · intro x
      funext o
      rw [Circuit.eval_comp, hCc (P.eval I x)]
      simp only [single_apply, P, Circuit.eval_pi]
      rw [hslice n x]
      congr 1
      funext j
      exact ProjLit.eval_toCircuit φ (f n j) x
    · have hPd : P.depth ≤ 1 :=
        Circuit.depth_pi_le _ fun j => ProjLit.depth_toCircuit_le φ (f n j)
      have hcomp := Circuit.depthWith_comp_le (cost := 1) C P
      simp only [Circuit.depthWith_one] at hcomp
      omega
    · rw [Circuit.size_comp, Circuit.size_pi]
      have hPs : ∑ j : Fin (m n), ((f n j).toCircuit φ).size ≤ m n := by
        calc ∑ j : Fin (m n), ((f n j).toCircuit φ).size
            ≤ ∑ _j : Fin (m n), 1 :=
              Finset.sum_le_sum fun j _ => ProjLit.size_toCircuit_le φ (f n j)
          _ = m n := by simp
      dsimp only
      omega

/-! ### Non-trivial modular predicates are outside `AC⁰` -/

/-- Modular Hamming-weight predicate on `n`-bit strings: `weight(x) % q ∈ S`. -/
@[expose]
noncomputable def modPredSlice (q : ℕ) (S : Set ℕ) (n : ℕ) (x : BitString n) : Bool :=
  have := Classical.decPred (· ∈ S)
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % q ∈ S)

private theorem card_filter_true_fill_eq {n : ℕ} (ρ : PartialAssignment (Fin n))
    (A : Finset (Fin n)) (hA : A ⊆ ρ.free) :
    (Finset.univ.filter fun i => ρ.fill (fun j => decide (j ∈ A)) i = true).card =
      (Finset.univ.filter fun i => ρ.fill (fun _ => false) i = true).card + A.card := by
  let F0 := Finset.univ.filter fun i : Fin n => ρ.fill (fun _ => false) i = true
  have hdisj : Disjoint F0 A := by
    rw [Finset.disjoint_left]
    intro i hi0 hiA
    have hρ : ρ i = none := PartialAssignment.mem_free.mp (hA hiA)
    have ht : ρ.fill (fun _ => false) i = true := (Finset.mem_filter.mp hi0).2
    simp [PartialAssignment.fill, hρ] at ht
  have heq : (Finset.univ.filter fun i => ρ.fill (fun j => decide (j ∈ A)) i = true) = F0 ∪ A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F0]
    cases hρ : ρ i with
    | none => simp [PartialAssignment.fill, hρ]
    | some b =>
      have hnotA : i ∉ A := fun hiA => by
        have := PartialAssignment.mem_free.mp (hA hiA)
        rw [hρ] at this
        simp at this
      simp [PartialAssignment.fill, hρ, hnotA]
  rw [heq, Finset.card_union_of_disjoint hdisj]

private theorem card_filter_true_update_true {n : ℕ} (y : BitString n) (j : Fin n)
    (hj : y j = false) :
    (Finset.univ.filter fun i => Function.update y j true i = true).card =
      (Finset.univ.filter fun i => y i = true).card + 1 := by
  let Fy := Finset.univ.filter fun i : Fin n => y i = true
  have hjnot : j ∉ Fy := by simp [Fy, hj]
  have heq : (Finset.univ.filter fun i => Function.update y j true i = true) = insert j Fy := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fy]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [Function.update, hne]
  rw [heq, Finset.card_insert_of_notMem hjnot]

/-- Any non-trivial modular Hamming-weight predicate (`r ∈ S ↔ (r+1) % q ∉ S`) is not `s`-shallow
under any partial assignment leaving at least `s + q` free bits. -/
private theorem not_shallow_modPredSlice {q : ℕ} (hq : 2 ≤ q) {S : Set ℕ} {r : ℕ} (hr : r < q)
    (hflip : (r ∈ S) ↔ ((r + 1) % q ∉ S)) {n s : ℕ} {ρ : PartialAssignment (Fin n)}
    (hfree : s + q ≤ ρ.free.card) :
    ¬ Shallow s ρ (modPredSlice q S n) := by
  classical
  intro hsh
  let w0 := (Finset.univ.filter fun i : Fin n => ρ.fill (fun _ => false) i = true).card
  let k := (r + q - w0 % q) % q
  have hk_lt : k < q := Nat.mod_lt _ (by omega)
  have hmod_r : (w0 + k) % q = r := by
    have hlt1 : w0 % q < q := Nat.mod_lt _ (by omega)
    have hadd : w0 % q + (r + q - w0 % q) = r + q := by omega
    calc (w0 + k) % q
        = (w0 % q + k % q) % q := Nat.add_mod w0 k q
      _ = (w0 % q + (r + q - w0 % q) % q) % q := by rw [Nat.mod_eq_of_lt hk_lt]
      _ = (w0 % q + (r + q - w0 % q)) % q := by rw [Nat.add_mod_mod]
      _ = (r + q) % q := by rw [hadd]
      _ = r % q := Nat.add_mod_right r q
      _ = r := Nat.mod_eq_of_lt hr
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (le_trans (le_of_lt hk_lt)
    (le_trans (Nat.le_add_left q s) hfree))
  let x0 : BitString n := fun i => decide (i ∈ A)
  let y0 : BitString n := ρ.fill x0
  have hw_y0 : (Finset.univ.filter fun i => y0 i = true).card = w0 + k := by
    rw [← hAcard]; exact card_filter_true_fill_eq ρ A hAsub
  have hcompl : (ρ.free \ A).card ≤
      DecisionTree.complexity (fun x => modPredSlice q S n (ρ.fill x)) := by
    refine DecisionTree.card_le_complexity_of_forall_update_ne (x := x0) fun j hj => ?_
    obtain ⟨hjfree, hjnotA⟩ := Finset.mem_sdiff.mp hj
    have hρj : ρ j = none := PartialAssignment.mem_free.mp hjfree
    have hx0j : x0 j = false := by simp [x0, hjnotA]
    have hy0j : y0 j = false := by simp [y0, hρj, hx0j]
    have hfill_upd : ρ.fill (Function.update x0 j (!x0 j)) = Function.update y0 j true := by
      funext i
      rcases eq_or_ne i j with rfl | hne
      · simp [y0, hρj, hx0j]
      · simp [y0, PartialAssignment.fill, Function.update, hne]
    rw [hfill_upd]
    have hw_upd : (Finset.univ.filter fun i => Function.update y0 j true i = true).card =
        w0 + k + 1 := by
      rw [card_filter_true_update_true y0 j hy0j, hw_y0]
    have hmod_upd : (w0 + k + 1) % q = (r + 1) % q := by
      rw [Nat.add_mod (w0 + k) 1 q, hmod_r, Nat.add_mod_mod]
    change modPredSlice q S n (Function.update y0 j true) ≠ modPredSlice q S n y0
    simp only [modPredSlice, hw_upd, hmod_upd, hw_y0, hmod_r]
    intro heq
    have hiff : ((r + 1) % q ∈ S) ↔ (r ∈ S) := by
      simpa [decide_eq_decide] using heq
    exact (hflip.mp (hiff.mp (by tauto))) (by tauto)
  have hsdiff : s + 1 ≤ (ρ.free \ A).card := by
    rw [Finset.card_sdiff_of_subset hAsub, hAcard]
    omega
  have hlt_s : DecisionTree.complexity (fun x => modPredSlice q S n (ρ.fill x)) < s := hsh
  omega

private theorem two_pow_le_size_of_computes_modPredSlice {q : ℕ} (hq : 2 ≤ q) {S : Set ℕ}
    {r : ℕ} (hr : r < q) (hflip : (r ∈ S) ↔ ((r + 1) % q ∉ S))
    {n s : ℕ} {C : Circuit Unbounded.signature n 1}
    (hC : C.Computes Unbounded.interpretation (single (modPredSlice q S n)))
    (hs : 2 ≤ s) (hn : (s + q) * (16 * s + 1) ^ C.depth ≤ n) :
    2 ^ s ≤ C.size := by
  by_contra! hS
  set ℓ := n / (16 * s + 1) ^ C.depth
  have hn' : s * (16 * s + 1) ^ C.depth ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right s q)).trans hn
  have h := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hn'
    C.depth le_rfl
  have hW : 0 < (PartialAssignment.withFree (Fin n) ℓ).card := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (by positivity)
  have hlt : (Finset.filter (fun ρ => ∃ k, C.program.depths k ≤ C.depth ∧
      ¬ Shallow s ρ fun x => C.program.eval Unbounded.interpretation x k)
      (PartialAssignment.withFree (Fin n) ℓ)).card <
      (PartialAssignment.withFree (Fin n) ℓ).card :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ s) (h.trans_lt
      (Nat.mul_lt_mul_of_pos_right ((Finset.card_filter_le _ _).trans_lt (by simpa using hS)) hW))
  obtain ⟨ρ, hρ, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hout := Unbounded.shallow_output hs fun k hk =>
    by_contra fun hdeep => hgood (Finset.mem_filter.mpr ⟨hρ, k, hk, hdeep⟩)
  have hfn : (fun x => C.program.trace Unbounded.interpretation x (C.outputs 0)) =
      modPredSlice q S n :=
    funext fun x => congrFun (hC x) 0
  rw [hfn] at hout
  have hfree : s + q ≤ ρ.free.card := by
    rw [PartialAssignment.mem_withFree.mp hρ]
    exact Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hn
  exact not_shallow_modPredSlice hq hr hflip hfree hout

/-- Every non-trivial modular Hamming-weight predicate (`q ≥ 2`, `r < q`,
`r ∈ S ↔ (r + 1) % q ∉ S`) lies outside `AC⁰`. -/
theorem modPredSlice_notMem_AC0 {q : ℕ} (hq : 2 ≤ q) {S : Set ℕ} {r : ℕ} (hr : r < q)
    (hflip : (r ∈ S) ↔ ((r + 1) % q ∉ S)) :
    Language.ofSlices (modPredSlice q S) ∉ AC0 := by
  intro h
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.mp h
  have hpoly : PolynomiallyBounded fun s => size ((s + q) * (16 * s + 1) ^ d) :=
    hsize.comp (by fun_prop)
  obtain ⟨s, hlt, hs⟩ := (hpoly.eventually_lt_two_pow.and (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨C, hCcomp, hCdepth, hCsize⟩ := hC ((s + q) * (16 * s + 1) ^ d)
  rw [Language.slice_ofSlices] at hCcomp
  have hge := two_pow_le_size_of_computes_modPredSlice hq hr hflip hCcomp hs
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hCdepth))
  omega

/-- For every `q ≥ 2`, the `MOD_q` language lies outside `AC⁰`. -/
theorem modGate_notMem_AC0 {q : ℕ} (hq : 2 ≤ q) :
    Language.ofSlices (modGate q) ∉ AC0 := by
  have heq : modGate q = modPredSlice q { m : ℕ | m ≠ 0 } := by
    funext n x
    simp [modGate, modPredSlice]
  rw [heq]
  exact modPredSlice_notMem_AC0 hq (r := 0) (by omega)
    (by simp [Nat.mod_eq_of_lt (show 1 < q by omega)])

theorem ProjLit.eval_const {n : ℕ} (b : Bool) (x : BitString n) :
    (ProjLit.const b).eval x = b := rfl

theorem ProjLit.eval_pos {n : ℕ} (i : Fin n) (x : BitString n) :
    (ProjLit.pos i).eval x = x i := rfl

theorem ProjLit.eval_neg {n : ℕ} (i : Fin n) (x : BitString n) :
    (ProjLit.neg i).eval x = !x i := rfl

theorem modPredSlice_eq_decide (q : ℕ) (S : Set ℕ) (n : ℕ) (x : BitString n) :
    modPredSlice q S n x = by
      have := Classical.decPred (· ∈ S)
      exact decide ((Finset.univ.filter fun i : Fin n => x i = true).card % q ∈ S) := rfl

end Papers.arxiv_2509_24024
