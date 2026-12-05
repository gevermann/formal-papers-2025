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

public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import Papers.arxiv_2509_24024.Defs

import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.Threshold
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2509_24024.MurogaLTF

/-!
# Circuit Upper Bound for Average Hard Attention Transformers (Theorem 3)

This module proves **Theorem 3** of `arXiv:2509.24024` (`main.tex:637-639`): every language over
`Bool` recognized by an Average Hard Attention Transformer (AHAT) with arbitrary position
embeddings — unmasked, strict-future-masked, mixed-masking, or with piecewise-linear score bias —
belongs to `Cslib.Circuits.Boolean.TC0`.

The proof represents each layer's sequence of real vectors `Fin (n + 1) → Fin r → ℝ` as real
linear combinations of a shared polynomial-size pool of constant-depth `Threshold` circuit wires
(`SeqRep`), using Muroga's constant-depth real-LTF threshold circuit theorem
(`MurogaLTF.exists_threshold_circuit_of_real_ltf`) for every `ReLU` sign test, every pairwise
attention score comparison, and the final acceptance threshold.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PiecewiseLinear

/-! ### Threshold circuit combinators -/

private def aWire {m : ℕ} (i : Fin m) : Circuit Threshold.signature m 1 :=
  Circuit.wiring Threshold.signature (fun _ => i)

private def aConst (m : ℕ) (b : Bool) : Circuit Threshold.signature m 1 :=
  Unbounded.constCircuit Threshold.ofUnbounded b

private def aNot {m : ℕ} (C : Circuit Threshold.signature m 1) :
    Circuit Threshold.signature m 1 :=
  Unbounded.notCircuit Threshold.ofUnbounded C

private def aGe {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ) :
    Circuit Threshold.signature m 1 :=
  (Circuit.oneGate (σ := Threshold.signature) (.threshold k t) id).comp (Circuit.pi cs)

private def aAnd {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) :
    Circuit Threshold.signature m 1 :=
  aGe cs k

private def aEqCount {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ) :
    Circuit Threshold.signature m 1 :=
  aAnd ![aGe cs t, aNot (aGe cs (t + 1))]

private theorem eval_aConst (m : ℕ) (b : Bool) (x : BitString m) :
    (aConst m b).eval Threshold.interpretation x 0 = b :=
  Unbounded.eval_constCircuit b x 0

private theorem eval_aNot {m : ℕ} (C : Circuit Threshold.signature m 1) (x : BitString m) :
    (aNot C).eval Threshold.interpretation x 0 = !C.eval Threshold.interpretation x 0 :=
  Unbounded.eval_notCircuit C x 0

private theorem eval_aGe {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ)
    (x : BitString m) :
    (aGe cs t).eval Threshold.interpretation x 0 =
      decide (t ≤ ∑ i : Fin k, ((cs i).eval Threshold.interpretation x 0).toNat) := by
  simp only [aGe, Circuit.eval_comp, Circuit.eval_oneGate, Threshold.interpretation_threshold,
    id_eq, Circuit.eval_pi, threshold, BitString.weight_eq_sum_toNat]

private theorem eval_aAnd {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1)
    (x : BitString m) :
    (aAnd cs).eval Threshold.interpretation x 0 =
      decide (∀ i : Fin k, (cs i).eval Threshold.interpretation x 0 = true) := by
  rw [aAnd, eval_aGe]
  apply decide_eq_decide.mpr
  constructor
  · intro h i
    by_contra hne
    have hfalse : (cs i).eval Threshold.interpretation x 0 = false := Bool.eq_false_iff.mpr hne
    have hlt : (∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat) < k := by
      calc ∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat
          < ∑ _j : Fin k, 1 := Finset.sum_lt_sum
              (fun j _ => by cases (cs j).eval Threshold.interpretation x 0 <;> simp)
              ⟨i, Finset.mem_univ i, by simp [hfalse]⟩
        _ = k := by simp
    omega
  · intro hall
    have hsum : (∑ j : Fin k, ((cs j).eval Threshold.interpretation x 0).toNat) = k := by
      simp_rw [hall]; simp
    omega

private theorem eval_aEqCount {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ)
    (x : BitString m) :
    (aEqCount cs t).eval Threshold.interpretation x 0 =
      decide ((∑ i : Fin k, ((cs i).eval Threshold.interpretation x 0).toNat) = t) := by
  simp only [aEqCount, eval_aAnd, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_aNot, eval_aGe]
  apply decide_eq_decide.mpr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem size_aConst (m : ℕ) (b : Bool) : (aConst m b).size = 1 :=
  Unbounded.size_constCircuit (φ := Threshold.ofUnbounded) b

private theorem depth_aConst_le (m : ℕ) (b : Bool) : (aConst m b).depth ≤ 1 :=
  Unbounded.depth_constCircuit_le (φ := Threshold.ofUnbounded) b

private theorem size_aNot {m : ℕ} (C : Circuit Threshold.signature m 1) :
    (aNot C).size = C.size + 1 :=
  Unbounded.size_notCircuit (φ := Threshold.ofUnbounded) C

private theorem depth_aNot_le {m : ℕ} (C : Circuit Threshold.signature m 1) :
    (aNot C).depth ≤ C.depth + 1 :=
  Unbounded.depth_notCircuit_le (φ := Threshold.ofUnbounded) C

private theorem size_aGe {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ) :
    (aGe cs t).size = (∑ i, (cs i).size) + 1 := by
  simp [aGe, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]

private theorem depth_aGe_le {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ)
    {D : ℕ} (h : ∀ i, (cs i).depth ≤ D) : (aGe cs t).depth ≤ D + 1 := by
  dsimp only [aGe]
  have h1 := Circuit.depthWith_comp_le (cost := 1)
    (Circuit.oneGate (σ := Threshold.signature) (.threshold k t) id) (Circuit.pi cs)
  simp only [Circuit.depthWith_one, Circuit.depth_oneGate] at h1
  have h2 := Circuit.depth_pi_le cs h
  omega

private theorem size_aAnd {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) :
    (aAnd cs).size = (∑ i, (cs i).size) + 1 :=
  size_aGe cs k

private theorem depth_aAnd_le {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) {D : ℕ}
    (h : ∀ i, (cs i).depth ≤ D) : (aAnd cs).depth ≤ D + 1 :=
  depth_aGe_le cs k h

private theorem size_aEqCount {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ) :
    (aEqCount cs t).size = 2 * (∑ i, (cs i).size) + 4 := by
  simp only [aEqCount, size_aAnd, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    size_aNot, size_aGe]
  ring

private theorem depth_aEqCount_le {m k : ℕ} (cs : Fin k → Circuit Threshold.signature m 1) (t : ℕ)
    {D : ℕ} (h : ∀ i, (cs i).depth ≤ D) : (aEqCount cs t).depth ≤ D + 3 :=
  depth_aAnd_le _ fun r => by
    fin_cases r
    · exact (depth_aGe_le cs t h).trans (by omega)
    · exact (depth_aNot_le _).trans (by have := depth_aGe_le cs (t + 1) h; omega)

/-! ### Shared-pool linear representations of real vector sequences -/

/-- A shared-pool linear representation of a sequence of `N` vectors in `ℝ^r` depending on a
`BitString n`: each coordinate is a real linear combination of the `M` Boolean outputs of a
`Threshold` circuit `circ`. -/
private structure SeqRep (n N r : ℕ) where
  M : ℕ
  circ : Circuit Threshold.signature n M
  coeff : Fin N → Fin r → Fin M → ℝ

private noncomputable def SeqRep.eval {n N r : ℕ} (R : SeqRep n N r)
    (x : BitString n) (p : Fin N) (c : Fin r) : ℝ :=
  ∑ t : Fin R.M, R.coeff p c t *
    (if R.circ.eval Threshold.interpretation x t then (1 : ℝ) else 0)

/-- A family of real vector sequences `Fin (N n) → Fin r → ℝ` admits constant-depth
polynomial-size shared-pool linear representations. -/
private def SeqPolyFamily {r : ℕ} (N : ℕ → ℕ)
    (f : ∀ n : ℕ, BitString n → Fin (N n) → Fin r → ℝ) : Prop :=
  ∃ (D : ℕ) (M_bd sz_bd : ℕ → ℕ),
    PolynomiallyBounded M_bd ∧
    PolynomiallyBounded sz_bd ∧
    ∀ n : ℕ, ∃ R : SeqRep n (N n) r,
      (∀ x p c, R.eval x p c = f n x p c) ∧
      R.M ≤ M_bd n ∧
      R.circ.depth ≤ D ∧
      R.circ.size ≤ sz_bd n

/-- Input sequence `inputSeq` evaluated on `List.ofFn x` for `x : BitString n`. -/
private def inputSeqBit {d : ℕ} (tokenEm : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) (n : ℕ) (x : BitString n) : Fin (n + 1) → Fin d → ℝ :=
  fun i =>
    let tok : Option Bool := if h : i.val < n then some (x ⟨i.val, h⟩) else none
    fun c => tokenEm tok c + pe i.val (n + 1) c

private theorem seqPolyFamily_input {d : ℕ} (tokenEm : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) :
    SeqPolyFamily (fun n => n + 1) (inputSeqBit tokenEm pe) := by
  refine ⟨1, fun n => n + 1, fun _ => 1,
    PolynomiallyBounded.id.add (PolynomiallyBounded.const 1),
    PolynomiallyBounded.const 1, fun n => ?_⟩
  let arr : Fin (n + 1) → Circuit Threshold.signature n 1 :=
    Fin.snoc (fun i : Fin n => aWire i) (aConst n true)
  let circ : Circuit Threshold.signature n (n + 1) := Circuit.pi arr
  let coeff : Fin (n + 1) → Fin d → Fin (n + 1) → ℝ := fun p c t =>
    if ht : t = Fin.last n then
      if p.val < n then tokenEm (some false) c + pe p.val (n + 1) c
      else tokenEm none c + pe p.val (n + 1) c
    else
      if h : p.val < n ∧ t.val = p.val then
        tokenEm (some true) c - tokenEm (some false) c
      else 0
  refine ⟨⟨n + 1, circ, coeff⟩, ?_, le_rfl, ?_, ?_⟩
  · intro x p c
    dsimp only [SeqRep.eval, inputSeqBit]
    rw [Fin.sum_univ_castSucc]
    have hlast : circ.eval Threshold.interpretation x (Fin.last n) = true := by
      simp [circ, Circuit.eval_pi, arr, eval_aConst]
    have hcast : ∀ i : Fin n, circ.eval Threshold.interpretation x i.castSucc = x i := fun i => by
      simp [circ, Circuit.eval_pi, arr, aWire]
    simp only [hcast, hlast, ↓reduceIte, mul_one]
    by_cases hp : p.val < n
    · let ip : Fin n := ⟨p.val, hp⟩
      have hsum : (∑ i : Fin n, coeff p c i.castSucc * (if x i = true then (1 : ℝ) else 0)) =
          (tokenEm (some true) c - tokenEm (some false) c) *
            (if x ip = true then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single ip]
        · have hne : p ≠ Fin.last n := Fin.ne_of_lt (Fin.lt_def.mpr hp)
          simp [coeff, hne, hp, ip]
        · intro i _ hip
          have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
          have hval : i.val ≠ p.val := fun h => hip (Fin.ext h)
          simp [coeff, hne, hval]
        · intro h; exact (h (Finset.mem_univ ip)).elim
      rw [hsum]
      simp only [coeff, ↓reduceDIte, hp, ↓reduceIte]
      cases hxp : x ip
      · simp
      · simp; ring
    · have hsum : (∑ i : Fin n, coeff p c i.castSucc * (if x i = true then (1 : ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
          simp [coeff, hne, hp]
      rw [hsum, zero_add]
      simp [coeff, hp]
  · exact Circuit.depth_pi_le arr fun idx =>
      Fin.lastCases (by simpa [arr] using depth_aConst_le n true)
        (fun i => by simp [arr, aWire]) idx
  · rw [Circuit.size_pi, Fin.sum_univ_castSucc]
    simp [arr, aWire, size_aConst]

/-! ### Lifting `PiecewiseLinear` maps on `SeqPolyFamily` -/

private theorem seqPolyFamily_affine {r s : ℕ} {N : ℕ → ℕ}
    {f : ∀ n, BitString n → Fin (N n) → Fin r → ℝ}
    (hf : SeqPolyFamily N f) (A : Fin s → Fin r → ℝ) (c : Fin s → ℝ) :
    SeqPolyFamily N (fun n x p j => (∑ k, A j k * f n x p k) + c j) := by
  obtain ⟨D, M_bd, sz_bd, hM_poly, hsz_poly, hR⟩ := hf
  refine ⟨D + 1, fun n => M_bd n + 1, fun n => sz_bd n + 1,
    hM_poly.add (PolynomiallyBounded.const 1),
    hsz_poly.add (PolynomiallyBounded.const 1), fun n => ?_⟩
  obtain ⟨R, hReval, hRM, hRD, hRsz⟩ := hR n
  let extArr : Fin (R.M + 1) → Circuit Threshold.signature R.M 1 :=
    Fin.snoc (fun t : Fin R.M => aWire t) (aConst R.M true)
  let extCirc : Circuit Threshold.signature R.M (R.M + 1) := Circuit.pi extArr
  let newCoeff : Fin (N n) → Fin s → Fin (R.M + 1) → ℝ := fun p j =>
    Fin.snoc (fun t : Fin R.M => ∑ k : Fin r, A j k * R.coeff p k t) (c j)
  refine ⟨⟨R.M + 1, extCirc.comp R.circ, newCoeff⟩, ?_, by dsimp; omega, ?_, ?_⟩
  · intro x p j
    dsimp only [SeqRep.eval]
    rw [Fin.sum_univ_castSucc]
    have hlast : (extCirc.comp R.circ).eval Threshold.interpretation x (Fin.last R.M) = true := by
      simp [extCirc, Circuit.eval_comp, Circuit.eval_pi, extArr, eval_aConst]
    have hcast : ∀ t : Fin R.M,
        (extCirc.comp R.circ).eval Threshold.interpretation x t.castSucc =
          R.circ.eval Threshold.interpretation x t := fun t => by
      simp [extCirc, Circuit.eval_comp, Circuit.eval_pi, extArr, aWire]
    simp only [hcast, hlast, newCoeff, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, mul_one]
    congr 1
    simp_rw [← hReval x p, SeqRep.eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  · have hext_d : extCirc.depth ≤ 1 := Circuit.depth_pi_le extArr fun idx =>
      Fin.lastCases (by simpa [extArr] using depth_aConst_le R.M true)
        (fun i => by simp [extArr, aWire]) idx
    have hd := Circuit.depthWith_comp_le (cost := 1) extCirc R.circ
    simp only [Circuit.depthWith_one] at hd
    dsimp; omega
  · have hext_s : extCirc.size = 1 := by
      rw [Circuit.size_pi, Fin.sum_univ_castSucc]
      simp [extArr, aWire, size_aConst]
    dsimp
    rw [hext_s]
    omega

private theorem seqPolyFamily_relu {r : ℕ} {N : ℕ → ℕ} (hN : PolynomiallyBounded N)
    {f : ∀ n, BitString n → Fin (N n) → Fin r → ℝ}
    (hf : SeqPolyFamily N f) (i : Fin r) :
    SeqPolyFamily N (fun n x p => Function.update (f n x p) i (max 0 (f n x p i))) := by
  obtain ⟨D, M_bd, sz_bd, hM_poly, hsz_poly, hR⟩ := hf
  let M_bd' : ℕ → ℕ := fun n => M_bd n + N n * M_bd n
  let sz_bd' : ℕ → ℕ := fun n =>
    sz_bd n + N n * (64 * (M_bd n + 2) ^ 5 + M_bd n + 1) + N n * M_bd n
  have hM'_poly : PolynomiallyBounded M_bd' := hM_poly.add (hN.mul hM_poly)
  have hsz'_poly : PolynomiallyBounded sz_bd' :=
    (hsz_poly.add (hN.mul ((((PolynomiallyBounded.const 64).mul
      ((hM_poly.add (PolynomiallyBounded.const 2)).pow 5)).add hM_poly).add
      (PolynomiallyBounded.const 1)))).add (hN.mul hM_poly)
  refine ⟨D + 16, M_bd', sz_bd', hM'_poly, hsz'_poly, fun n => ?_⟩
  obtain ⟨R, hReval, hRM, hRD, hRsz⟩ := hR n
  have hpos_ex : ∀ p : Fin (N n),
      ∃ C : Circuit Threshold.signature R.M 1,
        (∀ z : BitString R.M, C.eval Threshold.interpretation z 0 =
          decide (0 < ∑ t : Fin R.M, R.coeff p i t * (if z t then (1 : ℝ) else 0))) ∧
        C.depth ≤ 15 ∧
        C.size ≤ 64 * (R.M + 2) ^ 5 + R.M + 1 := fun p =>
    exists_threshold_circuit_of_real_ltf (R.coeff p i) 0
  choose posC hpos_e hpos_d hpos_s using hpos_ex
  let st1Arr : Fin (R.M + N n) → Circuit Threshold.signature R.M 1 :=
    Fin.addCases aWire posC
  let st1Circ : Circuit Threshold.signature R.M (R.M + N n) := Circuit.pi st1Arr
  let st2Arr : Fin (R.M + N n * R.M) → Circuit Threshold.signature (R.M + N n) 1 :=
    Fin.addCases
      (fun t : Fin R.M => aWire (Fin.castAdd (N n) t))
      (fun idx : Fin (N n * R.M) =>
        let pt := finProdFinEquiv.symm idx
        aAnd ![aWire (Fin.natAdd R.M pt.1), aWire (Fin.castAdd (N n) pt.2)])
  let st2Circ : Circuit Threshold.signature (R.M + N n) (R.M + N n * R.M) := Circuit.pi st2Arr
  let newCirc := st2Circ.comp (st1Circ.comp R.circ)
  let newCoeff : Fin (N n) → Fin r → Fin (R.M + N n * R.M) → ℝ := fun p j =>
    if j = i then
      Fin.addCases (fun _ => 0) (fun idx =>
        let pt := finProdFinEquiv.symm idx
        if pt.1 = p then R.coeff p i pt.2 else 0)
    else
      Fin.addCases (fun t => R.coeff p j t) (fun _ => 0)
  refine ⟨⟨R.M + N n * R.M, newCirc, newCoeff⟩, ?_, ?_, ?_, ?_⟩
  · intro x p j
    let z := R.circ.eval Threshold.interpretation x
    have hst1_w : ∀ t : Fin R.M,
        st1Circ.eval Threshold.interpretation z (Fin.castAdd (N n) t) = z t :=
      fun t => by simp [st1Circ, Circuit.eval_pi, st1Arr, aWire]
    have hst1_p : ∀ q : Fin (N n),
        st1Circ.eval Threshold.interpretation z (Fin.natAdd R.M q) =
          decide (0 < f n x q i) := fun q => by
      simp only [st1Circ, Circuit.eval_pi, st1Arr, Fin.addCases_right, hpos_e q]
      rw [← hReval x q i]; rfl
    have hnew_w : ∀ t : Fin R.M,
        newCirc.eval Threshold.interpretation x (Fin.castAdd (N n * R.M) t) = z t := fun t => by
      simp [newCirc, Circuit.eval_comp, st2Circ, Circuit.eval_pi, st2Arr, aWire, hst1_w, z]
    have hnew_p : ∀ (q : Fin (N n)) (t : Fin R.M),
        newCirc.eval Threshold.interpretation x (Fin.natAdd R.M (finProdFinEquiv (q, t))) =
          (decide (0 < f n x q i) && z t) := fun q t => by
      simp only [newCirc, Circuit.eval_comp, st2Circ, Circuit.eval_pi, st2Arr, Fin.addCases_right,
        finProdFinEquiv.symm_apply_apply, eval_aAnd, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, aWire, Circuit.eval_wiring, Function.comp_apply, hst1_w, hst1_p, z]
      cases decide (0 < f n x q i) <;> cases R.circ.eval Threshold.interpretation x t <;> rfl
    dsimp only [SeqRep.eval]
    rw [Fin.sum_univ_add]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, newCoeff, ↓reduceIte, Fin.addCases_left, zero_mul,
        Finset.sum_const_zero, zero_add, Fin.addCases_right]
      have hsum : (∑ idx : Fin (N n * R.M),
          (if (finProdFinEquiv.symm idx).1 = p then R.coeff p j (finProdFinEquiv.symm idx).2
            else 0) *
            (if newCirc.eval Threshold.interpretation x (Fin.natAdd R.M idx) = true
              then (1 : ℝ) else 0)) =
          ∑ qt : Fin (N n) × Fin R.M,
            (if qt.1 = p then R.coeff p j qt.2 else 0) *
              (if (decide (0 < f n x qt.1 j) && z qt.2) = true then (1 : ℝ) else 0) := by
        refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx => ?_
        have hidx : idx = finProdFinEquiv (finProdFinEquiv.symm idx) :=
          (finProdFinEquiv.apply_symm_apply idx).symm
        conv_lhs => rw [hidx]
        rw [hnew_p, finProdFinEquiv.symm_apply_apply]
      rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single p]
      · simp only [↓reduceIte]
        by_cases hpos : 0 < f n x p j
        · rw [max_eq_right (le_of_lt hpos)]
          simpa [hpos, SeqRep.eval, z] using hReval x p j
        · rw [max_eq_left (not_lt.mp hpos)]
          simp [hpos]
      · intro q _ hqp; simp [hqp]
      · intro h; exact (h (Finset.mem_univ p)).elim
    · simp only [Function.update_of_ne hji, newCoeff, hji, ↓reduceIte, Fin.addCases_left,
        Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [hnew_w]
      exact hReval x p j
  · dsimp only [M_bd']
    have : N n * R.M ≤ N n * M_bd n := Nat.mul_le_mul_left _ hRM
    omega
  · have hst1_d : st1Circ.depth ≤ 15 := Circuit.depth_pi_le st1Arr fun idx =>
      Fin.addCases (fun _ => by simp [st1Arr, aWire])
        (fun p => by simpa [st1Arr] using hpos_d p) idx
    have hst2_d : st2Circ.depth ≤ 1 := Circuit.depth_pi_le st2Arr fun idx =>
      Fin.addCases (fun _ => by simp [st2Arr, aWire])
        (fun _ => by
          simp only [st2Arr, Fin.addCases_right]
          exact depth_aAnd_le _ fun r => by fin_cases r <;> simp [aWire]) idx
    have hd1 := Circuit.depthWith_comp_le (cost := 1) st2Circ (st1Circ.comp R.circ)
    have hd2 := Circuit.depthWith_comp_le (cost := 1) st1Circ R.circ
    simp only [Circuit.depthWith_one] at hd1 hd2
    dsimp only [newCirc]
    omega
  · have hst1_s : st1Circ.size ≤ N n * (64 * (R.M + 2) ^ 5 + R.M + 1) := by
      rw [Circuit.size_pi, Fin.sum_univ_add]
      have h1 : (∑ t : Fin R.M, (st1Arr (Fin.castAdd (N n) t)).size) = 0 := by
        simp [st1Arr, aWire]
      have h2 : (∑ p : Fin (N n), (st1Arr (Fin.natAdd R.M p)).size) ≤
          N n * (64 * (R.M + 2) ^ 5 + R.M + 1) := by
        calc ∑ p : Fin (N n), (st1Arr (Fin.natAdd R.M p)).size
            ≤ ∑ _p : Fin (N n), (64 * (R.M + 2) ^ 5 + R.M + 1) :=
              Finset.sum_le_sum fun p _ => by simpa [st1Arr] using hpos_s p
          _ = N n * (64 * (R.M + 2) ^ 5 + R.M + 1) := by simp
      omega
    have hst2_s : st2Circ.size = N n * R.M := by
      rw [Circuit.size_pi, Fin.sum_univ_add]
      have h1 : (∑ t : Fin R.M, (st2Arr (Fin.castAdd (N n * R.M) t)).size) = 0 := by
        simp [st2Arr, aWire]
      have h2 : (∑ idx : Fin (N n * R.M), (st2Arr (Fin.natAdd R.M idx)).size) = N n * R.M := by
        have hpt : ∀ idx : Fin (N n * R.M), (st2Arr (Fin.natAdd R.M idx)).size = 1 := fun _ => by
          simp [st2Arr, size_aAnd, Fin.sum_univ_two, aWire]
        simp_rw [hpt]; simp
      omega
    have hpow : (R.M + 2) ^ 5 ≤ (M_bd n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hm1 : N n * (64 * (R.M + 2) ^ 5 + R.M + 1) ≤
        N n * (64 * (M_bd n + 2) ^ 5 + M_bd n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm2 : N n * R.M ≤ N n * M_bd n := Nat.mul_le_mul_left _ hRM
    dsimp only [newCirc, sz_bd']
    simp only [Circuit.size_comp]
    omega

private theorem seqPolyFamily_liftPL {r s : ℕ} {N : ℕ → ℕ} (hN : PolynomiallyBounded N)
    {g : ∀ n, BitString n → Fin (N n) → Fin r → ℝ}
    (hg : SeqPolyFamily N g) (f : PiecewiseLinear r s) :
    SeqPolyFamily N (fun n x p => f.eval (g n x p)) := by
  induction f with
  | id =>
    convert hg using 1
    funext n x p; exact eval_id _ _
  | affine f' A c ih =>
    convert seqPolyFamily_affine ih A c using 1
    funext n x p j; exact eval_affine f' A c (g n x p) j
  | relu f' i ih =>
    convert seqPolyFamily_relu hN ih i using 1
    funext n x p; exact eval_relu f' i (g n x p)

private theorem seqPolyFamily_pair {r : ℕ}
    {g : ∀ n, BitString n → Fin (n + 1) → Fin r → ℝ}
    (hg : SeqPolyFamily (fun n => n + 1) g) :
    SeqPolyFamily (fun n => (n + 1) * (n + 1))
      (fun n x idx =>
        let pq := finProdFinEquiv.symm idx
        appendVec (g n x pq.1) (g n x pq.2)) := by
  obtain ⟨D, M_bd, sz_bd, hM_poly, hsz_poly, hR⟩ := hg
  refine ⟨D, M_bd, sz_bd, hM_poly, hsz_poly, fun n => ?_⟩
  obtain ⟨R, hReval, hRM, hRD, hRsz⟩ := hR n
  let pairCoeff : Fin ((n + 1) * (n + 1)) → Fin (r + r) → Fin R.M → ℝ := fun idx =>
    let pq := finProdFinEquiv.symm idx
    Fin.addCases (R.coeff pq.1) (R.coeff pq.2)
  refine ⟨⟨R.M, R.circ, pairCoeff⟩, ?_, hRM, hRD, hRsz⟩
  intro x idx c
  refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) c
  · simp only [SeqRep.eval, pairCoeff, Fin.addCases_left, appendVec_castAdd]
    exact hReval x (finProdFinEquiv.symm idx).1 c₁
  · simp only [SeqRep.eval, pairCoeff, Fin.addCases_right, appendVec_natAdd]
    exact hReval x (finProdFinEquiv.symm idx).2 c₂

/-! ### Lifting a `PLAttentionLayer` under `aha` -/

/-- Pairwise AND layer on `M1` wires: passes through `M1` wires and appends all `M1 * M1` pairwise
conjunctions `w_u ∧ w_v` in depth `≤ 1` and size `M1 * M1`. -/
private theorem exists_pairAnd_circ (M1 : ℕ) :
    ∃ C : Circuit Threshold.signature M1 (M1 + M1 * M1),
      (∀ (w : BitString M1) (u : Fin M1),
        C.eval Threshold.interpretation w (Fin.castAdd (M1 * M1) u) = w u) ∧
      (∀ (w : BitString M1) (u v : Fin M1),
        C.eval Threshold.interpretation w (Fin.natAdd M1 (finProdFinEquiv (u, v))) = (w u && w v)) ∧
      C.depth ≤ 1 ∧
      C.size = M1 * M1 := by
  let arr : Fin (M1 + M1 * M1) → Circuit Threshold.signature M1 1 :=
    Fin.addCases aWire fun idx =>
      let uv := finProdFinEquiv.symm idx
      aAnd ![aWire uv.1, aWire uv.2]
  refine ⟨Circuit.pi arr, ?_, ?_, ?_, ?_⟩
  · intro w u; simp [Circuit.eval_pi, arr, aWire]
  · intro w u v
    simp only [Circuit.eval_pi, arr, Fin.addCases_right, finProdFinEquiv.symm_apply_apply,
      eval_aAnd, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, aWire,
      Circuit.eval_wiring, Function.comp_apply]
    cases w u <;> cases w v <;> rfl
  · exact Circuit.depth_pi_le arr fun idx =>
      Fin.addCases (fun _ => by simp [arr, aWire])
        (fun _ => by
          simp only [arr, Fin.addCases_right]
          exact depth_aAnd_le _ fun r => by fin_cases r <;> simp [aWire]) idx
  · rw [Circuit.size_pi, Fin.sum_univ_add]
    have h1 : (∑ u : Fin M1, (arr (Fin.castAdd (M1 * M1) u)).size) = 0 := by
      simp [arr, aWire]
    have h2 : (∑ idx : Fin (M1 * M1), (arr (Fin.natAdd M1 idx)).size) = M1 * M1 := by
      have hpt : ∀ idx : Fin (M1 * M1), (arr (Fin.natAdd M1 idx)).size = 1 := fun _ => by
        simp [arr, size_aAnd, Fin.sum_univ_two, aWire]
      simp_rw [hpt]; simp
    omega

/-- Allowed key indices for query position `p : Fin N` under masking mode `mode`. -/
private def allowedKeys (mode : MaskMode) {N : ℕ} (p : Fin N) : List (Fin N) :=
  match mode with
  | .unmasked => List.finRange N
  | .futureMasked => (List.finRange N).filter fun q => decide (q < p)

private theorem mem_allowedKeys_iff (mode : MaskMode) {N : ℕ} (p q : Fin N) :
    q ∈ allowedKeys mode p ↔ match mode with | .unmasked => True | .futureMasked => q < p := by
  cases mode <;> simp [allowedKeys, List.mem_finRange]

private theorem nodup_allowedKeys (mode : MaskMode) {N : ℕ} (p : Fin N) :
    (allowedKeys mode p).Nodup := by
  cases mode
  · exact List.nodup_finRange N
  · exact (List.nodup_finRange N).filter _

/-- Given `M1` base wires and pairwise scores represented linearly on `M2 = M1 + M1 * M1` wires,
compute the `N^3` pairwise comparisons `ge(p, q, r') := (score(p, r') ≤ score(p, q))` while
passing through the first `M1` wires, in depth `≤ 16`. -/
private theorem exists_scoreGe_circ {M1 N : ℕ}
    (scCoeff : Fin N → Fin N → Fin (M1 + M1 * M1) → ℝ) :
    let M2 := M1 + M1 * M1
    ∃ C : Circuit Threshold.signature M2 (M1 + N * (N * N)),
      (∀ (z : BitString M2) (u : Fin M1),
        C.eval Threshold.interpretation z (Fin.castAdd (N * (N * N)) u) =
          z (Fin.castAdd (M1 * M1) u)) ∧
      (∀ (z : BitString M2) (p q r' : Fin N),
        C.eval Threshold.interpretation z
            (Fin.natAdd M1 (finProdFinEquiv (p, finProdFinEquiv (q, r')))) =
          decide ((∑ t : Fin M2, scCoeff p r' t * (if z t then (1 : ℝ) else 0)) ≤
            (∑ t : Fin M2, scCoeff p q t * (if z t then (1 : ℝ) else 0)))) ∧
      C.depth ≤ 16 ∧
      C.size ≤ N * (N * N) * (64 * (M2 + 2) ^ 5 + M2 + 2) := by
  let M2 := M1 + M1 * M1
  have hlt_ex : ∀ (p q r' : Fin N),
      ∃ C : Circuit Threshold.signature M2 1,
        (∀ z : BitString M2, C.eval Threshold.interpretation z 0 =
          decide (0 < ∑ t : Fin M2, (scCoeff p r' t - scCoeff p q t) *
            (if z t then (1 : ℝ) else 0))) ∧
        C.depth ≤ 15 ∧
        C.size ≤ 64 * (M2 + 2) ^ 5 + M2 + 1 := fun p q r' =>
    exists_threshold_circuit_of_real_ltf (fun t => scCoeff p r' t - scCoeff p q t) 0
  choose ltC hlt_e hlt_d hlt_s using hlt_ex
  let arr : Fin (M1 + N * (N * N)) → Circuit Threshold.signature M2 1 :=
    Fin.addCases
      (fun u : Fin M1 => aWire (Fin.castAdd (M1 * M1) u))
      (fun idx : Fin (N * (N * N)) =>
        let pqr := finProdFinEquiv.symm idx
        let qr := finProdFinEquiv.symm pqr.2
        aNot (ltC pqr.1 qr.1 qr.2))
  refine ⟨Circuit.pi arr, ?_, ?_, ?_, ?_⟩
  · intro z u; simp [Circuit.eval_pi, arr, aWire]
  · intro z p q r'
    simp only [Circuit.eval_pi, arr, Fin.addCases_right, finProdFinEquiv.symm_apply_apply,
      eval_aNot, hlt_e p q r']
    have hdiff : (∑ t : Fin M2, (scCoeff p r' t - scCoeff p q t) * (if z t then (1 : ℝ) else 0)) =
        (∑ t : Fin M2, scCoeff p r' t * (if z t then (1 : ℝ) else 0)) -
        (∑ t : Fin M2, scCoeff p q t * (if z t then (1 : ℝ) else 0)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq]
    constructor <;> intro h <;> linarith
  · exact Circuit.depth_pi_le arr fun idx =>
      Fin.addCases (fun _ => by simp [arr, aWire])
        (fun idx' => by
          simp only [arr, Fin.addCases_right]
          exact (depth_aNot_le _).trans (by
            have := hlt_d (finProdFinEquiv.symm idx').1
              (finProdFinEquiv.symm (finProdFinEquiv.symm idx').2).1
              (finProdFinEquiv.symm (finProdFinEquiv.symm idx').2).2
            omega)) idx
  · rw [Circuit.size_pi, Fin.sum_univ_add]
    have h1 : (∑ u : Fin M1, (arr (Fin.castAdd (N * (N * N)) u)).size) = 0 := by
      simp [arr, aWire]
    have h2 : (∑ idx : Fin (N * (N * N)), (arr (Fin.natAdd M1 idx)).size) ≤
        N * (N * N) * (64 * (M2 + 2) ^ 5 + M2 + 2) := by
      calc ∑ idx : Fin (N * (N * N)), (arr (Fin.natAdd M1 idx)).size
          ≤ ∑ _idx : Fin (N * (N * N)), (64 * (M2 + 2) ^ 5 + M2 + 2) :=
            Finset.sum_le_sum fun idx _ => by
              simp only [arr, Fin.addCases_right, size_aNot]
              have := hlt_s (finProdFinEquiv.symm idx).1
                (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1
                (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2
              omega
        _ = N * (N * N) * (64 * (M2 + 2) ^ 5 + M2 + 2) := by simp
    dsimp only [M2] at h2 ⊢
    omega

/-- From `M1` base wires and `N^3` comparison wires `ge(p, q, r')`, compute `isMax(p, q)` and
`eqK(p, k)` (whether exactly `k + 1` allowed keys achieve the maximum for query `p`), then form
all `N^3 * M1` triple conjunctions `w_u ∧ isMax(p, q) ∧ eqK(p, k)` in depth `≤ 5`. -/
private theorem exists_ahaWires_circ (mode : MaskMode) (M1 N : ℕ) :
    let outCount := M1 + (N * N) * (N * M1)
    ∃ C : Circuit Threshold.signature (M1 + N * (N * N)) outCount,
      (∀ (z : BitString (M1 + N * (N * N))) (u : Fin M1),
        C.eval Threshold.interpretation z (Fin.castAdd ((N * N) * (N * M1)) u) =
          z (Fin.castAdd (N * (N * N)) u)) ∧
      (∀ (z : BitString (M1 + N * (N * N))) (p q k : Fin N) (u : Fin M1),
        let isMax (p' q' : Fin N) : Bool :=
          decide (∀ r' ∈ allowedKeys mode p',
            z (Fin.natAdd M1 (finProdFinEquiv (p', finProdFinEquiv (q', r')))) = true)
        let cntMax (p' : Fin N) : ℕ :=
          ((allowedKeys mode p').map fun q' => (isMax p' q').toNat).sum
        C.eval Threshold.interpretation z
            (Fin.natAdd M1 (finProdFinEquiv (finProdFinEquiv (p, q), finProdFinEquiv (k, u)))) =
          (z (Fin.castAdd (N * (N * N)) u) && isMax p q && decide (cntMax p = k.val + 1))) ∧
      C.depth ≤ 5 ∧
      C.size ≤ N * N + 4 * (N * N) + (N * N) * (N * M1) := by
  let inC := M1 + N * (N * N)
  let mid1C := M1 + N * N
  let mid2C := M1 + N * N + N * N
  let outC := M1 + (N * N) * (N * M1)
  -- Stage 1: `isMax(p, q)` on `mid1C` wires (depth ≤ 1, size = N * N).
  let arr1 : Fin mid1C → Circuit Threshold.signature inC 1 :=
    Fin.addCases
      (fun u : Fin M1 => aWire (Fin.castAdd (N * (N * N)) u))
      (fun idx : Fin (N * N) =>
        let pq := finProdFinEquiv.symm idx
        let ks := allowedKeys mode pq.1
        aAnd fun i : Fin ks.length =>
          aWire (Fin.natAdd M1 (finProdFinEquiv (pq.1, finProdFinEquiv (pq.2, ks[i])))))
  let C1 : Circuit Threshold.signature inC mid1C := Circuit.pi arr1
  -- Stage 2: keep `M1 + N * N` wires and append `eqK(p, k)` on `mid2C` wires (depth ≤ 3, size =
  -- 4*N^2).
  let arr2 : Fin mid2C → Circuit Threshold.signature mid1C 1 :=
    Fin.addCases aWire fun idx : Fin (N * N) =>
      let pk := finProdFinEquiv.symm idx
      let ks := allowedKeys mode pk.1
      aEqCount (fun i : Fin ks.length =>
        aWire (Fin.natAdd M1 (finProdFinEquiv (pk.1, ks[i])))) (pk.2.val + 1)
  let C2 : Circuit Threshold.signature mid1C mid2C := Circuit.pi arr2
  -- Stage 3: keep `M1` wires and form `(w_u ∧ isMax(p, q) ∧ eqK(p, k))` (depth ≤ 1, size = N^3*M1).
  let arr3 : Fin outC → Circuit Threshold.signature mid2C 1 :=
    Fin.addCases
      (fun u : Fin M1 => aWire (Fin.castAdd (N * N) (Fin.castAdd (N * N) u)))
      (fun idx : Fin ((N * N) * (N * M1)) =>
        let outer := finProdFinEquiv.symm idx
        let pq := finProdFinEquiv.symm outer.1
        let ku := finProdFinEquiv.symm outer.2
        aAnd ![
          aWire (Fin.castAdd (N * N) (Fin.castAdd (N * N) ku.2)),
          aWire (Fin.castAdd (N * N) (Fin.natAdd M1 (finProdFinEquiv (pq.1, pq.2)))),
          aWire (Fin.natAdd mid1C (finProdFinEquiv (pq.1, ku.1)))])
  let C3 : Circuit Threshold.signature mid2C outC := Circuit.pi arr3
  refine ⟨C3.comp (C2.comp C1), ?_, ?_, ?_, ?_⟩
  · intro z u
    simp [Circuit.eval_comp, C3, C2, C1, Circuit.eval_pi, arr3, arr2, arr1, aWire]
  · intro z p q k u
    dsimp only
    let isMax (p' q' : Fin N) : Bool :=
      decide (∀ r' ∈ allowedKeys mode p',
        z (Fin.natAdd M1 (finProdFinEquiv (p', finProdFinEquiv (q', r')))) = true)
    let cntMax (p' : Fin N) : ℕ :=
      ((allowedKeys mode p').map fun q' => (isMax p' q').toNat).sum
    let y1 := C1.eval Threshold.interpretation z
    have hy1_w : ∀ u' : Fin M1, y1 (Fin.castAdd (N * N) u') = z (Fin.castAdd (N * (N * N)) u') :=
      fun u' => by simp [y1, C1, Circuit.eval_pi, arr1, aWire]
    have hy1_m : ∀ p' q' : Fin N, y1 (Fin.natAdd M1 (finProdFinEquiv (p', q'))) = isMax p' q' := by
      intro p' q'
      dsimp only [y1, C1]
      rw [Circuit.eval_pi]
      dsimp only [arr1]
      rw [Fin.addCases_right]
      suffices ∀ pq : Fin N × Fin N,
          (aAnd fun i : Fin (allowedKeys mode pq.1).length =>
            aWire (Fin.natAdd M1 (finProdFinEquiv (pq.1,
              finProdFinEquiv (pq.2, (allowedKeys mode pq.1)[i]))))).eval
              Threshold.interpretation z 0 = isMax pq.1 pq.2 by
        simpa only [finProdFinEquiv.symm_apply_apply] using
          this (finProdFinEquiv.symm (finProdFinEquiv (p', q')))
      rintro ⟨p'', q''⟩
      rw [eval_aAnd]
      simp only [aWire, Circuit.eval_wiring, Function.comp_apply, isMax]
      apply decide_eq_decide.mpr
      constructor
      · intro h r' hr'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
        exact h ⟨i, hi⟩
      · intro h i; exact h _ (List.getElem_mem i.isLt)
    let y2 := C2.eval Threshold.interpretation y1
    have hy2_w : ∀ u' : Fin M1,
        y2 (Fin.castAdd (N * N) (Fin.castAdd (N * N) u')) = z (Fin.castAdd (N * (N * N)) u') :=
      fun u' => by simp [y2, C2, Circuit.eval_pi, arr2, aWire, hy1_w]
    have hy2_m : ∀ p' q' : Fin N,
        y2 (Fin.castAdd (N * N) (Fin.natAdd M1 (finProdFinEquiv (p', q')))) = isMax p' q' :=
      fun p' q' => by simp [y2, C2, Circuit.eval_pi, arr2, aWire, hy1_m]
    have hy2_k : ∀ p' k' : Fin N,
        y2 (Fin.natAdd mid1C (finProdFinEquiv (p', k'))) = decide (cntMax p' = k'.val + 1) := by
      intro p' k'
      dsimp only [y2, C2]
      rw [Circuit.eval_pi]
      dsimp only [arr2, mid1C]
      rw [Fin.addCases_right]
      suffices ∀ pk : Fin N × Fin N,
          (aEqCount (fun i : Fin (allowedKeys mode pk.1).length =>
            aWire (Fin.natAdd M1 (finProdFinEquiv (pk.1, (allowedKeys mode pk.1)[i]))))
            (pk.2.val + 1)).eval Threshold.interpretation y1 0 =
            decide (cntMax pk.1 = pk.2.val + 1) by
        simpa only [finProdFinEquiv.symm_apply_apply] using
          this (finProdFinEquiv.symm (finProdFinEquiv (p', k')))
      rintro ⟨p'', k''⟩
      rw [eval_aEqCount]
      simp only [aWire, Circuit.eval_wiring, Function.comp_apply, hy1_m, cntMax]
      have hsum_list : ∀ l : List (Fin N),
          (∑ i : Fin l.length, (isMax p'' l[i]).toNat) =
            (l.map fun q' => (isMax p'' q').toNat).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons]
          simp only [List.length_cons, Fin.sum_univ_succ]
          change (isMax p'' a).toNat + (∑ i : Fin t.length, (isMax p'' t[i]).toNat) = _
          rw [ih]
      rw [hsum_list (allowedKeys mode p'')]
    simp only [Circuit.eval_comp, C3, Circuit.eval_pi, arr3, Fin.addCases_right,
      finProdFinEquiv.symm_apply_apply, eval_aAnd]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ, aWire, Circuit.eval_wiring, Function.comp_apply]
    change decide (y2 _ = true ∧ y2 _ = true ∧ y2 _ = true) =
      (z (Fin.castAdd (N * (N * N)) u) && isMax p q && decide (cntMax p = k.val + 1))
    rw [hy2_w u, hy2_m p q, hy2_k p k]
    cases z (Fin.castAdd (N * (N * N)) u) <;> cases isMax p q <;>
      cases decide (cntMax p = k.val + 1) <;> rfl
  · have hd1 : C1.depth ≤ 1 := Circuit.depth_pi_le arr1 fun idx =>
      Fin.addCases (fun _ => by simp [arr1, aWire])
        (fun _ => by
          simp only [arr1, Fin.addCases_right]
          exact depth_aAnd_le _ fun _ => by simp [aWire]) idx
    have hd2 : C2.depth ≤ 3 := Circuit.depth_pi_le arr2 fun idx =>
      Fin.addCases (fun _ => by simp [arr2, aWire])
        (fun _ => by
          simp only [arr2, Fin.addCases_right]
          exact depth_aEqCount_le _ _ fun _ => by simp [aWire]) idx
    have hd3 : C3.depth ≤ 1 := Circuit.depth_pi_le arr3 fun idx =>
      Fin.addCases (fun _ => by simp [arr3, aWire])
        (fun _ => by
          simp only [arr3, Fin.addCases_right]
          exact depth_aAnd_le _ fun r => by fin_cases r <;> simp [aWire]) idx
    have hc1 := Circuit.depthWith_comp_le (cost := 1) C3 (C2.comp C1)
    have hc2 := Circuit.depthWith_comp_le (cost := 1) C2 C1
    simp only [Circuit.depthWith_one] at hc1 hc2
    omega
  · have hs1 : C1.size = N * N := by
      rw [Circuit.size_pi, Fin.sum_univ_add]
      have ha : (∑ u : Fin M1, (arr1 (Fin.castAdd (N * N) u)).size) = 0 := by simp [arr1, aWire]
      have hb : (∑ idx : Fin (N * N), (arr1 (Fin.natAdd M1 idx)).size) = N * N := by
        have hpt : ∀ idx : Fin (N * N), (arr1 (Fin.natAdd M1 idx)).size = 1 := fun _ => by
          simp [arr1, size_aAnd, aWire]
        simp_rw [hpt]; simp
      omega
    have hs2 : C2.size = 4 * (N * N) := by
      rw [Circuit.size_pi, Fin.sum_univ_add]
      have ha : (∑ u : Fin mid1C, (arr2 (Fin.castAdd (N * N) u)).size) = 0 := by
        dsimp only [arr2, mid1C]; simp [aWire]
      have hb : (∑ idx : Fin (N * N), (arr2 (Fin.natAdd mid1C idx)).size) = 4 * (N * N) := by
        have hpt : ∀ idx : Fin (N * N), (arr2 (Fin.natAdd mid1C idx)).size = 4 := fun _ => by
          dsimp only [arr2, mid1C]
          rw [Fin.addCases_right]
          simp [size_aEqCount, aWire]
        simp_rw [hpt]; simp; ring
      dsimp only [mid1C] at ha hb ⊢
      omega
    have hs3 : C3.size = (N * N) * (N * M1) := by
      rw [Circuit.size_pi, Fin.sum_univ_add]
      have ha : (∑ u : Fin M1, (arr3 (Fin.castAdd ((N * N) * (N * M1)) u)).size) = 0 := by
        simp [arr3, aWire]
      have hb : (∑ idx : Fin ((N * N) * (N * M1)), (arr3 (Fin.natAdd M1 idx)).size) =
          (N * N) * (N * M1) := by
        have hpt : ∀ idx : Fin ((N * N) * (N * M1)), (arr3 (Fin.natAdd M1 idx)).size = 1 :=
          fun _ => by
            dsimp only [arr3]
            rw [Fin.addCases_right]
            simp only [size_aAnd, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, aWire, Circuit.size_wiring, add_zero]
        simp_rw [hpt]; simp
      omega
    simp only [Circuit.size_comp, hs1, hs2, hs3]
    omega

/-- Lift a single `PLAttentionLayer` under `aha` (with any `MaskMode`) on `SeqPolyFamily`. -/
private theorem seqPolyFamily_plAttentionLayer {r s : ℕ}
    {g : ∀ n, BitString n → Fin (n + 1) → Fin r → ℝ}
    (hg : SeqPolyFamily (fun n => n + 1) g) (L : PLAttentionLayer r s) (mode : MaskMode) :
    SeqPolyFamily (fun n => n + 1) (fun n x => L.eval aha mode (g n x)) := by
  -- Step 1: Jointly compute `(x_p, x_q, A x_p, B x_q, bias(x_p, x_q))` on pairs `(p, q)`.
  let H : PiecewiseLinear (r + r) ((r + r) + ((r + r) + 1)) :=
    (PiecewiseLinear.id (r + r)).prod
      (((L.A.comp (PiecewiseLinear.fst r r)).prod (L.B.comp (PiecewiseLinear.snd r r))).prod L.bias)
  have hN2 : PolynomiallyBounded (fun n => (n + 1) * (n + 1)) :=
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).mul
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))
  have hH : SeqPolyFamily (fun n => (n + 1) * (n + 1))
      (fun n x idx =>
        let pq := finProdFinEquiv.symm idx
        H.eval (appendVec (g n x pq.1) (g n x pq.2))) :=
    seqPolyFamily_liftPL hN2 (seqPolyFamily_pair hg) H
  -- Step 2: Build `SeqPolyFamily` for `p ↦ appendVec (g n x p) (avg p)`, then apply `L.C`.
  suffices hAvg : SeqPolyFamily (fun n => n + 1)
      (fun n x p =>
        let v : Fin r → ℝ := match mode with
          | .unmasked =>
            let w := aha (fun q : Fin (n + 1) => L.score (g n x p) (g n x q))
            fun c => ∑ q : Fin (n + 1), w q * g n x q c
          | .futureMasked =>
            let w := aha (fun q : Fin p.val =>
              L.score (g n x p) (g n x ⟨q.val, q.isLt.trans p.isLt⟩))
            fun c => ∑ q : Fin p.val, w q * g n x ⟨q.val, q.isLt.trans p.isLt⟩ c
        appendVec (g n x p) v) by
    have hC := seqPolyFamily_liftPL
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)) hAvg L.C
    convert hC using 1
    funext n x p
    cases mode <;> rfl
  obtain ⟨D1, M1_bd, sz1_bd, hM1_poly, hsz1_poly, hR1⟩ := hH
  let N_fn : ℕ → ℕ := fun n => n + 1
  have hN_poly : PolynomiallyBounded N_fn :=
    PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  let M2_bd : ℕ → ℕ := fun n => M1_bd n + M1_bd n * M1_bd n
  have hM2_poly : PolynomiallyBounded M2_bd := hM1_poly.add (hM1_poly.mul hM1_poly)
  let M_out_bd : ℕ → ℕ := fun n => M1_bd n + (N_fn n * N_fn n) * (N_fn n * M1_bd n)
  let sz_out_bd : ℕ → ℕ := fun n =>
    sz1_bd n + M1_bd n * M1_bd n +
      N_fn n * (N_fn n * N_fn n) * (64 * (M2_bd n + 2) ^ 5 + M2_bd n + 2) +
      (N_fn n * N_fn n + 4 * (N_fn n * N_fn n) + (N_fn n * N_fn n) * (N_fn n * M1_bd n))
  have hMout_poly : PolynomiallyBounded M_out_bd :=
    hM1_poly.add ((hN_poly.mul hN_poly).mul (hN_poly.mul hM1_poly))
  have hszout_poly : PolynomiallyBounded sz_out_bd :=
    ((hsz1_poly.add (hM1_poly.mul hM1_poly)).add
      ((hN_poly.mul (hN_poly.mul hN_poly)).mul
        ((((PolynomiallyBounded.const 64).mul
          ((hM2_poly.add (PolynomiallyBounded.const 2)).pow 5)).add hM2_poly).add
          (PolynomiallyBounded.const 2)))).add
      (((hN_poly.mul hN_poly).add ((PolynomiallyBounded.const 4).mul (hN_poly.mul hN_poly))).add
        ((hN_poly.mul hN_poly).mul (hN_poly.mul hM1_poly)))
  refine ⟨D1 + 22, M_out_bd, sz_out_bd, hMout_poly, hszout_poly, fun n => ?_⟩
  obtain ⟨R1, hR1_e, hR1_M, hR1_D, hR1_sz⟩ := hR1 n
  let N := n + 1
  let M1 := R1.M
  let M2 := M1 + M1 * M1
  -- Extract linear coefficients of `x_p`, `A x_p`, `B x_q`, `bias(x_p, x_q)` on the `M1` wires.
  let xC (p : Fin N) (c : Fin r) (u : Fin M1) : ℝ :=
    R1.coeff (finProdFinEquiv (p, p)) (Fin.castAdd ((r + r) + 1) (Fin.castAdd r c)) u
  let aC (p : Fin N) (k : Fin r) (u : Fin M1) : ℝ :=
    R1.coeff (finProdFinEquiv (p, p)) (Fin.natAdd (r + r) (Fin.castAdd 1 (Fin.castAdd r k))) u
  let bC (q : Fin N) (k : Fin r) (v : Fin M1) : ℝ :=
    R1.coeff (finProdFinEquiv (q, q)) (Fin.natAdd (r + r) (Fin.castAdd 1 (Fin.natAdd r k))) v
  let biC (p q : Fin N) (u : Fin M1) : ℝ :=
    R1.coeff (finProdFinEquiv (p, q)) (Fin.natAdd (r + r) (Fin.natAdd (r + r) 0)) u
  have hxC_e : ∀ x p c,
      (∑ u : Fin M1,
        xC p c u * (if R1.circ.eval Threshold.interpretation x u then (1 : ℝ) else 0)) =
        g n x p c := fun x p c => by
    have h := hR1_e x (finProdFinEquiv (p, p)) (Fin.castAdd ((r + r) + 1) (Fin.castAdd r c))
    simpa [SeqRep.eval, xC, H, finProdFinEquiv.symm_apply_apply] using h
  have haC_e : ∀ x p k,
      (∑ u : Fin M1,
        aC p k u * (if R1.circ.eval Threshold.interpretation x u then (1 : ℝ) else 0)) =
        L.A.eval (g n x p) k := fun x p k => by
    have h := hR1_e x (finProdFinEquiv (p, p))
      (Fin.natAdd (r + r) (Fin.castAdd 1 (Fin.castAdd r k)))
    simpa [SeqRep.eval, aC, H, finProdFinEquiv.symm_apply_apply] using h
  have hbC_e : ∀ x q k,
      (∑ v : Fin M1,
        bC q k v * (if R1.circ.eval Threshold.interpretation x v then (1 : ℝ) else 0)) =
        L.B.eval (g n x q) k := fun x q k => by
    have h := hR1_e x (finProdFinEquiv (q, q))
      (Fin.natAdd (r + r) (Fin.castAdd 1 (Fin.natAdd r k)))
    simp only [SeqRep.eval, H, finProdFinEquiv.symm_apply_apply, eval_prod, eval_comp, eval_snd,
      appendVec_natAdd, appendVec_castAdd, sndVec_appendVec] at h
    exact h
  have hbiC_e : ∀ x p q,
      (∑ u : Fin M1,
        biC p q u * (if R1.circ.eval Threshold.interpretation x u then (1 : ℝ) else 0)) =
        L.bias.eval (appendVec (g n x p) (g n x q)) 0 := fun x p q => by
    have h := hR1_e x (finProdFinEquiv (p, q)) (Fin.natAdd (r + r) (Fin.natAdd (r + r) 0))
    simpa [SeqRep.eval, biC, H, finProdFinEquiv.symm_apply_apply] using h
  -- Linear coefficients for `L.score (g n x p) (g n x q)` on `M2 = M1 + M1 * M1` wires.
  let scCoeff (p q : Fin N) : Fin M2 → ℝ :=
    Fin.addCases (biC p q) fun idx =>
      let uv := finProdFinEquiv.symm idx
      ∑ k : Fin r, aC p k uv.1 * bC q k uv.2
  obtain ⟨pairC, hpair_w, hpair_and, hpair_d, hpair_s⟩ := exists_pairAnd_circ M1
  obtain ⟨geC, hge_w, hge_cmp, hge_d, hge_s⟩ := exists_scoreGe_circ scCoeff
  obtain ⟨ahaC, haha_w, haha_t, haha_d, haha_s⟩ := exists_ahaWires_circ mode M1 N
  let fullCirc := ahaC.comp (geC.comp (pairC.comp R1.circ))
  let outCoeff : Fin N → Fin (r + r) → Fin (M1 + (N * N) * (N * M1)) → ℝ := fun p =>
    Fin.addCases
      (fun c => Fin.addCases (xC p c) (fun _ => 0))
      (fun c => Fin.addCases (fun _ => 0) fun idx =>
        let outer := finProdFinEquiv.symm idx
        let pq := finProdFinEquiv.symm outer.1
        let ku := finProdFinEquiv.symm outer.2
        if pq.1 = p ∧ pq.2 ∈ allowedKeys mode p then
          xC pq.2 c ku.2 / ((ku.1.val + 1 : ℕ) : ℝ)
        else 0)
  refine ⟨⟨M1 + (N * N) * (N * M1), fullCirc, outCoeff⟩, ?_, ?_, ?_, ?_⟩
  · intro x p c
    let w1 := R1.circ.eval Threshold.interpretation x
    let w2 := pairC.eval Threshold.interpretation w1
    let w3 := geC.eval Threshold.interpretation w2
    have hsc_eval : ∀ p' q' : Fin N,
        (∑ t : Fin M2, scCoeff p' q' t * (if w2 t then (1 : ℝ) else 0)) =
          L.score (g n x p') (g n x q') := by
      intro p' q'
      rw [Fin.sum_univ_add]
      have hleft : (∑ u : Fin M1, scCoeff p' q' (Fin.castAdd (M1 * M1) u) *
          (if w2 (Fin.castAdd (M1 * M1) u) then (1 : ℝ) else 0)) =
          L.bias.eval (appendVec (g n x p') (g n x q')) 0 := by
        simp_rw [scCoeff, Fin.addCases_left, w2, hpair_w]
        exact hbiC_e x p' q'
      have hright : (∑ idx : Fin (M1 * M1), scCoeff p' q' (Fin.natAdd M1 idx) *
          (if w2 (Fin.natAdd M1 idx) then (1 : ℝ) else 0)) =
          dot (L.A.eval (g n x p')) (L.B.eval (g n x q')) := by
        have heq : (∑ idx : Fin (M1 * M1), scCoeff p' q' (Fin.natAdd M1 idx) *
            (if w2 (Fin.natAdd M1 idx) then (1 : ℝ) else 0)) =
            ∑ uv : Fin M1 × Fin M1, (∑ k : Fin r, aC p' k uv.1 * bC q' k uv.2) *
              ((if w1 uv.1 then (1 : ℝ) else 0) * (if w1 uv.2 then (1 : ℝ) else 0)) := by
          refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun idx => ?_
          have hidx : idx = finProdFinEquiv (finProdFinEquiv.symm idx) :=
            (finProdFinEquiv.apply_symm_apply idx).symm
          conv_lhs => rw [hidx]
          simp only [scCoeff, Fin.addCases_right, w2, hpair_and, finProdFinEquiv.symm_apply_apply]
          cases w1 (finProdFinEquiv.symm idx).1 <;> cases w1 (finProdFinEquiv.symm idx).2 <;> simp
        rw [heq, Fintype.sum_prod_type]
        simp only [dot_eq_sum, ← haC_e x p', ← hbC_e x q']
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc ∑ u : Fin M1, ∑ v : Fin M1, ∑ k : Fin r,
              aC p' k u * bC q' k v *
                ((if w1 u = true then (1 : ℝ) else 0) * (if w1 v = true then (1 : ℝ) else 0))
            = ∑ u : Fin M1, ∑ k : Fin r, ∑ v : Fin M1,
                aC p' k u * (if w1 u = true then (1 : ℝ) else 0) *
                (bC q' k v * (if w1 v = true then (1 : ℝ) else 0)) :=
              Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun k _ =>
                  Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ k : Fin r, ∑ u : Fin M1, ∑ v : Fin M1,
                aC p' k u * (if w1 u = true then (1 : ℝ) else 0) *
                (bC q' k v * (if w1 v = true then (1 : ℝ) else 0)) := Finset.sum_comm
      rw [hleft, hright, PLAttentionLayer.score_eq_add, add_comm]
    have hw3_w : ∀ u : Fin M1, w3 (Fin.castAdd (N * (N * N)) u) = w1 u := fun u => by
      simp [w3, hge_w, w2, hpair_w]
    have hw3_ge : ∀ p' q' r' : Fin N,
        w3 (Fin.natAdd M1 (finProdFinEquiv (p', finProdFinEquiv (q', r')))) =
          decide (L.score (g n x p') (g n x r') ≤ L.score (g n x p') (g n x q')) :=
            fun p' q' r' => by
      dsimp only [w3]
      rw [hge_cmp, hsc_eval, hsc_eval]
    refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) c
    · dsimp only [SeqRep.eval]
      rw [Fin.sum_univ_add]
      simp only [outCoeff, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
        add_zero, appendVec_castAdd]
      have hwire : ∀ u : Fin M1,
          fullCirc.eval Threshold.interpretation x (Fin.castAdd ((N * N) * (N * M1)) u) = w1 u :=
        fun u => by
          simp only [fullCirc, Circuit.eval_comp]
          exact (haha_w w3 u).trans (hw3_w u)
      simp_rw [hwire]
      exact hxC_e x p c₁
    · dsimp only [SeqRep.eval]
      rw [Fin.sum_univ_add]
      have hleft0 : (∑ u : Fin M1, outCoeff p (Fin.natAdd r c₂)
          (Fin.castAdd ((N * N) * (N * M1)) u) *
          (if fullCirc.eval Threshold.interpretation x
            (Fin.castAdd ((N * N) * (N * M1)) u) = true then (1 : ℝ) else 0)) = 0 := by
        simp only [outCoeff, Fin.addCases_right, Fin.addCases_left, zero_mul, Finset.sum_const_zero]
      rw [hleft0, zero_add, appendVec_natAdd]
      let isMax (q : Fin N) : Bool :=
        decide (∀ r' ∈ allowedKeys mode p,
          L.score (g n x p) (g n x r') ≤ L.score (g n x p) (g n x q))
      let cntMax : ℕ := ((allowedKeys mode p).map fun q' => (isMax q').toNat).sum
      have hsum4 :
          (∑ idx : Fin ((N * N) * (N * M1)),
            outCoeff p (Fin.natAdd r c₂) (Fin.natAdd M1 idx) *
              (if fullCirc.eval Threshold.interpretation x (Fin.natAdd M1 idx) =
                true then (1 : ℝ) else 0)) =
          ∑ q : Fin N, ∑ k : Fin N, ∑ u : Fin M1,
            (if q ∈ allowedKeys mode p then xC q c₂ u / ((k.val + 1 : ℕ) : ℝ) else 0) *
              (if (w1 u && isMax q && decide (cntMax = k.val + 1)) = true then (1 : ℝ) else 0) := by
        let e4 : ((Fin N × Fin N) × (Fin N × Fin M1)) ≃ Fin ((N * N) * (N * M1)) :=
          (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv
        have hreindex :
            (∑ idx : Fin ((N * N) * (N * M1)),
              outCoeff p (Fin.natAdd r c₂) (Fin.natAdd M1 idx) *
                (if fullCirc.eval Threshold.interpretation x (Fin.natAdd M1 idx) =
                  true then (1 : ℝ) else 0)) =
            ∑ t : (Fin N × Fin N) × (Fin N × Fin M1),
              outCoeff p (Fin.natAdd r c₂) (Fin.natAdd M1 (e4 t)) *
                (if fullCirc.eval Threshold.interpretation x (Fin.natAdd M1 (e4 t)) =
                  true then (1 : ℝ) else 0) :=
          Fintype.sum_equiv e4.symm _ _ fun idx => by simp [Equiv.apply_symm_apply]
        rw [hreindex]
        have hpt : ∀ t : (Fin N × Fin N) × (Fin N × Fin M1),
            outCoeff p (Fin.natAdd r c₂) (Fin.natAdd M1 (e4 t)) *
              (if fullCirc.eval Threshold.interpretation x (Fin.natAdd M1 (e4 t)) =
                true then (1 : ℝ) else 0) =
            (if t.1.1 = p then
              (if t.1.2 ∈ allowedKeys mode p then xC t.1.2 c₂ t.2.2 / ((t.2.1.val +
                1 : ℕ) : ℝ) else 0) *
              (if (w1 t.2.2 && isMax t.1.2 && decide (cntMax = t.2.1.val + 1)) =
                true then (1 : ℝ) else 0)
            else 0) := by
          rintro ⟨⟨p', q'⟩, ⟨k', u'⟩⟩
          have hout : outCoeff p (Fin.natAdd r c₂) (Fin.natAdd M1 (e4 ((p', q'), (k', u')))) =
              if p' = p ∧ q' ∈ allowedKeys mode p then
                xC q' c₂ u' / ((k'.val + 1 : ℕ) : ℝ)
              else 0 := by
            simp only [outCoeff, Fin.addCases_right, e4, Equiv.trans_apply, Equiv.prodCongr_apply,
              Prod.map_apply, finProdFinEquiv.symm_apply_apply]
          by_cases hpp : p' = p
          · subst hpp
            have heval : fullCirc.eval Threshold.interpretation x (Fin.natAdd M1 (e4 ((p', q'), (k',
              u')))) =
                (w1 u' && isMax q' && decide (cntMax = k'.val + 1)) := by
              simp only [fullCirc, Circuit.eval_comp, e4, Equiv.trans_apply, Equiv.prodCongr_apply,
                Prod.map_apply]
              rw [show geC.eval Threshold.interpretation
                    (pairC.eval Threshold.interpretation
                      (R1.circ.eval Threshold.interpretation x)) =
                    w3 from rfl,
                haha_t w3 p' q' k' u', hw3_w u']
              simp only [hw3_ge, decide_eq_true_eq, isMax, cntMax]
              convert rfl
            rw [hout, heval]
            simp only [true_and, ↓reduceIte]
          · rw [hout]
            simp only [hpp, false_and, ↓reduceIte, zero_mul]
        simp_rw [Fintype.sum_prod_type, hpt]
        rw [Finset.sum_eq_single p]
        · simp
        · intro p' _ hpp; simp [hpp]
        · intro h; exact (h (Finset.mem_univ p)).elim
      rw [hsum4]
      -- Collapse the `(q, k, u)` sum to `∑ q ∈ allowedKeys, (if isMax q then 1 / cntMax else 0) * g
      -- n x q c₂`.
      have hcollapse : ∀ (hnonempty : ∃ q0, q0 ∈ allowedKeys mode p),
          (∑ q : Fin N, ∑ k : Fin N, ∑ u : Fin M1,
            (if q ∈ allowedKeys mode p then xC q c₂ u / ((k.val + 1 : ℕ) : ℝ) else 0) *
              (if (w1 u && isMax q && decide (cntMax = k.val + 1)) = true then (1 : ℝ) else 0)) =
          ∑ q : Fin N,
            (if q ∈ allowedKeys mode p ∧ isMax q = true then (cntMax : ℝ)⁻¹ else 0) *
              g n x q c₂ := by
        intro hne
        -- Prove `1 ≤ cntMax ≤ N` so there is a unique `k0 : Fin N` with `k0.val + 1 = cntMax`.
        let Sfin : Finset (Fin N) := (allowedKeys mode p).toFinset
        have hSne : Sfin.Nonempty := by
          obtain ⟨q0, hq0⟩ := hne
          exact ⟨q0, List.mem_toFinset.mpr hq0⟩
        obtain ⟨qmax, hqmax_mem, hqmax_ge⟩ :=
          Sfin.exists_max_image (fun q => L.score (g n x p) (g n x q)) hSne
        have hqmax_isMax : isMax qmax = true := by
          simp only [isMax, decide_eq_true_eq]
          intro r' hr'
          exact hqmax_ge r' (List.mem_toFinset.mpr hr')
        have hcnt_eq_card : cntMax = (Sfin.filter fun q => isMax q = true).card := by
          dsimp only [cntMax, Sfin]
          have hnodup := nodup_allowedKeys mode p
          have haux : ∀ l : List (Fin N), l.Nodup →
              (l.map fun q => (isMax q).toNat).sum = (l.toFinset.filter fun q => isMax q =
                true).card := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
              rw [List.map_cons, List.sum_cons, ih ht, List.toFinset_cons, Finset.filter_insert]
              cases hma : isMax a
              · simp
              · simp only [Bool.toNat_true, ↓reduceIte]
                rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
          exact haux _ hnodup
        have hcnt_pos : 0 < cntMax := by
          rw [hcnt_eq_card, Finset.card_pos]
          exact ⟨qmax, Finset.mem_filter.mpr ⟨hqmax_mem, hqmax_isMax⟩⟩
        have hcnt_le : cntMax ≤ N := by
          rw [hcnt_eq_card]
          exact (Finset.card_le_univ _).trans (by simp)
        let k0 : Fin N := ⟨cntMax - 1, by omega⟩
        have hk0_eq : k0.val + 1 = cntMax := by dsimp only [k0]; omega
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single k0]
        · by_cases hq_in : q ∈ allowedKeys mode p
          · by_cases hq_max : isMax q = true
            · simp only [hq_in, hq_max, hk0_eq, ↓reduceIte, Bool.and_true, decide_true, and_self]
              rw [← hxC_e x q c₂, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              cases hw : R1.circ.eval Threshold.interpretation x u <;>
                simp [w1, hw, div_eq_inv_mul, mul_comm]
            · simp [hq_in, hq_max]
          · simp [hq_in]
        · intro k _ hkk
          have hne_k : cntMax ≠ k.val + 1 := fun h => hkk (Fin.ext (by omega))
          simp [hne_k]
        · intro h; exact (h (Finset.mem_univ k0)).elim
      cases mode with
      | unmasked =>
        have hne : ∃ q0, q0 ∈ allowedKeys .unmasked p :=
          ⟨⟨0, Nat.succ_pos n⟩, by simp [allowedKeys, List.mem_finRange]⟩
        rw [hcollapse hne]
        have hcnt_card : cntMax = (Finset.univ.filter fun q : Fin (n + 1) =>
            ∀ r' : Fin (n + 1), L.score (g n x p) (g n x r') ≤
              L.score (g n x p) (g n x q)).card := by
          dsimp only [cntMax, allowedKeys]
          have haux : ∀ l : List (Fin N), l.Nodup →
              (l.map fun q => (isMax q).toNat).sum = (l.toFinset.filter fun q => isMax q =
                true).card := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
              rw [List.map_cons, List.sum_cons, ih ht, List.toFinset_cons, Finset.filter_insert]
              cases isMax a
              · simp
              · simp only [Bool.toNat_true, ↓reduceIte]
                rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
          rw [haux _ (List.nodup_finRange N)]
          congr 1
          ext q
          dsimp only [N]
          simp [isMax, allowedKeys, List.mem_finRange]
        dsimp only
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [N] at hcnt_card ⊢
        simp only [aha_eq_ite, mem_allowedKeys_iff, true_and, isMax, decide_eq_true_eq,
          forall_const, hcnt_card, one_div, Finset.mem_filter, Finset.mem_univ]
      | futureMasked =>
        dsimp only
        by_cases hp0 : p.val = 0
        · have hempty : allowedKeys .futureMasked p = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro q hq
            have hlt : q < p := (mem_allowedKeys_iff .futureMasked p q).mp hq
            have := Fin.lt_def.mp hlt; omega
          have hzero : (∑ q : Fin p.val,
              aha (fun j : Fin p.val => L.score (g n x p) (g n x ⟨j.val, j.isLt.trans p.isLt⟩)) q *
                g n x ⟨q.val, q.isLt.trans p.isLt⟩ c₂) = 0 := by
            refine Finset.sum_eq_zero fun q _ => absurd q.isLt (by omega)
          rw [hzero]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ =>
            Finset.sum_eq_zero fun u _ => by simp [hempty]
        · have hne : ∃ q0, q0 ∈ allowedKeys .futureMasked p :=
            ⟨⟨0, Nat.succ_pos n⟩,
              (mem_allowedKeys_iff .futureMasked p _).mpr (Fin.lt_def.mpr (by dsimp; omega))⟩
          rw [hcollapse hne]
          let S_fin : Finset (Fin p.val) := Finset.univ.filter fun q : Fin p.val =>
            ∀ r' : Fin p.val,
              L.score (g n x p) (g n x ⟨r'.val, r'.isLt.trans p.isLt⟩) ≤
              L.score (g n x p) (g n x ⟨q.val, q.isLt.trans p.isLt⟩)
          have hisMax_iff : ∀ q : Fin p.val,
              isMax ⟨q.val, q.isLt.trans p.isLt⟩ = true ↔ q ∈ S_fin := by
            intro q
            simp only [isMax, decide_eq_true_eq, mem_allowedKeys_iff, S_fin, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro h r'; exact h ⟨r'.val, r'.isLt.trans p.isLt⟩ (Fin.lt_def.mpr r'.isLt)
            · intro h r' hr'; exact h ⟨r'.val, Fin.lt_def.mp hr'⟩
          have hcnt_card : cntMax = S_fin.card := by
            dsimp only [cntMax]
            have hnodup := nodup_allowedKeys .futureMasked p
            have haux : ∀ l : List (Fin N), l.Nodup →
                (l.map fun q => (isMax q).toNat).sum = (l.toFinset.filter fun q => isMax q =
                  true).card := by
              intro l hl
              induction l with
              | nil => simp
              | cons a t ih =>
                obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
                rw [List.map_cons, List.sum_cons, ih ht, List.toFinset_cons, Finset.filter_insert]
                cases isMax a
                · simp
                · simp only [Bool.toNat_true, ↓reduceIte]
                  rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
            rw [haux _ hnodup]
            refine Finset.card_bij (fun q _ => ⟨q.val, by
                have hmem := (Finset.mem_filter.mp ‹_›).1
                have hlt := (mem_allowedKeys_iff .futureMasked p q).mp (List.mem_toFinset.mp hmem)
                exact Fin.lt_def.mp hlt⟩)
              (fun q hq => (hisMax_iff _).mp (Finset.mem_filter.mp hq).2)
              (fun q₁ _ q₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun q hq => ⟨⟨q.val, q.isLt.trans p.isLt⟩,
                Finset.mem_filter.mpr
                  ⟨List.mem_toFinset.mpr
                    ((mem_allowedKeys_iff .futureMasked p _).mpr (Fin.lt_def.mpr q.isLt)),
                  (hisMax_iff q).mpr hq⟩, rfl⟩)
          rw [hcnt_card]
          have hsum_sub :
              (∑ q : Fin N,
                (if q ∈ allowedKeys .futureMasked p ∧
                  isMax q = true then (S_fin.card : ℝ)⁻¹ else 0) *
                  g n x q c₂) =
              ∑ q ∈ Finset.univ.filter (fun q : Fin N => q < p),
                (if isMax q = true then (S_fin.card : ℝ)⁻¹ else 0) * g n x q c₂ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => by
              simp only [mem_allowedKeys_iff]
              by_cases hqp : q < p <;> simp [hqp]
          rw [hsum_sub]
          symm
          refine Finset.sum_bij (fun q _ => (⟨q.val, q.isLt.trans p.isLt⟩ : Fin N))
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr q.isLt⟩)
            (fun q₁ _ q₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun q hq => ⟨⟨q.val, Fin.lt_def.mp (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _,
              rfl⟩)
            (fun q _ => by
              simp only [aha_eq_ite, S_fin, Finset.mem_filter, Finset.mem_univ, true_and,
                hisMax_iff, one_div])
  · dsimp only [M_out_bd, N_fn, M1, N]
    have h1 : (n + 1) * R1.M ≤ (n + 1) * M1_bd n := Nat.mul_le_mul_left _ hR1_M
    have h2 : ((n + 1) * (n + 1)) * ((n + 1) * R1.M) ≤
        ((n + 1) * (n + 1)) * ((n + 1) * M1_bd n) := Nat.mul_le_mul_left _ h1
    omega
  · have hd1 := Circuit.depthWith_comp_le (cost := 1) ahaC (geC.comp (pairC.comp R1.circ))
    have hd2 := Circuit.depthWith_comp_le (cost := 1) geC (pairC.comp R1.circ)
    have hd3 := Circuit.depthWith_comp_le (cost := 1) pairC R1.circ
    simp only [Circuit.depthWith_one] at hd1 hd2 hd3
    dsimp only [fullCirc]
    omega
  · have hM2_le : M2 ≤ M2_bd n := by
      dsimp only [M2, M2_bd, M1]
      have : R1.M * R1.M ≤ M1_bd n * M1_bd n := Nat.mul_le_mul hR1_M hR1_M
      omega
    have hpow : (M2 + 2) ^ 5 ≤ (M2_bd n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hge_le : N * (N * N) * (64 * (M2 + 2) ^ 5 + M2 + 2) ≤
        N_fn n * (N_fn n * N_fn n) * (64 * (M2_bd n + 2) ^ 5 + M2_bd n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have hpair_le : M1 * M1 ≤ M1_bd n * M1_bd n := Nat.mul_le_mul hR1_M hR1_M
    have haha_le : (N * N) * (N * M1) ≤ (N_fn n * N_fn n) * (N_fn n * M1_bd n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR1_M)
    dsimp only [fullCirc, sz_out_bd, N_fn, M2, M1,
      N] at hge_le hpair_le haha_le hge_s haha_s hpair_s ⊢
    simp only [Circuit.size_comp, hpair_s]
    omega

private theorem seqPolyFamily_plLayerStack {d s : ℕ} (tokenEm : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) (st : PLLayerStack d s) :
    SeqPolyFamily (fun n => n + 1) (fun n x => st.eval aha (inputSeqBit tokenEm pe n x)) := by
  induction st with
  | nil => exact seqPolyFamily_input tokenEm pe
  | snoc prev lay mode ih => exact seqPolyFamily_plAttentionLayer ih lay mode

private theorem eval_plStack_cast_eq {d s n m : ℕ} (h : n = m) (wt : WeightNormalizer)
    (st : PLLayerStack d s) (x : Fin (n + 1) → Fin d → ℝ) (y : Fin (m + 1) → Fin d → ℝ)
    (hxy : ∀ i : Fin (n + 1), x i = y (Fin.cast (congrArg (· + 1) h) i))
    (i : Fin (n + 1)) :
    st.eval wt x i = st.eval wt y (Fin.cast (congrArg (· + 1) h) i) := by
  subst h
  have hEq : x = y := funext fun j => hxy j
  subst hEq; rfl

/-! ### Embedding bilinear `Transformer` into `PLTransformer` -/

private def AttentionLayer.toPL {r s : ℕ} (L : AttentionLayer r s) : PLAttentionLayer r s where
  A := L.A
  B := L.B
  bias := PiecewiseLinear.zero (r + r) 1
  C := L.C

private theorem AttentionLayer.eval_toPL {r s : ℕ} (L : AttentionLayer r s) (wt : WeightNormalizer)
    (m : MaskMode) {n : ℕ} (x : Fin n → Fin r → ℝ) :
    L.toPL.eval wt m x = L.eval wt m x := by
  cases m with
  | unmasked =>
    funext i
    simp [AttentionLayer.toPL, PLAttentionLayer.eval_unmasked, AttentionLayer.eval_unmasked,
      PLAttentionLayer.score_eq_add, AttentionLayer.score_eq_dot]
  | futureMasked =>
    funext i
    simp [AttentionLayer.toPL, PLAttentionLayer.eval_futureMasked, AttentionLayer.eval_futureMasked,
      PLAttentionLayer.score_eq_add, AttentionLayer.score_eq_dot]

private def LayerStack.toPL : {d s : ℕ} → LayerStack d s → PLLayerStack d s
  | d, _, .nil _ => .nil d
  | _, _, .snoc prev lay mode => .snoc prev.toPL lay.toPL mode

private theorem LayerStack.eval_toPL {d s : ℕ} (st : LayerStack d s) (wt : WeightNormalizer)
    {n : ℕ} (x : Fin n → Fin d → ℝ) :
    st.toPL.eval wt x = st.eval wt x := by
  induction st with
  | nil => simp [LayerStack.toPL, PLLayerStack.eval_nil, LayerStack.eval_nil]
  | snoc prev lay mode ih =>
    simp [LayerStack.toPL, PLLayerStack.eval_snoc, LayerStack.eval_snoc, ih,
      AttentionLayer.eval_toPL]

private def Transformer.toPL {α : Type*} {d s : ℕ} (T : Transformer α d s) :
    PLTransformer α d s where
  layers := T.layers.toPL
  tokenEm := T.tokenEm
  pe := T.pe
  acceptVec := T.acceptVec

private theorem Transformer.accepts_toPL {α : Type*} {d s : ℕ} (T : Transformer α d s)
    (wt : WeightNormalizer) :
    T.toPL.accepts wt = T.accepts wt := by
  ext w
  change 0 < dot T.acceptVec (T.layers.toPL.eval wt (T.inputSeq w) (Fin.last w.length)) ↔
    0 < dot T.acceptVec (T.layers.eval wt (T.inputSeq w) (Fin.last w.length))
  rw [LayerStack.eval_toPL]

/-! ### Theorem 3 (`main.tex:637-639`): `AHAT ⊆ TC⁰` -/

/-- **Theorem 3 (`main.tex:637-639`)** for piecewise-linear-score AHATs with arbitrary PEs and
arbitrary per-layer masking modes: every recognized binary language belongs to `TC0`. -/
theorem plTransformer_accepts_aha_mem_TC0 {d s : ℕ} (T : PLTransformer Bool d s) :
    T.accepts aha ∈ TC0 := by
  rw [TC0_eq_constDepth_threshold, ConstDepth.mem_iff]
  obtain ⟨D, M_bd, sz_bd, hM_poly, hsz_poly, hR⟩ :=
    seqPolyFamily_plLayerStack T.tokenEm T.pe T.layers
  let sz_fin : ℕ → ℕ := fun n => sz_bd n + (64 * (M_bd n + 2) ^ 5 + M_bd n + 1)
  have hsz_fin : PolynomiallyBounded sz_fin :=
    hsz_poly.add ((((PolynomiallyBounded.const 64).mul
      ((hM_poly.add (PolynomiallyBounded.const 2)).pow 5)).add hM_poly).add
      (PolynomiallyBounded.const 1))
  refine ⟨D + 15, sz_fin, hsz_fin, fun n => ?_⟩
  obtain ⟨R, hReval, hRM, hRD, hRsz⟩ := hR n
  let α : Fin R.M → ℝ := fun t => ∑ c : Fin s, T.acceptVec c * R.coeff (Fin.last n) c t
  obtain ⟨readC, hread_e, hread_d, hread_s⟩ := exists_threshold_circuit_of_real_ltf α 0
  refine ⟨readC.comp R.circ, ?_, ?_, ?_⟩
  · intro x
    funext j
    fin_cases j
    change (readC.comp R.circ).eval Threshold.interpretation x 0 =
      single ((T.accepts aha).slice n) x 0
    simp only [Circuit.eval_comp, hread_e, single_apply]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Language.slice_eq_true_iff]
    change (0 < ∑ t : Fin R.M,
        α t * (if R.circ.eval Threshold.interpretation x t then (1 : ℝ) else 0)) ↔
      0 < dot T.acceptVec
        (T.layers.eval aha (T.inputSeq (List.ofFn x)) (Fin.last (List.ofFn x).length))
    have hin : T.layers.eval aha (T.inputSeq (List.ofFn x)) (Fin.last (List.ofFn x).length) =
        T.layers.eval aha (inputSeqBit T.tokenEm T.pe n x) (Fin.last n) := by
      have hfin : Fin.cast (congrArg (· + 1) (List.length_ofFn (f := x)))
          (Fin.last (List.ofFn x).length) = Fin.last n := Fin.ext (by simp)
      rw [eval_plStack_cast_eq (List.length_ofFn (f := x)) aha T.layers
        (T.inputSeq (List.ofFn x)) (inputSeqBit T.tokenEm T.pe n x)
        (fun i => by
          funext c
          simp only [PLTransformer.inputSeq_eq_add, inputSeqBit, List.length_ofFn, Fin.val_cast]
          split_ifs with h
          · simp [List.getElem_ofFn]
          · rfl) (Fin.last _), hfin]
    rw [hin, dot_eq_sum]
    have hdot_eq : (∑ t : Fin R.M, α t *
          (if R.circ.eval Threshold.interpretation x t then (1 : ℝ) else 0)) =
        ∑ c : Fin s, T.acceptVec c *
          T.layers.eval aha (inputSeqBit T.tokenEm T.pe n x) (Fin.last n) c := by
      simp_rw [← hReval x (Fin.last n), SeqRep.eval, α, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
    rw [hdot_eq]
  · have hd := Circuit.depthWith_comp_le (cost := 1) readC R.circ
    simp only [Circuit.depthWith_one] at hd
    omega
  · rw [Circuit.size_comp]
    have hpow : (M_bd n + 2) ^ 5 ≥ (R.M + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    dsimp only [sz_fin]
    omega

/-- **Theorem 3 (`main.tex:637-639`)**: every language recognized by a mixed-masking AHAT with
arbitrary position embeddings belongs to `Cslib.Circuits.Boolean.TC0`. -/
theorem mixedAHAT_PE_subset_TC0 {d s : ℕ} (T : Transformer Bool d s) :
    T.accepts aha ∈ TC0 := by
  rw [← T.accepts_toPL aha]
  exact plTransformer_accepts_aha_mem_TC0 T.toPL

/-- **Theorem 3 (`main.tex:637-639`)**: `InMixedAHAT_PE L → L ∈ TC0`. -/
theorem inMixedAHAT_PE_subset_TC0 {L : Language Bool} (h : InMixedAHAT_PE L) : L ∈ TC0 := by
  obtain ⟨_, _, T, rfl⟩ := h
  exact mixedAHAT_PE_subset_TC0 T

/-- **Theorem 3 (`main.tex:637-639`)**: `InAHAT_PE L → L ∈ TC0` (unmasked AHAT with PEs). -/
theorem ahat_PE_subset_TC0 {L : Language Bool} (h : InAHAT_PE L) : L ∈ TC0 := by
  obtain ⟨_, _, T, _, rfl⟩ := h
  exact mixedAHAT_PE_subset_TC0 T

/-- **Theorem 3 (`main.tex:637-639`)**: `InMaskedAHAT_PE L → L ∈ TC0`
(strict-future-masked AHAT with PEs). -/
theorem maskedAHAT_PE_subset_TC0 {L : Language Bool} (h : InMaskedAHAT_PE L) : L ∈ TC0 := by
  obtain ⟨_, _, T, _, rfl⟩ := h
  exact mixedAHAT_PE_subset_TC0 T

/-- **Theorem 3 (`main.tex:637-639`)**: `InPLAHAT_PE L → L ∈ TC0`
(piecewise-linear-score AHAT with PEs). -/
theorem plAHAT_PE_subset_TC0 {L : Language Bool} (h : InPLAHAT_PE L) : L ∈ TC0 := by
  obtain ⟨_, _, T, _, rfl⟩ := h
  exact plTransformer_accepts_aha_mem_TC0 T

end Papers.arxiv_2509_24024
