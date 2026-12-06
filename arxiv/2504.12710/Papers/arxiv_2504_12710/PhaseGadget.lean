module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.Circuits

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qudit Phase Gadget Algebra and Parameter Transform (`arXiv:2504.12710`, Section 3.2, Lemma 1)

Algebraic reduction laws for qudit phase gadgets `P_{α,s,t}`, three-part decomposition via linear
`SUM_d` circuits `ℒ_s`, the parameter transform matrices `A` and `B` of Lemma 1 (`lem:trans`),
invertibility `A * B = 1` over prime qudit dimension `d` (`ZMod d = 𝔽_d`), projective grouping of
phase gadgets, fast `d`-ary DFT factorization of `B *ᵥ β`, and composite-dimension counterexamples
at `d = 4`.

## Main results
* `phaseGadget_comm`, `phaseGadget_mul_same`, `phaseGadget_scale_unit`,
  `phaseGadget_reduce_nonzero`, `phaseGadget_reduce_zero`: algebraic reduction rules (Section 3.2).
* `linearSumCircuit`, `phaseGadget_eq_linearSumCircuit_conj`: three-part circuit decomposition of
  a qudit phase gadget via `ℒ_s` and `ℒ_s⁻¹` (Section 3.2, Fig. 5).
* `transMatA`, `transMatB`, `transMatA_mul_transMatB`, `transMatB_mul_transMatA`: exact inverse
  relation `A * B = B * A = I` for prime `d` (Lemma 1, `lem:trans`).
* `lemma1_diagUnitary_phaseGadget_decomp`: decomposition of any `n`-qudit diagonal unitary into at
  most `d^n - 1` phase gadgets in `𝒮_n` up to global phase (Lemma 1).
* `exists_projRep_phase_decomp`: projective grouping into `(d^n - 1)/(d - 1)` lines.
* `transMatA_mul_transMatB_ne_one_four`, `not_phaseGadget_S_decomp_four_one`,
  `not_projReps_span_four_two`: counterexamples showing prime `d` is necessary at `d = 4`.
-/

public section

namespace Papers.arxiv_2504_12710

open scoped Matrix
open Matrix

/-! ### 1. Algebraic laws of qudit phase gadgets (Sections 2.2 and 3.2) -/

/-- Any two qudit phase gadgets commute (both are diagonal). -/
theorem phaseGadget_comm {d n : ℕ} [NeZero d] (α₁ α₂ : ℝ) (s₁ s₂ : Fin n → ZMod d)
    (t₁ t₂ : ZMod d) :
    phaseGadget α₁ s₁ t₁ * phaseGadget α₂ s₂ t₂ =
      phaseGadget α₂ s₂ t₂ * phaseGadget α₁ s₁ t₁ := by
  rw [phaseGadget_eq_diagUnitary, phaseGadget_eq_diagUnitary]
  exact diagUnitary_comm _ _

/-- Product of a commuting finite family of phase gadgets over a `Finset`. -/
noncomputable def phaseGadgetProd {ι : Type*} {d n : ℕ} [NeZero d] (S : Finset ι)
    (α : ι → ℝ) (s : ι → Fin n → ZMod d) (t : ι → ZMod d) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  S.noncommProd (fun i ↦ phaseGadget (α i) (s i) (t i))
    (show (S : Set ι).Pairwise (Function.onFun Commute fun i ↦ phaseGadget (α i) (s i) (t i)) from
      fun _ _ _ _ _ ↦ phaseGadget_comm _ _ _ _ _ _)

theorem phaseGadgetProd_eq_diagUnitary {ι : Type*} {d n : ℕ} [NeZero d] (S : Finset ι)
    (α : ι → ℝ) (s : ι → Fin n → ZMod d) (t : ι → ZMod d) :
    phaseGadgetProd S α s t =
      diagUnitary fun x ↦ ∑ i ∈ S, if dotProduct x (s i) = t i then α i else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [phaseGadgetProd, Finset.noncommProd_empty, Finset.sum_empty]
    exact diagUnitary_zero.symm
  | insert a S ha ih =>
    rw [phaseGadgetProd, Finset.noncommProd_insert_of_notMem S a _ _ ha]
    change phaseGadget (α a) (s a) (t a) * phaseGadgetProd S α s t = _
    rw [ih, phaseGadget_eq_diagUnitary, diagUnitary_mul]
    congr 1
    ext x
    simp [Finset.sum_insert ha]

/-- Product of a list of qudit phase gadgets `(α_j, s_j, t_j)` (a qudit phase gadget circuit). -/
noncomputable def phaseGadgetListProd {d n : ℕ} [NeZero d]
    (L : List (ℝ × (Fin n → ZMod d) × ZMod d)) :
    Matrix.unitaryGroup (Fin n → ZMod d) ℂ :=
  (L.map fun p ↦ phaseGadget p.1 p.2.1 p.2.2).prod

theorem phaseGadgetListProd_eq_diagUnitary {d n : ℕ} [NeZero d]
    (L : List (ℝ × (Fin n → ZMod d) × ZMod d)) :
    phaseGadgetListProd L =
      diagUnitary fun x ↦ (L.map fun p ↦ if dotProduct x p.2.1 = p.2.2 then p.1 else 0).sum := by
  induction L with
  | nil =>
    simp only [phaseGadgetListProd, List.map_nil, List.prod_nil, List.sum_nil]
    exact diagUnitary_zero.symm
  | cons p ps ih =>
    simp only [phaseGadgetListProd, List.map_cons, List.prod_cons]
    change phaseGadget p.1 p.2.1 p.2.2 * phaseGadgetListProd ps = _
    rw [ih, phaseGadget_eq_diagUnitary, diagUnitary_mul]
    rfl

/-- Two phase gadgets with the same `(s, t)` merge by adding angles. -/
theorem phaseGadget_mul_same {d n : ℕ} [NeZero d] (α₁ α₂ : ℝ) (s : Fin n → ZMod d) (t : ZMod d) :
    phaseGadget α₁ s t * phaseGadget α₂ s t = phaseGadget (α₁ + α₂) s t := by
  rw [phaseGadget_eq_diagUnitary, phaseGadget_eq_diagUnitary, phaseGadget_eq_diagUnitary,
    diagUnitary_mul]
  congr 1
  ext x
  simp only [Pi.add_apply]
  split_ifs <;> ring

/-- A phase gadget with angle `0` is the identity. -/
theorem phaseGadget_zero_angle {d n : ℕ} [NeZero d] (s : Fin n → ZMod d) (t : ZMod d) :
    phaseGadget (d := d) 0 s t = 1 := by
  rw [phaseGadget_eq_diagUnitary, ← diagUnitary_zero]
  congr 1
  ext x
  simp

/-- Scaling `(s, t)` by any unit `k : (ZMod d)ˣ` leaves `P_{α,s,t}` unchanged. -/
theorem phaseGadget_scale_unit {d n : ℕ} [NeZero d] (α : ℝ) (s : Fin n → ZMod d) (t : ZMod d)
    (k : (ZMod d)ˣ) :
    phaseGadget α s t = phaseGadget α ((k : ZMod d) • s) ((k : ZMod d) * t) := by
  rw [phaseGadget_eq_diagUnitary, phaseGadget_eq_diagUnitary]
  congr 1
  ext x
  have hiff : dotProduct x s = t ↔ dotProduct x ((k : ZMod d) • s) = (k : ZMod d) * t := by
    rw [dotProduct_smul, smul_eq_mul]
    constructor
    · intro h; rw [h]
    · intro h
      have h1 := congr_arg ((k⁻¹ : ZMod d) * ·) h
      simpa [← mul_assoc] using h1
  by_cases h : dotProduct x s = t
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr h))]

/-- Over prime `d`, any phase gadget with `t ≠ 0` reduces to `P_{α, t⁻¹ • s, 1}` (Section 3.2). -/
theorem phaseGadget_reduce_nonzero {d n : ℕ} [Fact (Nat.Prime d)] (α : ℝ) (s : Fin n → ZMod d)
    {t : ZMod d} (ht : t ≠ 0) :
    phaseGadget α s t = phaseGadget α (t⁻¹ • s) 1 := by
  have h := phaseGadget_scale_unit α s t (Units.mk0 t⁻¹ (inv_ne_zero ht))
  simpa [inv_mul_cancel₀ ht] using h

/-- Over prime `d`, any phase gadget with `t = 0` reduces to a global phase `e^{i α}` times
`d - 1` phase gadgets with `t = 1` (Section 3.2). -/
theorem phaseGadget_reduce_zero {d n : ℕ} [Fact (Nat.Prime d)] (α : ℝ) (s : Fin n → ZMod d) :
    phaseGadget α s 0 =
      diagUnitary (fun _ ↦ α) *
        phaseGadgetProd (Finset.univ.filter (· ≠ (0 : ZMod d)))
          (fun _ ↦ -α) (fun j ↦ j • s) (fun _ ↦ 1) := by
  rw [phaseGadget_eq_diagUnitary, phaseGadgetProd_eq_diagUnitary, diagUnitary_mul]
  congr 1
  ext x
  simp only [Pi.add_apply]
  by_cases h0 : dotProduct x s = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    have hsum : (∑ j ∈ Finset.univ.filter (· ≠ (0 : ZMod d)),
        if dotProduct x (j • s) = 1 then -α else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [dotProduct_smul, smul_eq_mul, h0, mul_zero]
      simp
    rw [hsum, add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have hinv_mem : (dotProduct x s)⁻¹ ∈ Finset.univ.filter (· ≠ (0 : ZMod d)) := by
      simp [inv_ne_zero h0]
    have hsum : (∑ j ∈ Finset.univ.filter (· ≠ (0 : ZMod d)),
        if dotProduct x (j • s) = 1 then -α else 0) = -α := by
      rw [Finset.sum_eq_single (dotProduct x s)⁻¹]
      · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ h0]
        simp
      · intro j _ hjne
        have hne1 : j * dotProduct x s ≠ 1 := by
          intro heq
          apply hjne
          have h1 := congr_arg (· * (dotProduct x s)⁻¹) heq
          simpa [mul_assoc, mul_inv_cancel₀ h0] using h1
        rw [dotProduct_smul, smul_eq_mul]
        simp [hne1]
      · intro hnot; exact absurd hinv_mem hnot
    rw [hsum]
    ring

/-! ### 2. Linear `SUM_d` circuit `ℒ_s` and three-part phase gadget decomposition -/

/-- Repeat a single `SUM_{ctrl,tgt}` gate `k` times sequentially. -/
def repeatSum {d n : ℕ} [NeZero d] (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (k : ℕ) :
    QuditCircuit d n :=
  QuditCircuit.ofGates (List.replicate k (QuditGate.sum ctrl tgt hne))

theorem tracks_repeatSum {d n : ℕ} [NeZero d] (st : Fin (n + 0) → (Fin n → ZMod d))
    (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (k : ℕ) :
    Tracks (m := 0) (repeatSum ctrl tgt hne k)
      st (Function.update st tgt (st tgt + (k : ZMod d) • st ctrl)) 0 := by
  induction k with
  | zero =>
    have hst : Function.update st tgt (st tgt + ((0 : ℕ) : ZMod d) • st ctrl) = st := by
      ext i
      by_cases hi : i = tgt
      · subst hi; simp
      · simp [hi]
    rw [hst]
    simpa [repeatSum, QuditCircuit.ofGates_nil] using tracks_nil (d := d) (n := n) (m := 0) st
  | succ k ih =>
    have hrep : repeatSum (d := d) ctrl tgt hne (k + 1) =
        repeatSum ctrl tgt hne k ++ QuditCircuit.ofGate (QuditGate.sum ctrl tgt hne) := by
      rw [repeatSum, List.replicate_succ', QuditCircuit.ofGates_append,
        QuditCircuit.ofGates_singleton]
      rfl
    rw [hrep]
    have h1 := tracks_sum (m := 0)
      (Function.update st tgt (st tgt + (k : ZMod d) • st ctrl)) ctrl tgt hne
    refine tracks_congr (tracks_append ih h1) ?_ (by simp)
    ext i j
    by_cases hi : i = tgt
    · subst hi
      simp [hne, add_smul, add_assoc]
    · simp [hi]

/-- Linear `SUM_d` fan-in circuit `ℒ_s` for a string `s` with target wire `tgt`
(applying `SUM_{i,tgt}^{s_i}` for every `i ≠ tgt`; Section 2.1, Fig. 2). -/
def linearSumCircuit {d n : ℕ} [NeZero d] (s : Fin n → ZMod d) (tgt : Fin n) :
    QuditCircuit d n :=
  ((List.finRange n).filter (· ≠ tgt)).flatMap fun i ↦
    if h : i ≠ tgt then repeatSum i tgt h (s i).val else []

theorem tracks_linearSumCircuit {d n : ℕ} [NeZero d] (s : Fin n → ZMod d) (tgt : Fin n)
    (htgt : s tgt = 1) :
    Tracks (m := 0) (linearSumCircuit s tgt)
      (initWireState d n 0) (Function.update (initWireState d n 0) tgt s) 0 := by
  have hstep : ∀ (L : List (Fin n)), L.Nodup → (∀ i ∈ L, i ≠ tgt) →
      ∀ (acc : Fin n → ZMod d),
        Tracks (m := 0)
          (L.flatMap fun i ↦ if h : i ≠ tgt then repeatSum i tgt h (s i).val else [])
          (Function.update (initWireState d n 0) tgt acc)
          (Function.update (initWireState d n 0) tgt
            (acc + (L.map fun i ↦ s i • Pi.single i (1 : ZMod d)).sum)) 0 := by
    intro L hnd hne acc
    induction L generalizing acc with
    | nil =>
      simpa using tracks_nil (d := d) (n := n) (m := 0)
        (Function.update (initWireState d n 0) tgt acc)
    | cons i is ih =>
      have hnd' := List.nodup_cons.mp hnd
      have hi : i ≠ tgt := hne i List.mem_cons_self
      have his : ∀ j ∈ is, j ≠ tgt := fun j hj ↦ hne j (List.mem_cons_of_mem _ hj)
      rw [List.flatMap_cons, dite_eq_left_of_eq_true (eq_true hi)]
      have h1 := tracks_repeatSum (Function.update (initWireState d n 0) tgt acc) i tgt hi (s i).val
      have hst1 : Function.update (Function.update (initWireState d n 0) tgt acc) tgt
          (Function.update (initWireState d n 0) tgt acc tgt +
            ((s i).val : ZMod d) • Function.update (initWireState d n 0) tgt acc i) =
          Function.update (initWireState d n 0) tgt (acc + s i • Pi.single i (1 : ZMod d)) := by
        ext w j
        by_cases hw : w = tgt
        · subst hw
          simp [hi, initWireState_apply]
        · simp [hw]
      have h1' := tracks_congr h1 hst1 rfl
      have h2 := ih hnd'.2 his (acc + s i • Pi.single i (1 : ZMod d))
      refine tracks_congr (tracks_append h1' h2) ?_ (by simp)
      ext w j
      by_cases hw : w = tgt
      · subst hw; simp [add_assoc]
      · simp [hw]
  have hinit : initWireState d n 0 =
      Function.update (initWireState d n 0) tgt (Pi.single tgt 1) := by
    ext w j
    by_cases hw : w = tgt
    · subst hw; simp [initWireState_apply]
    · simp [hw]
  have hfilt_nd : ((List.finRange n).filter (· ≠ tgt)).Nodup :=
    (List.nodup_finRange n).filter _
  have hfilt_ne : ∀ i ∈ (List.finRange n).filter (· ≠ tgt), i ≠ tgt := by
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  have hmain := hstep _ hfilt_nd hfilt_ne (Pi.single tgt 1)
  rw [← hinit] at hmain
  refine tracks_congr hmain ?_ rfl
  ext w j
  by_cases hw : w = tgt
  · subst w
    simp only [Function.update_self, Pi.add_apply]
    have hlist : ((((List.finRange n).filter (· ≠ tgt)).map
        fun i ↦ s i • Pi.single i (1 : ZMod d)).sum) j =
        ∑ i ∈ Finset.univ.filter (· ≠ tgt), (s i • Pi.single i (1 : ZMod d)) j := by
      have h1 : ∀ (L : List (Fin n)) (f : Fin n → Fin n → ZMod d),
          ((L.map f).sum) j = (L.map fun i ↦ f i j).sum := by
        intro L f
        induction L with
        | nil => simp
        | cons a l ihl => simp [ihl]
      rw [h1]
      have hto : ((List.finRange n).filter (· ≠ tgt)).toFinset =
          Finset.univ.filter (· ≠ tgt) := by
        ext k; simp
      rw [← hto, List.sum_toFinset _ hfilt_nd]
    rw [hlist]
    by_cases hjt : j = tgt
    · subst j
      have h0 : (∑ i ∈ Finset.univ.filter (· ≠ tgt),
          (s i • Pi.single i (1 : ZMod d)) tgt) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hne : i ≠ tgt := by simpa using (Finset.mem_filter.mp hi).2
        simp [hne.symm]
      rw [h0, add_zero, Pi.single_eq_same, htgt]
    · rw [Pi.single_eq_of_ne hjt, zero_add]
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same]
      · intro i _ hij
        simp [hij.symm]
      · intro hj
        exact absurd (by simp [hjt]) hj
  · simp [hw]

/-- Three-part decomposition `P_{α,s,t} = ℒ_s⁻¹ · R_{d,z}^{(t)}(α) · ℒ_s` for any string `s` with
`s tgt = 1` (Section 3.2, Fig. 5). -/
theorem phaseGadget_eq_linearSumCircuit_conj {d n : ℕ} [NeZero d] (α : ℝ)
    (s : Fin n → ZMod d) (tgt : Fin n) (htgt : s tgt = 1) (t : ZMod d) :
    phaseGadget α s t =
      QuditCircuit.eval
        (linearSumCircuit s tgt ++
         QuditCircuit.ofGate (QuditGate.single tgt (phaseGate fun a ↦ if a = t then α else 0)) ++
         QuditCircuit.adjoint (linearSumCircuit s tgt)) := by
  have hL := tracks_linearSumCircuit s tgt htgt
  have hP := tracks_phaseGate (m := 0)
    (Function.update (initWireState d n 0) tgt s) tgt (fun a ↦ if a = t then α else 0)
  have h1 : ∀ x : Fin n → ZMod d,
      Cslib.Quantum.unitaryEquiv (QuditCircuit.eval (QuditCircuit.adjoint (linearSumCircuit s tgt)))
        (Cslib.Quantum.ket fun w : Fin n ↦
          dotProduct (Function.update (initWireState d n 0) tgt s w) x) =
      Cslib.Quantum.ket (zeroPad (m := 0) x) := by
    intro x
    have hx : Cslib.Quantum.unitaryEquiv (QuditCircuit.eval (linearSumCircuit s tgt))
        (Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) =
        Cslib.Quantum.ket fun w : Fin n ↦
          dotProduct (Function.update (initWireState d n 0) tgt s w) x := by
      simpa using hL.apply x
    have hdot : (fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) = zeroPad (m := 0) x :=
      initWireState_dot (m := 0) x
    rw [QuditCircuit.eval_adjoint, ← hx, ← Cslib.Quantum.unitaryEquiv_mul, inv_mul_cancel,
      Cslib.Quantum.unitaryEquiv_one, hdot]
  have hket : ∀ x : Fin n → ZMod d,
      Cslib.Quantum.unitaryEquiv (phaseGadget α s t) (Cslib.Quantum.ket x) =
      Cslib.Quantum.unitaryEquiv
        (QuditCircuit.eval (linearSumCircuit s tgt ++
          QuditCircuit.ofGate (QuditGate.single tgt (phaseGate fun a ↦ if a = t then α else 0)) ++
          QuditCircuit.adjoint (linearSumCircuit s tgt)))
        (Cslib.Quantum.ket x) := by
    intro x
    have hzero : zeroPad (m := 0) x = x := by
      ext i; simp [zeroPad_apply]
    have hxL : Cslib.Quantum.unitaryEquiv (QuditCircuit.eval (linearSumCircuit s tgt))
        (Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) =
        Cslib.Quantum.ket fun w : Fin n ↦
          dotProduct (Function.update (initWireState d n 0) tgt s w) x := by
      simpa using hL.apply x
    have hxP : Cslib.Quantum.unitaryEquiv
        (QuditCircuit.eval (QuditCircuit.ofGate
          (QuditGate.single tgt (phaseGate fun a ↦ if a = t then α else 0))))
        (Cslib.Quantum.ket fun w : Fin n ↦
          dotProduct (Function.update (initWireState d n 0) tgt s w) x) =
        Complex.exp (Complex.I * (if dotProduct s x = t then α else 0)) •
          Cslib.Quantum.ket fun w : Fin n ↦
            dotProduct (Function.update (initWireState d n 0) tgt s w) x := by
      simpa [Function.update_self] using hP.apply x
    rw [QuditCircuit.eval_append, QuditCircuit.eval_append, Cslib.Quantum.unitaryEquiv_mul,
      Cslib.Quantum.unitaryEquiv_mul]
    have hdot : (fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x) = zeroPad (m := 0) x :=
      initWireState_dot (m := 0) x
    have hx1 : Cslib.Quantum.ket x =
        Cslib.Quantum.ket fun w : Fin n ↦ dotProduct (initWireState d n 0 w) x := by
      rw [hdot, hzero]
    rw [hx1, hxL, hxP, map_smul, h1 x, hzero, ← hx1, unitaryEquiv_phaseGadget_ket]
    have hcomm : dotProduct s x = dotProduct x s := dotProduct_comm s x
    rw [hcomm]
  ext y x
  have h := congr_arg (fun v : QuditState d n ↦ v.ofLp y) (hket x)
  simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h

/-- Exponential Pauli-product decomposition into `d` complex-angle phase gadgets (corrected form
of the inline remark in Section 3.2: `α ω^j` in place of `α^j`). -/
theorem exp_pauli_prod_eq_prod_phaseGadgets {d n : ℕ} [NeZero d] (α : ℂ) (s : Fin n → ZMod d) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    Matrix.diagonal
        (fun x : Fin n → ZMod d ↦ Complex.exp (Complex.I * α * ω ^ (dotProduct x s).val)) =
      Finset.univ.noncommProd
        (fun j : ZMod d ↦ Matrix.diagonal (fun x : Fin n → ZMod d ↦
          Complex.exp (Complex.I * (α * ω ^ j.val) * (if dotProduct x s = j then 1 else 0))))
        (show ((Finset.univ : Finset (ZMod d)) : Set (ZMod d)).Pairwise
            (Function.onFun Commute fun j : ZMod d ↦ Matrix.diagonal (fun x : Fin n → ZMod d ↦
              Complex.exp (Complex.I * (α * ω ^ j.val) * (if dotProduct x s = j then 1 else 0))))
          from fun a _ b _ _ ↦ by
            change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
            simp only [Matrix.diagonal_mul_diagonal]
            congr 1; ext x; ring) := by
  intro ω
  have hprod : ∀ (S : Finset (ZMod d)) (f : ZMod d → (Fin n → ZMod d) → ℂ),
      S.noncommProd (fun j ↦ Matrix.diagonal (fun x ↦ Complex.exp (f j x)))
        (show (S : Set (ZMod d)).Pairwise
            (Function.onFun Commute fun j ↦ Matrix.diagonal (fun x ↦ Complex.exp (f j x))) from
          fun a _ b _ _ ↦ by
            change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
            simp only [Matrix.diagonal_mul_diagonal]
            congr 1; ext x; ring) =
        Matrix.diagonal (fun x ↦ Complex.exp (∑ j ∈ S, f j x)) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.noncommProd_empty]
      ext x y
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S a _ _ ha, ih, Matrix.diagonal_mul_diagonal]
      congr 1
      ext x
      rw [Finset.sum_insert ha, Complex.exp_add]
  rw [hprod]
  congr 1
  ext x
  congr 1
  rw [Finset.sum_eq_single (dotProduct x s)]
  · simp [mul_assoc]
  · intro j _ hj
    simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. Parameter transform matrices `A` and `B` and Lemma 1 (`lem:trans`) -/

/-- Nonzero strings `s ∈ (ZMod d)^n \ {0}` indexing the phase gadgets in `𝒮_n` (Section 3.2). -/
abbrev NonzeroVec (d n : ℕ) : Type := { s : Fin n → ZMod d // s ≠ 0 }

theorem card_nonzeroVec (d n : ℕ) [NeZero d] :
    Fintype.card (NonzeroVec d n) = d ^ n - 1 := by
  classical
  have h : Fintype.card (NonzeroVec d n) + 1 = Fintype.card (Fin n → ZMod d) := by
    have hcompl : Fintype.card { s : Fin n → ZMod d // s ≠ 0 } =
        Fintype.card (Fin n → ZMod d) - Fintype.card { s : Fin n → ZMod d // s = 0 } := by
      have h1 := Fintype.card_subtype_compl (fun s : Fin n → ZMod d ↦ s = 0)
      simp only [ne_eq]
      exact h1
    have hcard0 : Fintype.card { s : Fin n → ZMod d // s = 0 } = 1 :=
      Fintype.card_ofSubsingleton ⟨0, rfl⟩
    rw [hcompl, hcard0]
    have hpos : 1 ≤ Fintype.card (Fin n → ZMod d) := Fintype.card_pos
    omega
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  omega

/-- Forward parameter transform matrix `A_{ij} = δ_1(⟨s_i, s_j⟩)` of Lemma 1 (`lem:trans`). -/
def transMatA (d n : ℕ) : Matrix (NonzeroVec d n) (NonzeroVec d n) ℝ :=
  Matrix.of fun i j ↦ if dotProduct i.1 j.1 = 1 then 1 else 0

/-- Inverse parameter transform matrix
`B_{ij} = d^{-(n-1)} (δ_1(⟨s_i, s_j⟩) - δ_0(⟨s_i, s_j⟩))` of Lemma 1 (`lem:trans`). -/
noncomputable def transMatB (d n : ℕ) : Matrix (NonzeroVec d n) (NonzeroVec d n) ℝ :=
  Matrix.of fun i j ↦
    ((if dotProduct i.1 j.1 = 1 then (1 : ℝ) else 0) -
     (if dotProduct i.1 j.1 = 0 then 1 else 0)) / (d : ℝ) ^ (n - 1)

theorem transMatA_apply {d n : ℕ} (i j : NonzeroVec d n) :
    transMatA d n i j = if dotProduct i.1 j.1 = 1 then 1 else 0 := by rfl

theorem transMatB_apply {d n : ℕ} (i j : NonzeroVec d n) :
    transMatB d n i j =
      ((if dotProduct i.1 j.1 = 1 then (1 : ℝ) else 0) -
       (if dotProduct i.1 j.1 = 0 then 1 else 0)) / (d : ℝ) ^ (n - 1) := by rfl

/-- Over prime `d`, any nonzero linear functional `s ↦ ⟨x, s⟩` on `(ZMod d)^n` has every fiber of
cardinality `d^(n - 1)`. -/
theorem card_filter_dotProduct_eq {d n : ℕ} [Fact (Nat.Prime d)] {x : Fin n → ZMod d}
    (hx : x ≠ 0) (a : ZMod d) :
    (Finset.univ.filter fun s : Fin n → ZMod d ↦ dotProduct x s = a).card = d ^ (n - 1) := by
  have hex : ∃ u : Fin n, x u ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨u, hu⟩
  let f : ({i : Fin n // i ≠ u} → ZMod d) → (Fin n → ZMod d) := fun g i ↦
    if h : i = u then
      (x u)⁻¹ * (a - ∑ j : {k : Fin n // k ≠ u}, x j.1 * g j)
    else g ⟨i, h⟩
  have hf_mem : ∀ g, f g ∈ Finset.univ.filter fun s : Fin n → ZMod d ↦ dotProduct x s = a := by
    intro g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hrest : ∑ j ∈ Finset.univ.erase u, x j * f g j =
        ∑ j : {k : Fin n // k ≠ u}, x j.1 * g j := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩) ?_
      intro j hj
      have hju : j ≠ u := (Finset.mem_erase.mp hj).1
      simp [f, hju]
    rw [hrest]
    simp only [f, ↓reduceDIte]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul, sub_add_cancel]
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    ext ⟨i, hi⟩
    have h1 := congr_fun h i
    simpa [f, hi] using h1
  have hf_surj : ∀ s ∈ Finset.univ.filter (fun s : Fin n → ZMod d ↦ dotProduct x s = a),
      ∃ g, f g = s := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨fun j ↦ s j.1, ?_⟩
    ext i
    by_cases hi : i = u
    · subst i
      simp only [f, ↓reduceDIte]
      have hdot : x u * s u + ∑ j : {k : Fin n // k ≠ u}, x j.1 * s j.1 = a := by
        rw [← hs, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        congr 1
        symm
        refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : Fin n // k ≠ u}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsub : a - ∑ j : {k : Fin n // k ≠ u}, x j.1 * s j.1 = x u * s u :=
        sub_eq_of_eq_add hdot.symm
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    · simp [f, hi]
  have hcard : (Finset.univ.filter fun s : Fin n → ZMod d ↦ dotProduct x s = a).card =
      (Finset.univ : Finset ({i : Fin n // i ≠ u} → ZMod d)).card := by
    symm
    refine Finset.card_bij (fun g _ ↦ f g) (fun g _ ↦ hf_mem g) (fun _ _ _ _ h ↦ hf_inj h) ?_
    intro s hs
    rcases hf_surj s hs with ⟨g, rfl⟩
    exact ⟨g, Finset.mem_univ g, rfl⟩
  have hsubcard : Fintype.card {i : Fin n // i ≠ u} = n - 1 := by
    rw [Fintype.card_subtype_compl]
    simp [Fintype.card_unique]
  rw [hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, hsubcard]

/-- Over prime `d`, if `x` and `y` are linearly independent in `(ZMod d)^n`, then for every pair
`(a, b)`, the joint fiber `{s | ⟨x, s⟩ = a ∧ ⟨y, s⟩ = b}` has cardinality `d^(n - 2)`. -/
theorem card_filter_dotProduct_pair_eq {d n : ℕ} [Fact (Nat.Prime d)] {x y : Fin n → ZMod d}
    (hx : x ≠ 0) (hind : ∀ t : ZMod d, t • x ≠ y) (a b : ZMod d) :
    (Finset.univ.filter fun s : Fin n → ZMod d ↦
      dotProduct x s = a ∧ dotProduct y s = b).card = d ^ (n - 2) := by
  have hex : ∃ u v : Fin n, x u * y v - x v * y u ≠ 0 := by
    by_contra h
    push Not at h
    have hexu : ∃ u : Fin n, x u ≠ 0 := by
      by_contra hu; push Not at hu; exact hx (funext hu)
    rcases hexu with ⟨u, hu⟩
    apply hind (y u * (x u)⁻¹)
    ext v
    have hdet := sub_eq_zero.mp (h u v)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      y u * (x u)⁻¹ * x v = (x v * y u) * (x u)⁻¹ := by ring
      _ = (x u * y v) * (x u)⁻¹ := by rw [hdet]
      _ = y v * (x u * (x u)⁻¹) := by ring
      _ = y v := by rw [mul_inv_cancel₀ hu, mul_one]
  rcases hex with ⟨u, v, hdet⟩
  have huv : u ≠ v := by
    intro h; subst h; apply hdet; ring
  let Δ : ZMod d := x u * y v - x v * y u
  let S : Type := {k : Fin n // k ≠ u ∧ k ≠ v}
  let f : (S → ZMod d) → (Fin n → ZMod d) := fun g i ↦
    let ra : ZMod d := a - ∑ j : S, x j.1 * g j
    let rb : ZMod d := b - ∑ j : S, y j.1 * g j
    if hu : i = u then (y v * ra - x v * rb) * Δ⁻¹
    else if hv : i = v then (-y u * ra + x u * rb) * Δ⁻¹
    else g ⟨i, ⟨hu, hv⟩⟩
  have hsum_split : ∀ (z w : Fin n → ZMod d),
      dotProduct z w = z u * w u + z v * w v + ∑ j : S, z j.1 * w j.1 := by
    intro z w
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      ← add_assoc]
    congr 1
    refine Finset.sum_bij (fun j hj ↦
        ⟨j, ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, Finset.mem_erase.mpr
        ⟨j.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hf_mem : ∀ g, f g ∈ Finset.univ.filter (fun s : Fin n → ZMod d ↦
      dotProduct x s = a ∧ dotProduct y s = b) := by
    intro g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfgS : ∀ j : S, f g j.1 = g j := fun j ↦ by simp [f, j.2.1, j.2.2]
    have hfu : f g u =
        (y v * (a - ∑ j : S, x j.1 * g j) - x v * (b - ∑ j : S, y j.1 * g j)) * Δ⁻¹ := by
      simp [f]
    have hfv : f g v =
        (-y u * (a - ∑ j : S, x j.1 * g j) + x u * (b - ∑ j : S, y j.1 * g j)) * Δ⁻¹ := by
      simp [f, huv.symm]
    constructor
    · rw [hsum_split x (f g)]
      simp_rw [hfgS]
      rw [hfu, hfv]
      have hlin : x u * ((y v * (a - ∑ j : S, x j.1 * g j) -
            x v * (b - ∑ j : S, y j.1 * g j)) * Δ⁻¹) +
          x v * ((-y u * (a - ∑ j : S, x j.1 * g j) +
            x u * (b - ∑ j : S, y j.1 * g j)) * Δ⁻¹) =
          (a - ∑ j : S, x j.1 * g j) * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hlin, mul_inv_cancel₀ hdet, mul_one, sub_add_cancel]
    · rw [hsum_split y (f g)]
      simp_rw [hfgS]
      rw [hfu, hfv]
      have hlin : y u * ((y v * (a - ∑ j : S, x j.1 * g j) -
            x v * (b - ∑ j : S, y j.1 * g j)) * Δ⁻¹) +
          y v * ((-y u * (a - ∑ j : S, x j.1 * g j) +
            x u * (b - ∑ j : S, y j.1 * g j)) * Δ⁻¹) =
          (b - ∑ j : S, y j.1 * g j) * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hlin, mul_inv_cancel₀ hdet, mul_one, sub_add_cancel]
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ h
    ext ⟨i, hi1, hi2⟩
    have h1 := congr_fun h i
    simpa [f, hi1, hi2] using h1
  have hf_surj : ∀ s ∈ Finset.univ.filter (fun s : Fin n → ZMod d ↦
      dotProduct x s = a ∧ dotProduct y s = b), ∃ g, f g = s := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨fun j ↦ s j.1, ?_⟩
    have ha : a - ∑ j : S, x j.1 * s j.1 = x u * s u + x v * s v := by
      have h := hsum_split x s
      rw [hs.1] at h
      exact sub_eq_of_eq_add h
    have hb : b - ∑ j : S, y j.1 * s j.1 = y u * s u + y v * s v := by
      have h := hsum_split y s
      rw [hs.2] at h
      exact sub_eq_of_eq_add h
    ext i
    by_cases hiu : i = u
    · subst i
      simp only [f, ↓reduceDIte, ha, hb]
      have hlin : (y v * (x u * s u + x v * s v) - x v * (y u * s u + y v * s v)) * Δ⁻¹ =
          s u * (Δ * Δ⁻¹) := by
        simp only [Δ]; ring
      rw [hlin, mul_inv_cancel₀ hdet, mul_one]
    · by_cases hiv : i = v
      · subst i
        simp only [f, hiu, ↓reduceDIte, ha, hb]
        have hlin : (-y u * (x u * s u + x v * s v) + x u * (y u * s u + y v * s v)) * Δ⁻¹ =
            s v * (Δ * Δ⁻¹) := by
          simp only [Δ]; ring
        rw [hlin, mul_inv_cancel₀ hdet, mul_one]
      · simp [f, hiu, hiv]
  have hcard : (Finset.univ.filter fun s : Fin n → ZMod d ↦
      dotProduct x s = a ∧ dotProduct y s = b).card = (Finset.univ : Finset (S → ZMod d)).card := by
    symm
    refine Finset.card_bij (fun g _ ↦ f g) (fun g _ ↦ hf_mem g) (fun _ _ _ _ h ↦ hf_inj h) ?_
    intro s hs
    rcases hf_surj s hs with ⟨g, rfl⟩
    exact ⟨g, Finset.mem_univ g, rfl⟩
  have hcardS : Fintype.card S = n - 2 := by
    have heq : Fintype.card S = (Finset.univ.filter fun k : Fin n ↦ k ≠ u ∧ k ≠ v).card := by
      rw [Fintype.card_subtype]
    rw [heq]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≠ u ∧ k ≠ v) =
        (Finset.univ.erase u).erase v := by
      ext k; simp [and_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard, Finset.card_univ, Fintype.card_fun, ZMod.card, hcardS]

/-- **Lemma 1 (`lem:trans`) core identity**: `A * B = I` for prime qudit dimension `d`. -/
theorem transMatA_mul_transMatB {d n : ℕ} [Fact (Nat.Prime d)] :
    transMatA d n * transMatB d n = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime d).pos
  have hpow_ne : ((d : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (ne_of_gt hd_pos)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_univ : (∑ k : NonzeroVec d n, transMatA d n i k * transMatB d n k j) =
      (∑ s : Fin n → ZMod d,
        (if dotProduct i.1 s = 1 then (1 : ℝ) else 0) *
          ((if dotProduct s j.1 = 1 then (1 : ℝ) else 0) -
           (if dotProduct s j.1 = 0 then 1 else 0))) / (d : ℝ) ^ (n - 1) := by
    rw [Finset.sum_div]
    have h0 : (if dotProduct i.1 (0 : Fin n → ZMod d) = 1 then (1 : ℝ) else 0) *
        ((if dotProduct (0 : Fin n → ZMod d) j.1 = 1 then (1 : ℝ) else 0) -
         (if dotProduct (0 : Fin n → ZMod d) j.1 = 0 then 1 else 0)) / (d : ℝ) ^ (n - 1) = 0 := by
      simp [dotProduct_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod d)), h0, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩) ?_
    intro k _
    rw [transMatA_apply, transMatB_apply, ← mul_div_assoc]
  rw [hsum_univ]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hterm : ∀ s : Fin n → ZMod d,
        (if dotProduct i.1 s = 1 then (1 : ℝ) else 0) *
          ((if dotProduct s i.1 = 1 then (1 : ℝ) else 0) -
           (if dotProduct s i.1 = 0 then 1 else 0)) =
        if dotProduct i.1 s = 1 then 1 else 0 := by
      intro s
      rw [dotProduct_comm s i.1]
      split_ifs with h1 h2
      · exfalso; rw [h1] at h2; exact one_ne_zero h2
      · ring
      · ring
      · ring
    simp_rw [hterm]
    rw [Finset.sum_boole, card_filter_dotProduct_eq i.2 1, Nat.cast_pow, div_self hpow_ne]
  · simp only [hij, ↓reduceIte]
    by_cases hdep : ∃ t : ZMod d, t • i.1 = j.1
    · rcases hdep with ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        intro h0; subst h0; rw [zero_smul] at ht; exact j.2 ht.symm
      have ht1 : t ≠ 1 := by
        intro h1; subst h1; rw [one_smul] at ht; exact hij (Subtype.ext ht)
      have hzero : ∀ s : Fin n → ZMod d,
          (if dotProduct i.1 s = 1 then (1 : ℝ) else 0) *
            ((if dotProduct s j.1 = 1 then (1 : ℝ) else 0) -
             (if dotProduct s j.1 = 0 then 1 else 0)) = 0 := by
        intro s
        by_cases hs : dotProduct i.1 s = 1
        · have hjdot : dotProduct s j.1 = t := by
            rw [← ht, dotProduct_smul, smul_eq_mul, dotProduct_comm s i.1, hs, mul_one]
          rw [hjdot]
          simp [ht1, ht0]
        · simp [hs]
      simp_rw [hzero, Finset.sum_const_zero, zero_div]
    · push Not at hdep
      have hsplit : (∑ s : Fin n → ZMod d,
          (if dotProduct i.1 s = 1 then (1 : ℝ) else 0) *
            ((if dotProduct s j.1 = 1 then (1 : ℝ) else 0) -
             (if dotProduct s j.1 = 0 then 1 else 0))) =
          (∑ s : Fin n → ZMod d,
            if dotProduct i.1 s = 1 ∧ dotProduct j.1 s = 1 then (1 : ℝ) else 0) -
          (∑ s : Fin n → ZMod d,
            if dotProduct i.1 s = 1 ∧ dotProduct j.1 s = 0 then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [dotProduct_comm s j.1]
        by_cases h1 : dotProduct i.1 s = 1 <;> by_cases h2 : dotProduct j.1 s = 1 <;>
          by_cases h3 : dotProduct j.1 s = 0 <;> simp [h1, h2, h3]
      rw [hsplit, Finset.sum_boole, Finset.sum_boole,
        card_filter_dotProduct_pair_eq i.2 hdep 1 1,
        card_filter_dotProduct_pair_eq i.2 hdep 1 0, sub_self, zero_div]

/-- Left inverse `B * A = I` for prime qudit dimension `d` (Lemma 1). -/
theorem transMatB_mul_transMatA {d n : ℕ} [Fact (Nat.Prime d)] :
    transMatB d n * transMatA d n = 1 :=
  mul_eq_one_comm.mp transMatA_mul_transMatB

/-- **Lemma 1 (`lem:trans`, `main.tex:345-385`)**: Over prime qudit dimension `d`, any `n`-qudit
diagonal unitary `U` decomposes (up to global phase `e^{i β₀}`) into a product of at most
`d^n - 1` phase gadgets in `𝒮_n = {(s, 1) | s ∈ 𝔽_d^n \ {0}}`, with angles explicitly given by
`α = B *ᵥ β`. -/
theorem lemma1_diagUnitary_phaseGadget_decomp {d n : ℕ} [Fact (Nat.Prime d)]
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ)) :
    ∃ (β₀ : ℝ) (α : NonzeroVec d n → ℝ),
      U = diagUnitary (fun _ ↦ β₀) *
        phaseGadgetProd Finset.univ α (fun s ↦ s.1) (fun _ ↦ 1) := by
  rcases exists_diagUnitary_of_isDiagonal U hU with ⟨φ, rfl⟩
  let β : NonzeroVec d n → ℝ := fun x ↦ φ x.1 - φ 0
  let α : NonzeroVec d n → ℝ := transMatB d n *ᵥ β
  refine ⟨φ 0, α, ?_⟩
  rw [phaseGadgetProd_eq_diagUnitary, diagUnitary_mul]
  congr 1
  ext x
  simp only [Pi.add_apply]
  by_cases hx : x = 0
  · subst hx
    have hzero : (∑ s : NonzeroVec d n, if dotProduct (0 : Fin n → ZMod d) s.1 = 1 then α s else 0)
        = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [zero_dotProduct]
    rw [hzero, add_zero]
  · let x' : NonzeroVec d n := ⟨x, hx⟩
    have hAα : (transMatA d n *ᵥ α) x' = β x' := by
      change ((transMatA d n *ᵥ (transMatB d n *ᵥ β)) x') = β x'
      rw [Matrix.mulVec_mulVec, transMatA_mul_transMatB, Matrix.one_mulVec]
    have hsum : (∑ s : NonzeroVec d n, if dotProduct x s.1 = 1 then α s else 0) =
        (transMatA d n *ᵥ α) x' := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [transMatA_apply, x']
    rw [hsum, hAα]
    simp only [β, x']
    ring

/-- Normalized form of Lemma 1: if `(U : Matrix _ _ ℂ) 0 0 = 1`, then `U` decomposes exactly
(with zero global phase) into `d^n - 1` phase gadgets in `𝒮_n`. -/
theorem lemma1_diagUnitary_phaseGadget_decomp_normalized {d n : ℕ} [Fact (Nat.Prime d)]
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ)
    (hU : IsDiagonalMatrix (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ))
    (h0 : (U : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) 0 0 = 1) :
    ∃ α : NonzeroVec d n → ℝ,
      U = phaseGadgetProd Finset.univ α (fun s ↦ s.1) (fun _ ↦ 1) := by
  rcases lemma1_diagUnitary_phaseGadget_decomp U hU with ⟨β₀, α, hdecomp⟩
  have hphase : Complex.exp (Complex.I * β₀) = 1 := by
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val hdecomp) 0) 0
    rw [h0, phaseGadgetProd_eq_diagUnitary, diagUnitary_mul, diagUnitary_apply] at h00
    have hsum0 : (∑ s : NonzeroVec d n, if dotProduct (0 : Fin n → ZMod d) s.1 = 1 then α s else 0)
        = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [zero_dotProduct]
    simpa [hsum0] using h00.symm
  refine ⟨α, ?_⟩
  rw [hdecomp]
  have h1 : diagUnitary (fun _ : Fin n → ZMod d ↦ β₀) = 1 := by
    ext x y
    rw [diagUnitary_apply]
    by_cases hxy : x = y
    · subst hxy; simp [hphase]
    · simp [hxy]
  rw [h1, one_mul]

/-! ### 4. Projective grouping of phase gadgets (`𝒮_n` ↔ `𝒜_n`, Section 3.3) -/

/-- Every nonzero vector `s ∈ (ZMod d)^n` (prime `d`) is a unique nonzero scalar multiple
`c • v` of a unique projective representative `v ∈ projReps d n`. -/
theorem existsUnique_projRep_smul {d n : ℕ} [Fact (Nat.Prime d)] {s : Fin n → ZMod d}
    (hs : s ≠ 0) :
    ∃! p : (Fin n → ZMod d) × ZMod d, p.1 ∈ projReps d n ∧ p.2 ≠ 0 ∧ p.2 • p.1 = s := by
  have hex : (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hs
    ext j
    by_contra hj
    have hmem : j ∈ Finset.univ.filter (fun j : Fin n ↦ s j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [h] at hmem
    simp at hmem
  let m : Fin n := (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0).max' hex
  have hm_mem : s m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hex)).2
  have hm_max : ∀ j : Fin n, m < j → s j = 0 := by
    intro j hj
    by_contra hjs
    have hle : j ≤ m := Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjs⟩)
    exact not_lt_of_ge hle hj
  let v : Fin n → ZMod d := (s m)⁻¹ • s
  have hv_mem : v ∈ projReps d n := by
    rw [mem_projReps, isProjRep_iff]
    refine ⟨m, ?_, ?_⟩
    · simp [v, inv_mul_cancel₀ hm_mem]
    · intro j hj; simp [v, hm_max j hj]
  refine ⟨(v, s m), ⟨hv_mem, hm_mem, ?_⟩, ?_⟩
  · ext j; simp [v, ← mul_assoc, mul_inv_cancel₀ hm_mem]
  · rintro ⟨v', c'⟩ ⟨hv', hc', hsmul⟩
    dsimp only at hv' hc' hsmul
    rw [mem_projReps, isProjRep_iff] at hv'
    rcases hv' with ⟨m', hm'1, hm'0⟩
    have hmm' : m' = m := by
      rcases lt_trichotomy m' m with hlt | rfl | hgt
      · exfalso
        have h0 : s m = 0 := by
          have := congr_fun hsmul m
          simp only [Pi.smul_apply, smul_eq_mul, hm'0 m hlt, mul_zero] at this
          exact this.symm
        exact hm_mem h0
      · rfl
      · exfalso
        have h0 : s m' = 0 := hm_max m' hgt
        have := congr_fun hsmul m'
        simp only [Pi.smul_apply, smul_eq_mul, hm'1, mul_one, h0] at this
        exact hc' this
    subst hmm'
    have hc : c' = s m := by
      have := congr_fun hsmul m
      simpa [hm'1] using this
    subst hc
    have hv_eq : v' = v := by
      ext j
      have := congr_fun hsmul j
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [v, Pi.smul_apply, smul_eq_mul]
      rw [← this, ← mul_assoc, inv_mul_cancel₀ hm_mem, one_mul]
    simp [hv_eq]

private theorem projRep_smul_ne_zero {d n : ℕ} [Fact (Nat.Prime d)] {v : Fin n → ZMod d}
    {c : ZMod d} (hv : v ∈ projReps d n) (hc : c ≠ 0) : c • v ≠ 0 := by
  rw [mem_projReps, isProjRep_iff] at hv
  rcases hv with ⟨m, hm1, _⟩
  intro h0
  have hm := congr_fun h0 m
  simp only [Pi.smul_apply, smul_eq_mul, hm1, mul_one, Pi.zero_apply] at hm
  exact hc hm

/-- **Projective phase decomposition**: over prime `d`, any phase function `φ : (ZMod d)^n → ℝ`
decomposes as `φ x = φ 0 + ∑ v ∈ projReps d n, θ v (⟨v, x⟩)` with `θ v 0 = 0` for every
`v ∈ projReps d n` (combining Lemma 1 with Section 3.3's `𝒮_n ↔ 𝒜_n` grouping). -/
theorem exists_projRep_phase_decomp {d n : ℕ} [Fact (Nat.Prime d)]
    (φ : (Fin n → ZMod d) → ℝ) :
    ∃ θ : (Fin n → ZMod d) → ZMod d → ℝ,
      (∀ v, θ v 0 = 0) ∧
      ∀ x : Fin n → ZMod d, φ x = φ 0 + ∑ v ∈ projReps d n, θ v (dotProduct v x) := by
  let β : NonzeroVec d n → ℝ := fun x ↦ φ x.1 - φ 0
  let α : NonzeroVec d n → ℝ := transMatB d n *ᵥ β
  let θ : (Fin n → ZMod d) → ZMod d → ℝ := fun v a ↦
    if ha : a = 0 then 0
    else if hv : v ∈ projReps d n then
      α ⟨a⁻¹ • v, projRep_smul_ne_zero hv (inv_ne_zero ha)⟩
    else 0
  refine ⟨θ, fun v ↦ by simp [θ], fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 : ∑ v ∈ projReps d n, θ v (dotProduct v (0 : Fin n → ZMod d)) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      simp [θ, dotProduct_zero]
    rw [h0, add_zero]
  · let x' : NonzeroVec d n := ⟨x, hx⟩
    have hAα : (transMatA d n *ᵥ α) x' = β x' := by
      change ((transMatA d n *ᵥ (transMatB d n *ᵥ β)) x') = β x'
      rw [Matrix.mulVec_mulVec, transMatA_mul_transMatB, Matrix.one_mulVec]
    have hsum_all : ∑ v ∈ projReps d n, θ v (dotProduct v x) =
        ∑ p ∈ projReps d n ×ˢ Finset.univ.filter (· ≠ (0 : ZMod d)),
          if dotProduct x (p.2 • p.1) = 1 then
            if h0 : p.2 • p.1 ≠ 0 then α ⟨p.2 • p.1, h0⟩ else 0
          else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      by_cases hdv : dotProduct v x = 0
      · simp only [θ, hdv, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero
        intro c _
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x v, hdv, mul_zero]
        simp
      · simp only [θ, hdv, hv, ↓reduceDIte]
        have hmem : (dotProduct v x)⁻¹ ∈ Finset.univ.filter (· ≠ (0 : ZMod d)) := by
          simp [inv_ne_zero hdv]
        symm
        rw [Finset.sum_eq_single (dotProduct v x)⁻¹]
        · have h1 : dotProduct x ((dotProduct v x)⁻¹ • v) = 1 := by
            rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x v, inv_mul_cancel₀ hdv]
          have hnz : (dotProduct v x)⁻¹ • v ≠ 0 := projRep_smul_ne_zero hv (inv_ne_zero hdv)
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), dite_eq_left_of_eq_true (eq_true hnz)]
        · intro c _ hcne
          have hne1 : dotProduct x (c • v) ≠ 1 := by
            rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x v]
            intro heq
            apply hcne
            have h1 := congr_arg (· * (dotProduct v x)⁻¹) heq
            simpa [mul_assoc, mul_inv_cancel₀ hdv] using h1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne1)]
        · intro hnot; exact absurd hmem hnot
    have hsum_eq : ∑ v ∈ projReps d n, θ v (dotProduct v x) =
        ∑ s : NonzeroVec d n, if dotProduct x s.1 = 1 then α s else 0 := by
      rw [hsum_all]
      refine Finset.sum_bij (fun p hp ↦
        ⟨p.2 • p.1, projRep_smul_ne_zero (Finset.mem_product.mp hp).1
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hv₁, hc₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hv₂, hc₂⟩
        have hval : p₁.2 • p₁.1 = p₂.2 • p₂.1 := congr_arg Subtype.val heq
        have hnz : p₂.2 • p₂.1 ≠ 0 := projRep_smul_ne_zero hv₂ (Finset.mem_filter.mp hc₂).2
        have huniq := existsUnique_projRep_smul hnz
        have h1 : p₁ = huniq.choose := huniq.unique ⟨hv₁, (Finset.mem_filter.mp hc₁).2, hval⟩
          huniq.choose_spec.1
        have h2 : p₂ = huniq.choose := huniq.unique ⟨hv₂, (Finset.mem_filter.mp hc₂).2, rfl⟩
          huniq.choose_spec.1
        exact h1.trans h2.symm
      · intro s _
        have huniq := existsUnique_projRep_smul s.2
        refine ⟨huniq.choose, Finset.mem_product.mpr ⟨huniq.choose_spec.1.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniq.choose_spec.1.2.1⟩⟩, ?_⟩
        exact Subtype.ext huniq.choose_spec.1.2.2
      · intro p hp
        have hnz : p.2 • p.1 ≠ 0 := projRep_smul_ne_zero (Finset.mem_product.mp hp).1
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        simp [hnz]
    have hsum_A : (∑ s : NonzeroVec d n, if dotProduct x s.1 = 1 then α s else 0) =
        (transMatA d n *ᵥ α) x' := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [transMatA_apply, x']
    rw [hsum_eq, hsum_A, hAα]
    simp only [β, x']
    ring

/-! ### 5. Fast `d`-ary DFT factorization of the parameter transform `B *ᵥ β` -/

/-- `n`-dimensional `d`-ary discrete Fourier transform `β̂(u) = ∑_x ω^{⟨u, x⟩} β_x`. -/
noncomputable def dAryDFT {d n : ℕ} [NeZero d] (f : (Fin n → ZMod d) → ℂ)
    (u : Fin n → ZMod d) : ℂ :=
  ∑ x : Fin n → ZMod d,
    Complex.exp (2 * Real.pi * Complex.I * ((dotProduct u x).val : ℂ) / d) * f x

/-- Character orthogonality on `ZMod d`: `∑_{k ∈ ZMod d} ω^{k y} = d` if `y = 0`, else `0`. -/
theorem sum_zmod_char {d : ℕ} [NeZero d] (y : ZMod d) :
    ∑ k : ZMod d, Complex.exp (2 * Real.pi * Complex.I * ((k * y).val : ℂ) / d) =
      if y = 0 then (d : ℂ) else 0 := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hpow : ∀ a : ZMod d,
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / d) = ω ^ a.val := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hωd : ω ^ d = 1 := by
    rw [← Complex.exp_nat_mul]
    have h1 : (d : ℂ) * (2 * Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I := by
      field_simp [hd_ne]
    rw [h1, Complex.exp_two_pi_mul_I]
  have hmul : ∀ k : ZMod d,
      Complex.exp (2 * Real.pi * Complex.I * ((k * y).val : ℂ) / d) = (ω ^ y.val) ^ k.val := by
    intro k
    rw [hpow, ← pow_mul]
    have hmod : (k * y).val = (k.val * y.val) % d := ZMod.val_mul k y
    rw [hmod]
    have hdiv := Nat.div_add_mod (k.val * y.val) d
    have hpow_eq : ω ^ (k.val * y.val) = ω ^ ((k.val * y.val) % d) := by
      calc
        ω ^ (k.val * y.val) = ω ^ (d * (k.val * y.val / d) + (k.val * y.val) % d) := by
          rw [hdiv]
        _ = (ω ^ d) ^ (k.val * y.val / d) * ω ^ ((k.val * y.val) % d) := by
          rw [pow_add, pow_mul]
        _ = ω ^ ((k.val * y.val) % d) := by rw [hωd, one_pow, one_mul]
    rw [mul_comm y.val k.val, hpow_eq]
  simp_rw [hmul]
  by_cases hy : y = 0
  · subst hy
    simp [ZMod.card]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
    have hyval_pos : 0 < y.val := Nat.pos_of_ne_zero fun h0 ↦ hy ((ZMod.val_eq_zero y).mp h0)
    have hyval_lt : y.val < d := ZMod.val_lt y
    have hne1 : ω ^ y.val ≠ 1 := by
      intro h1
      rw [← Complex.exp_nat_mul] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hreal : ((y.val : ℝ) / d) = (m : ℝ) := by
        have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h2 : ((y.val : ℂ) / d) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          calc
            ((y.val : ℂ) / d) * (2 * Real.pi * Complex.I)
                = (y.val : ℂ) * (2 * Real.pi * Complex.I / d) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        have h3 : (y.val : ℂ) / d = m := mul_right_cancel₀ hI h2
        have h4 : ((((y.val : ℝ) / d : ℝ) : ℂ)) = ((m : ℝ) : ℂ) := by
          push_cast
          exact h3
        exact Complex.ofReal_injective h4
      have hpos : (0 : ℝ) < (y.val : ℝ) / d := div_pos (Nat.cast_pos.mpr hyval_pos)
        (Nat.cast_pos.mpr hd_pos)
      have hlt1 : (y.val : ℝ) / d < 1 := (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr
        (Nat.cast_lt.mpr hyval_lt)
      have hm_pos : (0 : ℤ) < m := by
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      have hm_lt : m < (1 : ℤ) := by
        have : (m : ℝ) < (1 : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hsum_range : ∑ k : ZMod d, (ω ^ y.val) ^ k.val =
        ∑ r ∈ Finset.range d, (ω ^ y.val) ^ r := by
      refine Finset.sum_nbij' (fun k ↦ k.val) (fun r ↦ (r : ZMod d)) ?_ ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
      · intro r _; exact Finset.mem_univ _
      · intro k _; exact ZMod.natCast_zmod_val k
      · intro r hr; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)
      · intro k _; rfl
    rw [hsum_range, geom_sum_eq hne1]
    have hpow_d : (ω ^ y.val) ^ d = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hωd, one_pow]
    rw [hpow_d, sub_self, zero_div]

/-- Exact `d`-ary DFT factorization of the inverse parameter transform `B *ᵥ β`:
`((B *ᵥ β) s : ℂ) = d^{-n} ∑_{k ∈ ZMod d} (ω^{-k} - 1) · β̂(k • s)` (with `β` extended by
`β(0) = 0`). -/
theorem transMatB_mulVec_eq_dft {d n : ℕ} [Fact (Nat.Prime d)] (hn : 1 ≤ n)
    (β : NonzeroVec d n → ℝ) (s : NonzeroVec d n) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    let βExt : (Fin n → ZMod d) → ℂ := fun x ↦ if h : x = 0 then 0 else (β ⟨x, h⟩ : ℂ)
    ((transMatB d n *ᵥ β) s : ℂ) =
      (∑ k : ZMod d, (ω ^ ((-k : ZMod d).val) - 1) * dAryDFT βExt (k • s.1)) / (d : ℂ) ^ n := by
  intro ω βExt
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime d).ne_zero
  have hωd : ω ^ d = 1 := by
    rw [← Complex.exp_nat_mul]
    have h1 : (d : ℂ) * (2 * Real.pi * Complex.I / d) = 2 * Real.pi * Complex.I := by
      field_simp [hd_ne]
    rw [h1, Complex.exp_two_pi_mul_I]
  have hchar_mul : ∀ (k y : ZMod d),
      ω ^ ((-k : ZMod d).val) *
        Complex.exp (2 * Real.pi * Complex.I * ((k * y).val : ℂ) / d) =
      Complex.exp (2 * Real.pi * Complex.I * ((k * (y - 1)).val : ℂ) / d) := by
    intro k y
    have hpow : ∀ a : ZMod d,
        Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / d) = ω ^ a.val := by
      intro a; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hpow, hpow, ← pow_add]
    have hmod_eq : ((-k : ZMod d).val + (k * y).val) % d = (k * (y - 1)).val := by
      have h1 : (((-k : ZMod d).val + (k * y).val : ℕ) : ZMod d) = k * (y - 1) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      rw [← h1, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod ((-k : ZMod d).val + (k * y).val) d
    calc
      ω ^ ((-k : ZMod d).val + (k * y).val)
          = ω ^ (d * (((-k : ZMod d).val + (k * y).val) / d) +
              ((-k : ZMod d).val + (k * y).val) % d) := by rw [hdiv]
      _ = (ω ^ d) ^ (((-k : ZMod d).val + (k * y).val) / d) *
            ω ^ (((-k : ZMod d).val + (k * y).val) % d) := by rw [pow_add, pow_mul]
      _ = ω ^ (k * (y - 1)).val := by rw [hωd, one_pow, one_mul, hmod_eq]
  have hrhs : ∑ k : ZMod d, (ω ^ ((-k : ZMod d).val) - 1) * dAryDFT βExt (k • s.1) =
      ∑ x : Fin n → ZMod d,
        ((if dotProduct s.1 x = 1 then (d : ℂ) else 0) -
         (if dotProduct s.1 x = 0 then (d : ℂ) else 0)) * βExt x := by
    simp_rw [dAryDFT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfactor : ∀ k : ZMod d,
        (ω ^ ((-k : ZMod d).val) - 1) *
          (Complex.exp (2 * Real.pi * Complex.I * ((dotProduct (k • s.1) x).val : ℂ) / d) *
            βExt x) =
        (Complex.exp (2 * Real.pi * Complex.I * ((k * (dotProduct s.1 x - 1)).val : ℂ) / d) -
         Complex.exp (2 * Real.pi * Complex.I * ((k * dotProduct s.1 x).val : ℂ) / d)) *
          βExt x := by
      intro k
      rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, sub_mul, one_mul, hchar_mul]
    simp_rw [hfactor, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_zmod_char]
    have hsub : dotProduct s.1 x - 1 = 0 ↔ dotProduct s.1 x = 1 := sub_eq_zero
    by_cases h1 : dotProduct s.1 x = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsub.mpr h1)),
        ite_eq_left_of_eq_true _ _ (eq_true h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hsub.mp h1)),
        ite_eq_right_of_eq_false _ _ (eq_false h1)]
  rw [hrhs]
  have h0term : ((if dotProduct s.1 (0 : Fin n → ZMod d) = 1 then (d : ℂ) else 0) -
      (if dotProduct s.1 (0 : Fin n → ZMod d) = 0 then (d : ℂ) else 0)) * βExt 0 = 0 := by
    simp [βExt]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod d)), h0term, zero_add]
  rw [Matrix.mulVec, dotProduct]
  push_cast
  have hpow_n : (d : ℂ) ^ n = (d : ℂ) * (d : ℂ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow_n, Finset.sum_div]
  refine Finset.sum_bij (fun t _ ↦ t.1)
    (fun t _ ↦ Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩) ?_
  intro t _
  simp only [transMatB_apply, βExt, t.2, ↓reduceDIte]
  push_cast
  by_cases h1 : dotProduct s.1 t.1 = 1 <;> by_cases h0 : dotProduct s.1 t.1 = 0 <;>
    simp [h1, h0] <;> field_simp [hd_ne]

/-! ### 6. Composite-dimension counterexamples (`d = 4`, Formalization Note for Lemmas 1–2) -/

private theorem zmod4_cases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  match z with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

/-- Counterexample at composite `d = 4 > 2, n = 1`: Lemma 1's transform matrix `A` is singular
(`A * B ≠ 1`), because row `s = 2` is identically zero in `ZMod 4`. -/
theorem transMatA_mul_transMatB_ne_one_four :
    transMatA 4 1 * transMatB 4 1 ≠ 1 := by
  intro h
  let s2 : NonzeroVec 4 1 := ⟨fun _ ↦ (2 : ZMod 4), by decide⟩
  have h22 := congr_fun (congr_fun h s2) s2
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h22
  have hzero : ∀ k : NonzeroVec 4 1, transMatA 4 1 s2 k = 0 := by
    intro k
    rw [transMatA_apply]
    have hne : dotProduct s2.1 k.1 ≠ (1 : ZMod 4) := by
      simp only [dotProduct, Fin.sum_univ_one, s2]
      rcases zmod4_cases (k.1 0) with h | h | h | h <;> rw [h] <;> decide
    simp [hne]
  simp_rw [hzero, zero_mul, Finset.sum_const_zero] at h22
  norm_num at h22

/-- Counterexample at composite `d = 4 > 2, n = 1`: the diagonal unitary `diag(1, 1, -1, 1)`
cannot be decomposed into `e^{i β₀} ∏_{s ∈ (ZMod 4)^1 \ {0}} P_{α_s, s, 1}` over `𝒮_1`. -/
theorem not_phaseGadget_S_decomp_four_one :
    let U : Matrix.unitaryGroup (Fin 1 → ZMod 4) ℂ :=
      diagUnitary fun x ↦ if x 0 = 2 then Real.pi else 0
    ¬ ∃ (β₀ : ℝ) (α : NonzeroVec 4 1 → ℝ),
      U = diagUnitary (fun _ ↦ β₀) *
        phaseGadgetProd Finset.univ α (fun s ↦ s.1) (fun _ ↦ 1) := by
  intro U
  rintro ⟨β₀, α, hdecomp⟩
  rw [phaseGadgetProd_eq_diagUnitary, diagUnitary_mul] at hdecomp
  let x0 : Fin 1 → ZMod 4 := fun _ ↦ 0
  let x2 : Fin 1 → ZMod 4 := fun _ ↦ 2
  have h00 := congr_fun (congr_fun (congr_arg Subtype.val hdecomp) x0) x0
  have h22 := congr_fun (congr_fun (congr_arg Subtype.val hdecomp) x2) x2
  have hsum0 : (∑ s : NonzeroVec 4 1, if dotProduct x0 s.1 = 1 then α s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    simp [x0, dotProduct, (by decide : (0 : ZMod 4) ≠ 1)]
  have hsum2 : (∑ s : NonzeroVec 4 1, if dotProduct x2 s.1 = 1 then α s else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hne : dotProduct x2 s.1 ≠ (1 : ZMod 4) := by
      simp only [dotProduct, Fin.sum_univ_one, x2]
      rcases zmod4_cases (s.1 0) with h | h | h | h <;> rw [h] <;> decide
    simp [hne]
  simp only [U, diagUnitary_apply, ↓reduceIte, Pi.add_apply, hsum0, hsum2, add_zero, x0, x2]
    at h00 h22
  have hzero_ne_two : ((0 : ZMod 4) ≠ 2) := by decide
  simp only [hzero_ne_two, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h00
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at h22
  have hcontra : (-1 : ℂ) = 1 := h22.trans h00.symm
  norm_num at hcontra

/-- Counterexample at composite `d = 4 > 2, n = 2`: the `(4^2 - 1)/(4 - 1) = 5` projective
representatives in `projReps 4 2` do not span all diagonal phase functions on `(ZMod 4)^2`
(they miss the character `x ↦ x 0 + 2 * x 1`). -/
theorem not_projReps_span_four_two :
    ∃ φ : (Fin 2 → ZMod 4) → ℝ,
      ¬ ∃ (β₀ : ℝ) (θ : (Fin 2 → ZMod 4) → ZMod 4 → ℝ),
        ∀ x : Fin 2 → ZMod 4, φ x = β₀ + ∑ v ∈ projReps 4 2, θ v (dotProduct v x) := by
  let wVal : ZMod 4 → ℝ := fun z ↦ if z = 0 then 1 else if z = 2 then -1 else 0
  have hw0 : wVal 0 = 1 := by simp [wVal]
  have hw1 : wVal 1 = 0 := by
    simp [wVal, (by decide : (1 : ZMod 4) ≠ 0), (by decide : (1 : ZMod 4) ≠ 2)]
  have hw2 : wVal 2 = -1 := by simp [wVal, (by decide : (2 : ZMod 4) ≠ 0)]
  have hw3 : wVal 3 = 0 := by
    simp [wVal, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 2)]
  have hw_add2 : ∀ z : ZMod 4, wVal (z + 2) = -wVal z := by
    intro z
    rcases zmod4_cases z with rfl | rfl | rfl | rfl
    · simp only [zero_add, hw2, hw0]
    · have : (1 : ZMod 4) + 2 = 3 := by decide
      rw [this, hw3, hw1, neg_zero]
    · have : (2 : ZMod 4) + 2 = 0 := by decide
      rw [this, hw0, hw2, neg_neg]
    · have : (3 : ZMod 4) + 2 = 1 := by decide
      rw [this, hw1, hw3, neg_zero]
  let w : (Fin 2 → ZMod 4) → ℝ := fun x ↦ wVal (x 0 + 2 * x 1)
  refine ⟨w, ?_⟩
  rintro ⟨β₀, θ, hrep⟩
  have hsum_z4 : ∀ g : ZMod 4 → ℝ, ∑ a : ZMod 4, g a = g 0 + g 1 + g 2 + g 3 := fun g ↦
    Fin.sum_univ_four g
  have hsum_pair : ∀ f : (Fin 2 → ZMod 4) → ℝ,
      ∑ x : Fin 2 → ZMod 4, f x = ∑ a : ZMod 4, ∑ b : ZMod 4, f ![a, b] := by
    intro f
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (ZMod 4)) _ _ fun x ↦ ?_
    congr 1; ext i; fin_cases i <;> rfl
  have h20 : (2 : ZMod 4) * 0 = 0 := by decide
  have h21 : (2 : ZMod 4) * 1 = 2 := by decide
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  have h23 : (2 : ZMod 4) * 3 = 2 := by decide
  have hinner : ∀ a : ZMod 4, ∑ b : ZMod 4, w ![a, b] = 0 := by
    intro a
    rw [hsum_z4]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, h20, h21, h22, h23, add_zero, hw_add2]
    ring
  have hsum_w : ∑ x : Fin 2 → ZMod 4, w x = 0 := by
    rw [hsum_pair]
    simp [hinner]
  have hinner2 : ∀ a : ZMod 4, ∑ b : ZMod 4, w ![a, b] * w ![a, b] = 4 * (wVal a * wVal a) := by
    intro a
    rw [hsum_z4]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, h20, h21, h22, h23, add_zero, hw_add2]
    ring
  have hsum_w2 : ∑ x : Fin 2 → ZMod 4, w x * w x = 8 := by
    rw [hsum_pair]
    simp_rw [hinner2]
    rw [hsum_z4]
    norm_num [hw0, hw1, hw2, hw3]
  have horth : ∀ v ∈ projReps 4 2, ∀ f : ZMod 4 → ℝ,
      ∑ x : Fin 2 → ZMod 4, w x * f (dotProduct v x) = 0 := by
    intro v hv f
    rw [mem_projReps, isProjRep_iff] at hv
    rcases hv with ⟨m, hm1, hm0⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases m
    · have hv0 : v 0 = 1 := hm1
      have hv1 : v 1 = 0 := hm0 1 (by decide)
      let τ : Equiv.Perm (Fin 2 → ZMod 4) :=
        { toFun := fun x i ↦ if i = 0 then x 0 else x 1 + 1
          invFun := fun x i ↦ if i = 0 then x 0 else x 1 - 1
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
      have hpair : ∀ x : Fin 2 → ZMod 4,
          dotProduct v (τ x) = dotProduct v x ∧ w (τ x) = -w x := by
        intro x
        constructor
        · simp [dotProduct, Fin.sum_univ_two, τ, hv0, hv1, h10]
        · simp only [w, τ, Equiv.coe_fn_mk, ↓reduceIte, h10]
          have harg : x 0 + 2 * (x 1 + 1) = (x 0 + 2 * x 1) + 2 := by ring
          rw [harg, hw_add2]
      have hneg : (∑ x : Fin 2 → ZMod 4, w x * f (dotProduct v x)) =
          -(∑ x : Fin 2 → ZMod 4, w x * f (dotProduct v x)) := by
        rw [← Finset.sum_neg_distrib]
        conv_lhs => rw [← Equiv.sum_comp τ]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hp := hpair x
        rw [hp.1, hp.2, neg_mul]
      linarith
    · have hv1 : v 1 = 1 := hm1
      let τ : Equiv.Perm (Fin 2 → ZMod 4) :=
        { toFun := fun x i ↦ if i = 0 then x 0 + 2 else x 1 - 2 * v 0
          invFun := fun x i ↦ if i = 0 then x 0 - 2 else x 1 + 2 * v 0
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
      have hpair : ∀ x : Fin 2 → ZMod 4,
          dotProduct v (τ x) = dotProduct v x ∧ w (τ x) = -w x := by
        intro x
        constructor
        · simp only [dotProduct, Fin.sum_univ_two, τ, Equiv.coe_fn_mk, hv1, ↓reduceIte, h10,
            one_mul]
          ring
        · simp only [w, τ, Equiv.coe_fn_mk, ↓reduceIte, h10]
          have h4 : (x 0 + 2) + 2 * (x 1 - 2 * v 0) = (x 0 + 2 * x 1) + 2 := by
            have h4v : (4 : ZMod 4) * v 0 = 0 := by
              have : (4 : ZMod 4) = 0 := by decide
              rw [this, zero_mul]
            linear_combination -h4v
          rw [h4, hw_add2]
      have hneg : (∑ x : Fin 2 → ZMod 4, w x * f (dotProduct v x)) =
          -(∑ x : Fin 2 → ZMod 4, w x * f (dotProduct v x)) := by
        rw [← Finset.sum_neg_distrib]
        conv_lhs => rw [← Equiv.sum_comp τ]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hp := hpair x
        rw [hp.1, hp.2, neg_mul]
      linarith
  have hcalc : ∑ x : Fin 2 → ZMod 4, w x * w x = 0 := by
    calc
      ∑ x : Fin 2 → ZMod 4, w x * w x
          = ∑ x : Fin 2 → ZMod 4, w x * (β₀ + ∑ v ∈ projReps 4 2, θ v (dotProduct v x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [hrep x]
      _ = β₀ * (∑ x : Fin 2 → ZMod 4, w x) +
            ∑ v ∈ projReps 4 2, ∑ x : Fin 2 → ZMod 4, w x * θ v (dotProduct v x) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm (w _) β₀]
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = 0 := by
            rw [hsum_w, mul_zero, zero_add]
            exact Finset.sum_eq_zero fun v hv ↦ horth v hv (θ v)
  linarith

private theorem composite_divisor_zmod_zero {d : ℕ} (hd : 2 ≤ d) (hnp : ¬ Nat.Prime d) :
    ∃ p q : ℕ, (p : ZMod d) ≠ 0 ∧ (q : ZMod d) ≠ 0 ∧ (p : ZMod d) * (q : ZMod d) = 0 := by
  let p := Nat.minFac d
  have hp_ge : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
  have hp_lt : p < d := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun h ↦ hnp (h ▸ Nat.minFac_prime (by omega)))
  let q := d / p
  have hpq : p * q = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hpq; omega
  have hq_lt : q < d := by have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp_ge; omega
  have hcast_ne0 : ∀ k, 0 < k → k < d → (k : ZMod d) ≠ 0 := fun k hk1 hk2 h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk2, ZMod.val_zero] at hv; omega
  refine ⟨p, q, hcast_ne0 p (by omega) hp_lt, hcast_ne0 q hq_pos hq_lt, ?_⟩
  norm_cast; rw [hpq, ZMod.natCast_self]

/-- Counterexample for every composite `d ≥ 4`: Lemma 1's transform matrix `A` fails `A * B = 1`
because `q = d / Nat.minFac d` is a zero-divisor in `ZMod d`, so row `s = q` of `A` is `0`. -/
theorem transMatA_mul_transMatB_ne_one_of_not_prime {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hnp : ¬ Nat.Prime d) :
    transMatA d 1 * transMatB d 1 ≠ 1 := by
  rcases composite_divisor_zmod_zero hd hnp with ⟨p, q, hp_ne0, hq_ne0, hpq_z⟩
  let sq : NonzeroVec d 1 := ⟨fun _ ↦ (q : ZMod d), fun h ↦ hq_ne0 (congrFun h 0)⟩
  intro h
  have hqq := congr_fun (congr_fun h sq) sq
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hqq
  have hzero : ∀ k : NonzeroVec d 1, transMatA d 1 sq k = 0 := by
    intro k
    rw [transMatA_apply]
    have hne : dotProduct sq.1 k.1 ≠ (1 : ZMod d) := by
      simp only [dotProduct, Fin.sum_univ_one, sq]
      intro h1
      have hmul := congrArg ((p : ZMod d) * ·) h1
      rw [← mul_assoc, hpq_z, zero_mul, mul_one] at hmul
      exact hp_ne0 hmul.symm
    simp [hne]
  simp_rw [hzero, zero_mul, Finset.sum_const_zero] at hqq
  norm_num at hqq

/-- Counterexample for every composite `d ≥ 4`: there exists a 1-qudit diagonal unitary
(`diag(e^{iπ δ_{x,p}})` for a nontrivial divisor `p ∣ d`) that cannot be decomposed into
`e^{i β₀} ∏_{s ∈ 𝒮_1} P_{α_s, s, 1}`. -/
theorem not_phaseGadget_S_decomp_of_not_prime {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hnp : ¬ Nat.Prime d) :
    ∃ U : Matrix.unitaryGroup (Fin 1 → ZMod d) ℂ,
      IsDiagonalMatrix (U : Matrix (Fin 1 → ZMod d) (Fin 1 → ZMod d) ℂ) ∧
      ¬ ∃ (β₀ : ℝ) (α : NonzeroVec d 1 → ℝ),
        U = diagUnitary (fun _ ↦ β₀) *
          phaseGadgetProd Finset.univ α (fun s ↦ s.1) (fun _ ↦ 1) := by
  rcases composite_divisor_zmod_zero hd hnp with ⟨p, q, hp_ne0, hq_ne0, hpq_z⟩
  let U : Matrix.unitaryGroup (Fin 1 → ZMod d) ℂ :=
    diagUnitary fun x ↦ if x 0 = (p : ZMod d) then Real.pi else 0
  refine ⟨U, isDiagonalMatrix_diagUnitary _, ?_⟩
  rintro ⟨β₀, α, hdecomp⟩
  rw [phaseGadgetProd_eq_diagUnitary, diagUnitary_mul] at hdecomp
  let x0 : Fin 1 → ZMod d := fun _ ↦ 0
  let xp : Fin 1 → ZMod d := fun _ ↦ (p : ZMod d)
  have h00 := congr_fun (congr_fun (congr_arg Subtype.val hdecomp) x0) x0
  have hpp := congr_fun (congr_fun (congr_arg Subtype.val hdecomp) xp) xp
  have h01 : (0 : ZMod d) ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, show (1 : ZMod d) = ((1 : ℕ) : ZMod d) from Nat.cast_one.symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hsum0 : (∑ s : NonzeroVec d 1, if dotProduct x0 s.1 = 1 then α s else 0) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by simp [x0, dotProduct, h01]
  have hsum_p : (∑ s : NonzeroVec d 1, if dotProduct xp s.1 = 1 then α s else 0) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : dotProduct xp s.1 ≠ (1 : ZMod d) := by
      simp only [dotProduct, Fin.sum_univ_one, xp]
      intro h1
      have hmul := congrArg ((q : ZMod d) * ·) h1
      rw [← mul_assoc, mul_comm (q : ZMod d) (p : ZMod d), hpq_z, zero_mul, mul_one] at hmul
      exact hq_ne0 hmul.symm
    simp [hne]
  simp only [U, diagUnitary_apply, ↓reduceIte, Pi.add_apply, hsum0, hsum_p, add_zero, x0, xp]
    at h00 hpp
  simp only [hp_ne0.symm, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h00
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hpp
  have hcontra : (-1 : ℂ) = 1 := hpp.trans h00.symm
  norm_num at hcontra

/-- Counterexample at `d = 3, n = 1, α = 1` to the literal `α^j` formula in Section 3.2
(`main.tex:311`): the `(1, 1)` entry of `e^{i α Z_3}` has norm `exp(-sin(2π/3)) < 1`, whereas the
literal `α^1 = 1` phase gadget `P_{1, 1, 1}` has unit-norm entry `e^{i}`. -/
theorem exp_pauli_prod_literal_ne_three :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    Complex.exp (Complex.I * (1 : ℂ) * ω ^ (1 : ZMod 3).val) ≠
      Complex.exp (Complex.I * (((1 : ℝ) ^ (1 : ZMod 3).val : ℝ) : ℂ)) := by
  intro ω h
  have hnorm := congrArg norm h
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  rw [hv1, pow_one, pow_one, mul_one, Complex.norm_exp, Complex.norm_exp] at hnorm
  have hω : ω = Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) +
      Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    dsimp only [ω]
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_mul_I _
  have hre : (Complex.I * ω).re = -Real.sin (2 * Real.pi / 3) := by
    rw [hω, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    ring
  have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hlt : Real.exp (Complex.I * ω).re < Real.exp (Complex.I * ((1 : ℝ) : ℂ)).re := by
    rw [hre]
    have hrhs : (Complex.I * ((1 : ℝ) : ℂ)).re = 0 := by simp
    rw [hrhs]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact ne_of_lt hlt hnorm

end Papers.arxiv_2504_12710
