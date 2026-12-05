module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.NoGo
public import Papers.arxiv_2501_18928.ProductTVD
public import Papers.arxiv_2501_18928.QFSSScheme

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Precision Lower Bound: Lemma 3 and Corollary 2 (`arXiv:2501.18928`, Section 4.2)

This module formalizes Section 4.2 of Alex B. Grilo and Ramis Movassagh,
*"Quantum function secret sharing"* (`arXiv:2501.18928`):

* `oneQubitLayerArch`, `idLayerCircuit`, `zeroState`, `zeroProj`: the 1-qubit identity-layer test
  instance with input `|0^n⟩` and projector `|0^n⟩⟨0^n|`.
* `outputProb_oneQubitLayerArch_zero`: exact factorization
  `outputProb D.toCircuit |0^n⟩ |0^n⟩⟨0^n| = ∏ k, ‖(D k) 0 0‖²`.
* `integral_haarUnitary_qubit_entry_sq`: `∫ U, ‖U 0 0‖² ∂haarUnitary = 1 / 2`.
* `lemma3_exponential_precision` (**Lemma 3**, `eq:reconstruction-fail`, `main.tex:675-707`):
  for `ℓ = poly(λ)`, `p = poly(λ)`, and `Δ = negl(λ)`, reconstruction fails with probability
  at least `1 - negl(λ)`.
* `corollary2_not_qfss_of_poly_ell` (**Corollary 2**, `main.tex:711-714`): for `ℓ = poly(λ)`
  and `p = poly(λ)`, `cayleyQFSSScheme` is not a 1-party statistically secure `η`-correct QFSS
  scheme for any step size `Δ` with `p * Δ ≤ 1 / 2`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

section Lemma3AndCorollary2

/-- One layer of `n` independent 1-qubit gates (slot `k` acts on wire `k`). -/
@[expose] def oneQubitLayerArch (n : ℕ) : CircuitArchitecture n n :=
  fun k ↦ { arity := 1, wires := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩ }

theorem oneQubitLayerArch_arity (n : ℕ) (k : Fin n) : (oneQubitLayerArch n k).arity = 1 := by
  rfl

/-- The all-identity circuit on `oneQubitLayerArch n`. -/
def idLayerCircuit (n : ℕ) : ArchCircuit (oneQubitLayerArch n) :=
  fun _ ↦ 1

/-- Computational basis state `|0^n⟩`. -/
noncomputable def zeroState (n : ℕ) : Cslib.Quantum.Qubits n :=
  Cslib.Quantum.ket (fun _ : Fin n ↦ false)

/-- Rank-1 projector subspace `|0^n⟩⟨0^n|`. -/
noncomputable def zeroProj (n : ℕ) : Submodule ℂ (Cslib.Quantum.Qubits n) :=
  Submodule.span ℂ {zeroState n}

theorem norm_zeroState (n : ℕ) : ‖zeroState n‖ = 1 := by
  simp [zeroState, Cslib.Quantum.ket, PiLp.norm_single]

/-- Exact output probability of any circuit on `oneQubitLayerArch n` for input `|0^n⟩` and
projector `|0^n⟩⟨0^n|`: `outputProb D.toCircuit |0^n⟩ |0^n⟩⟨0^n| = ∏ k, ‖(D k) 0 0‖²`. -/
theorem outputProb_oneQubitLayerArch_zero {n : ℕ} (D : ArchCircuit (oneQubitLayerArch n)) :
    outputProb D.toCircuit (zeroState n) (zeroProj n) =
      ∏ k : Fin n, ‖((D k).val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ false) (fun _ ↦ false)‖ ^ 2 := by
  have hmat_append : ∀ (L : Cslib.Quantum.Circuit n) (g : Cslib.Quantum.PlacedGate n),
      (L ++ [g]).matrix = g.matrix * L.matrix := by
    intro L g
    induction L with
    | nil => simp [Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil]
    | cons a L ih =>
      rw [List.cons_append, Cslib.Quantum.Circuit.matrix_cons, ih,
        Cslib.Quantum.Circuit.matrix_cons, mul_assoc]
  let pg : Fin n → Cslib.Quantum.PlacedGate n := fun k ↦
    { arity := 1
      gate := D k
      wires := (oneQubitLayerArch n k).wires }
  have hprefix : ∀ (j : ℕ) (hj : j ≤ n) (x : Fin n → Bool),
      ((Cslib.Quantum.Circuit.matrix (List.ofFn fun k : Fin j ↦
          pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj⟩) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
        (zeroState n).ofLp) x =
      (∏ k : Fin j, ((D ⟨k.1, Nat.lt_of_lt_of_le k.2 hj⟩).val :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ x ⟨k.1, Nat.lt_of_lt_of_le k.2 hj⟩) (fun _ ↦ false)) *
        (if ∀ i : Fin n, j ≤ i.1 → x i = false then 1 else 0) := by
    intro j
    induction j with
    | zero =>
      intro hj x
      simp only [List.ofFn_zero, Cslib.Quantum.Circuit.matrix_nil, OneMemClass.coe_one,
        Matrix.one_mulVec, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.zero_le,
        forall_const]
      simp only [zeroState, Cslib.Quantum.ket, PiLp.ofLp_single]
      by_cases hx : x = fun _ ↦ false
      · subst hx; simp
      · have hnot : ¬ ∀ i : Fin n, x i = false := fun hall ↦ hx (funext hall)
        simp [hx, hnot]
    | succ j ih =>
      intro hj x
      have hj_le : j ≤ n := Nat.le_of_succ_le hj
      let jfin : Fin n := ⟨j, hj⟩
      have hlist : (List.ofFn fun k : Fin (j + 1) ↦ pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj⟩) =
          (List.ofFn fun k : Fin j ↦ pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩) ++ [pg jfin] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hlist, hmat_append, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      conv_lhs => rw [Matrix.mulVec, dotProduct]
      have hzero_other : ∀ y : Fin n → Bool,
          y ≠ Function.update x jfin false → y ≠ Function.update x jfin true →
          ((pg jfin).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y *
            ((Cslib.Quantum.Circuit.matrix (List.ofFn fun k : Fin j ↦
                pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
              (zeroState n).ofLp) y = 0 := by
        intro y hyf hyt
        have hnot_eq : ¬ ∀ q : Fin n, (¬ ∃ i, (pg jfin).wires i = q) → x q = y q := by
          intro hall
          have hq : ∀ q : Fin n, q ≠ jfin → y q = x q := fun q hne ↦ by
            have hnotmem : ¬ ∃ i, (pg jfin).wires i = q := by
              rintro ⟨i, hi⟩; exact hne hi.symm
            exact (hall q hnotmem).symm
          cases hyj : y jfin
          · apply hyf; ext q
            by_cases hqj : q = jfin
            · subst hqj; simp [hyj]
            · simp [Function.update_of_ne hqj, hq q hqj]
          · apply hyt; ext q
            by_cases hqj : q = jfin
            · subst hqj; simp [hyj]
            · simp [Function.update_of_ne hqj, hq q hqj]
        have hm0 : ((pg jfin).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y = 0 := by
          rw [Cslib.Quantum.PlacedGate.matrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_eq]
        rw [hm0, zero_mul]
      have hne_ft : Function.update x jfin false ≠ Function.update x jfin true := by
        intro h
        have := congrFun h jfin
        simp at this
      have hsum_pair : ∑ y : Fin n → Bool,
            ((pg jfin).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y *
            ((Cslib.Quantum.Circuit.matrix (List.ofFn fun k : Fin j ↦
                pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
              (zeroState n).ofLp) y =
          ((pg jfin).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x
              (Function.update x jfin false) *
            ((Cslib.Quantum.Circuit.matrix (List.ofFn fun k : Fin j ↦
                pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
              (zeroState n).ofLp) (Function.update x jfin false) +
          ((pg jfin).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x
              (Function.update x jfin true) *
            ((Cslib.Quantum.Circuit.matrix (List.ofFn fun k : Fin j ↦
                pg ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
              (zeroState n).ofLp) (Function.update x jfin true) := by
        rw [← Finset.sum_subset (Finset.subset_univ {Function.update x jfin false,
          Function.update x jfin true})]
        · rw [Finset.sum_pair hne_ft]
        · intro y _ hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          exact hzero_other y hy.1 hy.2
      rw [hsum_pair, ih hj_le (Function.update x jfin false),
        ih hj_le (Function.update x jfin true)]
      have htrue_zero : (if ∀ i : Fin n, j ≤ i.1 → Function.update x jfin true i = false
          then (1 : ℂ) else 0) = 0 := by
        have hnot : ¬ ∀ i : Fin n, j ≤ i.1 → Function.update x jfin true i = false := by
          intro hall
          have := hall jfin le_rfl
          simp [jfin] at this
        simp [hnot]
      rw [htrue_zero, mul_zero, mul_zero, add_zero]
      have hplace_f : ((pg jfin).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x
            (Function.update x jfin false) =
          ((D jfin).val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ x jfin) (fun _ ↦ false) := by
        have hcond : ∀ q : Fin n, (¬ ∃ i, (pg jfin).wires i = q) →
            x q = Function.update x jfin false q := by
          intro q hq
          have hne : q ≠ jfin := fun heq ↦ hq ⟨0, heq.symm⟩
          simp [Function.update_of_ne hne]
        rw [Cslib.Quantum.PlacedGate.matrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        change ((D jfin).val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (x ∘ (oneQubitLayerArch n jfin).wires)
            (Function.update x jfin false ∘ (oneQubitLayerArch n jfin).wires) = _
        have h1 : x ∘ (oneQubitLayerArch n jfin).wires = fun _ ↦ x jfin := by
          ext i; fin_cases i; rfl
        have h2 : Function.update x jfin false ∘ (oneQubitLayerArch n jfin).wires =
            fun _ ↦ false := by
          ext i; fin_cases i; exact Function.update_self jfin false x
        rw [h1, h2]
      rw [hplace_f]
      have hprod_upd : (∏ k : Fin j,
            ((D ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩).val :
                Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ Function.update x jfin false ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩)
              (fun _ ↦ false)) =
          ∏ k : Fin j,
            ((D ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩).val :
                Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ ↦ x ⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩) (fun _ ↦ false) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hne : (⟨k.1, Nat.lt_of_lt_of_le k.2 hj_le⟩ : Fin n) ≠ jfin := by
          intro heq; have := congrArg Fin.val heq; dsimp [jfin] at this; omega
        simp [Function.update_of_ne hne]
      have hcond_iff : (∀ i : Fin n, j ≤ i.1 → Function.update x jfin false i = false) ↔
          (∀ i : Fin n, j + 1 ≤ i.1 → x i = false) := by
        constructor
        · intro h i hi
          have hne : i ≠ jfin := by intro heq; subst heq; dsimp [jfin] at hi; omega
          have := h i (by omega)
          rwa [Function.update_of_ne hne] at this
        · intro h i hi
          by_cases hEq : i = jfin
          · subst hEq; simp
          · have hgt : j + 1 ≤ i.1 := by
              have hne_val : i.1 ≠ j := fun hv ↦ hEq (Fin.ext hv)
              omega
            rw [Function.update_of_ne hEq]
            exact h i hgt
      rw [hprod_upd, if_congr hcond_iff rfl rfl, Fin.prod_univ_castSucc]
      have hlast : (⟨(Fin.last j).1, Nat.lt_of_lt_of_le (Fin.last j).2 hj⟩ : Fin n) = jfin := rfl
      rw [hlast]
      simp only [Fin.val_castSucc]
      ring
  have heval0 : (D.toCircuit.eval (zeroState n)).ofLp (fun _ ↦ false) =
      ∏ k : Fin n, ((D k).val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ false) (fun _ ↦ false) := by
    have hcirc : D.toCircuit = List.ofFn fun k : Fin n ↦ pg k := by
      rw [ArchCircuit.toCircuit_eq_ofFn]; rfl
    change ((D.toCircuit.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ
      (zeroState n).ofLp) (fun _ ↦ false) = _
    rw [hcirc]
    have h := hprefix n le_rfl (fun _ ↦ false)
    simpa using h
  have hproj_norm : ∀ v : Cslib.Quantum.Qubits n,
      ‖(zeroProj n).starProjection v‖ ^ 2 = ‖v.ofLp (fun _ ↦ false)‖ ^ 2 := by
    intro v
    have hψ := norm_zeroState n
    have hinner : inner ℂ (zeroState n) v = v.ofLp (fun _ ↦ false) := by
      simp [zeroState, Cslib.Quantum.ket, EuclideanSpace.inner_single_left]
    have hstar : (zeroProj n).starProjection v = (inner ℂ (zeroState n) v) • zeroState n := by
      have horth : v - (inner ℂ (zeroState n) v) • zeroState n ∈ (zeroProj n)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        dsimp only [zeroProj] at hu
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
          inner_self_eq_norm_sq_to_K, hψ]
        simp [mul_comm]
      have hmem : (inner ℂ (zeroState n) v) • zeroState n ∈ zeroProj n :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
    rw [hstar, norm_smul, hψ, mul_one, hinner]
  rw [outputProb_eq_norm_sq, hproj_norm, heval0, norm_prod, Finset.prod_pow]

/-- Exact Haar expectation of `‖U 0 0‖²` on a single qubit is `1 / 2`. -/
theorem integral_haarUnitary_qubit_entry_sq :
    ∫ U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ,
      ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false)‖ ^ 2
      ∂(haarUnitary (Fin 1 → Bool)) = 1 / 2 := by
  let b0 : Fin 1 → Bool := fun _ ↦ false
  let b1 : Fin 1 → Bool := fun _ ↦ true
  have hne : b0 ≠ b1 := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0
    · left; ext i; fin_cases i; exact hf
    · right; ext i; fin_cases i; exact hf
  let Xmat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    Matrix.of fun a b ↦ if a 0 = b 0 then 0 else 1
  have hXstar : star Xmat = Xmat := by
    ext a b
    simp only [Matrix.star_apply, Xmat, Matrix.of_apply]
    split_ifs <;> simp_all [eq_comm]
  have hXsq : Xmat * Xmat = 1 := by
    ext a b
    rw [Matrix.mul_apply, huniv, Finset.sum_pair hne, Matrix.one_apply]
    have ha : a = b0 ∨ a = b1 := by
      cases h : a 0 <;> [left; right] <;> (ext i; fin_cases i; exact h)
    have hb : b = b0 ∨ b = b1 := by
      cases h : b 0 <;> [left; right] <;> (ext i; fin_cases i; exact h)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Xmat, b0, b1, hne, hne.symm]
  let X : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
    ⟨Xmat, by rw [Matrix.mem_unitaryGroup_iff, hXstar, hXsq]⟩
  have hXU : ∀ U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ,
      ((X * U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) : Matrix _ _ ℂ) b0 b0 =
        (U : Matrix _ _ ℂ) b1 b0 := fun U ↦ by
    rw [Submonoid.coe_mul, Matrix.mul_apply, huniv, Finset.sum_pair hne]
    simp [X, Xmat, b0, b1]
  have hsum_one : ∀ U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ,
      ‖(U : Matrix _ _ ℂ) b0 b0‖ ^ 2 + ‖(U : Matrix _ _ ℂ) b1 b0‖ ^ 2 = 1 := fun U ↦ by
    have hU := Matrix.UnitaryGroup.star_mul_self U
    have h00 := congrArg (fun M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ ↦ (M b0 b0).re) hU
    rw [Matrix.mul_apply, huniv, Finset.sum_pair hne, Matrix.one_apply_eq] at h00
    simp only [Matrix.star_apply, Complex.star_def, Complex.add_re, Complex.one_re,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at h00
    exact h00
  have hentry_cont : ∀ a b : Fin 1 → Bool,
      Continuous (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦ ‖(U : Matrix _ _ ℂ) a b‖ ^ 2) := by
    intro a b
    have heq : (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦ ‖(U : Matrix _ _ ℂ) a b‖ ^ 2) =
        fun U ↦ ‖((U : Matrix _ _ ℂ) * Matrix.single b a (1 : ℂ)).trace‖ ^ 2 := by
      ext U
      congr 2
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, ite_and]
    rw [heq]
    exact (((continuous_subtype_val.mul continuous_const).matrix_trace).norm).pow 2
  have hcont0 : Continuous (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
      ‖(U : Matrix _ _ ℂ) b0 b0‖ ^ 2) := hentry_cont b0 b0
  have hcont1 : Continuous (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
      ‖(U : Matrix _ _ ℂ) b1 b0‖ ^ 2) := hentry_cont b1 b0
  have hint0 : Integrable (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
      ‖(U : Matrix _ _ ℂ) b0 b0‖ ^ 2) (haarUnitary (Fin 1 → Bool)) :=
    hcont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
      ‖(U : Matrix _ _ ℂ) b1 b0‖ ^ 2) (haarUnitary (Fin 1 → Bool)) :=
    hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq_int : ∫ U, ‖(U : Matrix _ _ ℂ) b1 b0‖ ^ 2 ∂(haarUnitary (Fin 1 → Bool)) =
      ∫ U, ‖(U : Matrix _ _ ℂ) b0 b0‖ ^ 2 ∂(haarUnitary (Fin 1 → Bool)) := by
    have hmap : (haarUnitary (Fin 1 → Bool)).map
        (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦ X * U) =
        haarUnitary (Fin 1 → Bool) :=
      Measure.IsMulLeftInvariant.map_mul_left_eq_self X
    conv_rhs => rw [← hmap]
    rw [integral_map (continuous_const_mul X).measurable.aemeasurable hcont0.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp only; rw [hXU U])
  have htot : (∫ U, ‖(U : Matrix _ _ ℂ) b0 b0‖ ^ 2 ∂(haarUnitary (Fin 1 → Bool))) +
      (∫ U, ‖(U : Matrix _ _ ℂ) b1 b0‖ ^ 2 ∂(haarUnitary (Fin 1 → Bool))) = 1 := by
    rw [← integral_add hint0 hint1]
    simp_rw [hsum_one]
    simp
  linarith

/-- Probability that `bernoulliAvgPMF ℓ q` is nonzero is at most `ℓ * q`. -/
private theorem bernoulliAvgPMF_ne_zero_le (ℓ : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliAvgPMF ℓ q hq0 hq1).toMeasure {y : ℝ | y ≠ 0} ≤ ENNReal.ofReal ((ℓ : ℝ) * q) := by
  let p : Fin ℓ → PMF Bool := fun _ ↦ bernoulliPMF q hq0 hq1
  have hmeas_ne : MeasurableSet {y : ℝ | y ≠ 0} := (isOpen_ne (x := (0 : ℝ))).measurableSet
  rw [bernoulliAvgPMF_eq_map, PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) hmeas_ne]
  let AllFalse : Set (Fin ℓ → Bool) := {fun _ ↦ false}
  have hsub : (fun ω : Fin ℓ → Bool ↦ (∑ i : Fin ℓ, if ω i then (1 : ℝ) else 0) / (ℓ : ℝ)) ⁻¹'
      {y : ℝ | y ≠ 0} ⊆ AllFalseᶜ := by
    intro ω hω hmem
    have hω_eq : ω = fun _ ↦ false := hmem
    subst hω_eq
    simp at hω
  have hAF_meas : MeasurableSet AllFalse := measurableSet_singleton _
  have hAF_val : (Cslib.Probability.PMF.pi p).toMeasure AllFalse =
      ENNReal.ofReal ((1 - q) ^ ℓ) := by
    rw [PMF.toMeasure_apply_singleton _ _ hAF_meas, Cslib.Probability.PMF.pi_apply]
    simp only [p, bernoulliPMF_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (sub_nonneg.mpr hq1)]
  have hcompl : (Cslib.Probability.PMF.pi p).toMeasure AllFalseᶜ =
      ENNReal.ofReal (1 - (1 - q) ^ ℓ) := by
    rw [prob_compl_eq_one_sub hAF_meas, hAF_val, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hq1) _)]
  have hbern : ∀ m : ℕ, 1 - (1 - q) ^ m ≤ (m : ℝ) * q := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have h1 : (1 - q) ^ (k + 1) = (1 - q) ^ k * (1 - q) := pow_succ _ _
      have hpow_le1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      push_cast
      nlinarith
  exact (measure_mono hsub).trans (hcompl ▸ ENNReal.ofReal_le_ofReal (hbern ℓ))

/-- **Lemma 3 (`eq:reconstruction-fail`, `main.tex:675-707`)**:
on the 1-qubit identity layer `idLayerCircuit lam` with input `|0^λ⟩` and projector `|0^λ⟩⟨0^λ|`,
if `p` and `ℓ` are polynomially bounded and `Δ` is negligible (`p lam * Δ lam ≤ 1 / 2`), then
for every `η < 1`, there exists a negligible function `ε` such that the failure probability
of `cayleyQFSSScheme` satisfies `1 - ε lam ≤ failProb lam` (in fact `|Rec(y) - 1| = 1` with
probability at least `1 - ε lam`). -/
theorem lemma3_exponential_precision
    (p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (hp_poly : Cslib.PolynomiallyBounded p)
    (ℓ : ℕ → ℕ) (hℓ_poly : Cslib.PolynomiallyBounded ℓ)
    (Δ : ℕ → ℝ≥0) (hΔ_negl : Cslib.Crypto.Negligible Δ)
    (hΔ_half : ∀ lam, (p lam : ℝ) * (Δ lam : ℝ) ≤ 1 / 2)
    {η : ℝ} (hη_lt : η < 1) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ lam, 1 - (ε lam : ℝ) ≤
        ((cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p k hk oneQubitLayerArch
          (fun lam ↦ (Δ lam : ℝ)) ℓ).failProb lam
            (idLayerCircuit lam) (zeroState lam) (zeroProj lam) η).toReal := by
  let S := cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p k hk oneQubitLayerArch
    (fun lam ↦ (Δ lam : ℝ)) ℓ
  let K1 : ℝ≥0 := ⟨2 * (12 : ℝ) ^ 4 * 4, by positivity⟩
  let ε : ℕ → ℝ≥0 := fun lam ↦
    (p lam : ℝ≥0) * ((ℓ lam : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ lam) +
      K1 * ((lam : ℝ≥0) * ((p lam : ℝ≥0) * Δ lam)))
  have hε_negl : Cslib.Crypto.Negligible ε := by
    have hgeom : Cslib.Crypto.Negligible (fun lam ↦ (1 / 2 : ℝ≥0) ^ lam) :=
      Cslib.Crypto.negligible_geometric (by norm_num)
    have hterm1 : Cslib.Crypto.Negligible (fun lam ↦ (ℓ lam : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ lam)) :=
      hgeom.polynomiallyBounded_mul hℓ_poly
    have hid_poly : Cslib.PolynomiallyBounded (fun lam : ℕ ↦ lam) :=
      ⟨1, Filter.Eventually.of_forall fun n ↦ by simp⟩
    have hterm2 : Cslib.Crypto.Negligible
        (fun lam ↦ K1 * ((lam : ℝ≥0) * ((p lam : ℝ≥0) * Δ lam))) :=
      negligible_const_mul
        ((hΔ_negl.polynomiallyBounded_mul hp_poly).polynomiallyBounded_mul hid_poly)
    exact (hterm1.add hterm2).polynomiallyBounded_mul hp_poly
  refine ⟨ε, hε_negl, fun lam ↦ ?_⟩
  let A := oneQubitLayerArch lam
  let W : ArchCircuit A → ℝ := fun D ↦ outputProb D.toCircuit (zeroState lam) (zeroProj lam)
  have hW_eq : ∀ D : ArchCircuit A,
      W D = ∏ j : Fin lam,
        ‖((D j).val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ false) (fun _ ↦ false)‖ ^ 2 :=
    fun D ↦ outputProb_oneQubitLayerArch_zero D
  have hW_meas : Measurable W := by
    have heq : W = fun D : ArchCircuit A ↦
        ∏ j : Fin lam,
          ‖(((D j).val : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
            Matrix.single (fun _ ↦ false) (fun _ ↦ false) (1 : ℂ)).trace‖ ^ 2 := by
      ext D
      rw [hW_eq D]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, ite_and]
    rw [heq]
    exact Finset.measurable_prod _ fun j _ ↦
      (((((continuous_subtype_val.mul continuous_const).matrix_trace).norm).pow 2).measurable).comp
        (measurable_pi_apply j)
  have hW_id : W (idLayerCircuit lam) = 1 := by
    rw [hW_eq]
    simp [idLayerCircuit]
  let Cl : S.Circ lam := idLayerCircuit lam
  let ψl : Cslib.Quantum.Qubits (S.qubits lam) := zeroState lam
  let Pl : Submodule ℂ (Cslib.Quantum.Qubits (S.qubits lam)) := zeroProj lam
  let boundFun : ArchCircuit A × (Fin (p lam) → ArchCircuit A) → ℝ≥0∞ := fun q ↦
    ∑ i : Fin (p lam), ENNReal.ofReal (min 1 ((ℓ lam : ℝ) * W (q.2 i)))
  have hbound_meas : Measurable boundFun :=
    Finset.measurable_sum _ fun i _ ↦
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.min (measurable_const.mul (hW_meas.comp
          ((measurable_pi_apply i).comp measurable_snd))))
  have hcond_le : ∀ q : S.State lam × (∀ i : Fin (S.parties lam), S.Share lam i),
      S.condSuccessProb lam Cl ψl Pl η q ≤ boundFun q := by
    intro q
    rw [QFSSScheme.condSuccessProb_eq]
    let q' : ArchCircuit A × (Fin (p lam) → ArchCircuit A) := q
    let μ_eval : Measure (Fin (p lam) → ℝ) :=
      Measure.pi fun i : Fin (p lam) ↦
        (cayleyEvalPMF (ℓ lam) (q'.2 i) (zeroState lam) (zeroProj lam)).toMeasure
    let Succ : Set (Fin (p lam) → ℝ) :=
      {y | |cayleyRec (p lam) (k lam) (hk lam) (Δ lam : ℝ) q'.1 y - W (idLayerCircuit lam)| ≤ η}
    have hsub : Succ ⊆ ⋃ i : Fin (p lam), {y : Fin (p lam) → ℝ | y i ≠ 0} := by
      intro y hy
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      have hrec0 : cayleyRec (p lam) (k lam) (hk lam) (Δ lam : ℝ) q'.1 y = 0 := by
        rw [cayleyRec_eq_eval, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hnot ⟨i.1, Nat.lt_of_lt_of_le i.2 (hk lam)⟩]
      change |cayleyRec (p lam) (k lam) (hk lam) (Δ lam : ℝ) q'.1 y - W (idLayerCircuit lam)| ≤
        η at hy
      rw [hrec0, hW_id, zero_sub, abs_neg, abs_one] at hy
      linarith
    change μ_eval Succ ≤ boundFun q'
    calc μ_eval Succ
        ≤ μ_eval (⋃ i : Fin (p lam), {y : Fin (p lam) → ℝ | y i ≠ 0}) := measure_mono hsub
      _ ≤ ∑ i : Fin (p lam), μ_eval {y : Fin (p lam) → ℝ | y i ≠ 0} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin (p lam), ENNReal.ofReal (min 1 ((ℓ lam : ℝ) * W (q'.2 i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmp := measurePreserving_eval
            (fun j : Fin (p lam) ↦
              (cayleyEvalPMF (ℓ lam) (q'.2 j) (zeroState lam) (zeroProj lam)).toMeasure) i
          have hmeas_ne : MeasurableSet {z : ℝ | z ≠ 0} := (isOpen_ne (x := (0 : ℝ))).measurableSet
          have hpre : {y : Fin (p lam) → ℝ | y i ≠ 0} = (fun y : Fin (p lam) →
            ℝ ↦ y i) ⁻¹' {z | z ≠ 0} := rfl
          rw [hpre, hmp.measure_preimage hmeas_ne.nullMeasurableSet,
            cayleyEvalPMF_eq_of_norm_eq_one (ℓ lam) (q'.2 i) (zeroState lam) (norm_zeroState lam)
              (zeroProj lam)]
          rcases le_total 1 ((ℓ lam : ℝ) * W (q'.2 i)) with hle | hle
          · rw [min_eq_left hle, ENNReal.ofReal_one]
            exact prob_le_one
          · rw [min_eq_right hle]
            exact bernoulliAvgPMF_ne_zero_le (ℓ lam)
              (outputProb_nonneg _ _ _) (outputProb_le_one _ _ (norm_zeroState lam) _)
  have hfail_ge_enn :
      1 - (∫⁻ q, boundFun q ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam))) ≤
        S.failProb lam Cl ψl Pl η := by
    rw [QFSSScheme.failProb_eq_lintegral]
    have hprob_gen : IsProbabilityMeasure (cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) :=
      S.instProbGen lam Cl
    have hstep1 : ∫⁻ q, (1 - boundFun q) ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) ≤
        ∫⁻ q, (1 - S.condSuccessProb lam Cl ψl Pl η q) ∂(S.gen lam Cl) :=
      lintegral_mono fun q ↦ tsub_le_tsub_left (hcond_le q) 1
    have hstep2 : 1 - ∫⁻ q, boundFun q ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) ≤
        ∫⁻ q, (1 - boundFun q) ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) := by
      have hadd : (1 : ℝ≥0∞) ≤
          ∫⁻ q, (1 - boundFun q) ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) +
          ∫⁻ q, boundFun q ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) := by
        rw [← lintegral_add_right _ hbound_meas]
        calc (1 : ℝ≥0∞) =
              ∫⁻ _q, (1 : ℝ≥0∞) ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) := by simp
          _ ≤ ∫⁻ q, (1 - boundFun q + boundFun q)
                ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) :=
              lintegral_mono fun q ↦ le_tsub_add
      exact tsub_le_iff_right.mpr hadd
    exact hstep2.trans hstep1
  have hint_bound : ∫⁻ q, boundFun q ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) ≤
      ENNReal.ofReal (ε lam) := by
    rw [cayleyGen_eq_map]
    have hmap_meas : Measurable (fun H : ArchCircuit A ↦
        (H, fun i : Fin (p lam) ↦
          (idLayerCircuit lam).cayleyPath H (cayleyNode (Δ lam : ℝ) i.1))) :=
      measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
        ArchCircuit.measurable_cayleyPath (idLayerCircuit lam) (cayleyNode (Δ lam : ℝ) i.1))
    rw [lintegral_map hbound_meas hmap_meas]
    simp only [boundFun]
    rw [lintegral_finsetSum (f := fun (i : Fin (p lam)) (H : ArchCircuit A) ↦
        ENNReal.ofReal (min 1 ((ℓ lam : ℝ) *
          W ((idLayerCircuit lam).cayleyPath H (cayleyNode (Δ lam : ℝ) i.1)))))
      Finset.univ fun i _ ↦
        ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.min (measurable_const.mul (hW_meas.comp
            (ArchCircuit.measurable_cayleyPath (idLayerCircuit lam)
              (cayleyNode (Δ lam : ℝ) i.1)))))]
    have hparty : ∀ i : Fin (p lam),
        ∫⁻ H, ENNReal.ofReal (min 1 ((ℓ lam : ℝ) *
            W ((idLayerCircuit lam).cayleyPath H (cayleyNode (Δ lam : ℝ) i.1))))
            ∂(ArchCircuit.haarMeasure A) ≤
          ENNReal.ofReal ((ℓ lam : ℝ) * (1 / 2 : ℝ) ^ lam +
            (K1 : ℝ) * ((lam : ℝ) * ((p lam : ℝ) * (Δ lam : ℝ)))) := by
      intro i
      let θ : ℝ := cayleyNode (Δ lam : ℝ) i.1
      let δ : ℝ := ((i.1 + 1 : ℕ) : ℝ) * (Δ lam : ℝ)
      have hθ_eq : θ = 1 - δ := by simp [θ, δ, cayleyNode_eq]
      have hδ_le_half : |δ| ≤ 1 / 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (p lam : ℝ) := by exact_mod_cast i.2
        exact (mul_le_mul_of_nonneg_right hi (NNReal.coe_nonneg _)).trans (hΔ_half lam)
      let f : ArchCircuit A → ℝ := fun D ↦ min 1 ((ℓ lam : ℝ) * W D)
      have hf_meas : Measurable f := measurable_const.min (measurable_const.mul hW_meas)
      have hf0 : ∀ D, 0 ≤ f D := fun D ↦ le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (outputProb_nonneg _ _ _))
      have hf1 : ∀ D, f D ≤ 1 := fun D ↦ min_le_left _ _
      have hlint_eq : ∫⁻ H, ENNReal.ofReal (f ((idLayerCircuit lam).cayleyPath H θ))
            ∂(ArchCircuit.haarMeasure A) =
          ∫⁻ D, ENNReal.ofReal (f D) ∂((idLayerCircuit lam).cayleyLaw θ) := by
        rw [ArchCircuit.cayleyLaw_eq_map]
        exact (lintegral_map (f := fun D : ArchCircuit A ↦ ENNReal.ofReal (f D))
          (ENNReal.continuous_ofReal.measurable.comp hf_meas)
          (ArchCircuit.measurable_cayleyPath (idLayerCircuit lam) θ)).symm
      rw [hlint_eq]
      have hf_int_law : Integrable f ((idLayerCircuit lam).cayleyLaw θ) :=
        Integrable.of_bound hf_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun D ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf0 D)]; exact hf1 D)
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int_law (Filter.Eventually.of_forall hf0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsd := abs_integral_sub_integral_le_statDist
        ((idLayerCircuit lam).cayleyLaw θ) (ArchCircuit.haarMeasure A) hf_meas hf0 hf1
      have hhaar_f : ∫ D, f D ∂(ArchCircuit.haarMeasure A) ≤ (ℓ lam : ℝ) * (1 / 2 : ℝ) ^ lam := by
        have hW_int : Integrable W (ArchCircuit.haarMeasure A) :=
          Integrable.of_bound hW_meas.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun D ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (outputProb_nonneg _ _ _)]
              exact outputProb_le_one _ _ (norm_zeroState lam) _)
        have hf_int_h : Integrable f (ArchCircuit.haarMeasure A) :=
          Integrable.of_bound hf_meas.aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun D ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hf0 D)]; exact hf1 D)
        calc ∫ D, f D ∂(ArchCircuit.haarMeasure A)
            ≤ ∫ D, (ℓ lam : ℝ) * W D ∂(ArchCircuit.haarMeasure A) :=
              integral_mono hf_int_h (hW_int.const_mul _) fun D ↦ min_le_right _ _
          _ = (ℓ lam : ℝ) * ∫ D, W D ∂(ArchCircuit.haarMeasure A) := integral_const_mul _ _
          _ = (ℓ lam : ℝ) * (1 / 2 : ℝ) ^ lam := by
              congr 1
              rw [ArchCircuit.haarMeasure_eq_pi]
              simp_rw [hW_eq]
              change (∫ D : Fin lam → Matrix.unitaryGroup (Fin 1 → Bool) ℂ,
                  ∏ j : Fin lam, ‖(D j : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ ↦ false) (fun _ ↦ false)‖ ^ 2
                  ∂(Measure.pi fun _ : Fin lam ↦ haarUnitary (Fin 1 → Bool))) = (1 / 2 : ℝ) ^ lam
              rw [MeasureTheory.integral_fintype_prod_eq_prod
                (f := fun (_ : Fin lam) (U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) ↦
                  ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
                    (fun _ ↦ false) (fun _ ↦ false)‖ ^ 2)]
              simp [integral_haarUnitary_qubit_entry_sq]
      have hprop2 := prop2_statistical_distance (idLayerCircuit lam) hδ_le_half
      rw [← hθ_eq] at hprop2
      have hprop2' : statDist ((idLayerCircuit lam).cayleyLaw θ) (ArchCircuit.haarMeasure A) ≤
          (K1 : ℝ) * ((lam : ℝ) * ((p lam : ℝ) * (Δ lam : ℝ))) := by
        refine hprop2.trans ?_
        have hsum_K : (∑ j : Fin lam, 2 * (12 : ℝ) ^ (4 ^ (A j).arity) * (4 ^ (A j).arity : ℝ)) =
            (lam : ℝ) * (K1 : ℝ) := by
          simp only [A, oneQubitLayerArch, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, pow_one]
          rfl
        rw [hsum_K]
        have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (p lam : ℝ) := by exact_mod_cast i.2
        have hδ_le : |δ| ≤ (p lam : ℝ) * (Δ lam : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right hi (NNReal.coe_nonneg _)
        calc (lam : ℝ) * (K1 : ℝ) * |δ|
            ≤ (lam : ℝ) * (K1 : ℝ) * ((p lam : ℝ) * (Δ lam : ℝ)) :=
              mul_le_mul_of_nonneg_left hδ_le (by positivity)
          _ = (K1 : ℝ) * ((lam : ℝ) * ((p lam : ℝ) * (Δ lam : ℝ))) := by ring
      linarith [(abs_le.mp hsd).2]
    calc ∑ i : Fin (p lam), ∫⁻ H, ENNReal.ofReal (min 1 ((ℓ lam : ℝ) *
            W ((idLayerCircuit lam).cayleyPath H (cayleyNode (Δ lam : ℝ) i.1))))
            ∂(ArchCircuit.haarMeasure A)
        ≤ ∑ _i : Fin (p lam), ENNReal.ofReal ((ℓ lam : ℝ) * (1 / 2 : ℝ) ^ lam +
            (K1 : ℝ) * ((lam : ℝ) * ((p lam : ℝ) * (Δ lam : ℝ)))) :=
          Finset.sum_le_sum fun i _ ↦ hparty i
      _ = (p lam : ℝ≥0∞) * ENNReal.ofReal ((ℓ lam : ℝ) * (1 / 2 : ℝ) ^ lam +
            (K1 : ℝ) * ((lam : ℝ) * ((p lam : ℝ) * (Δ lam : ℝ)))) := by simp
      _ = ENNReal.ofReal (ε lam) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          rfl
  have hge_ofReal : ENNReal.ofReal (1 - (ε lam : ℝ)) ≤ S.failProb lam Cl ψl Pl η := by
    calc ENNReal.ofReal (1 - (ε lam : ℝ))
        = 1 - ENNReal.ofReal (ε lam) := by
          rw [ENNReal.ofReal_sub 1 (NNReal.coe_nonneg _), ENNReal.ofReal_one]
      _ ≤ 1 - ∫⁻ q, boundFun q ∂(cayleyGen A (p lam) (Δ lam : ℝ) (idLayerCircuit lam)) :=
          tsub_le_tsub_left hint_bound 1
      _ ≤ S.failProb lam Cl ψl Pl η := hfail_ge_enn
  have hfail_ne_top : S.failProb lam Cl ψl Pl η ≠ ⊤ := by
    rw [QFSSScheme.failProb_eq_lintegral]
    have hprob_gen : IsProbabilityMeasure (S.gen lam Cl) := S.instProbGen lam Cl
    have hle1 : ∫⁻ q, (1 - S.condSuccessProb lam Cl ψl Pl η q) ∂(S.gen lam Cl) ≤ 1 := by
      calc _ ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂(S.gen lam Cl) :=
            lintegral_mono fun _ ↦ tsub_le_self
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have htoR := ENNReal.toReal_mono hfail_ne_top hge_ofReal
  by_cases h1ε : 0 ≤ 1 - (ε lam : ℝ)
  · rwa [ENNReal.toReal_ofReal h1ε] at htoR
  · linarith [ENNReal.toReal_nonneg (a := S.failProb lam Cl ψl Pl η)]

/-- **Corollary 2 (`main.tex:711-714`)**:
for polynomially bounded party count `p` (`p lam ≥ 1`) and measurement count `ℓ`, accuracy
`η < 1`, and **any** step size `Δ : ℕ → ℝ≥0` with `p lam * Δ lam ≤ 1 / 2`, the Cayley-path
QFSS scheme on `oneQubitLayerArch` is **not** a 1-party statistically secure `η`-correct QFSS
scheme (`¬ S.IsStatQFSS 1 η`). -/
theorem corollary2_not_qfss_of_poly_ell
    (p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (hp_pos : ∀ lam, 0 < p lam)
    (hp_poly : Cslib.PolynomiallyBounded p)
    (ℓ : ℕ → ℕ) (hℓ_poly : Cslib.PolynomiallyBounded ℓ)
    (Δ : ℕ → ℝ≥0) (hΔ_half : ∀ lam, (p lam : ℝ) * (Δ lam : ℝ) ≤ 1 / 2)
    {η : ℝ} (hη_lt : η < 1) :
    ¬ (cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p k hk oneQubitLayerArch
        (fun lam ↦ (Δ lam : ℝ)) ℓ).IsStatQFSS 1 η := by
  intro hqfss
  rw [QFSSScheme.isStatQFSS_iff] at hqfss
  obtain ⟨hcorr, hsec⟩ := hqfss
  rw [QFSSScheme.correct_iff] at hcorr
  by_cases hΔ : Cslib.Crypto.Negligible Δ
  · obtain ⟨ε, hε_negl, hfail_ge⟩ :=
      lemma3_exponential_precision p k hk hp_poly ℓ hℓ_poly Δ hΔ hΔ_half hη_lt
    have hfail_negl := hcorr idLayerCircuit zeroState norm_zeroState zeroProj
    have h1_le : ∀ lam, (1 : ℝ≥0) ≤
        ε lam + ((cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p k hk oneQubitLayerArch
          (fun lam ↦ (Δ lam : ℝ)) ℓ).failProb lam
            (idLayerCircuit lam) (zeroState lam) (zeroProj lam) η).toNNReal := fun lam ↦ by
      rw [← NNReal.coe_le_coe]
      push_cast
      have hge := hfail_ge lam
      have hcoe : (((cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p k hk oneQubitLayerArch
          (fun lam ↦ (Δ lam : ℝ)) ℓ).failProb lam
            (idLayerCircuit lam) (zeroState lam) (zeroProj lam) η).toNNReal : ℝ) =
          ((cayleyQFSSScheme (fun lam ↦ lam) (fun lam ↦ lam) p k hk oneQubitLayerArch
          (fun lam ↦ (Δ lam : ℝ)) ℓ).failProb lam
            (idLayerCircuit lam) (zeroState lam) (zeroProj lam) η).toReal := rfl
      linarith
    have h1_negl : Cslib.Crypto.Negligible (fun _ : ℕ ↦ (1 : ℝ≥0)) :=
      Cslib.Crypto.negligible_of_le (hε_negl.add hfail_negl) h1_le
    exact Cslib.Crypto.not_negligible_const one_ne_zero h1_negl
  · have hΔ_le : ∀ lam, (Δ lam : ℝ) ≤ 1 / 2 := fun lam ↦ by
      have hp1 : (1 : ℝ) ≤ (p lam : ℝ) := by exact_mod_cast hp_pos lam
      calc (Δ lam : ℝ) = 1 * (Δ lam : ℝ) := (one_mul _).symm
        _ ≤ (p lam : ℝ) * (Δ lam : ℝ) := mul_le_mul_of_nonneg_right hp1 (NNReal.coe_nonneg _)
        _ ≤ 1 / 2 := hΔ_half lam
    exact corollary1_not_qfss_of_inv_poly_delta
      (fun lam ↦ lam) (fun lam ↦ lam) p k hk 1 oneQubitLayerArch
      ⟨1, fun lam hlam ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one hlam⟩
      (fun _ _ ↦ le_rfl) hp_pos Δ hΔ_le hΔ ℓ hsec

end Lemma3AndCorollary2

end Papers.arxiv_2501_18928
