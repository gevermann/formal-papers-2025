module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hang Liu, Yuan-Hong Tao, jing-Run Lan,
   Shao-Ming Fei, "Quantum Algorithms for Matrix Operations Based on Unitary Transformations and
   Ancillary State Measurements", arXiv:2501.15137, https://arxiv.org/abs/2501.15137. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15137.CircuitCompiler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum Algorithm for Matrix Trace Calculation (Section 3.1)

Formalization of Section 3.1 ("Matrix Trace Calculation", `main.tex:465-584`) of Yu-Hang Liu,
Yuan-Hong Tao, Jing-Run Lan, and Shao-Ming Fei, *Quantum Algorithms for Matrix Operations Based on
Unitary Transformations and Ancillary State Measurements* (`arXiv:2501.15137`).

Given a `2^n × 2^n` complex matrix `S` encoded as `|Φ₀⟩ = ∑_{i,k} a_{ik} |i⟩_R |k⟩_C`, Steps 1–6
apply four unitary transformations `W^{(1)}_{RCA}`, `W^{(2)}_{A B₁}`, `W^{(3)}_{RCA} = H^{⊗ 3n}`,
and `W^{(4)}_{RCA B₁ B₂}`, and measure the auxiliary qubit `B₂` in `|1⟩_{B₂}`.
The measurement succeeds with exact probability `‖Tr(S)‖^2 / 2^{3 n}`, and whenever `Tr(S) ≠ 0`
yields the post-measurement state `(Tr(S) / ‖Tr(S)‖) • |0^n⟩_R |0^n⟩_C |0^n⟩_A |1⟩_{B₁}`.
We also compile Steps 2–5 to an explicit `{H, NOT, CNOT, Toffoli}` circuit of length
`≤ 37 * n + 6` (`O(n)`).

## Main definitions

* `TracePrimary`, `TraceFull`: primary `(R, C, A, B₁)` and full `(R, C, A, B₁, B₂)` register types.
* `traceW1Bit`, `traceW1BitPair`, `traceW1`, `traceW2`, `traceW3`, `traceW4`: exact unitary
  operators of Steps 2–5.
* `tracePhi0`–`tracePhi4`: intermediate quantum states `|Φ₀⟩`–`|Φ₄⟩` of Steps 1–5.
* `traceCodes`: explicit `{H, NOT, CNOT, Toffoli}` circuit compiling Steps 2–5.

## Main results

* `tracePhi3_apply_target`: exact amplitude `2^{-3n/2} · Tr(S)` on `|0^n, 0^n, 0^n, 1⟩`.
* `trace_measureProb`, `trace_measure_map_snd`: exact measurement probability
  `‖Tr(S)‖^2 / 2^{3 n}` on `|1⟩_{B₂}`.
* `trace_postMeasure`, `norm_trace_postMeasure`: exact post-measurement state when `Tr(S) ≠ 0`.
* `trace_circuit_complexity`, `trace_circuit_correct`: `≤ 37 * n + 6` elementary gates (`O(n)`)
  and exact equivalence with `tracePhi4` on the `|1⟩_{B₂}` measurement slice.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Matrix Finset

/-! ### Section 3.1: Unitary evolution and measurement (Steps 1–6) -/

/-- Primary register basis `(R, C) × (A, B₁)` for the trace calculation algorithm. -/
abbrev TracePrimary (n : ℕ) := (BitString n × BitString n) × (BitString n × Bool)

/-- Full register basis `((R, C) × (A, B₁)) × B₂` after introducing `B₂`. -/
abbrev TraceFull (n : ℕ) := TracePrimary n × Bool

/-- Step 1 initial state `|Φ₀⟩ = ∑_{i,k} a_{ik} |i⟩_R |k⟩_C` (`main.tex:477`). -/
noncomputable def tracePhi0 {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    EuclideanSpace ℂ (BitString n × BitString n) :=
  encodeMatrix S

/-- Single-bit comparison unitary `W_j^{(m)} = P_j^{(m)} ⊗ σ^{(x)}_{A^{(j)}} + (I - P_j^{(m)}) ⊗ I`
(`main.tex:486`): flips qubit `A^{(j)}` iff both `R^{(j)} = m` and `C^{(j)} = m`. -/
noncomputable def traceW1Bit (n : ℕ) (j : Fin n) (m : Bool) :
    Matrix.unitaryGroup ((BitString n × BitString n) × BitString n) ℂ :=
  unitaryOfInvol
    (fun s ↦ (s.1, Function.update s.2 j (if s.1.1 j = m ∧ s.1.2 j = m then !s.2 j else s.2 j)))
    (fun ⟨⟨r, c⟩, a⟩ ↦ by
      refine Prod.ext rfl ?_
      funext i
      by_cases hij : i = j
      · subst hij
        by_cases h : r i = m ∧ c i = m <;> simp [h]
      · simp [hij])

/-- Action of `traceW1Bit n j m` on state amplitudes. -/
theorem unitaryEquiv_traceW1Bit_apply {n : ℕ} (j : Fin n) (m : Bool)
    (ψ : EuclideanSpace ℂ ((BitString n × BitString n) × BitString n))
    (r c a : BitString n) :
    (unitaryEquiv (traceW1Bit n j m) ψ).ofLp ((r, c), a) =
      ψ.ofLp ((r, c), Function.update a j (if r j = m ∧ c j = m then !a j else a j)) :=
  unitaryEquiv_unitaryOfInvol_apply _ _ ψ ((r, c), a)

/-- Combined `j`-th bit equality-marking unitary `W_j^{(0)} W_j^{(1)}`. -/
noncomputable def traceW1BitPair (n : ℕ) (j : Fin n) :
    Matrix.unitaryGroup ((BitString n × BitString n) × BitString n) ℂ :=
  traceW1Bit n j false * traceW1Bit n j true

/-- Action of `W_j^{(0)} W_j^{(1)}`: flips `A^{(j)}` iff `R^{(j)} = C^{(j)}`. -/
theorem unitaryEquiv_traceW1BitPair_apply {n : ℕ} (j : Fin n)
    (ψ : EuclideanSpace ℂ ((BitString n × BitString n) × BitString n))
    (r c a : BitString n) :
    (unitaryEquiv (traceW1BitPair n j) ψ).ofLp ((r, c), a) =
      ψ.ofLp ((r, c), Function.update a j (if r j = c j then !a j else a j)) := by
  rw [traceW1BitPair, unitaryEquiv_mul, unitaryEquiv_traceW1Bit_apply,
    unitaryEquiv_traceW1Bit_apply]
  refine congrArg ψ.ofLp (Prod.ext rfl ?_)
  funext i
  by_cases hij : i = j
  · subst hij
    cases hr : r i <;> cases hc : c i <;> cases ha : a i <;> simp
  · simp [hij]

/-- Step 2 unitary `W^{(1)}_{RCA} = ∏_{j=0}^{n-1} W_j^{(0)} W_j^{(1)}` (`main.tex:492`). -/
noncomputable def traceW1 (n : ℕ) :
    Matrix.unitaryGroup ((BitString n × BitString n) × BitString n) ℂ :=
  ((List.finRange n).map fun j ↦ traceW1BitPair n j).prod

private lemma unitaryEquiv_traceW1_list {n : ℕ} (L : List (Fin n)) (hnd : L.Nodup)
    (ψ : EuclideanSpace ℂ ((BitString n × BitString n) × BitString n))
    (r c a : BitString n) :
    (unitaryEquiv (L.map fun j ↦ traceW1BitPair n j).prod ψ).ofLp ((r, c), a) =
      ψ.ofLp ((r, c), fun i ↦ if i ∈ L ∧ r i = c i then !a i else a i) := by
  induction L generalizing ψ a with
  | nil =>
    simp [unitaryEquiv_one]
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, unitaryEquiv_mul, unitaryEquiv_traceW1BitPair_apply,
      ih hnd.2]
    refine congrArg ψ.ofLp (Prod.ext rfl ?_)
    funext i
    by_cases hij : i = j
    · subst hij
      have hnot : i ∉ js := hnd.1
      by_cases heq : r i = c i <;> simp [hnot, heq]
    · by_cases hm : i ∈ js <;> by_cases heq : r i = c i <;> simp [hij, hm, heq]

/-- Action of `W^{(1)}_{RCA}`: flips every qubit `A^{(j)}` where `R^{(j)} = C^{(j)}`. -/
theorem unitaryEquiv_traceW1_apply {n : ℕ}
    (ψ : EuclideanSpace ℂ ((BitString n × BitString n) × BitString n))
    (r c a : BitString n) :
    (unitaryEquiv (traceW1 n) ψ).ofLp ((r, c), a) =
      ψ.ofLp ((r, c), fun j ↦ if r j = c j then !a j else a j) := by
  rw [traceW1, unitaryEquiv_traceW1_list (List.finRange n) (List.nodup_finRange n)]
  refine congrArg ψ.ofLp (Prod.ext rfl ?_)
  funext j
  simp [List.mem_finRange]

/-- Step 2 state `|Φ₁⟩ = W^{(1)}_{RCA} (|Φ₀⟩ ⊗ |0^n⟩_A)` (`main.tex:494-496`). -/
noncomputable def tracePhi1 {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    EuclideanSpace ℂ ((BitString n × BitString n) × BitString n) :=
  unitaryEquiv (traceW1 n) (prodState (tracePhi0 S) (ket (allZeros n)))

private lemma tracePhi1_apply {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (r c a : BitString n) :
    (tracePhi1 S).ofLp ((r, c), a) =
      if a = fun j ↦ decide (r j = c j) then
        S (BitString.equivFin n r) (BitString.equivFin n c)
      else 0 := by
  rw [tracePhi1, unitaryEquiv_traceW1_apply, prodState_apply, tracePhi0, encodeMatrix_apply,
    ket_apply]
  have heq : (fun j ↦ if r j = c j then !a j else a j) = allZeros n ↔
      a = fun j ↦ decide (r j = c j) := by
    constructor
    · intro h
      funext j
      have hj := congrFun h j
      rw [allZeros_apply] at hj
      by_cases hrc : r j = c j <;> cases ha : a j <;> simp_all
    · intro h
      funext j
      rw [h, allZeros_apply]
      by_cases hrc : r j = c j <;> simp [hrc]
  simp only [heq]
  by_cases h : a = fun j ↦ decide (r j = c j) <;> simp [h]

/-- Step 3 unitary `W^{(2)}_{A B₁} = |2^n - 1⟩⟨2^n - 1|_A ⊗ σ^{(x)}_{B₁} + (I - P_A) ⊗ I`
(`main.tex:517`). -/
noncomputable def traceW2 (n : ℕ) : Matrix.unitaryGroup (TracePrimary n) ℂ :=
  kronUnitary 1 (projCtrlNot fun a : BitString n ↦ a = allOnes n)

/-- Step 3 state `|Φ₂⟩ = W^{(2)}_{A B₁} (|Φ₁⟩ ⊗ |0⟩_{B₁})` (`main.tex:521-524`). -/
noncomputable def tracePhi2 {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    EuclideanSpace ℂ (TracePrimary n) :=
  unitaryEquiv (traceW2 n)
    (stateEquiv (Equiv.prodAssoc (BitString n × BitString n) (BitString n) Bool)
      (prodState (tracePhi1 S) (ket false)))

private lemma tracePhi2_apply_true {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (r c a : BitString n) :
    (tracePhi2 S).ofLp ((r, c), (a, true)) =
      if r = c ∧ a = allOnes n then
        S (BitString.equivFin n r) (BitString.equivFin n r)
      else 0 := by
  rw [tracePhi2, traceW2, unitaryEquiv_oneKron_apply]
  have hp := unitaryEquiv_projCtrlNot_apply (fun x : BitString n ↦ x = allOnes n)
    (WithLp.toLp 2 fun x : BitString n × Bool ↦
      (stateEquiv (Equiv.prodAssoc (BitString n × BitString n) (BitString n) Bool)
        (prodState (tracePhi1 S) (ket false))).ofLp ((r, c), x))
    a true
  rw [show ((projCtrlNot fun x : BitString n ↦ x = allOnes n : Matrix _ _ ℂ) *ᵥ
        fun k' ↦ (stateEquiv (Equiv.prodAssoc (BitString n × BitString n) (BitString n) Bool)
          (prodState (tracePhi1 S) (ket false))).ofLp ((r, c), k')) (a, true) =
      (unitaryEquiv (projCtrlNot fun x : BitString n ↦ x = allOnes n)
        (WithLp.toLp 2 fun x : BitString n × Bool ↦
          (stateEquiv (Equiv.prodAssoc (BitString n × BitString n) (BitString n) Bool)
            (prodState (tracePhi1 S) (ket false))).ofLp ((r, c), x))).ofLp (a, true) from rfl, hp]
  simp only [stateEquiv_apply, Equiv.prodAssoc_symm_apply, prodState_apply, ket_apply,
    tracePhi1_apply]
  by_cases ha : a = allOnes n
  · subst ha
    have hrc : (allOnes n = fun j ↦ decide (r j = c j)) ↔ r = c := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j
        simp only [allOnes_apply] at hj
        exact of_decide_eq_true hj.symm
      · rintro rfl
        funext j
        simp
    simp only [hrc]
    by_cases heq : r = c
    · subst heq; simp
    · simp [heq]
  · simp [ha]

/-- Equivalence packing `(R, C, A, B₁)` into `BitString (3 * n) × Bool` for Step 4 `H^{⊗ 3n}`. -/
def traceHadamardEquiv (n : ℕ) : TracePrimary n ≃ BitString (3 * n) × Bool where
  toFun p :=
    (fun q ↦
      if h1 : q.val < n then p.1.1 ⟨q.val, h1⟩
      else if h2 : q.val < 2 * n then p.1.2 ⟨q.val - n, by omega⟩
      else p.2.1 ⟨q.val - 2 * n, by have hq := q.isLt; omega⟩,
     p.2.2)
  invFun x :=
    ((fun i ↦ x.1 ⟨i.val, by omega⟩, fun i ↦ x.1 ⟨n + i.val, by omega⟩),
     (fun i ↦ x.1 ⟨2 * n + i.val, by omega⟩, x.2))
  left_inv p := by
    rcases p with ⟨⟨r, c⟩, ⟨a, b₁⟩⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
    · funext i; exact dite_eq_left i.isLt
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by
    rcases x with ⟨bs, b₁⟩
    refine Prod.ext ?_ rfl
    funext q; dsimp only
    by_cases h1 : q.val < n
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]; by_cases h2 : q.val < 2 * n
      · rw [dite_eq_left h2]; congr 1; apply Fin.ext; dsimp; omega
      · rw [dite_eq_right h2]; congr 1; apply Fin.ext; dsimp; omega

/-- Step 4 unitary `W^{(3)}_{RCA} = H^{⊗ 3n}` acting on `(R, C, A)` (`main.tex:533`). -/
noncomputable def traceW3 (n : ℕ) : Matrix.unitaryGroup (TracePrimary n) ℂ :=
  reindexUnitary (traceHadamardEquiv n) (kronUnitary (hadamardTensorUnitary (3 * n)) 1)

/-- Step 4 state `|Φ₃⟩ = W^{(3)}_{RCA} |Φ₂⟩` (`main.tex:535-538`). -/
noncomputable def tracePhi3 {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    EuclideanSpace ℂ (TracePrimary n) :=
  unitaryEquiv (traceW3 n) (tracePhi2 S)

/-- Exact `|0^n⟩_R |0^n⟩_C |0^n⟩_A |1⟩_{B₁}` amplitude of `|Φ₃⟩`: `2^{-3n/2} · Tr(S)`
(`main.tex:536-537`). -/
theorem tracePhi3_apply_target {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (tracePhi3 S).ofLp ((allZeros n, allZeros n), (allZeros n, true)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) * S.trace := by
  rw [tracePhi3, traceW3, unitaryEquiv_reindexUnitary_apply]
  have ht : traceHadamardEquiv n ((allZeros n, allZeros n), (allZeros n, true)) =
      (allZeros (3 * n), true) := by
    refine Prod.ext ?_ rfl
    funext q
    simp only [traceHadamardEquiv, Equiv.coe_fn_mk, allZeros_apply]
    split_ifs <;> rfl
  rw [ht, unitaryEquiv_hadamardTensor_kronOne_apply_allZeros]
  congr 1
  have hsum :
      (∑ x : BitString (3 * n),
        (stateEquiv (traceHadamardEquiv n) (tracePhi2 S)).ofLp (x, true)) =
      ∑ r : BitString n, ∑ c : BitString n, ∑ a : BitString n,
        (tracePhi2 S).ofLp ((r, c), (a, true)) := by
    let e : (BitString n × BitString n) × BitString n ≃ BitString (3 * n) :=
      { toFun := fun p ↦ (traceHadamardEquiv n (p.1, (p.2, true))).1
        invFun := fun x ↦ let y := (traceHadamardEquiv n).symm (x, true); (y.1, y.2.1)
        left_inv := fun ⟨⟨r, c⟩, a⟩ ↦ by
          have h := (traceHadamardEquiv n).left_inv ((r, c), (a, true))
          have h1 : ((traceHadamardEquiv n).symm (traceHadamardEquiv n ((r, c), (a, true)))).1 =
              (r, c) := congrArg Prod.fst h
          have h2 : ((traceHadamardEquiv n).symm (traceHadamardEquiv n ((r, c), (a, true)))).2.1 =
              a := congrArg (fun z : TracePrimary n ↦ z.2.1) h
          exact Prod.ext h1 h2
        right_inv := fun x ↦ congrArg Prod.fst ((traceHadamardEquiv n).right_inv (x, true)) }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun a _ ↦ ?_
    rw [stateEquiv_apply]
    have hinv : (traceHadamardEquiv n).symm (e ((r, c), a), true) = ((r, c), (a, true)) :=
      (traceHadamardEquiv n).left_inv ((r, c), (a, true))
    rw [hinv]
  rw [hsum]
  simp_rw [tracePhi2_apply_true]
  have hcollapse :
      (∑ r : BitString n, ∑ c : BitString n, ∑ a : BitString n,
        if r = c ∧ a = allOnes n then S (BitString.equivFin n r) (BitString.equivFin n r) else 0) =
      ∑ r : BitString n, S (BitString.equivFin n r) (BitString.equivFin n r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single (allOnes n)]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · intro c _ hc
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hc.symm]
    · simp
  rw [hcollapse, Matrix.trace]
  simp_rw [Matrix.diag_apply]
  exact (BitString.equivFin n).sum_comp fun i ↦ S i i

/-- Step 5 unitary `W^{(4)}_{RCA B₁ B₂} = P_{RCAB₁} ⊗ σ^{(x)}_{B₂} + (I - P) ⊗ I`
(`main.tex:553`), flipping `B₂` iff `(R, C, A, B₁) = (|0^n⟩, |0^n⟩, |0^n⟩, |1⟩)`. -/
noncomputable def traceW4 (n : ℕ) : Matrix.unitaryGroup (TraceFull n) ℂ :=
  projCtrlNot fun p : TracePrimary n ↦ p = ((allZeros n, allZeros n), (allZeros n, true))

/-- Step 5 state `|Φ₄⟩ = W^{(4)}_{RCA B₁ B₂} (|Φ₃⟩ ⊗ |0⟩_{B₂})` (`main.tex:558-562`). -/
noncomputable def tracePhi4 {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    EuclideanSpace ℂ (TraceFull n) :=
  unitaryEquiv (traceW4 n) (prodState (tracePhi3 S) (ket false))

/-- `|Φ₄⟩` has unit norm whenever `S` is normalized. -/
theorem norm_tracePhi4 {n : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hS : IsNormalizedMatrix S) :
    ‖tracePhi4 S‖ = 1 := by
  simp only [tracePhi4, tracePhi3, tracePhi2, tracePhi1, tracePhi0, LinearIsometryEquiv.norm_map,
    norm_prodState, norm_ket, mul_one, norm_encodeMatrix_eq_one hS]

/-- Exact unnormalized conditional state of `(R, C, A, B₁)` on observing `|1⟩_{B₂}`
(`main.tex:560-561`): `(2^{-3n/2} · Tr(S)) • |0^n⟩_R |0^n⟩_C |0^n⟩_A |1⟩_{B₁}`. -/
theorem trace_condState {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ancillaCondState true (tracePhi4 S) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) * S.trace) •
        ket ((allZeros n, allZeros n), (allZeros n, true)) := by
  ext p
  rw [ancillaCondState_apply, tracePhi4, traceW4, unitaryEquiv_projCtrlNot_apply, prodState_apply,
    ket_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hp : p = ((allZeros n, allZeros n), (allZeros n, true))
  · subst hp
    simp [tracePhi3_apply_target]
  · simp [hp]

/-- **Step 6 measurement probability (Section 3.1, `main.tex:579`)**: measuring `B₂` in `|1⟩_{B₂}`
succeeds with exact probability `‖Tr(S)‖^2 / 2^{3 n}`, holding for every `n` and every `2^n × 2^n`
matrix `S`. -/
theorem trace_measureProb {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ancillaMeasureProb true (tracePhi4 S) = ‖S.trace‖ ^ 2 / (2 : ℝ) ^ (3 * n) := by
  rw [ancillaMeasureProb_eq_norm_sq, trace_condState S, norm_smul, norm_ket, mul_one, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, inv_pow,
    show 3 * n * 2 = 2 * (3 * n) by ring, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    div_eq_inv_mul]

/-- Marginal measurement distribution via `Cslib.Quantum.measure`: observing `|1⟩_{B₂}` has exact
`PMF` weight `ENNReal.ofReal (‖Tr(S)‖^2 / 2^{3 n})`. -/
theorem trace_measure_map_snd {n : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hS : IsNormalizedMatrix S) :
    (Cslib.Quantum.measure (tracePhi4 S) (norm_tracePhi4 hS)).map Prod.snd true =
      ENNReal.ofReal (‖S.trace‖ ^ 2 / (2 : ℝ) ^ (3 * n)) := by
  rw [measure_map_snd_apply, trace_measureProb S]

/-- **Step 6 post-measurement state (Section 3.1, `main.tex:575-577`)**: whenever `Tr(S) ≠ 0`,
measuring `B₂` in `|1⟩_{B₂}` collapses `(R, C, A, B₁)` to
`(Tr(S) / |Tr(S)|) • |0^n⟩_R |0^n⟩_C |0^n⟩_A |1⟩_{B₁}`. -/
theorem trace_postMeasure {n : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (htr : S.trace ≠ 0) :
    ancillaPostMeasure true (tracePhi4 S) =
      (S.trace / (‖S.trace‖ : ℂ)) • ket ((allZeros n, allZeros n), (allZeros n, true)) := by
  rw [ancillaPostMeasure_eq, trace_condState S]
  set c : ℝ := ((Real.sqrt 2)⁻¹) ^ (3 * n)
  have hc_pos : 0 < c := by positivity
  have hnorm : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) * S.trace) •
      ket ((allZeros n, allZeros n), (allZeros n, true))‖ = c * ‖S.trace‖ := by
    rw [norm_smul, norm_ket, mul_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm, smul_smul]
  congr 1
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 * n) = (c : ℂ) := by
    simp [c]
  rw [hpow, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv, div_eq_mul_inv]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have htr_ne : (‖S.trace‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr htr)
  field_simp [hc_ne, htr_ne]

/-- Whenever `Tr(S) ≠ 0`, the Step 6 post-measurement state `|Φ₅⟩` has unit norm. -/
theorem norm_trace_postMeasure {n : ℕ} {S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (htr : S.trace ≠ 0) :
    ‖ancillaPostMeasure true (tracePhi4 S)‖ = 1 := by
  rw [trace_postMeasure htr, norm_smul, norm_ket, mul_one, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr htr)]

/-! ### Explicit `O(n)` elementary `{H, NOT, CNOT, Toffoli}` circuit for Section 3.1 -/

/-- Total qubit count for the elementary trace circuit:
`R` (`n`), `C` (`n`), `A` (`n`), `B₁` (`1`), `B₂` (`1`), and `3 * n` clean scratch ancillas. -/
abbrev traceWidth (n : ℕ) : ℕ := 6 * n + 2

/-- Clean scratch ancilla wires `[3 * n + 2, 6 * n + 2)`. -/
def traceScratchWires (n : ℕ) : List ℕ :=
  (List.range (3 * n)).map fun j ↦ 3 * n + 2 + j

/-- Step 2 bitwise equality-check circuit `W^{(1)}_{RCA} = ∏_j W_j^{(0)} W_j^{(1)}` (`6 * n`
elementary `{NOT, Toffoli}` gates, `0` scratch ancillas). -/
def traceStep2Codes (n : ℕ) : List GateCode :=
  (List.range n).flatMap fun j ↦
    mcxCodes [(j, false), (n + j, false)] (2 * n + j) [] ++
    mcxCodes [(j, true), (n + j, true)] (2 * n + j) []

/-- Step 3 circuit `W^{(2)}_{A B₁}` flipping `B₁` iff `A = |1^n⟩`. -/
def traceStep3Codes (n : ℕ) : List GateCode :=
  mcxCodes (regCtrlList (2 * n) (allOnes n)) (3 * n) (traceScratchWires n)

/-- Classical pre-Hadamard segment (Steps 2–3). -/
def tracePreHadCodes (n : ℕ) : List GateCode :=
  traceStep2Codes n ++ traceStep3Codes n

/-- Step 5 post-Hadamard circuit `W^{(4)}_{RCA B₁ B₂}` flipping `B₂` iff
`(R, C, A, B₁) = (|0^n⟩, |0^n⟩, |0^n⟩, |1⟩)`. -/
def traceStep5Codes (n : ℕ) : List GateCode :=
  mcxCodes (regCtrlList 0 (allZeros (3 * n)) ++ [(3 * n, true)]) (3 * n + 1) (traceScratchWires n)

/-- Full elementary `{H, NOT, CNOT, Toffoli}` circuit for Section 3.1 (Steps 2–5). -/
def traceCodes (n : ℕ) : List GateCode :=
  tracePreHadCodes n ++ hadamardCodes 0 (3 * n) ++ traceStep5Codes n

private lemma length_traceStep2Codes_le (n : ℕ) : (traceStep2Codes n).length ≤ 18 * n := by
  have h1 : ∀ j : ℕ,
      (mcxCodes [(j, false), (n + j, false)] (2 * n + j) [] ++
        mcxCodes [(j, true), (n + j, true)] (2 * n + j) []).length ≤ 18 := fun j ↦ by
    rw [List.length_append]
    have ha := length_mcxCodes_le [(j, false), (n + j, false)] (2 * n + j) []
    have hb := length_mcxCodes_le [(j, true), (n + j, true)] (2 * n + j) []
    simp only [List.length_cons, List.length_nil] at ha hb
    omega
  rw [traceStep2Codes, List.length_flatMap]
  have hsum : ((List.range n).map fun j ↦
      (mcxCodes [(j, false), (n + j, false)] (2 * n + j) [] ++
        mcxCodes [(j, true), (n + j, true)] (2 * n + j) []).length).sum ≤
      ((List.range n).map fun _ ↦ 18).sum :=
    List.sum_le_sum fun j _ ↦ h1 j
  simpa [List.map_const', List.sum_replicate, mul_comm] using hsum

/-- Explicit linear gate-count bound `(traceCodes n).length ≤ 37 * n + 6` (`O(n)`). -/
theorem traceCodes_length_le (n : ℕ) : (traceCodes n).length ≤ 37 * n + 6 := by
  simp only [traceCodes, tracePreHadCodes, traceStep3Codes, traceStep5Codes, List.length_append,
    length_hadamardCodes]
  have h2 := length_traceStep2Codes_le n
  have h3 := length_mcxCodes_le (regCtrlList (2 * n) (allOnes n)) (3 * n) (traceScratchWires n)
  have h5 := length_mcxCodes_le (regCtrlList 0 (allZeros (3 * n)) ++ [(3 * n, true)])
    (3 * n + 1) (traceScratchWires n)
  simp only [List.length_append, length_regCtrlList, List.length_cons, List.length_nil] at h3 h5
  omega

private lemma nodup_map_add_tr (o len : ℕ) : ((List.range len).map fun j ↦ o + j).Nodup :=
  List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range

private lemma mem_map_range_iff_tr {o len w : ℕ} :
    w ∈ (List.range len).map (fun j ↦ o + j) ↔ o ≤ w ∧ w < o + len := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨w - o, by omega, by omega⟩

/-- Classicality and well-formedness of `traceStep2Codes n`. -/
theorem isClassical_traceStep2Codes (n : ℕ) :
    IsClassical (traceWidth n) (traceStep2Codes n) := by
  refine IsClassical.flatMap fun j hj ↦ ?_
  have hjlt := List.mem_range.mp hj
  rw [IsClassical.append]
  constructor <;>
  · refine isClassical_mcxCodes _ _ _ (by simp) ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.append_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
      omega
    · intro w hw
      simp only [List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      dsimp only [traceWidth] at hw ⊢; omega

/-- Classicality and well-formedness of `traceStep3Codes n`. -/
theorem isClassical_traceStep3Codes (n : ℕ) :
    IsClassical (traceWidth n) (traceStep3Codes n) := by
  have hsc_len : (traceScratchWires n).length = 3 * n := by simp [traceScratchWires]
  refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]; omega) ?_ ?_
  · rw [map_fst_regCtrlList, List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, nodup_map_add_tr (2 * n) n, nodup_map_add_tr (3 * n + 2) (3 * n), ?_⟩
    · simp only [List.mem_append, traceScratchWires, mem_map_range_iff_tr]; omega
    · intro a ha b hb
      simp only [traceScratchWires, mem_map_range_iff_tr] at ha hb; omega
  · intro w hw
    simp only [map_fst_regCtrlList, traceScratchWires, List.mem_append, List.mem_cons,
      mem_map_range_iff_tr] at hw
    dsimp only [traceWidth]; omega

/-- Classicality and well-formedness of `tracePreHadCodes n`. -/
theorem isClassical_tracePreHadCodes (n : ℕ) :
    IsClassical (traceWidth n) (tracePreHadCodes n) :=
  (IsClassical.append).mpr ⟨isClassical_traceStep2Codes n, isClassical_traceStep3Codes n⟩

/-- Classicality and well-formedness of `traceStep5Codes n`. -/
theorem isClassical_traceStep5Codes (n : ℕ) :
    IsClassical (traceWidth n) (traceStep5Codes n) := by
  have hsc_len : (traceScratchWires n).length = 3 * n := by simp [traceScratchWires]
  refine isClassical_mcxCodes _ _ _ (by simp [hsc_len]) ?_ ?_
  · rw [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil, List.cons_append,
      List.nodup_cons, List.nodup_append, List.nodup_append]
    refine ⟨?_, ⟨nodup_map_add_tr 0 (3 * n), by simp, ?_⟩,
      nodup_map_add_tr (3 * n + 2) (3 * n), ?_⟩
    · simp only [List.mem_append, List.mem_singleton, traceScratchWires, mem_map_range_iff_tr]
      omega
    · intro a ha b hb; simp only [List.mem_singleton, mem_map_range_iff_tr] at ha hb; omega
    · intro a ha b hb
      simp only [List.mem_append, List.mem_singleton, traceScratchWires,
        mem_map_range_iff_tr] at ha hb
      omega
  · intro w hw
    simp only [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil,
      traceScratchWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      mem_map_range_iff_tr] at hw
    dsimp only [traceWidth]; omega

/-- Every gate code in `traceCodes n` is well formed on `traceWidth n` qubits. -/
theorem traceCodes_wellFormed (n : ℕ) :
    ∀ g ∈ traceCodes n, g.WellFormed (traceWidth n) := by
  intro g hg
  rcases List.mem_append.mp hg with h12 | h5
  · rcases List.mem_append.mp h12 with hpre | hhad
    · exact (isClassical_tracePreHadCodes n g hpre).2
    · exact wellFormed_hadamardCodes (W := traceWidth n) (by dsimp only [traceWidth]; omega) g hhad
  · exact (isClassical_traceStep5Codes n g h5).2

/-- The compiled quantum circuit `Circuit.ofCodes (traceWidth n) (traceCodes n)` uses exclusively
gates from `elementaryGateSet` and has `≤ 37 * n + 6` gates (`O(n)`). -/
theorem trace_circuit_complexity (n : ℕ) :
    (Circuit.ofCodes (traceWidth n) (traceCodes n)).IsOver elementaryGateSet ∧
    (Circuit.ofCodes (traceWidth n) (traceCodes n)).length ≤ 37 * n + 6 :=
  ⟨isOver_ofCodes _ _, (length_ofCodes_le _ _).trans (traceCodes_length_le n)⟩

/-- Wire-layout equivalence packing `TraceFull n × BitString (3 * n)` onto
`BitString (traceWidth n)`. -/
def traceWireEquiv (n : ℕ) :
    (TraceFull n × BitString (3 * n)) ≃ BitString (traceWidth n) where
  toFun s q :=
    if h1 : q.val < n then s.1.1.1.1 ⟨q.val, h1⟩
    else if h2 : q.val < 2 * n then s.1.1.1.2 ⟨q.val - n, by omega⟩
    else if h3 : q.val < 3 * n then s.1.1.2.1 ⟨q.val - 2 * n, by omega⟩
    else if h4 : q.val = 3 * n then s.1.1.2.2
    else if h5 : q.val = 3 * n + 1 then s.1.2
    else s.2 ⟨q.val - (3 * n + 2), by have hq : q.val < 6 * n + 2 := q.isLt; omega⟩
  invFun x :=
    ((((fun i ↦ x ⟨i.val, by dsimp only [traceWidth]; omega⟩,
        fun i ↦ x ⟨n + i.val, by dsimp only [traceWidth]; omega⟩),
       (fun i ↦ x ⟨2 * n + i.val, by dsimp only [traceWidth]; omega⟩,
        x ⟨3 * n, by dsimp only [traceWidth]; omega⟩)),
      x ⟨3 * n + 1, by dsimp only [traceWidth]; omega⟩),
     fun i ↦ x ⟨3 * n + 2 + i.val, by dsimp only [traceWidth]; omega⟩)
  left_inv s := by
    rcases s with ⟨⟨⟨⟨r, c⟩, ⟨a, b₁⟩⟩, b₂⟩, sc⟩
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) ?_) ?_
    · funext i; exact dite_eq_left i.isLt
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
    · dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left rfl]
    · dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_left rfl]
    · funext i; have := i.isLt; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by
    funext q; dsimp only
    by_cases h1 : q.val < n
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]; by_cases h2 : q.val < 2 * n
      · rw [dite_eq_left h2]; congr 1; apply Fin.ext; dsimp; omega
      · rw [dite_eq_right h2]; by_cases h3 : q.val < 3 * n
        · rw [dite_eq_left h3]; congr 1; apply Fin.ext; dsimp; omega
        · rw [dite_eq_right h3]; by_cases h4 : q.val = 3 * n
          · rw [dite_eq_left h4]; congr 1; apply Fin.ext; dsimp; omega
          · rw [dite_eq_right h4]; by_cases h5 : q.val = 3 * n + 1
            · rw [dite_eq_left h5]; congr 1; apply Fin.ext; dsimp; omega
            · rw [dite_eq_right h5]; congr 1; apply Fin.ext; dsimp; omega

/-- Initial flat qubit state for the elementary trace circuit:
`|Φ₀⟩_{RC} ⊗ |0^n⟩_A ⊗ |0⟩_{B₁} ⊗ |0⟩_{B₂} ⊗ |0^{3n}⟩_{scratch}`. -/
noncomputable def traceCircuitInit {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Qubits (traceWidth n) :=
  stateEquiv (traceWireEquiv n)
    (prodState (prodState (prodState (tracePhi0 S) (ket (allZeros n, false))) (ket false))
      (ket (allZeros (3 * n))))

private lemma readBit_classicalRun_traceStep2Codes_prefix (n k : ℕ) (hk : k ≤ n)
    (x : BitString (traceWidth n)) (q : ℕ) :
    readBit (classicalRun
      ((List.range k).flatMap fun j ↦
        mcxCodes [(j, false), (n + j, false)] (2 * n + j) [] ++
        mcxCodes [(j, true), (n + j, true)] (2 * n + j) []) x) q =
      if 2 * n ≤ q ∧ q < 2 * n + k then
        readBit x q ^^ (readBit x (q - 2 * n) == readBit x (q - n))
      else readBit x q := by
  induction k generalizing x q with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, classicalRun_nil]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append,
      classicalRun_append]
    set y := classicalRun ((List.range k).flatMap fun j ↦
      mcxCodes [(j, false), (n + j, false)] (2 * n + j) [] ++
      mcxCodes [(j, true), (n + j, true)] (2 * n + j) []) x
    have hy : ∀ w, readBit y w =
        if 2 * n ≤ w ∧ w < 2 * n + k then
          readBit x w ^^ (readBit x (w - 2 * n) == readBit x (w - n))
        else readBit x w := fun w ↦ ih (by omega) x w
    have hmcx : ∀ (z : BitString (traceWidth n)) (b : Bool) (w : ℕ),
        readBit (classicalRun (mcxCodes [(k, b), (n + k, b)] (2 * n + k) []) z) w =
          if w = 2 * n + k then
            readBit z (2 * n + k) ^^ ((readBit z k == b) && (readBit z (n + k) == b))
          else readBit z w := fun z b w ↦ by
      have h := readBit_classicalRun_mcxCodes (W := traceWidth n)
        [(k, b), (n + k, b)] (2 * n + k) [] (by simp)
        (by simp only [List.map_cons, List.map_nil, List.append_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
            omega)
        (fun u hu ↦ by
          simp only [List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hu; dsimp only [traceWidth] at hu ⊢; omega)
        z (fun _ ha ↦ (List.not_mem_nil ha).elim) w
      simpa [List.all_cons, List.all_nil, Bool.and_true] using h
    set y1 := classicalRun (mcxCodes [(k, false), (n + k, false)] (2 * n + k) []) y
    rw [hmcx y1 true q]
    by_cases hqk : q = 2 * n + k
    · subst hqk
      have h1 : readBit y1 k = readBit x k := by
        rw [hmcx y false k, ite_eq_right_iff.mpr (by omega), hy k, ite_eq_right_iff.mpr (by omega)]
      have h2 : readBit y1 (n + k) = readBit x (n + k) := by
        rw [hmcx y false (n + k), ite_eq_right_iff.mpr (by omega), hy (n + k),
          ite_eq_right_iff.mpr (by omega)]
      have h3 : readBit y1 (2 * n + k) =
          (readBit x (2 * n + k) ^^ ((readBit x k == false) && (readBit x (n + k) == false))) := by
        have hlt1 : ¬ (2 * n ≤ 2 * n + k ∧ 2 * n + k < 2 * n + k) := by omega
        have hlt2 : ¬ (2 * n ≤ k ∧ k < 2 * n + k) := by omega
        have hlt3 : ¬ (2 * n ≤ n + k ∧ n + k < 2 * n + k) := by omega
        rw [hmcx y false (2 * n + k)]
        simp only [↓reduceIte, hy (2 * n + k), hy k, hy (n + k), hlt1, hlt2, hlt3]
      have hsub1 : 2 * n + k - 2 * n = k := by omega
      have hsub2 : 2 * n + k - n = n + k := by omega
      have hcond : 2 * n ≤ 2 * n + k ∧ 2 * n + k < 2 * n + (k + 1) := by omega
      simp only [↓reduceIte, hcond, h1, h2, h3, hsub1, hsub2]
      cases readBit x (2 * n + k) <;> cases readBit x k <;> cases readBit x (n + k) <;> rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hqk h).elim), hmcx y false q,
        ite_eq_right_iff.mpr (fun h ↦ (hqk h).elim), hy q]
      have hiff : (2 * n ≤ q ∧ q < 2 * n + k) ↔ (2 * n ≤ q ∧ q < 2 * n + (k + 1)) := by omega
      simp [hiff]

private lemma tracePreHadCodes_run (n : ℕ) (r c : BitString n) :
    classicalRun (tracePreHadCodes n)
      (traceWireEquiv n ((((r, c), (allZeros n, false)), false), allZeros (3 * n))) =
    traceWireEquiv n
      (((((r, c), (fun j ↦ decide (r j = c j), decide (r = c))), false), allZeros (3 * n))) := by
  set x0 := traceWireEquiv n ((((r, c), (allZeros n, false)), false), allZeros (3 * n))
  have hx0_r : ∀ i : Fin n, readBit x0 i.val = r i := fun i ↦ by
    rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
    exact dite_eq_left i.isLt
  have hx0_c : ∀ i : Fin n, readBit x0 (n + i.val) = c i := fun i ↦ by
    have := i.isLt
    rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
    dsimp only [x0, traceWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  have hx0_a : ∀ i : Fin n, readBit x0 (2 * n + i.val) = false := fun i ↦ by
    have := i.isLt
    rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
    dsimp only [x0, traceWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    exact allZeros_apply n _
  have hx0_b1 : readBit x0 (3 * n) = false := by
    rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
    dsimp only [x0, traceWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left rfl]
  have hx0_b2 : readBit x0 (3 * n + 1) = false := by
    rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
    dsimp only [x0, traceWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left rfl]
  have hx0_sc : ∀ a ∈ traceScratchWires n, readBit x0 a = false := fun a ha ↦ by
    simp only [traceScratchWires, mem_map_range_iff_tr] at ha
    rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
    dsimp only [x0, traceWireEquiv, Equiv.coe_fn_mk]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
    exact allZeros_apply (3 * n) _
  set x1 := classicalRun (traceStep2Codes n) x0
  have hx1 : ∀ q, readBit x1 q =
      if h : 2 * n ≤ q ∧ q < 3 * n then
        decide (r ⟨q - 2 * n, by omega⟩ = c ⟨q - 2 * n, by omega⟩)
      else readBit x0 q := fun q ↦ by
    have h := readBit_classicalRun_traceStep2Codes_prefix n n le_rfl x0 q
    rw [show 2 * n + n = 3 * n by omega] at h
    by_cases hq : 2 * n ≤ q ∧ q < 3 * n
    · rw [dite_eq_left hq]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hq).elim)] at h
      change readBit (classicalRun (traceStep2Codes n) x0) q = _
      rw [traceStep2Codes, h]
      have hsub : q = 2 * n + (q - 2 * n) := by omega
      have hsub_c : q - n = n + (q - 2 * n) := by omega
      have ha0 : readBit x0 q = false := by conv_lhs => rw [hsub]; exact hx0_a ⟨q - 2 * n, by omega⟩
      have hr0 : readBit x0 (q - 2 * n) = r ⟨q - 2 * n, by omega⟩ := hx0_r ⟨q - 2 * n, by omega⟩
      have hc0 : readBit x0 (q - n) = c ⟨q - 2 * n, by omega⟩ := by
        rw [hsub_c]; exact hx0_c ⟨q - 2 * n, by omega⟩
      rw [ha0, hr0, hc0, Bool.false_xor]
      exact (by decide : ∀ u v : Bool, (u == v) = decide (u = v)) _ _
    · rw [dite_eq_right hq]
      rw [ite_eq_right_iff.mpr (fun hp ↦ (hq hp).elim)] at h
      exact h
  set x2 := classicalRun (traceStep3Codes n) x1
  have hsc_len : (traceScratchWires n).length = 3 * n := by simp [traceScratchWires]
  have hx2 : ∀ q, readBit x2 q = if q = 3 * n then decide (r = c) else readBit x1 q := fun q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := traceWidth n)
      (regCtrlList (2 * n) (allOnes n)) (3 * n) (traceScratchWires n)
      (by simp [hsc_len]; omega)
      (by
        rw [map_fst_regCtrlList, List.cons_append, List.nodup_cons, List.nodup_append]
        refine ⟨?_, nodup_map_add_tr (2 * n) n, nodup_map_add_tr (3 * n + 2) (3 * n), ?_⟩
        · simp only [List.mem_append, traceScratchWires, mem_map_range_iff_tr]; omega
        · intro a ha b hb; simp only [traceScratchWires, mem_map_range_iff_tr] at ha hb; omega)
      (fun w hw ↦ by
        simp only [map_fst_regCtrlList, traceScratchWires, List.mem_append, List.mem_cons,
          mem_map_range_iff_tr] at hw; dsimp only [traceWidth]; omega)
      x1 (fun a ha ↦ by
        rw [hx1 a,
          dite_eq_right (by simp only [traceScratchWires, mem_map_range_iff_tr] at ha; omega),
          hx0_sc a ha]) q
    rw [all_regCtrlList] at h
    have hb1 : readBit x1 (3 * n) = false := by
      rw [hx1, dite_eq_right (by omega), hx0_b1]
    have hall : (∀ i : Fin n, readBit x1 (2 * n + i.val) = allOnes n i) ↔ r = c := by
      have ha1 : ∀ i : Fin n, readBit x1 (2 * n + i.val) = decide (r i = c i) := fun i ↦ by
        have := i.isLt
        rw [hx1, dite_eq_left (by omega)]
        have hidx : (⟨2 * n + i.val - 2 * n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simp only [hidx]
      simp_rw [ha1, allOnes_apply, decide_eq_true_eq]
      exact funext_iff.symm
    have hdec : decide (∀ i : Fin n, readBit x1 (2 * n + i.val) = allOnes n i) = decide (r = c) :=
      decide_eq_decide.mpr hall
    rw [hb1, hdec, Bool.false_xor] at h
    exact h
  simp only [tracePreHadCodes, classicalRun_append]
  change x2 = _
  refine funext_readBit fun q ↦ ?_
  by_cases hq : q < traceWidth n
  · conv_rhs => rw [readBit_of_lt _ hq]
    rw [hx2 q]
    dsimp only [traceWireEquiv, Equiv.coe_fn_mk]
    by_cases h1 : q < n
    · rw [dite_eq_left h1, ite_eq_right_iff.mpr (by omega), hx1 q, dite_eq_right (by omega)]
      exact hx0_r ⟨q, h1⟩
    · rw [dite_eq_right h1]; by_cases h2 : q < 2 * n
      · rw [dite_eq_left h2, ite_eq_right_iff.mpr (by omega), hx1 q, dite_eq_right (by omega)]
        have heq : q = n + (q - n) := by omega
        conv_lhs => rw [heq]
        exact hx0_c ⟨q - n, by omega⟩
      · rw [dite_eq_right h2]; by_cases h3 : q < 3 * n
        · rw [dite_eq_left h3, ite_eq_right_iff.mpr (by omega), hx1 q, dite_eq_left (by omega)]
        · rw [dite_eq_right h3]; by_cases h4 : q = 3 * n
          · subst h4; rw [dite_eq_left rfl]; simp only [↓reduceIte]
          · rw [dite_eq_right h4]; by_cases h5 : q = 3 * n + 1
            · subst h5
              rw [dite_eq_left rfl, ite_eq_right_iff.mpr (by omega), hx1 (3 * n + 1),
                dite_eq_right (by omega), hx0_b2]
            · rw [dite_eq_right h5, ite_eq_right_iff.mpr (fun h ↦ (h4 h).elim), hx1 q,
                dite_eq_right (by omega)]
              have hmem : q ∈ traceScratchWires n := by
                simp only [traceScratchWires, mem_map_range_iff_tr]
                dsimp only [traceWidth] at hq; omega
              rw [hx0_sc q hmem]
              exact (allZeros_apply (3 * n) _).symm
  · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]

private lemma eval_classical_apply_tr {W : ℕ} {gs : List GateCode} (hcl : IsClassical W gs)
    (ψ : Qubits W) (y : BitString W) :
    (Circuit.eval (Circuit.ofCodes W gs) ψ).ofLp y =
      ∑ x : BitString W, if y = classicalRun gs x then ψ.ofLp x else 0 := by
  conv_lhs => rw [(sum_smul_ket ψ).symm]
  simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket hcl, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]

private lemma prodState_sum_left_tr {α β γ : Type*} (s : Finset γ)
    (f : γ → EuclideanSpace ℂ α) (φ : EuclideanSpace ℂ β) :
    prodState (∑ i ∈ s, f i) φ = ∑ i ∈ s, prodState (f i) φ := by
  classical
  induction s using Finset.induction with
  | empty => ext ⟨a, b⟩; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, prodState_add_left, ih, Finset.sum_insert ha]

private lemma stateEquiv_traceInit_ket {n : ℕ} (rc : BitString n × BitString n) :
    stateEquiv (traceWireEquiv n)
      (prodState (prodState (prodState (ket rc) (ket (allZeros n, false))) (ket false))
        (ket (allZeros (3 * n)))) =
      ket (traceWireEquiv n ((((rc.1, rc.2), (allZeros n, false)), false), allZeros (3 * n))) := by
  ext m
  simp only [stateEquiv_apply, prodState_apply, ket_apply]
  by_cases h : m = traceWireEquiv n ((((rc.1, rc.2), (allZeros n, false)), false), allZeros (3 * n))
  · subst h; simp
  · have hne : (traceWireEquiv n).symm m ≠
        ((((rc.1, rc.2), (allZeros n, false)), false), allZeros (3 * n)) :=
      fun h' ↦ h (by rw [← h', Equiv.apply_symm_apply])
    set z := (traceWireEquiv n).symm m
    by_cases h1 : z.1.1.1 = rc
    · by_cases h2 : z.1.1.2 = (allZeros n, false)
      · by_cases h3 : z.1.2 = false
        · have h4 : z.2 ≠ allZeros (3 * n) := fun hc ↦
            hne (Prod.ext (Prod.ext (Prod.ext h1 h2) h3) hc)
          simp [h, z, h1, h2, h3, h4]
        · simp [h, z, h3]
      · simp [h, z, h2]
    · simp [h, z, h1]

/-- **Full elementary circuit correctness for Section 3.1**: running the `O(n)`-gate
`{H, NOT, CNOT, Toffoli}` circuit `traceCodes n` on `traceCircuitInit S` reproduces the exact
final state `|Φ₄⟩ ⊗ |0^{3n}⟩_{scratch}` on the `|1⟩_{B₂}` measurement slice (with zero amplitude
on non-zero scratch states), achieving exact success probability `‖Tr(S)‖^2 / 2^{3 n}`. -/
theorem trace_circuit_correct {n : ℕ} (S : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (r c a : BitString n) (b₁ : Bool) (sc : BitString (3 * n)) :
    (Circuit.eval (Circuit.ofCodes (traceWidth n) (traceCodes n)) (traceCircuitInit S)).ofLp
      (traceWireEquiv n (((((r, c), (a, b₁)), true), sc))) =
      if sc = allZeros (3 * n) then
        (ancillaCondState true (tracePhi4 S)).ofLp ((r, c), (a, b₁))
      else 0 := by
  have hcl_pre := isClassical_tracePreHadCodes n
  have hcl_5 := isClassical_traceStep5Codes n
  have hblk : 0 + 3 * n ≤ traceWidth n := by dsimp only [traceWidth]; omega
  set ψ₂ := Circuit.eval (Circuit.ofCodes (traceWidth n) (tracePreHadCodes n)) (traceCircuitInit S)
  have hψ₂ : ψ₂ = ∑ rc : BitString n × BitString n,
      (tracePhi0 S).ofLp rc •
        ket (traceWireEquiv n
          (((((rc.1, rc.2), (fun j ↦ decide (rc.1 j = rc.2 j), decide (rc.1 = rc.2))), false),
            allZeros (3 * n)))) := by
    dsimp only [ψ₂, traceCircuitInit]
    conv_lhs => rw [(sum_smul_ket (tracePhi0 S)).symm]
    simp only [prodState_sum_left_tr, prodState_smul_left, map_sum, map_smul,
      stateEquiv_traceInit_ket, Circuit.eval_ofCodes_ket hcl_pre, tracePreHadCodes_run]
  set ψ₃ := Circuit.eval (Circuit.ofCodes (traceWidth n) (hadamardCodes 0 (3 * n))) ψ₂
  have hψ₃_supp : ∀ x : BitString (traceWidth n),
      readBit x (3 * n + 1) = true ∨ (∃ w ∈ traceScratchWires n, readBit x w = true) →
      ψ₃.ofLp x = 0 := by
    intro x hx
    dsimp only [ψ₃]
    rw [hψ₂, map_sum]
    simp only [map_smul, eval_hadamardCodes_ket_general hblk, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
    refine Finset.sum_eq_zero fun rc _ ↦ ?_
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun r' _ ↦ ?_
    have hne : x ≠ glue (blockEmb 0 hblk) r'
        (traceWireEquiv n
          (((((rc.1, rc.2), (fun j ↦ decide (rc.1 j = rc.2 j), decide (rc.1 = rc.2))), false),
            allZeros (3 * n)))) := by
      intro heq
      rcases hx with hb2 | ⟨w, hw, hwt⟩
      · have hlt : 3 * n + 1 < traceWidth n := by dsimp only [traceWidth]; omega
        have hb := congrFun heq ⟨3 * n + 1, hlt⟩
        rw [glue_blockEmb_apply, dite_eq_right (by dsimp; omega)] at hb
        have hfalse : traceWireEquiv n
            (((((rc.1, rc.2), (fun j ↦ decide (rc.1 j = rc.2 j), decide (rc.1 = rc.2))), false),
              allZeros (3 * n))) ⟨3 * n + 1, hlt⟩ = false := by
          dsimp only [traceWireEquiv, Equiv.coe_fn_mk]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_left rfl]
        rw [readBit_of_lt _ hlt] at hb2
        rw [hb2, hfalse] at hb
        exact Bool.noConfusion hb
      · simp only [traceScratchWires, mem_map_range_iff_tr] at hw
        have hlt : w < traceWidth n := by dsimp only [traceWidth]; omega
        have hb := congrFun heq ⟨w, hlt⟩
        rw [glue_blockEmb_apply, dite_eq_right (by dsimp; omega)] at hb
        have hfalse : traceWireEquiv n
            (((((rc.1, rc.2), (fun j ↦ decide (rc.1 j = rc.2 j), decide (rc.1 = rc.2))), false),
              allZeros (3 * n))) ⟨w, hlt⟩ = false := by
          dsimp only [traceWireEquiv, Equiv.coe_fn_mk]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega)]
          exact allZeros_apply (3 * n) _
        rw [readBit_of_lt _ hlt] at hwt
        rw [hwt, hfalse] at hb
        exact Bool.noConfusion hb
    simp [hne]
  rw [traceCodes, Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append,
    Circuit.eval_append]
  change (Circuit.eval (Circuit.ofCodes (traceWidth n) (traceStep5Codes n)) ψ₃).ofLp _ = _
  rw [eval_classical_apply_tr hcl_5]
  set y := traceWireEquiv n (((((r, c), (a, b₁)), true), sc))
  set xTarget := traceWireEquiv n
    (((((allZeros n, allZeros n), (allZeros n, true)), false), allZeros (3 * n)))
  have hsc_len : (traceScratchWires n).length = 3 * n := by simp [traceScratchWires]
  have hstep5 : ∀ (x : BitString (traceWidth n))
      (hanc : ∀ w ∈ traceScratchWires n, readBit x w = false) (q : ℕ),
      readBit (classicalRun (traceStep5Codes n) x) q =
        if q = 3 * n + 1 then
          readBit x (3 * n + 1) ^^
            (decide (∀ i : Fin (3 * n), readBit x (0 + i.val) = false) &&
              readBit x (3 * n))
        else readBit x q := fun x hanc q ↦ by
    have h := readBit_classicalRun_mcxCodes (W := traceWidth n)
      (regCtrlList 0 (allZeros (3 * n)) ++ [(3 * n, true)]) (3 * n + 1) (traceScratchWires n)
      (by simp [hsc_len])
      (by
        rw [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil, List.cons_append,
          List.nodup_cons, List.nodup_append, List.nodup_append]
        refine ⟨?_, ⟨nodup_map_add_tr 0 (3 * n), by simp, ?_⟩,
          nodup_map_add_tr (3 * n + 2) (3 * n), ?_⟩
        · simp only [List.mem_append, List.mem_singleton, traceScratchWires, mem_map_range_iff_tr]
          omega
        · intro u hu v hv; simp only [List.mem_singleton, mem_map_range_iff_tr] at hu hv; omega
        · intro u hu v hv
          simp only [List.mem_append, List.mem_singleton, traceScratchWires,
            mem_map_range_iff_tr] at hu hv; omega)
      (fun w hw ↦ by
        simp only [List.map_append, map_fst_regCtrlList, List.map_cons, List.map_nil,
          traceScratchWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_map_range_iff_tr] at hw; dsimp only [traceWidth]; omega)
      x hanc q
    rw [List.all_append, all_regCtrlList] at h
    simpa [traceStep5Codes, allZeros_apply, List.all_cons, List.all_nil, Bool.and_true] using h
  have hterm : ∀ x : BitString (traceWidth n),
      (if y = classicalRun (traceStep5Codes n) x then ψ₃.ofLp x else 0) =
        if x = xTarget ∧ r = allZeros n ∧ c = allZeros n ∧ a = allZeros n ∧
            b₁ = true ∧ sc = allZeros (3 * n) then
          ψ₃.ofLp xTarget
        else 0 := fun x ↦ by
    by_cases hsupp : readBit x (3 * n + 1) = true ∨
        ∃ w ∈ traceScratchWires n, readBit x w = true
    · have hz : ψ₃.ofLp x = 0 := hψ₃_supp x hsupp
      have hne_t : x ≠ xTarget := by
        intro hEq; subst hEq
        rcases hsupp with hb2 | ⟨w, hw, hwt⟩
        · have hlt : 3 * n + 1 < traceWidth n := by dsimp only [traceWidth]; omega
          rw [readBit_of_lt _ hlt] at hb2
          have hfalse : xTarget ⟨3 * n + 1, hlt⟩ = false := by
            dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left rfl]
          rw [hfalse] at hb2; exact Bool.noConfusion hb2
        · simp only [traceScratchWires, mem_map_range_iff_tr] at hw
          have hlt : w < traceWidth n := by dsimp only [traceWidth]; omega
          rw [readBit_of_lt _ hlt] at hwt
          have hfalse : xTarget ⟨w, hlt⟩ = false := by
            dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega)]
            exact allZeros_apply (3 * n) _
          rw [hfalse] at hwt; exact Bool.noConfusion hwt
      simp [hz, hne_t]
    · push Not at hsupp
      have hb2_x : readBit x (3 * n + 1) = false := Bool.eq_false_iff.mpr hsupp.1
      have hsc_x : ∀ w ∈ traceScratchWires n, readBit x w = false := fun w hw ↦
        Bool.eq_false_iff.mpr (hsupp.2 w hw)
      have hy_b2 : readBit y (3 * n + 1) = true := by
        rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
        dsimp only [y, traceWireEquiv, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left rfl]
      by_cases hyx : y = classicalRun (traceStep5Codes n) x
      · have hcond_b2 : readBit y (3 * n + 1) =
            (decide (∀ i : Fin (3 * n), readBit x (0 + i.val) = false) && readBit x (3 * n)) := by
          rw [hyx, hstep5 x hsc_x (3 * n + 1)]
          simp [hb2_x]
        rw [hy_b2] at hcond_b2
        have h3n_zero : ∀ i : Fin (3 * n), readBit x i.val = false := by
          have h1 := (Bool.and_eq_true _ _).mp hcond_b2.symm
          simpa [zero_add] using of_decide_eq_true h1.1
        have hb1_x : readBit x (3 * n) = true := ((Bool.and_eq_true _ _).mp hcond_b2.symm).2
        have hx_eq : x = xTarget := by
          refine funext_readBit fun q ↦ ?_
          by_cases hq : q < traceWidth n
          · conv_rhs => rw [readBit_of_lt _ hq]
            dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
            by_cases h1 : q < n
            · rw [dite_eq_left h1, h3n_zero ⟨q, by omega⟩]; exact (allZeros_apply n _).symm
            · rw [dite_eq_right h1]; by_cases h2 : q < 2 * n
              · rw [dite_eq_left h2, h3n_zero ⟨q, by omega⟩]; exact (allZeros_apply n _).symm
              · rw [dite_eq_right h2]; by_cases h3 : q < 3 * n
                · rw [dite_eq_left h3, h3n_zero ⟨q, h3⟩]; exact (allZeros_apply n _).symm
                · rw [dite_eq_right h3]; by_cases h4 : q = 3 * n
                  · subst h4; rw [dite_eq_left rfl, hb1_x]
                  · rw [dite_eq_right h4]; by_cases h5 : q = 3 * n + 1
                    · subst h5; rw [dite_eq_left rfl, hb2_x]
                    · rw [dite_eq_right h5]
                      have hmem : q ∈ traceScratchWires n := by
                        simp only [traceScratchWires, mem_map_range_iff_tr]
                        dsimp only [traceWidth] at hq; omega
                      rw [hsc_x q hmem]; exact (allZeros_apply (3 * n) _).symm
          · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]
        have hy_eq : ∀ q, q ≠ 3 * n + 1 → readBit y q = readBit x q := fun q hq ↦ by
          rw [hyx, hstep5 x hsc_x q, ite_eq_right_iff.mpr (fun h ↦ (hq h).elim)]
        have hr_eq : r = allZeros n := by
          funext i
          have h1 := hy_eq i.val (by omega)
          rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega), h3n_zero ⟨i.val, by omega⟩] at h1
          dsimp only [y, traceWireEquiv, Equiv.coe_fn_mk] at h1
          rw [dite_eq_left i.isLt] at h1
          rw [allZeros_apply]; exact h1
        have hc_eq : c = allZeros n := by
          funext i
          have := i.isLt
          have h1 := hy_eq (n + i.val) (by omega)
          rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega),
            h3n_zero ⟨n + i.val, by omega⟩] at h1
          dsimp only [y, traceWireEquiv, Equiv.coe_fn_mk] at h1
          rw [dite_eq_right (by omega), dite_eq_left (by omega)] at h1
          rw [allZeros_apply]
          convert h1; omega
        have ha_eq : a = allZeros n := by
          funext i
          have := i.isLt
          have h1 := hy_eq (2 * n + i.val) (by omega)
          rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega),
            h3n_zero ⟨2 * n + i.val, by omega⟩] at h1
          dsimp only [y, traceWireEquiv, Equiv.coe_fn_mk] at h1
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)] at h1
          rw [allZeros_apply]
          convert h1; omega
        have hb1_eq : b₁ = true := by
          have h1 := hy_eq (3 * n) (by omega)
          rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega), hb1_x] at h1
          dsimp only [y, traceWireEquiv, Equiv.coe_fn_mk] at h1
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_left rfl] at h1
          exact h1
        have hsc_eq : sc = allZeros (3 * n) := by
          funext i
          have := i.isLt
          have hmem : 3 * n + 2 + i.val ∈ traceScratchWires n := by
            simp only [traceScratchWires, mem_map_range_iff_tr]; omega
          have h1 := hy_eq (3 * n + 2 + i.val) (by omega)
          rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega), hsc_x _ hmem] at h1
          dsimp only [y, traceWireEquiv, Equiv.coe_fn_mk] at h1
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega)] at h1
          rw [allZeros_apply]
          convert h1; omega
        simp [hyx, hx_eq, hr_eq, hc_eq, ha_eq, hb1_eq, hsc_eq]
      · simp only [hyx, ↓reduceIte]
        symm
        refine ite_eq_right_iff.mpr fun hcond ↦ ?_
        rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exfalso
        apply hyx
        refine funext_readBit fun q ↦ ?_
        by_cases hq : q < traceWidth n
        · rw [hstep5 xTarget hsc_x q]
          by_cases hqb : q = 3 * n + 1
          · subst hqb
            rw [hy_b2, hb2_x, Bool.false_xor]
            simp only [↓reduceIte]
            have hz : ∀ i : Fin (3 * n), readBit xTarget i.val = false := fun i ↦ by
              have := i.isLt
              rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
              dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
              by_cases h1 : i.val < n
              · rw [dite_eq_left h1]; exact allZeros_apply n _
              · rw [dite_eq_right h1]; by_cases h2 : i.val < 2 * n
                · rw [dite_eq_left h2]; exact allZeros_apply n _
                · rw [dite_eq_right h2, dite_eq_left (by omega)]; exact allZeros_apply n _
            have ht : readBit xTarget (3 * n) = true := by
              rw [readBit_of_lt _ (by dsimp only [traceWidth]; omega)]
              dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left rfl]
            simp [hz, ht]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hqb h).elim), readBit_of_lt _ hq,
              readBit_of_lt _ hq]
            dsimp only [y, xTarget, traceWireEquiv, Equiv.coe_fn_mk]
            by_cases h1 : q < n
            · rw [dite_eq_left h1, dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right h1]; by_cases h2 : q < 2 * n
              · rw [dite_eq_left h2, dite_eq_left h2]
              · rw [dite_eq_right h2, dite_eq_right h2]; by_cases h3 : q < 3 * n
                · rw [dite_eq_left h3, dite_eq_left h3]
                · rw [dite_eq_right h3, dite_eq_right h3]; by_cases h4 : q = 3 * n
                  · rw [dite_eq_left h4, dite_eq_left h4]
                  · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right hqb, dite_eq_right hqb]
        · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]
  simp_rw [hterm]
  rw [trace_condState S]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq]
  by_cases htgt : r = allZeros n ∧ c = allZeros n ∧ a = allZeros n ∧
      b₁ = true ∧ sc = allZeros (3 * n)
  · rcases htgt with ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single xTarget]
    · simp only [and_self, ↓reduceIte]
      dsimp only [ψ₃]
      have hx_zero : ∀ i : Fin (3 * n), xTarget (blockEmb 0 hblk i) = false := fun i ↦ by
        have hval := blockEmb_apply_val 0 hblk i
        have := i.isLt
        dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
        simp only [hval, add_zero]
        by_cases h1 : i.val < n
        · rw [dite_eq_left h1]; exact allZeros_apply n _
        · rw [dite_eq_right h1]; by_cases h2 : i.val < 2 * n
          · rw [dite_eq_left h2]; exact allZeros_apply n _
          · rw [dite_eq_right h2, dite_eq_left (by omega)]; exact allZeros_apply n _
      rw [eval_hadamardCodes_apply_zero hblk ψ₂ xTarget hx_zero]
      congr 1
      rw [hψ₂]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ rc : BitString n × BitString n,
          (∑ z : BitString (3 * n),
            (tracePhi0 S).ofLp rc *
              if glue (blockEmb 0 hblk) z xTarget =
                  traceWireEquiv n
                    (((((rc.1, rc.2), (fun j ↦ decide (rc.1 j = rc.2 j), decide (rc.1 = rc.2))),
                      false), allZeros (3 * n)))
              then 1 else 0) =
            if rc.1 = rc.2 then
              S (BitString.equivFin n rc.1) (BitString.equivFin n rc.1)
            else 0 := by
        intro ⟨r0, c0⟩
        by_cases heq : r0 = c0
        · subst heq
          let z0 : BitString (3 * n) :=
            fun i ↦
              if h1 : i.val < n then r0 ⟨i.val, h1⟩
              else if h2 : i.val < 2 * n then r0 ⟨i.val - n, by omega⟩
              else true
          rw [Finset.sum_eq_single z0]
          · have hgl : glue (blockEmb 0 hblk) z0 xTarget =
                traceWireEquiv n
                  (((((r0, r0), (fun j ↦ decide (r0 j = r0 j), decide (r0 = r0))), false),
                    allZeros (3 * n))) := by
              funext q
              rw [glue_blockEmb_apply]
              by_cases hq : 0 ≤ (q : ℕ) ∧ (q : ℕ) < 0 + 3 * n
              · rw [dite_eq_left hq]
                dsimp only [z0, traceWireEquiv, Equiv.coe_fn_mk]
                simp only [Nat.sub_zero]
                by_cases h1 : q.val < n
                · rw [dite_eq_left h1, dite_eq_left h1]
                · rw [dite_eq_right h1, dite_eq_right h1]; by_cases h2 : q.val < 2 * n
                  · rw [dite_eq_left h2, dite_eq_left h2]
                  · rw [dite_eq_right h2, dite_eq_right h2, dite_eq_left (by omega)]
                    simp
              · rw [dite_eq_right hq]
                dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
                simp only [dite_eq_right (show ¬ q.val < n by omega),
                  dite_eq_right (show ¬ q.val < 2 * n by omega),
                  dite_eq_right (show ¬ q.val < 3 * n by omega)]
                by_cases h4 : q.val = 3 * n
                · rw [dite_eq_left h4, dite_eq_left h4]; rfl
                · rw [dite_eq_right h4, dite_eq_right h4]
            simp [hgl, tracePhi0, encodeMatrix_apply]
          · intro z _ hz
            have hne : glue (blockEmb 0 hblk) z xTarget ≠
                traceWireEquiv n
                  (((((r0, r0), (fun j ↦ decide (r0 j = r0 j), decide (r0 = r0))), false),
                    allZeros (3 * n))) := by
              intro hEq
              apply hz
              funext i
              have hi := congrFun hEq (blockEmb 0 hblk i)
              rw [glue_apply_emb] at hi
              have hval := blockEmb_apply_val 0 hblk i
              have := i.isLt
              dsimp only [z0, traceWireEquiv, Equiv.coe_fn_mk] at hi ⊢
              simp only [hval, add_zero] at hi
              by_cases h1 : i.val < n
              · rw [dite_eq_left h1] at hi ⊢; exact hi
              · rw [dite_eq_right h1] at hi ⊢; by_cases h2 : i.val < 2 * n
                · rw [dite_eq_left h2] at hi ⊢; exact hi
                · rw [dite_eq_right h2, dite_eq_left (by omega)] at hi
                  rw [dite_eq_right h2]; simpa using hi
            rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
          · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          have hne : glue (blockEmb 0 hblk) z xTarget ≠
              traceWireEquiv n
                (((((r0, c0), (fun j ↦ decide (r0 j = c0 j), decide (r0 = c0))), false),
                  allZeros (3 * n))) := by
            intro hEq
            have hlt : 3 * n < traceWidth n := by dsimp only [traceWidth]; omega
            have hb := congrFun hEq ⟨3 * n, hlt⟩
            rw [glue_blockEmb_apply, dite_eq_right (by dsimp; omega)] at hb
            have hl : xTarget ⟨3 * n, hlt⟩ = true := by
              dsimp only [xTarget, traceWireEquiv, Equiv.coe_fn_mk]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left rfl]
            have hr : traceWireEquiv n
                (((((r0, c0), (fun j ↦ decide (r0 j = c0 j), decide (r0 = c0))), false),
                  allZeros (3 * n))) ⟨3 * n, hlt⟩ = false := by
              dsimp only [traceWireEquiv, Equiv.coe_fn_mk]
              rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                dite_eq_left rfl, decide_eq_false heq]
            rw [hl, hr] at hb
            exact Bool.noConfusion hb
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
      simp_rw [hinner, Fintype.sum_prod_type]
      have hdiag : (∑ r0 : BitString n, ∑ c0 : BitString n,
          if r0 = c0 then S (BitString.equivFin n r0) (BitString.equivFin n r0) else 0) =
          ∑ r0 : BitString n, S (BitString.equivFin n r0) (BitString.equivFin n r0) := by
        refine Finset.sum_congr rfl fun r0 _ ↦ ?_
        rw [Finset.sum_eq_single r0]
        · simp
        · intro c0 _ hc0; simp [hc0.symm]
        · simp
      rw [hdiag, Matrix.trace]
      simp_rw [Matrix.diag_apply]
      exact (BitString.equivFin n).sum_comp fun i ↦ S i i
    · intro x _ hx; simp [hx]
    · simp
  · have hsum0 : (∑ x : BitString (traceWidth n),
        if x = xTarget ∧ r = allZeros n ∧ c = allZeros n ∧ a = allZeros n ∧
            b₁ = true ∧ sc = allZeros (3 * n) then ψ₃.ofLp xTarget else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have : ¬ (x = xTarget ∧ r = allZeros n ∧ c = allZeros n ∧ a = allZeros n ∧
            b₁ = true ∧ sc = allZeros (3 * n)) := fun h ↦ htgt h.2
        simp [this]
    rw [hsum0]
    by_cases hsc : sc = allZeros (3 * n)
    · have hnot : ¬ ((r = allZeros n ∧ c = allZeros n) ∧ a = allZeros n ∧ b₁ = true) := by
        rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact htgt ⟨h1, h2, h3, h4, hsc⟩
      simp [hsc, hnot]
    · simp [hsc]

end Papers.arxiv_2501_15137
