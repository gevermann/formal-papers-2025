module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.QuantumComm
public import Papers.arxiv_2511_17227.ReadOnceWalk
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `[BCW98]` Quantum Walk Simulation Protocol Construction

Defines the explicit 1-qubit-channel quantum communication protocol `walkProtocol` simulating a
`T`-step Belovs/Reichardt 2-reflection quantum walk over the inner-product gadget `G^n`, proves
unitarity of every local gate, and establishes the round-schedule lookup lemmas used in
`Papers.arxiv_2511_17227.ReadOnceUpper`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset Matrix

/-! ### Generic local-unitary evaluation helpers -/

/-- Proof-irrelevance congruence for `QuantumProtocol.stateAfter` across equal round indices. -/
theorem stateAfter_congr {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {t : ℕ} (P : QuantumProtocol U V t) (u : U) (v : V)
    {r₁ r₂ : ℕ} (h : r₁ = r₂) (h₁ : r₁ ≤ t) (h₂ : r₂ ≤ t) :
    P.stateAfter u v r₁ h₁ = P.stateAfter u v r₂ h₂ := by
  subst h; rfl

/-- Permutation matrices over `ℂ` are unitary. -/
theorem perm_unitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0) *
      (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0)ᴴ = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm x)]
  · simp [eq_comm]
  · intro z _ hz
    have : x ≠ σ z := fun h => hz (by rw [h, σ.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embedding a real orthogonal matrix into `ℂ` yields a unitary matrix. -/
theorem map_ofReal_unitary {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A * Aᵀ = 1) :
    A.map Complex.ofReal * (A.map Complex.ofReal)ᴴ = 1 := by
  ext i j
  have h := congrFun (congrFun hA i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
  have hsum : (∑ k, (A i k : ℂ) * (A j k : ℂ)) = ((∑ k, A i k * A j k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum, h]
  split_ifs <;> simp

/-- Alice applying the identity gate leaves the joint state unchanged. -/
theorem applyAlice_one {U V : Type*} [Fintype U] [DecidableEq U]
    {d : ℕ} (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) :
    QuantumProtocol.applyAlice (1 : Matrix _ _ ℂ) ψ = ψ := by
  funext ⟨a, c, b⟩
  simp only [QuantumProtocol.applyAlice_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [Ne.symm hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Bob applying the identity gate leaves the joint state unchanged. -/
theorem applyBob_one {U V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) :
    QuantumProtocol.applyBob (1 : Matrix _ _ ℂ) ψ = ψ := by
  funext ⟨a, c, b⟩
  simp only [QuantumProtocol.applyBob_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Ne.symm hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of a permutation matrix on Alice's side of the joint state. -/
theorem applyAlice_perm {U V : Type*} [Fintype U] [DecidableEq U]
    {d : ℕ} (σ : Equiv.Perm ((U × Fin d) × Bool))
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) (a c b) :
    QuantumProtocol.applyAlice (Matrix.of fun p₁ p₂ => if p₁ = σ p₂ then 1 else 0) ψ (a, c, b) =
      ψ ((σ.symm (a, c)).1, (σ.symm (a, c)).2, b) := by
  simp only [QuantumProtocol.applyAlice_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm (a, c)).1]
  · rw [Finset.sum_eq_single (σ.symm (a, c)).2]
    · simp
    · intro c' _ hc'
      have : (a, c) ≠ σ ((σ.symm (a, c)).1, c') := fun h => by
        have := congrArg (fun p => (σ.symm p).2) h
        simp at this; exact hc' this.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun c' _ => by
      have : (a, c) ≠ σ (a', c') := fun h => by
        have := congrArg (fun p => (σ.symm p).1) h
        simp at this; exact ha' this.symm
      simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of a permutation matrix on Bob's side of the joint state. -/
theorem applyBob_perm {U V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (σ : Equiv.Perm (Bool × (V × Fin d)))
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) (a c b) :
    QuantumProtocol.applyBob (Matrix.of fun p₁ p₂ => if p₁ = σ p₂ then 1 else 0) ψ (a, c, b) =
      ψ (a, (σ.symm (c, b)).1, (σ.symm (c, b)).2) := by
  simp only [QuantumProtocol.applyBob_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.symm (c, b)).1]
  · rw [Finset.sum_eq_single (σ.symm (c, b)).2]
    · simp
    · intro b' _ hb'
      have : (c, b) ≠ σ ((σ.symm (c, b)).1, b') := fun h => by
        have := congrArg (fun p => (σ.symm p).2) h
        simp at this; exact hb' this.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun b' _ => by
      have : (c, b) ≠ σ (c', b') := fun h => by
        have := congrArg (fun p => (σ.symm p).1) h
        simp at this; exact hc' this.symm
      simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplicativity of Alice's local gate application. -/
theorem applyAlice_mul {U V : Type*} [Fintype U] {d : ℕ}
    (M₁ M₂ : Matrix ((U × Fin d) × Bool) ((U × Fin d) × Bool) ℂ)
    (ψ : (U × Fin d) × Bool × (V × Fin d) → ℂ) :
    QuantumProtocol.applyAlice (M₁ * M₂) ψ =
      QuantumProtocol.applyAlice M₁ (QuantumProtocol.applyAlice M₂ ψ) := by
  funext ⟨a, c, b⟩
  simp only [QuantumProtocol.applyAlice_apply, Matrix.mul_apply]
  have hlhs : (∑ a' : U × Fin d, ∑ c' : Bool,
        (∑ z : (U × Fin d) × Bool, M₁ (a, c) z * M₂ z (a', c')) * ψ (a', c', b)) =
      ∑ a' : U × Fin d, ∑ c' : Bool, ∑ a₂ : U × Fin d, ∑ c₂ : Bool,
        M₁ (a, c) (a₂, c₂) * M₂ (a₂, c₂) (a', c') * ψ (a', c', b) := by
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_mul _ _ _
  rw [hlhs]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, c']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c' _ => by ring

/-! ### `[BCW98]` message packing and walk-simulation protocol construction -/

/-- Bit length `M = 1 + ⌈log₂(n + 1)⌉ + b` of a packed `[BCW98]` query message. -/
abbrev walkMsgLen (n b : ℕ) : ℕ := 1 + Nat.clog 2 (n + 1) + b

/-- Number of 1-qubit rounds `B = 4 M + 6` per simulated quantum walk step. -/
abbrev walkBlockLen (n b : ℕ) : ℕ := 4 * walkMsgLen n b + 6

/-- Total number of 1-qubit rounds `3 + (T - 1) B` of the simulated `T`-step walk protocol. -/
abbrev walkRounds (n b T : ℕ) : ℕ := 3 + (T - 1) * walkBlockLen n b

theorem walkRounds_eq (n b T : ℕ) : walkRounds n b T = 3 + (T - 1) * walkBlockLen n b := rfl

/-- Local register space `Fin T × Fin (n + 1) × BitString M` used by Alice and Bob. -/
abbrev WalkWork (n b T : ℕ) : Type := Fin T × Fin (n + 1) × BitString (walkMsgLen n b)

/-- Enumeration equivalence indexing `WalkWork n b T` by `Fin (Fintype.card (WalkWork n b T))`. -/
@[expose] noncomputable def walkWorkEquiv (n b T : ℕ) :
    WalkWork n b T ≃ Fin (Fintype.card (WalkWork n b T)) :=
  Fintype.equivFin (WalkWork n b T)

/-- Binary encoding of a vertex index `idx : Fin (n + 1)` into `⌈log₂(n + 1)⌉` bits. -/
@[expose] def walkEncIdx (n : ℕ) : Fin (n + 1) ↪ BitString (Nat.clog 2 (n + 1)) :=
  ⟨fun idx j => idx.1.testBit j.1, fun a b hab => by
    have hLcard : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) _
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < Nat.clog 2 (n + 1)
    · exact congrFun hab ⟨m, hm⟩
    · have ha : a.1 < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le a.2 hLcard)
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
      have hb : b.1 < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le b.2 hLcard)
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hm))
      rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]⟩

/-- Pack `(s < k, walkEncIdx n idx, x_idx)` into a message bitstring of length `walkMsgLen n b`. -/
@[expose] def walkPackMsg {n b T : ℕ} (s : ℕ) (x : Fin n → BitString b) (k : Fin T)
    (idx : Fin (n + 1)) : BitString (walkMsgLen n b) :=
  fun r =>
    if h0 : r.1 = 0 then decide (s < k.1)
    else if h1 : r.1 < 1 + Nat.clog 2 (n + 1) then walkEncIdx n idx ⟨r.1 - 1, by omega⟩
    else Fin.cases (fun _ => false) (fun i => x i) idx
      ⟨r.1 - 1 - Nat.clog 2 (n + 1), by have hr := r.2; dsimp only [walkMsgLen] at hr; omega⟩

/-- Bob's conditional `±1` phase oracle applied to a received query message buffer. -/
@[expose] noncomputable def walkBobPhase {n b : ℕ} (pol : Fin n → Bool) (y : Fin n → BitString b)
    (buf : BitString (walkMsgLen n b)) : ℂ :=
  let flag := buf ⟨0, by dsimp only [walkMsgLen]; omega⟩
  let idxBits : BitString (Nat.clog 2 (n + 1)) :=
    fun j => buf ⟨1 + j.1, by dsimp only [walkMsgLen]; omega⟩
  let xBits : BitString b :=
    fun j => buf ⟨1 + Nat.clog 2 (n + 1) + j.1, by dsimp only [walkMsgLen]; omega⟩
  if h : flag = true ∧ ∃ i : Fin n, walkEncIdx n i.succ = idxBits then
    if xor (ipGadget xBits (y h.2.choose)) (pol h.2.choose) then 1 else -1
  else 1

/-- Unpacking a packed message reproduces the controlled phase reflection `RB` on `x, y`. -/
theorem walkBobPhase_packMsg {n b T : ℕ} (pol : Fin n → Bool) (s : ℕ)
    (x y : Fin n → BitString b) (k : Fin T) (idx : Fin (n + 1)) :
    walkBobPhase pol y (walkPackMsg s x k idx) =
      if s < k.1 then
        ((Fin.cases (1 : ℝ) (fun i => if xor (ipGadget (x i) (y i)) (pol i) then 1 else -1)
          idx : ℝ) : ℂ)
      else 1 := by
  classical
  simp only [walkBobPhase]
  have hflag : walkPackMsg s x k idx ⟨0, by dsimp only [walkMsgLen]; omega⟩ =
      decide (s < k.1) := by
    simp [walkPackMsg]
  have hidx : (fun j : Fin (Nat.clog 2 (n + 1)) =>
      walkPackMsg s x k idx ⟨1 + j.1, by dsimp only [walkMsgLen]; omega⟩) =
      walkEncIdx n idx := by
    funext j
    have hne0 : 1 + j.1 ≠ 0 := by omega
    have hlt : 1 + j.1 < 1 + Nat.clog 2 (n + 1) := by omega
    simp only [walkPackMsg, hne0, hlt, ↓reduceDIte]
    have hfin : (⟨1 + j.1 - 1, by omega⟩ : Fin (Nat.clog 2 (n + 1))) = j :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
  have hx : (fun j : Fin b =>
      walkPackMsg s x k idx ⟨1 + Nat.clog 2 (n + 1) + j.1, by dsimp only [walkMsgLen]; omega⟩) =
      Fin.cases (fun _ => false) (fun i => x i) idx := by
    funext j
    have hne0 : 1 + Nat.clog 2 (n + 1) + j.1 ≠ 0 := by omega
    have hge : ¬ 1 + Nat.clog 2 (n + 1) + j.1 < 1 + Nat.clog 2 (n + 1) := by omega
    simp only [walkPackMsg, hne0, hge, ↓reduceDIte]
    have hfin : (⟨1 + Nat.clog 2 (n + 1) + j.1 - 1 - Nat.clog 2 (n + 1), by omega⟩ : Fin b) = j :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
  simp only [hflag, hidx, hx]
  by_cases hsk : s < k.1
  · simp only [hsk, decide_true, true_and, ↓reduceIte]
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨i, rfl⟩
    · have hnot : ¬ ∃ i : Fin n, walkEncIdx n i.succ = walkEncIdx n 0 := by
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i ((walkEncIdx n).injective hi)
      simp only [hnot, ↓reduceDIte, Fin.cases_zero, Complex.ofReal_one]
    · have hex : ∃ i' : Fin n, walkEncIdx n i'.succ = walkEncIdx n i.succ := ⟨i, rfl⟩
      have hch : hex.choose = i := Fin.succ_injective _ ((walkEncIdx n).injective hex.choose_spec)
      simp only [hex, ↓reduceDIte, hch, Fin.cases_succ]
      cases xor (ipGadget (x i) (y i)) (pol i) <;> simp
  · simp [hsk]

/-- Alice's local Householder gate acting on the clock register `Fin T`. -/
@[expose] noncomputable def walkAliceHT {n b T : ℕ} (hT : 0 < T) :
    Matrix (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool)
      (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) ℂ :=
  Matrix.of fun ((x₁, w₁), c₁) ((x₂, w₂), c₂) =>
    if x₁ = x₂ ∧ ((walkWorkEquiv n b T).symm w₁).2 = ((walkWorkEquiv n b T).symm w₂).2 ∧
        c₁ = c₂ then
      (uniformHouseholderMat hT).map Complex.ofReal
        ((walkWorkEquiv n b T).symm w₁).1 ((walkWorkEquiv n b T).symm w₂).1
    else 0

theorem walkAliceHT_apply {n b T : ℕ} (hT : 0 < T)
    (p₁ p₂ : ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) :
    walkAliceHT hT p₁ p₂ =
      if p₁.1.1 = p₂.1.1 ∧
          ((walkWorkEquiv n b T).symm p₁.1.2).2 = ((walkWorkEquiv n b T).symm p₂.1.2).2 ∧
          p₁.2 = p₂.2 then
        (uniformHouseholderMat hT).map Complex.ofReal
          ((walkWorkEquiv n b T).symm p₁.1.2).1 ((walkWorkEquiv n b T).symm p₂.1.2).1
      else 0 := rfl

/-- Unitarity of Alice's local Householder clock gate. -/
theorem walkAliceHT_unitary {n b T : ℕ} (hT : 0 < T) :
    walkAliceHT (n := n) (b := b) hT * (walkAliceHT (n := n) (b := b) hT)ᴴ = 1 := by
  classical
  have hHT_unit : (uniformHouseholderMat hT).map Complex.ofReal *
      ((uniformHouseholderMat hT).map Complex.ofReal)ᴴ = 1 :=
    map_ofReal_unitary _ (uniformHouseholderMat_orth hT)
  ext ⟨⟨x₁, w₁⟩, c₁⟩ ⟨⟨x₂, w₂⟩, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, walkAliceHT,
    Matrix.of_apply, Matrix.one_apply]
  rcases he1 : (walkWorkEquiv n b T).symm w₁ with ⟨k₁, tail₁⟩
  rcases he2 : (walkWorkEquiv n b T).symm w₂ with ⟨k₂, tail₂⟩
  by_cases hs : x₁ = x₂ ∧ tail₁ = tail₂ ∧ c₁ = c₂
  · rcases hs with ⟨rfl, rfl, rfl⟩
    have hsum : (∑ z : ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool,
          (if x₁ = z.1.1 ∧ tail₁ = ((walkWorkEquiv n b T).symm z.1.2).2 ∧ c₁ = z.2 then
            (uniformHouseholderMat hT).map Complex.ofReal
              k₁ ((walkWorkEquiv n b T).symm z.1.2).1 else 0) *
          starRingEnd ℂ
            (if x₁ = z.1.1 ∧ tail₁ = ((walkWorkEquiv n b T).symm z.1.2).2 ∧ c₁ = z.2 then
              (uniformHouseholderMat hT).map Complex.ofReal
                k₂ ((walkWorkEquiv n b T).symm z.1.2).1 else 0)) =
        ((uniformHouseholderMat hT).map Complex.ofReal *
          ((uniformHouseholderMat hT).map Complex.ofReal)ᴴ) k₁ k₂ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [← Fintype.sum_equiv (walkWorkEquiv n b T) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, true_and]
        have hinner (k : Fin T) :
            (∑ t : Fin (n + 1) × BitString (walkMsgLen n b), ∑ c : Bool,
              (if tail₁ = t ∧ c₁ = c then
                (uniformHouseholderMat hT).map Complex.ofReal k₁ k else 0) *
                starRingEnd ℂ (if tail₁ = t ∧ c₁ = c then
                  (uniformHouseholderMat hT).map Complex.ofReal k₂ k else 0)) =
              (uniformHouseholderMat hT).map Complex.ofReal k₁ k *
                starRingEnd ℂ ((uniformHouseholderMat hT).map Complex.ofReal k₂ k) := by
          rw [Finset.sum_eq_single tail₁]
          · rw [Finset.sum_eq_single c₁]
            · simp
            · intro c _ hc; simp [Ne.symm hc]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ht]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hHT_unit, Matrix.one_apply]
    have hiff : k₁ = k₂ ↔ ((x₁, w₁), c₁) = ((x₁, w₂), c₁) := by
      simp only [Prod.mk.injEq, true_and, and_true]
      constructor
      · rintro rfl; exact (walkWorkEquiv n b T).symm.injective (by rw [he1, he2])
      · rintro rfl; rw [he1] at he2; exact (Prod.mk.inj he2).1
    simp [hiff]
  · have hne : ((x₁, w₁), c₁) ≠ ((x₂, w₂), c₂) := by
      intro h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj h
      rw [he1] at he2
      exact hs ⟨rfl, (Prod.mk.inj he2).2, rfl⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x₁ = z.1.1 ∧ tail₁ = ((walkWorkEquiv n b T).symm z.1.2).2 ∧ c₁ = z.2
    · have h2 : ¬(x₂ = z.1.1 ∧ tail₂ = ((walkWorkEquiv n b T).symm z.1.2).2 ∧ c₂ = z.2) :=
        fun h2 => hs ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩
      simp [h1, h2]
    · simp [h1]

/-- Alice's controlled reflection `RA` acting on `Fin (n + 1)` whenever `s < k`. -/
@[expose] noncomputable def walkAliceCtrlRA {n b T : ℕ}
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (s : ℕ) :
    Matrix (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool)
      (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) ℂ :=
  Matrix.of fun ((x₁, w₁), c₁) ((x₂, w₂), c₂) =>
    if x₁ = x₂ ∧ ((walkWorkEquiv n b T).symm w₁).1 = ((walkWorkEquiv n b T).symm w₂).1 ∧
        ((walkWorkEquiv n b T).symm w₁).2.2 = ((walkWorkEquiv n b T).symm w₂).2.2 ∧ c₁ = c₂ then
      if s < ((walkWorkEquiv n b T).symm w₁).1.1 then
        RA.map Complex.ofReal
          ((walkWorkEquiv n b T).symm w₁).2.1 ((walkWorkEquiv n b T).symm w₂).2.1
      else if ((walkWorkEquiv n b T).symm w₁).2.1 = ((walkWorkEquiv n b T).symm w₂).2.1 then 1
      else 0
    else 0

theorem walkAliceCtrlRA_apply {n b T : ℕ} (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (s : ℕ)
    (p₁ p₂ : ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) :
    walkAliceCtrlRA RA s p₁ p₂ =
      if p₁.1.1 = p₂.1.1 ∧
          ((walkWorkEquiv n b T).symm p₁.1.2).1 = ((walkWorkEquiv n b T).symm p₂.1.2).1 ∧
          ((walkWorkEquiv n b T).symm p₁.1.2).2.2 = ((walkWorkEquiv n b T).symm p₂.1.2).2.2 ∧
          p₁.2 = p₂.2 then
        if s < ((walkWorkEquiv n b T).symm p₁.1.2).1.1 then
          RA.map Complex.ofReal
            ((walkWorkEquiv n b T).symm p₁.1.2).2.1 ((walkWorkEquiv n b T).symm p₂.1.2).2.1
        else if ((walkWorkEquiv n b T).symm p₁.1.2).2.1 =
            ((walkWorkEquiv n b T).symm p₂.1.2).2.1 then 1
        else 0
      else 0 := rfl

/-- Unitarity of Alice's controlled reflection gate `walkAliceCtrlRA`. -/
theorem walkAliceCtrlRA_unitary {n b T : ℕ}
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1) (s : ℕ) :
    walkAliceCtrlRA (b := b) (T := T) RA s * (walkAliceCtrlRA (b := b) (T := T) RA s)ᴴ = 1 := by
  classical
  have hRAℂ_unit : RA.map Complex.ofReal * (RA.map Complex.ofReal)ᴴ = 1 :=
    map_ofReal_unitary RA hRA
  ext ⟨⟨x₁, w₁⟩, c₁⟩ ⟨⟨x₂, w₂⟩, c₂⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, walkAliceCtrlRA,
    Matrix.of_apply, Matrix.one_apply]
  rcases he1 : (walkWorkEquiv n b T).symm w₁ with ⟨k₁, idx₁, buf₁⟩
  rcases he2 : (walkWorkEquiv n b T).symm w₂ with ⟨k₂, idx₂, buf₂⟩
  by_cases hs : x₁ = x₂ ∧ k₁ = k₂ ∧ buf₁ = buf₂ ∧ c₁ = c₂
  · rcases hs with ⟨rfl, rfl, rfl, rfl⟩
    have hsum : (∑ z : ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool,
          (if x₁ = z.1.1 ∧ k₁ = ((walkWorkEquiv n b T).symm z.1.2).1 ∧
              buf₁ = ((walkWorkEquiv n b T).symm z.1.2).2.2 ∧ c₁ = z.2 then
            (if s < k₁.1 then RA.map Complex.ofReal idx₁ ((walkWorkEquiv n b T).symm z.1.2).2.1
             else if idx₁ = ((walkWorkEquiv n b T).symm z.1.2).2.1 then 1 else 0) else 0) *
          starRingEnd ℂ (if x₁ = z.1.1 ∧ k₁ = ((walkWorkEquiv n b T).symm z.1.2).1 ∧
              buf₁ = ((walkWorkEquiv n b T).symm z.1.2).2.2 ∧ c₁ = z.2 then
            (if s < k₁.1 then RA.map Complex.ofReal idx₂ ((walkWorkEquiv n b T).symm z.1.2).2.1
             else if idx₂ = ((walkWorkEquiv n b T).symm z.1.2).2.1 then 1 else 0) else 0)) =
        if idx₁ = idx₂ then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [← Fintype.sum_equiv (walkWorkEquiv n b T) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, true_and]
        rw [Finset.sum_eq_single k₁]
        · have hinner (idx : Fin (n + 1)) : (∑ buf : BitString (walkMsgLen n b), ∑ c : Bool,
              (if buf₁ = buf ∧ c₁ = c then
                (if s < k₁.1 then RA.map Complex.ofReal idx₁ idx
                 else if idx₁ = idx then 1 else 0) else 0) *
              starRingEnd ℂ (if buf₁ = buf ∧ c₁ = c then
                (if s < k₁.1 then RA.map Complex.ofReal idx₂ idx
                 else if idx₂ = idx then 1 else 0) else 0)) =
              (if s < k₁.1 then RA.map Complex.ofReal idx₁ idx
               else if idx₁ = idx then 1 else 0) *
                starRingEnd ℂ
                  (if s < k₁.1 then RA.map Complex.ofReal idx₂ idx
                   else if idx₂ = idx then 1 else 0) := by
            rw [Finset.sum_eq_single buf₁]
            · rw [Finset.sum_eq_single c₁]
              · simp
              · intro c _ hc; simp [Ne.symm hc]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro buf _ hbuf; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hbuf]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [true_and]
          simp_rw [hinner]
          by_cases hsk : s < k₁.1
          · simp only [hsk, ↓reduceIte]
            have hmul := congrFun (congrFun hRAℂ_unit idx₁) idx₂
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hmul
          · simp only [hsk, ↓reduceIte]
            rw [Finset.sum_eq_single idx₁]
            · simp [eq_comm]
            · intro idx _ hidx; simp [Ne.symm hidx]
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hiff : idx₁ = idx₂ ↔ ((x₁, w₁), c₁) = ((x₁, w₂), c₁) := by
      simp only [Prod.mk.injEq, true_and, and_true]
      constructor
      · rintro rfl; exact (walkWorkEquiv n b T).symm.injective (by rw [he1, he2])
      · rintro rfl; rw [he1] at he2; exact (Prod.mk.inj (Prod.mk.inj he2).2).1
    simp [hiff]
  · have hne : ((x₁, w₁), c₁) ≠ ((x₂, w₂), c₂) := by
      intro h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj h
      rw [he1] at he2
      exact hs ⟨rfl, (Prod.mk.inj he2).1, (Prod.mk.inj (Prod.mk.inj he2).2).2, rfl⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : x₁ = z.1.1 ∧ k₁ = ((walkWorkEquiv n b T).symm z.1.2).1 ∧
        buf₁ = ((walkWorkEquiv n b T).symm z.1.2).2.2 ∧ c₁ = z.2
    · have h2 : ¬(x₂ = z.1.1 ∧ k₂ = ((walkWorkEquiv n b T).symm z.1.2).1 ∧
          buf₂ = ((walkWorkEquiv n b T).symm z.1.2).2.2 ∧ c₂ = z.2) := fun h2 =>
        hs ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm,
          h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩
      simp [h1, h2]
    · simp [h1]

/-- Alice's bit-XOR permutation loading bit `r` of `walkPackMsg s` onto the channel qubit. -/
@[expose] noncomputable def walkAliceXorBit {n b T : ℕ} (s : ℕ) (r : Fin (walkMsgLen n b)) :
    Equiv.Perm (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) :=
  { toFun := fun ((x, w), c) =>
      ((x, w), xor c (walkPackMsg s x ((walkWorkEquiv n b T).symm w).1
        ((walkWorkEquiv n b T).symm w).2.1 r))
    invFun := fun ((x, w), c) =>
      ((x, w), xor c (walkPackMsg s x ((walkWorkEquiv n b T).symm w).1
        ((walkWorkEquiv n b T).symm w).2.1 r))
    left_inv := fun ((x, w), c) => by simp
    right_inv := fun ((x, w), c) => by simp }

theorem walkAliceXorBit_symm_apply {n b T : ℕ} (s : ℕ) (r : Fin (walkMsgLen n b))
    (x : Fin n → BitString b) (w : Fin (Fintype.card (WalkWork n b T))) (c : Bool) :
    (walkAliceXorBit (T := T) s r).symm ((x, w), c) =
      ((x, w), xor c (walkPackMsg s x ((walkWorkEquiv n b T).symm w).1
        ((walkWorkEquiv n b T).symm w).2.1 r)) := rfl

/-- Permutation matrix for `walkAliceXorBit`. -/
noncomputable abbrev walkAliceXorMat {n b T : ℕ} (s : ℕ) (r : Fin (walkMsgLen n b)) :
    Matrix (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool)
      (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) ℂ :=
  Matrix.of fun a b' => if a = walkAliceXorBit s r b' then 1 else 0

/-- Alice's readout permutation flipping the channel qubit when the clock register equals `0`. -/
@[expose] noncomputable def walkAliceReadoutPerm (n b T : ℕ) :
    Equiv.Perm (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) :=
  { toFun := fun ((x, w), c) => ((x, w), xor c (decide (((walkWorkEquiv n b T).symm w).1.1 = 0)))
    invFun := fun ((x, w), c) => ((x, w), xor c (decide (((walkWorkEquiv n b T).symm w).1.1 = 0)))
    left_inv := fun ((x, w), c) => by simp
    right_inv := fun ((x, w), c) => by simp }

theorem walkAliceReadoutPerm_symm_apply (n b T : ℕ) (x : Fin n → BitString b)
    (w : Fin (Fintype.card (WalkWork n b T))) (c : Bool) :
    (walkAliceReadoutPerm n b T).symm ((x, w), c) =
      ((x, w), xor c (decide (((walkWorkEquiv n b T).symm w).1.1 = 0))) := rfl

/-- Permutation matrix for `walkAliceReadoutPerm`. -/
noncomputable abbrev walkAliceReadoutMat (n b T : ℕ) :
    Matrix (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool)
      (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) ℂ :=
  Matrix.of fun a b' => if a = walkAliceReadoutPerm n b T b' then 1 else 0

/-- Bob's permutation swapping the channel qubit with bit `r` of his message buffer. -/
@[expose] noncomputable def walkBobSwapBit {n b T : ℕ} (r : Fin (walkMsgLen n b)) :
    Equiv.Perm (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)))) :=
  { toFun := fun (c, (y, w)) =>
      let p := (walkWorkEquiv n b T).symm w
      (p.2.2 r, (y, walkWorkEquiv n b T (p.1, p.2.1, Function.update p.2.2 r c)))
    invFun := fun (c, (y, w)) =>
      let p := (walkWorkEquiv n b T).symm w
      (p.2.2 r, (y, walkWorkEquiv n b T (p.1, p.2.1, Function.update p.2.2 r c)))
    left_inv := fun (c, (y, w)) => by
      ext
      · simp
      · rfl
      · simp [Function.update_idem, Function.update_eq_self]
    right_inv := fun (c, (y, w)) => by
      ext
      · simp
      · rfl
      · simp [Function.update_idem, Function.update_eq_self] }

theorem walkBobSwapBit_symm_apply {n b T : ℕ} (r : Fin (walkMsgLen n b)) (c : Bool)
    (y : Fin n → BitString b) (w : Fin (Fintype.card (WalkWork n b T))) :
    (walkBobSwapBit (T := T) r).symm (c, (y, w)) =
      let p := (walkWorkEquiv n b T).symm w
      (p.2.2 r, (y, walkWorkEquiv n b T (p.1, p.2.1, Function.update p.2.2 r c))) := rfl

/-- Permutation matrix for `walkBobSwapBit`. -/
noncomputable abbrev walkBobSwapMat {n b T : ℕ} (r : Fin (walkMsgLen n b)) :
    Matrix (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))))
      (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)))) ℂ :=
  Matrix.of fun a b' => if a = walkBobSwapBit r b' then 1 else 0

/-- Bob's diagonal phase matrix applying `walkBobPhase` to his received buffer. -/
@[expose] noncomputable def walkBobPhaseMat {n b T : ℕ} (pol : Fin n → Bool) :
    Matrix (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))))
      (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)))) ℂ :=
  Matrix.diagonal fun (_, (y, w)) => walkBobPhase pol y ((walkWorkEquiv n b T).symm w).2.2

theorem walkBobPhaseMat_apply {n b T : ℕ} (pol : Fin n → Bool)
    (p₁ p₂ : Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)))) :
    walkBobPhaseMat pol p₁ p₂ =
      if p₁ = p₂ then walkBobPhase pol p₁.2.1 ((walkWorkEquiv n b T).symm p₁.2.2).2.2
      else 0 := by
  simp only [walkBobPhaseMat, Matrix.diagonal_apply]

/-- Unitarity of Bob's diagonal phase matrix `walkBobPhaseMat`. -/
theorem walkBobPhaseMat_unitary {n b T : ℕ} (pol : Fin n → Bool) :
    walkBobPhaseMat (b := b) (T := T) pol * (walkBobPhaseMat (b := b) (T := T) pol)ᴴ = 1 := by
  ext a b'
  simp only [walkBobPhaseMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Complex.star_def, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    by_cases hab : a = b'
    · subst hab
      simp only [↓reduceIte, walkBobPhase]
      split_ifs <;> norm_num
    · simp [hab, Ne.symm hab]
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Alice's round-indexed unitary schedule in `walkProtocol`. -/
@[expose] noncomputable def walkAliceRound {n b T : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin (walkRounds n b T)) :
    Matrix (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool)
      (((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool) ℂ :=
  if r.1 = 0 then walkAliceHT hT
  else if r.1 = 2 + (T - 1) * walkBlockLen n b then walkAliceReadoutMat n b T * walkAliceHT hT
  else if hlt : 2 ≤ r.1 ∧ r.1 < 2 + (T - 1) * walkBlockLen n b then
    let s := (r.1 - 2) / walkBlockLen n b
    let off := (r.1 - 2) % walkBlockLen n b
    if h1 : off < 2 * walkMsgLen n b then walkAliceXorMat s ⟨off / 2, by omega⟩
    else if h2 : 2 * walkMsgLen n b + 4 ≤ off ∧ off < 4 * walkMsgLen n b + 3 then
      walkAliceXorMat s ⟨(off - (2 * walkMsgLen n b + 4)) / 2, by omega⟩
    else if off = 4 * walkMsgLen n b + 4 then walkAliceCtrlRA RA s
    else 1
  else 1

/-- Bob's round-indexed unitary schedule in `walkProtocol`. -/
@[expose] noncomputable def walkBobRound {n b T : ℕ} (pol : Fin n → Bool)
    (r : Fin (walkRounds n b T)) :
    Matrix (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))))
      (Bool × ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T)))) ℂ :=
  if hlt : 2 ≤ r.1 ∧ r.1 < 2 + (T - 1) * walkBlockLen n b then
    let off := (r.1 - 2) % walkBlockLen n b
    if h1 : off < 2 * walkMsgLen n b then walkBobSwapMat ⟨off / 2, by omega⟩
    else if off = 2 * walkMsgLen n b + 1 then walkBobPhaseMat pol
    else if h2 : 2 * walkMsgLen n b + 3 ≤ off ∧ off < 4 * walkMsgLen n b + 3 then
      walkBobSwapMat ⟨(off - (2 * walkMsgLen n b + 3)) / 2, by omega⟩
    else 1
  else 1

/-- Explicit 1-qubit-channel quantum protocol simulating a `T`-step walk over `G^n`. -/
@[expose] noncomputable def walkProtocol {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1) :
    QuantumProtocol (Fin n → BitString b) (Fin n → BitString b) (walkRounds n b T) where
  dim := Fintype.card (WalkWork n b T)
  ent w := if w = walkWorkEquiv n b T (⟨0, hT⟩, 0, fun _ => false) then 1 else 0
  ent_norm := by
    rw [Finset.sum_eq_single (walkWorkEquiv n b T (⟨0, hT⟩, 0, fun _ => false))] <;> simp
  aliceU := walkAliceRound hT RA
  aliceU_unitary r := by
    simp only [walkAliceRound]
    split_ifs
    · exact walkAliceHT_unitary hT
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (walkAliceHT hT), walkAliceHT_unitary hT, Matrix.one_mul]
      exact perm_unitary (walkAliceReadoutPerm n b T)
    · exact perm_unitary _
    · exact perm_unitary _
    · exact walkAliceCtrlRA_unitary RA hRA _
    · simp
    · simp
  bobU := walkBobRound pol
  bobU_unitary r := by
    simp only [walkBobRound]
    split_ifs
    · exact perm_unitary _
    · exact walkBobPhaseMat_unitary pol
    · exact perm_unitary _
    · simp
    · simp

/-! ### Round-schedule lookup lemmas -/

/-- Within block `s` (`s + 1 ≤ T - 1`), offset `off < B` stays below round `2 + (T - 1) B`. -/
theorem walk_block_lt {n b T s off : ℕ} (hs : s + 1 ≤ T - 1)
    (hoff : off < walkBlockLen n b) :
    2 + s * walkBlockLen n b + off < 2 + (T - 1) * walkBlockLen n b := by
  have h1 : (s + 1) * walkBlockLen n b ≤ (T - 1) * walkBlockLen n b :=
    Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, one_mul] at h1
  omega

/-- Division and remainder decomposition of a block round index `2 + s * B + off`. -/
theorem walk_block_div_mod {n b s off : ℕ} (hoff : off < walkBlockLen n b) :
    (2 + s * walkBlockLen n b + off - 2) / walkBlockLen n b = s ∧
    (2 + s * walkBlockLen n b + off - 2) % walkBlockLen n b = off := by
  have hBpos : 0 < walkBlockLen n b := by dsimp only [walkBlockLen]; omega
  have heq : 2 + s * walkBlockLen n b + off - 2 = off + walkBlockLen n b * s := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, add_comm, mul_comm]
  rw [heq, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hoff, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
  exact ⟨rfl, rfl⟩

/-- Alice's gate during the send sub-phase of block `s`. -/
theorem walkAliceRound_send {n b T s m : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : s + 1 ≤ T - 1) (hm : m < walkMsgLen n b)
    (hr : 2 + s * walkBlockLen n b + 2 * m < walkRounds n b T) :
    walkAliceRound hT RA ⟨2 + s * walkBlockLen n b + 2 * m, hr⟩ =
      walkAliceXorMat s ⟨m, hm⟩ := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have hlt := walk_block_lt hs (by omega : 2 * m < walkBlockLen n b)
  obtain ⟨hdiv, hmod⟩ := walk_block_div_mod (s := s) (by omega : 2 * m < walkBlockLen n b)
  simp only [walkAliceRound, show 2 + s * walkBlockLen n b + 2 * m ≠ 0 by omega, ↓reduceIte,
    show 2 + s * walkBlockLen n b + 2 * m ≠ 2 + (T - 1) * walkBlockLen n b by omega,
    show 2 ≤ 2 + s * walkBlockLen n b + 2 * m by omega, hlt, and_self, ↓reduceDIte, hdiv, hmod,
    show 2 * m < 2 * walkMsgLen n b by omega]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- Bob's gate during the send sub-phase of block `s`. -/
theorem walkBobRound_send {n b T s m : ℕ} (pol : Fin n → Bool) (hs : s + 1 ≤ T - 1)
    (hm : m < walkMsgLen n b)
    (hr : 2 + s * walkBlockLen n b + 2 * m + 1 < walkRounds n b T) :
    walkBobRound (T := T) pol ⟨2 + s * walkBlockLen n b + 2 * m + 1, hr⟩ =
      walkBobSwapMat ⟨m, hm⟩ := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have heq : 2 + s * walkBlockLen n b + 2 * m + 1 = 2 + s * walkBlockLen n b + (2 * m + 1) := by
    omega
  have hlt : 2 + s * walkBlockLen n b + 2 * m + 1 < 2 + (T - 1) * walkBlockLen n b := by
    rw [heq]; exact walk_block_lt hs (by omega)
  have hmod : (2 + s * walkBlockLen n b + 2 * m + 1 - 2) % walkBlockLen n b = 2 * m + 1 := by
    rw [heq]; exact (walk_block_div_mod (s := s) (by omega)).2
  simp only [walkBobRound, show 2 ≤ 2 + s * walkBlockLen n b + 2 * m + 1 by omega, hlt,
    and_self, ↓reduceDIte, hmod, show 2 * m + 1 < 2 * walkMsgLen n b by omega]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- Bob's gate during the uncompute sub-phase of block `s`. -/
theorem walkBobRound_uncomp {n b T s m : ℕ} (pol : Fin n → Bool) (hs : s + 1 ≤ T - 1)
    (hm : m < walkMsgLen n b)
    (hr : 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m < walkRounds n b T) :
    walkBobRound (T := T) pol
      ⟨2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m, hr⟩ =
      walkBobSwapMat ⟨m, hm⟩ := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have heq : 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m =
      2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 3 + 2 * m) := by omega
  have hlt : 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m <
      2 + (T - 1) * walkBlockLen n b := by
    rw [heq]; exact walk_block_lt hs (by omega)
  have hmod : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m - 2) %
      walkBlockLen n b = 2 * walkMsgLen n b + 3 + 2 * m := by
    rw [heq]; exact (walk_block_div_mod (s := s) (by omega)).2
  simp only [walkBobRound,
    show 2 ≤ 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m by omega, hlt,
    and_self, ↓reduceDIte, hmod,
    show ¬ 2 * walkMsgLen n b + 3 + 2 * m < 2 * walkMsgLen n b by omega,
    show 2 * walkMsgLen n b + 3 + 2 * m ≠ 2 * walkMsgLen n b + 1 by omega, ↓reduceIte,
    show 2 * walkMsgLen n b + 3 ≤ 2 * walkMsgLen n b + 3 + 2 * m ∧
      2 * walkMsgLen n b + 3 + 2 * m < 4 * walkMsgLen n b + 3 by omega]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- Alice's gate during the uncompute sub-phase of block `s`. -/
theorem walkAliceRound_uncomp {n b T s m : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : s + 1 ≤ T - 1) (hm : m < walkMsgLen n b)
    (hr : 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 < walkRounds n b T) :
    walkAliceRound hT RA
      ⟨2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1, hr⟩ =
      walkAliceXorMat s ⟨m, hm⟩ := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have heq : 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 =
      2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 4 + 2 * m) := by omega
  have hlt : 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 <
      2 + (T - 1) * walkBlockLen n b := by
    rw [heq]; exact walk_block_lt hs (by omega)
  have hdm : (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 - 2) /
      walkBlockLen n b = s ∧
      (2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 - 2) %
      walkBlockLen n b = 2 * walkMsgLen n b + 4 + 2 * m := by
    rw [heq]; exact walk_block_div_mod (s := s) (by omega)
  simp only [walkAliceRound,
    show 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 ≠ 0 by omega,
    show 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 ≠
      2 + (T - 1) * walkBlockLen n b by omega, ↓reduceIte,
    show 2 ≤ 2 + s * walkBlockLen n b + 2 * walkMsgLen n b + 3 + 2 * m + 1 by omega,
    hlt, and_self, ↓reduceDIte, hdm.1, hdm.2,
    show ¬ 2 * walkMsgLen n b + 4 + 2 * m < 2 * walkMsgLen n b by omega,
    show 2 * walkMsgLen n b + 4 ≤ 2 * walkMsgLen n b + 4 + 2 * m ∧
      2 * walkMsgLen n b + 4 + 2 * m < 4 * walkMsgLen n b + 3 by omega]
  congr 1; exact Fin.ext (by dsimp; omega)

/-- Alice's idle rounds (`off = 2M` and `off = 2M + 2`) apply the identity matrix. -/
theorem walkAliceRound_idle {n b T s off : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : s + 1 ≤ T - 1)
    (hoff : off = 2 * walkMsgLen n b ∨ off = 2 * walkMsgLen n b + 2)
    (hr : 2 + s * walkBlockLen n b + off < walkRounds n b T) :
    walkAliceRound hT RA ⟨2 + s * walkBlockLen n b + off, hr⟩ = 1 := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have hlt := walk_block_lt hs (by omega : off < walkBlockLen n b)
  obtain ⟨_, hmod⟩ := walk_block_div_mod (s := s) (by omega : off < walkBlockLen n b)
  simp only [walkAliceRound, show 2 + s * walkBlockLen n b + off ≠ 0 by omega,
    show 2 + s * walkBlockLen n b + off ≠ 2 + (T - 1) * walkBlockLen n b by omega, ↓reduceIte,
    show 2 ≤ 2 + s * walkBlockLen n b + off by omega, hlt, and_self, ↓reduceDIte, hmod,
    show ¬ off < 2 * walkMsgLen n b by omega,
    show ¬ (2 * walkMsgLen n b + 4 ≤ off ∧ off < 4 * walkMsgLen n b + 3) by omega,
    show off ≠ 4 * walkMsgLen n b + 4 by omega]

/-- Bob's phase round (`off = 2M + 1`) applies `walkBobPhaseMat pol`. -/
theorem walkBobRound_phase {n b T s : ℕ} (pol : Fin n → Bool) (hs : s + 1 ≤ T - 1)
    (hr : 2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 1) < walkRounds n b T) :
    walkBobRound (T := T) pol ⟨2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 1), hr⟩ =
      walkBobPhaseMat pol := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have hlt := walk_block_lt hs (by omega : 2 * walkMsgLen n b + 1 < walkBlockLen n b)
  have hmod :=
    (walk_block_div_mod (s := s) (by omega : 2 * walkMsgLen n b + 1 < walkBlockLen n b)).2
  simp only [walkBobRound,
    show 2 ≤ 2 + s * walkBlockLen n b + (2 * walkMsgLen n b + 1) by omega, hlt, and_self,
    ↓reduceDIte, hmod, show ¬ 2 * walkMsgLen n b + 1 < 2 * walkMsgLen n b by omega, ↓reduceIte]

/-- Bob's idle rounds (`off = 4M + 3` and `off = 4M + 5`) apply the identity matrix. -/
theorem walkBobRound_idle {n b T s off : ℕ} (pol : Fin n → Bool) (hs : s + 1 ≤ T - 1)
    (hoff : off = 4 * walkMsgLen n b + 3 ∨ off = 4 * walkMsgLen n b + 5)
    (hr : 2 + s * walkBlockLen n b + off < walkRounds n b T) :
    walkBobRound (T := T) pol ⟨2 + s * walkBlockLen n b + off, hr⟩ = 1 := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have hlt := walk_block_lt hs (by omega : off < walkBlockLen n b)
  have hmod := (walk_block_div_mod (s := s) (by omega : off < walkBlockLen n b)).2
  simp only [walkBobRound, show 2 ≤ 2 + s * walkBlockLen n b + off by omega, hlt, and_self,
    ↓reduceDIte, hmod, show ¬ off < 2 * walkMsgLen n b by omega,
    show off ≠ 2 * walkMsgLen n b + 1 by omega, ↓reduceIte,
    show ¬ (2 * walkMsgLen n b + 3 ≤ off ∧ off < 4 * walkMsgLen n b + 3) by omega]

/-- Alice's reflection round (`off = 4M + 4`) applies `walkAliceCtrlRA RA s`. -/
theorem walkAliceRound_ctrlRA {n b T s : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hs : s + 1 ≤ T - 1)
    (hr : 2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 4) < walkRounds n b T) :
    walkAliceRound hT RA ⟨2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 4), hr⟩ =
      walkAliceCtrlRA RA s := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  have hlt := walk_block_lt hs (by omega : 4 * walkMsgLen n b + 4 < walkBlockLen n b)
  obtain ⟨hdiv, hmod⟩ :=
    walk_block_div_mod (s := s) (by omega : 4 * walkMsgLen n b + 4 < walkBlockLen n b)
  simp only [walkAliceRound,
    show 2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 4) ≠ 0 by omega,
    show 2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 4) ≠
      2 + (T - 1) * walkBlockLen n b by omega, ↓reduceIte,
    show 2 ≤ 2 + s * walkBlockLen n b + (4 * walkMsgLen n b + 4) by omega,
    hlt, and_self, ↓reduceDIte, hdiv, hmod,
    show ¬ 4 * walkMsgLen n b + 4 < 2 * walkMsgLen n b by omega,
    show ¬ (2 * walkMsgLen n b + 4 ≤ 4 * walkMsgLen n b + 4 ∧
      4 * walkMsgLen n b + 4 < 4 * walkMsgLen n b + 3) by omega]

/-- Every multiple of `walkBlockLen n b` is even. -/
theorem walkBlockLen_mul_mod_two (n b k : ℕ) : (k * walkBlockLen n b) % 2 = 0 := by
  have hB : walkBlockLen n b = 4 * walkMsgLen n b + 6 := rfl
  rw [Nat.mul_mod, hB, show (4 * walkMsgLen n b + 6) % 2 = 0 by omega, mul_zero, Nat.zero_mod]

/-- Round `0` of Alice's schedule applies `walkAliceHT hT`. -/
theorem walkAliceRound_zero {n b T : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hr : 0 < walkRounds n b T) :
    walkAliceRound hT RA ⟨0, hr⟩ = walkAliceHT hT := by
  simp [walkAliceRound]

/-- Round `1` of Bob's schedule is the identity matrix. -/
theorem walkBobRound_one {n b T : ℕ} (pol : Fin n → Bool) (hr : 1 < walkRounds n b T) :
    walkBobRound (T := T) pol ⟨1, hr⟩ = 1 := by
  simp [walkBobRound]

/-- The final round `2 + (T - 1) * walkBlockLen n b` of Alice's schedule applies
`walkAliceReadoutMat n b T * walkAliceHT hT`. -/
theorem walkAliceRound_final {n b T : ℕ} (hT : 0 < T)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hr : 2 + (T - 1) * walkBlockLen n b < walkRounds n b T) :
    walkAliceRound hT RA ⟨2 + (T - 1) * walkBlockLen n b, hr⟩ =
      walkAliceReadoutMat n b T * walkAliceHT hT := by
  simp only [walkAliceRound, show 2 + (T - 1) * walkBlockLen n b ≠ 0 by omega, ↓reduceIte]

/-- Initial state of `walkProtocol` typed directly over `Fin (Fintype.card (WalkWork n b T))`. -/
theorem walkProtocol_stateAfter_zero {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) :
    (walkProtocol hT pol RA hRA).stateAfter x y 0 (Nat.zero_le _) =
      (fun ((x', wA), c, (y', wB)) =>
        if x' = x ∧ y' = y ∧ wA = wB ∧ c = false then
          if wA = walkWorkEquiv n b T (⟨0, hT⟩, 0, fun _ => false) then 1 else 0
        else 0 :
        ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool ×
          ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) → ℂ) := rfl

/-- One Alice round of `walkProtocol`, typed directly over `Fin (Fintype.card (WalkWork n b T))`. -/
theorem walkProtocol_stateAfter_alice {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) {r : ℕ} (hr : r + 1 ≤ walkRounds n b T) (hpar : r % 2 = 0)
    (ψ : ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool ×
      ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) → ℂ)
    (hprev : (walkProtocol hT pol RA hRA).stateAfter x y r (Nat.le_of_succ_le hr) = ψ) :
    (walkProtocol hT pol RA hRA).stateAfter x y (r + 1) hr =
      QuantumProtocol.applyAlice (walkAliceRound hT RA ⟨r, hr⟩) ψ := by
  rw [QuantumProtocol.stateAfter_succ]
  simp only [hpar, ↓reduceIte]
  rw [hprev]
  rfl

/-- One Bob round of `walkProtocol`, typed directly over `Fin (Fintype.card (WalkWork n b T))`. -/
theorem walkProtocol_stateAfter_bob {n b T : ℕ} (hT : 0 < T) (pol : Fin n → Bool)
    (RA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hRA : RA * RAᵀ = 1)
    (x y : Fin n → BitString b) {r : ℕ} (hr : r + 1 ≤ walkRounds n b T) (hpar : r % 2 ≠ 0)
    (ψ : ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) × Bool ×
      ((Fin n → BitString b) × Fin (Fintype.card (WalkWork n b T))) → ℂ)
    (hprev : (walkProtocol hT pol RA hRA).stateAfter x y r (Nat.le_of_succ_le hr) = ψ) :
    (walkProtocol hT pol RA hRA).stateAfter x y (r + 1) hr =
      QuantumProtocol.applyBob (walkBobRound (T := T) pol ⟨r, hr⟩) ψ := by
  rw [QuantumProtocol.stateAfter_succ]
  simp only [hpar, ↓reduceIte]
  rw [hprev]
  rfl

end Papers.arxiv_2511_17227
