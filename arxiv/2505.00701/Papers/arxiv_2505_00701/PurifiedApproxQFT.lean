module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.QuantumAdders
public import Papers.arxiv_2505_00701.RandomizedApproxQFT

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purified Unitary Approximate QFT Circuit (Theorem 5)

This module formalizes **Theorem 5** (`thm:purified-approx-qft`, Section 4 & Appendix D of
`arXiv:2505.00701`): purifying the Weyl-Heisenberg 1-design randomization with `2n` uniform
control qubits, blocked quantum-quantum adders (`QuantumAdders`), and depth-`O(log(n / ε))`
approximate controlled phase gradients (Lemma 3, `WeylHeisenberg`) yields a single deterministic
`ArityBounded 2` unitary layered circuit on `3n + O(n / log(n / ε))` total qubits with depth
`O(log(n / ε))`, gate count `O(n log(n / ε))`, and squared error at most `ε` on every unit state.

## Main definitions

* `Papers.arxiv_2505_00701.purifiedStateEquiv`, `purifiedIso`: register isomorphism between
  `(ZMod(2^n)² × (Fin n → Bool))` and `3n` qubits.
* `Papers.arxiv_2505_00701.purifiedInitState`, `purifiedTargetState`: purified initial state
  `(1 / 2^n ∑ |r₁, r₂⟩) ⊗ |ψ⟩ ⊗ |0^A⟩` and its exact QFT image.
* `Papers.arxiv_2505_00701.purifiedApproxQftCircuit`: 5-stage deterministic unitary circuit.

## Main results

* `Papers.arxiv_2505_00701.purifiedApproxQft_error_le` and
  `Papers.arxiv_2505_00701.exists_purified_approx_qft`: **Theorem 5**
  (`thm:purified-approx-qft`).
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Theorem 5: The Unitary Approximate QFT (`thm:purified-approx-qft`) -/

section PurifiedApproxQFT

private theorem unitaryEquiv_mul_apply_gate {m : ℕ} (A B : Gate m) (φ : Qubits m) :
    unitaryEquiv (A * B) φ = unitaryEquiv A (unitaryEquiv B φ) := by
  rw [unitaryEquiv_mul]; rfl

/-- Wire embedding of `(r₂, x)` (`2n` wires) into `3n + A` wires: `[n, 2n)` and `[2n, 3n)`. -/
private def pgEmb1 (n A : ℕ) : Fin (n + n) ↪ Fin (3 * n + A) where
  toFun i := ⟨n + i.val, by have := i.isLt; omega⟩
  inj' i₁ i₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Wire embedding of `(r₁, x ∘ rev, anc)` (`2n + A` wires) into `3n + A` wires. -/
private def qqEmb1 (n A : ℕ) : Fin (2 * n + A) ↪ Fin (3 * n + A) where
  toFun i :=
    ⟨if i.val < n then i.val
     else if i.val < 2 * n then 3 * n - 1 - (i.val - n)
     else n + i.val, by have := i.isLt; split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have h1 := i₁.isLt; have h2 := i₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

/-- Wire embedding of the data register `x` (`n` wires) into `[2n, 3n)` of `3n + A` wires. -/
private def dataEmb (n A : ℕ) : Fin n ↪ Fin (3 * n + A) where
  toFun i := ⟨2 * n + i.val, by have := i.isLt; omega⟩
  inj' i₁ i₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Wire embedding of `(r₁, y ∘ rev)` (`2n` wires) into `[0, n)` and reversed `[2n, 3n)`. -/
private def pgEmb2 (n A : ℕ) : Fin (n + n) ↪ Fin (3 * n + A) where
  toFun i :=
    ⟨if i.val < n then i.val else 3 * n - 1 - (i.val - n), by
      have := i.isLt; split_ifs <;> omega⟩
  inj' i₁ i₂ h := by
    have hv := congrArg Fin.val h; dsimp at hv
    have h1 := i₁.isLt; have h2 := i₂.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)

/-- Wire embedding of `(r₂, y, anc)` (`2n + A` wires) into `[n, 3n + A)` of `3n + A` wires. -/
private def qqEmb2 (n A : ℕ) : Fin (2 * n + A) ↪ Fin (3 * n + A) where
  toFun i := ⟨n + i.val, by have := i.isLt; omega⟩
  inj' i₁ i₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private theorem pgEmb1_val (n A : ℕ) (i : Fin (n + n)) :
    (pgEmb1 n A i : ℕ) = n + i.val := by rfl

private theorem qqEmb1_val (n A : ℕ) (i : Fin (2 * n + A)) :
    (qqEmb1 n A i : ℕ) =
      if i.val < n then i.val else if i.val < 2 * n then 3 * n - 1 - (i.val - n) else n + i.val :=
  by rfl

private theorem dataEmb_val (n A : ℕ) (i : Fin n) :
    (dataEmb n A i : ℕ) = 2 * n + i.val := by rfl

private theorem pgEmb2_val (n A : ℕ) (i : Fin (n + n)) :
    (pgEmb2 n A i : ℕ) = if i.val < n then i.val else 3 * n - 1 - (i.val - n) := by rfl

private theorem qqEmb2_val (n A : ℕ) (i : Fin (2 * n + A)) :
    (qqEmb2 n A i : ℕ) = n + i.val := by rfl

/-- Concatenation equivalence `((r₁, r₂), x) ↦ Fin (3 * n) → Bool` (with `r₁, r₂` little-endian in
`[0, n)` and `[n, 2n)` and `x` in `[2n, 3n)`). -/
def purifiedStateEquiv (n : ℕ) :
    ((ZMod (2 ^ n) × ZMod (2 ^ n)) × (Fin n → Bool)) ≃ (Fin (3 * n) → Bool) where
  toFun q i :=
    if h1 : i.val < n then (bitsEquivZModLittle n).symm q.1.1 ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then (bitsEquivZModLittle n).symm q.1.2 ⟨i.val - n, by omega⟩
    else q.2 ⟨i.val - 2 * n, by have := i.isLt; omega⟩
  invFun s :=
    ((bitsEquivZModLittle n (fun i : Fin n => s ⟨i.val, by omega⟩),
      bitsEquivZModLittle n (fun i : Fin n => s ⟨n + i.val, by omega⟩)),
      fun i : Fin n => s ⟨2 * n + i.val, by omega⟩)
  left_inv q := by
    rcases q with ⟨⟨r₁, r₂⟩, x⟩
    ext
    · simp
    · have h2 : (fun i : Fin n =>
          if h1 : n + i.val < n then (bitsEquivZModLittle n).symm r₁ ⟨n + i.val, h1⟩
          else if h2 : n + i.val < 2 * n then
            (bitsEquivZModLittle n).symm r₂ ⟨n + i.val - n, by omega⟩
          else x ⟨n + i.val - 2 * n, by omega⟩) = (bitsEquivZModLittle n).symm r₂ := by
        funext i
        rw [dite_eq_right (by omega : ¬n + i.val < n),
          dite_eq_left (by have := i.isLt; omega : n + i.val < 2 * n)]
        exact congrArg ((bitsEquivZModLittle n).symm r₂) (Fin.ext (by dsimp; omega))
      change bitsEquivZModLittle n _ = r₂
      rw [h2, (bitsEquivZModLittle n).apply_symm_apply]
    · rename_i i
      simp only [dite_eq_right (by omega : ¬2 * n + i.val < n),
        dite_eq_right (by omega : ¬2 * n + i.val < 2 * n)]
      exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv s := by
    funext i
    simp only [(bitsEquivZModLittle n).symm_apply_apply]
    by_cases h1 : i.val < n
    · rw [dite_eq_left h1]
    · by_cases h2 : i.val < 2 * n
      · rw [dite_eq_right h1, dite_eq_left h2]; exact congrArg s (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right h1, dite_eq_right h2]; exact congrArg s (Fin.ext (by dsimp; omega))

/-- Linear isometry translating between `EuclideanSpace ℂ ((ZMod(2^n)² × (Fin n → Bool)))` and
`Qubits (3 * n)` via `purifiedStateEquiv n`. -/
noncomputable def purifiedIso (n : ℕ) :
    EuclideanSpace ℂ ((ZMod (2 ^ n) × ZMod (2 ^ n)) × (Fin n → Bool)) ≃ₗᵢ[ℂ] Qubits (3 * n) where
  toFun v := WithLp.toLp 2 fun s => v.ofLp ((purifiedStateEquiv n).symm s)
  invFun w := WithLp.toLp 2 fun q => w.ofLp (purifiedStateEquiv n q)
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  left_inv v := by ext q; simp
  right_inv w := by ext s; simp
  norm_map' v := by
    change ‖(WithLp.toLp 2 fun s => v.ofLp ((purifiedStateEquiv n).symm s) :
      Qubits (3 * n))‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 fun s => v.ofLp ((purifiedStateEquiv n).symm s) :
        Qubits (3 * n))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (purifiedStateEquiv n).symm _ _ (fun _ => rfl)
    nlinarith [norm_nonneg (WithLp.toLp 2 fun s => v.ofLp ((purifiedStateEquiv n).symm s) :
      Qubits (3 * n)), norm_nonneg v]

/-- Coordinate formula for `purifiedIso n`. -/
theorem purifiedIso_apply (n : ℕ)
    (v : EuclideanSpace ℂ ((ZMod (2 ^ n) × ZMod (2 ^ n)) × (Fin n → Bool)))
    (s : Fin (3 * n) → Bool) :
    (purifiedIso n v).ofLp s = v.ofLp ((purifiedStateEquiv n).symm s) := by rfl

/-- Initial purified state `(1 / 2^n ∑_{r₁, r₂} |r₁, r₂⟩) ⊗ |ψ⟩ ⊗ |0^A⟩` on `3n + A` qubits. -/
noncomputable def purifiedInitState (n A : ℕ) (ψ : Qubits n) : Qubits (3 * n + A) :=
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  padZeroState (3 * n) A
    (purifiedIso n (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ))

/-- Target purified state `(1 / 2^n ∑_{r₁, r₂} |r₁, r₂⟩) ⊗ |qftBitRev n ψ⟩ ⊗ |0^A⟩` on `3n + A`
qubits. -/
noncomputable def purifiedTargetState (n A : ℕ) (ψ : Qubits n) : Qubits (3 * n + A) :=
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  padZeroState (3 * n) A
    (purifiedIso n
      (unitaryEquiv (onSecond (qftBitRev n))
        (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ)))

/-- The 5-stage deterministic unitary approximate QFT circuit of **Theorem 5**
(`thm:purified-approx-qft`, Section 4 & Appendix D of `arXiv:2505.00701`) on
`3 * n + blockedAdderAncillas n L` qubits, using approximate controlled phase gradients of depth
`k` (Lemma 3), quantum-quantum adders of block size `L`, and the optimistic QFT of block size
`m`. -/
noncomputable def purifiedApproxQftCircuit (n m L k : ℕ) :
    LayeredCircuit (3 * n + blockedAdderAncillas n L) :=
  let A := blockedAdderAncillas n L
  LayeredCircuit.concat
    [ (approxCtrlPhaseGradCircuit n k).mapWires (pgEmb1 n A),
      (quantumQuantumAdderCircuit n L).mapWires (qqEmb1 n A),
      (optimisticQftNN1DCircuit n m).mapWires (dataEmb n A),
      (approxCtrlPhaseGradCircuit n k).inv.mapWires (pgEmb2 n A),
      (quantumQuantumAdderCircuit n L).mapWires (qqEmb2 n A) ]

/-- Ideal purified unitary obtained from `purifiedApproxQftCircuit` by replacing the two approximate
controlled phase gradients with the exact `ctrlPhaseGradUnitary n` and its inverse. -/
private noncomputable def purifiedIdealGate (n m L : ℕ) : Gate (3 * n + blockedAdderAncillas n L) :=
  let A := blockedAdderAncillas n L
  place (qqEmb2 n A) (quantumQuantumAdderCircuit n L).matrix *
    place (pgEmb2 n A) (ctrlPhaseGradUnitary n)⁻¹ *
    place (dataEmb n A) (optimisticQftNN1DCircuit n m).matrix *
    place (qqEmb1 n A) (quantumQuantumAdderCircuit n L).matrix *
    place (pgEmb1 n A) (ctrlPhaseGradUnitary n)

/-- Basis state `|r₁, r₂, x, 0^A⟩` in `Fin (3 * n + A) → Bool`. -/
private def purifiedBasis (n A : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool) :
    Fin (3 * n + A) → Bool :=
  fun i => if h : i.val < 3 * n then purifiedStateEquiv n ((r₁, r₂), x) ⟨i.val, h⟩ else false

private theorem purifiedBasis_of_lt1 {n A : ℕ} (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool)
    {k : Fin (3 * n + A)} (hk : k.val < n) :
    purifiedBasis n A r₁ r₂ x k = (bitsEquivZModLittle n).symm r₁ ⟨k.val, hk⟩ := by
  simp only [purifiedBasis, dite_eq_left (by omega : k.val < 3 * n), purifiedStateEquiv,
    Equiv.coe_fn_mk, dite_eq_left hk]

private theorem purifiedBasis_of_lt2 {n A : ℕ} (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool)
    {k : Fin (3 * n + A)} (hk1 : ¬k.val < n) (hk2 : k.val < 2 * n) :
    purifiedBasis n A r₁ r₂ x k = (bitsEquivZModLittle n).symm r₂ ⟨k.val - n, by omega⟩ := by
  simp only [purifiedBasis, dite_eq_left (by omega : k.val < 3 * n), purifiedStateEquiv,
    Equiv.coe_fn_mk, dite_eq_right hk1, dite_eq_left hk2]

private theorem purifiedBasis_of_lt3 {n A : ℕ} (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool)
    {k : Fin (3 * n + A)} (hk2 : ¬k.val < 2 * n) (hk3 : k.val < 3 * n) :
    purifiedBasis n A r₁ r₂ x k = x ⟨k.val - 2 * n, by omega⟩ := by
  simp only [purifiedBasis, dite_eq_left hk3, purifiedStateEquiv, Equiv.coe_fn_mk,
    dite_eq_right (by omega : ¬k.val < n), dite_eq_right hk2]

private theorem purifiedBasis_of_ge3 {n A : ℕ} (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool)
    {k : Fin (3 * n + A)} (hk3 : ¬k.val < 3 * n) :
    purifiedBasis n A r₁ r₂ x k = false := by
  simp only [purifiedBasis, dite_eq_right hk3]

private theorem padZeroState_purifiedIso_ket (n A : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool) :
    padZeroState (3 * n) A (purifiedIso n (prodState (ket (r₁, r₂)) (ket x))) =
      ket (purifiedBasis n A r₁ r₂ x) := by
  have h1 : prodState (ket (r₁, r₂)) (ket x) = ket ((r₁, r₂), x) := by
    ext ⟨p, u⟩
    simp only [prodState_apply, ket_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have h2 : purifiedIso n (ket ((r₁, r₂), x)) = ket (purifiedStateEquiv n ((r₁, r₂), x)) := by
    ext s
    rw [purifiedIso_apply]
    simp only [ket_apply]
    have hiff : (purifiedStateEquiv n).symm s = ((r₁, r₂), x) ↔
        s = purifiedStateEquiv n ((r₁, r₂), x) := (purifiedStateEquiv n).symm_apply_eq
    by_cases hs : s = purifiedStateEquiv n ((r₁, r₂), x)
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
    · rw [ite_eq_right (fun h => hs (hiff.mp h)), ite_eq_right hs]
  rw [h1, h2, padZeroState_ket]
  rfl

private theorem eval_pgEmb1_exact (n A : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool) :
    unitaryEquiv (place (pgEmb1 n A) (ctrlPhaseGradUnitary n)) (ket (purifiedBasis n A r₁ r₂ x)) =
      Complex.exp (2 * π * Complex.I * (r₂.val : ℂ) * (bitsToNatBig x : ℂ) / ((2 ^ n : ℕ) : ℂ)) •
        ket (purifiedBasis n A r₁ r₂ x) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    place_apply, ctrlPhaseGradUnitary_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hbitsL : bitsToNatLittle (fun i : Fin n =>
      (purifiedBasis n A r₁ r₂ x ∘ pgEmb1 n A) (Fin.castAdd n i)) = r₂.val := by
    have hcomp : (fun i : Fin n =>
        (purifiedBasis n A r₁ r₂ x ∘ pgEmb1 n A) (Fin.castAdd n i)) =
        (bitsEquivZModLittle n).symm r₂ := by
      funext i
      have hv : (pgEmb1 n A (Fin.castAdd n i) : ℕ) = n + i.val := by rw [pgEmb1_val]; simp
      simp only [Function.comp_apply]
      rw [purifiedBasis_of_lt2 r₁ r₂ x (by omega) (by have := i.isLt; omega)]
      exact congrArg ((bitsEquivZModLittle n).symm r₂) (Fin.ext (by dsimp; omega))
    rw [hcomp, ← bitsEquivZModLittle_val, (bitsEquivZModLittle n).apply_symm_apply]
  have hbitsB : bitsToNatBig (fun j : Fin n =>
      (purifiedBasis n A r₁ r₂ x ∘ pgEmb1 n A) (Fin.natAdd n j)) = bitsToNatBig x := by
    congr 1; funext j
    have hv : (pgEmb1 n A (Fin.natAdd n j) : ℕ) = 2 * n + j.val := by
      rw [pgEmb1_val, Fin.val_natAdd]; omega
    simp only [Function.comp_apply]
    rw [purifiedBasis_of_lt3 r₁ r₂ x (by omega) (by have := j.isLt; omega)]
    exact congrArg x (Fin.ext (by dsimp; omega))
  by_cases hy : y = purifiedBasis n A r₁ r₂ x
  · subst hy
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_left rfl, hbitsL, hbitsB]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ j, (¬∃ i, pgEmb1 n A i = j) → y j = purifiedBasis n A r₁ r₂ x j
    · rw [ite_eq_left h1]
      have hne : y ∘ pgEmb1 n A ≠ purifiedBasis n A r₁ r₂ x ∘ pgEmb1 n A := by
        intro heq; apply hy; funext j
        by_cases hj : ∃ i, pgEmb1 n A i = j
        · obtain ⟨i, rfl⟩ := hj; exact congrFun heq i
        · exact h1 j hj
      rw [ite_eq_right hne]
    · rw [ite_eq_right h1]

private theorem eval_pgEmb2_exact_inv (n A : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (y : Fin n → Bool) :
    unitaryEquiv (place (pgEmb2 n A) (ctrlPhaseGradUnitary n)⁻¹)
        (ket (purifiedBasis n A r₁ r₂ y)) =
      Complex.exp (2 * π * Complex.I * ((-r₁).val : ℂ) * (bitsToNatLittle y : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) •
        ket (purifiedBasis n A r₁ r₂ y) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  apply (unitaryEquiv (place (pgEmb2 n A) (ctrlPhaseGradUnitary n))).injective
  rw [← unitaryEquiv_mul_apply_gate, ← place_mul, mul_inv_cancel, place_one, unitaryEquiv_one,
    map_smul]
  have hfwd : unitaryEquiv (place (pgEmb2 n A) (ctrlPhaseGradUnitary n))
      (ket (purifiedBasis n A r₁ r₂ y)) =
      Complex.exp (2 * π * Complex.I * (r₁.val : ℂ) * (bitsToNatLittle y : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) •
        ket (purifiedBasis n A r₁ r₂ y) := by
    ext z
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, place_apply, ctrlPhaseGradUnitary_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    have hbitsL : bitsToNatLittle (fun i : Fin n =>
        (purifiedBasis n A r₁ r₂ y ∘ pgEmb2 n A) (Fin.castAdd n i)) = r₁.val := by
      have hcomp : (fun i : Fin n =>
          (purifiedBasis n A r₁ r₂ y ∘ pgEmb2 n A) (Fin.castAdd n i)) =
          (bitsEquivZModLittle n).symm r₁ := by
        funext i
        have hv : (pgEmb2 n A (Fin.castAdd n i) : ℕ) = i.val := by
          rw [pgEmb2_val, Fin.val_castAdd, ite_eq_left i.isLt]
        simp only [Function.comp_apply]
        rw [purifiedBasis_of_lt1 r₁ r₂ y (by rw [hv]; exact i.isLt)]
        exact congrArg ((bitsEquivZModLittle n).symm r₁) (Fin.ext hv)
      rw [hcomp, ← bitsEquivZModLittle_val, (bitsEquivZModLittle n).apply_symm_apply]
    have hbitsB : bitsToNatBig (fun j : Fin n =>
        (purifiedBasis n A r₁ r₂ y ∘ pgEmb2 n A) (Fin.natAdd n j)) = bitsToNatLittle y := by
      have hcomp : (fun j : Fin n =>
          (purifiedBasis n A r₁ r₂ y ∘ pgEmb2 n A) (Fin.natAdd n j)) =
          fun j => y j.rev := by
        funext j
        have hv : (pgEmb2 n A (Fin.natAdd n j) : ℕ) = 3 * n - 1 - j.val := by
          rw [pgEmb2_val, Fin.val_natAdd, ite_eq_right (by omega : ¬n + j.val < n)]; omega
        simp only [Function.comp_apply]
        rw [purifiedBasis_of_lt3 r₁ r₂ y (by have := j.isLt; omega) (by have := j.isLt; omega)]
        exact congrArg y (Fin.ext (by dsimp only; rw [hv, Fin.val_rev]; omega))
      rw [hcomp, bitsToNatBig_comp_rev]
    by_cases hz : z = purifiedBasis n A r₁ r₂ y
    · subst hz
      rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, ite_eq_left rfl, hbitsL, hbitsB]
    · rw [ite_eq_right hz]
      by_cases h1 : ∀ j, (¬∃ i, pgEmb2 n A i = j) → z j = purifiedBasis n A r₁ r₂ y j
      · rw [ite_eq_left h1]
        have hne : z ∘ pgEmb2 n A ≠ purifiedBasis n A r₁ r₂ y ∘ pgEmb2 n A := by
          intro heq; apply hz; funext j
          by_cases hj : ∃ i, pgEmb2 n A i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun heq i
          · exact h1 j hj
        rw [ite_eq_right hne]
      · rw [ite_eq_right h1]
  rw [hfwd, smul_smul]
  have h1 : Complex.exp (2 * π * Complex.I * ((-r₁).val : ℂ) * (bitsToNatLittle y : ℂ) /
        ((2 ^ n : ℕ) : ℂ)) *
      Complex.exp (2 * π * Complex.I * (r₁.val : ℂ) * (bitsToNatLittle y : ℂ) /
        ((2 ^ n : ℕ) : ℂ)) = 1 := by
    rw [← bitsEquivZModLittle_val y]
    have hadd := Complex.exp_add
      (2 * π * Complex.I * ((-r₁).val : ℂ) * ((bitsEquivZModLittle n y).val : ℂ) /
        ((2 ^ n : ℕ) : ℂ))
      (2 * π * Complex.I * (r₁.val : ℂ) * ((bitsEquivZModLittle n y).val : ℂ) /
        ((2 ^ n : ℕ) : ℂ))
    rw [← hadd]
    have hval : ((-r₁).val + r₁.val) % 2 ^ n = 0 := by
      have := ZMod.val_add (-r₁) r₁; rw [neg_add_cancel, ZMod.val_zero] at this; exact this.symm
    have hdiv : (-r₁).val + r₁.val = 2 ^ n * (((-r₁).val + r₁.val) / 2 ^ n) := by
      have := (Nat.mod_add_div ((-r₁).val + r₁.val) (2 ^ n)).symm
      rw [hval, zero_add] at this; exact this
    have hpow : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hcast : (((-r₁).val : ℂ) + (r₁.val : ℂ)) =
        ((2 ^ n : ℕ) : ℂ) * ((((-r₁).val + r₁.val) / 2 ^ n : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    have heq : 2 * (π : ℂ) * Complex.I * ((-r₁).val : ℂ) * ((bitsEquivZModLittle n y).val : ℂ) /
          ((2 ^ n : ℕ) : ℂ) +
        2 * (π : ℂ) * Complex.I * (r₁.val : ℂ) * ((bitsEquivZModLittle n y).val : ℂ) /
          ((2 ^ n : ℕ) : ℂ) =
        2 * (π : ℂ) * Complex.I *
          (((((-r₁).val + r₁.val) / 2 ^ n) * (bitsEquivZModLittle n y).val : ℕ) : ℂ) := by
      field_simp [hpow]
      push_cast at hcast ⊢
      linear_combination ((bitsEquivZModLittle n y).val : ℂ) * hcast
    rw [heq, exp_two_pi_I_nat]
  rw [h1, one_smul]

private theorem eval_qqEmb1_ket (n L : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool) :
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    unitaryEquiv
        (place (qqEmb1 n (blockedAdderAncillas n L)) (quantumQuantumAdderCircuit n L).matrix)
        (ket (purifiedBasis n (blockedAdderAncillas n L) r₁ r₂ x)) =
      ket (purifiedBasis n (blockedAdderAncillas n L) r₁ r₂
        ((bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁))) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set A := blockedAdderAncillas n L
  let a : Fin n → Bool := (bitsEquivZModLittle n).symm r₁
  let b : Fin n → Bool := fun i => x i.rev
  let x' : Fin n → Bool := (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁)
  have hcomp_gen : ∀ (w : Fin n → Bool), purifiedBasis n A r₁ r₂ w ∘ qqEmb1 n A =
      fun i : Fin (2 * n + A) =>
        if h1 : i.val < n then a ⟨i.val, h1⟩
        else if h2 : i.val < 2 * n then w (Fin.rev ⟨i.val - n, by omega⟩)
        else false := fun w => by
    funext i
    simp only [Function.comp_apply]
    by_cases h1 : i.val < n
    · have hv : (qqEmb1 n A i : ℕ) = i.val := by rw [qqEmb1_val, ite_eq_left h1]
      rw [dite_eq_left h1, purifiedBasis_of_lt1 r₁ r₂ w (by omega)]
      exact congrArg a (Fin.ext hv)
    · by_cases h2 : i.val < 2 * n
      · have hv : (qqEmb1 n A i : ℕ) = 3 * n - 1 - (i.val - n) := by
          rw [qqEmb1_val, ite_eq_right h1, ite_eq_left h2]
        rw [dite_eq_right h1, dite_eq_left h2,
          purifiedBasis_of_lt3 r₁ r₂ w (by omega) (by omega)]
        exact congrArg w (Fin.ext (by simp [Fin.rev, hv]; omega))
      · have hv : (qqEmb1 n A i : ℕ) = n + i.val := by
          rw [qqEmb1_val, ite_eq_right h1, ite_eq_right h2]
        rw [dite_eq_right h1, dite_eq_right h2, purifiedBasis_of_ge3 r₁ r₂ w (by omega)]
  have hx'_rev : natToBitsLittle n ((bitsToNatLittle b + bitsToNatLittle a) % 2 ^ n) =
      fun i => x' i.rev := by
    have ha_nat : bitsToNatLittle a = r₁.val := by
      rw [← bitsEquivZModLittle_val a]; simp [a]
    have hb_nat : bitsToNatLittle b = bitsToNatBig x := bitsToNatLittle_comp_rev x
    rw [ha_nat, hb_nat]
    apply (bitsEquivZModLittle n).injective
    apply ZMod.val_injective
    rw [bitsEquivZModLittle_val, bitsEquivZModLittle_val,
      bitsToNatLittle_natToBitsLittle n (Nat.mod_lt _ (by positivity)),
      bitsToNatLittle_comp_rev x', ← bitsEquivZModBig_val x',
      (bitsEquivZModBig n).apply_symm_apply, ZMod.val_add, bitsEquivZModBig_val]
  rw [← LayeredCircuit.matrix_mapWires]
  change ((quantumQuantumAdderCircuit n L).mapWires (qqEmb1 n A)).eval _ = _
  refine eval_mapWires_ket_single _ _ (by
    rw [hcomp_gen x]; exact eval_quantumQuantumAdderCircuit_ket n L a b) ?_ ?_
  · intro j hj
    have hrange : n ≤ j.val ∧ j.val < 2 * n := by
      by_contra hnot
      apply hj
      by_cases h1 : j.val < n
      · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
        rw [qqEmb1_val, ite_eq_left h1]
      · by_cases h2 : j.val < 2 * n
        · omega
        · by_cases h3 : j.val < 3 * n
          · refine ⟨⟨n + (3 * n - 1 - j.val), by omega⟩, Fin.ext ?_⟩
            rw [qqEmb1_val, ite_eq_right (by omega : ¬n + (3 * n - 1 - j.val) < n),
              ite_eq_left (by omega : n + (3 * n - 1 - j.val) < 2 * n)]
            dsimp only; omega
          · refine ⟨⟨j.val - n, by have := j.isLt; omega⟩, Fin.ext ?_⟩
            rw [qqEmb1_val, ite_eq_right (by omega : ¬j.val - n < n),
              ite_eq_right (by omega : ¬j.val - n < 2 * n)]
            dsimp only; omega
    rw [purifiedBasis_of_lt2 r₁ r₂ x (by omega) hrange.2,
      purifiedBasis_of_lt2 r₁ r₂ x' (by omega) hrange.2]
  · rw [hcomp_gen x', hx'_rev]

private theorem eval_qqEmb2_ket (n L : ℕ) (r₁ r₂ : ZMod (2 ^ n)) (y : Fin n → Bool) :
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    unitaryEquiv
        (place (qqEmb2 n (blockedAdderAncillas n L)) (quantumQuantumAdderCircuit n L).matrix)
        (ket (purifiedBasis n (blockedAdderAncillas n L) r₁ r₂ y)) =
      ket (purifiedBasis n (blockedAdderAncillas n L) r₁ r₂
        ((bitsEquivZModLittle n).symm (bitsEquivZModLittle n y + r₂))) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set A := blockedAdderAncillas n L
  let a : Fin n → Bool := (bitsEquivZModLittle n).symm r₂
  let y' : Fin n → Bool := (bitsEquivZModLittle n).symm (bitsEquivZModLittle n y + r₂)
  have hcomp_gen : ∀ (w : Fin n → Bool), purifiedBasis n A r₁ r₂ w ∘ qqEmb2 n A =
      fun i : Fin (2 * n + A) =>
        if h1 : i.val < n then a ⟨i.val, h1⟩
        else if h2 : i.val < 2 * n then w ⟨i.val - n, by omega⟩
        else false := fun w => by
    funext i
    have hv : (qqEmb2 n A i : ℕ) = n + i.val := qqEmb2_val n A i
    simp only [Function.comp_apply]
    by_cases h1 : i.val < n
    · rw [dite_eq_left h1, purifiedBasis_of_lt2 r₁ r₂ w (by omega) (by omega)]
      exact congrArg a (Fin.ext (by dsimp; omega))
    · by_cases h2 : i.val < 2 * n
      · rw [dite_eq_right h1, dite_eq_left h2,
          purifiedBasis_of_lt3 r₁ r₂ w (by omega) (by omega)]
        exact congrArg w (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right h1, dite_eq_right h2, purifiedBasis_of_ge3 r₁ r₂ w (by omega)]
  have hy'_eq : natToBitsLittle n ((bitsToNatLittle y + bitsToNatLittle a) % 2 ^ n) = y' := by
    have ha_nat : bitsToNatLittle a = r₂.val := by
      rw [← bitsEquivZModLittle_val a]; simp [a]
    rw [ha_nat]
    apply (bitsEquivZModLittle n).injective
    apply ZMod.val_injective
    rw [bitsEquivZModLittle_val, bitsToNatLittle_natToBitsLittle n (Nat.mod_lt _ (by positivity)),
      (bitsEquivZModLittle n).apply_symm_apply, ZMod.val_add, bitsEquivZModLittle_val]
  rw [← LayeredCircuit.matrix_mapWires]
  change ((quantumQuantumAdderCircuit n L).mapWires (qqEmb2 n A)).eval _ = _
  refine eval_mapWires_ket_single _ _ (by
    rw [hcomp_gen y]; exact eval_quantumQuantumAdderCircuit_ket n L a y) ?_ ?_
  · intro j hj
    have hlt : j.val < n := by
      by_contra hge
      exact hj ⟨⟨j.val - n, by have := j.isLt; omega⟩,
        Fin.ext (by rw [qqEmb2_val]; dsimp only; omega)⟩
    rw [purifiedBasis_of_lt1 r₁ r₂ y hlt, purifiedBasis_of_lt1 r₁ r₂ y' hlt]
  · rw [hcomp_gen y', hy'_eq]

private theorem eval_dataEmb_ket (n A : ℕ) (U : Gate n) (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool) :
    unitaryEquiv (place (dataEmb n A) U) (ket (purifiedBasis n A r₁ r₂ x)) =
      padZeroState (3 * n) A
        (purifiedIso n (prodState (ket (r₁, r₂)) (unitaryEquiv U (ket x)))) := by
  have hrhs : padZeroState (3 * n) A
      (purifiedIso n (prodState (ket (r₁, r₂)) (unitaryEquiv U (ket x)))) =
      ∑ y : Fin n → Bool, (U : Matrix _ _ ℂ) y x • ket (purifiedBasis n A r₁ r₂ y) := by
    have hU : unitaryEquiv U (ket x) = ∑ y : Fin n → Bool, (U : Matrix _ _ ℂ) y x • ket y := by
      ext z
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hps : prodState (ket (r₁, r₂)) (∑ y : Fin n → Bool, (U : Matrix _ _ ℂ) y x • ket y) =
        ∑ y : Fin n → Bool, (U : Matrix _ _ ℂ) y x • prodState (ket (r₁, r₂)) (ket y) := by
      ext ⟨p, u⟩
      simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hU, hps, map_sum, padZeroState_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, padZeroState_smul, padZeroState_purifiedIso_ket]
  rw [hrhs]
  ext z
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    place_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hcomp_data : ∀ w : Fin n → Bool, purifiedBasis n A r₁ r₂ w ∘ dataEmb n A = w := fun w => by
    funext i
    have hv : (dataEmb n A i : ℕ) = 2 * n + i.val := dataEmb_val n A i
    simp only [Function.comp_apply]
    rw [purifiedBasis_of_lt3 r₁ r₂ w (by omega) (by have := i.isLt; omega)]
    exact congrArg w (Fin.ext (by dsimp; omega))
  have hcomp_x : purifiedBasis n A r₁ r₂ x ∘ dataEmb n A = x := hcomp_data x
  have hnot_data : ∀ (w₁ w₂ : Fin n → Bool) (j : Fin (3 * n + A)),
      (¬∃ i : Fin n, dataEmb n A i = j) →
      purifiedBasis n A r₁ r₂ w₁ j = purifiedBasis n A r₁ r₂ w₂ j := fun w₁ w₂ j hj => by
    have hnot : ¬(2 * n ≤ j.val ∧ j.val < 3 * n) := by
      rintro ⟨hlo, hhi⟩
      exact hj ⟨⟨j.val - 2 * n, by omega⟩, Fin.ext (by rw [dataEmb_val]; dsimp only; omega)⟩
    by_cases h3 : j.val < 3 * n
    · have h2 : j.val < 2 * n := by omega
      by_cases h1 : j.val < n
      · rw [purifiedBasis_of_lt1 r₁ r₂ w₁ h1, purifiedBasis_of_lt1 r₁ r₂ w₂ h1]
      · rw [purifiedBasis_of_lt2 r₁ r₂ w₁ h1 h2, purifiedBasis_of_lt2 r₁ r₂ w₂ h1 h2]
    · rw [purifiedBasis_of_ge3 r₁ r₂ w₁ h3, purifiedBasis_of_ge3 r₁ r₂ w₂ h3]
  by_cases hrest : ∀ j : Fin (3 * n + A), (¬∃ i : Fin n, dataEmb n A i = j) →
      z j = purifiedBasis n A r₁ r₂ x j
  · rw [ite_eq_left hrest, hcomp_x]
    let y₀ : Fin n → Bool := z ∘ dataEmb n A
    have hz_eq : z = purifiedBasis n A r₁ r₂ y₀ := by
      funext j
      by_cases hj : ∃ i : Fin n, dataEmb n A i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (congrFun (hcomp_data y₀) i).symm
      · rw [hrest j hj, hnot_data x y₀ j hj]
    rw [Finset.sum_eq_single y₀]
    · rw [hz_eq, ite_eq_left rfl, hcomp_data y₀]
    · intro y _ hyy₀
      have hne : z ≠ purifiedBasis n A r₁ r₂ y := by
        intro heq; apply hyy₀
        have := congrArg (fun f => f ∘ dataEmb n A) (hz_eq.symm.trans heq)
        rw [hcomp_data y₀, hcomp_data y] at this; exact this.symm
      rw [ite_eq_right hne]
    · intro h; exact absurd (Finset.mem_univ y₀) h
  · rw [ite_eq_right hrest]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : z ≠ purifiedBasis n A r₁ r₂ y := by
      intro heq; apply hrest; intro j hj; rw [heq, hnot_data y x j hj]
    rw [ite_eq_right hne]

/-- Exact action of `purifiedIdealGate n m L` on `purifiedInitState`: it coincides with
`derandomizedUnitary` from Theorem 2 (`OptimisticCircuits`). -/
private theorem eval_purifiedIdealGate_eq_derandomized (n m L : ℕ) (ψ : Qubits n) :
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    unitaryEquiv (purifiedIdealGate n m L)
        (purifiedInitState n (blockedAdderAncillas n L) ψ) =
      padZeroState (3 * n) (blockedAdderAncillas n L)
        (purifiedIso n
          (unitaryEquiv
            (derandomizedUnitary (qftBitRev n) (optimisticQftNN1DCircuit n m).matrix
              (fun p : ZMod (2 ^ n) × ZMod (2 ^ n) => weylOpBig n p.1 p.2))
            (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ))) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set A := blockedAdderAncillas n L
  -- First prove on every basis product `|r₁, r₂⟩ ⊗ |x⟩`.
  have hbasis : ∀ (r₁ r₂ : ZMod (2 ^ n)) (x : Fin n → Bool),
      unitaryEquiv (purifiedIdealGate n m L)
          (padZeroState (3 * n) A (purifiedIso n (prodState (ket (r₁, r₂)) (ket x)))) =
        padZeroState (3 * n) A
          (purifiedIso n
            (unitaryEquiv
              (derandomizedUnitary (qftBitRev n) (optimisticQftNN1DCircuit n m).matrix
                (fun p : ZMod (2 ^ n) × ZMod (2 ^ n) => weylOpBig n p.1 p.2))
              (prodState (ket (r₁, r₂)) (ket x)))) := by
    intro r₁ r₂ x
    rw [derandomizedUnitary_eq_controlledUnitary, unitaryEquiv_controlledUnitary_prodState_ket]
    have hconj : ((qftBitRev n * weylOpBig n r₁ r₂ * (qftBitRev n)⁻¹)⁻¹ : Gate n) =
        weylOpLittle n r₂ (-r₁) := by
      have h1 : (qftBitRev n * weylOpBig n r₁ r₂ * (qftBitRev n)⁻¹)⁻¹ =
          qftBitRev n * (weylOpBig n r₁ r₂)⁻¹ * (qftBitRev n)⁻¹ := by group
      rw [h1, qftBitRev_conj_weylOpBig_inv]
    rw [hconj]
    rw [padZeroState_purifiedIso_ket]
    unfold purifiedIdealGate
    simp only [unitaryEquiv_mul_apply_gate]
    rw [eval_pgEmb1_exact, map_smul, eval_qqEmb1_ket, map_smul, eval_dataEmb_ket]
    set U_tilde := (optimisticQftNN1DCircuit n m).matrix
    set x1 : Fin n → Bool := (bitsEquivZModBig n).symm (bitsEquivZModBig n x + r₁)
    have hstep45 : ∀ φ : Qubits n,
        unitaryEquiv (place (qqEmb2 n A) (quantumQuantumAdderCircuit n L).matrix)
          (unitaryEquiv (place (pgEmb2 n A) (ctrlPhaseGradUnitary n)⁻¹)
            (padZeroState (3 * n) A (purifiedIso n (prodState (ket (r₁, r₂)) φ)))) =
        padZeroState (3 * n) A
          (purifiedIso n (prodState (ket (r₁,
            r₂)) (unitaryEquiv (weylOpLittle n r₂ (-r₁)) φ))) := by
      intro φ
      have hket_y : ∀ y : Fin n → Bool,
          unitaryEquiv (place (qqEmb2 n A) (quantumQuantumAdderCircuit n L).matrix)
            (unitaryEquiv (place (pgEmb2 n A) (ctrlPhaseGradUnitary n)⁻¹)
              (padZeroState (3 * n) A (purifiedIso n (prodState (ket (r₁, r₂)) (ket y))))) =
          padZeroState (3 * n) A
            (purifiedIso n
              (prodState (ket (r₁, r₂)) (unitaryEquiv (weylOpLittle n r₂ (-r₁)) (ket y)))) := by
        intro y
        rw [padZeroState_purifiedIso_ket, eval_pgEmb2_exact_inv, map_smul, eval_qqEmb2_ket]
        have hwl : unitaryEquiv (weylOpLittle n r₂ (-r₁)) (ket y) =
            Complex.exp (2 * π * Complex.I * ((-r₁).val : ℂ) * (bitsToNatLittle y : ℂ) /
                ((2 ^ n : ℕ) : ℂ)) •
              ket ((bitsEquivZModLittle n).symm (bitsEquivZModLittle n y + r₂)) := by
          ext z
          rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
          simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, weylOpLittle_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          have hiff : bitsEquivZModLittle n z = bitsEquivZModLittle n y + r₂ ↔
              z = (bitsEquivZModLittle n).symm (bitsEquivZModLittle n y + r₂) :=
            (bitsEquivZModLittle n).eq_symm_apply.symm
          by_cases hz : z = (bitsEquivZModLittle n).symm (bitsEquivZModLittle n y + r₂)
          · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
          · rw [ite_eq_right (fun h => hz (hiff.mp h)), ite_eq_right hz]
        have hps_smul : ∀ (c : ℂ) (u : Qubits n),
            prodState (ket (r₁, r₂)) (c • u) = c • prodState (ket (r₁, r₂)) u := fun c u => by
          ext ⟨p, v⟩; simp [prodState_apply]
        rw [hwl, hps_smul, map_smul, padZeroState_smul, padZeroState_purifiedIso_ket]
      have hps_sum : prodState (ket (r₁, r₂)) φ =
          ∑ y : Fin n → Bool, φ.ofLp y • prodState (ket (r₁, r₂)) (ket y) := by
        conv_lhs => rw [eq_sum_ket φ]
        ext ⟨p, v⟩
        simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hps_sum2 : prodState (ket (r₁, r₂)) (unitaryEquiv (weylOpLittle n r₂ (-r₁)) φ) =
          ∑ y : Fin n → Bool, φ.ofLp y •
            prodState (ket (r₁, r₂)) (unitaryEquiv (weylOpLittle n r₂ (-r₁)) (ket y)) := by
        conv_lhs => rw [eq_sum_ket φ, map_sum]
        ext ⟨p, v⟩
        simp only [prodState_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_smul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hps_sum, hps_sum2, map_sum, padZeroState_sum, map_sum, map_sum, map_sum, padZeroState_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, padZeroState_smul, map_smul, map_smul, map_smul, padZeroState_smul, hket_y y]
    rw [map_smul, map_smul, hstep45 (unitaryEquiv U_tilde (ket x1))]
    have hps_smul : ∀ (c : ℂ) (u : Qubits n),
        prodState (ket (r₁, r₂)) (c • u) = c • prodState (ket (r₁, r₂)) u := fun c u => by
      ext ⟨p, v⟩; simp [prodState_apply]
    rw [← padZeroState_smul, ← map_smul, ← hps_smul, ← map_smul, ← map_smul]
    congr 3
    simp only [weylOpBig_ket, map_smul]
    rfl
  -- Extend by linearity over `uniformControlState` and `ψ`.
  have hexpand : prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ =
      ∑ p : ZMod (2 ^ n) × ZMod (2 ^ n), ∑ x : Fin n → Bool,
        ((((Real.sqrt (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n))))⁻¹ : ℝ) : ℂ) * ψ.ofLp x) •
          prodState (ket p) (ket x) := by
    ext ⟨q, u⟩
    simp only [prodState_apply, uniformControlState_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro x _ hxu; simp [Ne.symm hxu]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro p _ hpq; simp [Ne.symm hpq]
    · intro h; exact absurd (Finset.mem_univ q) h
  unfold purifiedInitState
  dsimp only
  rw [hexpand, map_sum, padZeroState_sum, map_sum, map_sum, map_sum, padZeroState_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, padZeroState_sum, map_sum, map_sum, map_sum, padZeroState_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, padZeroState_smul, map_smul, map_smul, map_smul, padZeroState_smul,
    hbasis p.1 p.2 x]

/-- Depth bound for `purifiedApproxQftCircuit`. -/
theorem depth_purifiedApproxQftCircuit_le {n m L k : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (purifiedApproxQftCircuit n m L k).depth ≤
      20 * m + 344 * L + 136 * Nat.clog 2 (numBlocks n L) + 2 * k + 200 := by
  unfold purifiedApproxQftCircuit
  simp only [LayeredCircuit.depth_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_inv,
    depth_approxCtrlPhaseGradCircuit]
  have h1 := depth_quantumQuantumAdderCircuit_le n L hL
  have h2 := depth_optimisticQftNN1DCircuit_le (n := n) hm
  omega

/-- Gate-count bound for `purifiedApproxQftCircuit`. -/
theorem gateCount_purifiedApproxQftCircuit_le {n m L k : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (purifiedApproxQftCircuit n m L k).gateCount ≤
      20 * n * m + 680 * n * L + 2 * n * k + 650 * n := by
  unfold purifiedApproxQftCircuit
  simp only [LayeredCircuit.gateCount_concat, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, LayeredCircuit.gateCount_mapWires, LayeredCircuit.gateCount_inv]
  have h1 := gateCount_quantumQuantumAdderCircuit_le n L hL
  have h2 := gateCount_optimisticQftNN1DCircuit_le (n := n) hm
  have h3 := gateCount_approxCtrlPhaseGradCircuit_le n k
  nlinarith

/-- All gates in `purifiedApproxQftCircuit` have arity at most `2`. -/
theorem arityBounded_purifiedApproxQftCircuit (n m L k : ℕ) :
    (purifiedApproxQftCircuit n m L k).ArityBounded 2 := by
  unfold purifiedApproxQftCircuit
  refine LayeredCircuit.arityBounded_concat fun C hC => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_approxCtrlPhaseGradCircuit _ _)
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_quantumQuantumAdderCircuit _ _)
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_optimisticQftNN1DCircuit _ _)
  · exact LayeredCircuit.arityBounded_mapWires _
      (LayeredCircuit.arityBounded_inv (arityBounded_approxCtrlPhaseGradCircuit _ _))
  · exact LayeredCircuit.arityBounded_mapWires _ (arityBounded_quantumQuantumAdderCircuit _ _)

/-- Norm of `purifiedInitState n A ψ` equals `‖ψ‖`. -/
private theorem norm_purifiedInitState (n A : ℕ) (ψ : Qubits n) :
    ‖purifiedInitState n A ψ‖ = ‖ψ‖ := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  unfold purifiedInitState
  rw [norm_padZeroState, LinearIsometryEquiv.norm_map]
  have hsq : ‖prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hu : ∀ p : ZMod (2 ^ n) × ZMod (2 ^ n),
        (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))).ofLp p =
          (((Real.sqrt (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n))))⁻¹ : ℝ) : ℂ) :=
      uniformControlState_apply (ZMod (2 ^ n) × ZMod (2 ^ n))
    simp_rw [prodState_apply, hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (ZMod (2 ^ n) × ZMod (2 ^ n)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]
  nlinarith [norm_nonneg (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ),
    norm_nonneg ψ]

/-- **Theorem 5 (`thm:purified-approx-qft`, explicit circuit form)**:
For any `n, L : ℕ`, `ε > 0`, and unit state `ψ : Qubits n`, setting `m = oqftBlockSize n (ε / 9)`
and `k = approxCtrlPhaseGradDepth n (√ε / 3)`, the deterministic circuit
`purifiedApproxQftCircuit n m L k` approximates `I ⊗ QFT ⊗ I` on `purifiedInitState` with squared
error at most `ε`. -/
theorem purifiedApproxQft_error_le {n L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    let m := oqftBlockSize n (ε / 9)
    let k := approxCtrlPhaseGradDepth n (Real.sqrt ε / 3)
    let A := blockedAdderAncillas n L
    ‖(purifiedApproxQftCircuit n m L k).eval (purifiedInitState n A ψ) -
      purifiedTargetState n A ψ‖ ^ 2 ≤ ε := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  dsimp only
  set m := oqftBlockSize n (ε / 9)
  set k := approxCtrlPhaseGradDepth n (Real.sqrt ε / 3)
  set A := blockedAdderAncillas n L
  set δ := Real.sqrt ε / 3
  have hδ : 0 < δ := by positivity
  have hε9 : 0 < ε / 9 := by positivity
  set Φ := purifiedInitState n A ψ
  have hΦ : ‖Φ‖ = 1 := by rw [norm_purifiedInitState, hψ]
  -- Step 1: Error between `purifiedApproxQftCircuit` and `purifiedIdealGate` is at most `2 * δ`.
  have happrox_ideal :
      ‖(purifiedApproxQftCircuit n m L k).eval Φ - unitaryEquiv (purifiedIdealGate n m L) Φ‖ ≤
        2 * δ := by
    let G₁ := place (pgEmb1 n A) (ctrlPhaseGradUnitary n)
    let G_tilde₁ := place (pgEmb1 n A) (approxCtrlPhaseGradCircuit n k).matrix
    let A₁ := place (qqEmb1 n A) (quantumQuantumAdderCircuit n L).matrix
    let Q_tilde := place (dataEmb n A) (optimisticQftNN1DCircuit n m).matrix
    let G₂ := place (pgEmb2 n A) (ctrlPhaseGradUnitary n)⁻¹
    let G_tilde₂ := place (pgEmb2 n A) (approxCtrlPhaseGradCircuit n k).inv.matrix
    let A₂ := place (qqEmb2 n A) (quantumQuantumAdderCircuit n L).matrix
    have hmat_circ : (purifiedApproxQftCircuit n m L k).matrix =
      A₂ * G_tilde₂ * Q_tilde * A₁ * G_tilde₁ := by
      unfold purifiedApproxQftCircuit
      simp only [LayeredCircuit.matrix_concat, List.map_cons, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
        List.prod_nil, mul_one, LayeredCircuit.matrix_mapWires, mul_assoc]
      rfl
    have hmat_ideal : purifiedIdealGate n m L = A₂ * G₂ * Q_tilde * A₁ * G₁ := rfl
    have hG₁_err : ∀ v : Qubits (3 * n + A),
        ‖unitaryEquiv G_tilde₁ v - unitaryEquiv G₁ v‖ ≤ δ * ‖v‖ := fun v => by
      rw [norm_sub_rev]
      exact norm_place_sub_le (pgEmb1 n A) hδ.le (approxCtrlPhaseGrad_error_le hδ) v
    have hG₂_err : ∀ v : Qubits (3 * n + A),
        ‖unitaryEquiv G_tilde₂ v - unitaryEquiv G₂ v‖ ≤ δ * ‖v‖ := fun v => by
      have hinv_mat : (approxCtrlPhaseGradCircuit n k).inv.matrix =
          ((approxCtrlPhaseGradCircuit n k).matrix)⁻¹ := LayeredCircuit.matrix_inv _
      rw [show G_tilde₂ = place (pgEmb2 n A) ((approxCtrlPhaseGradCircuit n k).matrix)⁻¹ by
        simp only [G_tilde₂, hinv_mat], norm_sub_rev]
      exact norm_place_sub_le (pgEmb2 n A) hδ.le
        (norm_inv_sub_le (approxCtrlPhaseGrad_error_le hδ)) v
    change ‖unitaryEquiv (purifiedApproxQftCircuit n m L k).matrix Φ -
      unitaryEquiv (purifiedIdealGate n m L) Φ‖ ≤ 2 * δ
    rw [hmat_circ, hmat_ideal]
    let v₀ := unitaryEquiv (A₂ * G_tilde₂ * Q_tilde * A₁ * G_tilde₁) Φ
    let v₁ := unitaryEquiv (A₂ * G₂ * Q_tilde * A₁ * G_tilde₁) Φ
    let v₂ := unitaryEquiv (A₂ * G₂ * Q_tilde * A₁ * G₁) Φ
    have ht1 : ‖v₀ - v₁‖ ≤ δ := by
      have hv0 : v₀ = unitaryEquiv A₂
          (unitaryEquiv G_tilde₂ (unitaryEquiv (Q_tilde * A₁ * G_tilde₁) Φ)) := by
        dsimp only [v₀]
        rw [show A₂ * G_tilde₂ * Q_tilde * A₁ * G_tilde₁ =
              A₂ * (G_tilde₂ * (Q_tilde * A₁ * G_tilde₁)) by simp only [mul_assoc],
          unitaryEquiv_mul_apply_gate, unitaryEquiv_mul_apply_gate]
      have hv1 : v₁ = unitaryEquiv A₂
          (unitaryEquiv G₂ (unitaryEquiv (Q_tilde * A₁ * G_tilde₁) Φ)) := by
        dsimp only [v₁]
        rw [show A₂ * G₂ * Q_tilde * A₁ * G_tilde₁ =
              A₂ * (G₂ * (Q_tilde * A₁ * G_tilde₁)) by simp only [mul_assoc],
          unitaryEquiv_mul_apply_gate, unitaryEquiv_mul_apply_gate]
      rw [hv0, hv1, ← map_sub, (unitaryEquiv A₂).norm_map]
      refine (hG₂_err _).trans ?_
      rw [(unitaryEquiv (Q_tilde * A₁ * G_tilde₁)).norm_map, hΦ, mul_one]
    have ht2 : ‖v₁ - v₂‖ ≤ δ := by
      have hv1 : v₁ = unitaryEquiv (A₂ * G₂ * Q_tilde * A₁) (unitaryEquiv G_tilde₁ Φ) := by
        dsimp only [v₁]; rw [unitaryEquiv_mul_apply_gate]
      have hv2 : v₂ = unitaryEquiv (A₂ * G₂ * Q_tilde * A₁) (unitaryEquiv G₁ Φ) := by
        dsimp only [v₂]; rw [unitaryEquiv_mul_apply_gate]
      rw [hv1, hv2, ← map_sub, (unitaryEquiv (A₂ * G₂ * Q_tilde * A₁)).norm_map]
      refine (hG₁_err _).trans ?_
      rw [hΦ, mul_one]
    calc ‖v₀ - v₂‖ = ‖(v₀ - v₁) + (v₁ - v₂)‖ := by congr 1; abel
      _ ≤ ‖v₀ - v₁‖ + ‖v₁ - v₂‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add ht1 ht2
      _ = 2 * δ := by ring
  -- Step 2: Error between `purifiedIdealGate` and `purifiedTargetState` is at most `δ = √(ε / 9)`.
  have hideal_target :
      ‖unitaryEquiv (purifiedIdealGate n m L) Φ - purifiedTargetState n A ψ‖ ≤ δ := by
    rw [eval_purifiedIdealGate_eq_derandomized n m L ψ, purifiedTargetState,
      ← padZeroState_sub, norm_padZeroState, ← map_sub, LinearIsometryEquiv.norm_map]
    have hsq : ‖unitaryEquiv
          (derandomizedUnitary (qftBitRev n) (optimisticQftNN1DCircuit n m).matrix
            (fun p : ZMod (2 ^ n) × ZMod (2 ^ n) => weylOpBig n p.1 p.2))
          (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ) -
        unitaryEquiv (onSecond (qftBitRev n))
          (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ)‖ ^ 2 ≤ ε / 9 :=
      derandomized_reduction
        (optimisticQftNN1D_isOptimistic hε9) (weylOpBig_isUniformUnitaryOneDesign n) hψ
    have hδ_sq : δ ^ 2 = ε / 9 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    nlinarith [norm_nonneg
      (unitaryEquiv (derandomizedUnitary (qftBitRev n) (optimisticQftNN1DCircuit n m).matrix
          (fun p : ZMod (2 ^ n) × ZMod (2 ^ n) => weylOpBig n p.1 p.2))
        (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ) -
        unitaryEquiv (onSecond (qftBitRev n))
          (prodState (uniformControlState (ZMod (2 ^ n) × ZMod (2 ^ n))) ψ))]
  -- Step 3: Triangle inequality gives total norm ≤ 3 * δ = √ε, hence squared norm ≤ ε.
  have htot : ‖(purifiedApproxQftCircuit n m L k).eval Φ - purifiedTargetState n A ψ‖ ≤
      Real.sqrt ε := by
    calc ‖(purifiedApproxQftCircuit n m L k).eval Φ - purifiedTargetState n A ψ‖
        = ‖((purifiedApproxQftCircuit n m L k).eval Φ - unitaryEquiv (purifiedIdealGate n m L) Φ) +
            (unitaryEquiv (purifiedIdealGate n m L) Φ - purifiedTargetState n A ψ)‖ := by
          congr 1; abel
      _ ≤ ‖(purifiedApproxQftCircuit n m L k).eval Φ - unitaryEquiv (purifiedIdealGate n m L) Φ‖ +
            ‖unitaryEquiv (purifiedIdealGate n m L) Φ - purifiedTargetState n A ψ‖ :=
          norm_add_le _ _
      _ ≤ 2 * δ + δ := add_le_add happrox_ideal hideal_target
      _ = Real.sqrt ε := by dsimp only [δ]; ring
  calc ‖(purifiedApproxQftCircuit n m L k).eval Φ - purifiedTargetState n A ψ‖ ^ 2
      ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htot 2
    _ = ε := Real.sq_sqrt hε.le

/-- **Bundled Theorem 5 (`thm:purified-approx-qft`, The Unitary Approximate QFT)**:
For every `n : ℕ` and `ε > 0`, there exists an ancilla count `A = O(n / log(n / ε))` and a single
deterministic 2-qubit-gate unitary circuit `C : LayeredCircuit (3 * n + A)` on
`3 * n + O(n / log(n / ε))` total qubits with depth `O(log(n / ε))`, gate count
`O(n log(n / ε))`, and squared error at most `ε` on every unit state `ψ : Qubits n`. -/
theorem exists_purified_approx_qft {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℕ) (C : LayeredCircuit (3 * n + A)),
      ((3 * n + A : ℕ) : ℝ) ≤
        3 * (n : ℝ) + 48 * (n : ℝ) / (1 + Real.logb 2 (max 1 ((n : ℝ) / ε))) ∧
      C.ArityBounded 2 ∧
      (C.depth : ℝ) ≤ 2500 + 1000 * Real.logb 2 (max 1 ((n : ℝ) / ε)) ∧
      (C.gateCount : ℝ) ≤ (n : ℝ) * (3800 + 1600 * Real.logb 2 (max 1 ((n : ℝ) / ε))) ∧
      (∀ ψ : Qubits n, ‖ψ‖ = 1 →
        ‖C.eval (purifiedInitState n A ψ) - purifiedTargetState n A ψ‖ ^ 2 ≤ ε) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  set M := max 1 ((n : ℝ) / ε)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hlog_nn : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM1
  by_cases h4 : 4 ≤ ε
  · -- Trivial regime `ε ≥ 4`: the empty circuit on `3n + 0` qubits has squared error ≤ 4 ≤ ε.
    refine ⟨0, (LayeredCircuit.empty : LayeredCircuit (3 * n + 0)), ?_,
      LayeredCircuit.arityBounded_empty _, ?_, ?_, ?_⟩
    · simp only [add_zero, Nat.cast_mul, Nat.cast_ofNat, le_add_iff_nonneg_right]; positivity
    · simp only [LayeredCircuit.depth_empty, Nat.cast_zero]; linarith
    · simp only [LayeredCircuit.gateCount_empty, Nat.cast_zero]; positivity
    · intro ψ hψ
      have heval : (LayeredCircuit.empty : LayeredCircuit (3 * n + 0)).eval
          (purifiedInitState n 0 ψ) = purifiedInitState n 0 ψ := by
        change unitaryEquiv (LayeredCircuit.empty : LayeredCircuit (3 * n + 0)).matrix _ = _
        rw [LayeredCircuit.matrix_empty, unitaryEquiv_one]
      rw [heval]
      have h1 : ‖purifiedInitState n 0 ψ‖ = 1 := by rw [norm_purifiedInitState, hψ]
      have h2 : ‖purifiedTargetState n 0 ψ‖ = 1 := by
        unfold purifiedTargetState
        rw [norm_padZeroState, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        have hinit := norm_purifiedInitState n 0 ψ
        unfold purifiedInitState at hinit
        rw [norm_padZeroState, LinearIsometryEquiv.norm_map] at hinit
        rw [hinit, hψ]
      have htri : ‖purifiedInitState n 0 ψ - purifiedTargetState n 0 ψ‖ ≤ 2 := by
        calc _ ≤ ‖purifiedInitState n 0 ψ‖ + ‖purifiedTargetState n 0 ψ‖ := norm_sub_le _ _
          _ = 2 := by rw [h1, h2]; norm_num
      nlinarith [norm_nonneg (purifiedInitState n 0 ψ - purifiedTargetState n 0 ψ)]
  · push Not at h4
    set m := oqftBlockSize n (ε / 9)
    set L := randQftAdderBlockSize n ε
    set k := approxCtrlPhaseGradDepth n (Real.sqrt ε / 3)
    have hm1 : 1 ≤ m := oqftBlockSize_pos n (ε / 9)
    have hL1 : 1 ≤ L := randQftAdderBlockSize_pos n ε
    have hε9 : 0 < ε / 9 := by positivity
    have hδ : 0 < Real.sqrt ε / 3 := by positivity
    -- Bound `log₂(max 1 (n / (ε / 9))) ≤ 4 + log₂ M`.
    have hlog9 : Real.logb 2 (max 1 ((n : ℝ) / (ε / 9))) ≤ 4 + Real.logb 2 M := by
      have hle : max 1 ((n : ℝ) / (ε / 9)) ≤ (2 : ℝ) ^ (4 : ℕ) * M := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) * M := by norm_num; linarith
        have h2 : (n : ℝ) / (ε / 9) ≤ (2 : ℝ) ^ (4 : ℕ) * M := by
          have hnd : (n : ℝ) / ε ≤ M := le_max_right 1 _
          have heq : (n : ℝ) / (ε / 9) = 9 * ((n : ℝ) / ε) := by field_simp [hε.ne']
          rw [heq]; norm_num; nlinarith [le_max_right (1 : ℝ) ((n : ℝ) / ε)]
        exact max_le h1 h2
      calc Real.logb 2 (max 1 ((n : ℝ) / (ε / 9)))
          ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ) * M) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = 4 + Real.logb 2 M := by
            rw [Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]; norm_num
    -- Bound `log₂(max 1 (n / (√ε / 3))) ≤ 3 + log₂ M` (since `ε < 4 → √ε / 3 > ε / 6`).
    have hlogδ : Real.logb 2 (max 1 ((n : ℝ) / (Real.sqrt ε / 3))) ≤ 3 + Real.logb 2 M := by
      have hsq_lt : Real.sqrt ε < 2 := by
        have h2 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h2]; exact Real.sqrt_lt_sqrt hε.le h4
      have hε_le : ε / 6 ≤ Real.sqrt ε / 3 := by
        have hmul : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
        nlinarith [Real.sqrt_pos.mpr hε]
      have hle : max 1 ((n : ℝ) / (Real.sqrt ε / 3)) ≤ (2 : ℝ) ^ (3 : ℕ) * M := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * M := by norm_num; linarith
        have h2 : (n : ℝ) / (Real.sqrt ε / 3) ≤ (2 : ℝ) ^ (3 : ℕ) * M := by
          have hnd : (n : ℝ) / ε ≤ M := le_max_right 1 _
          have hdiv : (n : ℝ) / (Real.sqrt ε / 3) ≤ (n : ℝ) / (ε / 6) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hε_le
          have heq : (n : ℝ) / (ε / 6) = 6 * ((n : ℝ) / ε) := by field_simp [hε.ne']
          rw [heq] at hdiv; norm_num; nlinarith
        exact max_le h1 h2
      calc Real.logb 2 (max 1 ((n : ℝ) / (Real.sqrt ε / 3)))
          ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * M) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
        _ = 3 + Real.logb 2 M := by
            rw [Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]; norm_num
    have hm_log : (m : ℝ) ≤ 44 + 4 * Real.logb 2 M := by
      have := oqftBlockSize_le_log (n := n) hε9; linarith
    have hk_log : (k : ℝ) ≤ 7 + Real.logb 2 M := by
      have := approxCtrlPhaseGradDepth_le_log (n := n) hδ; linarith
    have hL_log : (L : ℝ) ≤ 2 + Real.logb 2 M := randQftAdderBlockSize_le_log n ε
    have hclog : (Nat.clog 2 (numBlocks n L) : ℝ) ≤ 3 + Real.logb 2 M :=
      clog_numBlocks_le_log hL1 hε h4
    refine ⟨blockedAdderAncillas n L, purifiedApproxQftCircuit n m L k, ?_,
      arityBounded_purifiedApproxQftCircuit n m L k, ?_, ?_,
      fun ψ hψ => purifiedApproxQft_error_le hε hψ⟩
    · have hA := blockedAdderAncillas_randQft_le n ε
      push_cast; linarith
    · have hd : ((purifiedApproxQftCircuit n m L k).depth : ℝ) ≤
          20 * (m : ℝ) + 344 * (L : ℝ) + 136 * (Nat.clog 2 (numBlocks n L) : ℝ) +
            2 * (k : ℝ) + 200 := by
        exact_mod_cast depth_purifiedApproxQftCircuit_le (n := n) (k := k) hm1 hL1
      linarith
    · have hg : ((purifiedApproxQftCircuit n m L k).gateCount : ℝ) ≤
          20 * (n : ℝ) * (m : ℝ) + 680 * (n : ℝ) * (L : ℝ) + 2 * (n : ℝ) * (k : ℝ) +
            650 * (n : ℝ) := by
        exact_mod_cast gateCount_purifiedApproxQftCircuit_le (n := n) (k := k) hm1 hL1
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith

end PurifiedApproxQFT

end Papers.arxiv_2505_00701
