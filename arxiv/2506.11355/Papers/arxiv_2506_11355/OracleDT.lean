module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11355.Subtest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Oracle DT-Basis Construction and Lemma 2 (`lem:computational efficiency`)

Implements the online product-projector oracle algorithm of Section 2.4 (`arXiv:2506.11355`) for
measuring in a simultaneous phase-state decision tree basis using `O(n)` oracle queries and `n`
single-qubit measurements.

## Main definitions

* `TwoOracleSingleQubitProtocol`: adaptive single-qubit measurement protocol querying two
  product-projector oracles `O₀, O₁`.
* `onlineDTProtocolTwo`: explicit `TwoOracleSingleQubitProtocol` implementing `lem:computational
  efficiency` with `6m` queries and `m` single-qubit measurements.
* `onlineDTLoop`, `onlineDTBasis`: single-oracle suffix DT-basis subroutine used by Algorithm 1.

## Main results

* `computational_efficiency_dtBasis` (`lem:computational efficiency`, Section 2.4): given
  product-projector oracle access to `|ψ⁰⟩` and `|ψ¹⟩`, `onlineDTProtocolTwo` uses `6m` oracle
  queries and `m` single-qubit measurements (`7m` total steps) and implements measurement in a
  DT basis `T` in which both `|ψ⁰⟩` and `|ψ¹⟩` are phase states.
* `onlineDTLoop_queryCount_le`, `onlineDTLoop_measCount_eq`, `onlineDTBasis_isPhaseState`:
  query/measurement bounds and phase-state correctness for the single-oracle subroutine.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Helper operations on queries and unit Bloch normalization -/

/-- Normalize an arbitrary `r : Fin 3 → ℝ` to a unit vector (defaulting to `(0, 0, 1)` if zero).
For any unit vector `r` (`r ⬝ᵥ r = 1`), `normalizeBloch r = r`. -/
noncomputable def normalizeBloch (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if r ⬝ᵥ r = 0 then ![0, 0, 1] else (Real.sqrt (r ⬝ᵥ r))⁻¹ • r

/-- `normalizeBloch r` always has unit Euclidean norm. -/
theorem normalizeBloch_dot_self (r : Fin 3 → ℝ) :
    normalizeBloch r ⬝ᵥ normalizeBloch r = 1 := by
  unfold normalizeBloch
  split_ifs with h
  · simp [dotProduct, Fin.sum_univ_three]
  · have hnn : 0 ≤ r ⬝ᵥ r := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith
    have hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne hnn (Ne.symm h)
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- `normalizeBloch` is the identity on unit vectors. -/
theorem normalizeBloch_of_dot_eq_one {r : Fin 3 → ℝ} (hr : r ⬝ᵥ r = 1) :
    normalizeBloch r = r := by
  unfold normalizeBloch
  rw [hr]
  simp

/-- Reconstruct a Bloch vector from three scaled oracle probabilities `pPlus, pI, pZero` with
scale `s` (defaulting to `(0, 0, 1)` when `s = 0`). -/
noncomputable def blochFromScaledQueries (s pPlus pI pZero : ℝ) : Fin 3 → ℝ :=
  if s = 0 then ![0, 0, 1]
  else ![2 * (pPlus / s) - 1, 2 * (pI / s) - 1, 2 * (pZero / s) - 1]

/-- Evaluation of `blochFromScaledQueries` for nonzero scale `s`. -/
theorem blochFromScaledQueries_of_ne_zero {s : ℝ} (hs : s ≠ 0) (pPlus pI pZero : ℝ) :
    blochFromScaledQueries s pPlus pI pZero =
      ![2 * (pPlus / s) - 1, 2 * (pI / s) - 1, 2 * (pZero / s) - 1] := by
  simp [blochFromScaledQueries, hs]

/-- Override a `ProductProjectorQuery n` on qubits `[off, off + d)` with `t : Fin d → ...`. -/
def overrideRange {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (t : ProductProjectorQuery d) : ProductProjectorQuery n :=
  fun i ↦
    if h : off ≤ i.val ∧ i.val < off + d then t ⟨i.val - off, by omega⟩ else q i

/-- Value of `overrideRange` at an index inside `[off, off + d)`. -/
theorem overrideRange_of_mem {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (t : ProductProjectorQuery d) {i : Fin n} (hi : off ≤ i.val ∧ i.val < off + d) :
    overrideRange q off d t i = t ⟨i.val - off, by omega⟩ := by
  unfold overrideRange
  simp [hi]

/-- Value of `overrideRange` at an index outside `[off, off + d)`. -/
theorem overrideRange_of_not_mem {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (t : ProductProjectorQuery d) {i : Fin n} (hi : ¬(off ≤ i.val ∧ i.val < off + d)) :
    overrideRange q off d t i = q i := by
  unfold overrideRange
  simp [hi]

/-- Overriding an empty range leaves `q` unchanged. -/
theorem overrideRange_zero {n : ℕ} (q : ProductProjectorQuery n) (off : ℕ)
    (t : ProductProjectorQuery 0) :
    overrideRange q off 0 t = q := by
  funext i
  exact overrideRange_of_not_mem q off 0 t (by omega)

/-- Updating index `off` of `overrideRange q (off + 1) d` equals `overrideRange q off (d + 1)`. -/
theorem overrideRange_cons {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (hoff : off < n) (P : SingleQubitProjector) (t : ProductProjectorQuery d) :
    overrideRange (Function.update q ⟨off, hoff⟩ P) (off + 1) d t =
      overrideRange q off (d + 1) (Fin.cons P t) := by
  funext i
  unfold overrideRange
  split_ifs with h1 h2 h2
  · have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
        Fin.succ ⟨i.val - (off + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, Fin.cons_succ]
  · omega
  · have hi : i = ⟨off, hoff⟩ := by ext; dsimp; omega
    have hupd : Function.update q ⟨off, hoff⟩ P i = P := by rw [hi, Function.update_self]
    rw [hupd]
    have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; dsimp; omega
    rw [hidx, Fin.cons_zero]
  · have hne : i ≠ ⟨off, hoff⟩ := fun h ↦ h2 (by subst h; dsimp; omega)
    rw [Function.update_of_ne hne]

/-- Updating `q` at coordinate `off` with `P` equals `overrideRange q off (d + 1)` with
`P` at head and `Id` on the tail, provided `q` already has `Id` on `[off, off + d + 1)`. -/
theorem update_eq_overrideRange_head {n : ℕ} (q : ProductProjectorQuery n) (off d : ℕ)
    (hoff : off + (d + 1) ≤ n)
    (hq : ∀ j : Fin (d + 1), q ⟨off + j.val, by omega⟩ = .id)
    (P : SingleQubitProjector) :
    Function.update q ⟨off, by omega⟩ P =
      overrideRange q off (d + 1) (Fin.cons P (fun _ ↦ .id)) := by
  funext i
  unfold overrideRange
  by_cases h0 : i = ⟨off, by omega⟩
  · subst h0
    rw [Function.update_self]
    split_ifs with h1
    · have hidx : (⟨off - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; simp
      rw [hidx, Fin.cons_zero]
    · dsimp at h1; omega
  · rw [Function.update_of_ne h0]
    split_ifs with h1
    · have hne : i.val ≠ off := fun h ↦ h0 (by ext; exact h)
      have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
          Fin.succ ⟨i.val - off - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, Fin.cons_succ]
      have hj := hq ⟨i.val - off, by omega⟩
      have heq : (⟨off + (i.val - off), by omega⟩ : Fin n) = i := by ext; dsimp; omega
      rw [heq] at hj
      exact hj
    · rfl

/-- Oracle probability of `|u⟩⟨u| ⊗ Id^{⊗ d}` on a `(d + 1)`-qubit pure state `φ` equals
`pureStateFidelity u (reducedFirstQubit φ)`. -/
theorem stateOracle_head_rankOne {d : ℕ} (φ : Qubits (d + 1)) (u : Qubit) (hu : ‖u‖ = 1) :
    stateOracle φ (Fin.cons (.rankOne u hu) (fun _ ↦ .id)) =
      pureStateFidelity u (reducedFirstQubit φ) := by
  rw [stateOracle_apply, pureStateFidelity_eq_trace_mul]
  congr 1
  let heq : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨a, t⟩ ↦ Prod.ext (by simp) (by simp) }
  have hmat : ∀ (a b : Bool) (y z : Fin d → Bool),
      ProductProjectorQuery.toMatrix
        (Fin.cons (SingleQubitProjector.rankOne u hu) (fun _ ↦ .id))
        (Fin.cons a y) (Fin.cons b z) =
      if y = z then pureState u a b else 0 := by
    intro a b y z
    rw [ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.rankOne_mat,
      SingleQubitProjector.id_mat, Matrix.one_apply]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp only [hyz, ↓reduceIte]
      have hex : ∃ j : Fin d, y j ≠ z j := by
        by_contra hall
        push Not at hall
        exact hyz (funext hall)
      obtain ⟨j, hj⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  have hinner : ∀ p : Bool × (Fin d → Bool),
      ∑ x : Fin (d + 1) → Bool,
        star (φ.ofLp (heq.symm p)) *
          (ProductProjectorQuery.toMatrix
            (Fin.cons (SingleQubitProjector.rankOne u hu) (fun _ ↦ .id))
            (heq.symm p) x * φ.ofLp x) =
      ∑ b : Bool, star (φ.ofLp (Fin.cons p.1 p.2)) *
        (pureState u p.1 b * φ.ofLp (Fin.cons b p.2)) := by
    intro ⟨a, y⟩
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [heq, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_eq_single y]
    · rw [hmat]; simp
    · intro z _ hzy
      rw [hmat]; simp [Ne.symm hzy]
    · intro h; exact (h (Finset.mem_univ y)).elim
  simp_rw [hinner]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, pureState_apply, reducedFirstQubit_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Oracle probability of `|B_b⟩⟨B_b| ⊗ t` on `φ : Qubits (d + 1)` equals the oracle probability
of `t` on the unnormalized post-measurement vector `projectFirstQubit B b φ`. -/
theorem stateOracle_cons_ofBasis {d : ℕ} (φ : Qubits (d + 1)) (B : SingleQubitBasis) (b : Bool)
    (t : ProductProjectorQuery d) :
    stateOracle φ (Fin.cons (.ofBasis B b) t) = stateOracle (projectFirstQubit B b φ) t := by
  rw [stateOracle_apply, stateOracle_apply]
  congr 1
  let heq : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun ⟨a, r⟩ ↦ Prod.ext (by simp) (by simp) }
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  have hrhs : ∀ y : Fin d → Bool,
      ∑ z : Fin d → Bool,
        star ((projectFirstQubit B b φ).ofLp y) *
          (t.toMatrix y z * (projectFirstQubit B b φ).ofLp z) =
      ∑ a : Bool, ∑ c : Bool, ∑ z : Fin d → Bool,
        star (φ.ofLp (Fin.cons a y)) *
          ((pureState (B.vec b) a c * t.toMatrix y z) * φ.ofLp (Fin.cons c z)) := by
    intro y
    simp only [projectFirstQubit_ofLp, Fintype.sum_bool, pureState_apply, star_add, star_mul',
      star_star, Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    ring
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hrhs y]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [heq, Equiv.coe_fn_symm_mk, ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.ofBasis_mat]

/-- Scaling `stateOracle` by a nonnegative real scalar `c`: `stateOracle (c • φ) q = c² * ...`. -/
theorem stateOracle_real_smul {d : ℕ} (c : ℝ) (φ : Qubits d) (q : ProductProjectorQuery d) :
    stateOracle ((c : ℂ) • φ) q = c ^ 2 * stateOracle φ q := by
  rw [stateOracle_apply, stateOracle_apply]
  have h : star ((c : ℂ) • φ).ofLp ⬝ᵥ (q.toMatrix *ᵥ ((c : ℂ) • φ).ofLp) =
      ((c ^ 2 : ℝ) : ℂ) * (star φ.ofLp ⬝ᵥ (q.toMatrix *ᵥ φ.ofLp)) := by
    simp only [WithLp.ofLp_smul, dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### Two-oracle protocol and Lemma 2 (`lem:computational efficiency`) -/

/-- An adaptive single-qubit measurement protocol on `m` qubits interacting with two
product-projector oracles `O₀, O₁` (`false` queries `O₀`, `true` queries `O₁`). -/
inductive TwoOracleSingleQubitProtocol (m : ℕ) (α : Type) : Finset (Fin m) → Type
  /-- Halt and output `out`. -/
  | done {measured : Finset (Fin m)} (out : α) : TwoOracleSingleQubitProtocol m α measured
  /-- Query oracle `which` (`false` = `O₀`, `true` = `O₁`) at `q`. -/
  | query {measured : Finset (Fin m)} (which : Bool) (q : ProductProjectorQuery m)
      (next : ℝ → TwoOracleSingleQubitProtocol m α measured) :
      TwoOracleSingleQubitProtocol m α measured
  /-- Measure an unmeasured qubit `qubit` in basis `basis`. -/
  | measure {measured : Finset (Fin m)} (qubit : Fin m) (hfresh : qubit ∉ measured)
      (basis : SingleQubitBasis)
      (next : Bool → TwoOracleSingleQubitProtocol m α (insert qubit measured)) :
      TwoOracleSingleQubitProtocol m α measured

namespace TwoOracleSingleQubitProtocol

/-- Evaluate a two-oracle protocol against concrete oracles `O₀, O₁`. -/
def evalOracles {m : ℕ} {α : Type} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    {s : Finset (Fin m)} → TwoOracleSingleQubitProtocol m α s → SingleQubitAdaptive m α s
  | _, .done out => .done out
  | _, .query which q next => (next (if which then O₁ q else O₀ q)).evalOracles O₀ O₁
  | _, .measure i hfresh B next => .measure i hfresh B (fun b ↦ (next b).evalOracles O₀ O₁)

/-- Worst-case oracle query count against `O₀, O₁`. -/
def queryCount {m : ℕ} {α : Type} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    {s : Finset (Fin m)} → TwoOracleSingleQubitProtocol m α s → ℕ
  | _, .done _ => 0
  | _, .query which q next => 1 + (next (if which then O₁ q else O₀ q)).queryCount O₀ O₁
  | _, .measure _ _ _ next =>
    max ((next false).queryCount O₀ O₁) ((next true).queryCount O₀ O₁)

/-- Worst-case number of single-qubit measurements against `O₀, O₁`. -/
def measCount {m : ℕ} {α : Type} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    {s : Finset (Fin m)} → TwoOracleSingleQubitProtocol m α s → ℕ
  | _, .done _ => 0
  | _, .query which q next => (next (if which then O₁ q else O₀ q)).measCount O₀ O₁
  | _, .measure _ _ _ next =>
    1 + max ((next false).measCount O₀ O₁) ((next true).measCount O₀ O₁)

/-- Induced `POVM` of a two-oracle protocol evaluated on `O₀, O₁`. -/
noncomputable def toPOVM {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : TwoOracleSingleQubitProtocol m α ∅) (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    POVM α (Fin m → Bool) :=
  (P.evalOracles O₀ O₁).toPOVM

/-- Effect of `(P.toPOVM O₀ O₁)` at outcome `a`. -/
@[simp]
theorem toPOVM_effect {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (P : TwoOracleSingleQubitProtocol m α ∅) (O₀ O₁ : ProductProjectorQuery m → ℝ) (a : α) :
    (P.toPOVM O₀ O₁).effect a = (P.evalOracles O₀ O₁).effect (fun _ ↦ .id) a := by
  simp [toPOVM]

end TwoOracleSingleQubitProtocol

/-- Online two-oracle DT-basis protocol on `d` suffix qubits `[off, off + d)` (Lemma 2). -/
noncomputable def onlineDTProtocolTwoAux {m : ℕ} :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ m) →
    {measured : Finset (Fin m)} →
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured) →
    (acc : ProductProjectorQuery m) → (scale : ℝ) →
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m') →
    TwoOracleSingleQubitProtocol m (Fin m → Bool) measured
  | 0, _, _, _, _, _, _, cont => cont Fin.elim0
  | d + 1, off, hoff, _, hfresh, acc, scale, cont =>
    let idx : Fin m := ⟨off, by omega⟩
    .query false (Function.update acc idx (.rankOne ketPlus norm_ketPlus)) fun p0Plus ↦
    .query false (Function.update acc idx (.rankOne ketI norm_ketI)) fun p0I ↦
    .query false (Function.update acc idx (.rankOne ketZero norm_ketZero)) fun p0Zero ↦
    .query true (Function.update acc idx (.rankOne ketPlus norm_ketPlus)) fun p1Plus ↦
    .query true (Function.update acc idx (.rankOne ketI norm_ketI)) fun p1I ↦
    .query true (Function.update acc idx (.rankOne ketZero norm_ketZero)) fun p1Zero ↦
    let r₀ := blochFromScaledQueries scale p0Plus p0I p0Zero
    let r₁ := blochFromScaledQueries scale p1Plus p1I p1Zero
    let B := balancedBasisFromBloch r₀ r₁
    .measure idx (hfresh ⟨0, Nat.zero_lt_succ d⟩) B fun b ↦
      onlineDTProtocolTwoAux d (off + 1) (by omega)
        (fun j ↦ by
          rw [Finset.mem_insert, not_or]
          refine ⟨by intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega, ?_⟩
          have hf := hfresh ⟨j.val + 1, by omega⟩
          have heq : (⟨off + (j.val + 1), by omega⟩ : Fin m) = ⟨off + 1 + j.val, by omega⟩ := by
            ext; dsimp; omega
          rwa [heq] at hf)
        (Function.update acc idx (.ofBasis B b)) (scale / 2)
        (fun tail ↦ cont (Fin.cons b tail))

/-- Top-level two-oracle DT-basis protocol on `m` qubits (`lem:computational efficiency`). -/
noncomputable def onlineDTProtocolTwo (m : ℕ) :
    TwoOracleSingleQubitProtocol m (Fin m → Bool) ∅ :=
  onlineDTProtocolTwoAux m 0 (by omega) (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ .id) 1
    (fun ℓ ↦ .done ℓ)

/-- Deterministic DT basis traced out by `onlineDTProtocolTwoAux` on concrete oracles `O₀, O₁`. -/
noncomputable def onlineDTBasisTwoAux {m : ℕ} (O₀ O₁ : ProductProjectorQuery m → ℝ) :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ m) →
    ProductProjectorQuery m → ℝ → DTBasis d
  | 0, _, _, _, _ => .leaf
  | d + 1, off, hoff, acc, scale =>
    let idx : Fin m := ⟨off, by omega⟩
    let r₀ := blochFromScaledQueries scale
      (O₀ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₀ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₀ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let r₁ := blochFromScaledQueries scale
      (O₁ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₁ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₁ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let B := balancedBasisFromBloch r₀ r₁
    .node B
      (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
        (Function.update acc idx (.ofBasis B false)) (scale / 2))
      (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
        (Function.update acc idx (.ofBasis B true)) (scale / 2))

private theorem onlineDTProtocolTwoAux_queryCount {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m) {measured : Finset (Fin m)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery m) (scale : ℝ)
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m')
    (hcont : ∀ ℓ {m'}, (cont ℓ (m' := m')).queryCount O₀ O₁ = 0) :
    (onlineDTProtocolTwoAux d off hoff hfresh acc scale cont).queryCount O₀ O₁ = 6 * d := by
  induction d generalizing off measured acc scale with
  | zero =>
    simp only [onlineDTProtocolTwoAux, Nat.mul_zero]
    exact hcont Fin.elim0
  | succ d ih =>
    simp only [onlineDTProtocolTwoAux, TwoOracleSingleQubitProtocol.queryCount]
    rw [ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _),
        ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _), max_self]
    omega

private theorem onlineDTProtocolTwoAux_measCount {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m) {measured : Finset (Fin m)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery m) (scale : ℝ)
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m')
    (hcont : ∀ ℓ {m'}, (cont ℓ (m' := m')).measCount O₀ O₁ = 0) :
    (onlineDTProtocolTwoAux d off hoff hfresh acc scale cont).measCount O₀ O₁ = d := by
  induction d generalizing off measured acc scale with
  | zero =>
    simp only [onlineDTProtocolTwoAux]
    exact hcont Fin.elim0
  | succ d ih =>
    simp only [onlineDTProtocolTwoAux, TwoOracleSingleQubitProtocol.measCount]
    rw [ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _),
        ih (off + 1) (by omega) _ _ _ _ (fun _ ↦ hcont _), max_self]
    omega

/-- Path projector along leaf `ℓ` of a `DTBasis d`. -/
noncomputable def DTBasis.dtLeafQuery :
    {d : ℕ} → DTBasis d → (Fin d → Bool) → ProductProjectorQuery d
  | 0, .leaf, _ => fun i ↦ Fin.elim0 i
  | _ + 1, .node root left right, ℓ =>
    Fin.cons (.ofBasis root (ℓ 0)) ((if ℓ 0 then right else left).dtLeafQuery (Fin.tail ℓ))

/-- Matrix of `T.dtLeafQuery ℓ` equals the rank-one projector `pureState (T.leafVec ℓ)`. -/
theorem dtLeafQuery_toMatrix {d : ℕ} (T : DTBasis d) (ℓ : Fin d → Bool) :
    (T.dtLeafQuery ℓ).toMatrix = pureState (T.leafVec ℓ) := by
  induction T with
  | leaf =>
    ext x y
    have hx : x = Fin.elim0 := Subsingleton.elim x _
    have hy : y = Fin.elim0 := Subsingleton.elim y _
    subst hx; subst hy
    simp [ProductProjectorQuery.toMatrix_apply, pureState_apply, DTBasis.leafVec_leaf, ket_apply]
  | node root left right ihL ihR =>
    ext x y
    rw [ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ, pureState_apply,
      DTBasis.leafVec_node, tensorHead_ofLp, tensorHead_ofLp]
    simp only [DTBasis.dtLeafQuery, Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.ofBasis_mat,
      pureState_apply, star_mul']
    have htail : ∏ i : Fin _,
        ((if ℓ 0 = true then right else left).dtLeafQuery (Fin.tail ℓ) i).mat
          (x i.succ) (y i.succ) =
        ((if ℓ 0 = true then right else left).leafVec (Fin.tail ℓ)).ofLp (Fin.tail x) *
          star (((if ℓ 0 = true then right else left).leafVec (Fin.tail ℓ)).ofLp
            (Fin.tail y)) := by
      cases h0 : ℓ 0
      · simpa [ProductProjectorQuery.toMatrix_apply, pureState_apply, Fin.tail] using
          congr_fun (congr_fun (ihL (Fin.tail ℓ)) (Fin.tail x)) (Fin.tail y)
      · simpa [ProductProjectorQuery.toMatrix_apply, pureState_apply, Fin.tail] using
          congr_fun (congr_fun (ihR (Fin.tail ℓ)) (Fin.tail x)) (Fin.tail y)
    rw [htail]
    ring

private theorem onlineDTProtocolTwoAux_effect {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m) {measured : Finset (Fin m)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery m)
    (hacc : ∀ j : Fin d, acc ⟨off + j.val, by omega⟩ = .id)
    (scale : ℝ) (pref : Fin m → Bool)
    (cont : (Fin d → Bool) → {m' : Finset (Fin m)} →
      TwoOracleSingleQubitProtocol m (Fin m → Bool) m')
    (hcont : ∀ ℓ {m'} (q : ProductProjectorQuery m) (a : Fin m → Bool),
      ((cont ℓ (m' := m')).evalOracles O₀ O₁).effect q a =
        if (∀ i : Fin m, ∀ hi : off ≤ i.val ∧ i.val < off + d, a i = ℓ ⟨i.val - off, by omega⟩) ∧
           (∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off + d) → a i = pref i)
        then q.toMatrix else 0)
    (a : Fin m → Bool) :
    ((onlineDTProtocolTwoAux d off hoff hfresh acc scale cont).evalOracles O₀ O₁).effect acc a =
      if ∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off + d) → a i = pref i then
        (overrideRange acc off d
          ((onlineDTBasisTwoAux O₀ O₁ d off hoff acc scale).dtLeafQuery
            (fun j : Fin d ↦ a ⟨off + j.val, by omega⟩))).toMatrix
      else 0 := by
  induction d generalizing off measured acc scale pref with
  | zero =>
    simp only [onlineDTProtocolTwoAux]
    rw [hcont Fin.elim0]
    simp only [Nat.add_zero]
    have htriv : ∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off) := fun i h ↦ by omega
    have hiff :
        ((∀ i : Fin m, ∀ hi : off ≤ i.val ∧ i.val < off, a i = Fin.elim0 ⟨i.val - off, by omega⟩) ∧
          (∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off) → a i = pref i)) ↔
        (∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off) → a i = pref i) :=
      ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ (htriv i hi).elim, h⟩⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · congr 1
      funext i
      unfold overrideRange
      split_ifs with h1
      · omega
      · rfl
    · rfl
  | succ d ih =>
    simp only [onlineDTProtocolTwoAux, TwoOracleSingleQubitProtocol.evalOracles,
      SingleQubitAdaptive.effect_measure, Bool.false_eq_true, ↓reduceIte]
    let idx : Fin m := ⟨off, by omega⟩
    let r₀ := blochFromScaledQueries scale
      (O₀ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₀ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₀ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let r₁ := blochFromScaledQueries scale
      (O₁ (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
      (O₁ (Function.update acc idx (.rankOne ketI norm_ketI)))
      (O₁ (Function.update acc idx (.rankOne ketZero norm_ketZero)))
    let B := balancedBasisFromBloch r₀ r₁
    have hacc' : ∀ (b : Bool) (j : Fin d),
        Function.update acc idx (.ofBasis B b) ⟨off + 1 + j.val, by omega⟩ = .id := by
      intro b j
      have hne : (⟨off + 1 + j.val, by omega⟩ : Fin m) ≠ idx := by
        intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
      rw [Function.update_of_ne hne]
      have h1 := hacc ⟨j.val + 1, by omega⟩
      have heq : (⟨off + (j.val + 1), by omega⟩ : Fin m) = ⟨off + 1 + j.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [← heq]
    have hcont' : ∀ (b : Bool) (tail : Fin d → Bool) {m'} (q : ProductProjectorQuery m)
        (a' : Fin m → Bool),
        ((cont (Fin.cons b tail) (m' := m')).evalOracles O₀ O₁).effect q a' =
          if (∀ i : Fin m, ∀ hi : off + 1 ≤ i.val ∧ i.val < off + 1 + d,
                a' i = tail ⟨i.val - (off + 1), by omega⟩) ∧
             (∀ i : Fin m, ¬(off + 1 ≤ i.val ∧ i.val < off + 1 + d) →
                a' i = Function.update pref idx b i)
          then q.toMatrix else 0 := by
      intro b tail m' q a'
      rw [hcont (Fin.cons b tail)]
      congr 1
      refine propext ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · have h1i := h1 i (by omega)
        have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
            Fin.succ ⟨i.val - (off + 1), by omega⟩ := by ext; dsimp; omega
        rwa [hidx, Fin.cons_succ] at h1i
      · by_cases heq : i = idx
        · subst heq
          rw [Function.update_self]
          have h1i := h1 idx (by dsimp [idx]; omega)
          have hidx : (⟨off - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; simp
          simpa [idx, hidx] using h1i
        · rw [Function.update_of_ne heq]
          have hne : i.val ≠ off := fun hv ↦ heq (by ext; exact hv)
          exact h2 i (fun h ↦ hi ⟨by omega, by omega⟩)
      · by_cases heq : i = idx
        · subst heq
          have h2i := h2 idx (by dsimp [idx]; omega)
          rw [Function.update_self] at h2i
          have hidx : (⟨off - off, by omega⟩ : Fin (d + 1)) = 0 := by ext; simp
          simpa [idx, hidx] using h2i
        · have hne : i.val ≠ off := fun hv ↦ heq (by ext; exact hv)
          have h1i := h1 i (by omega)
          have hidx : (⟨i.val - off, by omega⟩ : Fin (d + 1)) =
              Fin.succ ⟨i.val - (off + 1), by omega⟩ := by ext; dsimp; omega
          rwa [hidx, Fin.cons_succ]
      · have hne : i ≠ idx := fun h ↦ hi (by subst h; dsimp [idx]; omega)
        have h2i := h2 i (by omega)
        rwa [Function.update_of_ne hne] at h2i
    rw [ih (off + 1) (by omega) _ (Function.update acc idx (.ofBasis B false)) (hacc' false)
          (scale / 2) (Function.update pref idx false) _ (hcont' false),
        ih (off + 1) (by omega) _ (Function.update acc idx (.ofBasis B true)) (hacc' true)
          (scale / 2) (Function.update pref idx true) _ (hcont' true)]
    by_cases houter : ∀ i : Fin m, ¬(off ≤ i.val ∧ i.val < off + (d + 1)) → a i = pref i
    · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh houter).elim)]
      have hcond_eq : ∀ b : Bool,
          (∀ i : Fin m, ¬(off + 1 ≤ i.val ∧ i.val < off + 1 + d) →
            a i = Function.update pref idx b i) ↔ a idx = b := by
        intro b
        constructor
        · intro h
          simpa [idx] using h idx (by dsimp [idx]; omega)
        · intro hab i hi
          by_cases heq : i = idx
          · subst heq; simp [hab]
          · rw [Function.update_of_ne heq]
            have hne : i.val ≠ off := fun hv ↦ heq (by ext; exact hv)
            exact houter i (by omega)
      rw [if_congr (hcond_eq false) rfl rfl, if_congr (hcond_eq true) rfl rfl]
      cases ha : a idx
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1
        rw [onlineDTBasisTwoAux]
        simp only [DTBasis.dtLeafQuery]
        have ha0 : (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) 0 = false := by
          simpa [idx] using ha
        simp only [ha0, Bool.false_eq_true, ↓reduceIte]
        rw [overrideRange_cons]
        congr 1
        funext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · rfl
        · simp only [Fin.cons_succ]
          have heq : (fun j : Fin d ↦ a ⟨off + 1 + j.val, by omega⟩) =
              Fin.tail (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) := by
            funext r; congr 1; ext; dsimp; omega
          rw [heq]
      · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
        congr 1
        rw [onlineDTBasisTwoAux]
        simp only [DTBasis.dtLeafQuery]
        have ha0 : (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) 0 = true := by
          simpa [idx] using ha
        simp only [ha0, ↓reduceIte]
        rw [overrideRange_cons]
        congr 1
        funext j
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · rfl
        · simp only [Fin.cons_succ]
          have heq : (fun j : Fin d ↦ a ⟨off + 1 + j.val, by omega⟩) =
              Fin.tail (fun j : Fin (d + 1) ↦ a ⟨off + j.val, by omega⟩) := by
            funext r; congr 1; ext; dsimp; omega
          rw [heq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (houter h).elim)]
      have hfalse : ∀ b : Bool,
          ¬(∀ i : Fin m, ¬(off + 1 ≤ i.val ∧ i.val < off + 1 + d) →
            a i = Function.update pref idx b i) := by
        intro b h
        apply houter
        intro i hi
        have hne : i ≠ idx := fun heq ↦ hi (by subst heq; dsimp [idx]; omega)
        have h1 := h i (by omega)
        rwa [Function.update_of_ne hne] at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ (hfalse false h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hfalse true h).elim), add_zero]

/-- Phase-state correctness of `onlineDTBasisTwoAux` when the oracles match two unit states. -/
theorem onlineDTBasisTwoAux_isPhaseState {m : ℕ}
    (O₀ O₁ : ProductProjectorQuery m → ℝ)
    (d off : ℕ) (hoff : off + d ≤ m)
    (acc : ProductProjectorQuery m)
    (hacc : ∀ j : Fin d, acc ⟨off + j.val, by omega⟩ = .id)
    (scale : ℝ) (hscale : 0 < scale)
    {φ₀ φ₁ : Qubits d} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (hO₀ : ∀ t : ProductProjectorQuery d,
      O₀ (overrideRange acc off d t) = scale * stateOracle φ₀ t)
    (hO₁ : ∀ t : ProductProjectorQuery d,
      O₁ (overrideRange acc off d t) = scale * stateOracle φ₁ t) :
    IsPhaseState (onlineDTBasisTwoAux O₀ O₁ d off hoff acc scale).toOrthonormalBasis φ₀ ∧
    IsPhaseState (onlineDTBasisTwoAux O₀ O₁ d off hoff acc scale).toOrthonormalBasis φ₁ := by
  induction d generalizing off acc scale with
  | zero =>
    constructor <;> rw [isPhaseState_iff] <;> intro ℓ
    · simp only [onlineDTBasisTwoAux, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₀
    · simp only [onlineDTBasisTwoAux, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₁
  | succ d ih =>
    let idx : Fin m := ⟨off, by omega⟩
    have hq_rec : ∀ (O : ProductProjectorQuery m → ℝ) (φ : Qubits (d + 1)),
        ‖φ‖ = 1 →
        (∀ t : ProductProjectorQuery (d + 1),
          O (overrideRange acc off (d + 1) t) = scale * stateOracle φ t) →
        blochFromScaledQueries scale
          (O (Function.update acc idx (.rankOne ketPlus norm_ketPlus)))
          (O (Function.update acc idx (.rankOne ketI norm_ketI)))
          (O (Function.update acc idx (.rankOne ketZero norm_ketZero))) =
        blochVec (reducedFirstQubit φ) := by
      intro O φ hφ hO
      have hstep : ∀ (u : Qubit) (hu : ‖u‖ = 1),
          O (Function.update acc idx (.rankOne u hu)) / scale =
            pureStateFidelity u (reducedFirstQubit φ) := by
        intro u hu
        rw [update_eq_overrideRange_head acc off d hoff hacc, hO, stateOracle_head_rankOne,
          mul_div_cancel_left₀ _ hscale.ne']
      unfold blochFromScaledQueries
      simp only [hscale.ne', ↓reduceIte, hstep]
      have hd := isDensityMatrix_reducedFirstQubit hφ
      exact (blochVec_eq_tomography hd.posSemidef.isHermitian hd.trace_eq_one).symm
    have hr₀ := hq_rec O₀ φ₀ hφ₀ hO₀
    have hr₁ := hq_rec O₁ φ₁ hφ₁ hO₁
    let B := balancedBasisFromBloch (blochVec (reducedFirstQubit φ₀))
      (blochVec (reducedFirstQubit φ₁))
    have hB₀ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₀) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_left (isDensityMatrix_reducedFirstQubit hφ₀) b
    have hB₁ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₁) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_right (isDensityMatrix_reducedFirstQubit hφ₁) b
    have hnorm : ∀ (b : Bool) (φ : Qubits (d + 1)),
        B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ = 1 := by
      intro b φ hp
      have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_projectFirstQubit, hp]
        norm_num
      nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ)]
    have hO_child : ∀ (O : ProductProjectorQuery m → ℝ) (φ : Qubits (d + 1)),
        (∀ t : ProductProjectorQuery (d + 1),
          O (overrideRange acc off (d + 1) t) = scale * stateOracle φ t) →
        ∀ (b : Bool) (t : ProductProjectorQuery d),
          O (overrideRange (Function.update acc idx (.ofBasis B b)) (off + 1) d t) =
            (scale / 2) * stateOracle (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ) t := by
      intro O φ hO b t
      rw [overrideRange_cons, hO, stateOracle_cons_ofBasis, stateOracle_real_smul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hacc' : ∀ (b : Bool) (j : Fin d),
        Function.update acc idx (.ofBasis B b) ⟨off + 1 + j.val, by omega⟩ = .id := by
      intro b j
      have hne : (⟨off + 1 + j.val, by omega⟩ : Fin m) ≠ idx := by
        intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
      rw [Function.update_of_ne hne]
      have h1 := hacc ⟨j.val + 1, by omega⟩
      have heq : (⟨off + (j.val + 1), by omega⟩ : Fin m) = ⟨off + 1 + j.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [← heq]
    have hL := ih (off + 1) (by omega) (Function.update acc idx (.ofBasis B false)) (hacc' false)
      (scale / 2) (by positivity) (hnorm false φ₀ (hB₀ false)) (hnorm false φ₁ (hB₁ false))
      (hO_child O₀ φ₀ hO₀ false) (hO_child O₁ φ₁ hO₁ false)
    have hR := ih (off + 1) (by omega) (Function.update acc idx (.ofBasis B true)) (hacc' true)
      (scale / 2) (by positivity) (hnorm true φ₀ (hB₀ true)) (hnorm true φ₁ (hB₁ true))
      (hO_child O₀ φ₀ hO₀ true) (hO_child O₁ φ₁ hO₁ true)
    have hnode : onlineDTBasisTwoAux O₀ O₁ (d + 1) off hoff acc scale =
        DTBasis.node B
          (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
            (Function.update acc idx (.ofBasis B false)) (scale / 2))
          (onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
            (Function.update acc idx (.ofBasis B true)) (scale / 2)) := by
      simp only [onlineDTBasisTwoAux, idx, hr₀, hr₁, B]
    rw [hnode]
    constructor
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B true)) (scale / 2)
            else
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B false)) (scale / 2)).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₀)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.1 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.1 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B true)) (scale / 2)
            else
              onlineDTBasisTwoAux O₀ O₁ d (off + 1) (by omega)
                (Function.update acc idx (.ofBasis B false)) (scale / 2)).leafVec (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₁)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.2 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.2 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]

/-- **Lemma 2 (`lem:computational efficiency`, Section 2.4)**: Given product-projector oracle
access (`def:access model`) to two `m`-qubit pure states `|ψ⁰⟩` and `|ψ¹⟩`, the explicit online
protocol `onlineDTProtocolTwo m` uses `6 * m` oracle queries and `m` single-qubit measurements
and implements measurement in a DT basis `T` in which both `|ψ⁰⟩` and `|ψ¹⟩` are phase states. -/
theorem computational_efficiency_dtBasis (m : ℕ) {ψ₀ ψ₁ : Qubits m}
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) :
    (onlineDTProtocolTwo m).queryCount (stateOracle ψ₀) (stateOracle ψ₁) = 6 * m ∧
    (onlineDTProtocolTwo m).measCount (stateOracle ψ₀) (stateOracle ψ₁) = m ∧
    ∃ T : DTBasis m,
      IsPhaseState T.toOrthonormalBasis ψ₀ ∧
      IsPhaseState T.toOrthonormalBasis ψ₁ ∧
      (onlineDTProtocolTwo m).toPOVM (stateOracle ψ₀) (stateOracle ψ₁) = T.toPOVM := by
  refine ⟨onlineDTProtocolTwoAux_queryCount _ _ m 0 (by omega) _ _ _ _ (fun _ ↦ rfl),
    onlineDTProtocolTwoAux_measCount _ _ m 0 (by omega) _ _ _ _ (fun _ ↦ rfl), ?_⟩
  let T := onlineDTBasisTwoAux (stateOracle ψ₀) (stateOracle ψ₁) m 0 (by omega) (fun _ ↦ .id) 1
  have hId : ∀ t : ProductProjectorQuery m,
      overrideRange (fun _ ↦ .id) 0 m t = t := by
    intro t; funext i; simp [overrideRange]
  have hphase := onlineDTBasisTwoAux_isPhaseState (stateOracle ψ₀) (stateOracle ψ₁) m 0 (by omega)
    (fun _ ↦ .id) (fun _ ↦ rfl) 1 one_pos hψ₀ hψ₁
    (fun t ↦ by rw [hId, one_mul]) (fun t ↦ by rw [hId, one_mul])
  refine ⟨T, hphase.1, hphase.2, ?_⟩
  ext ℓ
  rw [TwoOracleSingleQubitProtocol.toPOVM_effect, DTBasis.toPOVM_effect]
  have heff := onlineDTProtocolTwoAux_effect (stateOracle ψ₀) (stateOracle ψ₁) m 0 (by omega)
    (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ .id) (fun _ ↦ rfl) 1 (fun _ ↦ false)
    (fun a ↦ .done a) (fun a {_} q a' ↦ by
      simp only [TwoOracleSingleQubitProtocol.evalOracles, SingleQubitAdaptive.effect_done]
      congr 1
      refine propext ⟨fun h ↦ ⟨fun i _ ↦ by simp [h],
          fun i hi ↦ (hi ⟨Nat.zero_le _, by omega⟩).elim⟩,
        fun ⟨h1, _⟩ ↦ funext fun i ↦ by simpa using h1 i ⟨Nat.zero_le _, by omega⟩⟩) ℓ
  rw [onlineDTProtocolTwo, heff]
  have hcond : ∀ i : Fin m, ¬(0 ≤ i.val ∧ i.val < 0 + m) → ℓ i = false := fun i hi ↦
    (hi ⟨Nat.zero_le _, by omega⟩).elim
  rw [ite_eq_left_iff.mpr (fun nh ↦ (nh hcond).elim)]
  have hℓ : (fun j : Fin m ↦ ℓ ⟨0 + j.val, by omega⟩) = ℓ := by
    funext j; congr 1; ext; simp
  rw [hℓ, hId, dtLeafQuery_toMatrix]

/-! ### Single-oracle suffix DT-basis subroutine for Algorithm 1 (`alg:main`) -/

private theorem mem_range_succ_iff {n off d : ℕ} (hoff : off + (d + 1) ≤ n)
    {measured m' : Finset (Fin n)}
    (hm' : ∀ i : Fin n, i ∈ m' ↔
      i ∈ insert (⟨off, by omega⟩ : Fin n) measured ∨ (off + 1 ≤ i.val ∧ i.val < off + 1 + d))
    (i : Fin n) :
    i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + (d + 1)) := by
  rw [hm' i, Finset.mem_insert]
  constructor
  · rintro ((rfl | hm) | hr)
    · dsimp; exact Or.inr ⟨le_rfl, by omega⟩
    · exact Or.inl hm
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (hm | hr)
    · exact Or.inl (Or.inr hm)
    · by_cases h0 : i.val = off
      · exact Or.inl (Or.inl (by ext; exact h0))
      · exact Or.inr ⟨by omega, by omega⟩

private theorem fresh_tail_step {n off d : ℕ} (hoff : off + (d + 1) ≤ n)
    {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin (d + 1), ⟨off + j.val, by omega⟩ ∉ measured) (j : Fin d) :
    (⟨off + 1 + j.val, by omega⟩ : Fin n) ∉ insert (⟨off, by omega⟩ : Fin n) measured := by
  rw [Finset.mem_insert, not_or]
  refine ⟨by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
  have hf := hfresh ⟨j.val + 1, by omega⟩
  have heq : (⟨off + (j.val + 1), by omega⟩ : Fin n) = ⟨off + 1 + j.val, by omega⟩ := by
    ext; dsimp; omega
  rwa [heq] at hf

/-- Single-oracle online DT-basis loop on `d` suffix qubits `[off, off + d)`, handling zero-scale
branches via the canonical `|0...0⟩` fallback Bloch vector `(0, 0, 1)`. -/
noncomputable def onlineDTLoop {n : ℕ} {α : Type} :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ n) →
    {measured : Finset (Fin n)} →
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured) →
    (q₀ q₁ acc : ProductProjectorQuery n) → (s₀ s₁ : ℝ) →
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m') →
    OracleSingleQubitProtocol n α measured
  | 0, off, _, _, _, _, _, acc, _, _, cont =>
    cont Fin.elim0 acc (fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨h1, h2⟩ ↦ by omega)⟩)
  | d + 1, off, hoff, measured, hfresh, q₀, q₁, acc, s₀, s₁, cont =>
    let idx : Fin n := ⟨off, by omega⟩
    let stepWith (r₀ r₁ : Fin 3 → ℝ) : OracleSingleQubitProtocol n α measured :=
      let B := balancedBasisFromBloch r₀ r₁
      .measure idx (hfresh ⟨0, Nat.zero_lt_succ d⟩) B fun b ↦
        onlineDTLoop d (off + 1) (by omega)
          (fresh_tail_step hoff hfresh)
          (Function.update q₀ idx (.ofBasis B b))
          (Function.update q₁ idx (.ofBasis B b))
          (Function.update acc idx (.ofBasis B b))
          (s₀ / 2) (s₁ / 2)
          (fun tail acc' {m'} hm' ↦
            cont (Fin.cons b tail) acc' (m' := m') (mem_range_succ_iff hoff hm'))
    let withR0 (r₀ : Fin 3 → ℝ) : OracleSingleQubitProtocol n α measured :=
      if s₁ = 0 then
        stepWith r₀ ![0, 0, 1]
      else
        .query (Function.update q₁ idx (.rankOne ketPlus norm_ketPlus)) fun p1Plus ↦
        .query (Function.update q₁ idx (.rankOne ketI norm_ketI)) fun p1I ↦
        .query (Function.update q₁ idx (.rankOne ketZero norm_ketZero)) fun p1Zero ↦
        stepWith r₀ (blochFromScaledQueries s₁ p1Plus p1I p1Zero)
    if s₀ = 0 then
      withR0 ![0, 0, 1]
    else
      .query (Function.update q₀ idx (.rankOne ketPlus norm_ketPlus)) fun p0Plus ↦
      .query (Function.update q₀ idx (.rankOne ketI norm_ketI)) fun p0I ↦
      .query (Function.update q₀ idx (.rankOne ketZero norm_ketZero)) fun p0Zero ↦
      withR0 (blochFromScaledQueries s₀ p0Plus p0I p0Zero)

/-- Deterministic DT basis traced by `onlineDTLoop` against a concrete single oracle `O`. -/
noncomputable def onlineDTBasis {n : ℕ} (O : ProductProjectorQuery n → ℝ) :
    (d : ℕ) → (off : ℕ) → (hoff : off + d ≤ n) →
    ProductProjectorQuery n → ProductProjectorQuery n → ℝ → ℝ → DTBasis d
  | 0, _, _, _, _, _, _ => .leaf
  | d + 1, off, hoff, q₀, q₁, s₀, s₁ =>
    let idx : Fin n := ⟨off, by omega⟩
    let r₀ := if s₀ = 0 then ![0, 0, 1] else blochFromScaledQueries s₀
      (O (Function.update q₀ idx (.rankOne ketPlus norm_ketPlus)))
      (O (Function.update q₀ idx (.rankOne ketI norm_ketI)))
      (O (Function.update q₀ idx (.rankOne ketZero norm_ketZero)))
    let r₁ := if s₁ = 0 then ![0, 0, 1] else blochFromScaledQueries s₁
      (O (Function.update q₁ idx (.rankOne ketPlus norm_ketPlus)))
      (O (Function.update q₁ idx (.rankOne ketI norm_ketI)))
      (O (Function.update q₁ idx (.rankOne ketZero norm_ketZero)))
    let B := balancedBasisFromBloch r₀ r₁
    .node B
      (onlineDTBasis O d (off + 1) (by omega)
        (Function.update q₀ idx (.ofBasis B false))
        (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2))
      (onlineDTBasis O d (off + 1) (by omega)
        (Function.update q₀ idx (.ofBasis B true))
        (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2))

/-- Single-step Bloch vector queried by `onlineDTLoop` at coordinate `idx`. -/
private noncomputable def onlineDTStepBloch {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (q : ProductProjectorQuery n) (idx : Fin n) (s : ℝ) : Fin 3 → ℝ :=
  if s = 0 then ![0, 0, 1]
  else blochFromScaledQueries s
    (O (Function.update q idx (.rankOne ketPlus norm_ketPlus)))
    (O (Function.update q idx (.rankOne ketI norm_ketI)))
    (O (Function.update q idx (.rankOne ketZero norm_ketZero)))

/-- Single-step balanced single-qubit basis chosen by `onlineDTLoop` at coordinate `idx`. -/
private noncomputable def onlineDTStepBasis {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (q₀ q₁ : ProductProjectorQuery n) (idx : Fin n) (s₀ s₁ : ℝ) : SingleQubitBasis :=
  balancedBasisFromBloch (onlineDTStepBloch O q₀ idx s₀) (onlineDTStepBloch O q₁ idx s₁)

/-- Tail continuation used by `onlineDTLoop` after observing bit `b` at coordinate `off`. -/
private abbrev onlineDTStepCont {n d off : ℕ} {α : Type} {measured : Finset (Fin n)}
    (hoff : off + (d + 1) ≤ n)
    (cont : (Fin (d + 1) → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + (d + 1))) →
      OracleSingleQubitProtocol n α m')
    (b : Bool) :
    (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔
        i ∈ insert ⟨off, by omega⟩ measured ∨ (off + 1 ≤ i.val ∧ i.val < off + 1 + d)) →
      OracleSingleQubitProtocol n α m' :=
  fun tail acc' {_} hm' ↦ cont (Fin.cons b tail) acc' (mem_range_succ_iff hoff hm')

/-- Query-count bound for `onlineDTLoop`: at most `6 * d + Q`. -/
theorem onlineDTLoop_queryCount_le {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m')
    {Q : ℕ}
    (hcont : ∀ ℓ acc' {m'} hm', (cont ℓ acc' (m' := m') hm').queryCount O ≤ Q) :
    (onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont).queryCount O ≤ 6 * d + Q := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simpa only [onlineDTLoop, Nat.mul_zero, zero_add] using hcont Fin.elim0 acc _
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    let B := onlineDTStepBasis O q₀ q₁ idx s₀ s₁
    have hbranch (b : Bool) := ih (off + 1) (by omega) (fresh_tail_step hoff hfresh)
      (Function.update q₀ idx (.ofBasis B b)) (Function.update q₁ idx (.ofBasis B b))
      (Function.update acc idx (.ofBasis B b)) (s₀ / 2) (s₁ / 2)
      (onlineDTStepCont hoff cont b) (fun _ _ {_} _ ↦ hcont _ _ _)
    have hL := hbranch false
    have hR := hbranch true
    unfold onlineDTStepCont at hL hR
    unfold onlineDTLoop
    dsimp only
    by_cases h0 : s₀ = 0 <;> by_cases h1 : s₁ = 0 <;>
      simp only [h0, h1, ↓reduceIte, OracleSingleQubitProtocol.queryCount_query,
        OracleSingleQubitProtocol.queryCount_measure] <;>
      simp only [h0, h1, ↓reduceIte, B, onlineDTStepBasis, onlineDTStepBloch, idx] at hL hR <;>
      omega

/-- Measurement-count equality for `onlineDTLoop`: exactly `d + M`. -/
theorem onlineDTLoop_measCount_eq {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m')
    {M : ℕ}
    (hcont : ∀ ℓ acc' {m'} hm', (cont ℓ acc' (m' := m') hm').measCount O = M) :
    (onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont).measCount O = d + M := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simpa only [onlineDTLoop, zero_add] using hcont Fin.elim0 acc _
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    let B := onlineDTStepBasis O q₀ q₁ idx s₀ s₁
    have hL := ih (off + 1) (by omega) (fresh_tail_step hoff hfresh)
      (Function.update q₀ idx (.ofBasis B false)) (Function.update q₁ idx (.ofBasis B false))
      (Function.update acc idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2)
      (onlineDTStepCont hoff cont false) (fun _ _ {_} _ ↦ hcont _ _ _)
    have hR := ih (off + 1) (by omega) (fresh_tail_step hoff hfresh)
      (Function.update q₀ idx (.ofBasis B true)) (Function.update q₁ idx (.ofBasis B true))
      (Function.update acc idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)
      (onlineDTStepCont hoff cont true) (fun _ _ {_} _ ↦ hcont _ _ _)
    unfold onlineDTStepCont at hL hR
    unfold onlineDTLoop
    dsimp only
    by_cases h0 : s₀ = 0 <;> by_cases h1 : s₁ = 0 <;>
      simp only [h0, h1, ↓reduceIte, OracleSingleQubitProtocol.measCount_query,
        OracleSingleQubitProtocol.measCount_measure] <;>
      simp only [h0, h1, ↓reduceIte, B, onlineDTStepBasis, onlineDTStepBloch, idx] at hL hR <;>
      omega

/-- Effect-sum expansion of `onlineDTLoop` over all leaves `ℓ : Fin d → Bool` of
`onlineDTBasis O d off hoff q₀ q₁ s₀ s₁`. -/
theorem onlineDTLoop_effect {n : ℕ} {α : Type} [DecidableEq α]
    (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin d, ⟨off + j.val, by omega⟩ ∉ measured)
    (q₀ q₁ acc : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (cont : (Fin d → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + d)) →
      OracleSingleQubitProtocol n α m')
    (f : (Fin d → Bool) → ProductProjectorQuery n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : α)
    (hcont : ∀ ℓ acc' {m'} hm',
      ((cont ℓ acc' (m' := m') hm').evalOracle O).effect acc' a = f ℓ acc') :
    ((onlineDTLoop d off hoff hfresh q₀ q₁ acc s₀ s₁ cont).evalOracle O).effect acc a =
      ∑ ℓ : Fin d → Bool,
        f ℓ (overrideRange acc off d
          ((onlineDTBasis O d off hoff q₀ q₁ s₀ s₁).dtLeafQuery ℓ)) := by
  induction d generalizing off measured q₀ q₁ acc s₀ s₁ with
  | zero =>
    simp only [onlineDTLoop]
    rw [hcont Fin.elim0 acc _, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    congr 1
    funext i
    simp [overrideRange]
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    let B := onlineDTStepBasis O q₀ q₁ idx s₀ s₁
    have heval :
        ((onlineDTLoop (d + 1) off hoff hfresh q₀ q₁ acc s₀ s₁ cont).evalOracle O).effect acc a =
        ((onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
            (Function.update q₀ idx (.ofBasis B false))
            (Function.update q₁ idx (.ofBasis B false))
            (Function.update acc idx (.ofBasis B false))
            (s₀ / 2) (s₁ / 2)
            (onlineDTStepCont hoff cont false)).evalOracle O).effect
            (Function.update acc idx (.ofBasis B false)) a +
        ((onlineDTLoop d (off + 1) (by omega) (fresh_tail_step hoff hfresh)
            (Function.update q₀ idx (.ofBasis B true))
            (Function.update q₁ idx (.ofBasis B true))
            (Function.update acc idx (.ofBasis B true))
            (s₀ / 2) (s₁ / 2)
            (onlineDTStepCont hoff cont true)).evalOracle O).effect
            (Function.update acc idx (.ofBasis B true)) a := by
      conv_lhs => unfold onlineDTLoop
      dsimp only
      by_cases h0 : s₀ = 0 <;> by_cases h1 : s₁ = 0 <;>
        simp only [h0, h1, ↓reduceIte, B, onlineDTStepBasis, onlineDTStepBloch, idx,
          OracleSingleQubitProtocol.evalOracle_query,
          OracleSingleQubitProtocol.evalOracle_measure, SingleQubitAdaptive.effect_measure]
    rw [heval]
    rw [ih (off + 1) (by omega) (fresh_tail_step hoff hfresh) _ _ _ (s₀ / 2) (s₁ / 2) _
          (fun tail q ↦ f (Fin.cons false tail) q) (fun _ _ {_} _ ↦ hcont _ _ _),
        ih (off + 1) (by omega) (fresh_tail_step hoff hfresh) _ _ _ (s₀ / 2) (s₁ / 2) _
          (fun tail q ↦ f (Fin.cons true tail) q) (fun _ _ {_} _ ↦ hcont _ _ _)]
    let heq : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun ℓ ↦ (ℓ 0, Fin.tail ℓ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun ℓ ↦ Fin.cons_self_tail ℓ
        right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun tail _ ↦ ?_
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk, onlineDTBasis, DTBasis.dtLeafQuery, Fin.cons_zero,
        Fin.tail_cons, B, onlineDTStepBasis, onlineDTStepBloch, idx]
      rfl
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk, onlineDTBasis, DTBasis.dtLeafQuery, Fin.cons_zero,
        Fin.tail_cons, B, onlineDTStepBasis, onlineDTStepBloch, idx]
      rfl

/-- Invariant relating a branch `(q, s)` of `onlineDTLoop` to a normalized `d`-qubit state `φ`:
either `s = 0` and `φ` is `|0...0⟩` up to global phase, or `0 < s` and `O` on `overrideRange q`
equals `s * stateOracle φ`. -/
def BranchMatchesState {n d : ℕ} (O : ProductProjectorQuery n → ℝ)
    (off : ℕ) (q : ProductProjectorQuery n) (s : ℝ) (φ : Qubits d) : Prop :=
  (s = 0 ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧ φ = ω • ket (fun _ ↦ false)) ∨
  (0 < s ∧ ∀ t : ProductProjectorQuery d, O (overrideRange q off d t) = s * stateOracle φ t)

/-- Construct `BranchMatchesState` on a zero-probability fallback branch. -/
theorem BranchMatchesState.of_zero {n d : ℕ} {O : ProductProjectorQuery n → ℝ}
    {off : ℕ} {q : ProductProjectorQuery n} {φ : Qubits d}
    (hφ : φ = ket (fun _ ↦ false)) :
    BranchMatchesState O off q 0 φ :=
  Or.inl ⟨rfl, 1, by simp, by rw [one_smul, hφ]⟩

/-- Construct `BranchMatchesState` on a positive-probability branch. -/
theorem BranchMatchesState.of_pos {n d : ℕ} {O : ProductProjectorQuery n → ℝ}
    {off : ℕ} {q : ProductProjectorQuery n} {s : ℝ} {φ : Qubits d}
    (hs : 0 < s)
    (hO : ∀ t : ProductProjectorQuery d, O (overrideRange q off d t) = s * stateOracle φ t) :
    BranchMatchesState O off q s φ :=
  Or.inr ⟨hs, hO⟩

/-- Phase-state correctness of `onlineDTBasis` (handling both positive-scale and zero-scale
fallback branches uniformly). -/
theorem onlineDTBasis_isPhaseState {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (d off : ℕ) (hoff : off + d ≤ n)
    (q₀ q₁ : ProductProjectorQuery n) (s₀ s₁ : ℝ)
    (hq₀ : ∀ j : Fin d, q₀ ⟨off + j.val, by omega⟩ = .id)
    (hq₁ : ∀ j : Fin d, q₁ ⟨off + j.val, by omega⟩ = .id)
    {φ₀ φ₁ : Qubits d} (hφ₀ : ‖φ₀‖ = 1) (hφ₁ : ‖φ₁‖ = 1)
    (hM₀ : BranchMatchesState O off q₀ s₀ φ₀)
    (hM₁ : BranchMatchesState O off q₁ s₁ φ₁) :
    IsPhaseState (onlineDTBasis O d off hoff q₀ q₁ s₀ s₁).toOrthonormalBasis φ₀ ∧
    IsPhaseState (onlineDTBasis O d off hoff q₀ q₁ s₀ s₁).toOrthonormalBasis φ₁ := by
  induction d generalizing off q₀ q₁ s₀ s₁ with
  | zero =>
    constructor <;> rw [isPhaseState_iff] <;> intro ℓ
    · simp only [onlineDTBasis, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₀
    · simp only [onlineDTBasis, DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_leaf,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, Nat.cast_one, inv_one]
      exact inner_norm_sq_eq_one_of_zero_qubits rfl (norm_ket _) hφ₁
  | succ d ih =>
    let idx : Fin n := ⟨off, by omega⟩
    have hketZero_red : ∀ (ω : ℂ), ‖ω‖ = 1 →
        reducedFirstQubit (ω • (ket (fun _ : Fin (d + 1) ↦ false) : Qubits (d + 1))) =
          pureState ketZero := by
      intro ω hω
      ext a b
      rw [reducedFirstQubit_apply, pureState_apply, Finset.sum_eq_single (fun _ ↦ false)]
      · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, ketZero_ofLp]
        have hcon : Fin.cons false (fun _ : Fin d ↦ false) = fun _ : Fin (d + 1) ↦ false := by
          funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        have hne1 : Fin.cons true (fun _ : Fin d ↦ false) ≠ fun _ : Fin (d + 1) ↦ false := by
          intro h; exact Bool.noConfusion (congr_fun h 0)
        cases a <;> cases b <;>
          simp only [hcon, hne1, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_mul, star_zero]
        simp only [mul_one, star_one, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
      · intro y _ hy
        have hne : ∀ c : Bool, Fin.cons c y ≠ fun _ : Fin (d + 1) ↦ false := by
          intro c h; apply hy; funext j
          simpa using congr_fun h j.succ
        simp [ket_apply, hne a, hne b]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hbloch : ∀ (q : ProductProjectorQuery n) (s : ℝ) (φ : Qubits (d + 1)),
        (∀ j : Fin (d + 1), q ⟨off + j.val, by omega⟩ = .id) →
        ‖φ‖ = 1 →
        BranchMatchesState O off q s φ →
        (if s = 0 then ![0, 0, 1] else blochFromScaledQueries s
          (O (Function.update q idx (.rankOne ketPlus norm_ketPlus)))
          (O (Function.update q idx (.rankOne ketI norm_ketI)))
          (O (Function.update q idx (.rankOne ketZero norm_ketZero)))) =
        blochVec (reducedFirstQubit φ) := by
      intro q s φ hq hφ hM
      rcases hM with ⟨rfl, ω, hω, rfl⟩ | ⟨hs, hO⟩
      · simp only [↓reduceIte, hketZero_red ω hω, blochVec_ketZero]
      · simp only [hs.ne', ↓reduceIte]
        have hstep : ∀ (u : Qubit) (hu : ‖u‖ = 1),
            O (Function.update q idx (.rankOne u hu)) / s =
              pureStateFidelity u (reducedFirstQubit φ) := by
          intro u hu
          rw [update_eq_overrideRange_head q off d hoff hq, hO, stateOracle_head_rankOne,
            mul_div_cancel_left₀ _ hs.ne']
        unfold blochFromScaledQueries
        simp only [hs.ne', ↓reduceIte, hstep]
        have hd := isDensityMatrix_reducedFirstQubit hφ
        exact (blochVec_eq_tomography hd.posSemidef.isHermitian hd.trace_eq_one).symm
    have hr₀ := hbloch q₀ s₀ φ₀ hq₀ hφ₀ hM₀
    have hr₁ := hbloch q₁ s₁ φ₁ hq₁ hφ₁ hM₁
    let B := balancedBasisFromBloch (blochVec (reducedFirstQubit φ₀))
      (blochVec (reducedFirstQubit φ₁))
    have hB₀ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₀) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_left (isDensityMatrix_reducedFirstQubit hφ₀) b
    have hB₁ : ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ₁) b = 2⁻¹ :=
      fun b ↦ balancedBasisFromBloch_densityProb_right (isDensityMatrix_reducedFirstQubit hφ₁) b
    have hnorm : ∀ (b : Bool) (φ : Qubits (d + 1)),
        B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ = 1 := by
      intro b φ hp
      have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sq_projectFirstQubit, hp]
        norm_num
      nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ)]
    have hM_child : ∀ (q : ProductProjectorQuery n) (s : ℝ) (φ : Qubits (d + 1)),
        BranchMatchesState O off q s φ →
        ∀ b : Bool, B.toPOVM.densityProb (reducedFirstQubit φ) b = 2⁻¹ →
        BranchMatchesState O (off + 1)
          (Function.update q idx (.ofBasis B b)) (s / 2)
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B b φ) := by
      intro q s φ hM b hp
      rcases hM with ⟨rfl, ω, hω, rfl⟩ | ⟨hs, hO⟩
      · left
        refine ⟨by norm_num, ((Real.sqrt 2 : ℝ) : ℂ) * star ((B.vec b).ofLp false) * ω, ?_, ?_⟩
        · have hprob : ‖(B.vec b).ofLp false‖ ^ 2 = 2⁻¹ := by
            rw [hketZero_red ω hω, POVM.densityProb, SingleQubitBasis.toPOVM_effect,
              ← pureStateFidelity_eq_trace_mul, pureStateFidelity_pureState,
              PiLp.inner_apply, Fintype.sum_bool] at hp
            simpa [RCLike.inner_apply, ketZero_ofLp] using hp
          have hsq : ‖((Real.sqrt 2 : ℝ) : ℂ) * star ((B.vec b).ofLp false) * ω‖ ^ 2 = 1 := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _), norm_star, hω, mul_one, mul_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hprob]
            norm_num
          nlinarith [norm_nonneg (((Real.sqrt 2 : ℝ) : ℂ) * star ((B.vec b).ofLp false) * ω)]
        · ext y
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, projectFirstQubit_ofLp,
            ket_apply]
          have hne1 : Fin.cons true y ≠ fun _ : Fin (d + 1) ↦ false := by
            intro h; exact Bool.noConfusion (congr_fun h 0)
          have hiff : (Fin.cons false y = fun _ : Fin (d + 1) ↦ false) ↔
              (y = fun _ : Fin d ↦ false) := by
            constructor
            · intro h; funext j; simpa using congr_fun h j.succ
            · intro h; subst h; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          simp only [hne1, ↓reduceIte, mul_zero, add_zero]
          split_ifs with h1 h2 h2
          · ring
          · exact (h2 (hiff.mp h1)).elim
          · exact (h1 (hiff.mpr h2)).elim
          · ring
      · right
        refine ⟨by positivity, fun t ↦ ?_⟩
        rw [overrideRange_cons, hO, stateOracle_cons_ofBasis, stateOracle_real_smul,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    have hq_child : ∀ (q : ProductProjectorQuery n),
        (∀ j : Fin (d + 1), q ⟨off + j.val, by omega⟩ = .id) →
        ∀ (b : Bool) (j : Fin d),
          Function.update q idx (.ofBasis B b) ⟨off + 1 + j.val, by omega⟩ = .id := by
      intro q hq b j
      have hne : (⟨off + 1 + j.val, by omega⟩ : Fin n) ≠ idx := by
        intro h; have := congr_arg Fin.val h; dsimp [idx] at this; omega
      rw [Function.update_of_ne hne]
      have h1 := hq ⟨j.val + 1, by omega⟩
      have heq : (⟨off + (j.val + 1), by omega⟩ : Fin n) = ⟨off + 1 + j.val, by omega⟩ := by
        ext; dsimp; omega
      rwa [← heq]
    have hL := ih (off + 1) (by omega)
      (Function.update q₀ idx (.ofBasis B false)) (Function.update q₁ idx (.ofBasis B false))
      (s₀ / 2) (s₁ / 2) (hq_child q₀ hq₀ false) (hq_child q₁ hq₁ false)
      (hnorm false φ₀ (hB₀ false)) (hnorm false φ₁ (hB₁ false))
      (hM_child q₀ s₀ φ₀ hM₀ false (hB₀ false)) (hM_child q₁ s₁ φ₁ hM₁ false (hB₁ false))
    have hR := ih (off + 1) (by omega)
      (Function.update q₀ idx (.ofBasis B true)) (Function.update q₁ idx (.ofBasis B true))
      (s₀ / 2) (s₁ / 2) (hq_child q₀ hq₀ true) (hq_child q₁ hq₁ true)
      (hnorm true φ₀ (hB₀ true)) (hnorm true φ₁ (hB₁ true))
      (hM_child q₀ s₀ φ₀ hM₀ true (hB₀ true)) (hM_child q₁ s₁ φ₁ hM₁ true (hB₁ true))
    have hnode : onlineDTBasis O (d + 1) off hoff q₀ q₁ s₀ s₁ =
        DTBasis.node B
          (onlineDTBasis O d (off + 1) (by omega)
            (Function.update q₀ idx (.ofBasis B false))
            (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2))
          (onlineDTBasis O d (off + 1) (by omega)
            (Function.update q₀ idx (.ofBasis B true))
            (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)) := by
      simp only [onlineDTBasis, idx, hr₀, hr₁, B]
    rw [hnode]
    constructor
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B true))
                (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)
            else
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B false))
                (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2)).leafVec
            (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₀)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.1 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.1 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]
    · rw [isPhaseState_iff]
      intro ℓ
      rw [DTBasis.toOrthonormalBasis_apply, DTBasis.leafVec_node,
        inner_tensorHead_eq_projectFirstQubit]
      have hstep : ‖inner ℂ
          ((if ℓ 0 then
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B true))
                (Function.update q₁ idx (.ofBasis B true)) (s₀ / 2) (s₁ / 2)
            else
              onlineDTBasis O d (off + 1) (by omega)
                (Function.update q₀ idx (.ofBasis B false))
                (Function.update q₁ idx (.ofBasis B false)) (s₀ / 2) (s₁ / 2)).leafVec
            (Fin.tail ℓ))
          (((Real.sqrt 2 : ℝ) : ℂ) • projectFirstQubit B (ℓ 0) φ₁)‖ ^ 2 =
          ((2 ^ d : ℕ) : ℝ)⁻¹ := by
        cases h0 : ℓ 0
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hL.2 (Fin.tail ℓ)
        · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            (isPhaseState_iff _ _).mp hR.2 (Fin.tail ℓ)
      rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hstep
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith [show ((2 ^ d : ℕ) : ℝ)⁻¹ / 2 = (((2 ^ d : ℕ) : ℝ) * 2)⁻¹ by ring]

end Papers.arxiv_2506_11355
