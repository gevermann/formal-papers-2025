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

public import Papers.arxiv_2506_11355.OracleDT
public import CslibFrontier.Foundations.Quantum.POVM.Mixture
public import CslibFrontier.Probability.IID
public import Cslib.Probability.PMF
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certification Algorithm, Proposition 1, Theorem 2, and Theorem 1 (`arXiv:2506.11355`)

Formalizes Section 2.2 (Proposition 1 telescoping identity and Algorithm 1 `alg:main`) together
with the single-copy certification guarantee **Theorem 2 (`thm:main`)** and the repeated
high-probability certification guarantee **Theorem 1 (`thm:main with repetitions`)**.

## Main definitions

* `fidelityPotential`: potential `Φ^k = 𝔼_{x ∈ {0,1}^k}[|⟨hyp^x | lab^x⟩|²]`.
* `certifyBranch`: single-branch oracle single-qubit protocol implementing Algorithm 1 for a fixed
  pivot index `k : Fin n` using `n` single-qubit measurements and at most `6n` oracle queries.
* `certifySingleCopyPOVM`: uniform mixture over `k : Fin n` of `certifyBranch n k`.
* `certifyCopies`, `certifyMultiCopy`: i.i.d. multi-copy repetition wrapper thresholding the
  empirical rejection count at `(3 / 4) * T * (ε / n)`.

## Main results

* `expected_fidelityGap_eq` (Proposition 1, Section 2.2):
  `𝔼_{k, x}[Δ(|lab^x⟩ : |hyp^x⟩)] = (1 - |⟨hyp|lab⟩|²) / n`.
* `certifyBranch_measCount`, `certifyBranch_queryCount_le`, `certifyBranch_stepCount_le`:
  exact `n` single-qubit measurements, at most `6n` oracle queries, and at most `7n` total steps.
* `certify_single_copy` (`thm:main`): single-copy certification for every pure `|hyp⟩` and every
  mixed state `ρ` with `Pr[Accept] ≥ ⟨hyp|ρ|hyp⟩` and `Pr[Reject] ≥ (1 - ⟨hyp|ρ|hyp⟩) / n`.
* `certify_with_repetitions` (`thm:main with repetitions`): `T ≤ 35 n ε⁻¹ ln(1/δ)` copies,
  `O(n)` steps per copy, accepting `≥ 1 - δ` if `⟨hyp|ρ|hyp⟩ ≥ 1 - ε/(2n)` and rejecting
  `≥ 1 - δ` if `⟨hyp|ρ|hyp⟩ ≤ 1 - ε`.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder

/-! ### Prefix-slice algebra and Proposition 1 (Section 2.2) -/

/-- Canonical index cast `Fin (n - k) ≃ Fin ((n - (k + 1)) + 1)` for `k < n`. -/
abbrev tailEquiv {n k : ℕ} (hk : k < n) : Fin (n - k) ≃ Fin ((n - (k + 1)) + 1) :=
  finCongr (by omega)

/-- Equivalence splitting `Fin n → Bool` into a `k`-bit prefix and an `(n - k)`-bit suffix. -/
private def splitPrefixEquiv {n k : ℕ} (hk : k ≤ n) :
    (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) where
  toFun z := (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨k + j.val, by omega⟩)
  invFun p := fun i ↦ if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
  left_inv z := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [i.isLt]
    · have hj : ¬(k + j.val < k) := by omega
      dsimp only
      simp only [hj, ↓reduceDIte]
      exact congrArg p.2 (by ext; dsimp; omega)

/-- Sum of squared norms of all `k`-qubit computational-basis prefix slices equals `‖ψ‖²`. -/
theorem sum_norm_sq_slicePrefix {n k : ℕ} (hk : k ≤ n) (ψ : Qubits n) :
    ∑ x : Fin k → Bool, ‖slicePrefix hk ψ x‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, slicePrefix_ofLp]
  have h := Equiv.sum_comp (splitPrefixEquiv hk).symm (fun z ↦ ‖ψ.ofLp z‖ ^ 2)
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Slicing the first qubit of `slicePrefix hk ψ x` yields `slicePrefix` on `Fin.snoc x b`. -/
theorem sliceFirstQubit_reIndex_slicePrefix {n k : ℕ} (hk : k < n) (ψ : Qubits n)
    (x : Fin k → Bool) (b : Bool) :
    sliceFirstQubit (reIndexQubits (tailEquiv hk) (slicePrefix hk.le ψ x)) b =
      slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) := by
  ext y
  rw [sliceFirstQubit_ofLp, reIndexQubits_ofLp, slicePrefix_ofLp, slicePrefix_ofLp]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  by_cases h1 : i.val < k
  · have h2 : i.val < k + 1 := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hcast : (⟨i.val, h2⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.val, h1⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h0 : i.val = k
    · have h2 : i.val < k + 1 := by omega
      simp only [h1, h2, ↓reduceDIte, Function.comp_apply, tailEquiv, finCongr_apply]
      have hidx : (Fin.cast (by omega : n - k = (n - (k + 1)) + 1) ⟨i.val - k, by omega⟩) = 0 := by
        ext; dsimp; omega
      rw [hidx, Fin.cons_zero]
      have hlast : (⟨i.val, h2⟩ : Fin (k + 1)) = Fin.last k := by ext; dsimp; exact h0
      rw [hlast, Fin.snoc_last]
    · have h2 : ¬(i.val < k + 1) := by omega
      simp only [h1, h2, ↓reduceDIte, Function.comp_apply, tailEquiv, finCongr_apply]
      have hidx : (Fin.cast (by omega : n - k = (n - (k + 1)) + 1) ⟨i.val - k, by omega⟩) =
          Fin.succ ⟨i.val - (k + 1), by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, Fin.cons_succ]

/-- Conditioning the first qubit of `condPrefix hk ψ x` agrees unconditionally with
`condPrefix (k + 1) ψ (Fin.snoc x b)`, including on zero-probability branches. -/
theorem condFirstQubit_reIndex_condPrefix {n k : ℕ} (hk : k < n) (ψ : Qubits n)
    (x : Fin k → Bool) (b : Bool) :
    condFirstQubit (reIndexQubits (tailEquiv hk) (condPrefix hk.le ψ x)) b =
      condPrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) := by
  have hreKet : reIndexQubits (tailEquiv hk) (ket (fun _ : Fin (n - k) ↦ false)) =
      ket (fun _ ↦ false) := by
    ext y
    rw [reIndexQubits_ofLp, ket_apply, ket_apply]
    have hiff : (y ∘ tailEquiv hk = fun _ ↦ false) ↔ (y = fun _ ↦ false) := by
      constructor
      · intro h; funext j
        have := congr_fun h ((tailEquiv hk).symm j)
        simpa using this
      · intro h; subst h; rfl
    rw [if_congr hiff rfl rfl]
  by_cases hx : ‖slicePrefix hk.le ψ x‖ = 0
  · have hzero : slicePrefix hk.le ψ x = 0 := norm_eq_zero.mp hx
    have hsnoc : slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) = 0 := by
      rw [← sliceFirstQubit_reIndex_slicePrefix hk ψ x b, hzero, map_zero]
      ext y; simp [sliceFirstQubit_ofLp]
    rw [condPrefix_eq_ketZero_of_eq_zero hk.le ψ x hx, hreKet,
      condPrefix_eq_ketZero_of_eq_zero _ ψ _ (by rw [hsnoc, norm_zero])]
    cases b
    · have hsl : sliceFirstQubit (ket (fun _ : Fin ((n - (k + 1)) + 1) ↦ false)) false =
          ket (fun _ ↦ false) := by
        ext y
        rw [sliceFirstQubit_ofLp, ket_apply, ket_apply]
        have hiff : (Fin.cons false y = fun _ : Fin ((n - (k + 1)) + 1) ↦ false) ↔
            (y = fun _ ↦ false) := by
          constructor
          · intro h; funext j; simpa using congr_fun h j.succ
          · intro h; subst h; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        rw [if_congr hiff rfl rfl]
      rw [condFirstQubit_eq_smul_of_ne_zero _ false (by rw [hsl, norm_ket]; norm_num),
        hsl, norm_ket]
      simp
    · have hsl : sliceFirstQubit (ket (fun _ : Fin ((n - (k + 1)) + 1) ↦ false)) true = 0 := by
        ext y
        rw [sliceFirstQubit_ofLp, ket_apply]
        have hne : Fin.cons true y ≠ fun _ : Fin ((n - (k + 1)) + 1) ↦ false := by
          intro h; exact Bool.noConfusion (congr_fun h 0)
        simp [hne]
      exact condFirstQubit_eq_ketZero_of_eq_zero _ true (by rw [hsl, norm_zero])
  · rw [condPrefix_eq_smul_of_ne_zero hk.le ψ x hx]
    have hsc : sliceFirstQubit
        (reIndexQubits (tailEquiv hk)
          (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b =
        ((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) •
          slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b) := by
      rw [map_smul, ← sliceFirstQubit_reIndex_slicePrefix hk ψ x b]
      ext y; simp [sliceFirstQubit_ofLp]
    by_cases hb : ‖slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b)‖ = 0
    · have hnorm0 : ‖sliceFirstQubit
          (reIndexQubits (tailEquiv hk)
            (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b‖ = 0 := by
        rw [hsc, norm_smul, hb, mul_zero]
      rw [condPrefix_eq_ketZero_of_eq_zero _ ψ _ hb]
      exact condFirstQubit_eq_ketZero_of_eq_zero _ b hnorm0
    · have hpos : 0 < ‖slicePrefix hk.le ψ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      have hnorm : ‖sliceFirstQubit
          (reIndexQubits (tailEquiv hk)
            (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b‖ =
          ‖slicePrefix hk.le ψ x‖⁻¹ * ‖slicePrefix (by omega : k + 1 ≤ n) ψ (Fin.snoc x b)‖ := by
        rw [hsc, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hne : ‖sliceFirstQubit
          (reIndexQubits (tailEquiv hk)
            (((‖slicePrefix hk.le ψ x‖⁻¹ : ℝ) : ℂ) • slicePrefix hk.le ψ x)) b‖ ≠ 0 := by
        rw [hnorm]; positivity
      rw [condFirstQubit_eq_smul_of_ne_zero _ b hne, condPrefix_eq_smul_of_ne_zero _ ψ _ hb,
        hnorm, hsc, smul_smul, ← Complex.ofReal_mul]
      congr 2
      field_simp [hx, hb]

/-- Expected conditional fidelity potential `Φ^k = 𝔼_{x ∈ {0,1}^k}[|⟨hyp^x | lab^x⟩|²]`
(Proposition 1 proof, Section 2.2). -/
noncomputable def fidelityPotential {n : ℕ} (hyp lab : Qubits n) (k : ℕ) (hk : k ≤ n) : ℝ :=
  ∑ x : Fin k → Bool,
    ‖slicePrefix hk lab x‖ ^ 2 * ‖inner ℂ (condPrefix hk hyp x) (condPrefix hk lab x)‖ ^ 2

/-- Base value `Φ^0 = |⟨hyp | lab⟩|²`. -/
theorem fidelityPotential_zero {n : ℕ} {hyp lab : Qubits n} (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) :
    fidelityPotential hyp lab 0 (Nat.zero_le n) = ‖inner ℂ hyp lab‖ ^ 2 := by
  unfold fidelityPotential
  rw [Finset.sum_eq_single Fin.elim0
    (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [slicePrefix_zero, condPrefix_zero hhyp, condPrefix_zero hlab, hlab, one_pow, one_mul]

/-- Terminal value `Φ^n = 1` for every normalized `lab`. -/
theorem fidelityPotential_self {n : ℕ} (hyp : Qubits n) {lab : Qubits n} (hlab : ‖lab‖ = 1) :
    fidelityPotential hyp lab n le_rfl = 1 := by
  unfold fidelityPotential
  have h1 : ∀ x : Fin n → Bool,
      ‖inner ℂ (condPrefix le_rfl hyp x) (condPrefix le_rfl lab x)‖ ^ 2 = 1 :=
    fun x ↦ inner_norm_sq_eq_one_of_zero_qubits (Nat.sub_self n)
      (norm_condPrefix _ _ _) (norm_condPrefix _ _ _)
  simp_rw [h1, mul_one]
  rw [sum_norm_sq_slicePrefix le_rfl lab, hlab, one_pow]

/-- One-step potential increment `Φ^{k + 1} - Φ^k` equals the `k`-prefix expected fidelity gap. -/
theorem fidelityPotential_succ_sub {n k : ℕ} (hk : k < n) (hyp lab : Qubits n) :
    fidelityPotential hyp lab (k + 1) (by omega) - fidelityPotential hyp lab k hk.le =
      ∑ x : Fin k → Bool,
        ‖slicePrefix hk.le lab x‖ ^ 2 *
          fidelityGap
            (reIndexQubits (tailEquiv hk) (condPrefix hk.le lab x))
            (reIndexQubits (tailEquiv hk) (condPrefix hk.le hyp x)) := by
  let heq : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
    { toFun := fun z ↦ (Fin.init z, z (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun z ↦ Fin.snoc_init_self z
      right_inv := fun ⟨x, b⟩ ↦ Prod.ext (by simp) (by simp) }
  have hsucc : fidelityPotential hyp lab (k + 1) (by omega) =
      ∑ x : Fin k → Bool,
        (‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x false)‖ ^ 2 *
            ‖inner ℂ (condPrefix (by omega : k + 1 ≤ n) hyp (Fin.snoc x false))
              (condPrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x false))‖ ^ 2 +
         ‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x true)‖ ^ 2 *
            ‖inner ℂ (condPrefix (by omega : k + 1 ≤ n) hyp (Fin.snoc x true))
              (condPrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x true))‖ ^ 2) := by
    unfold fidelityPotential
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  rw [hsucc, fidelityPotential, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [fidelityGap_eq]
  rw [condFirstQubit_reIndex_condPrefix hk hyp x false,
    condFirstQubit_reIndex_condPrefix hk hyp x true,
    condFirstQubit_reIndex_condPrefix hk lab x false,
    condFirstQubit_reIndex_condPrefix hk lab x true,
    (reIndexQubits (tailEquiv hk)).inner_map_map]
  by_cases hx : ‖slicePrefix hk.le lab x‖ = 0
  · have hzero : slicePrefix hk.le lab x = 0 := norm_eq_zero.mp hx
    have hsnoc : ∀ b : Bool, ‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x b)‖ = 0 := by
      intro b
      rw [← sliceFirstQubit_reIndex_slicePrefix hk lab x b, hzero, map_zero]
      have hz : sliceFirstQubit (0 : Qubits ((n - (k + 1)) + 1)) b = 0 := by
        ext y; simp [sliceFirstQubit_ofLp]
      rw [hz, norm_zero]
    simp [hx, hsnoc false, hsnoc true]
  · have hmul : ∀ b : Bool,
        ‖slicePrefix hk.le lab x‖ ^ 2 *
          ‖sliceFirstQubit (reIndexQubits (tailEquiv hk) (condPrefix hk.le lab x)) b‖ ^ 2 =
        ‖slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x b)‖ ^ 2 := by
      intro b
      have hsc : ((‖slicePrefix hk.le lab x‖ : ℝ) : ℂ) •
          sliceFirstQubit (reIndexQubits (tailEquiv hk) (condPrefix hk.le lab x)) b =
          slicePrefix (by omega : k + 1 ≤ n) lab (Fin.snoc x b) := by
        rw [← sliceFirstQubit_reIndex_slicePrefix hk lab x b]
        conv_rhs => rw [← smul_condPrefix hk.le lab x]
        rw [map_smul]
        ext y; simp [sliceFirstQubit_ofLp]
      have hnorm := congr_arg (fun v : Qubits (n - (k + 1)) ↦ ‖v‖ ^ 2) hsc
      simpa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        mul_pow] using hnorm
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, hmul false, hmul true]

/-- Monotonicity of `fidelityPotential` (`Φ^k ≥ |⟨hyp|lab⟩|²`) via Remark 2 (`rem:nonneg`). -/
theorem fidelityPotential_ge_fidelity {n : ℕ} {hyp lab : Qubits n}
    (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) (k : ℕ) (hk : k ≤ n) :
    ‖inner ℂ hyp lab‖ ^ 2 ≤ fidelityPotential hyp lab k hk := by
  induction k with
  | zero => rw [fidelityPotential_zero hhyp hlab]
  | succ k ih =>
    have hk' : k < n := by omega
    have hstep := fidelityPotential_succ_sub hk' hyp lab
    have hnn : 0 ≤ ∑ x : Fin k → Bool,
        ‖slicePrefix hk'.le lab x‖ ^ 2 *
          fidelityGap
            (reIndexQubits (tailEquiv hk') (condPrefix hk'.le lab x))
            (reIndexQubits (tailEquiv hk') (condPrefix hk'.le hyp x)) := by
      refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) ?_
      exact fidelityGap_nonneg
        (by rw [(reIndexQubits (tailEquiv hk')).norm_map, norm_condPrefix])
    have hprev := ih hk'.le
    linarith

/-- **Proposition 1 (Section 2.2)**: Averaging the fidelity gap over a uniformly random pivot
`k ∈ [n]` and computational-basis prefix outcome `x ∈ {0, 1}^{k - 1}` gives
`(1 - |⟨hyp|lab⟩|²) / n`. -/
theorem expected_fidelityGap_eq {n : ℕ} {hyp lab : Qubits n}
    (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, ∑ x : Fin k.val → Bool,
      ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
        fidelityGap
          (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x))
          (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) =
      (1 - ‖inner ℂ hyp lab‖ ^ 2) / (n : ℝ) := by
  have hsum : ∀ m : ℕ, (hm : m ≤ n) →
      ∑ k : Fin m, ∑ x : Fin k.val → Bool,
        ‖slicePrefix (by omega : k.val ≤ n) lab x‖ ^ 2 *
          fidelityGap
            (reIndexQubits (tailEquiv (by omega : k.val < n))
              (condPrefix (by omega : k.val ≤ n) lab x))
            (reIndexQubits (tailEquiv (by omega : k.val < n))
              (condPrefix (by omega : k.val ≤ n) hyp x)) =
      fidelityPotential hyp lab m hm - fidelityPotential hyp lab 0 (Nat.zero_le n) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      linarith [fidelityPotential_succ_sub (by omega : m < n) hyp lab]
  have hn_sum := hsum n le_rfl
  rw [fidelityPotential_self hyp hlab, fidelityPotential_zero hhyp hlab] at hn_sum
  rw [div_eq_inv_mul, hn_sum]

/-- Average over `k : Fin n` of the expected prefix fidelity is at least `|⟨hyp|lab⟩|²`. -/
theorem expected_prefix_fidelity_ge {n : ℕ} [NeZero n] {hyp lab : Qubits n}
    (hhyp : ‖hyp‖ = 1) (hlab : ‖lab‖ = 1) :
    ‖inner ℂ hyp lab‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, fidelityPotential hyp lab k.val k.isLt.le := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  calc ‖inner ℂ hyp lab‖ ^ 2
      = (n : ℝ)⁻¹ * ∑ _k : Fin n, ‖inner ℂ hyp lab‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, fidelityPotential hyp lab k.val k.isLt.le := by
        gcongr with k
        exact fidelityPotential_ge_fidelity hhyp hlab k.val k.isLt.le

/-! ### Oracle identities on prefix + pivot + DT-leaf product queries -/

/-- Product-projector query projecting qubits `[0, k)` onto computational basis string `x` and
leaving qubits `[k, n)` as `Id`. -/
noncomputable def prefixQuery {n k : ℕ} (x : Fin k → Bool) : ProductProjectorQuery n :=
  overrideRange (fun _ ↦ .id) 0 k (fun j ↦ .ofBasis .computational (x j))

private theorem prefixQuery_lt {n k : ℕ} (x : Fin k → Bool) {i : Fin n} (hi : i.val < k) :
    prefixQuery (n := n) x i = .ofBasis .computational (x ⟨i.val, hi⟩) := by
  unfold prefixQuery
  rw [overrideRange_of_mem _ 0 k _ ⟨Nat.zero_le _, by omega⟩]
  congr 1

private theorem prefixQuery_ge {n k : ℕ} (x : Fin k → Bool) {i : Fin n} (hi : k ≤ i.val) :
    prefixQuery (n := n) x i = .id := by
  unfold prefixQuery
  exact overrideRange_of_not_mem _ 0 k _ (by omega)

/-- Updating qubit `k` of `prefixQuery x` with `|b⟩⟨b|` gives `prefixQuery (Fin.snoc x b)`. -/
theorem update_prefixQuery_eq_snoc {n k : ℕ} (hk : k < n) (x : Fin k → Bool) (b : Bool) :
    Function.update (prefixQuery (n := n) x) ⟨k, hk⟩ (.ofBasis .computational b) =
      prefixQuery (n := n) (Fin.snoc x b) := by
  funext i
  by_cases hi : i.val < k
  · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne, prefixQuery_lt x hi, prefixQuery_lt (Fin.snoc x b) (by omega)]
    congr 1
    have hcast : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i.val, hi⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h0 : i.val = k
    · have heq : i = ⟨k, hk⟩ := by ext; exact h0
      subst heq
      rw [Function.update_self, prefixQuery_lt (Fin.snoc x b) (by dsimp; omega)]
      congr 1
      have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; rfl
      rw [hlast, Fin.snoc_last]
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ h0 (congr_arg Fin.val h)
      rw [Function.update_of_ne hne, prefixQuery_ge x (by omega),
        prefixQuery_ge (Fin.snoc x b) (by omega)]

/-- Oracle probability of `overrideRange (prefixQuery x) k (n - k) t` factors as
`‖slicePrefix hk φ x‖² * stateOracle (condPrefix hk φ x) t`. -/
theorem stateOracle_overrideRange_prefixQuery {n k : ℕ} (hk : k ≤ n) (φ : Qubits n)
    (x : Fin k → Bool) (t : ProductProjectorQuery (n - k)) :
    stateOracle φ (overrideRange (prefixQuery (n := n) x) k (n - k) t) =
      ‖slicePrefix hk φ x‖ ^ 2 * stateOracle (condPrefix hk φ x) t := by
  have hraw : stateOracle φ (overrideRange (prefixQuery (n := n) x) k (n - k) t) =
      stateOracle (slicePrefix hk φ x) t := by
    rw [stateOracle_apply, stateOracle_apply]
    congr 1
    have hmat : ∀ (p₁ p₂ : (Fin k → Bool) × (Fin (n - k) → Bool)),
        (overrideRange (prefixQuery (n := n) x) k (n - k) t).toMatrix
          ((splitPrefixEquiv hk).symm p₁) ((splitPrefixEquiv hk).symm p₂) =
        if p₁.1 = x ∧ p₂.1 = x then t.toMatrix p₁.2 p₂.2 else 0 := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      rw [ProductProjectorQuery.toMatrix_apply, ProductProjectorQuery.toMatrix_apply]
      have hsplit : ∀ f : Fin n → ℂ,
          ∏ i : Fin n, f i =
            (∏ i : Fin k, f ⟨i.val, by omega⟩) *
            (∏ j : Fin (n - k), f ⟨k + j.val, by omega⟩) := by
        intro f
        let he : Fin n ≃ Fin k ⊕ Fin (n - k) :=
          { toFun := fun i ↦ if h : i.val < k then Sum.inl ⟨i.val, h⟩
              else Sum.inr ⟨i.val - k, by omega⟩
            invFun := fun s ↦ match s with
              | Sum.inl i => ⟨i.val, by omega⟩
              | Sum.inr j => ⟨k + j.val, by omega⟩
            left_inv := fun i ↦ by
              dsimp only; split_ifs with h
              · rfl
              · ext; dsimp; omega
            right_inv := fun s ↦ by
              cases s with
              | inl i => simp [i.isLt]
              | inr j =>
                have hj : ¬(k + j.val < k) := by omega
                dsimp only; simp only [hj, ↓reduceDIte]
                congr 1; ext; dsimp; omega }
        rw [← Equiv.prod_comp he.symm, Fintype.prod_sum_type]
        rfl
      rw [hsplit]
      have hpref : ∏ i : Fin k,
          (overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨i.val, by omega⟩).mat
            ((splitPrefixEquiv hk).symm (x₁, y₁) ⟨i.val, by omega⟩)
            ((splitPrefixEquiv hk).symm (x₂, y₂) ⟨i.val, by omega⟩) =
          if x₁ = x ∧ x₂ = x then 1 else 0 := by
        have hterm : ∀ i : Fin k,
            (overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨i.val, by omega⟩).mat
              ((splitPrefixEquiv hk).symm (x₁, y₁) ⟨i.val, by omega⟩)
              ((splitPrefixEquiv hk).symm (x₂, y₂) ⟨i.val, by omega⟩) =
            if x₁ i = x i ∧ x₂ i = x i then 1 else 0 := by
          intro i
          have hov : overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨i.val, by omega⟩ =
              .ofBasis .computational (x i) := by
            rw [overrideRange_of_not_mem _ k (n - k) _ (by dsimp; omega)]
            exact prefixQuery_lt (n := n) x (i := ⟨i.val, by omega⟩) i.isLt
          rw [hov, SingleQubitProjector.ofBasis_mat, pureState_apply,
            SingleQubitBasis.computational_vec]
          have hs1 : (splitPrefixEquiv hk).symm (x₁, y₁) ⟨i.val, by omega⟩ = x₁ i := by
            simp [splitPrefixEquiv, i.isLt]
          have hs2 : (splitPrefixEquiv hk).symm (x₂, y₂) ⟨i.val, by omega⟩ = x₂ i := by
            simp [splitPrefixEquiv, i.isLt]
          rw [hs1, hs2]
          cases x i <;> cases x₁ i <;> cases x₂ i <;> simp [ket_apply]
        simp_rw [hterm]
        by_cases hxx : x₁ = x ∧ x₂ = x
        · rcases hxx with ⟨rfl, rfl⟩
          simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hxx h).elim)]
          have hex : ∃ i : Fin k, ¬(x₁ i = x i ∧ x₂ i = x i) := by
            by_contra hall
            push Not at hall
            exact hxx ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      have hsuff : ∏ j : Fin (n - k),
          (overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨k + j.val, by omega⟩).mat
            ((splitPrefixEquiv hk).symm (x₁, y₁) ⟨k + j.val, by omega⟩)
            ((splitPrefixEquiv hk).symm (x₂, y₂) ⟨k + j.val, by omega⟩) =
          ∏ j : Fin (n - k), (t j).mat (y₁ j) (y₂ j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hov : overrideRange (prefixQuery (n := n) x) k (n - k) t ⟨k + j.val, by omega⟩ =
            t j := by
          rw [overrideRange_of_mem _ k (n - k) _ (by dsimp; omega)]
          congr 1; ext; dsimp; omega
        have hs1 : (splitPrefixEquiv hk).symm (x₁, y₁) ⟨k + j.val, by omega⟩ = y₁ j := by
          simp only [splitPrefixEquiv, Equiv.coe_fn_symm_mk]
          have hnot : ¬(k + j.val < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        have hs2 : (splitPrefixEquiv hk).symm (x₂, y₂) ⟨k + j.val, by omega⟩ = y₂ j := by
          simp only [splitPrefixEquiv, Equiv.coe_fn_symm_mk]
          have hnot : ¬(k + j.val < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        rw [hov, hs1, hs2]
      rw [hpref, hsuff]
      split_ifs <;> simp
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp (splitPrefixEquiv hk).symm, Fintype.sum_prod_type]
    have hinner : ∀ p₁ : (Fin k → Bool) × (Fin (n - k) → Bool),
        ∑ z : Fin n → Bool,
          star (φ.ofLp ((splitPrefixEquiv hk).symm p₁)) *
            ((overrideRange (prefixQuery (n := n) x) k (n - k) t).toMatrix
              ((splitPrefixEquiv hk).symm p₁) z * φ.ofLp z) =
        if p₁.1 = x then
          ∑ y₂ : Fin (n - k) → Bool,
            star ((slicePrefix hk φ x).ofLp p₁.2) *
              (t.toMatrix p₁.2 y₂ * (slicePrefix hk φ x).ofLp y₂)
        else 0 := by
      intro ⟨x₁, y₁⟩
      rw [← Equiv.sum_comp (splitPrefixEquiv hk).symm, Fintype.sum_prod_type]
      simp_rw [hmat]
      by_cases hx1 : x₁ = x
      · subst hx1
        simp only [↓reduceIte, true_and]
        rw [Finset.sum_eq_single x₁]
        · refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          simp only [↓reduceIte, slicePrefix_ofLp, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
        · intro x₂ _ hx2
          simp [hx2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hx1]
    simp_rw [hinner]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x₁ _ hx1; simp [hx1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hraw]
  conv_lhs => rw [← smul_condPrefix hk φ x]
  rw [stateOracle_real_smul]

/-- Oracle probability of `prefixQuery x` is `‖slicePrefix hk φ x‖²`. -/
theorem stateOracle_prefixQuery {n k : ℕ} (hk : k ≤ n) (φ : Qubits n) (x : Fin k → Bool) :
    stateOracle φ (prefixQuery (n := n) x) = ‖slicePrefix hk φ x‖ ^ 2 := by
  have heq : prefixQuery (n := n) x =
      overrideRange (prefixQuery (n := n) x) k (n - k) (fun _ ↦ .id) := by
    funext i
    by_cases h : k ≤ i.val ∧ i.val < k + (n - k)
    · rw [overrideRange_of_mem _ k (n - k) _ h]
      exact prefixQuery_ge x h.1
    · rw [overrideRange_of_not_mem _ k (n - k) _ h]
  rw [heq, stateOracle_overrideRange_prefixQuery hk φ x (fun _ ↦ .id)]
  have hid : stateOracle (condPrefix hk φ x) (fun _ ↦ .id) = 1 := by
    rw [stateOracle_apply]
    have hm :
        ProductProjectorQuery.toMatrix (fun _ : Fin (n - k) ↦ SingleQubitProjector.id) = 1 := by
      ext y z
      rw [ProductProjectorQuery.toMatrix_apply, Matrix.one_apply]
      simp only [SingleQubitProjector.id_mat, Matrix.one_apply]
      by_cases hyz : y = z
      · subst hyz; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim)]
        have hex : ∃ j : Fin (n - k), y j ≠ z j := by
          by_contra hall; push Not at hall; exact hyz (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    rw [hm, one_mulVec]
    have hinner : star (condPrefix hk φ x).ofLp ⬝ᵥ (condPrefix hk φ x).ofLp =
        inner ℂ (condPrefix hk φ x) (condPrefix hk φ x) := by
      rw [dotProduct, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [RCLike.inner_apply, starRingEnd_apply, mul_comm]; rfl
    rw [hinner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_condPrefix]
    norm_num
  rw [hid, mul_one]

/-- Key unified oracle/measurement formula on a split query: computational basis `x` on `[0, k)`,
rank-one projector `|u⟩⟨u|` on qubit `k`, and DT leaf `T.dtLeafQuery ℓ` on `[k + 1, n)`. -/
theorem stateOracle_splitQuery {n k : ℕ} (hk : k < n) (φ : Qubits n)
    (x : Fin k → Bool) (u : Qubit) (hu : ‖u‖ = 1)
    (T : DTBasis (n - (k + 1))) (ℓ : Fin (n - (k + 1)) → Bool) :
    stateOracle φ
      (Function.update
        (overrideRange (prefixQuery (n := n) x) (k + 1) (n - (k + 1)) (T.dtLeafQuery ℓ))
        ⟨k, hk⟩ (.rankOne u hu)) =
      ‖slicePrefix hk.le φ x‖ ^ 2 *
        ‖inner ℂ u (sliceTail T.toOrthonormalBasis ℓ
          (reIndexQubits (tailEquiv hk) (condPrefix hk.le φ x)))‖ ^ 2 := by
  let t : ProductProjectorQuery (n - k) := fun j ↦
    (Fin.cons (SingleQubitProjector.rankOne u hu) (T.dtLeafQuery ℓ) :
      ProductProjectorQuery ((n - (k + 1)) + 1)) (tailEquiv hk j)
  have hq : Function.update
      (overrideRange (prefixQuery (n := n) x) (k + 1) (n - (k + 1)) (T.dtLeafQuery ℓ))
      ⟨k, hk⟩ (.rankOne u hu) =
      overrideRange (prefixQuery (n := n) x) k (n - k) t := by
    funext i
    by_cases h0 : i = ⟨k, hk⟩
    · subst h0
      rw [Function.update_self, overrideRange_of_mem _ k (n - k) _ (by dsimp; omega)]
      have hidx : tailEquiv hk ⟨k - k, by omega⟩ = 0 := by ext; simp [tailEquiv]
      dsimp only [t]
      rw [hidx, Fin.cons_zero]
    · rw [Function.update_of_ne h0]
      have hne : i.val ≠ k := fun hv ↦ h0 (by ext; exact hv)
      by_cases h1 : k + 1 ≤ i.val ∧ i.val < k + 1 + (n - (k + 1))
      · rw [overrideRange_of_mem _ (k + 1) (n - (k + 1)) _ h1,
          overrideRange_of_mem _ k (n - k) _ ⟨by omega, by omega⟩]
        have hidx : tailEquiv hk ⟨i.val - k, by omega⟩ =
            Fin.succ ⟨i.val - (k + 1), by omega⟩ := by
          ext; dsimp [tailEquiv]; omega
        dsimp only [t]
        rw [hidx, Fin.cons_succ]
      · rw [overrideRange_of_not_mem _ (k + 1) (n - (k + 1)) _ h1,
          overrideRange_of_not_mem _ k (n - k) _ (by omega)]
  rw [hq, stateOracle_overrideRange_prefixQuery hk.le φ x t]
  congr 1
  let U : Qubits ((n - (k + 1)) + 1) := reIndexQubits (tailEquiv hk) (condPrefix hk.le φ x)
  have hre : stateOracle (condPrefix hk.le φ x) t =
      stateOracle U (Fin.cons (.rankOne u hu) (T.dtLeafQuery ℓ)) := by
    rw [stateOracle_apply, stateOracle_apply]
    congr 1
    let he : (Fin (n - k) → Bool) ≃ (Fin ((n - (k + 1)) + 1) → Bool) :=
      Equiv.arrowCongr (tailEquiv hk) (Equiv.refl Bool)
    have hmat : ∀ y z : Fin ((n - (k + 1)) + 1) → Bool,
        t.toMatrix (he.symm y) (he.symm z) =
          (ProductProjectorQuery.toMatrix (Fin.cons (.rankOne u hu) (T.dtLeafQuery ℓ))) y z := by
      intro y z
      rw [ProductProjectorQuery.toMatrix_apply, ProductProjectorQuery.toMatrix_apply]
      rw [← Equiv.prod_comp (tailEquiv hk).symm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [t, he]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp he.symm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Equiv.sum_comp he.symm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hmat y z]
    simp only [U, reIndexQubits_ofLp]
    rfl
  rw [hre, stateOracle_apply]
  have hmat2 : ProductProjectorQuery.toMatrix (Fin.cons (.rankOne u hu) (T.dtLeafQuery ℓ)) =
      pureState (tensorHead u (T.leafVec ℓ)) := by
    ext y z
    rw [ProductProjectorQuery.toMatrix_apply, Fin.prod_univ_succ, pureState_apply,
      tensorHead_ofLp, tensorHead_ofLp]
    simp only [Fin.cons_zero, Fin.cons_succ, SingleQubitProjector.rankOne_mat, pureState_apply,
      star_mul']
    have htail : ∏ i : Fin (n - (k + 1)),
        (T.dtLeafQuery ℓ i).mat (y i.succ) (z i.succ) =
        (T.leafVec ℓ).ofLp (Fin.tail y) * star ((T.leafVec ℓ).ofLp (Fin.tail z)) := by
      simpa [ProductProjectorQuery.toMatrix_apply, pureState_apply, Fin.tail] using
        congr_fun (congr_fun (dtLeafQuery_toMatrix T ℓ) (Fin.tail y)) (Fin.tail z)
    rw [htail]
    ring
  rw [hmat2]
  have hfid : (star U.ofLp ⬝ᵥ (pureState (tensorHead u (T.leafVec ℓ)) *ᵥ U.ofLp)).re =
      ‖inner ℂ (tensorHead u (T.leafVec ℓ)) U‖ ^ 2 := by
    have h1 := pureStateFidelity_pureState (tensorHead u (T.leafVec ℓ)) U
    have h2 : pureStateFidelity (tensorHead u (T.leafVec ℓ)) (pureState U) =
        (star U.ofLp ⬝ᵥ (pureState (tensorHead u (T.leafVec ℓ)) *ᵥ U.ofLp)).re := by
      rw [pureStateFidelity_eq_trace_mul, trace]
      congr 1
      simp only [diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    rw [← h2, h1]
  rw [hfid]
  have hinner : inner ℂ (tensorHead u (T.leafVec ℓ)) U =
      inner ℂ u (sliceTail T.toOrthonormalBasis ℓ U) := by
    rw [inner_eq_sum_sliceFirstQubit]
    conv_rhs => rw [PiLp.inner_apply, Fintype.sum_bool]
    have hslice : ∀ b : Bool,
        sliceFirstQubit (tensorHead u (T.leafVec ℓ)) b = (u.ofLp b) • T.leafVec ℓ := by
      intro b; ext y
      simp [sliceFirstQubit_ofLp, tensorHead_ofLp]
    simp only [hslice, inner_smul_left, sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply,
      RCLike.inner_apply, starRingEnd_apply]
    ring
  rw [hinner]

/-! ### Algorithm 1 (`alg:main`) as an explicit `OracleSingleQubitProtocol` -/

private theorem mem_prefix_succ_iff {n off rem : ℕ} (hoff : off + (rem + 1) ≤ n)
    {measured m' : Finset (Fin n)}
    (hm' : ∀ i : Fin n, i ∈ m' ↔
      i ∈ insert (⟨off, by omega⟩ : Fin n) measured ∨ (off + 1 ≤ i.val ∧ i.val < off + 1 + rem))
    (i : Fin n) :
    i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + (rem + 1)) := by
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

private theorem fresh_prefix_step {n off rem : ℕ} (hoff : off + (rem + 1) ≤ n)
    {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin (rem + 1), ⟨off + j.val, by omega⟩ ∉ measured) (j : Fin rem) :
    (⟨off + 1 + j.val, by omega⟩ : Fin n) ∉ insert (⟨off, by omega⟩ : Fin n) measured := by
  rw [Finset.mem_insert, not_or]
  refine ⟨by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
  have hf := hfresh ⟨j.val + 1, by omega⟩
  have heq : (⟨off + (j.val + 1), by omega⟩ : Fin n) = ⟨off + 1 + j.val, by omega⟩ := by
    ext; dsimp; omega
  rwa [heq] at hf

/-- Phase 1 of Algorithm 1: measure `rem` qubits `[off, off + rem)` in the computational basis,
passing the outcome string `x : Fin rem → Bool` and accumulated query `acc'` to `cont`. -/
noncomputable def measurePrefixLoop {n : ℕ} {α : Type} :
    (rem : ℕ) → (off : ℕ) → (hoff : off + rem ≤ n) →
    {measured : Finset (Fin n)} →
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured) →
    (acc : ProductProjectorQuery n) →
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m') →
    OracleSingleQubitProtocol n α measured
  | 0, _, _, _, _, acc, cont =>
    cont Fin.elim0 acc (fun _ ↦ ⟨Or.inl, fun h ↦ h.elim id (fun ⟨h1, h2⟩ ↦ by omega)⟩)
  | rem + 1, off, hoff, _, hfresh, acc, cont =>
    let idx : Fin n := ⟨off, by omega⟩
    .measure idx (hfresh ⟨0, Nat.zero_lt_succ rem⟩) .computational fun b ↦
      measurePrefixLoop rem (off + 1) (by omega)
        (fresh_prefix_step hoff hfresh)
        (Function.update acc idx (.ofBasis .computational b))
        (fun tail acc' {m'} hm' ↦
          cont (Fin.cons b tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))

theorem measurePrefixLoop_queryCount_le {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m')
    {Q : ℕ} (hcont : ∀ x acc' {m'} hm', (cont x acc' (m' := m') hm').queryCount O ≤ Q) :
    (measurePrefixLoop rem off hoff hfresh acc cont).queryCount O ≤ Q := by
  induction rem generalizing off measured acc with
  | zero => exact hcont Fin.elim0 acc _
  | succ rem ih =>
    simp only [measurePrefixLoop, OracleSingleQubitProtocol.queryCount_measure]
    have hL := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational false))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons false tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    have hR := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational true))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons true tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    omega

theorem measurePrefixLoop_measCount_eq {n : ℕ} {α : Type} (O : ProductProjectorQuery n → ℝ)
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m')
    {M : ℕ} (hcont : ∀ x acc' {m'} hm', (cont x acc' (m' := m') hm').measCount O = M) :
    (measurePrefixLoop rem off hoff hfresh acc cont).measCount O = rem + M := by
  induction rem generalizing off measured acc with
  | zero => simpa only [measurePrefixLoop, zero_add] using hcont Fin.elim0 acc _
  | succ rem ih =>
    simp only [measurePrefixLoop, OracleSingleQubitProtocol.measCount_measure]
    have hL := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational false))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons false tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    have hR := ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh)
      (Function.update acc ⟨off, by omega⟩ (.ofBasis .computational true))
      (fun tail acc' {m'} hm' ↦
        cont (Fin.cons true tail) acc' (m' := m') (mem_prefix_succ_iff hoff hm'))
      (fun _ _ {_} _ ↦ hcont _ _ _)
    omega

theorem measurePrefixLoop_effect {n : ℕ} {α : Type} [DecidableEq α]
    (O : ProductProjectorQuery n → ℝ)
    (rem off : ℕ) (hoff : off + rem ≤ n) {measured : Finset (Fin n)}
    (hfresh : ∀ j : Fin rem, ⟨off + j.val, by omega⟩ ∉ measured)
    (acc : ProductProjectorQuery n)
    (cont : (Fin rem → Bool) → ProductProjectorQuery n →
      {m' : Finset (Fin n)} →
      (∀ i : Fin n, i ∈ m' ↔ i ∈ measured ∨ (off ≤ i.val ∧ i.val < off + rem)) →
      OracleSingleQubitProtocol n α m')
    (f : (Fin rem → Bool) → ProductProjectorQuery n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a : α)
    (hcont : ∀ x acc' {m'} hm',
      ((cont x acc' (m' := m') hm').evalOracle O).effect acc' a = f x acc') :
    ((measurePrefixLoop rem off hoff hfresh acc cont).evalOracle O).effect acc a =
      ∑ x : Fin rem → Bool,
        f x (overrideRange acc off rem (fun j ↦ .ofBasis .computational (x j))) := by
  induction rem generalizing off measured acc with
  | zero =>
    simp only [measurePrefixLoop]
    rw [hcont Fin.elim0 acc _, Finset.sum_eq_single Fin.elim0
      (fun x _ hx ↦ (hx (Subsingleton.elim x _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim), overrideRange_zero]
  | succ rem ih =>
    simp only [measurePrefixLoop, OracleSingleQubitProtocol.evalOracle_measure,
      SingleQubitAdaptive.effect_measure]
    rw [ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh) _ _
          (fun tail q ↦ f (Fin.cons false tail) q) (fun _ _ {_} _ ↦ hcont _ _ _),
        ih (off + 1) (by omega) (fresh_prefix_step hoff hfresh) _ _
          (fun tail q ↦ f (Fin.cons true tail) q) (fun _ _ {_} _ ↦ hcont _ _ _)]
    let heq : (Fin (rem + 1) → Bool) ≃ Bool × (Fin rem → Bool) :=
      { toFun := fun x ↦ (x 0, Fin.tail x)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun ⟨b, t⟩ ↦ Prod.ext (by simp) (by simp) }
    rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun tail _ ↦ ?_
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk]
      congr 2; funext j; refine Fin.cases (by simp) (fun r ↦ by simp) j
    · rw [overrideRange_cons (hoff := by omega)]
      simp only [heq, Equiv.coe_fn_symm_mk]
      congr 2; funext j; refine Fin.cases (by simp) (fun r ↦ by simp) j

/-- Final single-qubit measurement basis computed from oracle queries on qubit `k` in Step 4 of
Algorithm 1 (falling back to the computational basis when `pSum = 0`). -/
noncomputable def certifyFinalBasis {n : ℕ} (O : ProductProjectorQuery n → ℝ)
    (k : Fin n) (pSum : ℝ) (acc' : ProductProjectorQuery n) : SingleQubitBasis :=
  if pSum = 0 then .computational
  else
    let sLeaf := pSum / (2 : ℝ) ^ (n - (k.val + 1))
    let r := normalizeBloch (blochFromScaledQueries sLeaf
      (O (Function.update acc' k (.rankOne ketPlus norm_ketPlus)))
      (O (Function.update acc' k (.rankOne ketI norm_ketI)))
      (O (Function.update acc' k (.rankOne ketZero norm_ketZero))))
    SingleQubitBasis.ofUnitVec (ketOfBloch r) (norm_ketOfBloch (normalizeBloch_dot_self _))

/-- **Algorithm 1 (`alg:main`)** for a fixed pivot qubit `k : Fin n`, outputting `true` for
`Accept` and `false` for `Reject`:
1. Measure qubits `0 .. k - 1` in the computational basis (outcome `x`).
2. Query the oracle for `p₀ = Pr[x0]` and `p₁ = Pr[x1]` (`2` queries).
3. Measure qubits `k + 1 .. n - 1` online in the simultaneous phase-state DT basis `T_x`
   via `onlineDTLoop` (`≤ 6 (n - k - 1)` queries, `n - k - 1` measurements).
4. Reconstruct the conditional 1-qubit target state on qubit `k` (`≤ 3` queries), measure qubit `k`
   in a basis containing it, and output `true` (`Accept`) iff the outcome matches. -/
noncomputable def certifyBranch (n : ℕ) (k : Fin n) : OracleSingleQubitProtocol n Bool ∅ :=
  measurePrefixLoop k.val 0 (by omega) (fun _ ↦ Finset.notMem_empty _) (fun _ ↦ .id)
    fun _x acc {m₁} hm₁ ↦
      let q₀ := Function.update acc k (.ofBasis .computational false)
      let q₁ := Function.update acc k (.ofBasis .computational true)
      .query q₀ fun p₀ ↦
      .query q₁ fun p₁ ↦
        onlineDTLoop (n - (k.val + 1)) (k.val + 1) (by omega)
          (fun j hj ↦ by
            have := (hm₁ ⟨k.val + 1 + j.val, by omega⟩).mp hj
            simp only [Finset.notMem_empty, false_or] at this
            omega)
          q₀ q₁ acc p₀ p₁
          fun _ℓ acc' {m₂} hm₂ ↦
            have hk_fresh : k ∉ m₂ := by
              intro hk_in
              rcases (hm₂ k).mp hk_in with h1 | h1
              · have := (hm₁ k).mp h1
                simp only [Finset.notMem_empty, false_or] at this
                omega
              · omega
            let pSum := p₀ + p₁
            let sLeaf := pSum / (2 : ℝ) ^ (n - (k.val + 1))
            if pSum = 0 then
              .measure k hk_fresh .computational fun b ↦ .done (!b)
            else
              .query (Function.update acc' k (.rankOne ketPlus norm_ketPlus)) fun qPlus ↦
              .query (Function.update acc' k (.rankOne ketI norm_ketI)) fun qI ↦
              .query (Function.update acc' k (.rankOne ketZero norm_ketZero)) fun qZero ↦
                let r := normalizeBloch (blochFromScaledQueries sLeaf qPlus qI qZero)
                let B := SingleQubitBasis.ofUnitVec (ketOfBloch r)
                  (norm_ketOfBloch (normalizeBloch_dot_self _))
                .measure k hk_fresh B fun b ↦ .done (!b)

/-- `certifyBranch n k` performs exactly `n` single-qubit measurements. -/
theorem certifyBranch_measCount {n : ℕ} (O : ProductProjectorQuery n → ℝ) (k : Fin n) :
    (certifyBranch n k).measCount O = n := by
  unfold certifyBranch
  rw [measurePrefixLoop_measCount_eq O k.val 0 (by omega) _ _ _ (M := n - k.val)
    fun _x acc {_} _ ↦ by
      simp only [OracleSingleQubitProtocol.measCount_query]
      rw [onlineDTLoop_measCount_eq O (n - (k.val + 1)) (k.val + 1) (by omega) _ _ _ _ _ _ _
        (M := 1) fun _ℓ acc' {_} _ ↦ by split_ifs <;> simp]
      omega]
  omega

/-- `certifyBranch n k` makes at most `6 * n` product-projector oracle queries. -/
theorem certifyBranch_queryCount_le {n : ℕ} (O : ProductProjectorQuery n → ℝ) (k : Fin n) :
    (certifyBranch n k).queryCount O ≤ 6 * n := by
  unfold certifyBranch
  refine measurePrefixLoop_queryCount_le O k.val 0 (by omega) _ _ _ (Q := 6 * n)
    fun _x acc {_} _ ↦ ?_
  simp only [OracleSingleQubitProtocol.queryCount_query]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (onlineDTLoop_queryCount_le O (n - (k.val + 1)) (k.val + 1) (by omega)
      _ _ _ _ _ _ _ (Q := 3) fun _ℓ acc' {_} _ ↦ by split_ifs <;> simp) 1) 1) ?_
  have := k.isLt
  omega

/-- `certifyBranch n k` takes at most `7 * n` total steps (queries + single-qubit measurements). -/
theorem certifyBranch_stepCount_le {n : ℕ} (O : ProductProjectorQuery n → ℝ) (k : Fin n) :
    (certifyBranch n k).stepCount O ≤ 7 * n := by
  have h1 := (certifyBranch n k).stepCount_le O
  have h2 := certifyBranch_queryCount_le O k
  have h3 := certifyBranch_measCount O k
  omega

/-- Exact acceptance and rejection probabilities of `certifyBranch n k` on a pure lab state `lab`,
matched to `subtestAcceptProb` and `subtestRejectProb` on the online phase-state DT basis `T_x`. -/
theorem certifyBranch_pure_probs {n : ℕ} (k : Fin n) {hyp lab : Qubits n}
    (_hhyp : ‖hyp‖ = 1) (_hlab : ‖lab‖ = 1) :
    ∃ T : (Fin k.val → Bool) → DTBasis (n - (k.val + 1)),
      (∀ x : Fin k.val → Bool,
        IsPhaseState (T x).toOrthonormalBasis
          (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) false) ∧
        IsPhaseState (T x).toOrthonormalBasis
          (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) true)) ∧
      ((certifyBranch n k).toPOVM (stateOracle hyp)).prob lab true =
        ∑ x : Fin k.val → Bool, ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
          subtestAcceptProb (T x).toOrthonormalBasis
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x)) ∧
      ((certifyBranch n k).toPOVM (stateOracle hyp)).prob lab false =
        ∑ x : Fin k.val → Bool, ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
          subtestRejectProb (T x).toOrthonormalBasis
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
            (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x)) := by
  let O := stateOracle hyp
  let T : (Fin k.val → Bool) → DTBasis (n - (k.val + 1)) := fun x ↦
    let acc := prefixQuery (n := n) x
    let q₀ := Function.update acc k (.ofBasis .computational false)
    let q₁ := Function.update acc k (.ofBasis .computational true)
    onlineDTBasis O (n - (k.val + 1)) (k.val + 1) (by omega) q₀ q₁ (O q₀) (O q₁)
  have hT_phase : ∀ x : Fin k.val → Bool,
      IsPhaseState (T x).toOrthonormalBasis
        (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) false) ∧
      IsPhaseState (T x).toOrthonormalBasis
        (condFirstQubit (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)) true) := by
    intro x
    rw [condFirstQubit_reIndex_condPrefix k.isLt hyp x false,
      condFirstQubit_reIndex_condPrefix k.isLt hyp x true]
    have hM : ∀ b : Bool,
        BranchMatchesState O (k.val + 1)
          (Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b))
          (O (Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b)))
          (condPrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x b)) := by
      intro b
      have hupd : Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b) =
          prefixQuery (n := n) (Fin.snoc x b) := update_prefixQuery_eq_snoc k.isLt x b
      have hval : O (Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b)) =
          ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x b)‖ ^ 2 := by
        rw [hupd]; exact stateOracle_prefixQuery (by omega) hyp (Fin.snoc x b)
      rw [hval]
      by_cases h0 : ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x b)‖ = 0
      · rw [h0, zero_pow two_ne_zero]
        exact BranchMatchesState.of_zero (condPrefix_eq_ketZero_of_eq_zero _ hyp _ h0)
      · refine BranchMatchesState.of_pos (by positivity) fun t ↦ ?_
        rw [hupd]
        exact stateOracle_overrideRange_prefixQuery (by omega) hyp (Fin.snoc x b) t
    have hq_id : ∀ (b : Bool) (j : Fin (n - (k.val + 1))),
        Function.update (prefixQuery (n := n) x) k (.ofBasis .computational b)
          ⟨k.val + 1 + j.val, by omega⟩ = .id := by
      intro b j
      rw [update_prefixQuery_eq_snoc k.isLt x b]
      exact prefixQuery_ge (Fin.snoc x b) (by dsimp; omega)
    exact onlineDTBasis_isPhaseState O (n - (k.val + 1)) (k.val + 1) (by omega)
      _ _ _ _ (hq_id false) (hq_id true) (norm_condPrefix _ _ _) (norm_condPrefix _ _ _)
      (hM false) (hM true)
  have hfinal_basis : ∀ (x : Fin k.val → Bool) (ℓ : Fin (n - (k.val + 1)) → Bool),
      let acc := prefixQuery (n := n) x
      let q₀ := Function.update acc k (.ofBasis .computational false)
      let q₁ := Function.update acc k (.ofBasis .computational true)
      let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1)) ((T x).dtLeafQuery ℓ)
      let B := certifyFinalBasis O k (O q₀ + O q₁) acc'
      let U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)
      pureState (B.vec false) = pureState (condTail (T x).toOrthonormalBasis ℓ U) ∧
      pureState (B.vec true) = pureState (orthoQubit (condTail (T x).toOrthonormalBasis ℓ U)) := by
    intro x ℓ
    dsimp only
    let acc := prefixQuery (n := n) x
    let q₀ := Function.update acc k (.ofBasis .computational false)
    let q₁ := Function.update acc k (.ofBasis .computational true)
    let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1)) ((T x).dtLeafQuery ℓ)
    let U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)
    have hU_norm : ‖U‖ = 1 := by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix]
    have hpSum : O q₀ + O q₁ = ‖slicePrefix k.isLt.le hyp x‖ ^ 2 := by
      have h0 : O q₀ = ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x false)‖ ^ 2 := by
        dsimp [O, q₀, acc]
        rw [update_prefixQuery_eq_snoc k.isLt x false]
        exact stateOracle_prefixQuery (by omega) hyp (Fin.snoc x false)
      have h1 : O q₁ = ‖slicePrefix (by omega : k.val + 1 ≤ n) hyp (Fin.snoc x true)‖ ^ 2 := by
        dsimp [O, q₁, acc]
        rw [update_prefixQuery_eq_snoc k.isLt x true]
        exact stateOracle_prefixQuery (by omega) hyp (Fin.snoc x true)
      rw [h0, h1, ← sliceFirstQubit_reIndex_slicePrefix k.isLt hyp x false,
        ← sliceFirstQubit_reIndex_slicePrefix k.isLt hyp x true,
        ← norm_sq_eq_sum_sliceFirstQubit, (reIndexQubits (tailEquiv k.isLt)).norm_map]
    have htail_norm : ‖sliceTail (T x).toOrthonormalBasis ℓ U‖ ^ 2 =
        ((2 : ℝ) ^ (n - (k.val + 1)))⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, add_comm, sliceTail_ofLp, sliceTail_ofLp]
      have hb : ∀ b : Bool,
          ‖inner ℂ ((T x).toOrthonormalBasis ℓ) (sliceFirstQubit U b)‖ ^ 2 =
            ‖sliceFirstQubit U b‖ ^ 2 * ((2 : ℝ) ^ (n - (k.val + 1)))⁻¹ := by
        intro b
        conv_lhs => rw [← smul_condFirstQubit U b]
        rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), mul_pow]
        have hph := (isPhaseState_iff (T x).toOrthonormalBasis _).mp
          (by cases b <;> [exact (hT_phase x).1; exact (hT_phase x).2]) ℓ
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat] at hph
        rw [hph]
      rw [hb false, hb true, ← add_mul, ← norm_sq_eq_sum_sliceFirstQubit, hU_norm, one_pow,
        one_mul]
    have hproj_eq : ∀ (B : SingleQubitBasis),
        pureState (B.vec false) = pureState (condTail (T x).toOrthonormalBasis ℓ U) →
        pureState (B.vec true) =
          pureState (orthoQubit (condTail (T x).toOrthonormalBasis ℓ U)) := by
      intro B h0
      have hB := B.toPOVM.sum_effect
      rw [Fintype.sum_bool, add_comm, SingleQubitBasis.toPOVM_effect,
        SingleQubitBasis.toPOVM_effect] at hB
      have hC := (SingleQubitBasis.ofUnitVec (condTail (T x).toOrthonormalBasis ℓ U)
        (norm_condTail _ _ _)).toPOVM.sum_effect
      rw [Fintype.sum_bool, add_comm, SingleQubitBasis.toPOVM_effect,
        SingleQubitBasis.toPOVM_effect, SingleQubitBasis.ofUnitVec_false,
        SingleQubitBasis.ofUnitVec_true] at hC
      rw [h0] at hB
      exact add_left_cancel (hB.trans hC.symm)
    unfold certifyFinalBasis
    by_cases hp : O q₀ + O q₁ = 0
    · rw [ite_eq_left_iff.mpr (fun nh ↦ (nh hp).elim)]
      have h0 : ‖slicePrefix k.isLt.le hyp x‖ = 0 := sq_eq_zero_iff.mp (hpSum.symm.trans hp)
      have hU0 : U = ket (fun _ ↦ false) := by
        dsimp [U]
        rw [condPrefix_eq_ketZero_of_eq_zero _ hyp x h0]
        ext y
        rw [reIndexQubits_ofLp, ket_apply, ket_apply]
        have hiff : (y ∘ tailEquiv k.isLt = fun _ ↦ false) ↔ (y = fun _ ↦ false) := by
          constructor
          · intro h; funext j; simpa using congr_fun h ((tailEquiv k.isLt).symm j)
          · intro h; subst h; rfl
        rw [if_congr hiff rfl rfl]
      have htrue0 : sliceFirstQubit U true = 0 := by
        rw [hU0]; ext y
        rw [sliceFirstQubit_ofLp, ket_apply]
        have hne : Fin.cons true y ≠ fun _ : Fin ((n - (k.val + 1)) + 1) ↦ false := by
          intro h; exact Bool.noConfusion (congr_fun h 0)
        simp [hne]
      have hcond_eq : ∃ ω : ℂ, ‖ω‖ = 1 ∧ condTail (T x).toOrthonormalBasis ℓ U = ω • ketZero := by
        have hne_tail : ‖sliceTail (T x).toOrthonormalBasis ℓ U‖ ≠ 0 := by
          intro h; rw [h, zero_pow two_ne_zero] at htail_norm
          exact (inv_pos.mpr (pow_pos two_pos _)).ne htail_norm
        have hct : (condTail (T x).toOrthonormalBasis ℓ U).ofLp true = 0 := by
          rw [condTail_eq_smul_of_ne_zero _ _ _ hne_tail]
          simp [sliceTail_ofLp, htrue0]
        refine ⟨(condTail (T x).toOrthonormalBasis ℓ U).ofLp false, ?_, ?_⟩
        · have hsq := EuclideanSpace.norm_sq_eq (condTail (T x).toOrthonormalBasis ℓ U)
          rw [norm_condTail, one_pow, Fintype.sum_bool, hct, norm_zero, zero_pow two_ne_zero,
            zero_add] at hsq
          nlinarith [norm_nonneg ((condTail (T x).toOrthonormalBasis ℓ U).ofLp false)]
        · ext b
          cases b <;> simp [ketZero_ofLp, hct]
      obtain ⟨ω, hω, hct⟩ := hcond_eq
      have hcomp0 : pureState (SingleQubitBasis.computational.vec false) =
          pureState (condTail (T x).toOrthonormalBasis ℓ U) := by
        rw [hct, SingleQubitBasis.computational_vec]
        have hket0 : (ket false : Qubit) = ketZero := by
          ext b; cases b <;> simp [ket_apply, ketZero_ofLp]
        rw [hket0]
        ext a b
        simp only [pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
        have hω2 : ω * star ω = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow,
            Complex.ofReal_one]
        calc ketZero.ofLp a * star (ketZero.ofLp b)
            = (ω * star ω) * (ketZero.ofLp a * star (ketZero.ofLp b)) := by rw [hω2, one_mul]
          _ = ω * ketZero.ofLp a * (star ω * star (ketZero.ofLp b)) := by ring
      exact ⟨hcomp0, hproj_eq .computational hcomp0⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim)]
      have hpos : 0 < O q₀ + O q₁ :=
        lt_of_le_of_ne (by rw [hpSum]; positivity) (Ne.symm hp)
      have hsLeaf_pos : 0 < (O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1)) := by positivity
      have htomo : ∀ (u : Qubit) (hu : ‖u‖ = 1),
          O (Function.update acc' k (.rankOne u hu)) /
            ((O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1))) =
          pureStateFidelity u (pureState (condTail (T x).toOrthonormalBasis ℓ U)) := by
        intro u hu
        have hst := stateOracle_splitQuery k.isLt hyp x u hu (T x) ℓ
        change O (Function.update acc' k (.rankOne u hu)) = _ at hst
        rw [hst, ← hpSum, pureStateFidelity_pureState]
        have hne_tail : ‖sliceTail (T x).toOrthonormalBasis ℓ U‖ ≠ 0 := by
          intro h; rw [h, zero_pow two_ne_zero] at htail_norm
          exact (inv_pos.mpr (pow_pos two_pos _)).ne htail_norm
        rw [condTail_eq_smul_of_ne_zero _ _ _ hne_tail, inner_smul_right, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          mul_pow, inv_pow, htail_norm, inv_inv]
        have h2ne : ((2 : ℝ) ^ (n - (k.val + 1))) ≠ 0 := by positivity
        field_simp [hpos.ne', h2ne]
        rfl
      have hbloch : blochFromScaledQueries ((O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1)))
            (O (Function.update acc' k (.rankOne ketPlus norm_ketPlus)))
            (O (Function.update acc' k (.rankOne ketI norm_ketI)))
            (O (Function.update acc' k (.rankOne ketZero norm_ketZero))) =
          blochVec (pureState (condTail (T x).toOrthonormalBasis ℓ U)) := by
        rw [blochFromScaledQueries_of_ne_zero hsLeaf_pos.ne',
          htomo ketPlus norm_ketPlus, htomo ketI norm_ketI, htomo ketZero norm_ketZero]
        have hd := isDensityMatrix_pureState (norm_condTail (T x).toOrthonormalBasis ℓ U)
        exact (blochVec_eq_tomography hd.posSemidef.isHermitian hd.trace_eq_one).symm
      have hunit : blochVec (pureState (condTail (T x).toOrthonormalBasis ℓ U)) ⬝ᵥ
          blochVec (pureState (condTail (T x).toOrthonormalBasis ℓ U)) = 1 :=
        blochVec_pureState_dot_self (norm_condTail (T x).toOrthonormalBasis ℓ U)
      have hB0 : pureState ((SingleQubitBasis.ofUnitVec
          (ketOfBloch (normalizeBloch (blochFromScaledQueries
            ((O q₀ + O q₁) / (2 : ℝ) ^ (n - (k.val + 1)))
            (O (Function.update acc' k (.rankOne ketPlus norm_ketPlus)))
            (O (Function.update acc' k (.rankOne ketI norm_ketI)))
            (O (Function.update acc' k (.rankOne ketZero norm_ketZero))))))
          (norm_ketOfBloch (normalizeBloch_dot_self _))).vec false) =
          pureState (condTail (T x).toOrthonormalBasis ℓ U) := by
        rw [SingleQubitBasis.ofUnitVec_false, hbloch, normalizeBloch_of_dot_eq_one hunit,
          pureState_ketOfBloch hunit]
        have hd := isDensityMatrix_pureState (norm_condTail (T x).toOrthonormalBasis ℓ U)
        exact densityOfBloch_blochVec hd.posSemidef.isHermitian hd.trace_eq_one
      exact ⟨hB0, hproj_eq _ hB0⟩
  have heval_out : ∀ out : Bool,
      ((certifyBranch n k).toPOVM O).prob lab out =
        ∑ x : Fin k.val → Bool, ∑ ℓ : Fin (n - (k.val + 1)) → Bool,
          ‖slicePrefix k.isLt.le lab x‖ ^ 2 *
            ‖inner ℂ
              (if out then condTail (T x).toOrthonormalBasis ℓ
                  (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
               else orthoQubit (condTail (T x).toOrthonormalBasis ℓ
                  (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))))
              (sliceTail (T x).toOrthonormalBasis ℓ
                (reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x)))‖ ^ 2 := by
    intro out
    rw [POVM.prob, OracleSingleQubitProtocol.toPOVM_effect]
    unfold certifyBranch
    rw [measurePrefixLoop_effect O k.val 0 (by omega) _ _ _
      (f := fun _x acc ↦
        ∑ ℓ : Fin (n - (k.val + 1)) → Bool,
          let q₀ := Function.update acc k (.ofBasis .computational false)
          let q₁ := Function.update acc k (.ofBasis .computational true)
          let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1))
            ((onlineDTBasis O (n - (k.val + 1)) (k.val + 1) (by omega)
              q₀ q₁ (O q₀) (O q₁)).dtLeafQuery ℓ)
          ProductProjectorQuery.toMatrix
            (Function.update acc' k (.ofBasis (certifyFinalBasis O k (O q₀ + O q₁) acc') (!out))))
      out
      (fun _x acc {_} _ ↦ by
        simp only [OracleSingleQubitProtocol.evalOracle_query]
        rw [onlineDTLoop_effect O (n - (k.val + 1)) (k.val + 1) (by omega) _ _ _ _ _ _ _
          (f := fun _ℓ acc' ↦
            let q₀ := Function.update acc k (.ofBasis .computational false)
            let q₁ := Function.update acc k (.ofBasis .computational true)
            ProductProjectorQuery.toMatrix
              (Function.update acc' k
                (.ofBasis (certifyFinalBasis O k (O q₀ + O q₁) acc') (!out))))
          out
          (fun _ℓ acc' {_} _ ↦ by
            dsimp only
            unfold certifyFinalBasis
            split_ifs with h0
            · simp only [OracleSingleQubitProtocol.evalOracle_measure,
                OracleSingleQubitProtocol.evalOracle_done, SingleQubitAdaptive.effect_measure,
                SingleQubitAdaptive.effect_done]
              cases out <;> simp
            · simp only [OracleSingleQubitProtocol.evalOracle_query,
                OracleSingleQubitProtocol.evalOracle_measure,
                OracleSingleQubitProtocol.evalOracle_done, SingleQubitAdaptive.effect_measure,
                SingleQubitAdaptive.effect_done]
              cases out <;> simp)])]
    simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hproj := hfinal_basis x ℓ
    let U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x)
    let u : Qubit := if out then condTail (T x).toOrthonormalBasis ℓ U
      else orthoQubit (condTail (T x).toOrthonormalBasis ℓ U)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      cases out
      · simp only [Bool.false_eq_true, ↓reduceIte, norm_orthoQubit]
        exact norm_condTail _ _ _
      · simp only [↓reduceIte]
        exact norm_condTail _ _ _
    let acc := prefixQuery (n := n) x
    let q₀ := Function.update acc k (.ofBasis .computational false)
    let q₁ := Function.update acc k (.ofBasis .computational true)
    let acc' := overrideRange acc (k.val + 1) (n - (k.val + 1)) ((T x).dtLeafQuery ℓ)
    have hmat_eq : ProductProjectorQuery.toMatrix
        (Function.update acc' k (.ofBasis (certifyFinalBasis O k (O q₀ + O q₁) acc') (!out))) =
        ProductProjectorQuery.toMatrix (Function.update acc' k (.rankOne u hu)) := by
      ext y z
      rw [ProductProjectorQuery.toMatrix_apply, ProductProjectorQuery.toMatrix_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = k
      · rw [hi, Function.update_self, Function.update_self, SingleQubitProjector.ofBasis_mat,
          SingleQubitProjector.rankOne_mat]
        dsimp only [u]
        cases out
        · simpa using congr_fun (congr_fun hproj.2 (y k)) (z k)
        · simpa using congr_fun (congr_fun hproj.1 (y k)) (z k)
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have hstep := stateOracle_splitQuery k.isLt lab x u hu (T x) ℓ
    rw [stateOracle_apply] at hstep
    rw [← hstep]
    congr 3
  refine ⟨T, hT_phase, ?_, ?_⟩
  · rw [heval_out true]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [subtestAcceptProb_eq, Finset.mul_sum]
    simp
  · rw [heval_out false]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [subtestRejectProb_eq, Finset.mul_sum]
    simp

/-! ### Theorem 2 (`thm:main`): Single-copy certification for all mixed states -/

/-- The single-copy certification POVM of **Algorithm 1 (`alg:main`)** / **Theorem 2 (`thm:main`)**:
sample `k ∈ Fin n` uniformly at random and execute `certifyBranch n k` with oracle `O`. -/
noncomputable def certifySingleCopyPOVM (n : ℕ) [NeZero n] (O : ProductProjectorQuery n → ℝ) :
    POVM Bool (Fin n → Bool) :=
  POVM.mixture (Cslib.Probability.PMF.uniformOfFintype (Fin n))
    (fun k ↦ (certifyBranch n k).toPOVM O)

/-- **Theorem 2 (`thm:main`, Section 1 & Section 2)**: Given product-projector oracle access to
any pure `n`-qubit state `|hyp⟩` and one copy of any mixed state `ρ`, Algorithm 1
(`certifySingleCopyPOVM`) uses `n` single-qubit measurements, at most `6n` oracle queries, and
at most `7n` total steps per branch, and outputs:
* `Accept` (`true`) with probability at least `⟨hyp|ρ|hyp⟩`;
* `Reject` (`false`) with probability at least `(1 - ⟨hyp|ρ|hyp⟩) / n`. -/
theorem certify_single_copy (n : ℕ) [NeZero n] {hyp : Qubits n} (hhyp : ‖hyp‖ = 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    (∀ k : Fin n, (certifyBranch n k).measCount (stateOracle hyp) = n) ∧
    (∀ k : Fin n, (certifyBranch n k).queryCount (stateOracle hyp) ≤ 6 * n) ∧
    (∀ k : Fin n, (certifyBranch n k).stepCount (stateOracle hyp) ≤ 7 * n) ∧
    pureStateFidelity hyp ρ ≤ (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ true ∧
    (1 - pureStateFidelity hyp ρ) / (n : ℝ) ≤
      (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ false := by
  refine ⟨fun k ↦ certifyBranch_measCount _ k, fun k ↦ certifyBranch_queryCount_le _ k,
    fun k ↦ certifyBranch_stepCount_le _ k, ?_⟩
  have hpure : ∀ (lab : Qubits n), ‖lab‖ = 1 →
      ‖inner ℂ hyp lab‖ ^ 2 ≤
        (certifySingleCopyPOVM n (stateOracle hyp)).prob lab true ∧
      (1 - ‖inner ℂ hyp lab‖ ^ 2) / (n : ℝ) ≤
        (certifySingleCopyPOVM n (stateOracle hyp)).prob lab false := by
    intro lab hlab
    have hmix : ∀ b : Bool,
        (certifySingleCopyPOVM n (stateOracle hyp)).prob lab b =
          (n : ℝ)⁻¹ * ∑ k : Fin n, ((certifyBranch n k).toPOVM (stateOracle hyp)).prob lab b := by
      intro b
      rw [POVM.prob, certifySingleCopyPOVM, POVM.mixture_effect, sum_mulVec, dotProduct_sum,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_mulVec, dotProduct_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    constructor
    · rw [hmix true]
      refine (expected_prefix_fidelity_ge hhyp hlab).trans ?_
      gcongr with k
      obtain ⟨T, hT, hAcc, _⟩ := certifyBranch_pure_probs k hhyp hlab
      rw [hAcc, fidelityPotential]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hge := subtest_accept_ge (T x).toOrthonormalBasis
        (U := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le hyp x))
        (V := reIndexQubits (tailEquiv k.isLt) (condPrefix k.isLt.le lab x))
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (hT x).1 (hT x).2
      simpa [(reIndexQubits (tailEquiv k.isLt)).inner_map_map] using hge
    · rw [hmix false, ← expected_fidelityGap_eq hhyp hlab]
      gcongr with k
      obtain ⟨T, hT, _, hRej⟩ := certifyBranch_pure_probs k hhyp hlab
      rw [hRej]
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact subtest_reject_ge (T x).toOrthonormalBasis
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (by rw [(reIndexQubits (tailEquiv k.isLt)).norm_map, norm_condPrefix])
        (hT x).1 (hT x).2
  obtain ⟨p, ψ, hψ_norm, hρ_eq⟩ := exists_pmf_pureState_decomposition hρ
  have hsum_p : ∑ i, (p i).toReal = 1 := by
    have h1 := p.tsum_coe
    rw [tsum_fintype] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun i _ ↦ PMF.apply_ne_top p i), ENNReal.toReal_one] at h2
    exact h2
  have hfid_eq : pureStateFidelity hyp ρ =
      ∑ i, (p i).toReal * ‖inner ℂ hyp (ψ i)‖ ^ 2 := by
    rw [hρ_eq, pureStateFidelity_sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pureStateFidelity_pureState]
  have hprob_eq : ∀ b : Bool,
      (certifySingleCopyPOVM n (stateOracle hyp)).densityProb ρ b =
        ∑ i, (p i).toReal * (certifySingleCopyPOVM n (stateOracle hyp)).prob (ψ i) b := by
    intro b
    rw [hρ_eq, POVM.densityProb_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [POVM.densityProb_smul, POVM.densityProb_pureState]
  constructor
  · rw [hfid_eq, hprob_eq true]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hpure (ψ i) (hψ_norm i)).1 ENNReal.toReal_nonneg
  · rw [hfid_eq, hprob_eq false]
    have h1 : (1 - ∑ i, (p i).toReal * ‖inner ℂ hyp (ψ i)‖ ^ 2) / (n : ℝ) =
        ∑ i, (p i).toReal * ((1 - ‖inner ℂ hyp (ψ i)‖ ^ 2) / (n : ℝ)) := by
      conv_lhs => rw [← hsum_p]
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hpure (ψ i) (hψ_norm i)).2 ENNReal.toReal_nonneg

/-! ### Theorem 1 (`thm:main with repetitions`): Multi-copy amplification via Chernoff -/

/-- Number of copies used by the multi-copy certification algorithm (`thm:main with repetitions`).
When `δ < 1/2`, takes `⌈32 n ε⁻¹ ln(1/δ)⌉ + 1` copies; when `δ ≥ 1/2`, uses `0` copies. -/
noncomputable def certifyCopies (n : ℕ) (ε δ : ℝ) : ℕ :=
  if δ < 2⁻¹ then Nat.ceil (32 * (n : ℝ) * ε⁻¹ * Real.log (1 / δ)) + 1 else 0

/-- Multi-copy certification output distribution (`true` = Accept, `false` = Reject):
run `T = certifyCopies n ε δ` independent copies of `certifySingleCopyPOVM` on `ρ` and accept iff
strictly fewer than `(3 / 4) * T * (ε / n)` copies reject (using a fair coin on `0` copies when
`δ ≥ 1/2`). -/
noncomputable def certifyMultiCopy (n : ℕ) [NeZero n] (ε δ : ℝ)
    (O : ProductProjectorQuery n → ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) : PMF Bool := by
  classical
  exact if δ < 2⁻¹ then
    let T := certifyCopies n ε δ
    (Cslib.Probability.PMF.iid ((certifySingleCopyPOVM n O).measureDensity ρ hρ) T).map
      fun v ↦ decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
        (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)))
  else
    Cslib.Probability.PMF.uniformOfFintype Bool

/-- **Theorem 1 (`thm:main with repetitions`, Section 1)**: For every `n ≥ 1`, `0 < ε, δ < 1`,
pure hypothesis state `|hyp⟩`, and mixed lab state `ρ`, `certifyMultiCopy` uses
`T = certifyCopies n ε δ ≤ 35 n ε⁻¹ ln(1/δ)` copies of `ρ`, makes `n` single-qubit measurements
and at most `7n` total steps (queries + measurements) per copy (linear in the total number of
measurements), and outputs:
* `Accept` (`true`) with probability at least `1 - δ` if `⟨hyp|ρ|hyp⟩ ≥ 1 - ε / (2n)`;
* `Reject` (`false`) with probability at least `1 - δ` if `⟨hyp|ρ|hyp⟩ ≤ 1 - ε`. -/
theorem certify_with_repetitions (n : ℕ) [NeZero n] {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {hyp : Qubits n} (hhyp : ‖hyp‖ = 1)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    (certifyCopies n ε δ : ℝ) ≤ 35 * (n : ℝ) * ε⁻¹ * Real.log (1 / δ) ∧
    (∀ k : Fin n, (certifyBranch n k).measCount (stateOracle hyp) = n) ∧
    (∀ k : Fin n, (certifyBranch n k).stepCount (stateOracle hyp) ≤ 7 * n) ∧
    (1 - ε / (2 * (n : ℝ)) ≤ pureStateFidelity hyp ρ →
      1 - δ ≤ ((certifyMultiCopy n ε δ (stateOracle hyp) ρ hρ) true).toReal) ∧
    (pureStateFidelity hyp ρ ≤ 1 - ε →
      1 - δ ≤ ((certifyMultiCopy n ε δ (stateOracle hyp) ρ hρ) false).toReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le (n := n)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hmain := certify_single_copy n hhyp hρ
  have hT_mul : δ < 2⁻¹ → 32 * (n : ℝ) * Real.log (1 / δ) < (certifyCopies n ε δ : ℝ) * ε := by
    intro hδhalf
    have hT_gt : 32 * (n : ℝ) * ε⁻¹ * Real.log (1 / δ) < (certifyCopies n ε δ : ℝ) := by
      rw [certifyCopies, ite_eq_left_iff.mpr (fun nh ↦ (nh hδhalf).elim)]
      have hle := Nat.le_ceil (32 * (n : ℝ) * ε⁻¹ * Real.log (1 / δ))
      push_cast; linarith
    have := mul_lt_mul_of_pos_right hT_gt hε0
    have hsimp : 32 * (n : ℝ) * ε⁻¹ * Real.log (1 / δ) * ε =
        32 * (n : ℝ) * Real.log (1 / δ) := by field_simp [hε0.ne']
    linarith
  have hexp_of_log : ∀ {x : ℝ}, Real.log (1 / δ) ≤ x → Real.exp (-x) ≤ δ := fun h ↦
    (Real.exp_le_exp.mpr (neg_le_neg h)).trans
      (by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv])
  let T := certifyCopies n ε δ
  let p : PMF Bool := (certifySingleCopyPOVM n (stateOracle hyp)).measureDensity ρ hρ
  let score : Fin T → Bool → ℝ := fun _ b ↦ if b then 0 else 1
  have hscore_mean :
      ∑ i : Fin T, ∑ b : Bool, (p b).toReal * score i b = (T : ℝ) * (p false).toReal := by
    have hterm : ∀ i : Fin T, ∑ b : Bool, (p b).toReal * score i b = (p false).toReal :=
      fun _ ↦ by simp [score]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, hmain.1, hmain.2.2.1, ?_, ?_⟩
  · unfold certifyCopies
    split_ifs with hδhalf
    · have hinv2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
      have hlog2 : (0.6931471803 : ℝ) < Real.log (1 / δ) :=
        Real.log_two_gt_d9.trans (Real.log_lt_log two_pos hinv2)
      have hεinv : (1 : ℝ) < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hbase : (0.6931471803 : ℝ) ≤ (n : ℝ) * ε⁻¹ * Real.log (1 / δ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) * ε⁻¹ := by nlinarith
        nlinarith
      have hceil := Nat.ceil_lt_add_one (a := 32 * (n : ℝ) * ε⁻¹ * Real.log (1 / δ)) (by positivity)
      push_cast; linarith
    · simp only [Nat.cast_zero]; positivity
  · intro hcomp
    unfold certifyMultiCopy
    split_ifs with hδhalf
    · have hp_false : (p false).toReal ≤ ε / (2 * (n : ℝ)) := by
        have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false p
        have hge : 1 - ε / (2 * (n : ℝ)) ≤ (p true).toReal := by
          dsimp [p]
          rw [POVM.measureDensity_apply,
            ENNReal.toReal_ofReal (POVM.densityProb_nonneg _ hρ.posSemidef _)]
          exact hcomp.trans hmain.2.2.2.1
        linarith
      let μ : ℝ := (T : ℝ) * (ε / (2 * (n : ℝ)))
      have hmean : ∑ i : Fin T, ∑ b : Bool, (p b).toReal * score i b ≤ μ := by
        rw [hscore_mean]; exact mul_le_mul_of_nonneg_left hp_false (Nat.cast_nonneg T)
      have hchern := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
        (fun _ : Fin T ↦ p) score (fun _ b _ ↦ by cases b <;> simp [score]) hmean
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
      rw [show (1 + (2⁻¹ : ℝ)) * μ = (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)) by dsimp [μ]; ring]
        at hchern
      have hexp_le : Real.exp (-((2⁻¹ : ℝ) ^ 2 * μ / 3)) ≤ δ := hexp_of_log <| by
        rw [show (2⁻¹ : ℝ) ^ 2 * μ / 3 = (T : ℝ) * ε / (24 * (n : ℝ)) by dsimp [μ]; ring,
          le_div_iff₀ (by positivity)]
        nlinarith [hT_mul hδhalf]
      have hrej_eq :
          (((Cslib.Probability.PMF.iid p T).map fun v ↦
              decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
                (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)))) false).toReal =
          ((Cslib.Probability.PMF.pi fun _ : Fin T ↦ p).toOuterMeasure
            {v | (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)) ≤ ∑ i : Fin T, score i (v i)}).toReal := by
        rw [← Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun v _ ↦ by
            split_ifs
            · exact PMF.apply_ne_top _ _
            · exact ENNReal.zero_ne_top)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hiff : (false = decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
              (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)))) ↔
            ((3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)) ≤ ∑ i : Fin T, score i (v i)) := by
          rw [eq_comm, decide_eq_false_iff_not, not_lt]
        split_ifs with h1 h2 h3
        · rfl
        · exact (h2 (hiff.mp h1)).elim
        · exact (h1 (hiff.mpr h3)).elim
        · simp
      have htot := Cslib.Probability.PMF.toReal_true_add_toReal_false
        ((Cslib.Probability.PMF.iid p T).map fun v ↦
          decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
            (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ))))
      linarith [hrej_eq.le.trans (hchern.trans hexp_le)]
    · rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      norm_num; linarith
  · intro hsound
    unfold certifyMultiCopy
    split_ifs with hδhalf
    · have hp_false : ε / (n : ℝ) ≤ (p false).toReal := by
        dsimp [p]
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (POVM.densityProb_nonneg _ hρ.posSemidef _)]
        have h1 : ε / (n : ℝ) ≤ (1 - pureStateFidelity hyp ρ) / (n : ℝ) := by gcongr; linarith
        exact h1.trans hmain.2.2.2.2
      let μ : ℝ := (T : ℝ) * (ε / (n : ℝ))
      have hmean : μ ≤ ∑ i : Fin T, ∑ b : Bool, (p b).toReal * score i b := by
        rw [hscore_mean]; exact mul_le_mul_of_nonneg_left hp_false (Nat.cast_nonneg T)
      have hchern := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
        (fun _ : Fin T ↦ p) score (fun _ b _ ↦ by cases b <;> simp [score]) hmean
        (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      rw [show (1 - (4⁻¹ : ℝ)) * μ = (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)) by dsimp [μ]; ring]
        at hchern
      have hexp_le : Real.exp (-((4⁻¹ : ℝ) ^ 2 * μ / 2)) ≤ δ := hexp_of_log <| by
        rw [show (4⁻¹ : ℝ) ^ 2 * μ / 2 = (T : ℝ) * ε / (32 * (n : ℝ)) by dsimp [μ]; ring,
          le_div_iff₀ (by positivity)]
        linarith [hT_mul hδhalf]
      have hacc_le :
          (((Cslib.Probability.PMF.iid p T).map fun v ↦
              decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
                (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)))) true).toReal ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin T ↦ p).toOuterMeasure
            {v | ∑ i : Fin T, score i (v i) ≤ (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ))}).toReal := by
        rw [← Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun v _ ↦ by
            split_ifs
            · exact PMF.apply_ne_top _ _
            · exact ENNReal.zero_ne_top)]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hiff : (true = decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
              (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ)))) ↔
            (∑ i : Fin T, score i (v i) < (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ))) := by
          rw [eq_comm, decide_eq_true_eq]
        split_ifs with h1 h2 h3
        · exact le_rfl
        · exact (h2 (hiff.mp h1).le).elim
        · positivity
        · simp
      have htot := Cslib.Probability.PMF.toReal_true_add_toReal_false
        ((Cslib.Probability.PMF.iid p T).map fun v ↦
          decide ((∑ i : Fin T, if v i then (0 : ℝ) else 1) <
            (3 / 4 : ℝ) * (T : ℝ) * (ε / (n : ℝ))))
      linarith [hacc_le.trans (hchern.trans hexp_le)]
    · rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      norm_num; linarith

end Papers.arxiv_2506_11355
