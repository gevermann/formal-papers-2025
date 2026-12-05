module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Sweke, Seongwook Shin, Elies
   Gil-Fuster, "Kernel-based dequantization of variational QML without Random Fourier Features",
   arXiv:2503.23931, https://arxiv.org/abs/2503.23931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Papers.arxiv_2503_23931.Defs
public import Papers.arxiv_2503_23931.PQC
public import Papers.arxiv_2503_23931.MPS
import Cslib.Computability.Circuit.Synthesis
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity of MPS Kernel Evaluation, Tensor-Network Bridge, and Entangled Tensor Kernels

This module formalizes Observation 1 (Section 4), the exact tensor-network contraction bridge,
Section 6 (Entangled Tensor Kernels), and concrete non-degenerate joint witnesses for Sweke,
Shin, and Gil-Fuster (`arXiv:2503.23931`):

* Explicit `Cslib.Circuits.Circuit` arithmetic-circuit synthesis of the edge-bond-bond
  transfer-matrix contraction (`exists_kernel_arithCircuit`, **Observation 1**, `obs:eff_contract`,
  lines 529–543) with explicit gate-count bound `O(d D^3 M̃_max)` (line 534), together with the
  `0`-input normalization circuit (`exists_normSq_arithCircuit`) and polynomial-in-`d` scaling
  corollary (`exists_poly_kernel_arithCircuit`).
* Exact realization of `MPS.innerContract` as a `Cslib.Circuits.Frontier.TensorNetwork.contraction`
  on the two-chain ladder multigraph (`mpsInnerNetwork`, `mpsInnerNetwork_contraction`).
* Exact Entangled Tensor Kernel (ETK) realization of every MPS-reweighted PQC-inspired kernel
  via a diagonal MPO core tensor (`kernelDiagonalMPO`, `kernelDiagonalMPO_isDiagonal`,
  `kernelDiagonalMPO_maxBondDim_le`, `reweightedKernel_eq_etkEval`, Section 6, lines 560–568).
* Concrete unconditional non-degenerate `d = 2, D = 2, |Ω̃_D| = 9` joint witness verifying
  non-vacuity of all headline results simultaneously (`joint_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2503_23931

open scoped ComplexConjugate Matrix
open Cslib.Circuits Cslib.Circuits.Frontier

/-! ### Parameterized transfer-matrix environment -/

/-- Left-to-right transfer-matrix environment with site-local scalar weights `w j k`:
`E_0 = (1)` and `E_{m+1} = ∑_k w_{m, k} • ((B^(m)[k])ᴴ (E_m B^(m)[k]))`. -/
def weightedInnerEnv {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {d : ℕ} {physDim : Fin d → ℕ}
    (B : MPS 𝕜 physDim) (w : (j : Fin d) → Fin (physDim j) → 𝕜) :
    (m : ℕ) → (hm : m ≤ d) →
      Matrix (Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩))
        (Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)) 𝕜
  | 0, _ => fun _ _ ↦ 1
  | m + 1, hm =>
      ∑ k : Fin (physDim ⟨m, hm⟩),
        w ⟨m, hm⟩ k •
          ((B.site ⟨m, hm⟩ k)ᴴ *
            (weightedInnerEnv B w m (Nat.le_of_succ_le hm) * B.site ⟨m, hm⟩ k))

/-- Base case of `weightedInnerEnv`. -/
@[simp]
theorem weightedInnerEnv_zero {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {d : ℕ}
    {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim) (w : (j : Fin d) → Fin (physDim j) → 𝕜)
    (hm : 0 ≤ d)
    (α β : Fin (B.bondDim ⟨0, Nat.lt_succ_of_le hm⟩)) :
    weightedInnerEnv B w 0 hm α β = 1 := by
  rfl

/-- Step equation of `weightedInnerEnv`. -/
theorem weightedInnerEnv_succ {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {d : ℕ}
    {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim) (w : (j : Fin d) → Fin (physDim j) → 𝕜)
    (m : ℕ) (hm : m + 1 ≤ d) :
    weightedInnerEnv B w (m + 1) hm =
      ∑ k : Fin (physDim ⟨m, hm⟩),
        w ⟨m, hm⟩ k •
          ((B.site ⟨m, hm⟩ k)ᴴ *
            (weightedInnerEnv B w m (Nat.le_of_succ_le hm) * B.site ⟨m, hm⟩ k)) := by
  rfl

/-- Local copy of `MPS.mulLocalVec` with definitionally equal bond dimensions for internal
transfer-matrix reasoning. -/
private def modMPS {𝕜 : Type*} [Semiring 𝕜] {d : ℕ} {physDim : Fin d → ℕ}
    (B : MPS 𝕜 physDim) (a : (j : Fin d) → Fin (physDim j) → 𝕜) : MPS 𝕜 physDim where
  bondDim := B.bondDim
  bondDim_zero := B.bondDim_zero
  bondDim_last := B.bondDim_last
  site j k := a j k • B.site j k

private theorem modMPS_prefixVec {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ} {physDim : Fin d → ℕ}
    (B : MPS 𝕜 physDim) (a : (j : Fin d) → Fin (physDim j) → 𝕜)
    (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d) (α : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      (modMPS B a).prefixVec k m hm α =
        (∏ r : Fin m, a ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ (k ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)) *
          B.prefixVec k m hm α
  | 0, hm, α => by
      have h1 : (modMPS B a).prefixVec k 0 hm α = 1 := MPS.prefixVec_zero (modMPS B a) k hm α
      have h2 : B.prefixVec k 0 hm α = 1 := MPS.prefixVec_zero B k hm α
      rw [h1, h2, Fin.prod_univ_zero, one_mul]
  | m + 1, hm, β => by
      rw [MPS.prefixVec_succ (modMPS B a), MPS.prefixVec_succ B, Fin.prod_univ_castSucc]
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Fin.val_castSucc, Fin.val_last]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsite : (modMPS B a).site ⟨m, hm⟩ (k ⟨m, hm⟩) α β =
          a ⟨m, hm⟩ (k ⟨m, hm⟩) * B.site ⟨m, hm⟩ (k ⟨m, hm⟩) α β := rfl
      rw [modMPS_prefixVec B a k m (Nat.le_of_succ_le hm) α, hsite]
      ring

private theorem modMPS_eval {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ} {physDim : Fin d → ℕ}
    (B : MPS 𝕜 physDim) (a : (j : Fin d) → Fin (physDim j) → 𝕜)
    (k : (j : Fin d) → Fin (physDim j)) :
    (modMPS B a).eval k = (B.mulLocalVec a).eval k := by
  let α : Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < B.bondDim (Fin.last d); rw [B.bondDim_last]; omega⟩
  rw [MPS.eval_eq_prefixVec (modMPS B a) k α, modMPS_prefixVec B a k d le_rfl α,
    ← MPS.eval_eq_prefixVec B k α, MPS.mulLocalVec_eval]

private theorem innerEnv_modMPS_eq_weightedInnerEnv {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {d : ℕ} {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim)
    (a b : (j : Fin d) → Fin (physDim j) → 𝕜) :
    ∀ (m : ℕ) (hm : m ≤ d),
      (modMPS B a).innerEnv (modMPS B b) m hm =
        weightedInnerEnv B (fun j k ↦ star (a j k) * b j k) m hm
  | 0, hm => by
      ext α β
      have h1 : (modMPS B a).innerEnv (modMPS B b) 0 hm α β = 1 :=
        MPS.innerEnv_zero (modMPS B a) (modMPS B b) hm α β
      have h2 : weightedInnerEnv B (fun j k ↦ star (a j k) * b j k) 0 hm α β = 1 :=
        weightedInnerEnv_zero B (fun j k ↦ star (a j k) * b j k) hm α β
      exact h1.trans h2.symm
  | m + 1, hm => by
      rw [MPS.innerEnv_succ, weightedInnerEnv_succ,
        innerEnv_modMPS_eq_weightedInnerEnv B a b m (Nat.le_of_succ_le hm)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (a ⟨m, hm⟩ k • B.site ⟨m, hm⟩ k)ᴴ *
          (weightedInnerEnv B (fun j k ↦ star (a j k) * b j k) m (Nat.le_of_succ_le hm) *
            (b ⟨m, hm⟩ k • B.site ⟨m, hm⟩ k)) = _
      rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- `MPS.innerContract` of two local-vector modulations of `B` equals the `(0, 0)` entry of
`weightedInnerEnv B (fun j k ↦ star (a j k) * b j k) d`. -/
theorem innerContract_mulLocalVec_eq_weightedInnerEnv {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {d : ℕ} {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim)
    (a b : (j : Fin d) → Fin (physDim j) → 𝕜)
    (α : Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩)) :
    (B.mulLocalVec a).innerContract (B.mulLocalVec b) =
      weightedInnerEnv B (fun j k ↦ star (a j k) * b j k) d le_rfl α α := by
  rw [MPS.innerContract_eq_sum]
  have hsum :
      ∑ k : (j : Fin d) → Fin (physDim j),
          star ((B.mulLocalVec a).eval k) * (B.mulLocalVec b).eval k =
        ∑ k : (j : Fin d) → Fin (physDim j),
          star ((modMPS B a).eval k) * (modMPS B b).eval k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [modMPS_eval, modMPS_eval]
  rw [hsum, ← MPS.innerContract_eq_sum, MPS.innerContract_eq_innerEnv (modMPS B a) (modMPS B b) α α,
    innerEnv_modMPS_eq_weightedInnerEnv]

/-- With unit weights, `weightedInnerEnv B (fun _ _ ↦ 1)` equals `B.innerEnv B`. -/
theorem weightedInnerEnv_ones {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {d : ℕ}
    {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim) :
    ∀ (m : ℕ) (hm : m ≤ d),
      weightedInnerEnv B (fun _ _ ↦ (1 : 𝕜)) m hm = B.innerEnv B m hm
  | 0, hm => by
      ext α β
      rw [weightedInnerEnv_zero, MPS.innerEnv_zero]
  | m + 1, hm => by
      rw [weightedInnerEnv_succ, MPS.innerEnv_succ,
        weightedInnerEnv_ones B m (Nat.le_of_succ_le hm)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_smul]

/-! ### Arithmetic-circuit synthesis primitives over `Cslib.Circuits.arithInterpretation` -/

private theorem arithSynth_const {𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (s : Set ((Fin n → 𝕜) → 𝕜)) (c : 𝕜) :
    Synthesis (arithInterpretation 𝕜) s {fun _ ↦ c} 1 := by
  simpa [arithInterpretation] using
    (Synthesis.nullary (I := arithInterpretation 𝕜) (s := s) (.const c) rfl)

private theorem arithSynth_add_of {𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    {s : Set ((Fin n → 𝕜) → 𝕜)} {f g : (Fin n → 𝕜) → 𝕜} {a b : ℕ}
    (hf : Synthesis (arithInterpretation 𝕜) s {f} a)
    (hg : Synthesis (arithInterpretation 𝕜) s {g} b) :
    Synthesis (arithInterpretation 𝕜) s {fun x ↦ f x + g x} (a + b + 1) := by
  simpa [arithInterpretation] using hf.binary hg .add

private theorem arithSynth_mul_of {𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    {s : Set ((Fin n → 𝕜) → 𝕜)} {f g : (Fin n → 𝕜) → 𝕜} {a b : ℕ}
    (hf : Synthesis (arithInterpretation 𝕜) s {f} a)
    (hg : Synthesis (arithInterpretation 𝕜) s {g} b) :
    Synthesis (arithInterpretation 𝕜) s {fun x ↦ f x * g x} (a + b + 1) := by
  simpa [arithInterpretation] using hf.binary hg .mul

private theorem arithSynth_finset_sum {𝕜 ι : Type*} [CommSemiring 𝕜] {n : ℕ}
    {s : Set ((Fin n → 𝕜) → 𝕜)} (t : Finset ι)
    (f : ι → (Fin n → 𝕜) → 𝕜) (cost : ι → ℕ)
    (h : ∀ i ∈ t, Synthesis (arithInterpretation 𝕜) s {f i} (cost i)) :
    Synthesis (arithInterpretation 𝕜) s {fun x ↦ ∑ i ∈ t, f i x}
      ((∑ i ∈ t, (cost i + 1)) + 1) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simpa using arithSynth_const s (0 : 𝕜)
  | @insert a t ha ih =>
      have hstep :=
        arithSynth_add_of (h a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      have hcost : cost a + ((∑ i ∈ t, (cost i + 1)) + 1) + 1 =
          (∑ i ∈ insert a t, (cost i + 1)) + 1 := by
        rw [Finset.sum_insert ha]
        omega
      have hfun : (fun x ↦ f a x + ∑ i ∈ t, f i x) = (fun x ↦ ∑ i ∈ insert a t, f i x) := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hfun, hcost] at hstep
      exact hstep

private theorem arithSynth_fintype_sum {𝕜 ι : Type*} [CommSemiring 𝕜] [Fintype ι] {n : ℕ}
    {s : Set ((Fin n → 𝕜) → 𝕜)} (f : ι → (Fin n → 𝕜) → 𝕜) (cost : ι → ℕ)
    (h : ∀ i : ι, Synthesis (arithInterpretation 𝕜) s {f i} (cost i)) :
    Synthesis (arithInterpretation 𝕜) s {fun x ↦ ∑ i : ι, f i x}
      ((∑ i : ι, (cost i + 1)) + 1) :=
  arithSynth_finset_sum Finset.univ f cost fun i _ ↦ h i

private theorem arithSynth_linComb_left {𝕜 ι : Type*} [CommSemiring 𝕜] [Fintype ι] {n : ℕ}
    {s : Set ((Fin n → 𝕜) → 𝕜)} (c : ι → 𝕜) (f : ι → (Fin n → 𝕜) → 𝕜)
    (hf : ∀ i : ι, f i ∈ s) :
    Synthesis (arithInterpretation 𝕜) s {fun x ↦ ∑ i : ι, c i * f i x}
      (3 * Fintype.card ι + 1) := by
  have hterm : ∀ i : ι, Synthesis (arithInterpretation 𝕜) s {fun x ↦ c i * f i x} 2 := fun i ↦
    arithSynth_mul_of (arithSynth_const s (c i)) (Synthesis.of_mem (hf i))
  have hsum := arithSynth_fintype_sum (fun i x ↦ c i * f i x) (fun _ ↦ 2) hterm
  have hcard : (∑ _i : ι, (2 + 1)) + 1 = 3 * Fintype.card ι + 1 := by
    simp [Finset.sum_const, mul_comm]
  rw [hcard] at hsum
  exact hsum

private theorem arithSynth_linComb_right {𝕜 ι : Type*} [CommSemiring 𝕜] [Fintype ι] {n : ℕ}
    {s : Set ((Fin n → 𝕜) → 𝕜)} (f : ι → (Fin n → 𝕜) → 𝕜) (c : ι → 𝕜)
    (hf : ∀ i : ι, f i ∈ s) :
    Synthesis (arithInterpretation 𝕜) s {fun x ↦ ∑ i : ι, f i x * c i}
      (3 * Fintype.card ι + 1) := by
  have hterm : ∀ i : ι, Synthesis (arithInterpretation 𝕜) s {fun x ↦ f i x * c i} 2 := fun i ↦
    arithSynth_mul_of (Synthesis.of_mem (hf i)) (arithSynth_const s (c i))
  have hsum := arithSynth_fintype_sum (fun i x ↦ f i x * c i) (fun _ ↦ 2) hterm
  have hcard : (∑ _i : ι, (2 + 1)) + 1 = 3 * Fintype.card ι + 1 := by
    simp [Finset.sum_const, mul_comm]
  rw [hcard] at hsum
  exact hsum

private theorem arithSynth_weightedInnerEnv_step {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {d n Mmax : ℕ} {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim)
    (hMmax : ∀ j : Fin d, physDim j ≤ Mmax) (hMpos : 1 ≤ Mmax)
    (u v : (j : Fin d) → Fin (physDim j) → (Fin n → 𝕜) → 𝕜)
    (m : ℕ) (hm : m + 1 ≤ d)
    (s : Set ((Fin n → 𝕜) → 𝕜))
    (hu : ∀ k : Fin (physDim ⟨m, hm⟩), u ⟨m, hm⟩ k ∈ s)
    (hv : ∀ k : Fin (physDim ⟨m, hm⟩), v ⟨m, hm⟩ k ∈ s)
    (hE : ∀ (α β : Fin (B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩)),
      (fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) m (Nat.le_of_succ_le hm) α β) ∈
        s) :
    Synthesis (arithInterpretation 𝕜) s
      (Set.range fun p :
        Fin (B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm⟩) ×
          Fin (B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm⟩) ↦
        fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) (m + 1) hm p.1 p.2)
      (12 * B.maxBondDim ^ 3 * Mmax) := by
  let bm := B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
  let bm1 := B.bondDim ⟨m + 1, Nat.lt_succ_of_le hm⟩
  let D := B.maxBondDim
  have hbm_le : bm ≤ D := B.bondDim_le_maxBondDim _
  have hbm1_le : bm1 ≤ D := B.bondDim_le_maxBondDim _
  have hD_pos : 1 ≤ D := B.one_le_maxBondDim
  have hMj_le : physDim ⟨m, hm⟩ ≤ Mmax := hMmax ⟨m, hm⟩
  let Pterm : Fin (physDim ⟨m, hm⟩) → Fin bm1 × Fin bm1 → (Fin n → 𝕜) → 𝕜 :=
    fun k p z ↦
      (u ⟨m, hm⟩ k z * v ⟨m, hm⟩ k z) *
        ((B.site ⟨m, hm⟩ k)ᴴ *
          (weightedInnerEnv B (fun j l ↦ u j l z * v j l z) m (Nat.le_of_succ_le hm) *
            B.site ⟨m, hm⟩ k)) p.1 p.2
  have hP_one : ∀ k : Fin (physDim ⟨m, hm⟩),
      Synthesis (arithInterpretation 𝕜) s (Set.range (Pterm k)) (10 * D ^ 3) := by
    intro k
    let Tmat : Fin bm × Fin bm1 → (Fin n → 𝕜) → 𝕜 :=
      fun q z ↦
        (weightedInnerEnv B (fun j l ↦ u j l z * v j l z) m (Nat.le_of_succ_le hm) *
          B.site ⟨m, hm⟩ k) q.1 q.2
    have hT : Synthesis (arithInterpretation 𝕜) s (Set.range Tmat)
        (bm * bm1 * (3 * bm + 1)) := by
      have hfam := Synthesis.family (I := arithInterpretation 𝕜) (s := s) Tmat
        (fun _ ↦ 3 * bm + 1) fun q ↦ by
          have hl := arithSynth_linComb_right (s := s)
            (fun β z ↦
              weightedInnerEnv B (fun j l ↦ u j l z * v j l z) m (Nat.le_of_succ_le hm) q.1 β)
            (fun β ↦ B.site ⟨m, hm⟩ k β q.2) (fun β ↦ hE q.1 β)
          simpa [Tmat, Matrix.mul_apply, Fintype.card_fin] using hl
      have hcost : (∑ _q : Fin bm × Fin bm1, (3 * bm + 1)) = bm * bm1 * (3 * bm + 1) := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
      rw [hcost] at hfam
      exact hfam
    let Smat : Fin bm1 × Fin bm1 → (Fin n → 𝕜) → 𝕜 :=
      fun p z ↦
        ((B.site ⟨m, hm⟩ k)ᴴ *
          (weightedInnerEnv B (fun j l ↦ u j l z * v j l z) m (Nat.le_of_succ_le hm) *
            B.site ⟨m, hm⟩ k)) p.1 p.2
    have hS : Synthesis (arithInterpretation 𝕜) (s ∪ Set.range Tmat) (Set.range Smat)
        (bm1 * bm1 * (3 * bm + 1)) := by
      have hfam := Synthesis.family (I := arithInterpretation 𝕜) (s := s ∪ Set.range Tmat) Smat
        (fun _ ↦ 3 * bm + 1) fun p ↦ by
          have hl := arithSynth_linComb_left (s := s ∪ Set.range Tmat)
            (fun α ↦ star (B.site ⟨m, hm⟩ k α p.1))
            (fun α z ↦ Tmat (α, p.2) z)
            (fun α ↦ Set.mem_union_right _ ⟨(α, p.2), rfl⟩)
          simpa [Smat, Tmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.card_fin]
            using hl
      have hcost : (∑ _p : Fin bm1 × Fin bm1, (3 * bm + 1)) = bm1 * bm1 * (3 * bm + 1) := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
      rw [hcost] at hfam
      exact hfam
    let phase : (Fin n → 𝕜) → 𝕜 := fun z ↦ u ⟨m, hm⟩ k z * v ⟨m, hm⟩ k z
    have hphase : Synthesis (arithInterpretation 𝕜) (s ∪ Set.range Smat) {phase} 1 :=
      arithSynth_mul_of (Synthesis.of_mem (Set.mem_union_left _ (hu k)))
        (Synthesis.of_mem (Set.mem_union_left _ (hv k)))
    have hP : Synthesis (arithInterpretation 𝕜) ((s ∪ Set.range Smat) ∪ {phase})
        (Set.range (Pterm k)) (bm1 * bm1) := by
      have hfam := Synthesis.family (I := arithInterpretation 𝕜)
        (s := (s ∪ Set.range Smat) ∪ {phase}) (Pterm k) (fun _ ↦ 1) fun p ↦ by
          have hp_mem : Smat p ∈ (s ∪ Set.range Smat) ∪ {phase} :=
            Set.mem_union_left {phase} (Set.mem_union_right s ⟨p, rfl⟩)
          have hph_mem : phase ∈ (s ∪ Set.range Smat) ∪ {phase} :=
            Set.mem_union_right (s ∪ Set.range Smat) (Set.mem_singleton phase)
          have hm1 := arithSynth_mul_of (Synthesis.of_mem hph_mem) (Synthesis.of_mem hp_mem)
          simpa [Pterm, phase, Smat] using hm1
      have hcost : (∑ _p : Fin bm1 × Fin bm1, 1) = bm1 * bm1 := by
        simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
      rw [hcost] at hfam
      exact hfam
    have hcomb := (hT.trans hS).trans (hphase.trans hP)
    refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
    have h1 : 3 * bm + 1 ≤ 4 * D := by omega
    have h2 : bm * bm1 ≤ D * D := Nat.mul_le_mul hbm_le hbm1_le
    have h3 : bm1 * bm1 ≤ D * D := Nat.mul_le_mul hbm1_le hbm1_le
    have h4 : bm * bm1 * (3 * bm + 1) ≤ 4 * D ^ 3 := by
      calc
        bm * bm1 * (3 * bm + 1) ≤ (D * D) * (4 * D) := Nat.mul_le_mul h2 h1
        _ = 4 * D ^ 3 := by ring
    have h5 : bm1 * bm1 * (3 * bm + 1) ≤ 4 * D ^ 3 := by
      calc
        bm1 * bm1 * (3 * bm + 1) ≤ (D * D) * (4 * D) := Nat.mul_le_mul h3 h1
        _ = 4 * D ^ 3 := by ring
    have h6 : 1 ≤ D ^ 3 := by
      have : 1 ^ 3 ≤ D ^ 3 := Nat.pow_le_pow_left hD_pos 3
      simpa using this
    have h7 : bm1 * bm1 ≤ D ^ 3 := by
      calc
        bm1 * bm1 ≤ D * D := h3
        _ ≤ D * D * D := Nat.le_mul_of_pos_right _ (by omega)
        _ = D ^ 3 := by ring
    omega
  have hP_all : Synthesis (arithInterpretation 𝕜) s
      (⋃ k : Fin (physDim ⟨m, hm⟩), Set.range (Pterm k))
      (physDim ⟨m, hm⟩ * (10 * D ^ 3)) := by
    have hu := Synthesis.iUnion (I := arithInterpretation 𝕜) (s := s)
      (fun k : Fin (physDim ⟨m, hm⟩) ↦ Set.range (Pterm k)) (fun _ ↦ 10 * D ^ 3) hP_one
    have hcost : (∑ _k : Fin (physDim ⟨m, hm⟩), 10 * D ^ 3) = physDim ⟨m, hm⟩ * (10 * D ^ 3) := by
      simp [Finset.sum_const, Fintype.card_fin]
    rw [hcost] at hu
    exact hu
  have hSum : Synthesis (arithInterpretation 𝕜)
      (s ∪ ⋃ k : Fin (physDim ⟨m, hm⟩), Set.range (Pterm k))
      (Set.range fun p : Fin bm1 × Fin bm1 ↦
        fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) (m + 1) hm p.1 p.2)
      (bm1 * bm1 * (physDim ⟨m, hm⟩ + 1)) := by
    have hfam := Synthesis.family (I := arithInterpretation 𝕜)
      (s := s ∪ ⋃ k : Fin (physDim ⟨m, hm⟩), Set.range (Pterm k))
      (fun p : Fin bm1 × Fin bm1 ↦
        fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) (m + 1) hm p.1 p.2)
      (fun _ ↦ physDim ⟨m, hm⟩ + 1) fun p ↦ by
        have hs := arithSynth_fintype_sum
          (s := s ∪ ⋃ k : Fin (physDim ⟨m, hm⟩), Set.range (Pterm k))
          (fun k : Fin (physDim ⟨m, hm⟩) ↦ Pterm k p) (fun _ ↦ 0) fun k ↦
            Synthesis.of_mem (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, p, rfl⟩))
        have hcost : (∑ _k : Fin (physDim ⟨m, hm⟩), (0 + 1)) + 1 = physDim ⟨m, hm⟩ + 1 := by
          simp [Finset.sum_const, Fintype.card_fin]
        rw [hcost] at hs
        have hfun : (fun z ↦ ∑ k : Fin (physDim ⟨m, hm⟩), Pterm k p z) =
            (fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) (m + 1) hm p.1 p.2) := by
          funext z
          rw [weightedInnerEnv_succ]
          simp [Pterm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hfun] at hs
        exact hs
    have hcost : (∑ _p : Fin bm1 × Fin bm1, (physDim ⟨m, hm⟩ + 1)) =
        bm1 * bm1 * (physDim ⟨m, hm⟩ + 1) := by
      simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin]
    rw [hcost] at hfam
    exact hfam
  refine (hP_all.trans hSum).mono Set.Subset.rfl Set.Subset.rfl ?_
  have h1 : physDim ⟨m, hm⟩ * (10 * D ^ 3) ≤ 10 * D ^ 3 * Mmax := by
    calc
      physDim ⟨m, hm⟩ * (10 * D ^ 3) ≤ Mmax * (10 * D ^ 3) := Nat.mul_le_mul_right _ hMj_le
      _ = 10 * D ^ 3 * Mmax := by ring
  have h2 : bm1 * bm1 ≤ D ^ 3 := by
    have : bm1 * bm1 ≤ D * D := Nat.mul_le_mul hbm1_le hbm1_le
    have : D * D ≤ D * D * D := Nat.le_mul_of_pos_right _ (by omega)
    have hD3 : D ^ 3 = D * D * D := by ring
    omega
  have h3 : physDim ⟨m, hm⟩ + 1 ≤ 2 * Mmax := by omega
  have h4 : bm1 * bm1 * (physDim ⟨m, hm⟩ + 1) ≤ 2 * D ^ 3 * Mmax := by
    calc
      bm1 * bm1 * (physDim ⟨m, hm⟩ + 1) ≤ D ^ 3 * (2 * Mmax) := Nat.mul_le_mul h2 h3
      _ = 2 * D ^ 3 * Mmax := by ring
  have h12 : 10 * D ^ 3 * Mmax + 2 * D ^ 3 * Mmax = 12 * B.maxBondDim ^ 3 * Mmax := by
    dsimp [D]; ring
  omega

private theorem arithSynth_weightedInnerEnv {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜]
    {d n Mmax : ℕ} {physDim : Fin d → ℕ} (B : MPS 𝕜 physDim)
    (hMmax : ∀ j : Fin d, physDim j ≤ Mmax) (hMpos : 1 ≤ Mmax)
    (u v : (j : Fin d) → Fin (physDim j) → (Fin n → 𝕜) → 𝕜)
    (s : Set ((Fin n → 𝕜) → 𝕜))
    (hu : ∀ j k, u j k ∈ s) (hv : ∀ j k, v j k ∈ s) :
    ∀ (m : ℕ) (hm : m ≤ d),
      Synthesis (arithInterpretation 𝕜) s
        (Set.range fun p :
          Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) ×
            Fin (B.bondDim ⟨m, Nat.lt_succ_of_le hm⟩) ↦
          fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) m hm p.1 p.2)
        (1 + 12 * m * B.maxBondDim ^ 3 * Mmax)
  | 0, hm => by
      have hconst := arithSynth_const s (1 : 𝕜)
      refine hconst.mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨p, rfl⟩
      dsimp only
      have hfun :
          (fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) 0 hm p.1 p.2) =
            fun _ ↦ (1 : 𝕜) := by
        funext z
        exact weightedInnerEnv_zero B _ hm p.1 p.2
      rw [hfun]
      exact Set.mem_singleton _
  | m + 1, hm => by
      have ih := arithSynth_weightedInnerEnv B hMmax hMpos u v s hu hv m (Nat.le_of_succ_le hm)
      have hstep := arithSynth_weightedInnerEnv_step B hMmax hMpos u v m hm
        (s ∪ Set.range fun p :
          Fin (B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) ×
            Fin (B.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) ↦
          fun z ↦ weightedInnerEnv B (fun j k ↦ u j k z * v j k z) m
            (Nat.le_of_succ_le hm) p.1 p.2)
        (fun k ↦ Set.mem_union_left _ (hu ⟨m, hm⟩ k))
        (fun k ↦ Set.mem_union_left _ (hv ⟨m, hm⟩ k))
        (fun α β ↦ Set.mem_union_right _ ⟨(α, β), rfl⟩)
      refine (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl ?_
      have hmul : 12 * (m + 1) * B.maxBondDim ^ 3 * Mmax =
          12 * m * B.maxBondDim ^ 3 * Mmax + 12 * B.maxBondDim ^ 3 * Mmax := by ring
      omega

/-! ### Observation 1: Exact `O(d D^3 M̃_max)` arithmetic circuits (Section 4, lines 529–543) -/

/-- Total number of scalar input wires supplying both local Fourier feature families
`conj |ψ^(j)_D(x)⟩` and `|ψ^(j)_D(x')⟩` across all `d` coordinates (`2 ∑_j M̃_j`). -/
abbrev localFeatureInputCount {d : ℕ} (G : SymmetricFreqGrid d) : ℕ :=
  2 * ∑ j : Fin d, G.localDim j

/-- Canonical indexing equivalence between `(j, k_j)` pairs and `Fin (∑ j, G.localDim j)`. -/
private noncomputable def sigmaLocalEquiv {d : ℕ} (G : SymmetricFreqGrid d) :
    (Σ j : Fin d, Fin (G.localDim j)) ≃ Fin (∑ j : Fin d, G.localDim j) :=
  (Fintype.equivFin (Σ j : Fin d, Fin (G.localDim j))).trans
    (finCongr (by simp [Fintype.card_sigma, Fintype.card_fin]))

/-- Input vector feeding the conjugated local Fourier entries `conj (|ψ^(j)_D(x)⟩_{k_j})`
(first half) and local Fourier entries `|ψ^(j)_D(x')⟩_{k_j}` (second half) into an arithmetic
circuit of input arity `localFeatureInputCount G`. -/
noncomputable def localFourierInput {d : ℕ} (G : SymmetricFreqGrid d)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    Fin (localFeatureInputCount G) → ℂ :=
  fun i ↦
    let N := ∑ j : Fin d, G.localDim j
    if hi : i.val < N then
      let p := (sigmaLocalEquiv G).symm ⟨i.val, hi⟩
      conj (localFourierVec G p.1 x p.2)
    else
      let p := (sigmaLocalEquiv G).symm ⟨i.val - N, by
        have hlt := i.isLt
        dsimp [localFeatureInputCount] at hlt
        omega⟩
      localFourierVec G p.1 x' p.2

private theorem localFourierInput_left {d : ℕ} (G : SymmetricFreqGrid d)
    (x x' : EuclideanSpace ℝ (Fin d)) (j : Fin d) (k : Fin (G.localDim j)) :
    localFourierInput G x x'
      ⟨(sigmaLocalEquiv G ⟨j, k⟩).val, by
        have h := (sigmaLocalEquiv G ⟨j, k⟩).isLt
        dsimp [localFeatureInputCount]
        omega⟩ = conj (localFourierVec G j x k) := by
  have hlt : (sigmaLocalEquiv G ⟨j, k⟩).val < ∑ j : Fin d, G.localDim j :=
    (sigmaLocalEquiv G ⟨j, k⟩).isLt
  have hpair : ∀ p : Σ r : Fin d, Fin (G.localDim r), p = ⟨j, k⟩ →
      conj (localFourierVec G p.1 x p.2) = conj (localFourierVec G j x k) := by
    rintro _ rfl; rfl
  simp only [localFourierInput, hlt, ↓reduceDIte, Fin.eta]
  exact hpair _ ((sigmaLocalEquiv G).symm_apply_apply ⟨j, k⟩)

private theorem localFourierInput_right {d : ℕ} (G : SymmetricFreqGrid d)
    (x x' : EuclideanSpace ℝ (Fin d)) (j : Fin d) (k : Fin (G.localDim j)) :
    localFourierInput G x x'
      ⟨(∑ r : Fin d, G.localDim r) + (sigmaLocalEquiv G ⟨j, k⟩).val, by
        have h := (sigmaLocalEquiv G ⟨j, k⟩).isLt
        dsimp [localFeatureInputCount]
        omega⟩ = localFourierVec G j x' k := by
  have hlt : ¬ ((∑ r : Fin d, G.localDim r) + (sigmaLocalEquiv G ⟨j, k⟩).val <
      ∑ r : Fin d, G.localDim r) := by omega
  have hsub : (⟨(∑ r : Fin d, G.localDim r) + (sigmaLocalEquiv G ⟨j, k⟩).val -
      ∑ r : Fin d, G.localDim r, by
        have h := (sigmaLocalEquiv G ⟨j, k⟩).isLt
        omega⟩ : Fin (∑ r : Fin d, G.localDim r)) = sigmaLocalEquiv G ⟨j, k⟩ := by
    ext
    simp
  have hpair : ∀ p : Σ r : Fin d, Fin (G.localDim r), p = ⟨j, k⟩ →
      localFourierVec G p.1 x' p.2 = localFourierVec G j x' k := by
    rintro _ rfl; rfl
  simp only [localFourierInput, hlt, ↓reduceDIte]
  exact hpair _ (by rw [hsub]; exact (sigmaLocalEquiv G).symm_apply_apply ⟨j, k⟩)

/-- **Observation 1 (`obs:eff_contract`, Section 4, lines 529–543)**:
For any symmetric frequency grid `G` (`d > 0`), mirror-pair splitting `S`, and symmetric MPS
weighting `A` of maximum bond dimension `D = A.maxBondDim`, there exists an explicit arithmetic
circuit `c : Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature ℂ) (localFeatureInputCount G) 1`
(independent of `x, x'`) that evaluates the exact reweighted PQC-inspired kernel
`K_{(D, w)}(x, x')` from the local Fourier vectors `conj |ψ^(j)_D(x)⟩` and `|ψ^(j)_D(x')⟩`
with gate count `c.size ≤ 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim + 3` (`O(d D^3 M̃_max)`). -/
theorem exists_kernel_arithCircuit {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) :
    ∃ c : Circuit (arithSignature ℂ) (localFeatureInputCount G) 1,
      (∀ x x' : EuclideanSpace ℝ (Fin d),
        c.eval (arithInterpretation ℂ) (localFourierInput G x x') 0 =
          (reweightedKernel S (A.inducedWeight S hS) x x' : ℂ)) ∧
      c.size ≤ 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim + 3 := by
  let B := weightedMPS hd G A
  let BC : MPS ℂ G.localDim := B.map Complex.ofRealHom
  let invNorm : ℂ := ((B.innerContract B : ℝ) : ℂ)⁻¹
  let u : (j : Fin d) → Fin (G.localDim j) → (Fin (localFeatureInputCount G) → ℂ) → ℂ :=
    fun j k z ↦ z ⟨(sigmaLocalEquiv G ⟨j, k⟩).val, by
      have h := (sigmaLocalEquiv G ⟨j, k⟩).isLt
      dsimp [localFeatureInputCount]; omega⟩
  let v : (j : Fin d) → Fin (G.localDim j) → (Fin (localFeatureInputCount G) → ℂ) → ℂ :=
    fun j k z ↦ z ⟨(∑ r : Fin d, G.localDim r) + (sigmaLocalEquiv G ⟨j, k⟩).val, by
      have h := (sigmaLocalEquiv G ⟨j, k⟩).isLt
      dsimp [localFeatureInputCount]; omega⟩
  have hu : ∀ j k, u j k ∈ inputs (localFeatureInputCount G) := fun j k ↦ ⟨_, rfl⟩
  have hv : ∀ j k, v j k ∈ inputs (localFeatureInputCount G) := fun j k ↦ ⟨_, rfl⟩
  have hEnv := arithSynth_weightedInnerEnv BC G.localDim_le_maxLocalDim (G.one_le_maxLocalDim hd)
    u v (inputs (localFeatureInputCount G)) hu hv d le_rfl
  let α₀ : Fin (BC.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < BC.bondDim (Fin.last d); rw [BC.bondDim_last]; omega⟩
  let fNum : (Fin (localFeatureInputCount G) → ℂ) → ℂ :=
    fun z ↦ weightedInnerEnv BC (fun j k ↦ u j k z * v j k z) d le_rfl α₀ α₀
  let fOut : (Fin (localFeatureInputCount G) → ℂ) → ℂ := fun z ↦ invNorm * fNum z
  have hNum : Synthesis (arithInterpretation ℂ)
      (inputs (localFeatureInputCount G)) {fNum}
      (1 + 12 * d * BC.maxBondDim ^ 3 * G.maxLocalDim) :=
    hEnv.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨(α₀, α₀), rfl⟩) le_rfl
  have hOut : Synthesis (arithInterpretation ℂ) (inputs (localFeatureInputCount G)) {fOut}
      (1 + (1 + 12 * d * BC.maxBondDim ^ 3 * G.maxLocalDim) + 1) :=
    arithSynth_mul_of (arithSynth_const _ invNorm) hNum
  obtain ⟨c, hc_comp, hc_size⟩ := hOut.exists_circuit
  refine ⟨c, ?_, ?_⟩
  · intro x x'
    have hev : c.eval (arithInterpretation ℂ) (localFourierInput G x x') 0 =
        fOut (localFourierInput G x x') := by
      simpa using congrFun (hc_comp (localFourierInput G x x')) 0
    rw [hev, reweightedKernel_eq_mpsContract_div hd S hS hA, div_eq_inv_mul]
    have hnum_eq : fNum (localFourierInput G x x') =
        (featureMPS hd G A x).innerContract (featureMPS hd G A x') := by
      have hEq :
          (featureMPS hd G A x).innerContract (featureMPS hd G A x') =
            (BC.mulLocalVec (fun j k ↦ localFourierVec G j x k)).innerContract
              (BC.mulLocalVec (fun j k ↦ localFourierVec G j x' k)) := by
        rw [MPS.innerContract_eq_sum, MPS.innerContract_eq_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hx : (featureMPS hd G A x).eval k =
            (BC.mulLocalVec (fun j k ↦ localFourierVec G j x k)).eval k := by
          rw [featureMPS_eval, MPS.mulLocalVec_eval, MPS.map_eval, prod_localFourierVec]
          simp only [Complex.ofRealHom_eq_coe]
          ring
        have hx' : (featureMPS hd G A x').eval k =
            (BC.mulLocalVec (fun j k ↦ localFourierVec G j x' k)).eval k := by
          rw [featureMPS_eval, MPS.mulLocalVec_eval, MPS.map_eval, prod_localFourierVec]
          simp only [Complex.ofRealHom_eq_coe]
          ring
        rw [hx, hx']
      rw [hEq, innerContract_mulLocalVec_eq_weightedInnerEnv BC _ _ α₀]
      dsimp only [fNum]
      have hw : (fun j k ↦ u j k (localFourierInput G x x') * v j k (localFourierInput G x x')) =
          (fun j k ↦ star (localFourierVec G j x k) * localFourierVec G j x' k) := by
        funext j k
        dsimp only [u, v]
        rw [localFourierInput_left, localFourierInput_right, RCLike.star_def]
      rw [hw]
    dsimp only [fOut, invNorm]
    rw [hnum_eq]
  · have hBbd : BC.maxBondDim ≤ 2 * A.maxBondDim := by
      dsimp only [BC, B]
      rw [MPS.map_maxBondDim]
      exact weightedMPS_maxBondDim_le hd G A
    have hpow : BC.maxBondDim ^ 3 ≤ 8 * A.maxBondDim ^ 3 := by
      have h := Nat.pow_le_pow_left hBbd 3
      calc
        BC.maxBondDim ^ 3 ≤ (2 * A.maxBondDim) ^ 3 := h
        _ = 8 * A.maxBondDim ^ 3 := by ring
    have hmul : 12 * d * BC.maxBondDim ^ 3 * G.maxLocalDim ≤
        96 * d * A.maxBondDim ^ 3 * G.maxLocalDim := by
      calc
        12 * d * BC.maxBondDim ^ 3 * G.maxLocalDim
            ≤ 12 * d * (8 * A.maxBondDim ^ 3) * G.maxLocalDim :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
        _ = 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim := by ring
    omega

/-- **Normalization Contraction Complexity (`TNL15`, Section 4, lines 516–535)**:
There exists a `0`-input real arithmetic circuit `c` evaluating the exact normalization factor
`2 ‖w‖_2^2 = ⟨B^{w̃_s} | B^{w̃_s}⟩` with gate count
`c.size ≤ 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim + 2` (`O(d D^3 M̃_max)`). -/
theorem exists_normSq_arithCircuit {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) :
    ∃ c : Circuit (arithSignature ℝ) 0 1,
      c.eval (arithInterpretation ℝ) Fin.elim0 0 = 2 * ‖A.inducedWeight S hS‖ ^ 2 ∧
      c.size ≤ 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim + 2 := by
  let B := weightedMPS hd G A
  have h1 : Synthesis (arithInterpretation ℝ) (inputs 0) {fun _ ↦ (1 : ℝ)} 1 :=
    arithSynth_const (inputs 0) (1 : ℝ)
  have hEnv := arithSynth_weightedInnerEnv B G.localDim_le_maxLocalDim (G.one_le_maxLocalDim hd)
    (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
    (inputs 0 ∪ {fun _ ↦ (1 : ℝ)})
    (fun _ _ ↦ Set.mem_union_right _ (Set.mem_singleton _))
    (fun _ _ ↦ Set.mem_union_right _ (Set.mem_singleton _)) d le_rfl
  let α₀ : Fin (B.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < B.bondDim (Fin.last d); rw [B.bondDim_last]; omega⟩
  have hOut : Synthesis (arithInterpretation ℝ) (inputs 0)
      {fun _ ↦ weightedInnerEnv B (fun _ _ ↦ (1 : ℝ) * 1) d le_rfl α₀ α₀}
      (1 + (1 + 12 * d * B.maxBondDim ^ 3 * G.maxLocalDim)) :=
    (h1.trans hEnv).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨(α₀, α₀), rfl⟩) le_rfl
  obtain ⟨c, hc_comp, hc_size⟩ := hOut.exists_circuit
  refine ⟨c, ?_, ?_⟩
  · have hev : c.eval (arithInterpretation ℝ) Fin.elim0 0 =
        weightedInnerEnv B (fun _ _ ↦ (1 : ℝ) * 1) d le_rfl α₀ α₀ := by
      simpa using congrFun (hc_comp Fin.elim0) 0
    rw [hev]
    have hones : (fun (j : Fin d) (_ : Fin (G.localDim j)) ↦ (1 : ℝ) * 1) =
        fun _ _ ↦ (1 : ℝ) := by
      funext j k
      exact mul_one 1
    rw [hones, weightedInnerEnv_ones B d le_rfl, ← MPS.innerContract_eq_innerEnv B B α₀ α₀,
      weightedMPS_innerContract_self hd S hS hA]
  · have hBbd : B.maxBondDim ≤ 2 * A.maxBondDim := weightedMPS_maxBondDim_le hd G A
    have hpow : B.maxBondDim ^ 3 ≤ 8 * A.maxBondDim ^ 3 := by
      calc
        B.maxBondDim ^ 3 ≤ (2 * A.maxBondDim) ^ 3 := Nat.pow_le_pow_left hBbd 3
        _ = 8 * A.maxBondDim ^ 3 := by ring
    have hmul : 12 * d * B.maxBondDim ^ 3 * G.maxLocalDim ≤
        96 * d * A.maxBondDim ^ 3 * G.maxLocalDim := by
      calc
        12 * d * B.maxBondDim ^ 3 * G.maxLocalDim
            ≤ 12 * d * (8 * A.maxBondDim ^ 3) * G.maxLocalDim :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
        _ = 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim := by ring
    omega

/-- **Polynomial-in-`d` Scaling Corollary (Observation 1, Section 4, lines 535–540)**:
Whenever a family of symmetric MPS weightings has bond dimension `D(d) ≤ c_D d^p` and local
frequency count `M̃_max(d) ≤ M₀`, the exact reweighted PQC-inspired kernel is evaluated by an
arithmetic circuit of size `≤ 96 c_D^3 M₀ d^(3 p + 1) + 3 = O(poly(d))`, even though the
underlying frequency set `|Ω̃_D| ≥ M̃_min^d` grows exponentially in `d`. -/
theorem exists_poly_kernel_arithCircuit {d M cD p M₀ : ℕ} (hd : 0 < d)
    {G : SymmetricFreqGrid d} (S : FreqSplitting d M) (hS : S.SplitsGrid G)
    {A : MPS ℝ G.localDim} (hA : A.IsSymmetricWeighting)
    (hD : A.maxBondDim ≤ cD * d ^ p) (hM : G.maxLocalDim ≤ M₀) :
    ∃ c : Circuit (arithSignature ℂ) (localFeatureInputCount G) 1,
      (∀ x x' : EuclideanSpace ℝ (Fin d),
        c.eval (arithInterpretation ℂ) (localFourierInput G x x') 0 =
          (reweightedKernel S (A.inducedWeight S hS) x x' : ℂ)) ∧
      c.size ≤ 96 * cD ^ 3 * M₀ * d ^ (3 * p + 1) + 3 := by
  obtain ⟨c, heval, hsize⟩ := exists_kernel_arithCircuit hd S hS hA
  refine ⟨c, heval, hsize.trans ?_⟩
  have hpow : A.maxBondDim ^ 3 ≤ cD ^ 3 * d ^ (3 * p) := by
    calc
      A.maxBondDim ^ 3 ≤ (cD * d ^ p) ^ 3 := Nat.pow_le_pow_left hD 3
      _ = cD ^ 3 * (d ^ p) ^ 3 := by rw [mul_pow]
      _ = cD ^ 3 * d ^ (3 * p) := by rw [← pow_mul, mul_comm p 3]
  have hprod : 96 * d * A.maxBondDim ^ 3 * G.maxLocalDim ≤
      96 * cD ^ 3 * M₀ * d ^ (3 * p + 1) := by
    calc
      96 * d * A.maxBondDim ^ 3 * G.maxLocalDim
          ≤ 96 * d * (cD ^ 3 * d ^ (3 * p)) * M₀ :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) hM
      _ = 96 * cD ^ 3 * M₀ * (d ^ (3 * p) * d) := by ring
      _ = 96 * cD ^ 3 * M₀ * d ^ (3 * p + 1) := by rw [← pow_succ]
  omega

/-! ### Exact bridge to `Cslib.Circuits.Frontier.TensorNetwork.contraction` -/

/-- Sum-over-bond-assignments expansion of `MPS.prefixVec`. -/
private theorem prefixVec_eq_sum_bonds {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ}
    {physDim : Fin d → ℕ} (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j)) :
    ∀ (m : ℕ) (hm : m ≤ d) (αLast : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le hm⟩)),
      A.prefixVec k m hm αLast =
        ∑ α : (i : Fin m) → Fin (A.bondDim ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le i.isLt hm)⟩),
          ∏ r : Fin m,
            A.site ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ (k ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
              (α r)
              (if hr : r.val + 1 < m then α ⟨r.val + 1, hr⟩
               else
                 have hreq : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (d + 1)) =
                     ⟨r.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le r.isLt hm)⟩ :=
                   Fin.ext (by dsimp; have := r.isLt; omega)
                 hreq ▸ αLast)
  | 0, hm, αLast => by
      rw [MPS.prefixVec_zero]
      simp
  | m + 1, hm, αLast => by
      rw [MPS.prefixVec_succ]
      simp only [Matrix.vecMul, dotProduct]
      let P := (i : Fin m) →
        Fin (A.bondDim ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hm))⟩)
      let P' := (i : Fin (m + 1)) →
        Fin (A.bondDim ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le i.isLt hm)⟩)
      let e : Fin (A.bondDim ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) × P ≃ P' :=
        { toFun := fun q i ↦
            if hi : i.val < m then q.2 ⟨i.val, hi⟩
            else
              have hmeq : m = i.val := by have := i.isLt; omega
              have hreq :
                  (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (d + 1)) =
                    ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le i.isLt hm)⟩ :=
                Fin.ext hmeq
              hreq ▸ q.1
          invFun := fun α ↦ (α (Fin.last m), fun i ↦ α i.castSucc)
          left_inv := fun ⟨a, α⟩ ↦ by
            ext
            · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
            · rename_i i
              simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
          right_inv := fun α ↦ by
            funext i
            by_cases hi : i.val < m
            · simp only [hi, ↓reduceDIte]
              rfl
            · have him : i = Fin.last m := by ext; simp; omega
              subst him
              simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [prefixVec_eq_sum_bonds A k m (Nat.le_of_succ_le hm) a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have he_r : e (a, α) r.castSucc = α r := by simp [e]
        have hlt1 : r.castSucc.val + 1 < m + 1 := by simp [r.isLt]
        simp only [he_r, hlt1, ↓reduceDIte]
        by_cases hrm : r.val + 1 < m
        · have he_next : e (a, α) ⟨r.castSucc.val + 1, hlt1⟩ = α ⟨r.val + 1, hrm⟩ := by
            simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc, hrm, ↓reduceDIte]
          simp only [hrm, ↓reduceDIte, he_next]
          rfl
        · have hmeq : m = r.val + 1 := by have := r.isLt; omega
          have he_next : e (a, α) ⟨r.castSucc.val + 1, hlt1⟩ =
              (Fin.ext hmeq :
                (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (d + 1)) =
                  ⟨r.val + 1,
                    Nat.succ_lt_succ (lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm))⟩) ▸ a := by
            simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc, hrm, ↓reduceDIte]
          simp only [hrm, ↓reduceDIte, he_next]
          rfl
      · have he_last : e (a, α) (Fin.last m) = a := by simp [e]
        have hnot : ¬ ((Fin.last m).val + 1 < m + 1) := by simp
        simp only [he_last, hnot, ↓reduceDIte]
        rfl

/-- Sum-over-bond-assignments expansion of `MPS.eval`. -/
theorem mps_eval_eq_sum_bonds {𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ}
    {physDim : Fin d → ℕ} (A : MPS 𝕜 physDim) (k : (j : Fin d) → Fin (physDim j)) :
    A.eval k =
      ∑ α : (i : Fin (d + 1)) → Fin (A.bondDim i),
        ∏ j : Fin d,
          A.site j (k j) (α ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            (α ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  let αLast : Fin (A.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < A.bondDim (Fin.last d); rw [A.bondDim_last]; omega⟩
  rw [A.eval_eq_prefixVec k αLast, prefixVec_eq_sum_bonds A k d le_rfl αLast]
  let P := (i : Fin d) → Fin (A.bondDim ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  let P' := (i : Fin (d + 1)) → Fin (A.bondDim i)
  let e : P ≃ P' :=
    { toFun := fun α i ↦
        if hi : i.val < d then α ⟨i.val, hi⟩
        else
          have hieq : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = i := Fin.ext (by dsimp; omega)
          hieq ▸ αLast
      invFun := fun α i ↦ α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      left_inv := fun α ↦ by
        funext i
        simp only [i.isLt, ↓reduceDIte, Fin.eta]
      right_inv := fun α ↦ by
        funext i
        by_cases hi : i.val < d
        · simp only [hi, ↓reduceDIte]
        · have hieq : i = Fin.last d := Fin.ext (by simp; omega)
          subst hieq
          have h1 : A.bondDim (Fin.last d) = 1 := A.bondDim_last
          ext
          have hlt1 := (α (Fin.last d)).isLt
          have hlt2 := (if hi : (Fin.last d).val < d then α ⟨(Fin.last d).val, Nat.lt_succ_of_lt hi⟩
            else (Fin.ext (by simp) : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d) ▸
              αLast).isLt
          omega }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have he_l : e α ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = α j := by
    simp only [e, Equiv.coe_fn_mk, j.isLt, ↓reduceDIte, Fin.eta]
  rw [he_l]
  by_cases hj : j.val + 1 < d
  · simp only [e, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  · simp only [e, Equiv.coe_fn_mk, hj, ↓reduceDIte]

/-- Uniform edge alphabet size `U = Fin (mpsAlphabetSize A B)` accommodating all physical and
virtual bond indices of `A` and `B`. -/
def mpsAlphabetSize {𝕜 : Type*} {d : ℕ} {physDim : Fin d → ℕ}
    (A B : MPS 𝕜 physDim) : ℕ :=
  max (max A.maxBondDim B.maxBondDim) (Finset.univ.sup physDim) + 1

/-- Realization of the open-boundary MPS inner-product diagram `⟨A | B⟩` (`TNL14` / `TNL15`) as
an explicit `Cslib.Circuits.Frontier.TensorNetwork` on the two-chain ladder multigraph with
`2 d` vertices (`Bool × Fin d`) and `3 d + 2` edges (`Fin d ⊕ Fin (d + 1) ⊕ Fin (d + 1)`). -/
def mpsInnerNetwork {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {d : ℕ}
    (hd : 0 < d) {physDim : Fin d → ℕ} (A B : MPS 𝕜 physDim) :
    TensorNetwork 𝕜 (Fin (mpsAlphabetSize A B)) (Bool × Fin d)
      (Fin d ⊕ Fin (d + 1) ⊕ Fin (d + 1)) where
  src
    | .inl j => (false, j)
    | .inr (.inl i) =>
        if hi : i.val = 0 then (false, ⟨0, hd⟩)
        else (false, ⟨i.val - 1, by omega⟩)
    | .inr (.inr i) =>
        if hi : i.val = 0 then (true, ⟨0, hd⟩)
        else (true, ⟨i.val - 1, by omega⟩)
  tgt
    | .inl j => (true, j)
    | .inr (.inl i) =>
        if hi : i.val < d then (false, ⟨i.val, hi⟩)
        else (false, ⟨d - 1, by omega⟩)
    | .inr (.inr i) =>
        if hi : i.val < d then (true, ⟨i.val, hi⟩)
        else (true, ⟨d - 1, by omega⟩)
  tensor
    | (false, j), x =>
        if hk : (x (.inl j)).val < physDim j then
          if hα : (x (.inr (.inl ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))).val <
              A.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then
            if hβ : (x (.inr (.inl ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))).val <
                A.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ then
              star (A.site j ⟨(x (.inl j)).val, hk⟩
                ⟨(x (.inr (.inl ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))).val, hα⟩
                ⟨(x (.inr (.inl ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))).val, hβ⟩)
            else 0
          else 0
        else 0
    | (true, j), x =>
        if hk : (x (.inl j)).val < physDim j then
          if hα : (x (.inr (.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))).val <
              B.bondDim ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then
            if hβ : (x (.inr (.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))).val <
                B.bondDim ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ then
              B.site j ⟨(x (.inl j)).val, hk⟩
                ⟨(x (.inr (.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))).val, hα⟩
                ⟨(x (.inr (.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))).val, hβ⟩
            else 0
          else 0
        else 0
  tensor_congr := by
    rintro ⟨b, j⟩ x y h
    cases b
    · have hk : x (.inl j) = y (.inl j) := h (.inl j) (Or.inl rfl)
      have hα : x (.inr (.inl ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
          y (.inr (.inl ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) :=
        h (.inr (.inl ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (Or.inr (by simp [j.isLt]))
      have hβ : x (.inr (.inl ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) =
          y (.inr (.inl ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) :=
        h (.inr (.inl ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) (Or.inl (by simp))
      simp only [hk, hα, hβ]
    · have hk : x (.inl j) = y (.inl j) := h (.inl j) (Or.inr rfl)
      have hα : x (.inr (.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
          y (.inr (.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) :=
        h (.inr (.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (Or.inr (by simp [j.isLt]))
      have hβ : x (.inr (.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) =
          y (.inr (.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) :=
        h (.inr (.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) (Or.inl (by simp))
      simp only [hk, hα, hβ]

/-- **Tensor-Network Contraction Equivalence**:
The `Cslib.Circuits.Frontier.TensorNetwork.contraction` of the two-chain ladder network
`mpsInnerNetwork hd A B` equals the exact edge-bond-bond contraction `A.innerContract B`. -/
theorem mpsInnerNetwork_contraction {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {d : ℕ}
    (hd : 0 < d) {physDim : Fin d → ℕ} (A B : MPS 𝕜 physDim) :
    (mpsInnerNetwork hd A B).contraction = A.innerContract B := by
  classical
  let U := Fin (mpsAlphabetSize A B)
  let N := mpsInnerNetwork hd A B
  rw [TensorNetwork.contraction, MPS.innerContract_eq_sum]
  let P_k := (j : Fin d) → Fin (physDim j)
  let P_A := (i : Fin (d + 1)) → Fin (A.bondDim i)
  let P_B := (i : Fin (d + 1)) → Fin (B.bondDim i)
  let embed : P_k × P_A × P_B → (Fin d ⊕ Fin (d + 1) ⊕ Fin (d + 1) → U) :=
    fun ⟨k, α, β⟩ e ↦
      match e with
      | .inl j => ⟨(k j).val, by
          have h1 := (k j).isLt
          have h2 : physDim j ≤ Finset.univ.sup physDim :=
            Finset.le_sup (f := physDim) (Finset.mem_univ j)
          dsimp [U, mpsAlphabetSize]
          omega⟩
      | .inr (.inl i) => ⟨(α i).val, by
          have h1 := (α i).isLt
          have h2 := A.bondDim_le_maxBondDim i
          dsimp [U, mpsAlphabetSize]
          omega⟩
      | .inr (.inr i) => ⟨(β i).val, by
          have h1 := (β i).isLt
          have h2 := B.bondDim_le_maxBondDim i
          dsimp [U, mpsAlphabetSize]
          omega⟩
  have hembed_inj : Function.Injective embed := by
    rintro ⟨k₁, α₁, β₁⟩ ⟨k₂, α₂, β₂⟩ h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j
      exact Fin.ext (by simpa [embed] using congrArg Fin.val (congrFun h (.inl j)))
    · funext i
      exact Fin.ext (by simpa [embed] using congrArg Fin.val (congrFun h (.inr (.inl i))))
    · funext i
      exact Fin.ext (by simpa [embed] using congrArg Fin.val (congrFun h (.inr (.inr i))))
  have hzero : ∀ x : (Fin d ⊕ Fin (d + 1) ⊕ Fin (d + 1) → U),
      x ∉ Set.range embed → (∏ v : Bool × Fin d, N.tensor v x) = 0 := by
    intro x hx
    by_cases hvalid :
        (∀ j : Fin d, (x (.inl j)).val < physDim j) ∧
        (∀ i : Fin (d + 1), (x (.inr (.inl i))).val < A.bondDim i) ∧
        (∀ i : Fin (d + 1), (x (.inr (.inr i))).val < B.bondDim i)
    · exfalso
      apply hx
      refine ⟨(fun j ↦ ⟨(x (.inl j)).val, hvalid.1 j⟩,
        fun i ↦ ⟨(x (.inr (.inl i))).val, hvalid.2.1 i⟩,
        fun i ↦ ⟨(x (.inr (.inr i))).val, hvalid.2.2 i⟩), ?_⟩
      funext e
      rcases e with j | (i | i) <;> exact Fin.ext rfl
    · push Not at hvalid
      by_cases hk : ∀ j : Fin d, (x (.inl j)).val < physDim j
      · by_cases hA : ∀ i : Fin (d + 1), (x (.inr (.inl i))).val < A.bondDim i
        · obtain ⟨i, hi⟩ := hvalid hk hA
          by_cases hid : i.val < d
          · refine Finset.prod_eq_zero (Finset.mem_univ (true, ⟨i.val, hid⟩)) ?_
            have hnot : ¬ ((x (.inr (.inr ⟨i.val, Nat.lt_succ_of_lt hid⟩))).val <
                B.bondDim ⟨i.val, Nat.lt_succ_of_lt hid⟩) := by
              have hfin : (⟨i.val, Nat.lt_succ_of_lt hid⟩ : Fin (d + 1)) = i := Fin.ext rfl
              rw [hfin]
              omega
            dsimp [N, mpsInnerNetwork]
            split_ifs <;> rfl
          · have hid_eq : i = ⟨(d - 1) + 1, Nat.succ_lt_succ (by omega : d - 1 < d)⟩ :=
              Fin.ext (by dsimp; omega)
            refine Finset.prod_eq_zero (Finset.mem_univ (true, ⟨d - 1, by omega⟩)) ?_
            have hnot : ¬ ((x (.inr (.inr ⟨(d - 1) + 1,
                Nat.succ_lt_succ (by omega : d - 1 < d)⟩))).val <
                B.bondDim ⟨(d - 1) + 1, Nat.succ_lt_succ (by omega : d - 1 < d)⟩) := by
              rw [← hid_eq]
              omega
            dsimp [N, mpsInnerNetwork]
            split_ifs <;> rfl
        · push Not at hA
          obtain ⟨i, hi⟩ := hA
          by_cases hid : i.val < d
          · refine Finset.prod_eq_zero (Finset.mem_univ (false, ⟨i.val, hid⟩)) ?_
            have hnot : ¬ ((x (.inr (.inl ⟨i.val, Nat.lt_succ_of_lt hid⟩))).val <
                A.bondDim ⟨i.val, Nat.lt_succ_of_lt hid⟩) := by
              have hfin : (⟨i.val, Nat.lt_succ_of_lt hid⟩ : Fin (d + 1)) = i := Fin.ext rfl
              rw [hfin]
              omega
            dsimp [N, mpsInnerNetwork]
            split_ifs <;> rfl
          · have hid_eq : i = ⟨(d - 1) + 1, Nat.succ_lt_succ (by omega : d - 1 < d)⟩ :=
              Fin.ext (by dsimp; omega)
            refine Finset.prod_eq_zero (Finset.mem_univ (false, ⟨d - 1, by omega⟩)) ?_
            have hnot : ¬ ((x (.inr (.inl ⟨(d - 1) + 1,
                Nat.succ_lt_succ (by omega : d - 1 < d)⟩))).val <
                A.bondDim ⟨(d - 1) + 1, Nat.succ_lt_succ (by omega : d - 1 < d)⟩) := by
              rw [← hid_eq]
              omega
            dsimp [N, mpsInnerNetwork]
            split_ifs <;> rfl
      · push Not at hk
        obtain ⟨j, hj⟩ := hk
        refine Finset.prod_eq_zero (Finset.mem_univ (false, j)) ?_
        have hnot : ¬ ((x (.inl j)).val < physDim j) := by omega
        dsimp [N, mpsInnerNetwork]
        simp only [hnot, ↓reduceDIte]
  have hsum_range :
      ∑ x : (Fin d ⊕ Fin (d + 1) ⊕ Fin (d + 1) → U), ∏ v : Bool × Fin d, N.tensor v x =
        ∑ q : P_k × P_A × P_B, ∏ v : Bool × Fin d, N.tensor v (embed q) := by
    rw [← Finset.sum_image (f := fun x ↦ ∏ v : Bool × Fin d, N.tensor v x)
      (g := embed) (s := Finset.univ) (fun a _ b _ h ↦ hembed_inj h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hzero x ?_
    intro hmem
    obtain ⟨q, rfl⟩ := hmem
    exact hx (Finset.mem_image_of_mem embed (Finset.mem_univ q))
  rw [hsum_range, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, mps_eval_eq_sum_bonds A k, mps_eval_eq_sum_bonds B k, star_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, star_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [N, mpsInnerNetwork, embed]
    simp [(k j).isLt, (α _).isLt]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp [N, mpsInnerNetwork, embed]
    simp [(k j).isLt, (β _).isLt]

/-! ### Section 6: Entangled Tensor Kernels with diagonal MPO core (`main.tex:560–568`) -/

/-- The diagonal MPO core tensor `W` realizing `K_{(D, w)}(x, x')` as an Entangled Tensor Kernel
with local feature maps `|ψ^(j)_D(x)⟩` (Section 6, lines 560–568, `TNL14 = ETK1 = ETK2`).
Its diagonal blocks are given by the scaled Hadamard square `(normSq⁻¹) • (B^{w̃_s} ⊙ B^{w̃_s})`. -/
noncomputable def kernelDiagonalMPO {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (normSq : ℝ) : MPO ℂ G.localDim where
  bondDim :=
    ((((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
      Complex.ofRealHom).bondDim
  bondDim_zero :=
    ((((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
      Complex.ofRealHom).bondDim_zero
  bondDim_last :=
    ((((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
      Complex.ofRealHom).bondDim_last
  site j k l :=
    if k = l then
      ((((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
        Complex.ofRealHom).site j k
    else 0

/-- The ETK core tensor `kernelDiagonalMPO` is strictly diagonal in the physical indices
(Section 6, line 562). -/
theorem kernelDiagonalMPO_isDiagonal {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (normSq : ℝ) :
    (kernelDiagonalMPO hd G A normSq).IsDiagonal := by
  rw [MPO.isDiagonal_iff]
  intro j k l hne
  dsimp only [kernelDiagonalMPO]
  simp only [hne, ↓reduceIte]
  rfl

/-- The bond dimension of `kernelDiagonalMPO` is bounded by `4 * A.maxBondDim ^ 2`, determined
solely by the bond dimension `D = A.maxBondDim` of the MPS weighting `A`
(Section 6, line 563). -/
theorem kernelDiagonalMPO_maxBondDim_le {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (normSq : ℝ) :
    (kernelDiagonalMPO hd G A normSq).maxBondDim ≤ 4 * A.maxBondDim ^ 2 := by
  let B := weightedMPS hd G A
  let C := ((B.hadamard B).scale hd normSq⁻¹).map Complex.ofRealHom
  have hle : (kernelDiagonalMPO hd G A normSq).maxBondDim ≤ C.maxBondDim :=
    (kernelDiagonalMPO hd G A normSq).maxBondDim_le fun j ↦ C.bondDim_le_maxBondDim j
  have hC : C.maxBondDim ≤ B.maxBondDim * B.maxBondDim := by
    dsimp only [C]
    rw [MPS.map_maxBondDim, MPS.scale_maxBondDim]
    exact MPS.hadamard_maxBondDim_le B B
  have hB : B.maxBondDim ≤ 2 * A.maxBondDim := weightedMPS_maxBondDim_le hd G A
  calc
    (kernelDiagonalMPO hd G A normSq).maxBondDim ≤ C.maxBondDim := hle
    _ ≤ B.maxBondDim * B.maxBondDim := hC
    _ ≤ (2 * A.maxBondDim) * (2 * A.maxBondDim) := Nat.mul_le_mul hB hB
    _ = 4 * A.maxBondDim ^ 2 := by ring

private theorem kernelDiagonalMPO_prefixVec_diag {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (normSq : ℝ) (k : G.MultiIdx) :
    ∀ (m : ℕ) (hm : m ≤ d),
      (kernelDiagonalMPO hd G A normSq).prefixVec k k m hm =
        ((((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
          Complex.ofRealHom).prefixVec k m hm
  | 0, hm => by
      ext α
      have h1 := MPO.prefixVec_zero (kernelDiagonalMPO hd G A normSq) k k hm α
      have h2 := MPS.prefixVec_zero
        ((((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
          Complex.ofRealHom) k hm α
      exact h1.trans h2.symm
  | m + 1, hm => by
      rw [MPO.prefixVec_succ, MPS.prefixVec_succ,
        kernelDiagonalMPO_prefixVec_diag hd G A normSq k m (Nat.le_of_succ_le hm)]
      congr 1
      dsimp only [kernelDiagonalMPO]
      simp only [↓reduceIte]

/-- Diagonal matrix element of `kernelDiagonalMPO`. -/
theorem kernelDiagonalMPO_eval_diag {d : ℕ} (hd : 0 < d) (G : SymmetricFreqGrid d)
    (A : MPS ℝ G.localDim) (normSq : ℝ) (k : G.MultiIdx) :
    (kernelDiagonalMPO hd G A normSq).eval k k =
      ((normSq⁻¹ * ((weightedMPS hd G A).eval k * (weightedMPS hd G A).eval k) : ℝ) : ℂ) := by
  let C := (((weightedMPS hd G A).hadamard (weightedMPS hd G A)).scale hd normSq⁻¹).map
    Complex.ofRealHom
  let α : Fin (C.bondDim ⟨d, Nat.lt_succ_self d⟩) :=
    ⟨0, by change 0 < C.bondDim (Fin.last d); rw [C.bondDim_last]; omega⟩
  rw [MPO.eval_eq_prefixVec (kernelDiagonalMPO hd G A normSq) k k α,
    kernelDiagonalMPO_prefixVec_diag hd G A normSq k d le_rfl, ← MPS.eval_eq_prefixVec C k α]
  dsimp only [C]
  rw [MPS.map_eval, MPS.scale_eval, MPS.hadamard_eval]
  rfl

/-- **Exact Entangled Tensor Kernel Representation (`TNL14 = ETK1 = ETK2`, Section 6,
lines 560–568)**:
Every MPS-reweighted PQC-inspired kernel `K_{(D, w)}(x, x')` is an exact Entangled Tensor
Kernel (`etkEval`) with local Fourier feature maps `localFourierVec G` and the diagonal MPO
core tensor `kernelDiagonalMPO hd G A (⟨B^{w̃_s} | B^{w̃_s}⟩)`. -/
theorem reweightedKernel_eq_etkEval {d M : ℕ} (hd : 0 < d) {G : SymmetricFreqGrid d}
    (S : FreqSplitting d M) (hS : S.SplitsGrid G) {A : MPS ℝ G.localDim}
    (hA : A.IsSymmetricWeighting) (x x' : EuclideanSpace ℝ (Fin d)) :
    etkEval (localFourierVec G)
        (kernelDiagonalMPO hd G A ((weightedMPS hd G A).innerContract (weightedMPS hd G A)))
        x x' =
      (reweightedKernel S (A.inducedWeight S hS) x x' : ℂ) := by
  let normSq := (weightedMPS hd G A).innerContract (weightedMPS hd G A)
  rw [etkEval_of_isDiagonal _ (kernelDiagonalMPO_isDiagonal hd G A normSq),
    reweightedKernel_eq_mpsContract_div hd S hS hA, MPS.innerContract_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kernelDiagonalMPO_eval_diag, featureMPS_eval, featureMPS_eval,
    ← map_prod (starRingEnd ℂ), prod_localFourierVec, prod_localFourierVec, RCLike.star_def,
    map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
    div_eq_inv_mul]
  ring

/-! ### Unconditional non-degenerate joint witness (`d = 2, D = 2, |Ω̃_D| = 9`) -/

/-- **Unconditional Joint Non-Vacuity Witness**:
Explicit `d = 2`, 1-qubit (`q = 2`) Pauli-`Z` encoding strategy, Pauli-`X` PQC model,
`9`-frequency symmetric grid `{-2, 0, 2}²` (`M = 4`), and genuinely entangled bond-dimension-`2`
non-constant symmetric MPS weighting `A` satisfying all hypotheses of `pqcModel_fourier_rep`,
`pqcModel_mem_rkhs`, `weightedMPS_innerContract_self`, `reweightedKernel_eq_mpsContract_div`,
`exists_kernel_arithCircuit` (Observation 1), and `reweightedKernel_eq_etkEval` (Section 6)
simultaneously. -/
theorem joint_nonvacuity_witness :
    ∃ (G : SymmetricFreqGrid 2) (S : FreqSplitting 2 4) (hS : S.SplitsGrid G)
      (A : MPS ℝ G.localDim) (hA : A.IsSymmetricWeighting) (arch : PQCArchitecture 2 2 Unit),
      G.fullSet.card = 9 ∧
      A.maxBondDim = 2 ∧
      (∃ k₁ k₂ : G.MultiIdx, A.eval k₁ ≠ A.eval k₂) ∧
      (arch.strategy.toSymmetricFreqGrid (by omega)).fullSet = G.fullSet ∧
      (∀ θ : Unit,
        have : Fact (TauCeti.positiveDefiniteKernelOperator
            (pqcKernel S (weightMatrix (A.inducedWeight S hS)))).PosSemidef :=
          ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
            (pqcKernel_posSemidef S
              (weightMatrix_posDef (A.inducedWeight_isWeighting S hS hA.eval_ne_zero)).posSemidef)⟩
        ∃ f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator
            (pqcKernel S (weightMatrix (A.inducedWeight S hS)))),
          ∀ x : EuclideanSpace ℝ (Fin 2), f x = pqcModel arch (by omega) θ x) ∧
      (∃ c : Circuit (arithSignature ℂ) (localFeatureInputCount G) 1,
        (∀ x x' : EuclideanSpace ℝ (Fin 2),
          c.eval (arithInterpretation ℂ) (localFourierInput G x x') 0 =
            (reweightedKernel S (A.inducedWeight S hS) x x' : ℂ)) ∧
        c.size ≤ 96 * 2 * A.maxBondDim ^ 3 * G.maxLocalDim + 3) ∧
      (∀ x x' : EuclideanSpace ℝ (Fin 2),
        etkEval (localFourierVec G)
            (kernelDiagonalMPO (by omega) G A
              ((weightedMPS (by omega) G A).innerContract (weightedMPS (by omega) G A)))
            x x' =
          (reweightedKernel S (A.inducedWeight S hS) x x' : ℂ)) := by
  let G : SymmetricFreqGrid 2 :=
    { halfCount := fun _ ↦ 1
      coordFreq := fun _ k ↦ 2 * ((k.val : ℝ) - 1)
      coordFreq_center := fun _ ↦ by simp [symCenter_val]
      coordFreq_rev := fun _ k ↦ by
        simp only [Fin.val_rev]
        have hlt : k.val < 3 := k.isLt
        have hsub : ((3 - (k.val + 1) : ℕ) : ℝ) = 2 - (k.val : ℝ) := by
          have : 3 - (k.val + 1) = 2 - k.val := by omega
          rw [this, Nat.cast_sub (by omega)]
          norm_num
        rw [hsub]
        ring
      coordFreq_injective := fun _ a b h ↦ by
        ext
        have : (a.val : ℝ) = (b.val : ℝ) := by linarith
        exact Nat.cast_injective this }
  have hGcard : G.fullSet.card = 9 := by
    rw [G.card_fullSet, Fin.prod_univ_two, G.localDim_eq]
    norm_num [G]
  obtain ⟨M, S, hS, hScard⟩ := exists_splitting_of_grid G
  have hM : M = 4 := by
    rw [hGcard] at hScard
    omega
  subst hM
  let A : MPS ℝ G.localDim :=
    MPS.add (by omega)
      (MPS.rankOne fun _ _ ↦ (1 : ℝ))
      (MPS.rankOne fun _ k ↦ if k.val = 1 then (2 : ℝ) else 1)
  have hAeval : ∀ k : G.MultiIdx,
      A.eval k = 1 + ∏ j : Fin 2, (if (k j).val = 1 then (2 : ℝ) else 1) := fun k ↦ by
    change (MPS.add (by omega) _ _).eval k = _
    rw [MPS.add_eval, MPS.rankOne_eval, MPS.rankOne_eval, Finset.prod_const_one]
  have hAbond : A.maxBondDim = 2 := by
    apply le_antisymm
    · calc
        A.maxBondDim ≤
            (MPS.rankOne (fun (_ : Fin 2) (_ : Fin (G.localDim _)) ↦ (1 : ℝ))).maxBondDim +
            (MPS.rankOne (fun (_ : Fin 2) (k : Fin (G.localDim _)) ↦
              if k.val = 1 then (2 : ℝ) else 1)).maxBondDim := MPS.add_maxBondDim_le (by omega) _ _
        _ = 1 + 1 := by rw [MPS.rankOne_maxBondDim, MPS.rankOne_maxBondDim]
        _ = 2 := rfl
    · have hle := A.bondDim_le_maxBondDim ⟨1, by omega⟩
      have heq : A.bondDim ⟨1, by omega⟩ = 2 := by
        change (MPS.add (by omega) _ _).bondDim ⟨1, by omega⟩ = 2
        rw [MPS.add_bondDim_interior (by omega) _ _ ⟨1, by omega⟩ (by simp) (by simp),
          MPS.rankOne_bondDim, MPS.rankOne_bondDim]
      omega
  have hAsym : A.IsSymmetricWeighting := MPS.isSymmetricWeighting_mk
    (fun k ↦ by
      rw [hAeval k]
      have hpos : 0 < ∏ j : Fin 2, (if (k j).val = 1 then (2 : ℝ) else 1) :=
        Finset.prod_pos fun j _ ↦ by split_ifs <;> norm_num
      linarith)
    (fun k ↦ by
      rw [hAeval (flipIdx k), hAeval k]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hiff : (flipIdx k j).val = 1 ↔ (k j).val = 1 := by
        rw [flipIdx_apply, Fin.val_rev]
        have hlt : (k j).val < 3 := (k j).isLt
        change 3 - ((k j).val + 1) = 1 ↔ (k j).val = 1
        omega
      by_cases h : (k j).val = 1
      · have h' := hiff.mpr h
        simp only [h, h', ↓reduceIte]
      · have h' := mt hiff.mp h
        simp only [h, h', ↓reduceIte])
  have hAnonconst : ∃ k₁ k₂ : G.MultiIdx, A.eval k₁ ≠ A.eval k₂ := by
    refine ⟨G.zero, fun _ ↦ ⟨0, by change 0 < 3; omega⟩, ?_⟩
    rw [hAeval, hAeval, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [G, symCenter_val]
    norm_num
  let Zmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  have hZ : Zmat.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [IsSelfAdjoint]
  let Denc : DataEncodingStrategy 2 2 :=
    { numGates := fun _ ↦ 1
      hamiltonian := fun _ _ ↦ Zmat
      hamiltonian_isHermitian := fun _ _ ↦ hZ }
  have hDenc_grid : (Denc.toSymmetricFreqGrid (by omega)).fullSet = G.fullSet := by
    have hZ_spec : (Finset.univ.image (hZ.eigenvalues : Fin 2 → ℝ)) = {(-1 : ℝ), 1} := by
      have hchar : ∀ a : Fin 2, hZ.eigenvalues a = 1 ∨ hZ.eigenvalues a = -1 := by
        intro a
        have hmul := hZ.mulVec_eigenvectorBasis a
        have hne : (hZ.eigenvectorBasis a).ofLp ≠ 0 := fun h0 ↦
          hZ.eigenvectorBasis.orthonormal.ne_zero a (WithLp.ofLp_injective 2 h0)
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, (hZ.eigenvectorBasis a).ofLp i ≠ 0 := by
          by_contra h
          push Not at h
          exact hne (funext h)
        have hcomp := congrFun hmul i
        simp only [Zmat, Matrix.mulVec_diagonal, Pi.smul_apply, Complex.real_smul] at hcomp
        fin_cases i
        · have h0val : (![(1 : ℂ), -1] : Fin 2 → ℂ) ⟨0, by omega⟩ = 1 := rfl
          rw [h0val, one_mul] at hcomp
          have h1 : (hZ.eigenvalues a : ℂ) = (1 : ℝ) := by
            have := mul_right_cancel₀ hi (by rw [one_mul]; exact hcomp.symm :
              (hZ.eigenvalues a : ℂ) * (hZ.eigenvectorBasis a).ofLp ⟨0, by omega⟩ =
                1 * (hZ.eigenvectorBasis a).ofLp ⟨0, by omega⟩)
            simpa using this
          exact Or.inl (Complex.ofReal_injective h1)
        · have h1val : (![(1 : ℂ), -1] : Fin 2 → ℂ) ⟨1, by omega⟩ = -1 := rfl
          rw [h1val] at hcomp
          have h1 : (hZ.eigenvalues a : ℂ) = ((-1 : ℝ) : ℂ) := by
            have := mul_right_cancel₀ hi (hcomp.symm :
              (hZ.eigenvalues a : ℂ) * (hZ.eigenvectorBasis a).ofLp ⟨1, by omega⟩ =
                (-1 : ℂ) * (hZ.eigenvectorBasis a).ofLp ⟨1, by omega⟩)
            simpa using this
          exact Or.inr (Complex.ofReal_injective h1)
      have htr : Zmat.trace = 0 := by
        simp [Zmat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      have hspec_tr : Zmat.trace = ∑ a : Fin 2, (hZ.eigenvalues a : ℂ) := by
        have hsp := hZ.spectral_theorem
        have hU : (hZ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            (hZ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hZ.eigenvectorUnitary.2
        calc
          Zmat.trace
              = ((hZ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                  Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) *
                  (hZ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).trace := by
                conv_lhs => rw [hsp]
                simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
          _ = ((hZ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
                  (hZ.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
                  Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues)).trace := by
                rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          _ = (Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues)).trace := by
                rw [hU, Matrix.one_mul]
          _ = ∑ a : Fin 2, (hZ.eigenvalues a : ℂ) := by
                simp [Matrix.trace_diagonal]
      rw [htr, Fin.sum_univ_two] at hspec_tr
      have heig01 : hZ.eigenvalues 0 + hZ.eigenvalues 1 = 0 :=
        Complex.ofReal_injective (by simpa using hspec_tr.symm)
      ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        rcases hchar a with h | h <;> simp [h]
      · rintro (rfl | rfl)
        · rcases hchar 0 with h0 | h0
          · exact ⟨1, by linarith⟩
          · exact ⟨0, h0⟩
        · rcases hchar 0 with h0 | h0
          · exact ⟨0, h0⟩
          · exact ⟨1, by linarith⟩
    have hcoord : ∀ j : Fin 2, Denc.coordFreqSet j = {(-2 : ℝ), 0, 2} := by
      intro j
      have hhas1 : ∃ a : Fin 2, hZ.eigenvalues a = 1 := by
        have hmem : (1 : ℝ) ∈ Finset.univ.image (hZ.eigenvalues : Fin 2 → ℝ) := by
          rw [hZ_spec]; simp
        simpa using hmem
      have hhasm1 : ∃ a : Fin 2, hZ.eigenvalues a = -1 := by
        have hmem : (-1 : ℝ) ∈ Finset.univ.image (hZ.eigenvalues : Fin 2 → ℝ) := by
          rw [hZ_spec]; simp
        simpa using hmem
      ext r
      rw [Denc.mem_coordFreqSet_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨p, qIdx, rfl⟩
        simp only [Denc, Fin.sum_univ_one]
        have hp : hZ.eigenvalues (p 0) ∈ ({(-1 : ℝ), 1} : Finset ℝ) := by
          rw [← hZ_spec]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hq : hZ.eigenvalues (qIdx 0) ∈ ({(-1 : ℝ), 1} : Finset ℝ) := by
          rw [← hZ_spec]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] <;> norm_num
      · rintro (rfl | rfl | rfl)
        · obtain ⟨a, ha⟩ := hhasm1
          obtain ⟨b, hb⟩ := hhas1
          exact ⟨fun _ ↦ a, fun _ ↦ b, by simp [Denc, ha, hb]; norm_num⟩
        · obtain ⟨a, ha⟩ := hhas1
          exact ⟨fun _ ↦ a, fun _ ↦ a, by simp [Denc, ha]⟩
        · obtain ⟨a, ha⟩ := hhas1
          obtain ⟨b, hb⟩ := hhasm1
          exact ⟨fun _ ↦ a, fun _ ↦ b, by simp [Denc, ha, hb]; norm_num⟩
    ext ω
    rw [Denc.mem_fullSet_toSymmetricFreqGrid (by omega), SymmetricFreqGrid.mem_fullSet_iff]
    constructor
    · intro hω
      have hex : ∀ j : Fin 2, ∃ k : Fin (G.localDim j), G.coordFreq j k = ω j := fun j ↦ by
        have hj := hω j
        rw [hcoord j] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with hj | hj | hj
        · exact ⟨⟨0, by change 0 < 3; omega⟩, by dsimp [G]; norm_num [hj]⟩
        · exact ⟨⟨1, by change 1 < 3; omega⟩, by dsimp [G]; norm_num [hj]⟩
        · exact ⟨⟨2, by change 2 < 3; omega⟩, by dsimp [G]; norm_num [hj]⟩
      choose k hk using hex
      exact ⟨k, by ext j; rw [G.freqVec_apply]; exact hk j⟩
    · rintro ⟨k, rfl⟩ j
      rw [hcoord j]
      simp only [SymmetricFreqGrid.freqVec_apply, Finset.mem_insert, Finset.mem_singleton]
      have hlt : (k j).val < 3 := (k j).isLt
      interval_cases hv : (k j).val <;> (dsimp [G]; norm_num [hv])
  let Xmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hX : Xmat.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Xmat, Matrix.conjTranspose_apply]
  let arch : PQCArchitecture 2 2 Unit :=
    { strategy := Denc
      depth := 2
      gateOrder :=
        { toFun := fun i ↦ ⟨i, ⟨0, Nat.zero_lt_one⟩⟩
          invFun := fun p ↦ p.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨j, k⟩ ↦ by
            have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
              have hlt : k.val < 1 := k.isLt
              dsimp; omega)
            subst hk; rfl }
      varUnitary := fun _ _ ↦ 1
      observable := Xmat
      observable_isHermitian := hX }
  have hS_Denc : S.SplitsGrid (arch.strategy.toSymmetricFreqGrid (by omega)) := by
    rw [S.splitsGrid_iff, hDenc_grid, ← S.splitsGrid_iff]
    exact hS
  have hRKHS : ∀ θ : Unit,
      have : Fact (TauCeti.positiveDefiniteKernelOperator
          (pqcKernel S (weightMatrix (A.inducedWeight S hS)))).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator
          (pqcKernel_posSemidef S
            (weightMatrix_posDef (A.inducedWeight_isWeighting S hS hAsym.eval_ne_zero)).posSemidef)⟩
      ∃ f : RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator
          (pqcKernel S (weightMatrix (A.inducedWeight S hS)))),
        ∀ x : EuclideanSpace ℝ (Fin 2), f x = pqcModel arch (by omega) θ x := fun θ ↦
    pqcModel_mem_rkhs arch (by omega) S hS_Denc
      (weightMatrix_posDef (A.inducedWeight_isWeighting S hS hAsym.eval_ne_zero)) θ
  obtain ⟨c, hc_eval, hc_size⟩ := exists_kernel_arithCircuit (by omega) S hS hAsym
  refine ⟨G, S, hS, A, hAsym, arch, hGcard, hAbond, hAnonconst, hDenc_grid, hRKHS,
    ⟨c, hc_eval, hc_size⟩, fun x x' ↦ reweightedKernel_eq_etkEval (by omega) S hS hAsym x x'⟩

end Papers.arxiv_2503_23931

end
