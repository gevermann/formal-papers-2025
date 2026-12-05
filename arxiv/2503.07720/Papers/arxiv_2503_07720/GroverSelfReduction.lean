module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Drapeau, Shreya Banerjee, Stefanos
   Kourtis, "Counting with the quantum alternating operator ansatz", arXiv:2503.07720,
   https://arxiv.org/abs/2503.07720, DOI: https://doi.org/10.1088/2058-9565/ae57d6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2503_07720.QAOA
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Circuit Self-Reduction and the Grover Limit of GM-QAOA

Formalization of Section 4 (`sec:vqcount`, `main.tex` L180–204 and Fig. 2,
`fig:qaoa-self-reduction`) of *Counting with the quantum alternating operator ansatz*
(`arXiv:2503.07720`).

## Main definitions

* `Papers.arxiv_2503_07720.embedFixedBit`: embeds an `n`-qubit state `|ψ⟩` into `(n + 1)`
  qubits as `|c⟩ ⊗ |ψ⟩` (replacing the initial Hadamard on qubit `0` with `X^c`).
* `Papers.arxiv_2503_07720.liftMixerToTail`: lifts an `n`-qubit mixer `U` to `I ⊗ U` on
  `(n + 1)` qubits (removing mixer gates acting on the fixed qubit `0`).
* `Papers.arxiv_2503_07720.restrictSolutions`: solution set `G_c = {y | (c, y) ∈ G}` of the
  self-reduced subproblem.
* `Papers.arxiv_2503_07720.twoLevelHamiltonian`: two-level ground-state oracle Hamiltonian
  collapsing all excited levels to `1` and ground states to `0` (`main.tex`, L184).

## Main results

* `Papers.arxiv_2503_07720.selfReduced_qaoaState_eq`: for any diagonal `H` and any reduced
  mixer family, the self-reduced `(n + 1)`-qubit QAOA circuit (Fig. 2(b)) remains in the
  `|c⟩`-subspace and computes `|c⟩ ⊗ |ψ^{red}(β⃗, γ⃗)⟩`.
* `Papers.arxiv_2503_07720.successRate_selfReduced_qaoaState`: the self-reduced `(n + 1)`-qubit
  circuit achieves the exact same success rate on `G` as the `n`-qubit circuit on `G_c`.
* `Papers.arxiv_2503_07720.gmQaoa_groverLimit_amplitudes` and `successRate_gmQaoa_groverLimit`:
  at `β_i = γ_i = π` with the two-level Hamiltonian, depth-`p` GM-QAOA reproduces Grover's
  algorithm with success rate `sin²((2p + 1) θ)` where `θ = Cslib.Quantum.searchAngle (2^n) |G|`.
* `Papers.arxiv_2503_07720.solutionRatio_le_of_majority_branch`: picking a branch with
  probability `≥ 1/2` never decreases the solution density `|G| / 2^n`.
* `Papers.arxiv_2503_07720.groverLimit_successRate_mono_prePeak`: in the pre-peak shallow
  regime `(2p + 1) θ_{red} ≤ π / 2`, the self-reduced GM-QAOA circuit at `β_i = γ_i = π` has
  equal or greater success rate than the original circuit.
* `Papers.arxiv_2503_07720.counterexample_groverLimit_successRate_overshoot`: explicit
  `p = 1` counterexamples showing that without the pre-peak density hypothesis, Grover
  overshooting can strictly decrease the success rate (from `1` to `1/2` on 2 qubits, or from
  `27/32` to `0` on 3 qubits).
-/

public section

namespace Papers.arxiv_2503_07720

open scoped ComplexInnerProductSpace
open Cslib.Quantum Finset

/-! ### Self-reduction of `(n + 1)`-qubit QAOA circuits (Fig. 2, L182–201) -/

/-- Slice an `(n + 1)`-qubit state onto the `x 0 = b` subspace. -/
noncomputable def sliceBit {n : ℕ} (b : Bool) (ψ : Qubits (n + 1)) : Qubits n :=
  WithLp.toLp 2 fun y ↦ ψ.ofLp (Fin.cons b y)

/-- Coordinate formula for `sliceBit`. -/
@[simp] theorem sliceBit_apply {n : ℕ} (b : Bool) (ψ : Qubits (n + 1)) (y : Fin n → Bool) :
    (sliceBit b ψ).ofLp y = ψ.ofLp (Fin.cons b y) := by
  rfl

/-- Embed an `n`-qubit state `|ψ⟩` into `(n + 1)` qubits as `|c⟩ ⊗ |ψ⟩` (`main.tex`, Fig. 2(b)). -/
noncomputable def embedFixedBit {n : ℕ} (c : Bool) (ψ : Qubits n) : Qubits (n + 1) :=
  WithLp.toLp 2 fun x ↦ if x 0 = c then ψ.ofLp (x ∘ Fin.succ) else 0

/-- Coordinate formula for `embedFixedBit`. -/
@[simp] theorem embedFixedBit_apply {n : ℕ} (c : Bool) (ψ : Qubits n) (x : Fin (n + 1) → Bool) :
    (embedFixedBit c ψ).ofLp x = if x 0 = c then ψ.ofLp (x ∘ Fin.succ) else 0 := by
  rfl

private theorem sum_fin_succ_bool {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ x : Fin (n + 1) → Bool, f x =
      (∑ y : Fin n → Bool, f (Fin.cons false y)) +
      (∑ y : Fin n → Bool, f (Fin.cons true y)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun x ↦ (x 0, x ∘ Fin.succ)
      left_inv := fun ⟨b, y⟩ ↦ by
        ext
        · rfl
        · simp
      right_inv := fun x ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, add_comm]

/-- `embedFixedBit` preserves state norm (`‖|c⟩ ⊗ |ψ⟩‖ = ‖|ψ⟩‖`). -/
theorem norm_embedFixedBit {n : ℕ} (c : Bool) (ψ : Qubits n) :
    ‖embedFixedBit c ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedFixedBit c ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_succ_bool]
    cases c <;> simp [Fin.cons_zero, Function.comp_def]
  nlinarith [norm_nonneg (embedFixedBit c ψ), norm_nonneg ψ]

/-- Slicing `embedFixedBit c ψ` at bit `b` recovers `ψ` when `b = c` and `0` otherwise. -/
theorem sliceBit_embedFixedBit {n : ℕ} (b c : Bool) (ψ : Qubits n) :
    sliceBit b (embedFixedBit c ψ) = if b = c then ψ else 0 := by
  ext y
  by_cases h : b = c
  · subst h; simp [Function.comp_def]
  · simp [h]

private noncomputable def liftMixerLinearMap {n : ℕ} (U : Qubits n →ₗ[ℂ] Qubits n) :
    Qubits (n + 1) →ₗ[ℂ] Qubits (n + 1) where
  toFun ψ := WithLp.toLp 2 fun x ↦ (U (sliceBit (x 0) ψ)).ofLp (x ∘ Fin.succ)
  map_add' ψ φ := by
    ext x
    have hslice : sliceBit (x 0) (ψ + φ) = sliceBit (x 0) ψ + sliceBit (x 0) φ := by
      ext y; rfl
    simp [hslice]
  map_smul' a ψ := by
    ext x
    have hslice : sliceBit (x 0) (a • ψ) = a • sliceBit (x 0) ψ := by
      ext y; rfl
    simp [hslice]

/-- Lift an `n`-qubit unitary `U` to `I ⊗ U` on `(n + 1)` qubits, removing mixer gates acting on
the fixed qubit `0` (`main.tex`, L182 & Fig. 2(b)). -/
noncomputable def liftMixerToTail {n : ℕ} (U : Qubits n ≃ₗᵢ[ℂ] Qubits n) :
    Qubits (n + 1) ≃ₗᵢ[ℂ] Qubits (n + 1) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (liftMixerLinearMap U.toLinearMap)
    (liftMixerLinearMap U.symm.toLinearMap)
    (LinearMap.ext fun ψ ↦ by
      ext x
      have hslice : sliceBit (x 0) (liftMixerLinearMap U.symm.toLinearMap ψ) =
          U.symm (sliceBit (x 0) ψ) := by
        ext y
        simp [liftMixerLinearMap, Function.comp_def]
      change (U (sliceBit (x 0) (liftMixerLinearMap U.symm.toLinearMap ψ))).ofLp (x ∘ Fin.succ) =
        ψ.ofLp x
      rw [hslice, U.apply_symm_apply]
      have hx : Fin.cons (x 0) (x ∘ Fin.succ) = x := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      simp [hx])
    (LinearMap.ext fun ψ ↦ by
      ext x
      have hslice : sliceBit (x 0) (liftMixerLinearMap U.toLinearMap ψ) =
          U (sliceBit (x 0) ψ) := by
        ext y
        simp [liftMixerLinearMap, Function.comp_def]
      change (U.symm (sliceBit (x 0) (liftMixerLinearMap U.toLinearMap ψ))).ofLp (x ∘ Fin.succ) =
        ψ.ofLp x
      rw [hslice, U.symm_apply_apply]
      have hx : Fin.cons (x 0) (x ∘ Fin.succ) = x := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      simp [hx])
  norm_map' ψ := by
    change ‖liftMixerLinearMap U.toLinearMap ψ‖ = ‖ψ‖
    have hsq : ‖liftMixerLinearMap U.toLinearMap ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_succ_bool,
        sum_fin_succ_bool]
      have hpart (b : Bool) :
          ∑ y : Fin n → Bool, ‖(liftMixerLinearMap U.toLinearMap ψ).ofLp (Fin.cons b y)‖ ^ 2 =
          ∑ y : Fin n → Bool, ‖ψ.ofLp (Fin.cons b y)‖ ^ 2 := by
        have h1 : ∑ y : Fin n → Bool,
            ‖(liftMixerLinearMap U.toLinearMap ψ).ofLp (Fin.cons b y)‖ ^ 2 =
            ‖U (sliceBit b ψ)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp [liftMixerLinearMap, Function.comp_def]
        have h2 : ∑ y : Fin n → Bool, ‖ψ.ofLp (Fin.cons b y)‖ ^ 2 = ‖sliceBit b ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          rfl
        rw [h1, h2, U.norm_map]
      rw [hpart false, hpart true]
    nlinarith [norm_nonneg (liftMixerLinearMap U.toLinearMap ψ), norm_nonneg ψ]

/-- Coordinate action of `liftMixerToTail`. -/
@[simp] theorem liftMixerToTail_apply {n : ℕ} (U : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (ψ : Qubits (n + 1)) (x : Fin (n + 1) → Bool) :
    (liftMixerToTail U ψ).ofLp x = (U (sliceBit (x 0) ψ)).ofLp (x ∘ Fin.succ) := by
  rfl

/-- Applying `I ⊗ U` to `|c⟩ ⊗ |ψ⟩` produces `|c⟩ ⊗ U|ψ⟩`. -/
theorem liftMixerToTail_embedFixedBit {n : ℕ} (U : Qubits n ≃ₗᵢ[ℂ] Qubits n)
    (c : Bool) (ψ : Qubits n) :
    liftMixerToTail U (embedFixedBit c ψ) = embedFixedBit c (U ψ) := by
  ext x
  rw [liftMixerToTail_apply, embedFixedBit_apply, sliceBit_embedFixedBit]
  by_cases h : x 0 = c
  · simp [h]
  · simp [h]

/-- Applying the full diagonal problem unitary `U_P(γ)` to `|c⟩ ⊗ |ψ⟩` restricts `H` to
`y ↦ H (Fin.cons c y)`. -/
theorem problemUnitary_embedFixedBit {n : ℕ} (H : (Fin (n + 1) → Bool) → ℝ) (γ : ℝ)
    (c : Bool) (ψ : Qubits n) :
    problemUnitary H γ (embedFixedBit c ψ) =
      embedFixedBit c (problemUnitary (fun y ↦ H (Fin.cons c y)) γ ψ) := by
  ext x
  rw [problemUnitary_apply, embedFixedBit_apply, embedFixedBit_apply]
  by_cases h : x 0 = c
  · simp only [h, ↓reduceIte, problemUnitary_apply]
    have hx : Fin.cons c (x ∘ Fin.succ) = x := by
      ext i
      refine Fin.cases ?_ ?_ i
      · exact h.symm
      · intro j; rfl
    rw [hx]
  · simp [h]

/-- **Circuit self-reduction theorem** (`main.tex`, Sec. 4, L182 & Fig. 2): fixing qubit `0` to `c`
and removing mixer gates on qubit `0` while keeping the full problem unitary `U_P(γ)` unchanged
yields the exact product state `|c⟩ ⊗ |ψ^{red}(β⃗, γ⃗)⟩` for the `n`-qubit subproblem. -/
theorem selfReduced_qaoaState_eq {n p : ℕ} (H : (Fin (n + 1) → Bool) → ℝ)
    (U_D_red : ℝ → (Qubits n ≃ₗᵢ[ℂ] Qubits n)) (c : Bool) (ψ₀ : Qubits n)
    (β γ : Fin p → ℝ) :
    qaoaState (problemUnitary H) (fun t ↦ liftMixerToTail (U_D_red t))
        (embedFixedBit c ψ₀) β γ =
      embedFixedBit c
        (qaoaState (problemUnitary (fun y ↦ H (Fin.cons c y))) U_D_red ψ₀ β γ) := by
  induction p with
  | zero =>
    simp [qaoaState_zero]
  | succ p ih =>
    simp only [qaoaState_succ, ih (β ∘ Fin.castSucc) (γ ∘ Fin.castSucc),
      problemUnitary_embedFixedBit, liftMixerToTail_embedFixedBit]

/-- Restricted solution set `G_c = {y : Fin n → Bool | Fin.cons c y ∈ G}` obtained after fixing
qubit `0` to `c`. -/
def restrictSolutions {n : ℕ} (G : Finset (Fin (n + 1) → Bool)) (c : Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun y ↦ Fin.cons c y ∈ G

/-- Membership characterization for `restrictSolutions`. -/
theorem mem_restrictSolutions_iff {n : ℕ} (G : Finset (Fin (n + 1) → Bool)) (c : Bool)
    (y : Fin n → Bool) :
    y ∈ restrictSolutions G c ↔ Fin.cons c y ∈ G := by
  simp [restrictSolutions]

/-- Self-reducibility cardinality split `|G| = |G_false| + |G_true|`. -/
theorem card_eq_add_restrictSolutions {n : ℕ} (G : Finset (Fin (n + 1) → Bool)) :
    G.card = (restrictSolutions G false).card + (restrictSolutions G true).card := by
  have hsum : (G.card : ℕ) = ∑ x : Fin (n + 1) → Bool, if x ∈ G then 1 else 0 := by
    simp
  rw [hsum, sum_fin_succ_bool]
  simp [restrictSolutions]

/-- Success rate of `|c⟩ ⊗ |ψ⟩` on `G` equals the `n`-qubit success rate of `|ψ⟩` on `G_c`. -/
theorem successRate_embedFixedBit {n : ℕ} (c : Bool) (ψ : Qubits n)
    (G : Finset (Fin (n + 1) → Bool)) :
    successRate (embedFixedBit c ψ) G = successRate ψ (restrictSolutions G c) := by
  rw [successRate_eq_measureProb, successRate_eq_measureProb, Cslib.Quantum.measureProb,
    Cslib.Quantum.measureProb]
  have h1 : ∑ x ∈ G, ‖(embedFixedBit c ψ).ofLp x‖ ^ 2 =
      ∑ x : Fin (n + 1) → Bool, if x ∈ G then ‖(embedFixedBit c ψ).ofLp x‖ ^ 2 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∑ y ∈ restrictSolutions G c, ‖ψ.ofLp y‖ ^ 2 =
      ∑ y : Fin n → Bool, if Fin.cons c y ∈ G then ‖ψ.ofLp y‖ ^ 2 else 0 := by
    rw [restrictSolutions, Finset.sum_filter]
  rw [h1, h2, sum_fin_succ_bool]
  cases c
  · have hzero : ∑ y : Fin n → Bool,
        (if Fin.cons true y ∈ G then ‖(embedFixedBit false ψ).ofLp (Fin.cons true y)‖ ^ 2 else 0) =
        0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Function.comp_def]
  · have hzero : ∑ y : Fin n → Bool,
        (if Fin.cons false y ∈ G then
          ‖(embedFixedBit true ψ).ofLp (Fin.cons false y)‖ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Function.comp_def]

/-- Self-reduced GM-QAOA state on `(n + 1)` qubits with qubit `0` fixed to `c`
(`main.tex`, L182). -/
noncomputable def selfReducedGmQaoaState {n p : ℕ} (H : (Fin (n + 1) → Bool) → ℝ)
    (c : Bool) (β γ : Fin p → ℝ) : Qubits (n + 1) :=
  qaoaState (problemUnitary H)
    (fun t ↦ liftMixerToTail (groverMixer (plusState n) (norm_plusState n) t))
    (embedFixedBit c (plusState n)) β γ

/-- Success rate of the self-reduced GM-QAOA circuit equals the `n`-qubit GM-QAOA success rate
for the restricted Hamiltonian and solution set `G_c`. -/
theorem successRate_selfReducedGmQaoaState {n p : ℕ} (H : (Fin (n + 1) → Bool) → ℝ)
    (G : Finset (Fin (n + 1) → Bool)) (c : Bool) (β γ : Fin p → ℝ) :
    successRate (selfReducedGmQaoaState H c β γ) G =
      successRate (gmQaoaState (fun y ↦ H (Fin.cons c y)) (plusState n) (norm_plusState n) β γ)
        (restrictSolutions G c) := by
  rw [selfReducedGmQaoaState, selfReduced_qaoaState_eq, successRate_embedFixedBit,
    gmQaoaState_eq_qaoaState]

/-! ### Grover limit of GM-QAOA (`β_i = γ_i = π`, `main.tex`, L184–185) -/

/-- Two-level problem Hamiltonian assigning energy `0` to ground states `x ∈ G` and energy `1` to
all excited states `x ∉ G` (`main.tex`, L184). -/
def twoLevelHamiltonian {n : ℕ} (G : Finset (Fin n → Bool)) (x : Fin n → Bool) : ℝ :=
  if x ∈ G then 0 else 1

/-- Restricting the two-level Hamiltonian for `G` to `x 0 = c` yields the two-level Hamiltonian for
`G_c`. -/
theorem twoLevelHamiltonian_cons {n : ℕ} (G : Finset (Fin (n + 1) → Bool)) (c : Bool)
    (y : Fin n → Bool) :
    twoLevelHamiltonian G (Fin.cons c y) = twoLevelHamiltonian (restrictSolutions G c) y := by
  simp [twoLevelHamiltonian, mem_restrictSolutions_iff]

/-- At `γ = π`, `problemUnitary (twoLevelHamiltonian G) π` acts as `+1` on `G` and `-1` outside
`G` (the Grover phase oracle up to global phase `-1`). -/
theorem problemUnitary_twoLevel_pi {n : ℕ} (G : Finset (Fin n → Bool))
    (ψ : Qubits n) (x : Fin n → Bool) :
    (problemUnitary (twoLevelHamiltonian G) Real.pi ψ).ofLp x =
      (if x ∈ G then (1 : ℂ) else -1) * ψ.ofLp x := by
  rw [problemUnitary_apply, twoLevelHamiltonian]
  by_cases hx : x ∈ G
  · simp [hx]
  · simp only [hx, ↓reduceIte, mul_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]

/-- At `β = π`, `groverMixer ψ₀ hψ₀ π` equals `I - 2 |ψ₀⟩⟨ψ₀|` (the negative Grover diffusion
operator). -/
theorem groverMixer_pi {n : ℕ} (ψ₀ : Qubits n) (hψ₀ : ‖ψ₀‖ = 1) (ψ : Qubits n) :
    groverMixer ψ₀ hψ₀ Real.pi ψ = ψ - (2 * ⟪ψ₀, ψ⟫) • ψ₀ := by
  rw [groverMixer_apply]
  have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    simp [Complex.ofReal_neg, neg_mul]
  rw [hexp]
  norm_num

/-- **Exact amplitudes of GM-QAOA in the Grover limit** (`main.tex`, Sec. 4, L184): with the
two-level Hamiltonian for `G` and angles `β_i = γ_i = π` (`i = 1, ..., p`), the depth-`p` GM-QAOA
state from `|+⟩^{⊗ n}` matches Grover's algorithm after `p` iterations: every solution `x ∈ G` has
amplitude `sin((2p + 1) θ) / √|G|` and every non-solution has `cos((2p + 1) θ) / √(2^n - |G|)`,
where `θ = Cslib.Quantum.searchAngle (2 ^ n) G.card`. -/
theorem gmQaoa_groverLimit_amplitudes {n : ℕ} (G : Finset (Fin n → Bool)) (p : ℕ)
    (x : Fin n → Bool) :
    (gmQaoaState (twoLevelHamiltonian G) (plusState n) (norm_plusState n)
        (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)).ofLp x =
      ((if x ∈ G then
          Real.sin ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ n) G.card) /
            Real.sqrt G.card
        else
          Real.cos ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ n) G.card) /
            Real.sqrt ((2 ^ n : ℕ) - G.card) : ℝ) : ℂ) := by
  set N : ℕ := 2 ^ n
  set M : ℕ := G.card
  set θ : ℝ := Cslib.Quantum.searchAngle N M
  have hNpos : 0 < N := by positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hMN : M ≤ N := by
    calc
      M ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ G
      _ = N := by simp [N]
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  set sN := Real.sqrt N
  set sM := Real.sqrt M
  set sU := Real.sqrt ((N : ℝ) - M)
  have hsN : 0 < sN := Real.sqrt_pos.mpr hN0
  have hsN2 : sN ^ 2 = N := Real.sq_sqrt hN0.le
  have hsM2 : sM ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
  have hsU2 : sU ^ 2 = (N : ℝ) - M := Real.sq_sqrt (by linarith)
  have hsinθ : Real.sin θ = sM / sN := by
    rw [Cslib.Quantum.sin_searchAngle hMN, Real.sqrt_div' _ hN0.le]
  have hcosθ : Real.cos θ = sU / sN := by
    have hsub : (1 : ℝ) - (M : ℝ) / N = ((N : ℝ) - M) / N := by field_simp
    rw [Cslib.Quantum.cos_searchAngle, hsub, Real.sqrt_div' _ hN0.le]
  have hM_ne : ∀ y ∈ G, sM ≠ 0 := fun y hy ↦
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, hy⟩))).ne'
  have hU_ne : ∀ y ∉ G, sU ≠ 0 := fun y hy ↦ by
    have hlt : M < N := by
      have hsub : G ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ G, fun h ↦ hy (h.symm ▸ Finset.mem_univ y)⟩
      have hcard := Finset.card_lt_card hsub
      simpa [N, M] using hcard
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (by exact_mod_cast hlt))).ne'
  induction p generalizing x with
  | zero =>
    simp only [gmQaoaState_zero, plusState_apply, Nat.cast_zero, mul_zero, zero_add, one_mul]
    by_cases hx : x ∈ G
    · have hne := hM_ne x hx
      simp only [hx, ↓reduceIte, hsinθ]
      congr 1
      rw [div_div_cancel_left₀ hne]
    · have hne := hU_ne x hx
      simp only [hx, ↓reduceIte, hcosθ]
      congr 1
      rw [div_div_cancel_left₀ hne]
  | succ p ih =>
    set ψ := gmQaoaState (twoLevelHamiltonian G) (plusState n) (norm_plusState n)
      (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)
    have hstep : gmQaoaState (twoLevelHamiltonian G) (plusState n) (norm_plusState n)
        (fun _ : Fin (p + 1) ↦ Real.pi) (fun _ : Fin (p + 1) ↦ Real.pi) =
        groverMixer (plusState n) (norm_plusState n) Real.pi
          (problemUnitary (twoLevelHamiltonian G) Real.pi ψ) := by
      simp [gmQaoaState_succ, Function.comp_def, ψ]
    set S := Real.sin ((2 * (p : ℝ) + 1) * θ)
    set C := Real.cos ((2 * (p : ℝ) + 1) * θ)
    rw [hstep, groverMixer_pi]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      plusState_apply, problemUnitary_twoLevel_pi]
    have hmul {r a : ℝ} (hr : r ^ 2 = a) (z : ℝ) : a * (z / r) = r * z := by
      rcases eq_or_ne r 0 with rfl | h
      · simp [← hr]
      · rw [← hr, sq, ← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ h]
    have hMS : (M : ℝ) * (S / sM) = sM * S := hmul hsM2 S
    have hUC : ((N : ℝ) - M) * (C / sU) = sU * C := hmul hsU2 C
    have hinner : ⟪plusState n, problemUnitary (twoLevelHamiltonian G) Real.pi ψ⟫ =
        (((sM * S - sU * C) / sN : ℝ) : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, plusState_apply,
        Complex.conj_ofReal, problemUnitary_twoLevel_pi]
      have hterm : ∀ y : Fin n → Bool,
          (if y ∈ G then (1 : ℂ) else -1) * ψ.ofLp y * ((sN⁻¹ : ℝ) : ℂ) =
            ((if y ∈ G then S / sM else -(C / sU) : ℝ) : ℂ) * ((sN⁻¹ : ℝ) : ℂ) := by
        intro y
        rw [ih y]
        by_cases hy : y ∈ G <;> simp [hy]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_mul]
      have hsum_real : ∑ y : Fin n → Bool, ((if y ∈ G then S / sM else -(C / sU) : ℝ) : ℂ) =
          (((sM * S - sU * C : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_sum]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have hcardG : (Finset.univ.filter fun y : Fin n → Bool ↦ y ∈ G).card = M := by
          simp [M]
        have hcardGc : (Finset.univ.filter fun y : Fin n → Bool ↦ y ∉ G).card = N - M := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun y ↦ y ∈ G)
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin] at hadd
          omega
        rw [hcardG, hcardGc, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hMN]
        linarith [hMS, hUC]
      rw [hsum_real, ← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hinner, ih x]
    have harg : (2 * ((p + 1 : ℕ) : ℝ) + 1) * θ = (2 * (p : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    have hrel : sN ^ 2 = sM ^ 2 + sU ^ 2 := by rw [hsN2, hsM2, hsU2]; ring
    by_cases hx : x ∈ G
    · have hsM0 := hM_ne x hx
      simp only [hx, ↓reduceIte, one_mul]
      suffices hreal :
          S / sM - 2 * ((sM * S - sU * C) / sN) * sN⁻¹ =
            Real.sin ((2 * ((p + 1 : ℕ) : ℝ) + 1) * θ) / sM by
        exact_mod_cast hreal
      rw [harg, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, hsinθ, hcosθ]
      field_simp
      change S * sN ^ 2 - sM * 2 * (S * sM - sU * C) =
        S * (2 * sU ^ 2 - sN ^ 2) + sM * 2 * sU * C
      linear_combination 2 * S * hrel
    · have hsU0 := hU_ne x hx
      simp only [hx, ↓reduceIte, neg_mul, one_mul]
      suffices hreal :
          -(C / sU) - 2 * ((sM * S - sU * C) / sN) * sN⁻¹ =
            Real.cos ((2 * ((p + 1 : ℕ) : ℝ) + 1) * θ) / sU by
        exact_mod_cast hreal
      rw [harg, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul, hsinθ, hcosθ]
      field_simp
      change -(C * sN ^ 2) - sU * 2 * (sM * S - C * sU) =
        C * (sU ^ 2 * 2 - sN ^ 2) - sU * 2 * sM * S
      ring

/-- **Grover-limit success rate formula** (`main.tex`, Sec. 4, L184): at `β_i = γ_i = π` with
the two-level Hamiltonian for `G`, the depth-`p` GM-QAOA success rate is exactly
`sin²((2p + 1) θ)` where `θ = Cslib.Quantum.searchAngle (2 ^ n) G.card`. -/
theorem successRate_gmQaoa_groverLimit {n : ℕ} (G : Finset (Fin n → Bool)) (p : ℕ) :
    successRate (gmQaoaState (twoLevelHamiltonian G) (plusState n) (norm_plusState n)
        (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)) G =
      Real.sin ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ n) G.card) ^ 2 := by
  rw [successRate_eq_measureProb, Cslib.Quantum.measureProb]
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · have hG : G = ∅ := Finset.card_eq_zero.mp h0
    subst hG
    simp [Cslib.Quantum.searchAngle_zero]
  · have hsum : ∑ x ∈ G,
        ‖(gmQaoaState (twoLevelHamiltonian G) (plusState n) (norm_plusState n)
          (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)).ofLp x‖ ^ 2 =
        ∑ _x ∈ G,
          Real.sin ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ n) G.card) ^ 2 /
            (G.card : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [gmQaoa_groverLimit_amplitudes G p x]
      simp only [hx, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg G.card)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]

/-- Exact agreement with `Cslib.Quantum.grover`: for any bijection `e : Fin (2^n) ≃ (Fin n → Bool)`,
the Grover-limit GM-QAOA success rate equals the total marked-item measurement probability of
`Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n))` after `p` iterations. -/
theorem successRate_gmQaoa_groverLimit_eq_cslib_grover {n : ℕ}
    (G : Finset (Fin n → Bool)) (e : Fin (2 ^ n) ≃ (Fin n → Bool)) (p : ℕ) :
    let x : Fin (2 ^ n) → Bool := fun i ↦ decide (e i ∈ G)
    successRate (gmQaoaState (twoLevelHamiltonian G) (plusState n) (norm_plusState n)
        (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)) G =
      Cslib.Quantum.measureProb
        (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n)) x p)
        (Finset.univ.filter fun q : Fin (2 ^ n) × Bool × Unit ↦ q.2.1 = true ∧ x q.1 = true) := by
  intro x
  have hweight : Cslib.BitString.weight x = G.card := by
    unfold Cslib.BitString.weight
    refine Finset.card_bij (fun i _ ↦ e i) ?_ ?_ ?_
    · intro i hi; simpa [x] using hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro y hy; exact ⟨e.symm y, by simp [x, hy], e.apply_symm_apply y⟩
  rw [successRate_gmQaoa_groverLimit, Cslib.Quantum.measureProb]
  have hN : 0 < 2 ^ n := by positivity
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · have hfilt : (Finset.univ.filter fun q : Fin (2 ^ n) × Bool × Unit ↦
        q.2.1 = true ∧ x q.1 = true) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨i, b, u⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, decide_eq_true_eq] at hq
      have hG : G = ∅ := Finset.card_eq_zero.mp h0
      exact absurd hq.2 (by simp [hG])
    rw [hfilt, Finset.sum_empty, h0, Cslib.Quantum.searchAngle_zero, mul_zero, Real.sin_zero,
      zero_pow two_ne_zero]
  · have hcard : (Finset.univ.filter fun q : Fin (2 ^ n) × Bool × Unit ↦
        q.2.1 = true ∧ x q.1 = true).card = G.card := by
      refine Finset.card_bij (fun q _ ↦ e q.1) ?_ ?_ ?_
      · rintro ⟨i, b, u⟩ hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, decide_eq_true_eq] at hq
        exact hq.2
      · rintro ⟨i₁, b₁, u₁⟩ h₁ ⟨i₂, b₂, u₂⟩ h₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hi : i₁ = i₂ := e.injective hEq
        subst hi
        cases u₁; cases u₂
        rw [h₁.1, h₂.1]
      · intro y hy
        exact ⟨(e.symm y, true, ()), by simp [x, hy], e.apply_symm_apply y⟩
    have hterm : ∀ q ∈ Finset.univ.filter
        (fun q : Fin (2 ^ n) × Bool × Unit ↦ q.2.1 = true ∧ x q.1 = true),
        ‖(Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n))
          (Cslib.Quantum.uniform (2 ^ n)) x p).ofLp q‖ ^ 2 =
        Real.sin ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ n) G.card) ^ 2 /
          (G.card : ℝ) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [Cslib.Quantum.run_grover_of_weight hN x p q]
      simp only [Cslib.Quantum.groverControl, hq.1, hq.2, ↓reduceIte, hweight,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg G.card)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]

/-! ### Solution-ratio monotonicity and pre-peak Grover-limit monotonicity (L184–185) -/

/-- **Majority-branch density monotonicity** (`main.tex`, Sec. 4, L184–185): choosing a branch `c`
whose solution fraction is at least `1 / 2` (equivalently `|G| ≤ 2 |G_c|`) guarantees that the
ratio of solutions to total basis states does not decrease. -/
theorem solutionRatio_le_of_majority_branch {n : ℕ}
    (G : Finset (Fin (n + 1) → Bool)) (c : Bool)
    (hmaj : G.card ≤ 2 * (restrictSolutions G c).card) :
    (G.card : ℝ) / (2 ^ (n + 1) : ℕ) ≤ ((restrictSolutions G c).card : ℝ) / (2 ^ n : ℕ) := by
  have h2n : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) h2n]
  have hmajR : (G.card : ℝ) ≤ 2 * ((restrictSolutions G c).card : ℝ) := by exact_mod_cast hmaj
  nlinarith

/-- **Pre-peak Grover-limit monotonicity** (`main.tex`, Sec. 4, L184–185, sharpened with the
pre-peak density hypothesis `(2p + 1) θ_{red} ≤ π / 2`): when the majority branch `c` satisfies
`|G| ≤ 2 |G_c|` and remains in the first quarter-period `(2p + 1) θ_{red} ≤ π / 2`, the
self-reduced GM-QAOA circuit at `β_i = γ_i = π` has equal or greater success rate than the
original circuit with the same parameters. -/
theorem groverLimit_successRate_mono_prePeak {n p : ℕ}
    (G : Finset (Fin (n + 1) → Bool)) (c : Bool)
    (hmaj : G.card ≤ 2 * (restrictSolutions G c).card)
    (hpeak : (2 * (p : ℝ) + 1) *
        Cslib.Quantum.searchAngle (2 ^ n) (restrictSolutions G c).card ≤ Real.pi / 2) :
    successRate (gmQaoaState (twoLevelHamiltonian G) (plusState (n + 1)) (norm_plusState (n + 1))
        (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)) G ≤
    successRate (selfReducedGmQaoaState (twoLevelHamiltonian G) c
        (fun _ : Fin p ↦ Real.pi) (fun _ : Fin p ↦ Real.pi)) G := by
  have hred : (fun y ↦ twoLevelHamiltonian G (Fin.cons c y)) =
      twoLevelHamiltonian (restrictSolutions G c) :=
    funext (twoLevelHamiltonian_cons G c)
  rw [successRate_selfReducedGmQaoaState, hred,
    successRate_gmQaoa_groverLimit G p,
    successRate_gmQaoa_groverLimit (restrictSolutions G c) p]
  have hratio := solutionRatio_le_of_majority_branch G c hmaj
  have hθ_le : Cslib.Quantum.searchAngle (2 ^ (n + 1)) G.card ≤
      Cslib.Quantum.searchAngle (2 ^ n) (restrictSolutions G c).card := by
    unfold Cslib.Quantum.searchAngle
    exact Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (by simpa using hratio))
  have hθ1_nonneg : 0 ≤ Cslib.Quantum.searchAngle (2 ^ (n + 1)) G.card :=
    Cslib.Quantum.searchAngle_nonneg _ _
  have hmul_pos : 0 ≤ (2 * (p : ℝ) + 1) := by positivity
  have harg_nonneg : 0 ≤ (2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ (n + 1)) G.card :=
    mul_nonneg hmul_pos hθ1_nonneg
  have harg_le : (2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ (n + 1)) G.card ≤
      (2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ n) (restrictSolutions G c).card :=
    mul_le_mul_of_nonneg_left hθ_le hmul_pos
  have hsin_nonneg :
      0 ≤ Real.sin ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ (n + 1)) G.card) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg (by linarith [Real.pi_pos])
  have hsin_le :
      Real.sin ((2 * (p : ℝ) + 1) * Cslib.Quantum.searchAngle (2 ^ (n + 1)) G.card) ≤
      Real.sin ((2 * (p : ℝ) + 1) *
        Cslib.Quantum.searchAngle (2 ^ n) (restrictSolutions G c).card) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpeak harg_le
  nlinarith

/-! ### Formalization-note counterexample (unconditional L184–185) and pre-peak witness -/

/-- **Counterexample to unconditional Grover-limit monotonicity (`main.tex`, Sec. 4, L184–185)**:
at depth `p = 1` on `n + 1 = 2` qubits with the unique solution `G = {(false, false)}`, picking
the majority branch `c = false` (`|G_false| / |G| = 1 ≥ 1/2`) increases the solution density from
`1/4` to `1/2`, yet Grover overshooting strictly reduces the success rate from `1` to `1/2`. -/
theorem counterexample_groverLimit_successRate_overshoot :
    let G : Finset (Fin 2 → Bool) := {fun _ ↦ false}
    G.card ≤ 2 * (restrictSolutions G false).card ∧
    successRate (gmQaoaState (twoLevelHamiltonian G) (plusState 2) (norm_plusState 2)
        (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi)) G = 1 ∧
    successRate (selfReducedGmQaoaState (twoLevelHamiltonian G) false
        (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi)) G = 1 / 2 := by
  let G : Finset (Fin 2 → Bool) := {fun _ ↦ false}
  have hcardG : G.card = 1 := Finset.card_singleton _
  have hred_set : restrictSolutions G false = {fun _ ↦ false} := by
    ext y
    simp only [mem_restrictSolutions_iff, Finset.mem_singleton, G]
    constructor
    · intro hy; ext i
      have := congr_fun hy (Fin.succ i)
      simpa using this
    · intro hy; subst hy; ext i
      refine Fin.cases rfl (fun _ ↦ rfl) i
  have hcardGc : (restrictSolutions G false).card = 1 := by
    rw [hred_set, Finset.card_singleton]
  have hmaj : G.card ≤ 2 * (restrictSolutions G false).card := by omega
  have hred_H : (fun y ↦ twoLevelHamiltonian G (Fin.cons false y)) =
      twoLevelHamiltonian (restrictSolutions G false) :=
    funext (twoLevelHamiltonian_cons G false)
  have hfull : successRate (gmQaoaState (twoLevelHamiltonian G) (plusState 2) (norm_plusState 2)
      (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi)) G = 1 := by
    rw [successRate_gmQaoa_groverLimit, hcardG]
    have hθ : Cslib.Quantum.searchAngle (2 ^ 2) 1 = Real.pi / 6 := by
      unfold Cslib.Quantum.searchAngle
      have hsq : Real.sqrt ((1 : ℝ) / ((2 ^ 2 : ℕ) : ℝ)) = 1 / 2 := by
        rw [show ((1 : ℝ) / ((2 ^ 2 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [Nat.cast_one, hsq, ← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hθ]
    have harg : (2 * (1 : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by ring
    rw [Nat.cast_one, harg, Real.sin_pi_div_two, one_pow]
  have hreduced : successRate (selfReducedGmQaoaState (twoLevelHamiltonian G) false
      (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi)) G = 1 / 2 := by
    rw [successRate_selfReducedGmQaoaState, hred_H, successRate_gmQaoa_groverLimit, hcardGc]
    have hθ : Cslib.Quantum.searchAngle (2 ^ 1) 1 = Real.pi / 4 := by
      unfold Cslib.Quantum.searchAngle
      have hsq : Real.sqrt ((1 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
        rw [show ((1 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) = (Real.sqrt 2 / 2) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
          Real.sqrt_sq (by positivity)]
      rw [Nat.cast_one, hsq, ← Real.sin_pi_div_four,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hθ]
    have harg : (2 * (1 : ℝ) + 1) * (Real.pi / 4) = 3 * Real.pi / 4 := by ring
    rw [Nat.cast_one, harg,
      show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hmaj, hfull, hreduced⟩

/-- Non-degenerate 4-qubit witness of `groverLimit_successRate_mono_prePeak` at depth `p = 1`:
with `|G| = 2` solutions sharing `x 0 = false` (`ρ = 2/16 = 1/8 → ρ_{red} = 2/8 = 1/4`), the
pre-peak condition `3 θ_{red} = 3 · π/6 = π/2` holds tightly and the success rate increases from
`25/32` to `1`. -/
theorem witness_groverLimit_prePeak_mono :
    let G : Finset (Fin 4 → Bool) :=
      {fun _ ↦ false, fun i ↦ decide (i = 3)}
    G.card = 2 ∧
    G.card ≤ 2 * (restrictSolutions G false).card ∧
    (2 * ((1 : ℕ) : ℝ) + 1) *
      Cslib.Quantum.searchAngle (2 ^ 3) (restrictSolutions G false).card ≤ Real.pi / 2 ∧
    successRate (gmQaoaState (twoLevelHamiltonian G) (plusState 4) (norm_plusState 4)
        (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi)) G ≤
    successRate (selfReducedGmQaoaState (twoLevelHamiltonian G) false
        (fun _ : Fin 1 ↦ Real.pi) (fun _ : Fin 1 ↦ Real.pi)) G := by
  let G : Finset (Fin 4 → Bool) :=
    {fun _ ↦ false, fun i ↦ decide (i = 3)}
  have hcardG : G.card = 2 := by decide
  have hcardGc : (restrictSolutions G false).card = 2 := by decide
  have hmaj : G.card ≤ 2 * (restrictSolutions G false).card := by omega
  have hpeak : (2 * ((1 : ℕ) : ℝ) + 1) *
      Cslib.Quantum.searchAngle (2 ^ 3) (restrictSolutions G false).card ≤ Real.pi / 2 := by
    rw [hcardGc]
    unfold Cslib.Quantum.searchAngle
    have hsq : Real.sqrt (((2 : ℕ) : ℝ) / ((2 ^ 3 : ℕ) : ℝ)) = 1 / 2 := by
      rw [show (((2 : ℕ) : ℝ) / ((2 ^ 3 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq, ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    norm_num
    linarith
  exact ⟨hcardG, hmaj, hpeak, groverLimit_successRate_mono_prePeak G false hmaj hpeak⟩

end Papers.arxiv_2503_07720
