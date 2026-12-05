module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Wiesner, Jens Eisert, Anna Pappa,
   "Unifying communication paradigms in measurement-based delegated quantum computing",
   arXiv:2506.21988, https://arxiv.org/abs/2506.21988, DOI: https://doi.org/10.1145/3800578.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21988.SingleQubit
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Tensor Operators, Graph States, Stabilizers, and Break Operations

This module builds multi-qubit tensor products (`tensorOp`), the graph-state entangling circuit
`ℰ_G` (`czGraphUnitary`), graph states `|G⟩` (`graphState`), canonical stabilizer generators
`g_j` (`graphStabilizerGen`), the even-`Y` parity theorem for graph-state stabilizers, and the
dummy-measurement break operation (`czGraphUnitary_break_isolated`) for `arXiv:2506.21988`.
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Multi-qubit tensor product operators -/

section CzEdge

variable {V : Type*}

/-- Phase factor `(-1)^{x_u x_v}` of a single `CZ` gate on an unordered edge `e = {u, v}`. -/
def czEdgePhase (e : Sym2 V) (x : V → Bool) : ℂ :=
  Sym2.lift ⟨fun u v => if x u && x v then -1 else 1,
    fun u v => by simp [Bool.and_comm]⟩ e

@[simp] theorem czEdgePhase_mk (u v : V) (x : V → Bool) :
    czEdgePhase s(u, v) x = if x u && x v then -1 else 1 := by
  rfl

theorem czEdgePhase_mul_self (e : Sym2 V) (x : V → Bool) :
    czEdgePhase e x * czEdgePhase e x = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [czEdgePhase_mk]
    cases x u <;> cases x v <;> simp

theorem czEdgePhase_conj (e : Sym2 V) (x : V → Bool) :
    star (czEdgePhase e x) = czEdgePhase e x := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [czEdgePhase_mk]
    cases x u <;> cases x v <;> simp

end CzEdge

section MultiQubit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multi-qubit tensor product `⨂_{v ∈ V} A v` on `Matrix (V → Bool) (V → Bool) ℂ`. -/
def tensorOp (A : V → Matrix Bool Bool ℂ) : Matrix (V → Bool) (V → Bool) ℂ :=
  fun x y => ∏ v : V, A v (x v) (y v)

omit [DecidableEq V] in
@[simp] theorem tensorOp_apply (A : V → Matrix Bool Bool ℂ) (x y : V → Bool) :
    tensorOp A x y = ∏ v : V, A v (x v) (y v) := by
  rfl

omit [DecidableEq V] in
theorem tensorOp_one :
    tensorOp (fun _ : V => (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext x y
  simp only [tensorOp_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

theorem tensorOp_mul (A B : V → Matrix Bool Bool ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun v => A v * B v) := by
  ext x y
  simp only [Matrix.mul_apply, tensorOp_apply]
  trans ∑ z : V → Bool, ∏ v : V, A v (x v) (z v) * B v (z v) (y v)
  · exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  · exact (Fintype.prod_sum (fun v (b : Bool) => A v (x v) b * B v b (y v))).symm

omit [DecidableEq V] in
theorem tensorOp_conjTranspose (A : V → Matrix Bool Bool ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun v => (A v)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, tensorOp_apply, Complex.star_def, map_prod]

omit [DecidableEq V] in
theorem tensorOp_transpose (A : V → Matrix Bool Bool ℂ) :
    (tensorOp A)ᵀ = tensorOp (fun v => (A v)ᵀ) := by
  ext x y
  simp only [transpose_apply, tensorOp_apply]

theorem tensorOp_trace (A : V → Matrix Bool Bool ℂ) :
    (tensorOp A).trace = ∏ v : V, (A v).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorOp_apply]
  exact (Fintype.prod_sum (fun v (b : Bool) => A v b b)).symm

omit [DecidableEq V] in
theorem tensorOp_isHermitian {A : V → Matrix Bool Bool ℂ}
    (hA : ∀ v, (A v).IsHermitian) : (tensorOp A).IsHermitian := by
  rw [Matrix.IsHermitian, tensorOp_conjTranspose]
  congr 1
  ext v b c
  exact congr_fun (congr_fun (hA v).eq b) c

theorem tensorOp_mem_unitaryGroup {A : V → Matrix Bool Bool ℂ}
    (hA : ∀ v, A v ∈ unitaryGroup Bool ℂ) : tensorOp A ∈ unitaryGroup (V → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (tensorOp A)ᴴ * tensorOp A = 1
  rw [tensorOp_conjTranspose, tensorOp_mul, ← tensorOp_one]
  congr 1
  ext v b c
  have hv : (A v)ᴴ * A v = 1 := (Matrix.mem_unitaryGroup_iff').1 (hA v)
  exact congr_fun (congr_fun hv b) c

/-- Linearity of `tensorOp` at a single qubit site `v₀`. -/
theorem tensorOp_update_add (A : V → Matrix Bool Bool ℂ) (v₀ : V)
    (M₁ M₂ : Matrix Bool Bool ℂ) :
    tensorOp (Function.update A v₀ (M₁ + M₂)) =
      tensorOp (Function.update A v₀ M₁) + tensorOp (Function.update A v₀ M₂) := by
  ext x y
  simp only [Matrix.add_apply, tensorOp_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have heq (M : Matrix Bool Bool ℂ) :
      ∏ v ∈ Finset.univ.erase v₀, Function.update A v₀ M v (x v) (y v) =
        ∏ v ∈ Finset.univ.erase v₀, A v (x v) (y v) :=
    Finset.prod_congr rfl fun v hv => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  simp only [Function.update_self, Matrix.add_apply, heq, add_mul]

/-- Scalar extraction from a single qubit site `v₀` of `tensorOp`. -/
theorem tensorOp_update_smul (A : V → Matrix Bool Bool ℂ) (v₀ : V)
    (c : ℂ) (M : Matrix Bool Bool ℂ) :
    tensorOp (Function.update A v₀ (c • M)) = c • tensorOp (Function.update A v₀ M) := by
  ext x y
  simp only [Matrix.smul_apply, tensorOp_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have heq (N : Matrix Bool Bool ℂ) :
      ∏ v ∈ Finset.univ.erase v₀, Function.update A v₀ N v (x v) (y v) =
        ∏ v ∈ Finset.univ.erase v₀, A v (x v) (y v) :=
    Finset.prod_congr rfl fun v hv => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, heq, mul_assoc]

/-- Sum over site-wise choices `f : V → Bool` distributes into `tensorOp`. -/
theorem sum_tensorOp (A : V → Bool → Matrix Bool Bool ℂ) :
    ∑ r : V → Bool, tensorOp (fun v => A v (r v)) =
      tensorOp (fun v => A v false + A v true) := by
  ext x y
  simp only [Matrix.sum_apply, tensorOp_apply, Matrix.add_apply]
  have h := Fintype.prod_sum (fun v (b : Bool) => A v b (x v) (y v))
  rw [← h]
  simp only [Fintype.sum_bool, add_comm]

omit [Fintype V] [DecidableEq V] in
private theorem signVal_sum_mul_eq_prod (s : Finset V) (b x : V → Bool) :
    (signVal (∑ v ∈ s, b v * x v) : ℂ) = ∏ v ∈ s, if b v && x v then (-1 : ℂ) else 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    change (signVal false : ℂ) = 1
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hadd : signVal ((b a * x a) + ∑ v ∈ s, b v * x v) =
        signVal (b a * x a) * signVal (∑ v ∈ s, b v * x v) := signVal_xor _ _
    rw [hadd, Complex.ofReal_mul, ih]
    cases b a <;> cases x a
    · change (signVal false : ℂ) * _ = _; simp
    · change (signVal false : ℂ) * _ = _; simp
    · change (signVal false : ℂ) * _ = _; simp
    · change (signVal true : ℂ) * _ = _; simp

omit [DecidableEq V] in
/-- Bridge between `tensorOp (pauliXBit ∘ a)` and `Cslib.Quantum.pauliXPow a`. -/
theorem tensorOp_pauliXBit (a : V → Bool) :
    tensorOp (fun v => pauliXBit (a v)) = pauliXPow a := by
  ext x y
  rw [tensorOp_apply, pauliXPow_apply]
  by_cases h : y = x + a
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun v _ => ?_
    have hv : y v = (x v ^^ a v) := congr_fun h v
    cases hx : x v <;> cases ha : a v <;> simp [hv, hx, ha]
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ : ∃ v, y v ≠ (x + a) v := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have hv' : y v ≠ (x v ^^ a v) := hv
    cases hx : x v <;> cases ha : a v <;> cases hy : y v <;> simp_all

omit [DecidableEq V] in
/-- Bridge between `tensorOp (pauliZBit ∘ b)` and `Cslib.Quantum.pauliZPow b`. -/
theorem tensorOp_pauliZBit (b : V → Bool) :
    tensorOp (fun v => pauliZBit (b v)) = pauliZPow b := by
  classical
  ext x y
  rw [tensorOp_apply, pauliZPow_apply]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl, dotProduct, signVal_sum_mul_eq_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    cases b v <;> cases x v <;> simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    cases b v <;> simp [hv]

omit [DecidableEq V] in
/-- `tensorOp (fun v => zRot (θ v))` is a diagonal matrix. -/
theorem tensorOp_zRot_eq_diagonal (θ : V → ℝ) :
    tensorOp (fun v => zRot (θ v)) =
      Matrix.diagonal (fun x : V → Bool =>
        ∏ v : V, if x v then Complex.exp (Complex.I * θ v) else 1) := by
  classical
  ext x y
  rw [tensorOp_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl]
    refine Finset.prod_congr rfl fun v _ => by simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

/-! ### Graph states, `CZ` entangling unitary, stabilizers, and break operation -/

/-- Graph phase `∏_{e ∈ E(G)} (-1)^{x_u x_v}` of the `CZ` entangling circuit `ℰ_G`. -/
def czGraphPhase (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℂ :=
  ∏ e ∈ G.edgeFinset, czEdgePhase e x

omit [DecidableEq V] in
theorem czGraphPhase_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    czGraphPhase G x * czGraphPhase G x = 1 := by
  rw [czGraphPhase, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun e _ => czEdgePhase_mul_self e x

omit [DecidableEq V] in
theorem czGraphPhase_conj (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    star (czGraphPhase G x) = czGraphPhase G x := by
  rw [czGraphPhase, Complex.star_def, map_prod]
  exact Finset.prod_congr rfl fun e _ => czEdgePhase_conj e x

/-- The graph entangling unitary `ℰ_G = ∏_{{u,v} ∈ E(G)} CZ_{u,v}`. -/
def czGraphUnitary (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.diagonal (czGraphPhase G)

omit [DecidableEq V] in
theorem czGraphUnitary_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (czGraphUnitary G).IsHermitian := by
  classical
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext (czGraphPhase_conj G))

theorem czGraphUnitary_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    czGraphUnitary G * czGraphUnitary G = 1 := by
  rw [czGraphUnitary, Matrix.diagonal_mul_diagonal]
  have h : (fun x => czGraphPhase G x * czGraphPhase G x) = fun _ => 1 :=
    funext (czGraphPhase_mul_self G)
  rw [h, Matrix.diagonal_one]

theorem czGraphUnitary_mem_unitaryGroup (G : SimpleGraph V) [DecidableRel G.Adj] :
    czGraphUnitary G ∈ unitaryGroup (V → Bool) ℂ :=
  (czGraphUnitary_isHermitian G).mem_unitaryGroup_of_mul_self (czGraphUnitary_mul_self G)

/-- `ℰ_G` commutes with any diagonal operator. -/
theorem czGraphUnitary_comm_diagonal (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : (V → Bool) → ℂ) :
    czGraphUnitary G * Matrix.diagonal d = Matrix.diagonal d * czGraphUnitary G := by
  rw [czGraphUnitary, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  exact mul_comm _ _

/-- `ℰ_G` commutes with multi-qubit `Z` Pauli operators `pauliZPow b`. -/
theorem czGraphUnitary_comm_pauliZPow (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) :
    czGraphUnitary G * pauliZPow b = pauliZPow b * czGraphUnitary G := by
  have h : pauliZPow b = Matrix.diagonal (fun z => (signVal (b ⬝ᵥ z) : ℂ)) := by
    ext x y
    rw [pauliZPow_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [h]
  exact czGraphUnitary_comm_diagonal G _

/-- `ℰ_G` commutes with any tensor product of `Z^θ` phase rotations. -/
theorem czGraphUnitary_comm_tensorOp_zRot (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → ℝ) :
    czGraphUnitary G * tensorOp (fun v => zRot (θ v)) =
      tensorOp (fun v => zRot (θ v)) * czGraphUnitary G := by
  rw [tensorOp_zRot_eq_diagonal]
  exact czGraphUnitary_comm_diagonal G _

/-- The all-`|+⟩` state `|+⟩^{⊗ V}` on `V` qubits. -/
noncomputable def ketPlusAll (W : Type*) [Fintype W] : EuclideanSpace ℂ (W → Bool) :=
  WithLp.toLp 2 fun _ => (((Real.sqrt (2 ^ Fintype.card W))⁻¹ : ℝ) : ℂ)

theorem norm_ketPlusAll : ‖ketPlusAll V‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hc : ‖(((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
      ((2 ^ Fintype.card V : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
    norm_cast
  simp only [ketPlusAll, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

omit [DecidableEq V] in
theorem pureState_ketPlusAll :
    pureState (ketPlusAll V) = tensorOp (fun _ : V => ketPlusProj 0) := by
  ext x y
  simp only [pureState_apply, ketPlusAll, tensorOp_apply, ketPlusProj_apply,
    Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, ite_self, mul_one]
  have hstar : star (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) := by simp
  rw [hstar, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp only [Finset.prod_const, Finset.card_univ, inv_pow]
  push_cast
  rfl

/-- The graph state `|G⟩ = ℰ_G |+⟩^{⊗ V}`. -/
noncomputable def graphState (G : SimpleGraph V) [DecidableRel G.Adj] :
    EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 (czGraphUnitary G *ᵥ (ketPlusAll V).ofLp)

theorem graphState_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) :
    (graphState G).ofLp x =
      czGraphPhase G x * (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) := by
  change (czGraphUnitary G *ᵥ (ketPlusAll V).ofLp) x = _
  simp [czGraphUnitary, Matrix.mulVec_diagonal, ketPlusAll]

theorem norm_graphState (G : SimpleGraph V) [DecidableRel G.Adj] : ‖graphState G‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  have hphase (x : V → Bool) : ‖czGraphPhase G x‖ = 1 := by
    rw [czGraphPhase, norm_prod]
    refine Finset.prod_eq_one fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [czEdgePhase_mk]
      cases x u <;> cases x v <;> simp
  have hc : ‖(((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
      ((2 ^ Fintype.card V : ℕ) : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
    norm_cast
  simp only [graphState_apply, norm_mul, hphase, one_mul, hc, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem pureState_graphState (G : SimpleGraph V) [DecidableRel G.Adj] :
    pureState (graphState G) =
      czGraphUnitary G * tensorOp (fun _ : V => ketPlusProj 0) * czGraphUnitary G := by
  rw [← pureState_ketPlusAll]
  ext x y
  simp only [pureState_apply, graphState_apply, czGraphUnitary, Matrix.diagonal_mul,
    Matrix.mul_diagonal, star_mul', czGraphPhase_conj, ketPlusAll]
  ring

/-- Canonical stabilizer generator `g_j = X_j ⊗ ⨂_{i ∈ N_G(j)} Z_i` (`main.tex:366`). -/
@[expose] noncomputable def graphStabilizerGen (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  tensorOp fun v => if v = j then pauliX else if G.Adj j v then pauliZ else 1

/-- Indicator bitstring of the neighborhood `N_G(j)`. -/
def neighborVec (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) : V → Bool :=
  fun v => decide (G.Adj j v)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem neighborVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (j v : V) :
    neighborVec G j v = decide (G.Adj j v) := by
  rfl

theorem graphStabilizerGen_eq_pauliString (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    graphStabilizerGen G j = pauliString (Pi.single j true) (neighborVec G j) := by
  rw [graphStabilizerGen, pauliString, ← tensorOp_pauliXBit, ← tensorOp_pauliZBit, tensorOp_mul]
  congr 1
  ext v b c
  by_cases hv : v = j
  · subst hv
    simp [neighborVec]
  · simp only [hv, ↓reduceIte, Pi.single_eq_of_ne hv, neighborVec]
    have h0 : pauliXBit (0 : Bool) = 1 := pauliXBit_false
    rw [h0, Matrix.one_mul]
    by_cases hadj : G.Adj j v <;> simp [hadj]

/-- Flipping bit `j` changes `czGraphPhase G x` by `(-1)^{N_G(j) · x}`. -/
theorem czGraphPhase_flip (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) (x : V → Bool) :
    czGraphPhase G (x + Pi.single j true) =
      czGraphPhase G x * (signVal (neighborVec G j ⬝ᵥ x) : ℂ) := by
  have hratio : czGraphPhase G (x + Pi.single j true) * czGraphPhase G x =
      ∏ e ∈ G.edgeFinset, (czEdgePhase e (x + Pi.single j true) * czEdgePhase e x) := by
    rw [czGraphPhase, czGraphPhase, ← Finset.prod_mul_distrib]
  have hnotmem (e : Sym2 V) (hje : j ∉ e) :
      czEdgePhase e (x + Pi.single j true) * czEdgePhase e x = 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ≠ j := fun h => hje (h ▸ Sym2.mem_mk_left u v)
      have hv : v ≠ j := fun h => hje (h ▸ Sym2.mem_mk_right u v)
      rw [czEdgePhase_mk, czEdgePhase_mk, Pi.add_apply, Pi.add_apply,
        Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hv]
      change (if (x u ^^ false) && (x v ^^ false) then (-1 : ℂ) else 1) *
        (if x u && x v then -1 else 1) = 1
      cases x u <;> cases x v <;> simp
  have hmem (v : V) (hvj : v ≠ j) :
      czEdgePhase s(j, v) (x + Pi.single j true) * czEdgePhase s(j, v) x =
        if x v then (-1 : ℂ) else 1 := by
    rw [czEdgePhase_mk, czEdgePhase_mk, Pi.add_apply, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hvj]
    change (if (x j ^^ true) && (x v ^^ false) then (-1 : ℂ) else 1) *
      (if x j && x v then -1 else 1) = if x v then -1 else 1
    cases x j <;> cases x v <;> simp
  have hprod_eq :
      ∏ e ∈ G.edgeFinset, (czEdgePhase e (x + Pi.single j true) * czEdgePhase e x) =
        ∏ v ∈ G.neighborFinset j, if x v then (-1 : ℂ) else 1 := by
    rw [← Finset.prod_filter_of_ne fun e _ hne => by
      by_contra hje
      exact hne (hnotmem e hje)]
    symm
    refine Finset.prod_bij (fun v _ => s(j, v)) ?_ ?_ ?_ ?_
    · intro v hv
      have hadj : G.Adj j v := (G.mem_neighborFinset j v).mp hv
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, Sym2.mem_mk_left j v⟩
    · intro v₁ _ v₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, h2⟩
      · rfl
      · exact h2
    · intro e he
      obtain ⟨heG, hje⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
        rcases Sym2.mem_iff.mp hje with h1 | h2
        · subst h1
          exact ⟨v, (G.mem_neighborFinset j v).mpr hadj, rfl⟩
        · subst h2
          exact ⟨u, (G.mem_neighborFinset j u).mpr hadj.symm, Sym2.eq_swap⟩
    · intro v hv
      have hadj : G.Adj j v := (G.mem_neighborFinset j v).mp hv
      exact (hmem v (G.ne_of_adj hadj).symm).symm
  have hsign : (signVal (neighborVec G j ⬝ᵥ x) : ℂ) =
      ∏ v ∈ G.neighborFinset j, if x v then (-1 : ℂ) else 1 := by
    rw [dotProduct, signVal_sum_mul_eq_prod]
    rw [← Finset.prod_filter_of_ne (p := fun v => G.Adj j v) fun v _ hne => by
      by_contra hna
      apply hne
      simp [neighborVec, hna]]
    refine Finset.prod_congr ?_ fun v hv => ?_
    · ext v; simp [SimpleGraph.mem_neighborFinset]
    · have hadj : G.Adj j v := (G.mem_neighborFinset j v).mp hv
      simp [neighborVec, hadj]
  have hmul : czGraphPhase G (x + Pi.single j true) * czGraphPhase G x =
      (signVal (neighborVec G j ⬝ᵥ x) : ℂ) := by
    rw [hratio, hprod_eq, hsign]
  calc czGraphPhase G (x + Pi.single j true)
      = czGraphPhase G (x + Pi.single j true) * (czGraphPhase G x * czGraphPhase G x) := by
        rw [czGraphPhase_mul_self, mul_one]
    _ = (czGraphPhase G (x + Pi.single j true) * czGraphPhase G x) * czGraphPhase G x := by ring
    _ = (signVal (neighborVec G j ⬝ᵥ x) : ℂ) * czGraphPhase G x := by rw [hmul]
    _ = czGraphPhase G x * (signVal (neighborVec G j ⬝ᵥ x) : ℂ) := mul_comm _ _

/-- Conjugating `X_j` by `ℰ_G` gives the stabilizer generator `g_j`:
`ℰ_G X_j ℰ_G = g_j`. -/
theorem czGraphUnitary_conj_pauliX_single (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    czGraphUnitary G * pauliXPow (Pi.single j true) * czGraphUnitary G =
      graphStabilizerGen G j := by
  rw [graphStabilizerGen_eq_pauliString]
  ext x y
  simp only [czGraphUnitary, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXPow_apply,
    pauliString_apply]
  split_ifs with h
  · subst h
    have hdot : neighborVec G j ⬝ᵥ (x + Pi.single j true) = neighborVec G j ⬝ᵥ x := by
      rw [dotProduct_add]
      have hself : neighborVec G j ⬝ᵥ Pi.single j true = false := by
        rw [dotProduct, Finset.sum_eq_single j
          (fun v _ hv => by simp [Pi.single_eq_of_ne hv])
          (by simp)]
        simp [neighborVec]
        rfl
      rw [hself]
      exact add_zero _
    rw [hdot, czGraphPhase_flip, mul_one, ← mul_assoc, czGraphPhase_mul_self, one_mul]
  · simp

/-- Every canonical generator `g_j` stabilizes the graph state `|G⟩`: `g_j |G⟩ = |G⟩`. -/
theorem graphStabilizerGen_mulVec_graphState (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    graphStabilizerGen G j *ᵥ (graphState G).ofLp = (graphState G).ofLp := by
  rw [← czGraphUnitary_conj_pauliX_single]
  change (czGraphUnitary G * pauliXPow (Pi.single j true) * czGraphUnitary G) *ᵥ
      (czGraphUnitary G *ᵥ (ketPlusAll V).ofLp) = czGraphUnitary G *ᵥ (ketPlusAll V).ofLp
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, czGraphUnitary_mul_self, Matrix.mul_one]
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext x
  simp only [mulVec, dotProduct, pauliXPow_apply, ketPlusAll]
  rw [Finset.sum_eq_single (x + Pi.single j true)
    (fun z _ hz => by simp [hz])
    (by simp)]
  simp

/-- Any Pauli-tensor stabilizer `⨂_{n ∈ V} σ_n` of a graph state `|G⟩` has an even number of `Y`
factors (`main.tex:786`). Proved directly via complex conjugation of `|G⟩`. -/
theorem even_card_pauliY_of_stabilizer (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → SinglePauli)
    (hstab : tensorOp (fun v => singlePauliMat (σ v)) *ᵥ (graphState G).ofLp =
      (graphState G).ofLp) :
    Even (Finset.univ.filter fun v => σ v = .Y).card := by
  have hconjMat (p : SinglePauli) (b c : Bool) :
      star (singlePauliMat p b c) = (if p = .Y then (-1 : ℂ) else 1) * singlePauliMat p b c := by
    cases p <;> cases b <;> cases c <;> simp
  have hconjGraph (x : V → Bool) : star ((graphState G).ofLp x) = (graphState G).ofLp x := by
    simp [graphState_apply, czGraphPhase_conj]
  have hconjApply (x : V → Bool) :
      ((-1 : ℂ) ^ (Finset.univ.filter fun v => σ v = .Y).card) * (graphState G).ofLp x =
        (graphState G).ofLp x := by
    have h1 := congrArg star (congr_fun hstab x)
    rw [hconjGraph] at h1
    have hprod : (∏ v : V, if σ v = .Y then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (Finset.univ.filter fun v => σ v = .Y).card := by
      rw [← Finset.prod_filter_of_ne (p := fun v => σ v = .Y) fun v _ hne => by
        by_contra hnv
        exact hne (by simp [hnv])]
      calc ∏ v ∈ Finset.univ.filter (fun v => σ v = .Y),
              (if σ v = .Y then (-1 : ℂ) else 1)
          = ∏ _v ∈ Finset.univ.filter (fun v => σ v = .Y), (-1 : ℂ) :=
            Finset.prod_congr rfl fun v hv => ite_eq_left (Finset.mem_filter.mp hv).2
        _ = (-1 : ℂ) ^ (Finset.univ.filter fun v => σ v = .Y).card := Finset.prod_const _
    calc ((-1 : ℂ) ^ (Finset.univ.filter fun v => σ v = .Y).card) * (graphState G).ofLp x
        = ((-1 : ℂ) ^ (Finset.univ.filter fun v => σ v = .Y).card) *
            ((tensorOp (fun v => singlePauliMat (σ v)) *ᵥ (graphState G).ofLp) x) := by
          rw [congr_fun hstab x]
      _ = star (((tensorOp (fun v => singlePauliMat (σ v)) *ᵥ (graphState G).ofLp) x)) := by
          simp only [mulVec, dotProduct, Complex.star_def, map_sum, map_mul, tensorOp_apply,
            map_prod, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hcm : (∏ v : V, (starRingEnd ℂ) (singlePauliMat (σ v) (x v) (y v))) =
              (∏ v : V, if σ v = .Y then (-1 : ℂ) else 1) *
              ∏ v : V, singlePauliMat (σ v) (x v) (y v) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun v _ => hconjMat (σ v) (x v) (y v)
          have hcg : (starRingEnd ℂ) ((graphState G).ofLp y) = (graphState G).ofLp y :=
            hconjGraph y
          rw [hcm, hcg, hprod]
          ring
      _ = (graphState G).ofLp x := h1
  have hne : (graphState G).ofLp (fun _ => false) ≠ 0 := by
    rw [graphState_apply]
    have hph : czGraphPhase G (fun _ => false) = 1 := by
      rw [czGraphPhase]
      refine Finset.prod_eq_one fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => simp
    rw [hph, one_mul]
    have hpos : (0 : ℝ) < (Real.sqrt (2 ^ Fintype.card V))⁻¹ := by positivity
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hpow : (-1 : ℂ) ^ (Finset.univ.filter fun v => σ v = .Y).card = 1 :=
    mul_right_cancel₀ hne (by simpa [one_mul] using hconjApply (fun _ => false))
  rcases Nat.even_or_odd (Finset.univ.filter fun v => σ v = .Y).card with he | ho
  · exact he
  · exfalso
    rw [Odd.neg_one_pow ho] at hpow
    norm_num at hpow

omit [Fintype V] [DecidableEq V] in
/-- Handshaking lemma version: for any subset `S ⊆ V`, the number of vertices in `S` with odd
degree in the induced subgraph `G[S]` (i.e., the `Y` positions in `∏_{j ∈ S} g_j`) is even. -/
theorem even_card_odd_induced_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (S.filter fun v => Odd (S.filter fun u => G.Adj v u).card).card := by
  classical
  let H : SimpleGraph S := G.induce (S : Set V)
  have hdeg (v : S) : H.degree v = (S.filter fun u => G.Adj v.1 u).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨u.2, (H.mem_neighborFinset v u).mp hu⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huS, hadj⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huS⟩, (H.mem_neighborFinset v ⟨u, huS⟩).mpr hadj, rfl⟩
  have hsum : Even (∑ v : S, H.degree v) := by
    rw [H.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hparity : (∑ v : S, H.degree v) % 2 =
      (Finset.univ.filter fun v : S => Odd (H.degree v)).card % 2 := by
    have haux : ∀ t : Finset S,
        (∑ v ∈ t, H.degree v) % 2 = (t.filter fun v => Odd (H.degree v)).card % 2 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases ho : Odd (H.degree a)
        · rw [ite_eq_left ho, Finset.card_insert_of_notMem (by simp [ha])]
          obtain ⟨k, hk⟩ := ho
          omega
        · rw [ite_eq_right ho]
          have he : Even (H.degree a) := Nat.not_odd_iff_even.mp ho
          obtain ⟨k, hk⟩ := he
          omega
    exact haux Finset.univ
  have hcard_eq : (S.filter fun v => Odd (S.filter fun u => G.Adj v u).card).card =
      (Finset.univ.filter fun v : S => Odd (H.degree v)).card := by
    refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg]
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · intro v hv
      refine ⟨v.1, Finset.mem_filter.mpr ⟨v.2, ?_⟩, Subtype.eta v v.2⟩
      rw [← hdeg]
      exact (Finset.mem_filter.mp hv).2
  rw [hcard_eq, Nat.even_iff, ← hparity]
  exact Nat.even_iff.mp hsum

/-! ### Break operation: dummy `Z`-measurement isolates traps -/

/-- Neighbor parity `r_{N_G(v) ∩ D} = ⨁_{d ∈ D ∩ N_G(v)} rD d` induced on vertex `v` by dummy
`Z`-basis measurement outcomes `rD` on `D`. -/
def dummyNeighborParity (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (rD : V → Bool) (v : V) : Bool :=
  ∑ d ∈ D.filter (G.Adj v), rD d

omit [Fintype V] [DecidableEq V] in
theorem dummyNeighborParity_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) (rD : V → Bool) (v : V) :
    dummyNeighborParity G D rD v = ∑ d ∈ D.filter (G.Adj v), rD d := by
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem prod_sign_eq_signVal_sum (s : Finset V) (rD : V → Bool) :
    (∏ d ∈ s, if rD d then (-1 : ℂ) else 1) = (signVal (∑ d ∈ s, rD d) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    change 1 = (signVal false : ℂ)
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hadd : signVal (rD a + ∑ d ∈ s, rD d) =
        signVal (rD a) * signVal (∑ d ∈ s, rD d) := signVal_xor _ _
    rw [hadd, Complex.ofReal_mul, ← ih]
    cases rD a <;> simp

/-- **Break operation** (`main.tex:329`): on any graph `G` with dummy subset `D` and isolated
subset `T` (`Disjoint T D`, and every neighbor of every `t ∈ T` lies in `D`), conjugating a
product operator projecting `D` to `|rD d⟩⟨rD d|`, `T` to `A_t`, and leaving `V \ (T ∪ D)` as `1`
by `ℰ_G` replaces all `CZ` gates incident to `T` with local `Z^{r_{N_G(t)}}` corrections on `T`. -/
theorem czGraphUnitary_break_isolated (G : SimpleGraph V) [DecidableRel G.Adj]
    (D T : Finset V) (hTD : Disjoint T D)
    (hIso : ∀ t ∈ T, ∀ u, G.Adj t u → u ∈ D)
    (rD : V → Bool) (A : V → Matrix Bool Bool ℂ) :
    czGraphUnitary G *
        tensorOp (fun v => if v ∈ D then pauliEigProj .Z (rD v)
          else if v ∈ T then A v else 1) *
        czGraphUnitary G =
      tensorOp (fun v => if v ∈ D then pauliEigProj .Z (rD v)
        else if v ∈ T then
          pauliZBit (dummyNeighborParity G D rD v) * A v *
            pauliZBit (dummyNeighborParity G D rD v)
        else 1) := by
  ext x y
  simp only [czGraphUnitary, Matrix.diagonal_mul, Matrix.mul_diagonal, tensorOp_apply]
  by_cases hfix : (∀ v ∈ D, x v = rD v ∧ y v = rD v) ∧ (∀ v, v ∉ D → v ∉ T → x v = y v)
  · obtain ⟨hD, hC⟩ := hfix
    have hdiff : czGraphPhase G x * czGraphPhase G y =
        ∏ t ∈ T, (if x t != y t then (signVal (dummyNeighborParity G D rD t) : ℂ) else 1) := by
      rw [czGraphPhase, czGraphPhase, ← Finset.prod_mul_distrib]
      have hnotT (e : Sym2 V) (h : ¬ ∃ t ∈ T, t ∈ e) :
          czEdgePhase e x * czEdgePhase e y = 1 := by
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∉ T := fun huT => h ⟨u, huT, Sym2.mem_mk_left u v⟩
          have hv : v ∉ T := fun hvT => h ⟨v, hvT, Sym2.mem_mk_right u v⟩
          have hxu : x u = y u := by
            by_cases huD : u ∈ D
            · rw [(hD u huD).1, (hD u huD).2]
            · exact hC u huD hu
          have hxv : x v = y v := by
            by_cases hvD : v ∈ D
            · rw [(hD v hvD).1, (hD v hvD).2]
            · exact hC v hvD hv
          rw [czEdgePhase_mk, czEdgePhase_mk, hxu, hxv]
          cases y u <;> cases y v <;> simp
      rw [← Finset.prod_filter_of_ne (p := fun e => ∃ t ∈ T, t ∈ e) fun e _ hne => by
        by_contra hno
        exact hne (hnotT e hno)]
      have hTedges :
          G.edgeFinset.filter (fun e => ∃ t ∈ T, t ∈ e) =
            T.biUnion (fun t => (D.filter (G.Adj t)).image fun d => s(t, d)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨heG, t, htT, hte⟩
          induction e using Sym2.ind with
          | _ u v =>
            rcases Sym2.mem_iff.mp hte with h1 | h2
            · subst h1
              exact ⟨t, htT, v, ⟨hIso t htT v heG, heG⟩, rfl⟩
            · subst h2
              exact ⟨t, htT, u, ⟨hIso t htT u heG.symm, heG.symm⟩, Sym2.eq_swap⟩
        · rintro ⟨t, htT, d, hd, rfl⟩
          exact ⟨hd.2, t, htT, Sym2.mem_mk_left t d⟩
      rw [hTedges, Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun t htT => ?_
        rw [Finset.prod_image]
        · have hterm (d : V) (hd : d ∈ D.filter (G.Adj t)) :
              czEdgePhase s(t, d) x * czEdgePhase s(t, d) y =
                if x t != y t then (if rD d then (-1 : ℂ) else 1) else 1 := by
            have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
            rw [czEdgePhase_mk, czEdgePhase_mk, (hD d hdD).1, (hD d hdD).2]
            cases x t <;> cases y t <;> cases rD d <;> simp
          rw [Finset.prod_congr rfl hterm]
          by_cases hxy : (x t != y t) = true
          · simp only [hxy, ↓reduceIte, dummyNeighborParity, prod_sign_eq_signVal_sum]
          · simp [hxy]
        · intro d₁ _ d₂ _ h
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h1, h2⟩
          · rfl
          · exact h2.trans h1
      · intro t₁ ht₁ t₂ ht₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp he₂
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne h1.symm
        · have ht₁D : t₁ ∈ D := h2 ▸ (Finset.mem_filter.mp hd₂).1
          exact Finset.disjoint_left.mp hTD ht₁ ht₁D
    have hmul_rhs :
        (∏ v : V, (if v ∈ D then pauliEigProj .Z (rD v)
          else if v ∈ T then
            pauliZBit (dummyNeighborParity G D rD v) * A v *
              pauliZBit (dummyNeighborParity G D rD v)
          else 1) (x v) (y v)) =
        (∏ t ∈ T, (if x t != y t then (signVal (dummyNeighborParity G D rD t) : ℂ) else 1)) *
        (∏ v : V, (if v ∈ D then pauliEigProj .Z (rD v)
          else if v ∈ T then A v else 1) (x v) (y v)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ T)]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ T)
        (fun v => (if v ∈ D then pauliEigProj .Z (rD v) else if v ∈ T then A v else 1) (x v) (y v))]
      have hTfilter : Finset.univ.filter (fun v => v ∈ T) = T := by ext v; simp
      rw [hTfilter, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun t htT => ?_
        have htD : t ∉ D := Finset.disjoint_left.mp hTD htT
        simp only [htD, ↓reduceIte, htT]
        cases dummyNeighborParity G D rD t <;> cases x t <;> cases y t <;>
          simp [Matrix.mul_apply]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hvT : v ∉ T := (Finset.mem_filter.mp hv).2
        simp [hvT]
    rw [hmul_rhs, ← hdiff]
    ring
  · have hzero :
        (∏ v : V, (if v ∈ D then pauliEigProj .Z (rD v)
          else if v ∈ T then A v else 1) (x v) (y v)) = 0 ∧
        (∏ v : V, (if v ∈ D then pauliEigProj .Z (rD v)
          else if v ∈ T then
            pauliZBit (dummyNeighborParity G D rD v) * A v *
              pauliZBit (dummyNeighborParity G D rD v)
          else 1) (x v) (y v)) = 0 := by
      push Not at hfix
      by_cases hD : ∀ v ∈ D, x v = rD v ∧ y v = rD v
      · obtain ⟨v, hvD, hvT, hxy⟩ := hfix hD
        constructor <;>
          exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvD, hvT, hxy])
      · push Not at hD
        obtain ⟨v, hvD, hxy⟩ := hD
        have hz : pauliEigProj .Z (rD v) (x v) (y v) = 0 := by
          simp only [pauliEigProj_Z, pureState_apply, ket_apply]
          by_cases hx : x v = rD v
          · have hy : y v ≠ rD v := hxy hx
            simp [hy]
          · simp [hx]
        constructor <;>
          exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvD, hz])
    rw [hzero.1, hzero.2]
    ring

end MultiQubit

end Papers.arxiv_2506_21988
