module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnar Zinnatullin, Alexander Vasiliev,
   "Efficient Equivalent of Shallow Quantum Hashing", arXiv:2511.19292,
   https://arxiv.org/abs/2511.19292. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19292.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Quantum Hashing (`arXiv:2511.19292`, Section 3)

This module formalizes Section 3 (Single-Qubit Quantum Hashing) of Ilnar Zinnatullin and Alexander
Vasiliev, *Efficient Equivalent of Shallow Quantum Hashing* (`arXiv:2511.19292`).

## Main definitions

* `Papers.arxiv_2511_19292.tensorProductState`: tensor product `⨂_{j=0}^{n-1} |φ_j⟩` of `n`
  single-qubit states in `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2511_19292.productQubitState` and
  `Papers.arxiv_2511_19292.singleQubitRyCircuit`: the separable state
  `⨂_{j=0}^{n-1} R_y(θ_j) |0⟩` and its depth-`1` quantum circuit (`main.tex`, L153–159).
* `Papers.arxiv_2511_19292.singleQubitHash` and
  `Papers.arxiv_2511_19292.singleQubitHashCircuit`: the amplitude-form single-qubit quantum hash
  function `ψ_S : ZMod q → Qubits n` and its circuit (`main.tex`, L147–159).

## Main results

* `Papers.arxiv_2511_19292.singleQubitHashCircuit_run`: running `singleQubitHashCircuit` on
  `|0…0⟩` produces `singleQubitHash`.
* `Papers.arxiv_2511_19292.scalar_product_singleQubitHash`: **Lemma 1**
  (`lemma:scalar_product_for_single-qubit_qh`, `main.tex`, L161–166),
  `⟨ψ_S(x₁) | ψ_S(x₂)⟩ = ∏_{j=0}^{n-1} cos(π s_j (x₁ - x₂) / q)`.
* `Papers.arxiv_2511_19292.exists_collisionResistant_singleQubitHash` and
  `Papers.arxiv_2511_19292.exists_finset_collisionResistant_singleQubitHash`: **Lemma 2**
  (`main.tex`, L216–232), proving the existence of `O(log q)`-sized parameter families (for all
  `q ≥ 2`) and strict subsets `S ⊆ ZMod q` (for all sufficiently large `q`) yielding
  `ε`-collision-resistant single-qubit quantum hash functions, proved directly from the exact
  character-sum second moment `∑_{a ∈ ZMod q} cos²(π a x / q) = q / 2`.
-/

public section

namespace Papers.arxiv_2511_19292

open Matrix Finset Real Cslib.Quantum

/-! ### Tensor product states and single-qubit parallel layers -/

/-- The tensor product `⨂_{j=0}^{n-1} |φ_j⟩` of `n` single-qubit amplitude vectors
`f j : Bool → ℂ` as an `n`-qubit state in `Cslib.Quantum.Qubits n`. -/
noncomputable def tensorProductState {n : ℕ} (f : Fin n → Bool → ℂ) : Qubits n :=
  WithLp.toLp 2 fun b : Fin n → Bool => ∏ j : Fin n, f j (b j)

theorem tensorProductState_apply {n : ℕ} (f : Fin n → Bool → ℂ) (b : Fin n → Bool) :
    (tensorProductState f).ofLp b = ∏ j : Fin n, f j (b j) := by
  rfl

/-- Computational basis states are tensor products of single-qubit basis vectors. -/
theorem ket_eq_tensorProductState {n : ℕ} (x : Fin n → Bool) :
    ket x = tensorProductState (fun j b => if b = x j then 1 else 0) := by
  ext y
  rw [ket_apply, tensorProductState_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    have hex : ∃ j : Fin n, y j ≠ x j := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (ite_eq_right_of_eq_false _ _ (eq_false hj))).symm

/-- Inner product of two tensor product states factors as the product of single-qubit inner
products. -/
theorem inner_tensorProductState {n : ℕ} (f g : Fin n → Bool → ℂ) :
    inner ℂ (tensorProductState f) (tensorProductState g) =
      ∏ j : Fin n, (star (f j false) * g j false + star (f j true) * g j true) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ b : Fin n → Bool,
      (tensorProductState g).ofLp b * star ((tensorProductState f).ofLp b) =
        ∏ j : Fin n, (star (f j (b j)) * g j (b j)) := by
    intro b
    rw [mul_comm, tensorProductState_apply, tensorProductState_apply, Complex.star_def, map_prod,
      ← Finset.prod_mul_distrib]
  simp_rw [Pi.star_apply, hterm]
  rw [← Fintype.prod_sum (fun (j : Fin n) (c : Bool) => star (f j c) * g j c)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]

/-- Applying a single-qubit gate `V` on wire `k` to a tensor product state acts purely on the
`k`-th tensor factor. -/
theorem placeSingle_eval_tensorProductState {n : ℕ} (k : Fin n) (V : Gate 1)
    (f : Fin n → Bool → ℂ) :
    (placeSingle k V).eval (tensorProductState f) =
      tensorProductState (Function.update f k fun b =>
        ∑ c : Bool, (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) *
          f k c) := by
  ext y
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, tensorProductState_apply]
  let upd (c : Bool) : Fin n → Bool := Function.update y k c
  have hsum : (∑ x : Fin n → Bool,
      ((placeSingle k V).matrix : Matrix _ _ ℂ) y x * (tensorProductState f).ofLp x) =
      ∑ c : Bool,
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y k) (fun _ => c) *
          (tensorProductState f).ofLp (upd c) := by
    have hsplit : (∑ x : Fin n → Bool,
        ((placeSingle k V).matrix : Matrix _ _ ℂ) y x * (tensorProductState f).ofLp x) =
        ∑ x ∈ ({upd false, upd true} : Finset (Fin n → Bool)),
          ((placeSingle k V).matrix : Matrix _ _ ℂ) y x * (tensorProductState f).ofLp x := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      rw [placeSingle_matrix_apply]
      have hne : ¬∀ j : Fin n, j ≠ k → y j = x j := by
        intro hall
        apply hx
        have hxeq : x = upd (x k) := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [upd]
          · simp [upd, hjk, (hall j hjk).symm]
        cases hxk : x k
        · rw [hxeq, hxk]; exact Finset.mem_insert_self _ _
        · rw [hxeq, hxk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]
    rw [hsplit]
    have hne_upd : upd false ≠ upd true := by
      intro h
      have := congrFun h k
      simp [upd] at this
    rw [Finset.sum_pair hne_upd, Fintype.sum_bool, add_comm]
    have hmat (c : Bool) :
        ((placeSingle k V).matrix : Matrix _ _ ℂ) y (upd c) =
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y k) (fun _ => c) := by
      rw [placeSingle_matrix_apply]
      have hall : ∀ j : Fin n, j ≠ k → y j = upd c j := fun j hjk => by simp [upd, hjk]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      simp [upd]
    rw [hmat false, hmat true]
  rw [hsum]
  have hprod_upd (c : Bool) :
      (tensorProductState f).ofLp (upd c) =
        f k c * ∏ j ∈ Finset.univ.erase k, f j (y j) := by
    rw [tensorProductState_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [upd, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hprod_upd, ← mul_assoc, ← Finset.sum_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Evaluating a list of single-qubit gates on distinct wires `ks` updates exactly the tensor
factors at coordinates `k ∈ ks`. -/
theorem eval_map_placeSingle_tensorProductState {n : ℕ} (ks : List (Fin n)) (hnd : ks.Nodup)
    (G : Fin n → Gate 1) (f : Fin n → Bool → ℂ) :
    Circuit.eval (ks.map fun k => placeSingle k (G k)) (tensorProductState f) =
      tensorProductState (fun j b =>
        if j ∈ ks then
          ∑ c : Bool, (G j : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) *
            f j c
        else f j b) := by
  induction ks generalizing f with
  | nil =>
      simp [Circuit.eval_nil]
  | cons k rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hk_not_mem, hnd_rest⟩
      rw [List.map_cons, Circuit.eval_cons, placeSingle_eval_tensorProductState, ih hnd_rest]
      congr 1
      funext j b
      by_cases hjr : j ∈ rest
      · have hjk : j ≠ k := fun h => hk_not_mem (h ▸ hjr)
        simp [hjr, hjk]
      · by_cases hjk : j = k
        · subst hjk
          simp [hjr]
        · simp [hjr, hjk]

/-- Running a full layer of single-qubit gates `G k` on `|x⟩` produces the tensor product of
columns `G k |x_k⟩`. -/
theorem run_ofFn_placeSingle {n : ℕ} (G : Fin n → Gate 1) (x : Fin n → Bool) :
    Circuit.run (List.ofFn fun k : Fin n => placeSingle k (G k)) x =
      tensorProductState (fun k b =>
        (G k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => x k)) := by
  unfold Circuit.run
  have hmap : (List.ofFn fun k : Fin n => placeSingle k (G k)) =
      (List.finRange n).map (fun k => placeSingle k (G k)) := by
    rw [← List.ofFn_id, List.map_ofFn]
    rfl
  rw [hmap, ket_eq_tensorProductState,
    eval_map_placeSingle_tensorProductState _ (List.nodup_finRange n)]
  congr 1
  funext k b
  simp only [List.mem_finRange, ↓reduceIte, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ]

/-! ### Product `R_y` states and single-qubit quantum hashing (`main.tex`, Section 3) -/

/-- The `n`-qubit separable state `⨂_{j=0}^{n-1} R_y(θ_j) |0⟩` with amplitudes
`cos(θ_j / 2)|0⟩ + sin(θ_j / 2)|1⟩` on qubit `j` (`main.tex`, L153–159). -/
noncomputable def productQubitState {n : ℕ} (θ : Fin n → ℝ) : Qubits n :=
  tensorProductState fun j b =>
    if b then (Real.sin (θ j / 2) : ℂ) else (Real.cos (θ j / 2) : ℂ)

/-- Depth-`1` circuit applying `R_y(θ_k)` on qubit `k` for each `k : Fin n`. -/
noncomputable def singleQubitRyCircuit {n : ℕ} (θ : Fin n → ℝ) : Circuit n :=
  List.ofFn fun k : Fin n => placeSingle k (ryGate (θ k))

theorem singleQubitRyCircuit_run {n : ℕ} (θ : Fin n → ℝ) :
    Circuit.run (singleQubitRyCircuit θ) (fun _ => false) = productQubitState θ := by
  unfold singleQubitRyCircuit productQubitState
  rw [run_ofFn_placeSingle]
  congr 1
  funext k b
  rw [ryGate_apply]
  cases b <;> simp

/-- Every gate in `singleQubitRyCircuit θ` is a single-qubit `R_y` rotation. -/
theorem singleQubitRyCircuit_isOver_ry {n : ℕ} (θ : Fin n → ℝ) :
    Circuit.IsOver { p : Σ k, Gate k | ∃ φ : ℝ, p = ⟨1, ryGate φ⟩ }
      (singleQubitRyCircuit θ) := by
  intro g hg
  unfold singleQubitRyCircuit at hg
  rw [List.mem_ofFn] at hg
  obtain ⟨k, rfl⟩ := hg
  exact ⟨θ k, placeSingle_sigma k (ryGate (θ k))⟩

/-- `singleQubitRyCircuit θ` has circuit depth `1` whenever `n ≥ 1`. -/
theorem singleQubitRyCircuit_depth {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    circuitDepth (singleQubitRyCircuit θ) = 1 :=
  circuitDepth_ofFn_single hn (fun k => ryGate (θ k))

theorem norm_productQubitState {n : ℕ} (θ : Fin n → ℝ) : ‖productQubitState θ‖ = 1 := by
  rw [← singleQubitRyCircuit_run]
  exact Circuit.norm_run _ _

/-- General inner-product formula for separable `R_y`-rotation states:
`⟨⨂_j R_y(θ₁ j) |0⟩ | ⨂_j R_y(θ₂ j) |0⟩⟩ = ∏_j cos((θ₁ j - θ₂ j) / 2)`. -/
theorem inner_productQubitState {n : ℕ} (θ₁ θ₂ : Fin n → ℝ) :
    inner ℂ (productQubitState θ₁) (productQubitState θ₂) =
      ∏ j : Fin n, ((Real.cos ((θ₁ j - θ₂ j) / 2) : ℝ) : ℂ) := by
  unfold productQubitState
  rw [inner_tensorProductState]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
  have hsub : (θ₁ j - θ₂ j) / 2 = θ₁ j / 2 - θ₂ j / 2 := by ring
  rw [hsub, Real.cos_sub]
  push_cast
  ring

/-- The single-qubit amplitude-form quantum hash function `ψ_S : ZMod q → Qubits n`
(`main.tex`, L147–159):
`ψ_S(x) = ⨂_{j=0}^{n-1} (cos(π s_j x / q) |0⟩ + sin(π s_j x / q) |1⟩)`. -/
noncomputable def singleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) : Qubits n :=
  productQubitState fun j => 2 * Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)

/-- The depth-`1` quantum circuit implementing `singleQubitHash q s x` (`main.tex`, L157). -/
noncomputable def singleQubitHashCircuit (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit n :=
  singleQubitRyCircuit fun j => 2 * Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)

theorem singleQubitHashCircuit_run (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    Circuit.run (singleQubitHashCircuit q s x) (fun _ => false) = singleQubitHash q s x :=
  singleQubitRyCircuit_run _

theorem norm_singleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x : ZMod q) :
    ‖singleQubitHash q s x‖ = 1 :=
  norm_productQubitState _

/-- **Lemma 1** (`lemma:scalar_product_for_single-qubit_qh`, `main.tex`, L161–166):
for any `x₁, x₂ ∈ ZMod q`,
`⟨ψ_S(x₁) | ψ_S(x₂)⟩ = ∏_{j=0}^{n-1} cos(π s_j (x₁ - x₂) / q)`. -/
theorem scalar_product_singleQubitHash (q : ℕ) {n : ℕ} (s : Fin n → ZMod q) (x₁ x₂ : ZMod q) :
    inner ℂ (singleQubitHash q s x₁) (singleQubitHash q s x₂) =
      ∏ j : Fin n,
        ((Real.cos (Real.pi * ((s j).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ)) : ℝ) :
          ℂ) := by
  unfold singleQubitHash
  rw [inner_productQubitState]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  ring

/-- Helper: shifting a cosine argument by an integer multiple of `π` preserves `|cos ·|`. -/
private theorem abs_cos_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    |Real.cos (θ + k * Real.pi)| = |Real.cos θ| := by
  rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul]

/-- The modulus `|⟨ψ_S(x₁) | ψ_S(x₂)⟩|` depends only on the `ZMod q` difference `x₁ - x₂`. -/
theorem norm_inner_singleQubitHash {q : ℕ} [NeZero q] {n : ℕ} (s : Fin n → ZMod q)
    (x₁ x₂ : ZMod q) :
    ‖inner ℂ (singleQubitHash q s x₁) (singleQubitHash q s x₂)‖ =
      ∏ j : Fin n,
        |Real.cos (Real.pi * ((s j).val : ℝ) * (((x₁ - x₂ : ZMod q).val : ℝ)) / (q : ℝ))| := by
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [scalar_product_singleQubitHash, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hcong : ((x₁.val : ℤ) - (x₂.val : ℤ)) ≡ ((x₁ - x₂ : ZMod q).val : ℤ) [ZMOD (q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong.symm
  have hR : (x₁.val : ℝ) - (x₂.val : ℝ) = ((x₁ - x₂ : ZMod q).val : ℝ) + (k : ℝ) * (q : ℝ) := by
    have hZ : (x₁.val : ℤ) - (x₂.val : ℤ) = ((x₁ - x₂ : ZMod q).val : ℤ) + (q : ℤ) * k := by
      linarith
    have hR' : ((x₁.val : ℝ) - (x₂.val : ℝ)) =
        ((x₁ - x₂ : ZMod q).val : ℝ) + (q : ℝ) * (k : ℝ) := by
      exact_mod_cast hZ
    linarith
  have hangle :
      Real.pi * ((s j).val : ℝ) * ((x₁.val : ℝ) - (x₂.val : ℝ)) / (q : ℝ) =
        Real.pi * ((s j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ) +
          (((s j).val : ℤ) * k : ℤ) * Real.pi := by
    rw [hR]
    push_cast
    field_simp [hq]
  rw [hangle, abs_cos_add_int_mul_pi]

/-! ### Character orthogonality and Lemma 2 (`main.tex`, L216–232) -/

/-- Orthogonality of the additive character on `ZMod q`: for `x ≠ 0`,
`∑_{a ∈ ZMod q} exp(2π i a x / q) = 0`. -/
theorem sum_zmodChar_mul_eq_zero {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    ∑ a : ZMod q, zmodChar q (a * x) = 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hne_one : zmodChar q x ≠ 1 := by
    intro h1
    rw [zmodChar_eq_exp, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hrat : ((x.val : ℝ) / (q : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_right_cancel₀ h2piI
      have hlhs : ((x.val : ℝ) / (q : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          Complex.I * ((2 * Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hlhs, hk]
    have hratR : (x.val : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast hrat
    have hx_pos : (0 : ℝ) < (x.val : ℝ) := by
      have : x.val ≠ 0 := fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
    have hx_lt : (x.val : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt x)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [← hratR]; exact div_pos hx_pos hq_pos
    have hk_lt : (k : ℝ) < 1 := by rw [← hratR]; exact (div_lt_one hq_pos).mpr hx_lt
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast Int.cast_pos.mp hk_pos
    have hk2 : k < 1 := by exact_mod_cast hk_lt
    omega
  have hshift : zmodChar q x * ∑ a : ZMod q, zmodChar q (a * x) =
      ∑ a : ZMod q, zmodChar q (a * x) := by
    rw [Finset.mul_sum]
    have hstep : ∀ a : ZMod q, zmodChar q x * zmodChar q (a * x) = zmodChar q ((a + 1) * x) := by
      intro a
      rw [add_mul, one_mul, zmodChar_add, mul_comm]
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun a => zmodChar q (a * x))
  have hzero : (zmodChar q x - 1) * ∑ a : ZMod q, zmodChar q (a * x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne_one)

/-- Exact second moment over `ZMod q`: for every `x ≠ 0`,
`∑_{a ∈ ZMod q} cos²(π a x / q) = q / 2`. -/
theorem sum_cos_sq_zmod_eq {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    ∑ a : ZMod q, Real.cos (Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2 =
      (q : ℝ) / 2 := by
  have hcos_sum : ∑ a : ZMod q,
      Real.cos (2 * Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) = 0 := by
    have hre : (∑ a : ZMod q, zmodChar q (a * x)).re = 0 := by
      rw [sum_zmodChar_mul_eq_zero hx, Complex.zero_re]
    rw [Complex.re_sum] at hre
    simpa only [re_zmodChar_mul] using hre
  have hsq (a : ZMod q) :
      Real.cos (Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2 =
        1 / 2 + Real.cos (2 * Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) / 2 := by
    have h2 : 2 * (Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) =
        2 * Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ) := by ring
    rw [← h2, Real.cos_two_mul]
    ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.sum_div, hcos_sum, zero_div, add_zero]
  ring

/-- Product second moment over all parameter tuples `s : Fin n → ZMod q`. -/
private theorem sum_tuples_prod_cos_sq {q : ℕ} [NeZero q] (n : ℕ) {x : ZMod q} (hx : x ≠ 0) :
    ∑ s : Fin n → ZMod q,
      ∏ j : Fin n, Real.cos (Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2 =
      ((q : ℝ) / 2) ^ n := by
  rw [← Fintype.prod_sum
    (fun (_ : Fin n) (a : ZMod q) => Real.cos (Real.pi * (a.val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2)]
  simp_rw [sum_cos_sq_zmod_eq hx]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Probabilistic-method existence of an `ε`-resistant parameter tuple `s : Fin n → ZMod q`
whenever `(q - 1) / 2^n ≤ ε²`. -/
theorem exists_singleQubitHash_of_bound {q : ℕ} [NeZero q] (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ((q : ℝ) - 1) / (2 : ℝ) ^ n ≤ ε ^ 2) :
    ∃ s : Fin n → ZMod q, IsEpsResistant (singleQubitHash q s) ε := by
  let F : (Fin n → ZMod q) → ℝ := fun s =>
    ∑ x ∈ Finset.univ.erase (0 : ZMod q),
      ∏ j : Fin n, Real.cos (Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2
  have hsumF : ∑ s : Fin n → ZMod q, F s =
      ((q : ℝ) ^ n) * (((q : ℝ) - 1) / (2 : ℝ) ^ n) := by
    unfold F
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ Finset.univ.erase (0 : ZMod q),
        ∑ s : Fin n → ZMod q,
          ∏ j : Fin n, Real.cos (Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2 =
          ((q : ℝ) / 2) ^ n :=
      fun x hx => sum_tuples_prod_cos_sq n (Finset.ne_of_mem_erase hx)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    rw [Nat.cast_sub hq1, Nat.cast_one, div_pow]
    ring
  have hcard : ((Finset.univ : Finset (Fin n → ZMod q)).card : ℝ) = (q : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp
  have hcard_pos : (0 : ℝ) < (q : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) n
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ZMod q, F s ≤ ((q : ℝ) - 1) / (2 : ℝ) ^ n := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _s : Fin n → ZMod q, (((q : ℝ) - 1) / (2 : ℝ) ^ n) <
        ∑ s : Fin n → ZMod q, F s :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hall s
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hsumF] at hlt
    exact lt_irrefl _ hlt
  refine ⟨s, isEpsResistant_iff.mpr ⟨norm_singleQubitHash q s, fun x₁ x₂ hne => ?_⟩⟩
  rw [norm_inner_singleQubitHash]
  have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmem : x₁ - x₂ ∈ Finset.univ.erase (0 : ZMod q) :=
    Finset.mem_erase.mpr ⟨hdiff_ne, Finset.mem_univ _⟩
  have hsq_le :
      (∏ j : Fin n,
        |Real.cos (Real.pi * ((s j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ))|) ^ 2 ≤
        ε ^ 2 := by
    rw [← Finset.prod_pow]
    have heq : ∏ j : Fin n,
        |Real.cos (Real.pi * ((s j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ))| ^ 2 =
        ∏ j : Fin n,
          Real.cos (Real.pi * ((s j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ)) ^ 2 :=
      Finset.prod_congr rfl fun j _ => sq_abs _
    rw [heq]
    have hterm_le : ∏ j : Fin n,
        Real.cos (Real.pi * ((s j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ)) ^ 2 ≤
        F s :=
      Finset.single_le_sum (f := fun x : ZMod q =>
        ∏ j : Fin n, Real.cos (Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2)
        (fun x _ => Finset.prod_nonneg fun j _ => sq_nonneg _) hmem
    exact hterm_le.trans (hs.trans hbound)
  have hprod_nn : 0 ≤ ∏ j : Fin n,
      |Real.cos (Real.pi * ((s j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ))| :=
    Finset.prod_nonneg fun j _ => abs_nonneg _
  nlinarith

/-- **Lemma 2** (`main.tex`, L216–232, parameter-family form for all `q ≥ 2`):
for every collision-resistance threshold `ε > 0`, there exists a constant `C > 0` such that for
every `q ≥ 2`, there is a parameter tuple `s : Fin n → ZMod q` of size `n ≤ C · log q` whose
single-qubit quantum hash `singleQubitHash q s` is `ε`-resistant. -/
theorem exists_collisionResistant_singleQubitHash {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      ∃ (n : ℕ) (s : Fin n → ZMod q),
        (n : ℝ) ≤ C * Real.log (q : ℝ) ∧ IsEpsResistant (singleQubitHash q s) ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (2 + max 0 (Real.log (1 / ε ^ 2)) / Real.log 2) / Real.log 2
  refine ⟨C, by positivity, fun q _ hq2 => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hq2)
  let t : ℝ := Real.log ((q : ℝ) / ε ^ 2) / Real.log 2
  let n : ℕ := Nat.ceil t
  have hn_ge : t ≤ (n : ℝ) := Nat.le_ceil t
  have htwo_pow : (q : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ n := by
    have hexp : Real.exp (Real.log ((q : ℝ) / ε ^ 2)) = (q : ℝ) / ε ^ 2 :=
      Real.exp_log (div_pos hq_pos (sq_pos_of_pos hε))
    have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [← hexp, hpow]
    exact Real.exp_le_exp.mpr (by
      have hmul := (div_le_iff₀ hlog2).mp hn_ge
      linarith)
  have hbound : ((q : ℝ) - 1) / (2 : ℝ) ^ n ≤ ε ^ 2 := by
    rw [div_le_iff₀ (pow_pos two_pos n)]
    have h1 : (q : ℝ) ≤ ε ^ 2 * (2 : ℝ) ^ n := by
      have := (div_le_iff₀ (sq_pos_of_pos hε)).mp htwo_pow
      linarith
    linarith
  obtain ⟨s, hs⟩ := exists_singleQubitHash_of_bound n hε.le hbound
  refine ⟨n, s, ?_, hs⟩
  have hn_le : (n : ℝ) ≤ max 0 t + 1 := by
    by_cases ht : t ≤ 0
    · have hn0 : n = 0 := Nat.ceil_eq_zero.mpr ht
      simp [hn0, max_eq_left ht]
    · push Not at ht
      have hlt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
      rw [max_eq_right ht.le]
      linarith
  have ht_eq : t = Real.log (q : ℝ) / Real.log 2 + Real.log (1 / ε ^ 2) / Real.log 2 := by
    unfold t
    have hq_div : (q : ℝ) / ε ^ 2 = (q : ℝ) * (1 / ε ^ 2) := by ring
    rw [hq_div, Real.log_mul hq_pos.ne' (one_div_pos.mpr (sq_pos_of_pos hε)).ne', add_div]
  have ht_le : max 0 t ≤
      Real.log (q : ℝ) / Real.log 2 + max 0 (Real.log (1 / ε ^ 2)) / Real.log 2 := by
    apply max_le
    · positivity
    · rw [ht_eq]
      gcongr
      exact le_max_right _ _
  have h1_le : (1 : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogq
  have hC_expand : C * Real.log (q : ℝ) =
      2 * (Real.log (q : ℝ) / Real.log 2) +
        (max 0 (Real.log (1 / ε ^ 2)) / Real.log 2) * (Real.log (q : ℝ) / Real.log 2) := by
    unfold C
    ring
  have hmax_nn : 0 ≤ max 0 (Real.log (1 / ε ^ 2)) / Real.log 2 := by positivity
  have hprod_ge : max 0 (Real.log (1 / ε ^ 2)) / Real.log 2 ≤
      (max 0 (Real.log (1 / ε ^ 2)) / Real.log 2) * (Real.log (q : ℝ) / Real.log 2) := by
    nlinarith
  linarith

/-- Bernoulli-type lower bound on the descending factorial:
`q.descFactorial n ≥ q^n · (1 - n(n - 1) / (2q))`. -/
private theorem descFactorial_ge_mul_one_sub (q n : ℕ) (hq : 0 < q) (hn : n ≤ q) :
    (q : ℝ) ^ n * (1 - ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (q : ℝ))) ≤
      (q.descFactorial n : ℝ) := by
  induction n with
  | zero =>
      simp
  | succ k ih =>
      have hk : k ≤ q := Nat.le_of_succ_le hn
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hih := ih hk
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk]
      have hsub_nn : 0 ≤ (q : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hk
        linarith
      have hstep : ((q : ℝ) - (k : ℝ)) *
          ((q : ℝ) ^ k * (1 - ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (q : ℝ)))) ≤
          ((q : ℝ) - (k : ℝ)) * (q.descFactorial k : ℝ) :=
        mul_le_mul_of_nonneg_left hih hsub_nn
      refine le_trans ?_ hstep
      have hnonneg : 0 ≤ (q : ℝ) ^ k * ((k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (q : ℝ))) := by
        have hk_prod : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          cases k with
          | zero => simp
          | succ m =>
              push_cast
              nlinarith
        positivity
      have halg :
          ((q : ℝ) - (k : ℝ)) *
            ((q : ℝ) ^ k * (1 - ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (q : ℝ)))) -
          (q : ℝ) ^ (k + 1) * (1 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / (2 * (q : ℝ))) =
          (q : ℝ) ^ k * ((k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / (2 * (q : ℝ))) := by
        push_cast
        field_simp [hq_pos.ne']
        ring
      linarith

/-- **Lemma 2** (`main.tex`, L216–232, strict-subset `S ⊆ ZMod q` form):
for every `ε > 0`, there exist `C > 0` and `q₀ : ℕ` such that for every `q ≥ q₀`, there exists a
strict subset `S : Finset (ZMod q)` (enumerated by an injective `s : Fin n ↪ ZMod q` with
`S = Finset.univ.image s`) satisfying `|S| = n ≤ C · log q` such that `singleQubitHash q s` is
`ε`-resistant. -/
theorem exists_finset_collisionResistant_singleQubitHash {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧ ∀ (q : ℕ) [NeZero q], q₀ ≤ q →
      ∃ (n : ℕ) (s : Fin n ↪ ZMod q),
        (Finset.univ.image s).card = n ∧
        (n : ℝ) ≤ C * Real.log (q : ℝ) ∧
        IsEpsResistant (singleQubitHash q s) ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := (2 + max 0 (Real.log (2 / ε ^ 2)) / Real.log 2) / Real.log 2
  have hC_pos : 0 < C := by positivity
  -- Since `log q = o(q^(1/2))`, for sufficiently large `q` we have `(C * log q)^2 ≤ q`.
  have hlittle := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
  have hev := hlittle.bound (show (0 : ℝ) < 1 / C by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  let q₀ : ℕ := max 2 (Nat.ceil R)
  refine ⟨C, q₀, hC_pos, fun q _ hq => ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hqR : R ≤ (q : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast le_trans (le_max_right _ _) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hq2)
  let t : ℝ := Real.log (2 * (q : ℝ) / ε ^ 2) / Real.log 2
  let n : ℕ := Nat.ceil t
  have hn_ge : t ≤ (n : ℝ) := Nat.le_ceil t
  have hn_le_C : (n : ℝ) ≤ C * Real.log (q : ℝ) := by
    have hn_le : (n : ℝ) ≤ max 0 t + 1 := by
      by_cases ht : t ≤ 0
      · have hn0 : n = 0 := Nat.ceil_eq_zero.mpr ht
        simp [hn0, max_eq_left ht]
      · push Not at ht
        have hlt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
        rw [max_eq_right ht.le]
        linarith
    have ht_eq : t = Real.log (q : ℝ) / Real.log 2 + Real.log (2 / ε ^ 2) / Real.log 2 := by
      unfold t
      have harg : 2 * (q : ℝ) / ε ^ 2 = (q : ℝ) * (2 / ε ^ 2) := by ring
      rw [harg, Real.log_mul hq_pos.ne' (div_pos two_pos (sq_pos_of_pos hε)).ne', add_div]
    have ht_le : max 0 t ≤
        Real.log (q : ℝ) / Real.log 2 + max 0 (Real.log (2 / ε ^ 2)) / Real.log 2 := by
      apply max_le
      · positivity
      · rw [ht_eq]
        gcongr
        exact le_max_right _ _
    have h1_le : (1 : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogq
    have hC_expand : C * Real.log (q : ℝ) =
        2 * (Real.log (q : ℝ) / Real.log 2) +
          (max 0 (Real.log (2 / ε ^ 2)) / Real.log 2) * (Real.log (q : ℝ) / Real.log 2) := by
      unfold C
      ring
    have hmax_nn : 0 ≤ max 0 (Real.log (2 / ε ^ 2)) / Real.log 2 := by positivity
    have hprod_ge : max 0 (Real.log (2 / ε ^ 2)) / Real.log 2 ≤
        (max 0 (Real.log (2 / ε ^ 2)) / Real.log 2) * (Real.log (q : ℝ) / Real.log 2) := by
      nlinarith
    linarith
  -- Show `n^2 ≤ q`, hence `n ≤ q` and `q.descFactorial n ≥ q^n / 2`.
  have hn_sq_le : (n : ℝ) ^ 2 ≤ (q : ℝ) := by
    have hboundR := hR (q : ℝ) hqR
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := le_trans hlog2.le hlogq
    have hrpow_nn : 0 ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hboundR
    have hClog : C * Real.log (q : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : C * Real.log (q : ℝ) ≤ C * (1 / C * (q : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hboundR hC_pos.le
      have h2 : C * (1 / C * (q : ℝ) ^ ((1 : ℝ) / 2)) = (q : ℝ) ^ ((1 : ℝ) / 2) := by
        field_simp [hC_pos.ne']
      linarith
    have hn_rpow : (n : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := hn_le_C.trans hClog
    calc (n : ℝ) ^ 2 ≤ ((q : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
          gcongr
      _ = (q : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
          norm_num
  have hn_le_q : n ≤ q := by
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
          have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
    exact_mod_cast hn_le_sq.trans hn_sq_le
  have hdesc_ge : (q : ℝ) ^ n / 2 ≤ (q.descFactorial n : ℝ) := by
    have h1 := descFactorial_ge_mul_one_sub q n (by omega) hn_le_q
    have hfrac : ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (q : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hhalf : (1 : ℝ) / 2 ≤ 1 - ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (q : ℝ)) := by linarith
    calc (q : ℝ) ^ n / 2 = (q : ℝ) ^ n * (1 / 2) := by ring
      _ ≤ (q : ℝ) ^ n * (1 - ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hhalf (pow_nonneg hq_pos.le n)
      _ ≤ (q.descFactorial n : ℝ) := h1
  -- Average over all injective embeddings `Fin n ↪ ZMod q`.
  let F : (Fin n → ZMod q) → ℝ := fun s =>
    ∑ x ∈ Finset.univ.erase (0 : ZMod q),
      ∏ j : Fin n, Real.cos (Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2
  have hsum_emb_le : ∑ e : Fin n ↪ ZMod q, F e ≤
      ((q : ℝ) ^ n) * (((q : ℝ) - 1) / (2 : ℝ) ^ n) := by
    have hsum_all : ∑ s : Fin n → ZMod q, F s =
        ((q : ℝ) ^ n) * (((q : ℝ) - 1) / (2 : ℝ) ^ n) := by
      unfold F
      rw [Finset.sum_comm]
      have hinner : ∀ x ∈ Finset.univ.erase (0 : ZMod q),
          ∑ s : Fin n → ZMod q,
            ∏ j : Fin n, Real.cos (Real.pi * ((s j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2 =
            ((q : ℝ) / 2) ^ n :=
        fun x hx => sum_tuples_prod_cos_sq n (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      rw [Nat.cast_sub hq1, Nat.cast_one, div_pow]
      ring
    rw [← hsum_all]
    have hcoe_inj : Function.Injective (fun e : Fin n ↪ ZMod q => (e : Fin n → ZMod q)) :=
      fun e₁ e₂ h => DFunLike.ext' h
    rw [← Finset.sum_image (f := F) (g := fun e : Fin n ↪ ZMod q => (e : Fin n → ZMod q))
      (fun a _ b _ h => hcoe_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun s _ _ => Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun j _ => sq_nonneg _
  have hcard_emb :
      ((Finset.univ : Finset (Fin n ↪ ZMod q)).card : ℝ) = (q.descFactorial n : ℝ) := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, ZMod.card, Fintype.card_fin]
  have hemb_nonempty : (Finset.univ : Finset (Fin n ↪ ZMod q)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    have hcard_pos : 0 < Fintype.card (Fin n ↪ ZMod q) := by
      rw [Fintype.card_embedding_eq, ZMod.card, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hn_le_q
    exact Fintype.card_pos_iff.mp hcard_pos
  have htwo_pow : 2 * (q : ℝ) / ε ^ 2 ≤ (2 : ℝ) ^ n := by
    have hexp : Real.exp (Real.log (2 * (q : ℝ) / ε ^ 2)) = 2 * (q : ℝ) / ε ^ 2 :=
      Real.exp_log (div_pos (mul_pos two_pos hq_pos) (sq_pos_of_pos hε))
    have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [← hexp, hpow]
    exact Real.exp_le_exp.mpr (by
      have hmul := (div_le_iff₀ hlog2).mp hn_ge
      linarith)
  have hbound : 2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n ≤ ε ^ 2 := by
    rw [div_le_iff₀ (pow_pos two_pos n)]
    have h1 : 2 * (q : ℝ) ≤ ε ^ 2 * (2 : ℝ) ^ n := by
      have := (div_le_iff₀ (sq_pos_of_pos hε)).mp htwo_pow
      linarith
    linarith
  obtain ⟨e, he⟩ : ∃ e : Fin n ↪ ZMod q, F e ≤ 2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _e : Fin n ↪ ZMod q, (2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n) <
        ∑ e : Fin n ↪ ZMod q, F e :=
      Finset.sum_lt_sum_of_nonempty hemb_nonempty fun e _ => hall e
    rw [Finset.sum_const, nsmul_eq_mul, hcard_emb] at hlt
    have hprod_le : ((q : ℝ) ^ n) * (((q : ℝ) - 1) / (2 : ℝ) ^ n) ≤
        (q.descFactorial n : ℝ) * (2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n) := by
      have hnum_nn : 0 ≤ 2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        positivity
      calc ((q : ℝ) ^ n) * (((q : ℝ) - 1) / (2 : ℝ) ^ n)
          = ((q : ℝ) ^ n / 2) * (2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n) := by ring
        _ ≤ (q.descFactorial n : ℝ) * (2 * ((q : ℝ) - 1) / (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hdesc_ge hnum_nn
    linarith
  refine ⟨n, e, ?_, hn_le_C, isEpsResistant_iff.mpr ⟨norm_singleQubitHash q e, fun x₁ x₂ hne => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  · rw [norm_inner_singleQubitHash]
    have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmem : x₁ - x₂ ∈ Finset.univ.erase (0 : ZMod q) :=
      Finset.mem_erase.mpr ⟨hdiff_ne, Finset.mem_univ _⟩
    have hsq_le :
        (∏ j : Fin n,
          |Real.cos (Real.pi * ((e j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ))|) ^ 2 ≤
          ε ^ 2 := by
      rw [← Finset.prod_pow]
      have heq : ∏ j : Fin n,
          |Real.cos (Real.pi * ((e j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ))| ^ 2 =
          ∏ j : Fin n,
            Real.cos (Real.pi * ((e j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ)) ^ 2 :=
        Finset.prod_congr rfl fun j _ => sq_abs _
      rw [heq]
      have hterm_le : ∏ j : Fin n,
          Real.cos (Real.pi * ((e j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ)) ^ 2 ≤
          F e :=
        Finset.single_le_sum (f := fun x : ZMod q =>
          ∏ j : Fin n, Real.cos (Real.pi * ((e j).val : ℝ) * (x.val : ℝ) / (q : ℝ)) ^ 2)
          (fun x _ => Finset.prod_nonneg fun j _ => sq_nonneg _) hmem
      exact hterm_le.trans (he.trans hbound)
    have hprod_nn : 0 ≤ ∏ j : Fin n,
        |Real.cos (Real.pi * ((e j).val : ℝ) * ((x₁ - x₂ : ZMod q).val : ℝ) / (q : ℝ))| :=
      Finset.prod_nonneg fun j _ => abs_nonneg _
    nlinarith

end Papers.arxiv_2511_19292
