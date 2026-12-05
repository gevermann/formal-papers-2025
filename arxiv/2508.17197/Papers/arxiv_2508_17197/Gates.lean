module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Lvzhou Li, "Optimal Circuit
   Size for Fixed-Hamming-Weight Quantum States Preparation", arXiv:2508.17197,
   https://arxiv.org/abs/2508.17197. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Quantum Gates and `U3` Decomposition (`arXiv:2508.17197`, §2.2)

This module defines the single-qubit rotation gates `R_y(θ)`, `R_z(θ)`, and `U3(θ, φ, λ)` on
`Cslib.Quantum.Gate 1`, proves the exact factorization `U3(θ, φ, λ) = R_z(φ) R_y(θ) R_z(λ)`
(Section 2.2, Eq. (5)) and its controlled counterpart, defines the paper's gate set
`hwkGateSet` (`X`, `CNOT`, `Toffoli`, `R_y`, `R_z`, controlled-`R_y`, controlled-`R_z`),
provides placed-gate constructors and basis-state evaluation lemmas, and constructs the exact
rotation angles `splitAngles` that split a real amplitude into two arbitrary complex amplitudes.

## Main definitions

* `Papers.arxiv_2508_17197.gateRy`, `gateRz`, `gateU3`: single-qubit rotation unitaries.
* `Papers.arxiv_2508_17197.hwkGateSet`: the elementary gate set of `arXiv:2508.17197` (§1.1).
* `Papers.arxiv_2508_17197.placeX`, `placeCNOT`, `placeToffoli`, `placeRz`, `circuitU3`,
  `circuitControlledU3`: placed gates and `3`-gate decompositions of `U3` and controlled-`U3`.
* `Papers.arxiv_2508_17197.splitAngles`: rotation angles `(θ, φ, λ)` for exact complex
  amplitude splitting.

## Main results

* `Papers.arxiv_2508_17197.gateU3_eq_mul`: `U3(θ, φ, λ) = R_z(φ) R_y(θ) R_z(λ)`.
* `Papers.arxiv_2508_17197.controlled_gateU3_eq_mul`: controlled-`U3` factors into
  controlled-`R_z`, controlled-`R_y`, and controlled-`R_z`.
* `Papers.arxiv_2508_17197.splitAngles_spec`: exact complex-amplitude splitting identities for
  `U3` acting on `|1⟩`.
* `Papers.arxiv_2508_17197.source_eq9_counterexample`: counterexample witnessing the swapped
  `φ`/`λ` convention in Eq. (9) (`\label{equ:thetaphilamda}`, `main.tex:386-390`).
-/

public section

namespace Papers.arxiv_2508_17197

open Cslib.Quantum Matrix

/-! ### Unitary single-qubit rotation gates -/

private theorem sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ => true) + f (fun _ => false) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e (fun b => f (fun _ => b)) f (fun _ => rfl), Fintype.sum_bool]

private theorem fin1_fun_eq_iff (y x : Fin 1 → Bool) : (y = x) ↔ y 0 = x 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩

private theorem exp_mul_I_mul_conj (θ : ℝ) :
    Complex.exp (Complex.I * θ) * (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

/-- Single-qubit `Y`-rotation gate `R_y(θ)` (`arXiv:2508.17197`, §2.2, Eq. (6)). -/
noncomputable def gateRy (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_fun_eq_iff y x) rfl rfl]
    have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Matrix.of_apply, Matrix.star_apply, hy, hx, star_neg, Complex.star_def,
        Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs⟩

/-- Matrix entries of `gateRy θ`. -/
theorem gateRy_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRy θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -(Real.sin (θ / 2) : ℂ)
      | true, false => (Real.sin (θ / 2) : ℂ)
      | true, true => (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- Single-qubit `Z`-phase gate `R_z(θ) = diag(1, e^{i θ})` (`arXiv:2508.17197`, §2.2, Eq. (6)). -/
noncomputable def gateRz (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin1_bool, if_congr (fin1_fun_eq_iff y x) rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Matrix.of_apply, Matrix.star_apply, Complex.star_def, hy, hx, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, map_one, map_zero, exp_mul_I_mul_conj]⟩

/-- Matrix entries of `gateRz θ`. -/
theorem gateRz_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  rfl

/-- Single-qubit `U3(θ, φ, λ)` gate (`arXiv:2508.17197`, §2.2, Eq. (4)). -/
noncomputable def gateU3 (θ φ lam : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)
      | true, false => Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)
      | true, true => Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ), by
    have hmul : (Matrix.of fun y x : Fin 1 → Bool =>
        match y 0, x 0 with
        | false, false => (Real.cos (θ / 2) : ℂ)
        | false, true => -Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)
        | true, false => Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)
        | true, true => Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ)) =
        ((gateRz φ * gateRy θ * gateRz lam : Gate 1) : Matrix _ _ ℂ) := by
      ext y x
      simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateRz_apply, gateRy_apply,
        Matrix.of_apply]
      cases hy : y 0 <;> cases hx : x 0 <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul,
          add_zero, zero_add, mul_one, one_mul, mul_add, Complex.exp_add] <;> ring
    rw [hmul]
    exact (gateRz φ * gateRy θ * gateRz lam).2⟩

/-- Matrix entries of `gateU3 θ φ lam`. -/
theorem gateU3_apply (θ φ lam : ℝ) (y x : Fin 1 → Bool) :
    (gateU3 θ φ lam : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (θ / 2) : ℂ)
      | false, true => -Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)
      | true, false => Complex.exp (Complex.I * φ) * (Real.sin (θ / 2) : ℂ)
      | true, true => Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ) := by
  rfl

/-- Exact decomposition `U3(θ, φ, λ) = R_z(φ) R_y(θ) R_z(λ)` (`arXiv:2508.17197`, §2.2, Eq. (5)). -/
theorem gateU3_eq_mul (θ φ lam : ℝ) :
    gateU3 θ φ lam = gateRz φ * gateRy θ * gateRz lam := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, gateU3_apply, gateRz_apply,
    gateRy_apply]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, one_mul, mul_add, Complex.exp_add] <;> ring

private theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ z : Fin 2 → Bool, f z =
      ∑ b₀ : Bool, ∑ b₁ : Bool, f (fun i => if i = 0 then b₀ else b₁) := by
  let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  refine (Fintype.sum_equiv eqv f
    (fun p => f (fun i => if i = 0 then p.1 else p.2)) fun z => ?_).trans
    (Fintype.sum_prod_type _)
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Controlling a product of single-qubit gates equals the product of the controlled gates. -/
theorem controlled_mul (U V : Gate 1) :
    Gate.controlled (U * V) = Gate.controlled U * Gate.controlled V := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin2_bool, Gate.controlled_apply,
    Fintype.sum_bool, ↓reduceIte]
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [h10, ↓reduceIte]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul,
      add_zero, zero_add]
  · cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp
  · rw [sum_fin1_bool]

/-- Exact factorization of controlled-`U3` into controlled-`R_z`, controlled-`R_y`, and
controlled-`R_z`. -/
theorem controlled_gateU3_eq_mul (θ φ lam : ℝ) :
    Gate.controlled (gateU3 θ φ lam) =
      Gate.controlled (gateRz φ) * Gate.controlled (gateRy θ) * Gate.controlled (gateRz lam) := by
  rw [gateU3_eq_mul, controlled_mul, controlled_mul]

/-! ### Elementary gate set (`arXiv:2508.17197`, §1.1) -/

/-- The elementary gate set of `arXiv:2508.17197` (§1.1, `main.tex:164-165`): `X`, `CNOT`,
`Toffoli`, single-qubit `R_y`/`R_z`, and controlled-`R_y`/`R_z`. -/
noncomputable def hwkGateSet : Set (Σ a, Gate a) :=
  {⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩} ∪
    (Set.range fun θ : ℝ => (⟨1, gateRy θ⟩ : Σ a, Gate a)) ∪
    (Set.range fun θ : ℝ => (⟨1, gateRz θ⟩ : Σ a, Gate a)) ∪
    (Set.range fun θ : ℝ => (⟨2, Gate.controlled (gateRy θ)⟩ : Σ a, Gate a)) ∪
    (Set.range fun θ : ℝ => (⟨2, Gate.controlled (gateRz θ)⟩ : Σ a, Gate a))

/-- Every gate in `hwkGateSet` acts on at most `3` qubits. -/
theorem arity_le_three_of_mem_hwkGateSet {p : Σ a, Gate a} (hp : p ∈ hwkGateSet) :
    p.1 ≤ 3 := by
  rcases hp with ((((h | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩)
  · rcases h with rfl | rfl | rfl <;> dsimp <;> omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega

/-- Every gate in `hwkGateSet` acts on at least `1` qubit. -/
theorem one_le_arity_of_mem_hwkGateSet {p : Σ a, Gate a} (hp : p ∈ hwkGateSet) :
    1 ≤ p.1 := by
  rcases hp with ((((h | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩)
  · rcases h with rfl | rfl | rfl <;> dsimp <;> omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega

/-! ### Wire embeddings and placed gates -/

/-- Embedding a single target wire `t` into `Fin m`. -/
def wire1 {m : ℕ} (t : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ => t, fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j]⟩

@[simp] theorem wire1_apply {m : ℕ} (t : Fin m) (i : Fin 1) : wire1 t i = t := by rfl

/-- Embedding two distinct wires `(c, t)` into `Fin m`. -/
def wire2 {m : ℕ} (c t : Fin m) (hct : c ≠ t) : Fin 2 ↪ Fin m :=
  ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire2_zero {m : ℕ} (c t : Fin m) (hct : c ≠ t) : wire2 c t hct 0 = c := by rfl

@[simp] theorem wire2_one {m : ℕ} (c t : Fin m) (hct : c ≠ t) : wire2 c t hct 1 = t := by rfl

/-- Embedding three pairwise distinct wires `(c₁, c₂, t)` into `Fin m`. -/
def wire3 {m : ℕ} (c₁ c₂ t : Fin m) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Fin 3 ↪ Fin m :=
  ⟨fun i => if i = 0 then c₁ else if i = 1 then c₂ else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire3_zero {m : ℕ} (c₁ c₂ t : Fin m) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : wire3 c₁ c₂ t h₁₂ h₁t h₂t 0 = c₁ := by rfl

@[simp] theorem wire3_one {m : ℕ} (c₁ c₂ t : Fin m) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : wire3 c₁ c₂ t h₁₂ h₁t h₂t 1 = c₂ := by rfl

@[simp] theorem wire3_two {m : ℕ} (c₁ c₂ t : Fin m) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) : wire3 c₁ c₂ t h₁₂ h₁t h₂t 2 = t := by rfl

/-- Placed Pauli-`X` gate on qubit `t`. -/
noncomputable def placeX {m : ℕ} (t : Fin m) : PlacedGate m :=
  ⟨1, Gate.not, wire1 t⟩

/-- Placed `R_y(θ)` gate on qubit `t`. -/
noncomputable def placeRy {m : ℕ} (θ : ℝ) (t : Fin m) : PlacedGate m :=
  ⟨1, gateRy θ, wire1 t⟩

/-- Placed `R_z(θ)` gate on qubit `t`. -/
noncomputable def placeRz {m : ℕ} (θ : ℝ) (t : Fin m) : PlacedGate m :=
  ⟨1, gateRz θ, wire1 t⟩

/-- Placed `CNOT` gate with control `c` and target `t`. -/
noncomputable def placeCNOT {m : ℕ} (c t : Fin m) (hct : c ≠ t) : PlacedGate m :=
  ⟨2, Gate.cnot, wire2 c t hct⟩

/-- Placed `Toffoli` (`CCX`) gate with controls `c₁, c₂` and target `t`. -/
noncomputable def placeToffoli {m : ℕ} (c₁ c₂ t : Fin m)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate m :=
  ⟨3, Gate.toffoli, wire3 c₁ c₂ t h₁₂ h₁t h₂t⟩

/-- Placed controlled-`R_y(θ)` gate with control `c` and target `t`. -/
noncomputable def placeControlledRy {m : ℕ} (θ : ℝ) (c t : Fin m) (hct : c ≠ t) : PlacedGate m :=
  ⟨2, Gate.controlled (gateRy θ), wire2 c t hct⟩

/-- Placed controlled-`R_z(θ)` gate with control `c` and target `t`. -/
noncomputable def placeControlledRz {m : ℕ} (θ : ℝ) (c t : Fin m) (hct : c ≠ t) : PlacedGate m :=
  ⟨2, Gate.controlled (gateRz θ), wire2 c t hct⟩

/-- `3`-gate circuit realizing `U3(θ, φ, λ)` on qubit `t` via `R_z(λ)`, `R_y(θ)`, `R_z(φ)`. -/
noncomputable def circuitU3 {m : ℕ} (θ φ lam : ℝ) (t : Fin m) : Circuit m :=
  [placeRz lam t, placeRy θ t, placeRz φ t]

@[simp] theorem length_circuitU3 {m : ℕ} (θ φ lam : ℝ) (t : Fin m) :
    (circuitU3 θ φ lam t).length = 3 := by rfl

/-- `3`-gate circuit realizing controlled-`U3(θ, φ, λ)` with control `c` and target `t`. -/
noncomputable def circuitControlledU3 {m : ℕ} (θ φ lam : ℝ) (c t : Fin m) (hct : c ≠ t) :
    Circuit m :=
  [placeControlledRz lam c t hct, placeControlledRy θ c t hct, placeControlledRz φ c t hct]

@[simp] theorem length_circuitControlledU3 {m : ℕ} (θ φ lam : ℝ) (c t : Fin m) (hct : c ≠ t) :
    (circuitControlledU3 θ φ lam c t hct).length = 3 := by rfl

/-- `placeX` belongs to `hwkGateSet`. -/
theorem placeX_mem_hwkGateSet {m : ℕ} (t : Fin m) :
    (⟨(placeX t).arity, (placeX t).gate⟩ : Σ a, Gate a) ∈ hwkGateSet :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Set.mem_insert _ _

/-- `placeCNOT` belongs to `hwkGateSet`. -/
theorem placeCNOT_mem_hwkGateSet {m : ℕ} (c t : Fin m) (hct : c ≠ t) :
    (⟨(placeCNOT c t hct).arity, (placeCNOT c t hct).gate⟩ : Σ a, Gate a) ∈ hwkGateSet :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <| Set.mem_insert_of_mem _ <| Set.mem_insert _ _

/-- `placeToffoli` belongs to `hwkGateSet`. -/
theorem placeToffoli_mem_hwkGateSet {m : ℕ} (c₁ c₂ t : Fin m)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (⟨(placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity, (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ :
      Σ a, Gate a) ∈ hwkGateSet :=
  Or.inl <| Or.inl <| Or.inl <| Or.inl <|
    Set.mem_insert_of_mem _ <| Set.mem_insert_of_mem _ <| Set.mem_singleton _

/-- `placeRy` belongs to `hwkGateSet`. -/
theorem placeRy_mem_hwkGateSet {m : ℕ} (θ : ℝ) (t : Fin m) :
    (⟨(placeRy θ t).arity, (placeRy θ t).gate⟩ : Σ a, Gate a) ∈ hwkGateSet :=
  Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨θ, rfl⟩

/-- `placeRz` belongs to `hwkGateSet`. -/
theorem placeRz_mem_hwkGateSet {m : ℕ} (θ : ℝ) (t : Fin m) :
    (⟨(placeRz θ t).arity, (placeRz θ t).gate⟩ : Σ a, Gate a) ∈ hwkGateSet :=
  Or.inl <| Or.inl <| Or.inr ⟨θ, rfl⟩

/-- `placeControlledRy` belongs to `hwkGateSet`. -/
theorem placeControlledRy_mem_hwkGateSet {m : ℕ} (θ : ℝ) (c t : Fin m) (hct : c ≠ t) :
    (⟨(placeControlledRy θ c t hct).arity, (placeControlledRy θ c t hct).gate⟩ :
      Σ a, Gate a) ∈ hwkGateSet :=
  Or.inl <| Or.inr ⟨θ, rfl⟩

/-- `placeControlledRz` belongs to `hwkGateSet`. -/
theorem placeControlledRz_mem_hwkGateSet {m : ℕ} (θ : ℝ) (c t : Fin m) (hct : c ≠ t) :
    (⟨(placeControlledRz θ c t hct).arity, (placeControlledRz θ c t hct).gate⟩ :
      Σ a, Gate a) ∈ hwkGateSet :=
  Or.inr ⟨θ, rfl⟩

/-- `Circuit.IsOver` is preserved by appending circuits. -/
theorem isOver_append {m : ℕ} {B : Set (Σ a, Gate a)} {C D : Circuit m}
    (hC : Circuit.IsOver B C) (hD : Circuit.IsOver B D) :
    Circuit.IsOver B (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

/-- `circuitU3` uses only gates from `hwkGateSet`. -/
theorem isOver_circuitU3 {m : ℕ} (θ φ lam : ℝ) (t : Fin m) :
    Circuit.IsOver hwkGateSet (circuitU3 θ φ lam t) := by
  intro g hg
  simp only [circuitU3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact placeRz_mem_hwkGateSet lam t
  · exact placeRy_mem_hwkGateSet θ t
  · exact placeRz_mem_hwkGateSet φ t

/-- `circuitControlledU3` uses only gates from `hwkGateSet`. -/
theorem isOver_circuitControlledU3 {m : ℕ} (θ φ lam : ℝ) (c t : Fin m) (hct : c ≠ t) :
    Circuit.IsOver hwkGateSet (circuitControlledU3 θ φ lam c t hct) := by
  intro g hg
  simp only [circuitControlledU3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact placeControlledRz_mem_hwkGateSet lam c t hct
  · exact placeControlledRy_mem_hwkGateSet θ c t hct
  · exact placeControlledRz_mem_hwkGateSet φ c t hct

/-! ### Basis-state evaluation lemmas -/

/-- Evaluating `placeX t` on `|x⟩` flips bit `t`. -/
theorem eval_placeX_ket {m : ℕ} (t : Fin m) (x : Fin m → Bool) :
    (placeX t).eval (ket x) = ket (Function.update x t (!x t)) := by
  dsimp only [placeX, Gate.not, Gate.ofInvolutive]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : j = t
  · subst hj
    refine (splitEquiv_symm_apply_wire (wire1 j) _ _ 0).trans ?_
    simp [Function.Involutive.toPerm]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j (by intro ⟨i, hi⟩; exact hj hi.symm)]
    simp [hj]

/-- Evaluating `placeCNOT c t hct` on `|x⟩` XORs bit `c` into bit `t`. -/
theorem eval_placeCNOT_ket {m : ℕ} (c t : Fin m) (hct : c ≠ t) (x : Fin m → Bool) :
    (placeCNOT c t hct).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  dsimp only [placeCNOT, Gate.cnot, Gate.ofInvolutive]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst hjt
    refine (splitEquiv_symm_apply_wire (wire2 c j hct) _ _ 1).trans ?_
    simp [Function.Involutive.toPerm]
  · by_cases hjc : j = c
    · subst hjc
      refine (splitEquiv_symm_apply_wire (wire2 j t hct) _ _ 0).trans ?_
      simp [Function.Involutive.toPerm, hjt]
    · rw [splitEquiv_symm_apply_of_not _ _ _ j (by
        intro ⟨i, hi⟩; fin_cases i <;> simp_all)]
      simp [hjt]

/-- Evaluating `placeToffoli c₁ c₂ t` on `|x⟩` XORs `x c₁ && x c₂` into bit `t`. -/
theorem eval_placeToffoli_ket {m : ℕ} (c₁ c₂ t : Fin m)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (x : Fin m → Bool) :
    (placeToffoli c₁ c₂ t h₁₂ h₁t h₂t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  dsimp only [placeToffoli, Gate.toffoli, Gate.ofInvolutive]
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst hjt
    refine (splitEquiv_symm_apply_wire (wire3 c₁ c₂ j h₁₂ h₁t h₂t) _ _ 2).trans ?_
    simp [Function.Involutive.toPerm]
  · by_cases hj1 : j = c₁
    · subst hj1
      refine (splitEquiv_symm_apply_wire (wire3 j c₂ t h₁₂ h₁t h₂t) _ _ 0).trans ?_
      simp [Function.Involutive.toPerm, hjt]
    · by_cases hj2 : j = c₂
      · subst hj2
        refine (splitEquiv_symm_apply_wire (wire3 c₁ j t h₁₂ h₁t h₂t) _ _ 1).trans ?_
        simp [Function.Involutive.toPerm, hjt]
      · rw [splitEquiv_symm_apply_of_not _ _ _ j (by
          intro ⟨i, hi⟩; fin_cases i <;> simp_all)]
        simp [hjt]

/-- Evaluating `placeRz θ t` on `|x⟩` multiplies by `e^{i θ}` when `x t = true` and `1`
otherwise. -/
theorem eval_placeRz_ket {m : ℕ} (θ : ℝ) (t : Fin m) (x : Fin m → Bool) :
    (placeRz θ t).eval (ket x) =
      (if x t then Complex.exp (Complex.I * θ) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  change (if ∀ j, (¬∃ i : Fin 1, wire1 t i = j) → y j = x j then
      (gateRz θ : Matrix _ _ ℂ) (y ∘ wire1 t) (x ∘ wire1 t) else 0) = _
  rw [gateRz_apply]
  simp only [Function.comp_apply, wire1_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte, mul_zero]
    by_cases hoff : ∀ j, (¬∃ _ : Fin 1, t = j) → y j = x j
    · rw [ite_eq_left hoff]
      by_cases hyt : y t = x t
      · exfalso
        apply hyx
        funext j
        by_cases hjt : j = t
        · subst hjt; exact hyt
        · exact hoff j (by intro ⟨_, hi⟩; exact hjt hi.symm)
      · rw [ite_eq_right hyt]
    · rw [ite_eq_right hoff]

/-- The matrix of `circuitU3 θ φ lam t` equals `place (wire1 t) (gateU3 θ φ lam)`. -/
theorem matrix_circuitU3 {m : ℕ} (θ φ lam : ℝ) (t : Fin m) :
    Circuit.matrix (circuitU3 θ φ lam t) = place (wire1 t) (gateU3 θ φ lam) := by
  simp only [circuitU3, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix,
    placeRz, placeRy, ← map_mul, gateU3_eq_mul, mul_assoc]

/-- The matrix of `circuitControlledU3 θ φ lam c t hct` equals
`place (wire2 c t hct) (Gate.controlled (gateU3 θ φ lam))`. -/
theorem matrix_circuitControlledU3 {m : ℕ} (θ φ lam : ℝ) (c t : Fin m) (hct : c ≠ t) :
    Circuit.matrix (circuitControlledU3 θ φ lam c t hct) =
      place (wire2 c t hct) (Gate.controlled (gateU3 θ φ lam)) := by
  simp only [circuitControlledU3, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
    PlacedGate.matrix, placeControlledRz, placeControlledRy, ← map_mul,
    controlled_gateU3_eq_mul, mul_assoc]

/-- Action of `circuitU3 θ φ lam t` on a basis state `|x⟩` with `x t = true`. -/
theorem eval_circuitU3_ket_true {m : ℕ} (θ φ lam : ℝ) (t : Fin m)
    {x : Fin m → Bool} (hxt : x t = true) :
    Circuit.eval (circuitU3 θ φ lam t) (ket x) =
      (-Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)) •
          ket (Function.update x t false) +
        (Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ)) • ket x := by
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, matrix_circuitU3, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ket_apply, ket_apply]
  have hmul : ((place (wire1 t) (gateU3 θ φ lam) : Matrix _ _ ℂ) *ᵥ (ket x).ofLp) y =
      (place (wire1 t) (gateU3 θ φ lam) : Matrix _ _ ℂ) y x := by
    simp [mulVec, dotProduct]
  rw [hmul, place_apply]
  by_cases hoff : ∀ j, (¬∃ i, wire1 t i = j) → y j = x j
  · rw [ite_eq_left hoff, gateU3_apply]
    simp only [Function.comp_apply, wire1_apply, hxt]
    have hneq_off : ∀ j ≠ t, y j = x j := fun j hj =>
      hoff j (by intro ⟨i, hi⟩; exact hj (wire1_apply t i ▸ hi).symm)
    cases hyt : y t
    · have hy_eq : y = Function.update x t false := by
        funext j; by_cases hj : j = t
        · subst hj; simp [hyt]
        · simp [hj, hneq_off j hj]
      have hy_ne : y ≠ x := fun h => by rw [h, hxt] at hyt; cases hyt
      rw [ite_eq_left hy_eq, ite_eq_right hy_ne]
      ring
    · have hy_eq : y = x := by
        funext j; by_cases hj : j = t
        · subst hj; rw [hyt, hxt]
        · exact hneq_off j hj
      have hy_ne : y ≠ Function.update x t false := fun h => by
        have := congrFun h t; simp [hyt] at this
      rw [ite_eq_right hy_ne, ite_eq_left hy_eq]
      ring
  · rw [ite_eq_right hoff]
    have hne1 : y ≠ Function.update x t false := by
      intro h; apply hoff; intro j hj
      have hjt : j ≠ t := fun h' => hj ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne hjt]
    have hne2 : y ≠ x := by
      intro h; apply hoff; intro j _; rw [h]
    rw [ite_eq_right hne1, ite_eq_right hne2]
    ring

/-- Action of `circuitControlledU3 θ φ lam c t hct` on `|x⟩` when the control bit `x c = false`. -/
theorem eval_circuitControlledU3_ket_false {m : ℕ} (θ φ lam : ℝ) (c t : Fin m) (hct : c ≠ t)
    {x : Fin m → Bool} (hxc : x c = false) :
    Circuit.eval (circuitControlledU3 θ φ lam c t hct) (ket x) = ket x := by
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, matrix_circuitControlledU3, ket_apply]
  have hmul : ((place (wire2 c t hct) (Gate.controlled (gateU3 θ φ lam)) : Matrix _ _ ℂ) *ᵥ
      (ket x).ofLp) y =
      (place (wire2 c t hct) (Gate.controlled (gateU3 θ φ lam)) : Matrix _ _ ℂ) y x := by
    simp [mulVec, dotProduct]
  rw [hmul, place_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left (fun _ _ => rfl), ite_eq_left rfl, Gate.controlled_apply]
    simp [hxc]
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ j, (¬∃ i, wire2 c t hct i = j) → y j = x j
    · rw [ite_eq_left hoff, Gate.controlled_apply]
      simp only [Function.comp_apply, wire2_zero, wire2_one, hxc, Bool.false_eq_true, ↓reduceIte]
      by_cases hyc : y c = false
      · rw [ite_eq_left hyc]
        by_cases hyt : y t = x t
        · exfalso
          apply hyx
          funext j
          by_cases hjc : j = c
          · subst hjc; rw [hyc, hxc]
          · by_cases hjt : j = t
            · subst hjt; exact hyt
            · exact hoff j (by
                intro ⟨i, hi⟩
                fin_cases i
                · exact hjc (wire2_zero c t hct ▸ hi).symm
                · exact hjt (wire2_one c t hct ▸ hi).symm)
        · rw [ite_eq_right hyt]
      · rw [ite_eq_right hyc]
    · rw [ite_eq_right hoff]

/-- Action of `circuitControlledU3 θ φ lam c t hct` on `|x⟩` when `x c = true` and `x t = true`. -/
theorem eval_circuitControlledU3_ket_true {m : ℕ} (θ φ lam : ℝ) (c t : Fin m) (hct : c ≠ t)
    {x : Fin m → Bool} (hxc : x c = true) (hxt : x t = true) :
    Circuit.eval (circuitControlledU3 θ φ lam c t hct) (ket x) =
      (-Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)) •
          ket (Function.update x t false) +
        (Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ)) • ket x := by
  ext y
  rw [Circuit.eval, unitaryEquiv_apply, matrix_circuitControlledU3, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ket_apply, ket_apply]
  have hmul : ((place (wire2 c t hct) (Gate.controlled (gateU3 θ φ lam)) : Matrix _ _ ℂ) *ᵥ
      (ket x).ofLp) y =
      (place (wire2 c t hct) (Gate.controlled (gateU3 θ φ lam)) : Matrix _ _ ℂ) y x := by
    simp [mulVec, dotProduct]
  rw [hmul, place_apply]
  by_cases hoff : ∀ j, (¬∃ i, wire2 c t hct i = j) → y j = x j
  · rw [ite_eq_left hoff, Gate.controlled_apply]
    simp only [Function.comp_apply, wire2_zero, wire2_one, hxc, ↓reduceIte]
    have hneq_off : ∀ j, j ≠ c → j ≠ t → y j = x j := fun j hjc hjt =>
      hoff j (by
        intro ⟨i, hi⟩
        fin_cases i
        · exact hjc (wire2_zero c t hct ▸ hi).symm
        · exact hjt (wire2_one c t hct ▸ hi).symm)
    cases hyc : y c
    · have hne1 : y ≠ Function.update x t false := fun h => by
        have := congrFun h c
        rw [Function.update_of_ne hct, hyc, hxc] at this
        cases this
      have hne2 : y ≠ x := fun h => by rw [h, hxc] at hyc; cases hyc
      rw [ite_eq_right (by decide), ite_eq_right hne1, ite_eq_right hne2]
      ring
    · rw [ite_eq_left rfl, gateU3_apply]
      simp only [hxt]
      cases hyt : y t
      · have hy_eq : y = Function.update x t false := by
          funext j
          by_cases hjt : j = t
          · subst hjt; simp [hyt]
          · by_cases hjc : j = c
            · subst hjc; simp [hjt, hyc, hxc]
            · simp [hjt, hneq_off j hjc hjt]
        have hy_ne : y ≠ x := fun h => by rw [h, hxt] at hyt; cases hyt
        rw [ite_eq_left hy_eq, ite_eq_right hy_ne]
        ring
      · have hy_eq : y = x := by
          funext j
          by_cases hjt : j = t
          · subst hjt; rw [hyt, hxt]
          · by_cases hjc : j = c
            · subst hjc; rw [hyc, hxc]
            · exact hneq_off j hjc hjt
        have hy_ne : y ≠ Function.update x t false := fun h => by
          have := congrFun h t; simp [hyt] at this
        rw [ite_eq_right hy_ne, ite_eq_left hy_eq]
        ring
  · rw [ite_eq_right hoff]
    have hne1 : y ≠ Function.update x t false := by
      intro h; apply hoff; intro j hj
      have hjt : j ≠ t := fun h' => hj ⟨1, h'.symm⟩
      rw [h, Function.update_of_ne hjt]
    have hne2 : y ≠ x := by
      intro h; apply hoff; intro j _; rw [h]
    rw [ite_eq_right hne1, ite_eq_right hne2]
    ring

/-! ### Exact complex-amplitude splitting angles -/

/-- Rotation angles `(θ, φ, λ)` for splitting amplitude `√(|p₀|² + |p₁|²)` into `(p₀, p₁)` via
`U3(θ, φ, λ)|1⟩`. Compared to Eq. (9) of `arXiv:2508.17197` (`\label{equ:thetaphilamda}`,
`main.tex:386-390`), `λ` and `φ` are assigned as `λ = arg(p₀) - π` and `φ = arg(p₁) - λ` so that
the `|0⟩` phase `-e^{i λ}` equals `e^{i arg(p₀)}` and the `|1⟩` phase `e^{i (φ + λ)}` equals
`e^{i arg(p₁)}`. -/
noncomputable def splitAngles (p₀ p₁ : ℂ) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2)
  let θ := if r = 0 then 0 else 2 * Real.arccos (‖p₁‖ / r)
  let lam := Complex.arg p₀ - Real.pi
  let φ := Complex.arg p₁ - lam
  (θ, φ, lam)

/-- Exact amplitude-splitting equations for `splitAngles p₀ p₁`: multiplying the `|1⟩` column of
`U3(θ, φ, λ)` by `√(|p₀|² + |p₁|²)` recovers `(p₀, p₁)` for all `p₀, p₁ : ℂ`. -/
theorem splitAngles_spec (p₀ p₁ : ℂ) :
    let (θ, φ, lam) := splitAngles p₀ p₁
    let r : ℂ := (Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) : ℝ)
    r * (-Complex.exp (Complex.I * lam) * (Real.sin (θ / 2) : ℂ)) = p₀ ∧
      r * (Complex.exp (Complex.I * (φ + lam)) * (Real.cos (θ / 2) : ℂ)) = p₁ := by
  dsimp only [splitAngles]
  set r : ℝ := Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2)
  by_cases hr : r = 0
  · have hsum : ‖p₀‖ ^ 2 + ‖p₁‖ ^ 2 = 0 := by
      have hsq : r ^ 2 = ‖p₀‖ ^ 2 + ‖p₁‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [hr] at hsq
      linarith
    have hp0 : p₀ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p₀, norm_nonneg p₁])
    have hp1 : p₁ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p₀, norm_nonneg p₁])
    simp [hr, hp0, hp1]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = ‖p₀‖ ^ 2 + ‖p₁‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hdiv_nonneg : 0 ≤ ‖p₁‖ / r := by positivity
    have hdiv_le : ‖p₁‖ / r ≤ 1 := by
      rw [div_le_one hr_pos]
      have hsq : ‖p₁‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg p₀]
      nlinarith [norm_nonneg p₁]
    have hdiv_mem : ‖p₁‖ / r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hdiv_le⟩
    have hcos : Real.cos (2 * Real.arccos (‖p₁‖ / r) / 2) = ‖p₁‖ / r := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos hdiv_mem.1 hdiv_mem.2]
    have hsin : Real.sin (2 * Real.arccos (‖p₁‖ / r) / 2) = ‖p₀‖ / r := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
      have hsub : 1 - (‖p₁‖ / r) ^ 2 = (‖p₀‖ / r) ^ 2 := by
        field_simp [hr]
        linarith
      rw [hsub, Real.sqrt_sq (by positivity)]
    have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    constructor
    · simp only [hr, ↓reduceIte, hsin, Complex.ofReal_div]
      have hexp : -Complex.exp (Complex.I * ((Complex.arg p₀ - Real.pi : ℝ) : ℂ)) =
          Complex.exp ((Complex.arg p₀ : ℂ) * Complex.I) := by
        have harg : Complex.I * ((Complex.arg p₀ - Real.pi : ℝ) : ℂ) =
            (Complex.arg p₀ : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]
        ring
      calc
        (r : ℂ) * (-Complex.exp (Complex.I * ↑(Complex.arg p₀ - Real.pi)) * (↑‖p₀‖ / ↑r))
            = (↑‖p₀‖ : ℂ) * (-Complex.exp (Complex.I * ↑(Complex.arg p₀ - Real.pi))) := by
              field_simp [hrc_ne]
        _ = (↑‖p₀‖ : ℂ) * Complex.exp ((Complex.arg p₀ : ℂ) * Complex.I) := by rw [hexp]
        _ = p₀ := Complex.norm_mul_exp_arg_mul_I p₀
    · simp only [hr, ↓reduceIte, hcos, Complex.ofReal_div]
      have harg : Complex.I * ((Complex.arg p₁ - (Complex.arg p₀ - Real.pi) : ℂ) +
          (Complex.arg p₀ - Real.pi : ℂ)) = (Complex.arg p₁ : ℂ) * Complex.I := by
        ring
      have hsum_cast : ((Complex.arg p₁ - (Complex.arg p₀ - Real.pi) : ℝ) : ℂ) +
          ((Complex.arg p₀ - Real.pi : ℝ) : ℂ) =
          (Complex.arg p₁ - (Complex.arg p₀ - Real.pi) : ℂ) + (Complex.arg p₀ - Real.pi : ℂ) := by
        push_cast; rfl
      rw [hsum_cast, harg]
      calc
        (r : ℂ) * (Complex.exp ((Complex.arg p₁ : ℂ) * Complex.I) * (↑‖p₁‖ / ↑r))
            = (↑‖p₁‖ : ℂ) * Complex.exp ((Complex.arg p₁ : ℂ) * Complex.I) := by
              field_simp [hrc_ne]
        _ = p₁ := Complex.norm_mul_exp_arg_mul_I p₁

/-- Counterexample to the literal angle assignment `φ = arg(p₀) - π`, `λ = arg(p₁) - φ` in
Eq. (9) of `arXiv:2508.17197` (`\label{equ:thetaphilamda}`, `main.tex:386-390`): for `p₀ = i` and
`p₁ = 1`, the `|0⟩` amplitude produced by `√(|p₀|² + |p₁|²) · U3(θ, φ, λ)|1⟩` is `-i ≠ i = p₀`. -/
theorem source_eq9_counterexample :
    let p₀ : ℂ := Complex.I
    let p₁ : ℂ := 1
    let r : ℝ := Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2)
    let θ : ℝ := 2 * Real.arccos (‖p₁‖ / r)
    let φ : ℝ := Complex.arg p₀ - Real.pi
    let lam : ℝ := Complex.arg p₁ - φ
    (r : ℂ) * (gateU3 θ φ lam : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ => false) (fun _ => true) ≠ p₀ := by
  dsimp only
  rw [gateU3_apply]
  have hr : Real.sqrt (‖Complex.I‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = Real.sqrt 2 := by
    norm_num
  have hargI : Complex.arg Complex.I = Real.pi / 2 := Complex.arg_I
  have harg1 : Complex.arg (1 : ℂ) = 0 := Complex.arg_one
  rw [hr, hargI, harg1, norm_one]
  have hsin : Real.sin (2 * Real.arccos (1 / Real.sqrt 2) / 2) = 1 / Real.sqrt 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
    have hsq : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hsin]
  have hexp : Complex.exp (Complex.I * ((0 - (Real.pi / 2 - Real.pi) : ℝ) : ℂ)) = Complex.I := by
    have hpi : Complex.I * ((0 - (Real.pi / 2 - Real.pi) : ℝ) : ℂ) =
        (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]
  rw [hexp]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hval : ((Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
      -Complex.I := by
    push_cast
    field_simp [hsq2]
  rw [hval]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

end Papers.arxiv_2508_17197
