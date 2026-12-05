module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Defs
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Single-Qubit, Controlled, and Small Multi-Controlled Gates

This module builds the elementary gate primitives over single-qubit unitaries and `CNOT`
(`IsElementary`) needed throughout the formalization of Luo–Li–Li (`arXiv:2506.16964`):

* Placed single-qubit gates (`singleGate`), Pauli-`X` (`notGate`), and `CNOT` (`cnotGate`).
* Standard single-qubit rotation and phase gates (`gateRy`, `gateRz`, `gateRx`, `gatePhase`,
  `gateGlobalPhase`).
* Exact elementary decompositions of `cRy`, `cRz`, `cPhase`, `CZ`, and `cRx`.
* Exact zero-ancilla elementary decompositions of multi-controlled phase (`mcPhase`),
  multi-controlled `X` (`mcxSmall`, including 3-qubit Toffoli `ccxCircuit`), and
  multi-controlled `R_z` / `R_x` (`mcRz`, `mcRx`).
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum Matrix

/-! ### Placed single-qubit and CNOT gates -/

/-- Embedding of a single qubit wire `q : Fin N`. -/
def singleWire {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem singleWire_apply {N : ℕ} (q : Fin N) (i : Fin 1) : singleWire q i = q := by
  unfold singleWire; rfl

/-- Embedding of two distinct qubit wires `c ≠ t : Fin N`. -/
def pairWire {N : ℕ} (c t : Fin N) (h : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem pairWire_zero {N : ℕ} (c t : Fin N) (h : c ≠ t) : pairWire c t h 0 = c := by
  unfold pairWire; rfl

@[simp] theorem pairWire_one {N : ℕ} (c t : Fin N) (h : c ≠ t) : pairWire c t h 1 = t := by
  unfold pairWire; rfl

/-- Place a single-qubit unitary gate `U` on wire `q`. -/
def singleGate {N : ℕ} (U : Gate 1) (q : Fin N) : PlacedGate N where
  arity := 1
  gate := U
  wires := singleWire q

/-- Place a Pauli-`X` (`NOT`) gate on wire `q`. -/
noncomputable def notGate {N : ℕ} (q : Fin N) : PlacedGate N :=
  singleGate Gate.not q

/-- Place a `CNOT` gate with control `c` and target `t` (`c ≠ t`). -/
noncomputable def cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) : PlacedGate N where
  arity := 2
  gate := Gate.cnot
  wires := pairWire c t h

@[simp] theorem cnotGate_arity {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (cnotGate c t h).arity = 2 := by
  unfold cnotGate; rfl

theorem cnotGate_sig {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (⟨(cnotGate c t h).arity, (cnotGate c t h).gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ := by
  unfold cnotGate; rfl

theorem cnotGate_eq_mk {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    cnotGate c t h = ⟨2, Gate.cnot, pairWire c t h⟩ := by
  unfold cnotGate; rfl

theorem isElementary_singleGate {N : ℕ} (U : Gate 1) (q : Fin N) :
    IsElementary [singleGate U q] :=
  isElementary_cons.mpr ⟨Or.inl rfl, isElementary_nil⟩

theorem isElementary_notGate {N : ℕ} (q : Fin N) : IsElementary [notGate q] :=
  isElementary_singleGate Gate.not q

theorem isElementary_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    IsElementary [cnotGate c t h] :=
  isElementary_cons.mpr ⟨Or.inr rfl, isElementary_nil⟩

theorem circuitTouches_singleGate_iff {N : ℕ} (U : Gate 1) (q w : Fin N) :
    CircuitTouches [singleGate U q] w ↔ w = q := by
  rw [circuitTouches_cons]
  simp only [circuitTouches_nil, or_false, singleGate, singleWire]
  constructor
  · rintro ⟨_, ha⟩; exact ha.symm
  · rintro rfl; exact ⟨0, rfl⟩

theorem circuitTouches_notGate_iff {N : ℕ} (q w : Fin N) :
    CircuitTouches [notGate q] w ↔ w = q :=
  circuitTouches_singleGate_iff Gate.not q w

theorem circuitTouches_cnotGate_iff {N : ℕ} (c t : Fin N) (h : c ≠ t) (w : Fin N) :
    CircuitTouches [cnotGate c t h] w ↔ w = c ∨ w = t := by
  rw [circuitTouches_cons]
  simp only [circuitTouches_nil, or_false, cnotGate, pairWire]
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem singleGate_matrix_mul {N : ℕ} (V U : Gate 1) (q : Fin N) :
    (singleGate V q).matrix * (singleGate U q).matrix = (singleGate (V * U) q).matrix :=
  (map_mul (place (singleWire q)) V U).symm

theorem eval_singleGate_two {N : ℕ} (U V : Gate 1) (q : Fin N) (ψ : Qubits N) :
    Circuit.eval [singleGate U q, singleGate V q] ψ =
      Circuit.eval [singleGate (V * U) q] ψ := by
  simp only [Circuit.eval, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, singleGate_matrix_mul]

theorem eval_singleGate_one {N : ℕ} (q : Fin N) (ψ : Qubits N) :
    Circuit.eval [singleGate 1 q] ψ = ψ := by
  have h1 : (singleGate (1 : Gate 1) q).matrix = 1 := map_one (place (singleWire q))
  simp [Circuit.eval, h1]

theorem eval_singleGate_ket {N : ℕ} (U : Gate 1) (q : Fin N) (x : Fin N → Bool) :
    Circuit.eval [singleGate U q] (ket x) =
      U.1 (fun _ => false) (fun _ => x q) • ket (Function.update x q false) +
      U.1 (fun _ => true) (fun _ => x q) • ket (Function.update x q true) := by
  ext y
  have hL : (Circuit.eval [singleGate U q] (ket x)).ofLp y =
      ((singleGate U q).matrix : Matrix _ _ ℂ) y x := by
    have hEq : Circuit.eval [singleGate U q] (ket x) = (singleGate U q).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval]
    rw [hEq, PlacedGate.eval_ket_apply]
  rw [hL]
  change (place (singleWire q) U : Matrix _ _ ℂ) y x =
    U.1 (fun _ => false) (fun _ => x q) * (ket (Function.update x q false)).ofLp y +
      U.1 (fun _ => true) (fun _ => x q) * (ket (Function.update x q true)).ofLp y
  rw [place_apply]
  have hdom : ∀ j : Fin N, (¬∃ i : Fin 1, singleWire q i = j) ↔ j ≠ q := fun j => by
    simp [eq_comm]
  split_ifs with hagree
  · rw [ket_apply, ket_apply]
    cases hyq : y q
    · have hyf : y = Function.update x q false := by
        funext j; by_cases hj : j = q
        · subst hj; simp [hyq]
        · simp [Function.update_of_ne hj, hagree j ((hdom j).mpr hj)]
      have hft : Function.update x q false ≠ Function.update x q true := by
        intro h; have := congrFun h q; simp at this
      have hc1 : y ∘ singleWire q = fun _ => false := by funext i; simp [hyq]
      have hc2 : x ∘ singleWire q = fun _ => x q := by funext i; simp
      rw [hc1, hc2]
      simp [hyf, hft]
    · have hyt : y = Function.update x q true := by
        funext j; by_cases hj : j = q
        · subst hj; simp [hyq]
        · simp [Function.update_of_ne hj, hagree j ((hdom j).mpr hj)]
      have htf : Function.update x q true ≠ Function.update x q false := by
        intro h; have := congrFun h q; simp at this
      have hc1 : y ∘ singleWire q = fun _ => true := by funext i; simp [hyq]
      have hc2 : x ∘ singleWire q = fun _ => x q := by funext i; simp
      rw [hc1, hc2]
      simp [hyt, htf]
  · rw [ket_apply, ket_apply]
    have hne : ∀ b : Bool, y ≠ Function.update x q b := by
      intro b hb; apply hagree; intro j hj
      rw [hb, Function.update_of_ne ((hdom j).mp hj)]
    simp [hne false, hne true]

private theorem gateNot_apply_bool (b c : Bool) :
    Gate.not.1 (fun _ => b) (fun _ => c) = if b = !c then 1 else 0 := by
  change (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) = _
  rw [Gate.not_apply]
  have hiff : ((fun _ : Fin 1 => b) = fun _ => !c) ↔ b = !c :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  simp [hiff]

theorem actsClassically_notGate {N : ℕ} (q : Fin N) :
    ActsClassically [notGate q] (fun x => Function.update x q (!x q)) := by
  rw [actsClassically_iff]
  intro x
  rw [notGate, eval_singleGate_ket, gateNot_apply_bool, gateNot_apply_bool]
  cases x q <;> simp

theorem actsClassically_cnotGate {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    ActsClassically [cnotGate c t h] (fun x => Function.update x t (x t ^^ x c)) := by
  rw [actsClassically_iff]
  intro x
  ext y
  have hL : (Circuit.eval [cnotGate c t h] (ket x)).ofLp y =
      (place (pairWire c t h) Gate.cnot : Matrix _ _ ℂ) y x := by
    have hEq : Circuit.eval [cnotGate c t h] (ket x) = (cnotGate c t h).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval]
    rw [hEq, PlacedGate.eval_ket_apply]
    rfl
  rw [hL, place_apply]
  have hiff : ((∀ j : Fin N, (¬∃ i : Fin 2, pairWire c t h i = j) → y j = x j) ∧
      y ∘ pairWire c t h =
        Function.update (x ∘ pairWire c t h) 1
          ((x ∘ pairWire c t h) 1 ^^ (x ∘ pairWire c t h) 0)) ↔
      y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        have h1 := congrFun hon 1
        simpa using h1
      · by_cases hjc : j = c
        · subst hjc
          have h0 := congrFun hon 0
          simpa [Function.update_of_ne h] using h0
        · rw [Function.update_of_ne hjt]
          apply hoff j
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc (by simpa using hi.symm)
          · exact hjt (by simpa using hi.symm)
    · rintro rfl
      refine ⟨fun j hj => ?_, ?_⟩
      · have hjt : j ≠ t := fun heq => hj ⟨1, by simp [heq]⟩
        rw [Function.update_of_ne hjt]
      · funext i
        fin_cases i
        · simp [Function.update_of_ne h]
        · simp
  split_ifs with hoff
  · rw [ket_apply, Gate.cnot_apply]
    have hiff' : (y ∘ pairWire c t h =
        Function.update (x ∘ pairWire c t h) 1
          ((x ∘ pairWire c t h) 1 ^^ (x ∘ pairWire c t h) 0)) ↔
        y = Function.update x t (x t ^^ x c) :=
      ⟨fun hon => hiff.mp ⟨hoff, hon⟩, fun heq => (hiff.mpr heq).2⟩
    rw [if_congr hiff' rfl rfl]
  · rw [ket_apply]
    have hne : y ≠ Function.update x t (x t ^^ x c) := fun heq => hoff (hiff.mpr heq).1
    simp [hne]

/-! ### Parametrized single-qubit gates from `Matrix Bool Bool ℂ` -/

/-- Build a `Gate 1` from a `2 × 2` unitary matrix indexed by `Bool`. -/
noncomputable def gate1OfBoolMatrix (M : Matrix Bool Bool ℂ)
    (hM : M ∈ unitaryGroup Bool ℂ) : Gate 1 :=
  ⟨M.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr hM⟩

theorem gate1OfBoolMatrix_apply (M : Matrix Bool Bool ℂ) (hM : M ∈ unitaryGroup Bool ℂ)
    (y x : Fin 1 → Bool) :
    (gate1OfBoolMatrix M hM).1 y x = M (y 0) (x 0) := by
  simp [gate1OfBoolMatrix]

theorem gate1OfBoolMatrix_mul (M N : Matrix Bool Bool ℂ)
    (hM : M ∈ unitaryGroup Bool ℂ) (hN : N ∈ unitaryGroup Bool ℂ) :
    gate1OfBoolMatrix M hM * gate1OfBoolMatrix N hN =
      gate1OfBoolMatrix (M * N) (Submonoid.mul_mem _ hM hN) := by
  apply Subtype.ext
  change M.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
      N.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (M * N).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [submatrix_mul_equiv]

private theorem gate1_ext_bool {U V : Gate 1}
    (h : ∀ b c : Bool, U.1 (fun _ => b) (fun _ => c) = V.1 (fun _ => b) (fun _ => c)) : U = V := by
  apply Subtype.ext
  ext y x
  have hy : y = fun _ => y 0 := funext fun i => by fin_cases i; rfl
  have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
  rw [hy, hx]
  exact h (y 0) (x 0)

private theorem gate1_mul_apply (U V : Gate 1) (b c : Bool) :
    (U * V).1 (fun _ => b) (fun _ => c) =
      U.1 (fun _ => b) (fun _ => false) * V.1 (fun _ => false) (fun _ => c) +
      U.1 (fun _ => b) (fun _ => true) * V.1 (fun _ => true) (fun _ => c) := by
  change (U.1 * V.1) (fun _ => b) (fun _ => c) = _
  rw [Matrix.mul_apply]
  let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv eqv _ _ fun _ => rfl, Fintype.sum_bool, add_comm]
  rfl

private theorem gate1_one_apply (b c : Bool) :
    (1 : Gate 1).1 (fun _ => b) (fun _ => c) = if b = c then 1 else 0 := by
  change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) = _
  rw [Matrix.one_apply]
  have hiff : ((fun _ : Fin 1 => b) = fun _ => c) ↔ b = c :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  simp [hiff]

private theorem norm_exp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * ↑θ) * star (Complex.exp (Complex.I * ↑θ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add]
  simp

private theorem diagMatrix_mem_unitary (d : Bool → ℂ) (hd : ∀ b, d b * star (d b) = 1) :
    (Matrix.of fun b c : Bool => if b = c then d b else 0) ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      star_zero, mul_zero, zero_mul, add_zero, zero_add]
  · exact hd false
  · exact hd true

/-- Diagonal single-qubit phase gate `|b⟩ ↦ d b |b⟩`. -/
noncomputable def diagGate1 (d : Bool → ℂ) (hd : ∀ b, d b * star (d b) = 1) : Gate 1 :=
  gate1OfBoolMatrix (Matrix.of fun b c => if b = c then d b else 0)
    (diagMatrix_mem_unitary d hd)

theorem actsDiagonally_diagGate1 {N : ℕ} (d : Bool → ℂ) (hd : ∀ b, d b * star (d b) = 1)
    (q : Fin N) :
    ActsDiagonally [singleGate (diagGate1 d hd) q] (fun x => d (x q)) := by
  rw [actsDiagonally_iff]
  intro x
  rw [eval_singleGate_ket]
  cases hxq : x q
  · have hup : Function.update x q false = x := by
      funext i; by_cases hi : i = q
      · subst hi; simp [hxq]
      · simp [Function.update_of_ne hi]
    simp [diagGate1, gate1OfBoolMatrix_apply, hup]
  · have hup : Function.update x q true = x := by
      funext i; by_cases hi : i = q
      · subst hi; simp [hxq]
      · simp [Function.update_of_ne hi]
    simp [diagGate1, gate1OfBoolMatrix_apply, hup]

/-- Single-qubit phase gate `P(θ) = diag(1, e^{iθ})`. -/
noncomputable def gatePhase (θ : ℝ) : Gate 1 :=
  diagGate1 (fun b => if b then Complex.exp (Complex.I * ↑θ) else 1) fun b => by
    cases b
    · simp
    · exact norm_exp_I_mul_real θ

theorem actsDiagonally_gatePhase {N : ℕ} (θ : ℝ) (q : Fin N) :
    ActsDiagonally [singleGate (gatePhase θ) q]
      (fun x => if x q then Complex.exp (Complex.I * ↑θ) else 1) :=
  actsDiagonally_diagGate1 _ _ q

theorem gatePhase_pi : gatePhase Real.pi = Gate.pauliZ := by
  apply gate1_ext_bool
  intro b c
  cases b <;> cases c <;>
    simp [gatePhase, diagGate1, gate1OfBoolMatrix_apply, Gate.pauliZ_apply, Complex.exp_pi_mul_I,
      mul_comm Complex.I (Real.pi : ℂ)]

/-- Global-phase single-qubit gate `e^{iθ} I`. -/
noncomputable def gateGlobalPhase (θ : ℝ) : Gate 1 :=
  diagGate1 (fun _ => Complex.exp (Complex.I * ↑θ)) fun _ => norm_exp_I_mul_real θ

theorem actsDiagonally_gateGlobalPhase {N : ℕ} (θ : ℝ) (q : Fin N) :
    ActsDiagonally [singleGate (gateGlobalPhase θ) q] (fun _ => Complex.exp (Complex.I * ↑θ)) :=
  actsDiagonally_diagGate1 _ _ q

/-- Single-qubit `Z`-rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def gateRz (θ : ℝ) : Gate 1 :=
  diagGate1 (fun b => if b then Complex.exp (Complex.I * ↑(θ / 2))
      else Complex.exp (Complex.I * ↑(-(θ / 2)))) fun b => by
    cases b <;> exact norm_exp_I_mul_real _

theorem actsDiagonally_gateRz {N : ℕ} (θ : ℝ) (q : Fin N) :
    ActsDiagonally [singleGate (gateRz θ) q]
      (fun x => if x q then Complex.exp (Complex.I * ↑(θ / 2))
        else Complex.exp (Complex.I * ↑(-(θ / 2)))) :=
  actsDiagonally_diagGate1 _ _ q

theorem gateRz_zero : gateRz 0 = 1 := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_one_apply]
  cases b <;> cases c <;> simp [gateRz, diagGate1, gate1OfBoolMatrix_apply]

theorem gateRz_add (θ φ : ℝ) : gateRz θ * gateRz φ = gateRz (θ + φ) := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply]
  cases b <;> cases c <;>
    simp [gateRz, diagGate1, gate1OfBoolMatrix_apply, ← Complex.exp_add] <;>
    ring_nf

theorem not_mul_gateRz_mul_not (θ : ℝ) : Gate.not * gateRz θ * Gate.not = gateRz (-θ) := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply]
  cases b <;> cases c <;>
    simp [gateNot_apply_bool, gateRz, diagGate1, gate1OfBoolMatrix_apply] <;> ring_nf

/-- Single-qubit `Y`-rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def gateRy (θ : ℝ) : Gate 1 :=
  gate1OfBoolMatrix
    (Matrix.of fun b c : Bool =>
      match b, c with
      | false, false => ↑(Real.cos (θ / 2))
      | false, true => -(↑(Real.sin (θ / 2)))
      | true, false => ↑(Real.sin (θ / 2))
      | true, true => ↑(Real.cos (θ / 2)))
    (by
      rw [Matrix.mem_unitaryGroup_iff]
      ext b c
      have hcs : (Real.cos (θ / 2) : ℂ) * Real.cos (θ / 2) +
          (Real.sin (θ / 2) : ℂ) * Real.sin (θ / 2) = 1 := by
        have h : Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
        exact_mod_cast h
      cases b <;> cases c <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
          Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
      · simpa [add_comm] using hcs
      · ring
      · ring
      · exact hcs)

theorem gateRy_zero : gateRy 0 = 1 := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_one_apply]
  cases b <;> cases c <;> simp [gateRy, gate1OfBoolMatrix_apply]

theorem gateRy_add (θ φ : ℝ) : gateRy θ * gateRy φ = gateRy (θ + φ) := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply]
  have hcos : Real.cos ((θ + φ) / 2) =
      Real.cos (θ / 2) * Real.cos (φ / 2) - Real.sin (θ / 2) * Real.sin (φ / 2) := by
    rw [add_div, Real.cos_add]
  have hsin : Real.sin ((θ + φ) / 2) =
      Real.sin (θ / 2) * Real.cos (φ / 2) + Real.cos (θ / 2) * Real.sin (φ / 2) := by
    rw [add_div, Real.sin_add]
  cases b <;> cases c <;>
    simp only [gateRy, gate1OfBoolMatrix_apply, Matrix.of_apply, hcos, hsin,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

theorem not_mul_gateRy_mul_not (θ : ℝ) : Gate.not * gateRy θ * Gate.not = gateRy (-θ) := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply]
  cases b <;> cases c <;>
    simp [gateNot_apply_bool, gateRy, gate1OfBoolMatrix_apply, neg_div, Real.cos_neg, Real.sin_neg]

theorem eval_singleGate_gateRy_false {N : ℕ} (θ : ℝ) (q : Fin N) (x : Fin N → Bool)
    (hx : x q = false) :
    Circuit.eval [singleGate (gateRy θ) q] (ket x) =
      (Real.cos (θ / 2) : ℂ) • ket x +
        (Real.sin (θ / 2) : ℂ) • ket (Function.update x q true) := by
  rw [eval_singleGate_ket, hx]
  have hup : Function.update x q false = x := by
    funext i; by_cases hi : i = q
    · subst hi; simp [hx]
    · simp [Function.update_of_ne hi]
  simp [gateRy, gate1OfBoolMatrix_apply, hup]

/-- Single-qubit `X`-rotation `R_x(θ) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
noncomputable def gateRx (θ : ℝ) : Gate 1 :=
  gate1OfBoolMatrix
    (Matrix.of fun b c : Bool =>
      if b = c then ↑(Real.cos (θ / 2)) else -Complex.I * ↑(Real.sin (θ / 2)))
    (by
      rw [Matrix.mem_unitaryGroup_iff]
      ext b c
      have hcs : (Real.cos (θ / 2) : ℂ) * Real.cos (θ / 2) +
          (Real.sin (θ / 2) : ℂ) * Real.sin (θ / 2) = 1 := by
        have h : Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
        exact_mod_cast h
      have hI : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
      cases b <;> cases c <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
          Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      · calc (-Complex.I * ↑(Real.sin (θ / 2))) * (Complex.I * ↑(Real.sin (θ / 2))) +
              ↑(Real.cos (θ / 2)) * ↑(Real.cos (θ / 2))
            = (-Complex.I * Complex.I) * (↑(Real.sin (θ / 2)) * ↑(Real.sin (θ / 2))) +
              ↑(Real.cos (θ / 2)) * ↑(Real.cos (θ / 2)) := by ring
          _ = 1 := by rw [hI, one_mul, add_comm]; exact hcs
      · ring
      · ring
      · calc ↑(Real.cos (θ / 2)) * ↑(Real.cos (θ / 2)) +
              (-Complex.I * ↑(Real.sin (θ / 2))) * (Complex.I * ↑(Real.sin (θ / 2)))
            = ↑(Real.cos (θ / 2)) * ↑(Real.cos (θ / 2)) +
              (-Complex.I * Complex.I) * (↑(Real.sin (θ / 2)) * ↑(Real.sin (θ / 2))) := by ring
          _ = 1 := by rw [hI, one_mul]; exact hcs)

theorem gateRx_zero : gateRx 0 = 1 := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_one_apply]
  cases b <;> cases c <;> simp [gateRx, gate1OfBoolMatrix_apply]

theorem gateRx_add (θ φ : ℝ) : gateRx θ * gateRx φ = gateRx (θ + φ) := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply]
  have hcos : Real.cos ((θ + φ) / 2) =
      Real.cos (θ / 2) * Real.cos (φ / 2) - Real.sin (θ / 2) * Real.sin (φ / 2) := by
    rw [add_div, Real.cos_add]
  have hsin : Real.sin ((θ + φ) / 2) =
      Real.sin (θ / 2) * Real.cos (φ / 2) + Real.cos (θ / 2) * Real.sin (φ / 2) := by
    rw [add_div, Real.sin_add]
  cases b <;> cases c <;>
    simp only [gateRx, gate1OfBoolMatrix_apply, Matrix.of_apply, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, hcos, hsin,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  · ring_nf; simp [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; simp [Complex.I_sq]

theorem pauliZ_mul_gateRx_mul_pauliZ (θ : ℝ) :
    Gate.pauliZ * gateRx θ * Gate.pauliZ = gateRx (-θ) := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply]
  cases b <;> cases c <;>
    simp [Gate.pauliZ_apply, gateRx, gate1OfBoolMatrix_apply, neg_div, Real.cos_neg, Real.sin_neg]

theorem hadamard_mul_gateRz_mul_hadamard (θ : ℝ) :
    Gate.hadamard * gateRz θ * Gate.hadamard = gateRx θ := by
  apply gate1_ext_bool
  intro b c
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have harg1 : (↑(θ / 2) : ℂ) * Complex.I = Complex.I * ↑(θ / 2) := mul_comm _ _
  have harg2 : -(↑(θ / 2) : ℂ) * Complex.I = Complex.I * ↑(-(θ / 2)) := by push_cast; ring
  have hcos : (Real.cos (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ↑(θ / 2)) + Complex.exp (Complex.I * ↑(-(θ / 2)))) * 2⁻¹ := by
    rw [Complex.ofReal_cos, Complex.cos, harg1, harg2]
    ring
  have hsin : -Complex.I * (Real.sin (θ / 2) : ℂ) =
      (Complex.exp (Complex.I * ↑(-(θ / 2))) - Complex.exp (Complex.I * ↑(θ / 2))) * 2⁻¹ := by
    rw [Complex.ofReal_sin, Complex.sin, harg1, harg2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [Complex.I_ne_zero]
    linear_combination (Complex.exp (Complex.I * ↑(θ / 2)) -
      Complex.exp (Complex.I * ↑(-(θ / 2)))) * hI2
  cases b <;> cases c <;>
    simp only [Gate.hadamard_apply, gateRz, gateRx, diagGate1, gate1OfBoolMatrix_apply,
      Matrix.of_apply, Bool.and_false, Bool.and_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, add_zero, zero_add,
      one_mul, neg_mul, mul_neg, neg_neg, hcos, hsin]
  · linear_combination (Complex.exp (Complex.I * ↑(-(θ / 2))) +
      Complex.exp (Complex.I * ↑(θ / 2))) * h2
  · linear_combination (Complex.exp (Complex.I * ↑(-(θ / 2))) -
      Complex.exp (Complex.I * ↑(θ / 2))) * h2
  · linear_combination (Complex.exp (Complex.I * ↑(-(θ / 2))) -
      Complex.exp (Complex.I * ↑(θ / 2))) * h2
  · linear_combination (Complex.exp (Complex.I * ↑(-(θ / 2))) +
      Complex.exp (Complex.I * ↑(θ / 2))) * h2

theorem eval_singleGate_gateRx_pi {N : ℕ} (q : Fin N) (x : Fin N → Bool) :
    Circuit.eval [singleGate (gateRx Real.pi) q] (ket x) =
      (-Complex.I) • ket (Function.update x q (!x q)) := by
  rw [eval_singleGate_ket]
  cases hxq : x q <;>
    simp [gateRx, gate1OfBoolMatrix_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem eval_singleGate_gateRx_neg_pi {N : ℕ} (q : Fin N) (x : Fin N → Bool) :
    Circuit.eval [singleGate (gateRx (-Real.pi)) q] (ket x) =
      Complex.I • ket (Function.update x q (!x q)) := by
  rw [eval_singleGate_ket]
  cases hxq : x q <;>
    simp [gateRx, gate1OfBoolMatrix_apply, neg_div, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

/-! ### Elementary two-qubit controlled gates (`cRy`, `cRz`, `cPhase`, `CZ`, `cRx`) -/

/-- Elementary 4-gate controlled-`R_y(θ)` circuit on control `c` and target `t`. -/
noncomputable def cRy {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) : Circuit N :=
  [singleGate (gateRy (θ / 2)) t, cnotGate c t h,
    singleGate (gateRy (-(θ / 2))) t, cnotGate c t h]

/-- Elementary 4-gate controlled-`R_z(θ)` circuit on control `c` and target `t`. -/
noncomputable def cRz {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) : Circuit N :=
  [singleGate (gateRz (θ / 2)) t, cnotGate c t h,
    singleGate (gateRz (-(θ / 2))) t, cnotGate c t h]

/-- Elementary 5-gate controlled-phase `C-P(θ)` circuit on control `c` and target `t`. -/
noncomputable def cPhase {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) : Circuit N :=
  singleGate (gatePhase (θ / 2)) c :: cRz c t h θ

/-- Elementary 3-gate controlled-`Z` circuit on control `c` and target `t`. -/
noncomputable def czCircuit {N : ℕ} (c t : Fin N) (h : c ≠ t) : Circuit N :=
  [singleGate Gate.hadamard t, cnotGate c t h, singleGate Gate.hadamard t]

/-- Elementary 6-gate controlled-`R_x(θ)` circuit on control `c` and target `t`. -/
noncomputable def cRx {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) : Circuit N :=
  [singleGate Gate.hadamard t] ++ cRz c t h θ ++ [singleGate Gate.hadamard t]

theorem isElementary_cRy {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    IsElementary (cRy c t h θ) := by
  rw [cRy, isElementary_cons, isElementary_cons, isElementary_cons, isElementary_cons]
  exact ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, isElementary_nil⟩

theorem isElementary_cRz {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    IsElementary (cRz c t h θ) := by
  rw [cRz, isElementary_cons, isElementary_cons, isElementary_cons, isElementary_cons]
  exact ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, Or.inr rfl, isElementary_nil⟩

theorem isElementary_cPhase {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    IsElementary (cPhase c t h θ) :=
  isElementary_cons.mpr ⟨Or.inl rfl, isElementary_cRz c t h θ⟩

theorem isElementary_czCircuit {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    IsElementary (czCircuit c t h) := by
  rw [czCircuit, isElementary_cons, isElementary_cons, isElementary_cons]
  exact ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, isElementary_nil⟩

theorem isElementary_cRx {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    IsElementary (cRx c t h θ) :=
  isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_singleGate _ _,
    isElementary_cRz c t h θ⟩, isElementary_singleGate _ _⟩

@[simp] theorem circuitSize_cRy {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    circuitSize (cRy c t h θ) = 4 := by
  simp [cRy]

@[simp] theorem circuitSize_cRz {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    circuitSize (cRz c t h θ) = 4 := by
  simp [cRz]

@[simp] theorem circuitSize_cPhase {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    circuitSize (cPhase c t h θ) = 5 := by
  simp [cPhase]

@[simp] theorem circuitSize_czCircuit {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    circuitSize (czCircuit c t h) = 3 := by
  simp [czCircuit]

@[simp] theorem circuitSize_cRx {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    circuitSize (cRx c t h θ) = 6 := by
  simp [cRx]

theorem circuitTouches_cRy {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (w : Fin N) :
    CircuitTouches (cRy c t h θ) w → w = c ∨ w = t := by
  rw [cRy, circuitTouches_cons, circuitTouches_cons, circuitTouches_cons, circuitTouches_cons]
  simp only [circuitTouches_nil, or_false, singleGate, singleWire, cnotGate, pairWire]
  rintro (⟨_, rfl⟩ | ⟨a, ha⟩ | ⟨_, rfl⟩ | ⟨a, ha⟩)
  · exact Or.inr rfl
  · fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
  · exact Or.inr rfl
  · fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm

theorem circuitTouches_cRz {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (w : Fin N) :
    CircuitTouches (cRz c t h θ) w → w = c ∨ w = t := by
  rw [cRz, circuitTouches_cons, circuitTouches_cons, circuitTouches_cons, circuitTouches_cons]
  simp only [circuitTouches_nil, or_false, singleGate, singleWire, cnotGate, pairWire]
  rintro (⟨_, rfl⟩ | ⟨a, ha⟩ | ⟨_, rfl⟩ | ⟨a, ha⟩)
  · exact Or.inr rfl
  · fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
  · exact Or.inr rfl
  · fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm

theorem circuitTouches_cPhase {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (w : Fin N) :
    CircuitTouches (cPhase c t h θ) w → w = c ∨ w = t := by
  rw [cPhase, circuitTouches_cons]
  rintro (⟨_, rfl⟩ | hw)
  · exact Or.inl rfl
  · exact circuitTouches_cRz c t h θ w hw

theorem circuitTouches_czCircuit {N : ℕ} (c t : Fin N) (h : c ≠ t) (w : Fin N) :
    CircuitTouches (czCircuit c t h) w → w = c ∨ w = t := by
  rw [czCircuit, circuitTouches_cons, circuitTouches_cons, circuitTouches_cons]
  simp only [circuitTouches_nil, or_false, singleGate, singleWire, cnotGate, pairWire]
  rintro (⟨_, rfl⟩ | ⟨a, ha⟩ | ⟨_, rfl⟩)
  · exact Or.inr rfl
  · fin_cases a
    · exact Or.inl ha.symm
    · exact Or.inr ha.symm
  · exact Or.inr rfl

theorem circuitTouches_cRx {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (w : Fin N) :
    CircuitTouches (cRx c t h θ) w → w = c ∨ w = t := by
  intro hw
  rcases (circuitTouches_append _ _ w).mp hw with hw1 | hw2
  · rcases (circuitTouches_append _ _ w).mp hw1 with hw11 | hw12
    · exact Or.inr ((circuitTouches_singleGate_iff _ _ _).mp hw11)
    · exact circuitTouches_cRz c t h θ w hw12
  · exact Or.inr ((circuitTouches_singleGate_iff _ _ _).mp hw2)

private theorem eval_cnot_on_singleGate_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (U : Gate 1)
    (x : Fin N → Bool) :
    Circuit.eval [cnotGate c t h] (Circuit.eval [singleGate U t] (ket x)) =
      if x c then Circuit.eval [singleGate (Gate.not * U) t] (ket x)
      else Circuit.eval [singleGate U t] (ket x) := by
  rw [eval_singleGate_ket, map_add, map_smul, map_smul,
    actsClassically_apply (actsClassically_cnotGate c t h),
    actsClassically_apply (actsClassically_cnotGate c t h)]
  have huf : Function.update x t false c = x c := Function.update_of_ne h _ _
  have hut : Function.update x t true c = x c := Function.update_of_ne h _ _
  rw [huf, hut]
  cases hxc : x c
  · simp [Function.update_idem]
  · simp only [↓reduceIte, Function.update_self, Bool.false_xor, Bool.true_xor,
      Function.update_idem]
    rw [← eval_singleGate_two]
    have hsplit : [singleGate U t, singleGate Gate.not t] =
        [singleGate U t] ++ [notGate t] := rfl
    rw [hsplit, Circuit.eval_append, eval_singleGate_ket,
      map_add, map_smul, map_smul,
      actsClassically_apply (actsClassically_notGate t),
      actsClassically_apply (actsClassically_notGate t)]
    simp [Function.update_idem]

theorem eval_cRy_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (x : Fin N → Bool) :
    Circuit.eval (cRy c t h θ) (ket x) =
      if x c then Circuit.eval [singleGate (gateRy θ) t] (ket x) else ket x := by
  have hstep : cRy c t h θ =
      ([singleGate (gateRy (θ / 2)) t] ++ [cnotGate c t h]) ++
      ([singleGate (gateRy (-(θ / 2))) t] ++ [cnotGate c t h]) := rfl
  rw [hstep, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    eval_cnot_on_singleGate_ket]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmerge : Circuit.eval [singleGate (gateRy (-(θ / 2))) t]
        (Circuit.eval [singleGate (gateRy (θ / 2)) t] (ket x)) =
        Circuit.eval [singleGate (gateRy (-(θ / 2)) * gateRy (θ / 2)) t] (ket x) := by
      simpa [Circuit.eval_append] using
        (eval_singleGate_two (gateRy (θ / 2)) (gateRy (-(θ / 2))) t (ket x))
    rw [hmerge, eval_cnot_on_singleGate_ket, hxc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gateRy_add, neg_add_cancel, gateRy_zero, eval_singleGate_one]
  · simp only [↓reduceIte]
    have hmerge : Circuit.eval [singleGate (gateRy (-(θ / 2))) t]
        (Circuit.eval [singleGate (Gate.not * gateRy (θ / 2)) t] (ket x)) =
        Circuit.eval [singleGate (gateRy (-(θ / 2)) * (Gate.not * gateRy (θ / 2))) t] (ket x) := by
      simpa [Circuit.eval_append] using
        (eval_singleGate_two (Gate.not * gateRy (θ / 2)) (gateRy (-(θ / 2))) t (ket x))
    rw [hmerge, eval_cnot_on_singleGate_ket, hxc]
    simp only [↓reduceIte]
    have hprod : Gate.not * (gateRy (-(θ / 2)) * (Gate.not * gateRy (θ / 2))) = gateRy θ := by
      calc Gate.not * (gateRy (-(θ / 2)) * (Gate.not * gateRy (θ / 2)))
          = (Gate.not * gateRy (-(θ / 2)) * Gate.not) * gateRy (θ / 2) := by simp [mul_assoc]
        _ = gateRy (-(-(θ / 2))) * gateRy (θ / 2) := by rw [not_mul_gateRy_mul_not]
        _ = gateRy (θ / 2 + θ / 2) := by rw [neg_neg, gateRy_add]
        _ = gateRy θ := by ring_nf
    rw [hprod]

theorem eval_cRz_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (x : Fin N → Bool) :
    Circuit.eval (cRz c t h θ) (ket x) =
      if x c then Circuit.eval [singleGate (gateRz θ) t] (ket x) else ket x := by
  have hstep : cRz c t h θ =
      ([singleGate (gateRz (θ / 2)) t] ++ [cnotGate c t h]) ++
      ([singleGate (gateRz (-(θ / 2))) t] ++ [cnotGate c t h]) := rfl
  rw [hstep, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    eval_cnot_on_singleGate_ket]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmerge : Circuit.eval [singleGate (gateRz (-(θ / 2))) t]
        (Circuit.eval [singleGate (gateRz (θ / 2)) t] (ket x)) =
        Circuit.eval [singleGate (gateRz (-(θ / 2)) * gateRz (θ / 2)) t] (ket x) := by
      simpa [Circuit.eval_append] using
        (eval_singleGate_two (gateRz (θ / 2)) (gateRz (-(θ / 2))) t (ket x))
    rw [hmerge, eval_cnot_on_singleGate_ket, hxc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gateRz_add, neg_add_cancel, gateRz_zero, eval_singleGate_one]
  · simp only [↓reduceIte]
    have hmerge : Circuit.eval [singleGate (gateRz (-(θ / 2))) t]
        (Circuit.eval [singleGate (Gate.not * gateRz (θ / 2)) t] (ket x)) =
        Circuit.eval [singleGate (gateRz (-(θ / 2)) * (Gate.not * gateRz (θ / 2))) t] (ket x) := by
      simpa [Circuit.eval_append] using
        (eval_singleGate_two (Gate.not * gateRz (θ / 2)) (gateRz (-(θ / 2))) t (ket x))
    rw [hmerge, eval_cnot_on_singleGate_ket, hxc]
    simp only [↓reduceIte]
    have hprod : Gate.not * (gateRz (-(θ / 2)) * (Gate.not * gateRz (θ / 2))) = gateRz θ := by
      calc Gate.not * (gateRz (-(θ / 2)) * (Gate.not * gateRz (θ / 2)))
          = (Gate.not * gateRz (-(θ / 2)) * Gate.not) * gateRz (θ / 2) := by simp [mul_assoc]
        _ = gateRz (-(-(θ / 2))) * gateRz (θ / 2) := by rw [not_mul_gateRz_mul_not]
        _ = gateRz (θ / 2 + θ / 2) := by rw [neg_neg, gateRz_add]
        _ = gateRz θ := by ring_nf
    rw [hprod]

theorem actsDiagonally_cPhase {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) :
    ActsDiagonally (cPhase c t h θ)
      (fun x => if x c && x t then Complex.exp (Complex.I * ↑θ) else 1) := by
  rw [actsDiagonally_iff]
  intro x
  have hstep : cPhase c t h θ = [singleGate (gatePhase (θ / 2)) c] ++ cRz c t h θ := rfl
  rw [hstep, Circuit.eval_append, actsDiagonally_apply (actsDiagonally_gatePhase _ _),
    map_smul, eval_cRz_ket]
  cases hxc : x c
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    rw [actsDiagonally_apply (actsDiagonally_gateRz _ _), smul_smul]
    cases hxt : x t
    · simp only [Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
      have : Complex.I * ↑(θ / 2) + Complex.I * ↑(-(θ / 2)) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, one_smul]
    · simp only [↓reduceIte, ← Complex.exp_add]
      have : Complex.I * ↑(θ / 2) + Complex.I * ↑(θ / 2) = Complex.I * ↑θ := by push_cast; ring
      rw [this]

private theorem hadamard_mul_not_mul_hadamard :
    Gate.hadamard * (Gate.not * Gate.hadamard) = Gate.pauliZ := by
  apply gate1_ext_bool
  intro b c'
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases b <;> cases c' <;>
    simp only [Gate.hadamard_apply, Gate.pauliZ_apply, gateNot_apply_bool, Bool.and_false,
      Bool.and_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add,
      one_mul, neg_mul, mul_neg]
  · linear_combination 2 * h2
  · ring
  · ring
  · linear_combination -2 * h2

private theorem hadamard_mul_pauliZ_mul_hadamard :
    Gate.hadamard * (Gate.pauliZ * Gate.hadamard) = Gate.not := by
  apply gate1_ext_bool
  intro b c'
  rw [gate1_mul_apply, gate1_mul_apply, gate1_mul_apply]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases b <;> cases c' <;>
    simp only [Gate.hadamard_apply, Gate.pauliZ_apply, gateNot_apply_bool, Bool.and_false,
      Bool.and_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add,
      one_mul, neg_mul, mul_neg, neg_neg]
  · ring
  · linear_combination 2 * h2
  · linear_combination 2 * h2
  · ring

private theorem eval_hadamard_hadamard {N : ℕ} (t : Fin N) (ψ : Qubits N) :
    Circuit.eval [singleGate Gate.hadamard t]
      (Circuit.eval [singleGate Gate.hadamard t] ψ) = ψ := by
  have hmerge := eval_singleGate_two Gate.hadamard Gate.hadamard t ψ
  simp only [show [singleGate Gate.hadamard t, singleGate Gate.hadamard t] =
      [singleGate Gate.hadamard t] ++ [singleGate Gate.hadamard t] from rfl,
    Circuit.eval_append, Gate.hadamard_mul_self, eval_singleGate_one] at hmerge
  exact hmerge

theorem actsDiagonally_czCircuit {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    ActsDiagonally (czCircuit c t h) (fun x => if x c && x t then -1 else 1) := by
  rw [actsDiagonally_iff]
  intro x
  have hstep : czCircuit c t h =
      ([singleGate Gate.hadamard t] ++ [cnotGate c t h]) ++ [singleGate Gate.hadamard t] := rfl
  rw [hstep, Circuit.eval_append, Circuit.eval_append, eval_cnot_on_singleGate_ket]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, one_smul]
    exact eval_hadamard_hadamard t (ket x)
  · simp only [↓reduceIte, Bool.true_and]
    have hmerge := eval_singleGate_two (Gate.not * Gate.hadamard) Gate.hadamard t (ket x)
    simp only [show [singleGate (Gate.not * Gate.hadamard) t, singleGate Gate.hadamard t] =
        [singleGate (Gate.not * Gate.hadamard) t] ++ [singleGate Gate.hadamard t] from rfl,
      Circuit.eval_append] at hmerge
    rw [hmerge, hadamard_mul_not_mul_hadamard, ← gatePhase_pi,
      actsDiagonally_apply (actsDiagonally_gatePhase _ _)]
    cases hxt : x t <;> simp [Complex.exp_pi_mul_I, mul_comm Complex.I (Real.pi : ℂ)]

theorem eval_cRx_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (θ : ℝ) (x : Fin N → Bool) :
    Circuit.eval (cRx c t h θ) (ket x) =
      if x c then Circuit.eval [singleGate (gateRx θ) t] (ket x) else ket x := by
  have h1 : ∀ y : Fin N → Bool, y c = x c →
      Circuit.eval (cRz c t h θ) (ket y) =
        if x c then Circuit.eval [singleGate (gateRz θ) t] (ket y) else ket y := fun y hy => by
    rw [eval_cRz_ket, hy]
  rw [cRx, Circuit.eval_append, Circuit.eval_append, eval_singleGate_ket,
    map_add, map_smul, map_smul,
    h1 _ (Function.update_of_ne h _ _), h1 _ (Function.update_of_ne h _ _)]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← eval_singleGate_ket]
    exact eval_hadamard_hadamard t (ket x)
  · simp only [↓reduceIte]
    rw [← map_smul, ← map_smul, ← map_add, ← eval_singleGate_ket]
    have hmerge1 := eval_singleGate_two Gate.hadamard (gateRz θ) t (ket x)
    have hmerge2 := eval_singleGate_two (gateRz θ * Gate.hadamard) Gate.hadamard t (ket x)
    simp only [show [singleGate Gate.hadamard t, singleGate (gateRz θ) t] =
        [singleGate Gate.hadamard t] ++ [singleGate (gateRz θ) t] from rfl,
      show [singleGate (gateRz θ * Gate.hadamard) t, singleGate Gate.hadamard t] =
        [singleGate (gateRz θ * Gate.hadamard) t] ++ [singleGate Gate.hadamard t] from rfl,
      Circuit.eval_append] at hmerge1 hmerge2
    rw [hmerge1, hmerge2, ← mul_assoc, hadamard_mul_gateRz_mul_hadamard]

/-! ### Exact zero-ancilla multi-controlled phase, `X`, `R_z`, and `R_x` circuits -/

private theorem list_all_update_of_not_mem {N : ℕ} (l : List (Fin N)) (t : Fin N) (ht : t ∉ l)
    (x : Fin N → Bool) (b : Bool) :
    l.all (Function.update x t b) = l.all x := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    have hne : w ≠ t := fun heq => ht (heq ▸ List.mem_cons_self)
    have hts : t ∉ ws := fun hm => ht (List.mem_cons_of_mem w hm)
    simp [Function.update_of_ne hne, ih hts]

private theorem hadamard_conjugate_diag_pi {N : ℕ} {C : Circuit N} (t : Fin N)
    {P : (Fin N → Bool) → Bool}
    (hP_indep : ∀ x b, P (Function.update x t b) = P x)
    (hC : ActsDiagonally C
      (fun x => if P x && x t then Complex.exp (Complex.I * ↑Real.pi) else 1)) :
    ActsClassically ([singleGate Gate.hadamard t] ++ C ++ [singleGate Gate.hadamard t])
      (fun x => Function.update x t (x t ^^ P x)) := by
  rw [actsClassically_iff]
  intro x
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [Circuit.eval_append, Circuit.eval_append, eval_singleGate_ket,
    map_add, map_smul, map_smul, actsDiagonally_apply hC, actsDiagonally_apply hC,
    hP_indep x false, hP_indep x true]
  simp only [Function.update_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    one_smul, hpi]
  cases hPx : P x
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Bool.xor_false]
    rw [← eval_singleGate_ket]
    have hmerge := eval_singleGate_two Gate.hadamard Gate.hadamard t (ket x)
    simp only [show [singleGate Gate.hadamard t, singleGate Gate.hadamard t] =
        [singleGate Gate.hadamard t] ++ [singleGate Gate.hadamard t] from rfl,
      Circuit.eval_append, Gate.hadamard_mul_self, eval_singleGate_one] at hmerge
    rw [hmerge]
    congr 1; funext j; by_cases hj : j = t
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  · simp only [↓reduceIte, Bool.xor_true, neg_smul, one_smul, smul_neg]
    have hZ : Gate.hadamard.1 (fun _ => false) (fun _ => x t) •
        ket (Function.update x t false) +
        -(Gate.hadamard.1 (fun _ => true) (fun _ => x t) •
        ket (Function.update x t true)) =
        Circuit.eval [singleGate (Gate.pauliZ * Gate.hadamard) t] (ket x) := by
      have h1 := eval_singleGate_two Gate.hadamard Gate.pauliZ t (ket x)
      simp only [show [singleGate Gate.hadamard t, singleGate Gate.pauliZ t] =
          [singleGate Gate.hadamard t] ++ [singleGate Gate.pauliZ t] from rfl,
        Circuit.eval_append] at h1
      rw [← h1, eval_singleGate_ket, map_add, map_smul, map_smul,
        ← gatePhase_pi, actsDiagonally_apply (actsDiagonally_gatePhase _ _),
        actsDiagonally_apply (actsDiagonally_gatePhase _ _)]
      simp [Function.update_self, hpi]
    rw [hZ]
    have hmerge := eval_singleGate_two (Gate.pauliZ * Gate.hadamard) Gate.hadamard t (ket x)
    simp only [show [singleGate (Gate.pauliZ * Gate.hadamard) t, singleGate Gate.hadamard t] =
        [singleGate (Gate.pauliZ * Gate.hadamard) t] ++ [singleGate Gate.hadamard t] from rfl,
      Circuit.eval_append] at hmerge
    rw [hmerge, hadamard_mul_pauliZ_mul_hadamard]
    exact actsClassically_apply (actsClassically_notGate t) x

/-- Exact zero-ancilla elementary multi-controlled phase gate `C^{|cs|} P(θ)` acting on distinct
control wires `cs` and target wire `t`. -/
noncomputable def mcPhase {N : ℕ} :
    (cs : List (Fin N)) → (t : Fin N) → (t :: cs).Nodup → ℝ → Circuit N
  | [], t, _, θ => [singleGate (gatePhase θ) t]
  | [c], t, hnd, θ =>
    have hct : c ≠ t := by
      intro h; subst h; simp at hnd
    cPhase c t hct θ
  | c₁ :: c₂ :: rest, t, hnd, θ =>
    have hct : c₁ ≠ t := by
      intro h; subst h; simp at hnd
    have hnd_c1 : (c₁ :: c₂ :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hnd_t : (t :: c₂ :: rest).Nodup := by
      rw [List.nodup_cons] at hnd ⊢
      refine ⟨fun hm => hnd.1 (List.mem_cons_of_mem _ hm), (List.nodup_cons.mp hnd.2).2⟩
    let flipC1 : Circuit N :=
      [singleGate Gate.hadamard c₁] ++ mcPhase (c₂ :: rest) c₁ hnd_c1 Real.pi ++
        [singleGate Gate.hadamard c₁]
    cPhase c₁ t hct (θ / 2) ++ flipC1 ++ cPhase c₁ t hct (-(θ / 2)) ++ flipC1 ++
      mcPhase (c₂ :: rest) t hnd_t (θ / 2)

theorem isElementary_mcPhase {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) : IsElementary (mcPhase cs t hnd θ) := by
  induction cs generalizing t θ with
  | nil => exact isElementary_singleGate _ _
  | cons c₁ cs' ih =>
    cases cs' with
    | nil => exact isElementary_cPhase _ _ _ _
    | cons c₂ rest =>
      simp only [mcPhase]
      have hflip : IsElementary ([singleGate Gate.hadamard c₁] ++
          mcPhase (c₂ :: rest) c₁ ((List.nodup_cons.mp hnd).2) Real.pi ++
          [singleGate Gate.hadamard c₁]) :=
        isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_singleGate _ _,
          ih c₁ _ Real.pi⟩, isElementary_singleGate _ _⟩
      exact isElementary_append.mpr ⟨
        isElementary_append.mpr ⟨
          isElementary_append.mpr ⟨
            isElementary_append.mpr ⟨isElementary_cPhase _ _ _ _, hflip⟩,
            isElementary_cPhase _ _ _ _⟩,
          hflip⟩,
        ih t _ (θ / 2)⟩

theorem circuitTouches_mcPhase {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) (w : Fin N) :
    CircuitTouches (mcPhase cs t hnd θ) w → w ∈ t :: cs := by
  induction cs generalizing t θ with
  | nil =>
    intro hw
    simp only [mcPhase, circuitTouches_singleGate_iff] at hw
    simp [hw]
  | cons c₁ cs' ih =>
    cases cs' with
    | nil =>
      intro hw
      rcases circuitTouches_cPhase c₁ t _ θ w hw with rfl | rfl <;> simp
    | cons c₂ rest =>
      intro hw
      simp only [mcPhase] at hw
      have hflip : CircuitTouches ([singleGate Gate.hadamard c₁] ++
          mcPhase (c₂ :: rest) c₁ ((List.nodup_cons.mp hnd).2) Real.pi ++
          [singleGate Gate.hadamard c₁]) w → w ∈ t :: c₁ :: c₂ :: rest := by
        intro hfw
        rcases (circuitTouches_append _ _ w).mp hfw with hfw1 | hfw2
        · rcases (circuitTouches_append _ _ w).mp hfw1 with hfw11 | hfw12
          · rw [(circuitTouches_singleGate_iff _ _ _).mp hfw11]; simp
          · exact List.mem_cons_of_mem t (ih c₁ _ Real.pi hfw12)
        · rw [(circuitTouches_singleGate_iff _ _ _).mp hfw2]; simp
      rcases (circuitTouches_append _ _ w).mp hw with hw1 | hw2
      · rcases (circuitTouches_append _ _ w).mp hw1 with hw11 | hw12
        · rcases (circuitTouches_append _ _ w).mp hw11 with hw111 | hw112
          · rcases (circuitTouches_append _ _ w).mp hw111 with ha | hb
            · rcases circuitTouches_cPhase c₁ t _ _ w ha with rfl | rfl <;> simp
            · exact hflip hb
          · rcases circuitTouches_cPhase c₁ t _ _ w hw112 with rfl | rfl <;> simp
        · exact hflip hw12
      · have hm := ih t _ (θ / 2) hw2
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp
        · exact List.mem_cons_of_mem t (List.mem_cons_of_mem c₁ hm')

theorem circuitSize_mcPhase_le {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) : circuitSize (mcPhase cs t hnd θ) ≤ 10 * 3 ^ cs.length - 7 := by
  induction cs generalizing t θ with
  | nil => simp [mcPhase]
  | cons c₁ cs' ih =>
    cases cs' with
    | nil => simp [mcPhase]
    | cons c₂ rest =>
      have h1 := ih c₁ ((List.nodup_cons.mp hnd).2) Real.pi
      have h2 := ih t (by
        rw [List.nodup_cons] at hnd ⊢
        exact ⟨fun hm => hnd.1 (List.mem_cons_of_mem _ hm), (List.nodup_cons.mp hnd.2).2⟩) (θ / 2)
      have hpow : 1 ≤ 3 ^ (c₂ :: rest).length := Nat.one_le_pow _ _ (by omega)
      have h3 : 3 ^ (c₁ :: c₂ :: rest).length = 3 * 3 ^ (c₂ :: rest).length := by
        rw [List.length_cons, pow_succ']
      rw [h3]
      simp only [mcPhase, circuitSize_append, circuitSize_cPhase, circuitSize_cons,
        circuitSize_nil]
      omega

theorem actsDiagonally_mcPhase {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) :
    ActsDiagonally (mcPhase cs t hnd θ)
      (fun x => if cs.all x && x t then Complex.exp (Complex.I * ↑θ) else 1) := by
  induction cs generalizing t θ with
  | nil =>
    simpa [mcPhase] using actsDiagonally_gatePhase θ t
  | cons c₁ cs' ih =>
    cases cs' with
    | nil =>
      simpa [mcPhase] using actsDiagonally_cPhase c₁ t (by intro h; subst h; simp at hnd) θ
    | cons c₂ rest =>
      rw [actsDiagonally_iff]
      intro x
      have hct : c₁ ≠ t := by intro h; subst h; simp at hnd
      have hnd_c1 : (c₁ :: c₂ :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hnd_t : (t :: c₂ :: rest).Nodup := by
        rw [List.nodup_cons] at hnd ⊢
        exact ⟨fun hm => hnd.1 (List.mem_cons_of_mem _ hm), (List.nodup_cons.mp hnd.2).2⟩
      have hindep : ∀ (y : Fin N → Bool) (b : Bool),
          (c₂ :: rest).all (Function.update y c₁ b) = (c₂ :: rest).all y :=
        fun y b => list_all_update_of_not_mem (c₂ :: rest) c₁ (List.nodup_cons.mp hnd_c1).1 y b
      let flipC1 : Circuit N :=
        [singleGate Gate.hadamard c₁] ++ mcPhase (c₂ :: rest) c₁ hnd_c1 Real.pi ++
          [singleGate Gate.hadamard c₁]
      have hflip : ActsClassically flipC1
          (fun y => Function.update y c₁ (y c₁ ^^ (c₂ :: rest).all y)) :=
        hadamard_conjugate_diag_pi c₁ hindep (ih c₁ hnd_c1 Real.pi)
      have hflip_inv : Function.update (Function.update x c₁ (x c₁ ^^ (c₂ :: rest).all x)) c₁
          ((Function.update x c₁ (x c₁ ^^ (c₂ :: rest).all x)) c₁ ^^
            (c₂ :: rest).all (Function.update x c₁ (x c₁ ^^ (c₂ :: rest).all x))) = x := by
        rw [hindep]
        funext j
        by_cases hj : j = c₁
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have hdef : mcPhase (c₁ :: c₂ :: rest) t hnd θ =
          cPhase c₁ t hct (θ / 2) ++ flipC1 ++ cPhase c₁ t hct (-(θ / 2)) ++ flipC1 ++
            mcPhase (c₂ :: rest) t hnd_t (θ / 2) := rfl
      have heval5 : ∀ (A B C D E : Circuit N) (ψ : Qubits N),
          Circuit.eval (A ++ B ++ C ++ D ++ E) ψ =
            Circuit.eval E (Circuit.eval D (Circuit.eval C (Circuit.eval B (Circuit.eval A ψ)))) :=
        fun A B C D E ψ => by simp [Circuit.eval_append]
      rw [hdef, heval5,
        actsDiagonally_apply (actsDiagonally_cPhase c₁ t hct (θ / 2)),
        map_smul, map_smul, map_smul, map_smul,
        actsClassically_apply hflip,
        actsDiagonally_apply (actsDiagonally_cPhase c₁ t hct (-(θ / 2))),
        map_smul, map_smul,
        actsClassically_apply hflip, hflip_inv,
        actsDiagonally_apply (ih t hnd_t (θ / 2)),
        smul_smul, smul_smul]
      simp only [Function.update_self, Function.update_of_ne hct.symm]
      rw [show (c₁ :: c₂ :: rest).all x = (x c₁ && (c₂ :: rest).all x) from List.all_cons]
      rcases Bool.eq_false_or_eq_true (x c₁) with hxc1 | hxc1 <;>
        rcases Bool.eq_false_or_eq_true ((c₂ :: rest).all x) with hrest | hrest <;>
        rcases Bool.eq_false_or_eq_true (x t) with hxt | hxt <;>
        simp only [hxc1, hrest, hxt, Bool.and_false, Bool.and_true,
          Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
      · have : Complex.I * ↑(θ / 2) + Complex.I * ↑(θ / 2) = Complex.I * ↑θ := by push_cast; ring
        rw [this]
      · have : Complex.I * ↑(θ / 2) + Complex.I * ↑(-(θ / 2)) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      · have : Complex.I * ↑(-(θ / 2)) + Complex.I * ↑(θ / 2) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]

/-- Exact zero-ancilla elementary multi-controlled `X` circuit `C^{|cs|} X` on distinct
controls `cs` and target `t`. -/
noncomputable def mcxSmall {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    Circuit N :=
  [singleGate Gate.hadamard t] ++ mcPhase cs t hnd Real.pi ++ [singleGate Gate.hadamard t]

theorem isElementary_mcxSmall {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    IsElementary (mcxSmall cs t hnd) :=
  isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_singleGate _ _,
    isElementary_mcPhase cs t hnd Real.pi⟩, isElementary_singleGate _ _⟩

theorem circuitTouches_mcxSmall {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (w : Fin N) : CircuitTouches (mcxSmall cs t hnd) w → w ∈ t :: cs := by
  intro hw
  rcases (circuitTouches_append _ _ w).mp hw with hw1 | hw2
  · rcases (circuitTouches_append _ _ w).mp hw1 with ha | hb
    · rw [(circuitTouches_singleGate_iff _ _ _).mp ha]; simp
    · exact circuitTouches_mcPhase cs t hnd Real.pi w hb
  · rw [(circuitTouches_singleGate_iff _ _ _).mp hw2]; simp

theorem circuitSize_mcxSmall_le {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    circuitSize (mcxSmall cs t hnd) ≤ 10 * 3 ^ cs.length := by
  have h1 := circuitSize_mcPhase_le cs t hnd Real.pi
  have hpow : 1 ≤ 3 ^ cs.length := Nat.one_le_pow _ _ (by omega)
  simp only [mcxSmall, circuitSize_append, circuitSize_cons, circuitSize_nil]
  omega

theorem actsClassically_mcxSmall {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) :
    ActsClassically (mcxSmall cs t hnd) (fun x => Function.update x t (x t ^^ cs.all x)) :=
  hadamard_conjugate_diag_pi t
    (fun x b => list_all_update_of_not_mem cs t (List.nodup_cons.mp hnd).1 x b)
    (actsDiagonally_mcPhase cs t hnd Real.pi)

/-- Exact 3-qubit elementary Toffoli (`CCX`) circuit (zero ancillas, size `≤ 90`). -/
noncomputable def ccxCircuit {N : ℕ} (c₁ c₂ t : Fin N) (hnd : [t, c₁, c₂].Nodup) : Circuit N :=
  mcxSmall [c₁, c₂] t hnd

theorem isElementary_ccxCircuit {N : ℕ} (c₁ c₂ t : Fin N) (hnd : [t, c₁, c₂].Nodup) :
    IsElementary (ccxCircuit c₁ c₂ t hnd) :=
  isElementary_mcxSmall [c₁, c₂] t hnd

theorem circuitSize_ccxCircuit_le {N : ℕ} (c₁ c₂ t : Fin N) (hnd : [t, c₁, c₂].Nodup) :
    circuitSize (ccxCircuit c₁ c₂ t hnd) ≤ 90 := by
  simpa [ccxCircuit] using circuitSize_mcxSmall_le [c₁, c₂] t hnd

theorem circuitTouches_ccxCircuit {N : ℕ} (c₁ c₂ t : Fin N) (hnd : [t, c₁, c₂].Nodup) (w : Fin N) :
    CircuitTouches (ccxCircuit c₁ c₂ t hnd) w → w = t ∨ w = c₁ ∨ w = c₂ := by
  intro hw
  have hm := circuitTouches_mcxSmall [c₁, c₂] t hnd w hw
  simpa using hm

theorem actsClassically_ccxCircuit {N : ℕ} (c₁ c₂ t : Fin N) (hnd : [t, c₁, c₂].Nodup) :
    ActsClassically (ccxCircuit c₁ c₂ t hnd)
      (fun x => Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  simpa [ccxCircuit, List.all_cons] using actsClassically_mcxSmall [c₁, c₂] t hnd

/-- Exact zero-ancilla elementary multi-controlled `R_z(θ)` circuit on controls `cs` and
target `t`. -/
noncomputable def mcRz {N : ℕ} :
    (cs : List (Fin N)) → (t : Fin N) → (t :: cs).Nodup → ℝ → Circuit N
  | [], t, _, θ => [singleGate (gateRz θ) t]
  | c :: cs', t, hnd, θ =>
    mcPhase (c :: cs') t hnd θ ++ mcPhase cs' c ((List.nodup_cons.mp hnd).2) (-(θ / 2))

theorem isElementary_mcRz {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) (θ : ℝ) :
    IsElementary (mcRz cs t hnd θ) := by
  cases cs with
  | nil => exact isElementary_singleGate _ _
  | cons c cs' =>
    exact isElementary_append.mpr ⟨isElementary_mcPhase _ _ _ _, isElementary_mcPhase _ _ _ _⟩

theorem circuitTouches_mcRz {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) (w : Fin N) : CircuitTouches (mcRz cs t hnd θ) w → w ∈ t :: cs := by
  cases cs with
  | nil =>
    intro hw
    rw [(circuitTouches_singleGate_iff _ _ _).mp hw]; simp
  | cons c cs' =>
    intro hw
    rcases (circuitTouches_append _ _ w).mp hw with h1 | h2
    · exact circuitTouches_mcPhase _ _ _ _ w h1
    · exact List.mem_cons_of_mem t (circuitTouches_mcPhase _ _ _ _ w h2)

theorem circuitSize_mcRz_le {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) : circuitSize (mcRz cs t hnd θ) ≤ 20 * 3 ^ cs.length := by
  cases cs with
  | nil => simp [mcRz]
  | cons c cs' =>
    have h1 := circuitSize_mcPhase_le (c :: cs') t hnd θ
    have h2 := circuitSize_mcPhase_le cs' c ((List.nodup_cons.mp hnd).2) (-(θ / 2))
    have hpow : 1 ≤ 3 ^ cs'.length := Nat.one_le_pow _ _ (by omega)
    have h3 : 3 ^ (c :: cs').length = 3 * 3 ^ cs'.length := by rw [List.length_cons, pow_succ']
    rw [h3] at h1 ⊢
    simp only [mcRz, circuitSize_append]
    omega

theorem eval_mcRz_ket {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) (θ : ℝ)
    (x : Fin N → Bool) :
    Circuit.eval (mcRz cs t hnd θ) (ket x) =
      if cs.all x then Circuit.eval [singleGate (gateRz θ) t] (ket x) else ket x := by
  cases cs with
  | nil => simp [mcRz]
  | cons c cs' =>
    simp only [mcRz, Circuit.eval_append]
    rw [actsDiagonally_apply (actsDiagonally_mcPhase (c :: cs') t hnd θ), map_smul,
      actsDiagonally_apply (actsDiagonally_mcPhase cs' c _ (-(θ / 2))), smul_smul,
      actsDiagonally_apply (actsDiagonally_gateRz θ t)]
    simp only [List.all_cons]
    rcases Bool.eq_false_or_eq_true (x c) with hxc | hxc <;>
      rcases Bool.eq_false_or_eq_true (cs'.all x) with hcs' | hcs' <;>
      rcases Bool.eq_false_or_eq_true (x t) with hxt | hxt <;>
      simp only [hxc, hcs', hxt, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, one_smul, ← Complex.exp_add]
    · have : Complex.I * ↑θ + Complex.I * ↑(-(θ / 2)) = Complex.I * ↑(θ / 2) := by
        push_cast; ring
      rw [this]

/-- Exact zero-ancilla elementary multi-controlled `R_x(θ)` circuit on controls `cs` and
target `t`. -/
noncomputable def mcRx {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) (θ : ℝ) :
    Circuit N :=
  [singleGate Gate.hadamard t] ++ mcRz cs t hnd θ ++ [singleGate Gate.hadamard t]

theorem isElementary_mcRx {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) (θ : ℝ) :
    IsElementary (mcRx cs t hnd θ) :=
  isElementary_append.mpr ⟨isElementary_append.mpr ⟨isElementary_singleGate _ _,
    isElementary_mcRz cs t hnd θ⟩, isElementary_singleGate _ _⟩

theorem circuitTouches_mcRx {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) (w : Fin N) : CircuitTouches (mcRx cs t hnd θ) w → w ∈ t :: cs := by
  intro hw
  rcases (circuitTouches_append _ _ w).mp hw with hw1 | hw2
  · rcases (circuitTouches_append _ _ w).mp hw1 with ha | hb
    · rw [(circuitTouches_singleGate_iff _ _ _).mp ha]; simp
    · exact circuitTouches_mcRz cs t hnd θ w hb
  · rw [(circuitTouches_singleGate_iff _ _ _).mp hw2]; simp

theorem circuitSize_mcRx_le {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup)
    (θ : ℝ) : circuitSize (mcRx cs t hnd θ) ≤ 20 * 3 ^ cs.length + 2 := by
  have h := circuitSize_mcRz_le cs t hnd θ
  simp only [mcRx, circuitSize_append, circuitSize_cons, circuitSize_nil]
  omega

theorem eval_mcRx_ket {N : ℕ} (cs : List (Fin N)) (t : Fin N) (hnd : (t :: cs).Nodup) (θ : ℝ)
    (x : Fin N → Bool) :
    Circuit.eval (mcRx cs t hnd θ) (ket x) =
      if cs.all x then Circuit.eval [singleGate (gateRx θ) t] (ket x) else ket x := by
  have hindep : ∀ b : Bool, cs.all (Function.update x t b) = cs.all x :=
    fun b => list_all_update_of_not_mem cs t (List.nodup_cons.mp hnd).1 x b
  rw [mcRx, Circuit.eval_append, Circuit.eval_append, eval_singleGate_ket,
    map_add, map_smul, map_smul, eval_mcRz_ket, eval_mcRz_ket, hindep false, hindep true]
  cases hcs : cs.all x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← eval_singleGate_ket]
    exact eval_hadamard_hadamard t (ket x)
  · simp only [↓reduceIte]
    rw [← map_smul, ← map_smul, ← map_add, ← eval_singleGate_ket]
    have hmerge1 := eval_singleGate_two Gate.hadamard (gateRz θ) t (ket x)
    have hmerge2 := eval_singleGate_two (gateRz θ * Gate.hadamard) Gate.hadamard t (ket x)
    simp only [show [singleGate Gate.hadamard t, singleGate (gateRz θ) t] =
        [singleGate Gate.hadamard t] ++ [singleGate (gateRz θ) t] from rfl,
      show [singleGate (gateRz θ * Gate.hadamard) t, singleGate Gate.hadamard t] =
        [singleGate (gateRz θ * Gate.hadamard) t] ++ [singleGate Gate.hadamard t] from rfl,
      Circuit.eval_append] at hmerge1 hmerge2
    rw [hmerge1, hmerge2, ← mul_assoc, hadamard_mul_gateRz_mul_hadamard]

end Papers.arxiv_2506_16964
