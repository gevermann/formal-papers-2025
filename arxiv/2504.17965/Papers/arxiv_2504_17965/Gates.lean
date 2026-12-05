module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Gate Primitives and Exact Controlled-SWAP Decomposition

This module constructs the elementary quantum gates (`RY`, `RZ`, zero-controlled `C_0(V)`, `SWAP`,
`C^c X`, and `C^c SWAP`) on `Cslib.Quantum.Gate`, proves their computational-basis action lemmas,
and establishes the exact 3-gate decompositions of `SWAP` (`main.tex:480`) and `C^c SWAP`
(`main.tex:481`, Nielsen & Chuang Exercise 4.25) used in `arXiv:2504.17965`.

## Main definitions

* `Papers.arxiv_2504_17965.singleEmb`, `Papers.arxiv_2504_17965.pairEmb`: wire embeddings.
* `Papers.arxiv_2504_17965.ryGate`, `Papers.arxiv_2504_17965.rzGate`: single-qubit rotation
  gates `RY(θ)` and `RZ(θ)`.
* `Papers.arxiv_2504_17965.ctrlZeroGate`: two-qubit zero-controlled gate `C_0(V)`.
* `Papers.arxiv_2504_17965.swapGate`, `Papers.arxiv_2504_17965.multiCtrlNotGate`,
  `Papers.arxiv_2504_17965.multiCtrlSwapGate`: reversible gates `SWAP`, `C^c X`, and `C^c SWAP`.
* `Papers.arxiv_2504_17965.swapCircuit`, `Papers.arxiv_2504_17965.multiCtrlSwapCircuit`:
  explicit 3-gate circuit decompositions.

## Main results

* `Papers.arxiv_2504_17965.swapCircuit_matrix`: `SWAP = CX(0,1) · CX(1,0) · CX(0,1)`.
* `Papers.arxiv_2504_17965.multiCtrlSwapCircuit_matrix`: `C^c SWAP = CX · C^{c+1}X · CX`.
-/

public section

namespace Papers.arxiv_2504_17965

open Cslib.Quantum Matrix Finset

/-! ### Wire embeddings -/

/-- Embedding a single wire `w : Fin N` as `Fin 1 ↪ Fin N`. -/
@[expose] def singleEmb {N : ℕ} (w : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Embedding an ordered pair of distinct wires `c ≠ t` as `Fin 2 ↪ Fin N`. -/
@[expose] def pairEmb {N : ℕ} (c t : Fin N) (hct : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hct
    · exact absurd hab.symm hct
    · rfl⟩

/-- `singleEmb w 0 = w`. -/
@[simp]
theorem singleEmb_zero {N : ℕ} (w : Fin N) : singleEmb w 0 = w :=
  rfl

/-- `singleEmb w i = w` for any `i : Fin 1`. -/
theorem singleEmb_apply {N : ℕ} (w : Fin N) (i : Fin 1) : singleEmb w i = w := by
  rw [Subsingleton.elim i 0, singleEmb_zero]

/-- `pairEmb c t hct 0 = c`. -/
@[simp]
theorem pairEmb_zero {N : ℕ} (c t : Fin N) (hct : c ≠ t) : pairEmb c t hct 0 = c :=
  rfl

/-- `pairEmb c t hct 1 = t`. -/
@[simp]
theorem pairEmb_one {N : ℕ} (c t : Fin N) (hct : c ≠ t) : pairEmb c t hct 1 = t :=
  rfl

/-! ### Unitary gate definitions -/

/-- Single-qubit rotation gate `RY(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum :
        (∑ z : Fin 1 → Bool,
          (if y 0 = z 0 then (Real.cos (θ / 2) : ℂ)
            else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = z 0 then (Real.cos (θ / 2) : ℂ)
            else if x 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ))) =
        ∑ b : Bool,
          (if y 0 = b then (Real.cos (θ / 2) : ℂ)
            else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = b then (Real.cos (θ / 2) : ℂ)
            else if x 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) :=
      Fintype.sum_equiv eqv1 _ _ (fun _ ↦ rfl)
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    rw [hsum, Fintype.sum_bool, if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        star_neg, Complex.star_def, Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs⟩

/-- Matrix entries of `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rfl

/-- Single-qubit rotation gate `RZ(θ) = diag(e^{-i θ / 2}, e^{i θ / 2})`. -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
        else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
      else 0, by
    have hpos : Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((θ : ℂ) / 2))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * ((θ : ℂ) / 2) +
          (starRingEnd ℂ) (Complex.I * ((θ : ℂ) / 2)) = 0 := by
        simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        ring
      rw [h0, Complex.exp_zero]
    have hneg : Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -(Complex.I * ((θ : ℂ) / 2)) +
          (starRingEnd ℂ) (-(Complex.I * ((θ : ℂ) / 2))) = 0 := by
        simp only [map_neg, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum :
        (∑ z : Fin 1 → Bool,
          (if y 0 = z 0 then
            if z 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
            else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
          else 0) *
          (starRingEnd ℂ) (if x 0 = z 0 then
            if z 0 then Complex.exp (Complex.I * ((θ : ℂ) / 2))
            else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
          else 0)) =
        ∑ b : Bool,
          (if y 0 = b then
            if b then Complex.exp (Complex.I * ((θ : ℂ) / 2))
            else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
          else 0) *
          (starRingEnd ℂ) (if x 0 = b then
            if b then Complex.exp (Complex.I * ((θ : ℂ) / 2))
            else Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))
          else 0) :=
      Fintype.sum_equiv eqv1 _ _ (fun _ ↦ rfl)
    have hyx : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr hyx rfl rfl]
    cases y 0 <;> cases x 0
    · simpa using hneg
    · simp
    · simp
    · simpa using hpos⟩

/-- Two-qubit zero-controlled gate `C_0(V)`: applies `V` to qubit 1 when qubit 0 is `false`, and
acts as the identity when qubit 0 is `true`. -/
noncomputable def ctrlZeroGate (V : Gate 1) : Gate 2 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then if y 1 = x 1 then 1 else 0
        else (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 1) (fun _ ↦ x 1)
      else 0, by
    let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
    rw [Matrix.mem_unitaryGroup_iff]
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    change (∑ z : Fin 2 → Bool,
        (if y 0 = z 0 then
          if z 0 then if y 1 = z 1 then 1 else 0 else vMat (fun _ ↦ y 1) (fun _ ↦ z 1)
        else 0) *
        star (if x 0 = z 0 then
          if z 0 then if x 1 = z 1 then 1 else 0 else vMat (fun _ ↦ x 1) (fun _ ↦ z 1)
        else 0)) = _
    let eqv : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun z ↦ (z 0, z 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun z ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    have hsum :
        (∑ z : Fin 2 → Bool,
          (if y 0 = z 0 then
            if z 0 then if y 1 = z 1 then 1 else 0 else vMat (fun _ ↦ y 1) (fun _ ↦ z 1)
          else 0) *
          star (if x 0 = z 0 then
            if z 0 then if x 1 = z 1 then 1 else 0 else vMat (fun _ ↦ x 1) (fun _ ↦ z 1)
          else 0)) =
        ∑ b₀ : Bool, ∑ b₁ : Bool,
          (if y 0 = b₀ then
            if b₀ then if y 1 = b₁ then 1 else 0 else vMat (fun _ ↦ y 1) (fun _ ↦ b₁)
          else 0) *
          star (if x 0 = b₀ then
            if b₀ then if x 1 = b₁ then 1 else 0 else vMat (fun _ ↦ x 1) (fun _ ↦ b₁)
          else 0) :=
      (Fintype.sum_equiv eqv _ (fun p : Bool × Bool ↦
        (if y 0 = p.1 then
          if p.1 then if y 1 = p.2 then 1 else 0 else vMat (fun _ ↦ y 1) (fun _ ↦ p.2)
        else 0) *
        star (if x 0 = p.1 then
          if p.1 then if x 1 = p.2 then 1 else 0 else vMat (fun _ ↦ x 1) (fun _ ↦ p.2)
        else 0)) fun _ ↦ rfl).trans (Fintype.sum_prod_type _)
    rw [hsum]
    have hunit (a c : Bool) :
        vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) +
          vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) =
          if a = c then 1 else 0 := by
      have h1 := congrFun (congrFun hV (fun _ ↦ a)) (fun _ ↦ c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have heq1 : ((fun _ : Fin 1 ↦ a) = fun _ ↦ c) ↔ a = c :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      have hsum1 :
          (∑ z : Fin 1 → Bool, vMat (fun _ ↦ a) z * star (vMat (fun _ ↦ c) z)) =
          vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) +
            vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) := by
        rw [← Fintype.sum_equiv eqv1
          (fun b ↦ vMat (fun _ ↦ a) (fun _ ↦ b) * star (vMat (fun _ ↦ c) (fun _ ↦ b))) _
          (fun _ ↦ rfl), Fintype.sum_bool]
      rw [← hsum1]
      exact h1.trans (if_congr heq1 rfl rfl)
    have hyx_iff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
      simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
    rw [if_congr hyx_iff rfl rfl, Fintype.sum_bool]
    simp only [Fintype.sum_bool]
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, true_and]
      exact hunit (y 1) (x 1)
    · simp
    · simp
    · simp only [Bool.true_eq_false, ↓reduceIte, true_and]
      cases y 1 <;> cases x 1 <;> simp⟩

/-- Matrix entries of `ctrlZeroGate V`. -/
theorem ctrlZeroGate_apply (V : Gate 1) (y x : Fin 2 → Bool) :
    (ctrlZeroGate V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then if y 1 = x 1 then 1 else 0
        else (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y 1) (fun _ ↦ x 1)
      else 0 := by
  rfl

/-- Two-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ x (Equiv.swap (0 : Fin 2) 1 i)) (fun x ↦ by
    funext i; fin_cases i <;> rfl)

/-- Helper involution underlying `multiCtrlNotGate`. -/
private def multiCtrlNotFun (c : ℕ) (pattern : Fin c → Bool) (x : Fin (c + 1) → Bool) :
    Fin (c + 1) → Bool :=
  if ∀ i : Fin c, x i.castSucc = pattern i then
    Function.update x (Fin.last c) (!x (Fin.last c))
  else x

private theorem multiCtrlNotFun_involutive (c : ℕ) (pattern : Fin c → Bool) :
    Function.Involutive (multiCtrlNotFun c pattern) := by
  intro x
  unfold multiCtrlNotFun
  by_cases h : ∀ i : Fin c, x i.castSucc = pattern i
  · rw [ite_eq_left h]
    have h' : ∀ i : Fin c,
        Function.update x (Fin.last c) (!x (Fin.last c)) i.castSucc = pattern i := by
      intro i
      rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
      exact h i
    rw [ite_eq_left h']
    funext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp
    · simp
  · rw [ite_eq_right h, ite_eq_right h]

/-- Multi-controlled `X` gate `C^c_{pattern}(X)` on `c + 1` qubits: controls on wires `0..c-1`
matching `pattern` and target on wire `c`. -/
noncomputable def multiCtrlNotGate (c : ℕ) (pattern : Fin c → Bool) : Gate (c + 1) :=
  Gate.ofInvolutive (multiCtrlNotFun c pattern) (multiCtrlNotFun_involutive c pattern)

/-- Helper involution underlying `multiCtrlSwapGate`. -/
private def multiCtrlSwapFun (c : ℕ) (pattern : Fin c → Bool) (x : Fin (c + 2) → Bool) :
    Fin (c + 2) → Bool :=
  if ∀ i : Fin c, x ⟨i.val, by omega⟩ = pattern i then
    fun k ↦
      if k.val = c then x ⟨c + 1, by omega⟩
      else if k.val = c + 1 then x ⟨c, by omega⟩
      else x k
  else x

private theorem multiCtrlSwapFun_involutive (c : ℕ) (pattern : Fin c → Bool) :
    Function.Involutive (multiCtrlSwapFun c pattern) := by
  intro x
  unfold multiCtrlSwapFun
  by_cases h : ∀ i : Fin c, x ⟨i.val, by omega⟩ = pattern i
  · rw [ite_eq_left h]
    have h' : ∀ i : Fin c,
        (if i.val = c then x ⟨c + 1, by omega⟩
          else if i.val = c + 1 then x ⟨c, by omega⟩
          else x ⟨i.val, by omega⟩) = pattern i := by
      intro i
      have h1 : i.val ≠ c := by omega
      have h2 : i.val ≠ c + 1 := by omega
      simp [h1, h2, h i]
    rw [ite_eq_left h']
    funext k
    by_cases hk1 : k.val = c
    · have hkeq : k = ⟨c, by omega⟩ := Fin.ext hk1
      rw [hkeq]
      simp
    · by_cases hk2 : k.val = c + 1
      · have hkeq : k = ⟨c + 1, by omega⟩ := Fin.ext hk2
        rw [hkeq]
        simp
      · simp [hk1, hk2]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Multi-controlled `SWAP` gate `C^c_{pattern}(SWAP)` on `c + 2` qubits: controls on wires
`0..c-1` matching `pattern`, swapping wires `c` and `c + 1`. -/
noncomputable def multiCtrlSwapGate (c : ℕ) (pattern : Fin c → Bool) : Gate (c + 2) :=
  Gate.ofInvolutive (multiCtrlSwapFun c pattern) (multiCtrlSwapFun_involutive c pattern)

/-! ### Ket-action lemmas for placed gates -/

/-- Action of a placed `1`-qubit gate `V` on a basis state `|x⟩`. -/
theorem eval_placedSingle_ket {N : ℕ} (V : Gate 1) (w : Fin N) (x : Fin N → Bool) :
    (⟨1, V, singleEmb w⟩ : PlacedGate N).eval (ket x) =
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x w) •
        ket (Function.update x w false) +
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x w) •
        ket (Function.update x w true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hcomp : x ∘ singleEmb w = fun _ ↦ x w := funext fun _ ↦ rfl
  have hycomp : y ∘ singleEmb w = fun _ ↦ y w := funext fun _ ↦ rfl
  rw [hcomp, hycomp]
  by_cases hagree : ∀ j, (¬∃ i, singleEmb w i = j) → y j = x j
  · rw [ite_eq_left hagree]
    have hEq (b : Bool) : (y = Function.update x w b) ↔ y w = b := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro h
        funext j
        by_cases hj : j = w
        · subst hj; simpa [Function.update_self] using h
        · rw [Function.update_of_ne hj]
          exact hagree j (fun ⟨_, hi⟩ ↦ hj hi.symm)
    rw [if_congr (hEq false) rfl rfl, if_congr (hEq true) rfl rfl]
    cases y w <;> simp
  · rw [ite_eq_right hagree]
    have hne (b : Bool) : y ≠ Function.update x w b := by
      intro h
      apply hagree
      intro j hj
      have hjw : j ≠ w := fun h' ↦ hj ⟨0, h'.symm⟩
      rw [h, Function.update_of_ne hjw]
    simp [hne false, hne true]

/-- Action of a placed `NOT` (`X`) gate on `|x⟩`. -/
theorem eval_placedNot_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (⟨1, Gate.not, singleEmb w⟩ : PlacedGate N).eval (ket x) =
      ket (Function.update x w (!x w)) := by
  rw [eval_placedSingle_ket]
  have hmat (b : Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x w) =
        if b = !x w then 1 else 0 := by
    have hperm := Gate.ofPerm_apply
      (Function.Involutive.toPerm (fun z : Fin 1 → Bool ↦ fun _ ↦ !z 0)
        (fun z ↦ by funext i; fin_cases i; simp))
      (fun _ ↦ b) (fun _ ↦ x w)
    refine hperm.trans (if_congr ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩ rfl rfl)
  rw [hmat false, hmat true]
  cases x w <;> simp

/-- Action of a placed `H` gate on `|x⟩`. -/
theorem eval_placedHadamard_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (⟨1, Gate.hadamard, singleEmb w⟩ : PlacedGate N).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update x w false) +
      ((if x w then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x w true) := by
  rw [eval_placedSingle_ket, Gate.hadamard_apply, Gate.hadamard_apply]
  simp

/-- Action of a placed `RY(θ)` gate on `|x⟩` when `x w = false`. -/
theorem eval_placedRY_ket_false {N : ℕ} (θ : ℝ) (w : Fin N) (x : Fin N → Bool)
    (hx : x w = false) :
    (⟨1, ryGate θ, singleEmb w⟩ : PlacedGate N).eval (ket x) =
      (Real.cos (θ / 2) : ℂ) • ket x +
      (Real.sin (θ / 2) : ℂ) • ket (Function.update x w true) := by
  rw [eval_placedSingle_ket, ryGate_apply, ryGate_apply, hx]
  have hupd : Function.update x w false = x := by
    funext j; by_cases hj : j = w <;> simp [hj, hx]
  simp [hupd]

/-- Action of a placed `1`-controlled gate `C(V)` on `|x⟩`. -/
theorem eval_placedControlled_ket {N : ℕ} (V : Gate 1) (c t : Fin N) (hct : c ≠ t)
    (x : Fin N → Bool) :
    (⟨2, Gate.controlled V, pairEmb c t hct⟩ : PlacedGate N).eval (ket x) =
      if x c then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
          ket (Function.update x t false) +
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
          ket (Function.update x t true)
      else ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.controlled_apply]
  have hx0 : (x ∘ pairEmb c t hct) 0 = x c := rfl
  have hx1 : (x ∘ pairEmb c t hct) 1 = x t := rfl
  have hy0 : (y ∘ pairEmb c t hct) 0 = y c := rfl
  have hy1 : (y ∘ pairEmb c t hct) 1 = y t := rfl
  rw [hx0, hx1, hy0, hy1]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte, ket_apply]
    by_cases hyx : y = x
    · rw [hyx]; simp [hxc]
    · rw [ite_eq_right hyx]
      split_ifs with h1 h2 h3
      · exfalso
        apply hyx
        funext j
        by_cases hjc : j = c
        · rw [hjc, hxc]; exact h2
        · by_cases hjt : j = t
          · rw [hjt]; exact h3
          · exact h1 j (fun ⟨i, hi⟩ ↦ by
              fin_cases i
              · exact hjc hi.symm
              · exact hjt hi.symm)
      · rfl
      · rfl
      · rfl
  · simp only [↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    by_cases hagree : ∀ j, (¬∃ i, pairEmb c t hct i = j) → y j = x j
    · rw [ite_eq_left hagree]
      cases hyc : y c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne (b : Bool) : y ≠ Function.update x t b := by
          intro h
          have hc := congrFun h c
          rw [Function.update_of_ne hct, hyc, hxc] at hc
          exact Bool.false_ne_true hc
        simp [hne false, hne true]
      · simp only [↓reduceIte]
        have hEq (b : Bool) : (y = Function.update x t b) ↔ y t = b := by
          constructor
          · intro h; rw [h, Function.update_self]
          · intro h
            funext j
            by_cases hjt : j = t
            · rw [hjt, Function.update_self]; exact h
            · rw [Function.update_of_ne hjt]
              by_cases hjc : j = c
              · rw [hjc, hyc, hxc]
              · exact hagree j (fun ⟨i, hi⟩ ↦ by
                  fin_cases i
                  · exact hjc hi.symm
                  · exact hjt hi.symm)
        rw [if_congr (hEq false) rfl rfl, if_congr (hEq true) rfl rfl]
        cases y t <;> simp
    · rw [ite_eq_right hagree]
      have hne (b : Bool) : y ≠ Function.update x t b := by
        intro h
        apply hagree
        intro j hj
        have hjt : j ≠ t := fun h' ↦ hj ⟨1, h'.symm⟩
        rw [h, Function.update_of_ne hjt]
      simp [hne false, hne true]

/-- Action of a placed `0`-controlled gate `C_0(V)` on `|x⟩`. -/
theorem eval_placedCtrlZero_ket {N : ℕ} (V : Gate 1) (c t : Fin N) (hct : c ≠ t)
    (x : Fin N → Bool) :
    (⟨2, ctrlZeroGate V, pairEmb c t hct⟩ : PlacedGate N).eval (ket x) =
      if x c then ket x
      else
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x t) •
          ket (Function.update x t false) +
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x t) •
          ket (Function.update x t true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ctrlZeroGate_apply]
  have hx0 : (x ∘ pairEmb c t hct) 0 = x c := rfl
  have hx1 : (x ∘ pairEmb c t hct) 1 = x t := rfl
  have hy0 : (y ∘ pairEmb c t hct) 0 = y c := rfl
  have hy1 : (y ∘ pairEmb c t hct) 1 = y t := rfl
  rw [hx0, hx1, hy0, hy1]
  cases hxc : x c
  · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ket_apply]
    by_cases hagree : ∀ j, (¬∃ i, pairEmb c t hct i = j) → y j = x j
    · rw [ite_eq_left hagree]
      cases hyc : y c
      · simp only [↓reduceIte]
        have hEq (b : Bool) : (y = Function.update x t b) ↔ y t = b := by
          constructor
          · intro h; rw [h, Function.update_self]
          · intro h
            funext j
            by_cases hjt : j = t
            · rw [hjt, Function.update_self]; exact h
            · rw [Function.update_of_ne hjt]
              by_cases hjc : j = c
              · rw [hjc, hyc, hxc]
              · exact hagree j (fun ⟨i, hi⟩ ↦ by
                  fin_cases i
                  · exact hjc hi.symm
                  · exact hjt hi.symm)
        rw [if_congr (hEq false) rfl rfl, if_congr (hEq true) rfl rfl]
        cases y t <;> simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hne (b : Bool) : y ≠ Function.update x t b := by
          intro h
          have hc := congrFun h c
          rw [Function.update_of_ne hct, hyc, hxc] at hc
          exact Bool.false_ne_true hc.symm
        simp [hne false, hne true]
    · rw [ite_eq_right hagree]
      have hne (b : Bool) : y ≠ Function.update x t b := by
        intro h
        apply hagree
        intro j hj
        have hjt : j ≠ t := fun h' ↦ hj ⟨1, h'.symm⟩
        rw [h, Function.update_of_ne hjt]
      simp [hne false, hne true]
  · simp only [↓reduceIte, ket_apply]
    by_cases hyx : y = x
    · rw [hyx]; simp [hxc]
    · rw [ite_eq_right hyx]
      split_ifs with h1 h2 h3
      · exfalso
        apply hyx
        funext j
        by_cases hjc : j = c
        · rw [hjc, hxc]; exact h2
        · by_cases hjt : j = t
          · rw [hjt]; exact h3
          · exact h1 j (fun ⟨i, hi⟩ ↦ by
              fin_cases i
              · exact hjc hi.symm
              · exact hjt hi.symm)
      · rfl
      · rfl
      · rfl

/-- Action of a placed `CX` gate on `|x⟩`. -/
theorem eval_placedCnot_ket {N : ℕ} (c t : Fin N) (hct : c ≠ t) (x : Fin N → Bool) :
    (⟨2, Gate.cnot, pairEmb c t hct⟩ : PlacedGate N).eval (ket x) =
      ket (Function.update x t (x t ^^ x c)) := by
  have hstep :=
    PlacedGate.eval_ofPerm_ket
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
        (fun z ↦ by funext i; fin_cases i <;> simp [Function.update]))
      (pairEmb c t hct) x
  change (⟨2, Gate.ofPerm _, pairEmb c t hct⟩ : PlacedGate N).eval (ket x) = _
  rw [hstep]
  congr 1
  funext j
  by_cases hjc : j = c
  · rw [hjc, Function.update_of_ne hct]
    have h0 := splitEquiv_symm_apply_wire (pairEmb c t hct)
      ((Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
        (fun z ↦ by funext i; fin_cases i <;> simp [Function.update])) (x ∘ pairEmb c t hct))
      (splitEquiv (pairEmb c t hct) x).2 0
    exact h0.trans rfl
  · by_cases hjt : j = t
    · rw [hjt, Function.update_self]
      have h1 := splitEquiv_symm_apply_wire (pairEmb c t hct)
        ((Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
          (fun z ↦ by funext i; fin_cases i <;> simp [Function.update])) (x ∘ pairEmb c t hct))
        (splitEquiv (pairEmb c t hct) x).2 1
      exact h1.trans rfl
    · have hnot : ¬∃ i, pairEmb c t hct i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      rw [splitEquiv_symm_apply_of_not (pairEmb c t hct) _ _ j hnot]
      simp [Function.update_of_ne hjt]

/-- Action of a placed `multiCtrlNotGate` on `|x⟩`. -/
theorem eval_placedMultiCtrlNot_ket {N c : ℕ} (pattern : Fin c → Bool)
    (wires : Fin (c + 1) ↪ Fin N) (x : Fin N → Bool) :
    (⟨c + 1, multiCtrlNotGate c pattern, wires⟩ : PlacedGate N).eval (ket x) =
      ket (if ∀ i : Fin c, x (wires i.castSucc) = pattern i then
        Function.update x (wires (Fin.last c)) (!x (wires (Fin.last c)))
      else x) := by
  change (⟨c + 1, Gate.ofPerm _, wires⟩ : PlacedGate N).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : ∃ k, wires k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    change multiCtrlNotFun c pattern (x ∘ wires) k = _
    unfold multiCtrlNotFun
    by_cases hpat : ∀ i : Fin c, x (wires i.castSucc) = pattern i
    · have hpat' : ∀ i : Fin c, (x ∘ wires) i.castSucc = pattern i := hpat
      rw [ite_eq_left hpat', ite_eq_left hpat]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp
      · have hne : wires i.castSucc ≠ wires (Fin.last c) :=
          fun h ↦ Fin.castSucc_ne_last i (wires.injective h)
        rw [Function.update_of_ne (Fin.castSucc_ne_last i), Function.update_of_ne hne]
        rfl
    · have hpat' : ¬∀ i : Fin c, (x ∘ wires) i.castSucc = pattern i := hpat
      rw [ite_eq_right hpat', ite_eq_right hpat]
      rfl
  · rw [splitEquiv_symm_apply_of_not wires _ _ j hj]
    have hne : j ≠ wires (Fin.last c) := fun h ↦ hj ⟨Fin.last c, h.symm⟩
    split_ifs
    · simp [Function.update_of_ne hne]
    · rfl

/-- Action of a placed `multiCtrlSwapGate` on `|x⟩`. -/
theorem eval_placedMultiCtrlSwap_ket {N c : ℕ} (pattern : Fin c → Bool)
    (wires : Fin (c + 2) ↪ Fin N) (x : Fin N → Bool) :
    (⟨c + 2, multiCtrlSwapGate c pattern, wires⟩ : PlacedGate N).eval (ket x) =
      ket (if ∀ i : Fin c, x (wires ⟨i.val, by omega⟩) = pattern i then
        fun j ↦
          if j = wires ⟨c, by omega⟩ then x (wires ⟨c + 1, by omega⟩)
          else if j = wires ⟨c + 1, by omega⟩ then x (wires ⟨c, by omega⟩)
          else x j
      else x) := by
  change (⟨c + 2, Gate.ofPerm _, wires⟩ : PlacedGate N).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : ∃ k, wires k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    change multiCtrlSwapFun c pattern (x ∘ wires) k = _
    unfold multiCtrlSwapFun
    by_cases hpat : ∀ i : Fin c, x (wires ⟨i.val, by omega⟩) = pattern i
    · have hpat' : ∀ i : Fin c, (x ∘ wires) ⟨i.val, by omega⟩ = pattern i := hpat
      rw [ite_eq_left hpat', ite_eq_left hpat]
      have h1 : (k.val = c) ↔ (wires k = wires ⟨c, by omega⟩) :=
        ⟨fun h ↦ congrArg wires (Fin.ext h), fun h ↦ congrArg Fin.val (wires.injective h)⟩
      have h2 : (k.val = c + 1) ↔ (wires k = wires ⟨c + 1, by omega⟩) :=
        ⟨fun h ↦ congrArg wires (Fin.ext h), fun h ↦ congrArg Fin.val (wires.injective h)⟩
      simp only [Function.comp_apply]
      rw [if_congr h1 rfl (if_congr h2 rfl rfl)]
    · have hpat' : ¬∀ i : Fin c, (x ∘ wires) ⟨i.val, by omega⟩ = pattern i := hpat
      rw [ite_eq_right hpat', ite_eq_right hpat]
      rfl
  · rw [splitEquiv_symm_apply_of_not wires _ _ j hj]
    have h1 : j ≠ wires ⟨c, by omega⟩ := fun h ↦ hj ⟨⟨c, by omega⟩, h.symm⟩
    have h2 : j ≠ wires ⟨c + 1, by omega⟩ := fun h ↦ hj ⟨⟨c + 1, by omega⟩, h.symm⟩
    split_ifs <;> simp [h1, h2]

/-! ### Exact 3-gate decompositions of `SWAP` and `C^c(SWAP)` (`main.tex:480-481`) -/

/-- Standard 3-`CX` circuit implementing `SWAP` (`main.tex:480`). -/
noncomputable def swapCircuit : Circuit 2 :=
  [ ⟨2, Gate.cnot, pairEmb 0 1 (by decide)⟩,
    ⟨2, Gate.cnot, pairEmb 1 0 (by decide)⟩,
    ⟨2, Gate.cnot, pairEmb 0 1 (by decide)⟩ ]

/-- Exact 3-`CX` decomposition of `swapGate` (`main.tex:480`). -/
theorem swapCircuit_matrix : swapCircuit.matrix = swapGate := by
  apply Subtype.ext
  ext y x
  rw [← Circuit.eval_ket_apply]
  simp only [swapCircuit, Circuit.eval_cons, Circuit.eval_nil, eval_placedCnot_ket, ket_apply]
  have hperm := Gate.ofPerm_apply
    (Function.Involutive.toPerm (fun (z : Fin 2 → Bool) i ↦ z (Equiv.swap (0 : Fin 2) 1 i))
      (fun z ↦ by funext i; fin_cases i <;> rfl)) y x
  change _ = ((Gate.ofPerm _ : Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x
  rw [hperm]
  suffices hfun :
      Function.update
        (Function.update (Function.update x 1 (x 1 ^^ x 0)) 0
          (Function.update x 1 (x 1 ^^ x 0) 0 ^^ Function.update x 1 (x 1 ^^ x 0) 1))
        1
        (Function.update (Function.update x 1 (x 1 ^^ x 0)) 0
            (Function.update x 1 (x 1 ^^ x 0) 0 ^^ Function.update x 1 (x 1 ^^ x 0) 1) 1 ^^
          Function.update (Function.update x 1 (x 1 ^^ x 0)) 0
            (Function.update x 1 (x 1 ^^ x 0) 0 ^^ Function.update x 1 (x 1 ^^ x 0) 1) 0) =
      (Function.Involutive.toPerm (fun (z : Fin 2 → Bool) i ↦ z (Equiv.swap (0 : Fin 2) 1 i))
        (fun z ↦ by funext i; fin_cases i <;> rfl)) x by
    rw [hfun]
  funext i
  fin_cases i
  · change _ = x 1
    simp only [Function.update_apply, Fin.isValue]
    cases x 0 <;> cases x 1 <;> rfl
  · change _ = x 0
    simp only [Function.update_apply, Fin.isValue]
    cases x 0 <;> cases x 1 <;> rfl

/-- Wire permutation embedding for the middle `C^{c+1}X` gate of `multiCtrlSwapCircuit`. -/
def mcxSwapWires (c : ℕ) : Fin (c + 2) ↪ Fin (c + 2) :=
  ⟨fun i ↦
      if h : i.val < c then ⟨i.val, by omega⟩
      else if i.val = c then ⟨c + 1, by omega⟩
      else ⟨c, by omega⟩, by
    intro a b hab
    have hval : (if h : a.val < c then a.val else if a.val = c then c + 1 else c) =
        (if h : b.val < c then b.val else if b.val = c then c + 1 else c) := by
      have h' := congrArg Fin.val hab
      simpa only [apply_dite Fin.val, apply_ite Fin.val] using h'
    have ha := a.isLt
    have hb := b.isLt
    split_ifs at hval <;> exact Fin.ext (by omega)⟩

/-- Helper inequality `(⟨c, _⟩ : Fin (c + 2)) ≠ ⟨c + 1, _⟩`. -/
theorem fin_c_ne_c_succ (c : ℕ) :
    (⟨c, by omega⟩ : Fin (c + 2)) ≠ ⟨c + 1, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- Standard 3-gate decomposition of `C^c_{pattern}(SWAP)` into two `CX` gates and one
`C^{c+1}X` gate (`main.tex:481`, Nielsen & Chuang Exercise 4.25). -/
noncomputable def multiCtrlSwapCircuit (c : ℕ) (pattern : Fin c → Bool) : Circuit (c + 2) :=
  let wCX : Fin 2 ↪ Fin (c + 2) :=
    pairEmb ⟨c, by omega⟩ ⟨c + 1, by omega⟩ (fin_c_ne_c_succ c)
  [ ⟨2, Gate.cnot, wCX⟩,
    ⟨c + 2, multiCtrlNotGate (c + 1) (Fin.snoc pattern true), mcxSwapWires c⟩,
    ⟨2, Gate.cnot, wCX⟩ ]

/-- Explicit 3-gate list representation of `multiCtrlSwapCircuit`. -/
theorem multiCtrlSwapCircuit_eq (c : ℕ) (pattern : Fin c → Bool) :
    multiCtrlSwapCircuit c pattern =
      [ ⟨2, Gate.cnot, pairEmb ⟨c, by omega⟩ ⟨c + 1, by omega⟩ (fin_c_ne_c_succ c)⟩,
        ⟨c + 2, multiCtrlNotGate (c + 1) (Fin.snoc pattern true), mcxSwapWires c⟩,
        ⟨2, Gate.cnot, pairEmb ⟨c, by omega⟩ ⟨c + 1, by omega⟩ (fin_c_ne_c_succ c)⟩ ] := by
  rfl

/-- Exact 3-gate decomposition of `multiCtrlSwapGate` into `2 CX + C^{c+1}X` (`main.tex:481`). -/
theorem multiCtrlSwapCircuit_matrix (c : ℕ) (pattern : Fin c → Bool) :
    (multiCtrlSwapCircuit c pattern).matrix = multiCtrlSwapGate c pattern := by
  apply Subtype.ext
  ext y x
  rw [← Circuit.eval_ket_apply]
  dsimp only [multiCtrlSwapCircuit]
  have hne_c : (⟨c, by omega⟩ : Fin (c + 2)) ≠ ⟨c + 1, by omega⟩ := fin_c_ne_c_succ c
  have hmcx_last : mcxSwapWires c (Fin.last (c + 1)) = ⟨c, by omega⟩ := by
    ext; simp [mcxSwapWires]
  have hmcx_c : mcxSwapWires c (Fin.last c).castSucc = ⟨c + 1, by omega⟩ := by
    ext; simp [mcxSwapWires]
  have hmcx_lt : ∀ i : Fin c, mcxSwapWires c i.castSucc.castSucc = ⟨i.val, by omega⟩ := by
    intro i; ext; simp [mcxSwapWires, i.isLt]
  have hcond : ∀ z : Fin (c + 2) → Bool,
      (∀ i : Fin (c + 1), z (mcxSwapWires c i.castSucc) =
        (Fin.snoc pattern true : Fin (c + 1) → Bool) i) ↔
        (∀ i : Fin c, z ⟨i.val, by omega⟩ = pattern i) ∧ z ⟨c + 1, by omega⟩ = true := by
    intro z
    constructor
    · intro hall
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hall i.castSucc
        rwa [hmcx_lt i, Fin.snoc_castSucc] at hi
      · have hl := hall (Fin.last c)
        rwa [hmcx_c, Fin.snoc_last] at hl
    · rintro ⟨hp, h1⟩ i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hmcx_c, Fin.snoc_last]; exact h1
      · rw [hmcx_lt j, Fin.snoc_castSucc]; exact hp j
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placedCnot_ket,
    eval_placedMultiCtrlNot_ket, hmcx_last, hcond, ket_apply]
  change _ = ((Gate.ofPerm _ : Gate (c + 2)) : Matrix _ _ ℂ) y x
  rw [Gate.ofPerm_apply]
  refine if_congr ?_ rfl rfl
  let x₁ : Fin (c + 2) → Bool :=
    Function.update x ⟨c + 1, by omega⟩ (x ⟨c + 1, by omega⟩ ^^ x ⟨c, by omega⟩)
  let x₂ : Fin (c + 2) → Bool :=
    if (∀ i : Fin c, x₁ ⟨i.val, by omega⟩ = pattern i) ∧ x₁ ⟨c + 1, by omega⟩ = true then
      Function.update x₁ ⟨c, by omega⟩ (!x₁ ⟨c, by omega⟩)
    else x₁
  suffices hfun :
      Function.update x₂ ⟨c + 1, by omega⟩ (x₂ ⟨c + 1, by omega⟩ ^^ x₂ ⟨c, by omega⟩) =
        multiCtrlSwapFun c pattern x by
    change y = Function.update x₂ ⟨c + 1, by omega⟩
        (x₂ ⟨c + 1, by omega⟩ ^^ x₂ ⟨c, by omega⟩) ↔ y = multiCtrlSwapFun c pattern x
    rw [hfun]
  unfold multiCtrlSwapFun
  have hlt_ne : ∀ i : Fin c, (⟨i.val, by omega⟩ : Fin (c + 2)) ≠ ⟨c + 1, by omega⟩ := by
    intro i h; have := congrArg Fin.val h; simp at this; omega
  have hx1_lt : ∀ i : Fin c, x₁ ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ :=
    fun i ↦ Function.update_of_ne (hlt_ne i) _ _
  have hx1_c : x₁ ⟨c, by omega⟩ = x ⟨c, by omega⟩ :=
    Function.update_of_ne hne_c _ _
  have hx1_c1 : x₁ ⟨c + 1, by omega⟩ = (x ⟨c + 1, by omega⟩ ^^ x ⟨c, by omega⟩) :=
    Function.update_self _ _ _
  have hpat_iff :
      (∀ i : Fin c, x₁ ⟨i.val, by omega⟩ = pattern i) ↔
      (∀ i : Fin c, x ⟨i.val, by omega⟩ = pattern i) :=
    forall_congr' fun i ↦ by rw [hx1_lt i]
  funext k
  by_cases hpat : ∀ i : Fin c, x ⟨i.val, by omega⟩ = pattern i
  · rw [ite_eq_left hpat]
    by_cases hdiff : (x ⟨c + 1, by omega⟩ ^^ x ⟨c, by omega⟩) = true
    · have hx2 : x₂ = Function.update x₁ ⟨c, by omega⟩ (!x ⟨c, by omega⟩) := by
        dsimp only [x₂]
        rw [ite_eq_left ⟨hpat_iff.mpr hpat, by rw [hx1_c1, hdiff]⟩, hx1_c]
      rw [hx2, Function.update_of_ne hne_c.symm, Function.update_self, hx1_c1]
      by_cases hkc : k.val = c
      · have hkeq : k = ⟨c, by omega⟩ := Fin.ext hkc
        rw [hkeq, Function.update_of_ne hne_c, Function.update_self]
        simp only [↓reduceIte]
        cases ha : x ⟨c, by omega⟩ <;> cases hb : x ⟨c + 1, by omega⟩ <;>
          simp [ha, hb] at hdiff ⊢
      · by_cases hkc1 : k.val = c + 1
        · have hkeq : k = ⟨c + 1, by omega⟩ := Fin.ext hkc1
          rw [hkeq, Function.update_self]
          simp only [↓reduceIte]
          cases ha : x ⟨c, by omega⟩ <;> cases hb : x ⟨c + 1, by omega⟩ <;>
            simp [ha, hb] at hdiff ⊢
        · have h1 : k ≠ ⟨c, by omega⟩ := fun h ↦ hkc (congrArg Fin.val h)
          have h2 : k ≠ ⟨c + 1, by omega⟩ := fun h ↦ hkc1 (congrArg Fin.val h)
          rw [Function.update_of_ne h2, Function.update_of_ne h1]
          simp [x₁, Function.update_of_ne h2, hkc, hkc1]
    · have hx2 : x₂ = x₁ := by
        dsimp only [x₂]
        exact ite_eq_right (fun h ↦ hdiff (hx1_c1 ▸ h.2))
      rw [hx2, hx1_c1, hx1_c]
      by_cases hkc : k.val = c
      · have hkeq : k = ⟨c, by omega⟩ := Fin.ext hkc
        rw [hkeq, Function.update_of_ne hne_c, hx1_c]
        simp only [↓reduceIte]
        cases ha : x ⟨c, by omega⟩ <;> cases hb : x ⟨c + 1, by omega⟩ <;>
          simp [ha, hb] at hdiff ⊢
      · by_cases hkc1 : k.val = c + 1
        · have hkeq : k = ⟨c + 1, by omega⟩ := Fin.ext hkc1
          rw [hkeq, Function.update_self]
          simp only [↓reduceIte]
          cases ha : x ⟨c, by omega⟩ <;> cases hb : x ⟨c + 1, by omega⟩ <;>
            simp [ha, hb] at hdiff ⊢
        · have h2 : k ≠ ⟨c + 1, by omega⟩ := fun h ↦ hkc1 (congrArg Fin.val h)
          rw [Function.update_of_ne h2]
          simp [x₁, Function.update_of_ne h2, hkc, hkc1]
  · rw [ite_eq_right hpat]
    have hx2 : x₂ = x₁ := by
      dsimp only [x₂]
      exact ite_eq_right (fun h ↦ hpat (hpat_iff.mp h.1))
    rw [hx2, hx1_c1, hx1_c]
    by_cases hkc1 : k = ⟨c + 1, by omega⟩
    · rw [hkc1, Function.update_self]
      cases x ⟨c, by omega⟩ <;> cases x ⟨c + 1, by omega⟩ <;> rfl
    · rw [Function.update_of_ne hkc1]
      exact Function.update_of_ne hkc1 _ _

end Papers.arxiv_2504_17965
